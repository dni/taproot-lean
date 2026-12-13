import Taproot.NestedEUF.Game
import Taproot.NestedEUF.Guards
import Taproot.MuSig2EUF.Extraction
import VCVio.OracleComp.QueryTracking.QueryBound

open OracleComp OracleSpec GroupModel.Interaction

/-!
# Nested EUF-CMA to interactive AOMDL reduction (definitions)

Nested analogue of `Taproot.MuSig2EUF.Reduction` (ePrint 2026/223, Figs. 7 to 9, reduction `B`).

The reduction runs the algebraic nested adversary against simulated random oracles and a
simulated honest signer, in the interactive AOMDL game:

* Challenge `0` is the honest public key `pk*`. Challenges `1 + 2 j` and `2 + 2 j` are the
  pre-allocated Round 1 nonces of session slot `j < qS`.
* `Sign` hands out the next slot's two challenge points as the honest nonce pair.
* `Sign'` evaluates `Hagg` at every level of the submitted tree, the intermediate `Hnon'`
  for levels `d ≥ 1`, the root `Hnon` and `Hsig`, and records `(tree, m)` in `Q`.
* `Sign''` calls `DLog` on the embedded partial signature representation
  `ε (u₁ + b̌ u₂) + č g gacc x*` and records the session equation.
* Every key list `L` first evaluated through `Hagg` gets a `TaggEntry`: its aggregate `Q`,
  its coefficients, and a canonical representation of `Q` in the basis `(x*, u_{j,1}, u_{j,2})`.
  A key that equals the aggregate of an earlier entry reuses that entry's representation, so
  the representation of every `X~_d` is the recursion of the paper (pp. 40 and 41).
* `Hnon'`, `Hnon` and `Hsig` assignments are recorded in `TnonIntEntry`, `TnonEntry` and
  `TsigEntry` tables. The recorded `Hsig` entry keeps the representation of `R`.
* After the adversary finishes, `postForgeExtract` solves the Schur system with the unchanged
  `Extraction.postForgeSolve` on the recorded forgery representation.
* `bad` is a passive monotonic flag for random-oracle hazard events. `linForms` reuses the
  flat `LinForm` algebra. `tprods` is the product table keyed by session `b̌` (paper `Tprod`).
  Table types and `Check*` predicates live in `NestedEUF.Guards`; handler wiring lands next.
-/

namespace Taproot.NestedEUF.Reduction

open Curve BIP340 DLC MuSig2 MuSig2Security
open AOMDL (AlgRep InteractiveState AomdlFullSpec queryCh queryDLog aomdlHandler
  InteractiveAdversary aomdlInteractiveExperiment interactiveAdvantage)
open Taproot.MuSig2EUF (HaggDom HnonDom HsigDom plainReply aggCoefOf)
open Taproot.MuSig2EUF.Extraction (SessionEq signCoeff forgeRep embedPartialSignRep
  postForgeSolve)
open Taproot.MuSig2EUF.Guards (LinForm)
open Taproot.NestedEUF.Guards (TaggEntry TnonIntEntry TnonEntry TsigEntry TprodEntry
  buildLinForm checkTagg checkTnonInt checkTnon checkTsig matchedTaggOf newTsigForms hasHonestKey trackFormB)

export Taproot.NestedEUF.Guards (TaggEntry TnonIntEntry TnonEntry TsigEntry TprodEntry)

/-! ## Reduction state -/

/-- Primed Round 2 session in the reduction awaiting `Sign''`. -/
structure PrimedRedSession (n : ℕ) (E M : Type) where
  slot : ℕ
  tree : List (List E)
  m : M
  outs : List (NestedMuSig2.AggNonce E)
  ctx : KeyAggCtx n E
  bCheck : ZMod n
  R : E
  c : ZMod n

/-- Open Round 1 session in the reduction: its slot and the challenge nonce points. -/
structure OpenRedSession (E : Type) where
  slot : ℕ
  R1 : E
  R2 : E

/-- Private state of the nested reduction during the execution of `adv.main`. -/
structure RedState (n : ℕ) (E X M : Type) where
  reps : List (AlgRep (ZMod n))
  nextSlot : ℕ
  S : List (ℕ × OpenRedSession E)
  S' : List (ℕ × PrimedRedSession n E M)
  usedSids : List ℕ
  Q : List (List (List E) × M)
  hagg : List (HaggDom E × ZMod n)
  hnonInt : List (HnonIntDom E X × ZMod n)
  hnon : List (HnonDom E X M × ZMod n)
  hsig : List (HsigDom X M × ZMod n)
  taggs : List (TaggEntry n E)
  tnonInts : List (TnonIntEntry n E)
  tnons : List (TnonEntry n E M)
  tsigs : List (TsigEntry n E X M)
  linForms : List (LinForm (HsigDom X M) n)
  tprods : List (TprodEntry n)
  slots : List (Option (SessionEq n))
  bad : Bool

/-- Initial reduction state for session budget `qS`. -/
def RedState.init {n : ℕ} {E X M : Type} (qS : ℕ) : RedState n E X M where
  reps := AGM.initialRepresentations (2 * qS + 1)
  nextSlot := 0
  S := []
  S' := []
  usedSids := []
  Q := []
  hagg := []
  hnonInt := []
  hnon := []
  hsig := []
  taggs := []
  tnonInts := []
  tnons := []
  tsigs := []
  linForms := []
  tprods := []
  slots := List.replicate qS none
  bad := false

/-- Project an `OpenRedSession` to the game's `OpenSession` given challenge secrets `xs`. -/
def toOpenSession {n : ℕ} {E : Type} (xs : List (ZMod n))
    (os : OpenRedSession E) : Taproot.MuSig2EUF.OpenSession n :=
  ⟨(xs[1 + 2 * os.slot]?).getD 0, (xs[2 + 2 * os.slot]?).getD 0⟩

/-- Project a `PrimedRedSession` to the game's `PrimedSession` given challenge secrets `xs`. -/
def toPrimedSession {n : ℕ} {E M : Type} (xs : List (ZMod n))
    (ps : PrimedRedSession n E M) : PrimedSession n E M :=
  ⟨ps.tree, ps.m, ps.outs, ps.ctx, ps.bCheck, ps.R, ps.c,
    (xs[1 + 2 * ps.slot]?).getD 0, (xs[2 + 2 * ps.slot]?).getD 0⟩

/-- Pure erasure from `(xs, RedState)` to the nested EUF-CMA challenger's `NState`. -/
def toNState {n : ℕ} {E X M : Type} (xs : List (ZMod n))
    (st : RedState n E X M) : NState n E X M where
  sk1 := (xs[0]?).getD 0
  S := st.S.map fun p => (p.1, toOpenSession xs p.2)
  S' := st.S'.map fun p => (p.1, toPrimedSession xs p.2)
  usedSids := st.usedSids
  Q := st.Q
  hagg := st.hagg
  hnonInt := st.hnonInt
  hnon := st.hnon
  hsig := st.hsig

/-! ## Lifting `StateT RedState ProbComp` into `AomdlFullSpec` -/

section SimHelpers

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]

/-- Lift a `StateT (RedState n E X M) ProbComp` step into the interactive AOMDL oracle monad
(`unifSpec` sub-spec of `AomdlFullSpec`). -/
def liftRedProb {α : Type} (m : StateT (RedState n E X M) ProbComp α) :
    StateT (RedState n E X M) (OracleComp (AomdlFullSpec n E)) α :=
  fun st => liftComp (m.run st) (AomdlFullSpec n E)

omit [Fact n.Prime] [AddCommGroup E] in
@[simp] theorem run_liftRedProb {α : Type}
    (m : StateT (RedState n E X M) ProbComp α) (st : RedState n E X M) :
    (liftRedProb m).run st = liftComp (m.run st) (AomdlFullSpec n E) := rfl

end SimHelpers

/-! ## Canonical representations -/

section Reps

variable {n : ℕ} {E : Type} [AddCommGroup E] [DecidableEq E]

/-- Canonical representation of `L[k]`: `unit 0` for the honest key, the recorded
representation of an earlier aggregate when `L[k]` equals one, and otherwise the
adversary-supplied representation `rL[k]`. -/
def canonKeyRep (len : ℕ) (pk1 : E) (taggs : List (TaggEntry n E)) (L : List E)
    (rL : List (AlgRep (ZMod n))) (k : ℕ) : AlgRep (ZMod n) :=
  if (L[k]?).getD 0 = pk1 then
    AlgRep.unit len 0
  else
    match taggs.find? (fun tg => decide (tg.Q ≠ 0 ∧ tg.Q = (L[k]?).getD 0)) with
    | some tg => tg.repQ
    | none => (rL[k]?).getD (AlgRep.zero len)

end Reps

/-! ## Step handlers -/

section Handlers

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

/-- Frozen `aggCoef` view on `RedState`. -/
def aggCoefFinalRed (st : RedState n E X M) : List E → E → ZMod n :=
  aggCoefOf st.hagg

/-- Frozen `challenge` view on `RedState`. -/
def challengeFinalRed (st : RedState n E X M) : X → X → M → ZMod n :=
  fun r q m =>
    match st.hsig.find? (fun p => decide (p.1 = (r, q, m))) with
    | some (_, v) => v
    | none => 0

/-- Lazy single-entry `Hagg` lookup / sample on `RedState`. -/
noncomputable def redQueryHagg (dom : HaggDom E) :
    StateT (RedState n E X M) ProbComp (ZMod n) := do
  let st ← get
  match st.hagg.find? (fun p => decide (p.1 = dom)) with
  | some (_, v) => pure v
  | none => do
    let v ← monadLift ($ᵗ (ZMod n) : ProbComp (ZMod n))
    set { st with hagg := (dom, v) :: st.hagg }
    pure v

/-- Evaluate `Hagg` on every key of `L` in order and return the aggregate `Q`. A key list
seen for the first time is recorded as a `TaggEntry` with passive `checkTagg`. -/
noncomputable def ensureKeyList (qS : ℕ) (pk1 : E) (L : List E)
    (rL : List (AlgRep (ZMod n))) :
    StateT (RedState n E X M) ProbComp E := do
  let st0 ← get
  let wasFresh := decide (L ∉ st0.taggs.map (·.L))
  let coefs ← L.mapM fun P' => redQueryHagg (n := n) (X := X) (M := M) (L, P')
  let Qpt := (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L coefs).sum
  if wasFresh then
    let st1 ← get
    let keyReps := (List.range L.length).map
      (canonKeyRep (2 * qS + 1) pk1 st0.taggs L rL)
    let repQ := AGM.linComb (2 * qS + 1) coefs keyReps
    let formB := buildLinForm C pk1 qS st0.taggs st0.tnonInts st0.tnons repQ
    let bTagg := checkTagg C qS pk1 st0.taggs st0.tnonInts st0.tnons st0.tsigs st0.hsig
      L Qpt repQ formB
    set { st1 with
      taggs := ⟨L, Qpt, coefs, keyReps, repQ⟩ :: st0.taggs
      linForms := if trackFormB qS pk1 st0.taggs st0.tnonInts st0.tnons L repQ then
        formB :: st0.linForms else st0.linForms
      bad := st0.bad || bTagg }
    pure Qpt
  else
    pure Qpt

/-- Direct `Hagg` handler in `StateT RedState ProbComp`. -/
noncomputable def redOracleHagg (qS : ℕ) (pk1 : E) (L : List E)
    (rL : List (AlgRep (ZMod n))) (P : E) :
    StateT (RedState n E X M) ProbComp (ZMod n) := do
  if L.length < n then
    let _ ← ensureKeyList C qS pk1 L rL
    redQueryHagg (n := n) (X := X) (M := M) (L, P)
  else
    redQueryHagg (n := n) (X := X) (M := M) (L, P)

/-- Lazy intermediate `Hnon'` lookup / sample on `Q ≠ 0`, recording a `TnonIntEntry`
with passive `checkTnonInt`. -/
noncomputable def redQueryHnonInt (qS : ℕ) (R1 R2 Q : E) :
    StateT (RedState n E X M) ProbComp (ZMod n) := do
  let dom : HnonIntDom E X := (R1, R2, C.x Q)
  let st ← get
  match st.hnonInt.find? (fun p => decide (p.1 = dom)) with
  | some (_, b) => pure b
  | none => do
    let b ← monadLift ($ᵗ (ZMod n) : ProbComp (ZMod n))
    let bTnon := checkTnonInt (E := E) (X := X) (M := M) qS st.taggs st.tnonInts
      st.tnons st.tsigs b
    set { st with
      hnonInt := (dom, b) :: st.hnonInt
      tnonInts := ⟨R1, R2, Q, b⟩ :: st.tnonInts
      bad := st.bad || bTnon }
    pure b

/-- Direct intermediate `Hnon'` handler. -/
noncomputable def redOracleHnonInt (qS : ℕ) (R1 R2 Q : E) :
    StateT (RedState n E X M) ProbComp (ZMod n) := do
  if Q = 0 then
    pure 0
  else
    redQueryHnonInt C qS R1 R2 Q

/-- Lazy root `Hnon` lookup / sample on `Q ≠ 0`, recording a `TnonEntry` with
passive `checkTnon`. -/
noncomputable def redQueryHnon (qS : ℕ) (R1 R2 Q : E) (m : M) :
    StateT (RedState n E X M) ProbComp (ZMod n) := do
  let dom : HnonDom E X M := (R1, R2, C.x Q, m)
  let st ← get
  match st.hnon.find? (fun p => decide (p.1 = dom)) with
  | some (_, b) => pure b
  | none => do
    let b ← monadLift ($ᵗ (ZMod n) : ProbComp (ZMod n))
    let bTnon := checkTnon C qS st.taggs st.tnonInts st.tnons st.tsigs b
    set { st with
      hnon := (dom, b) :: st.hnon
      tnons := ⟨R1, R2, Q, m, b⟩ :: st.tnons
      bad := st.bad || bTnon }
    pure b

/-- Direct root `Hnon` handler. -/
noncomputable def redOracleHnon (qS : ℕ) (R1 R2 Q : E) (m : M) :
    StateT (RedState n E X M) ProbComp (ZMod n) := do
  if Q = 0 then
    pure 0
  else
    redQueryHnon C qS R1 R2 Q m

/-- Lazy `Hsig` lookup / sample on `R ≠ 0, Q ≠ 0`, recording a `TsigEntry` with
passive `checkTsig`. -/
noncomputable def redQueryHsig (qS : ℕ) (pk1 : E) (R : E) (repR : AlgRep (ZMod n))
    (Q : E) (m : M) :
    StateT (RedState n E X M) ProbComp (ZMod n) := do
  let dom : HsigDom X M := (C.x R, C.x Q, m)
  let st ← get
  match st.hsig.find? (fun p => decide (p.1 = dom)) with
  | some (_, e) => pure e
  | none => do
    let e ← monadLift ($ᵗ (ZMod n) : ProbComp (ZMod n))
    let matched := matchedTaggOf C st.taggs Q
    let formA := buildLinForm C pk1 qS st.taggs st.tnonInts st.tnons repR
    let formB := match matched with
      | none => LinForm.mkCanon (n := n) (D := HsigDom X M) 0 []
      | some tg => buildLinForm C pk1 qS st.taggs st.tnonInts st.tnons tg.repQ
    let bTsig := checkTsig C qS pk1 st.taggs st.tnonInts st.tnons st.hsig st.linForms
      dom R repR matched formA formB e
    let newForms := newTsigForms C qS pk1 st.taggs st.tnonInts st.tnons dom R matched formA formB e
    set { st with
      hsig := (dom, e) :: st.hsig
      tsigs := ⟨dom, R, Q, repR, e⟩ :: st.tsigs
      linForms := newForms ++ st.linForms
      bad := st.bad || bTsig }
    pure e

/-- Direct `Hsig` handler. -/
noncomputable def redOracleHsig (qS : ℕ) (pk1 : E) (R : E) (repR : AlgRep (ZMod n))
    (Q : E) (m : M) :
    StateT (RedState n E X M) ProbComp (ZMod n) := do
  if R = 0 || Q = 0 then
    pure 0
  else
    redQueryHsig C qS pk1 R repR Q m

/-- Round 1 `Sign(sid)` handler: consumes pre-allocated slot `j = st.nextSlot < qS` and
appends `[unit (1 + 2 j), unit (2 + 2 j)]` to `st.reps`. -/
def redOracleSign (qS : ℕ) (Xs : List E) (sid : ℕ) :
    StateT (RedState n E X M) ProbComp (Message Bool (AGM.Group n E)) := do
  let st ← get
  if sid ∈ st.usedSids then
    pure ⟨false, fun _ => []⟩
  else if st.nextSlot < qS then
    let j := st.nextSlot
    let len := 2 * qS + 1
    let R1 := (Xs[1 + 2 * j]?).getD 0
    let R2 := (Xs[2 + 2 * j]?).getD 0
    set { st with
      reps := st.reps ++ [AlgRep.unit len (1 + 2 * j), AlgRep.unit len (2 + 2 * j)]
      nextSlot := j + 1
      S := (sid, ⟨j, R1, R2⟩) :: st.S
      usedSids := sid :: st.usedSids }
    pure ⟨true, fun _ => [⟨R1⟩, ⟨R2⟩]⟩
  else
    pure ⟨false, fun _ => []⟩

/-- Round 2 `Sign'(sid, m, sizes, honestIdxs)` handler in `StateT RedState ProbComp`:
`Hagg` at every level, `Hnon'` for levels `d ≥ 1`, root `Hnon` and `Hsig` with the
representation of `R = R₁ + b₀ R₂` taken from the adversary's explanation. -/
noncomputable def redOracleSign' (qS : ℕ) (Xs : List E)
    (sid : ℕ) (m : M) (sizes honestIdxs : List ℕ)
    (q : Explained (ZMod n) (Request M) (AGM.Group n E)) :
    StateT (RedState n E X M) ProbComp (Option (ZMod n × ZMod n)) := do
  let st0 ← get
  match st0.S.find? (fun p => decide (p.1 = sid)) with
  | none => pure none
  | some (_, openS) => do
    let gs := q.value.groups ()
    let Λ := sizes.length
    let Ls := (List.range Λ).map (levelKeysOf sizes gs)
    let outs := (List.range Λ).map (levelOutOf sizes gs)
    let pk1 := (Xs[0]?).getD 0
    if !signPrimeShapeOK (n := n) pk1 sizes honestIdxs Ls then
      pure none
    else do
      let rLs := (List.range Λ).map fun d =>
        (List.range (sizes[d]?.getD 0)).map fun k =>
          AGM.flattenAt (2 * qS + 1) st0.reps q (levelOffset sizes d + 2 + k)
      let Qs ← (List.range Λ).mapM fun d =>
        ensureKeyList C qS pk1 ((Ls[d]?).getD []) ((rLs[d]?).getD [])
      if !(decide (∀ Q ∈ Qs, Q ≠ 0) && signPrimeChainOK honestIdxs Ls Qs) then
        pure none
      else do
        let bInts ← (List.range (Λ - 1)).mapM fun j =>
          let outj := (outs[j + 1]?).getD ⟨0, 0⟩
          redQueryHnonInt C qS outj.R1 outj.R2 ((Qs[j + 1]?).getD 0)
        let Q₀ := (Qs[0]?).getD 0
        let out₀ := (outs[0]?).getD ⟨0, 0⟩
        let b₀ ← redQueryHnon C qS out₀.R1 out₀.R2 Q₀ m
        let R' := out₀.R1 + b₀.val • out₀.R2
        let R := if R' = 0 then C.G else R'
        let repR := if R' = 0 then
            AlgRep.gen (2 * qS + 1)
          else
            (AGM.flattenAt (2 * qS + 1) st0.reps q (levelOffset sizes 0)).add
              ((AGM.flattenAt (2 * qS + 1) st0.reps q (levelOffset sizes 0 + 1)).smul b₀)
        let c ← redQueryHsig C qS pk1 R repR Q₀ m
        let bCheck := b₀ * bInts.prod
        let stNow ← get
        set { stNow with
          S := stNow.S.filter (fun p => p.1 ≠ sid)
          S' := (sid, ⟨openS.slot, Ls, m, outs, ⟨Q₀, 1, 0⟩, bCheck, R, c⟩) :: stNow.S'
          Q := (Ls, m) :: stNow.Q
          tprods := ⟨bCheck⟩ :: stNow.tprods }
        pure (some (bCheck, c))

/-- Round 3 `Sign''(sid)` handler: queries `AOMDL.queryDLog` on the embedded partial
signature representation for `primed.slot` and records the `SessionEq` with
`a = ∏ a_{1,d}` read from the frozen `Hagg` table. -/
noncomputable def redOracleSign'' (qS : ℕ) (pk1 : E) (sid : ℕ) :
    StateT (RedState n E X M) (OracleComp (AomdlFullSpec n E)) (Option (ZMod n)) := do
  let st ← get
  match st.S'.find? (fun p => decide (p.1 = sid)) with
  | none => pure none
  | some (_, primed) => do
    let aProd := ((List.range primed.tree.length).map fun d =>
      aggCoefOf st.hagg ((primed.tree[d]?).getD [])
        (honestKeyAt st.hagg pk1 primed.tree d)).prod
    let g := gOf C primed.ctx
    let evenR := C.hasEvenY primed.R
    let r := embedPartialSignRep qS primed.slot primed.bCheck primed.c
      aProd g primed.ctx.gacc evenR
    let ans ← monadLift (queryDLog (E := E) r)
    match ans with
    | none => pure none
    | some s => do
      let eq : SessionEq n :=
        ⟨primed.bCheck, primed.c, aProd, g, primed.ctx.gacc, evenR, s⟩
      set { st with
        S' := st.S'.filter (fun p => p.1 ≠ sid)
        slots := st.slots.set primed.slot (some eq) }
      pure (some s)

/-- Explained query handler for `adv.main` inside the reduction. -/
noncomputable def redHandler (qS : ℕ) (Xs : List E) :
    QueryImpl (explainedSpec (ZMod n) (AGM.Group n E) (Request M) (Reply n M))
      (StateT (RedState n E X M) (OracleComp (AomdlFullSpec n E))) where
  toFun q :=
    let pk1 := (Xs[0]?).getD 0
    let gs := q.value.groups ()
    show StateT (RedState n E X M) (OracleComp (AomdlFullSpec n E))
        (Message (Reply n M q.value.data) (AGM.Group n E)) from
      match q.value.data with
      | .random k =>
        liftRedProb do
          let v ← (monadLift (unifSpec.query k) :
            StateT (RedState n E X M) ProbComp (Fin (k + 1)))
          pure (plainReply v)
      | .hagg arity =>
        liftRedProb do
          let P := ((gs[0]?).getD 0).val
          let L := (List.range arity).map fun k => ((gs[k + 1]?).getD 0).val
          let st ← get
          let rL := (List.range arity).map fun k =>
            AGM.flattenAt (2 * qS + 1) st.reps q (k + 1)
          let v ← redOracleHagg C qS pk1 L rL P
          pure (plainReply v)
      | .hnonInt =>
        liftRedProb do
          let R1 := ((gs[0]?).getD 0).val
          let R2 := ((gs[1]?).getD 0).val
          let Q := ((gs[2]?).getD 0).val
          let b ← redOracleHnonInt C qS R1 R2 Q
          pure (plainReply b)
      | .hnon m =>
        liftRedProb do
          let R1 := ((gs[0]?).getD 0).val
          let R2 := ((gs[1]?).getD 0).val
          let Q := ((gs[2]?).getD 0).val
          let b ← redOracleHnon C qS R1 R2 Q m
          pure (plainReply b)
      | .hsig m =>
        liftRedProb do
          let R := ((gs[0]?).getD 0).val
          let Q := ((gs[1]?).getD 0).val
          let st ← get
          let repR := AGM.flattenAt (2 * qS + 1) st.reps q 0
          let c ← redOracleHsig C qS pk1 R repR Q m
          pure (plainReply c)
      | .sign sid =>
        liftRedProb (redOracleSign qS Xs sid)
      | .sign' sid m sizes honestIdxs =>
        liftRedProb do
          let res ← redOracleSign' C qS Xs sid m sizes honestIdxs q
          pure (plainReply res)
      | .sign'' sid => do
        let res ← redOracleSign'' C qS pk1 sid
        pure (plainReply res)

/-- Final verification step in `StateT RedState ProbComp` (mirroring `finishNested`). -/
noncomputable def redFinishProb (qS : ℕ) (pk1 : E)
    (out : Explained (ZMod n) (M × ZMod n × List ℕ) (AGM.Group n E)) :
    StateT (RedState n E X M) ProbComp (Bool × NForge n E M) := do
  let f := decodeForge out.value
  if !(decide (0 < f.levels.length) && decide (∀ L ∈ f.levels, L.length < n) &&
      decide (f.R ≠ 0)) then
    pure (false, f)
  else do
    let st0 ← get
    let sizes := out.value.data.2.2
    let repR := AGM.flattenAt (2 * qS + 1) st0.reps out 0
    let rLs := (List.range sizes.length).map fun d =>
      (List.range (sizes[d]?.getD 0)).map fun k =>
        AGM.flattenAt (2 * qS + 1) st0.reps out (1 + (sizes.take d).sum + k)
    let Qs ← (List.range f.levels.length).mapM fun d =>
      ensureKeyList C qS pk1 ((f.levels[d]?).getD []) ((rLs[d]?).getD [])
    if !(decide (∀ Q ∈ Qs, Q ≠ 0)) then
      pure (false, f)
    else do
      let _ ← redQueryHsig C qS pk1 f.R repR ((Qs[0]?).getD 0) f.m
      let st ← get
      pure (nestedWinBool C (challengeFinalRed st) (aggCoefFinalRed st) pk1 st.Q f, f)

/-- Core adversary execution and verification phase before post-forge `DLog` solving. -/
noncomputable def runCore (qS : ℕ) (Xs : List E)
    (adv : AlgebraicNestedAdversary n E M) :
    OracleComp (AomdlFullSpec n E) ((Bool × NForge n E M) × RedState n E X M) :=
  let pk1 := (Xs[0]?).getD 0
  (do
    let out ← simulateQ (redHandler C qS Xs) (adv.main (AGM.initial C.G pk1))
    liftRedProb (redFinishProb C qS pk1 out)).run (RedState.init qS)

/-- Combined forgery representation of a `TsigEntry` against the matched aggregate. -/
def tsigRepF (ts : TsigEntry n E X M) (tg : TaggEntry n E) : AlgRep (ZMod n) :=
  forgeRep ts.repR tg.repQ (C.hasEvenY ts.R) ts.e (signCoeff (C.hasEvenY tg.Q))

/-- Post-forge extraction step: look up the root aggregate entry and the `Hsig` entry of
an accepted forgery and run `Extraction.postForgeSolve`. -/
def postForgeExtract (qS : ℕ) (accepted : Bool) (f : NForge n E M)
    (st : RedState n E X M) :
    OracleComp (AomdlFullSpec n E) (List (ZMod n)) :=
  if !accepted then
    pure []
  else
    match f.levels.head? with
    | none => pure []
    | some L₀ =>
      match st.taggs.find? (fun tg => decide (tg.L = L₀)) with
      | none => pure []
      | some tgStar =>
        match st.tsigs.find?
            (fun ts => decide (ts.dom = (C.x f.R, C.x tgStar.Q, f.m))) with
        | none => pure []
        | some tsStar =>
          postForgeSolve (E := E) qS f.s (tsigRepF C tsStar tgStar) st.slots

/-- **Nested EUF-CMA to interactive AOMDL reduction** (single pass). -/
noncomputable def agmReduction (qS : ℕ) (adv : AlgebraicNestedAdversary n E M) :
    InteractiveAdversary n E where
  main := do
    let Xs ← (List.range (2 * qS + 1)).mapM fun _ => queryCh (n := n) (E := E)
    let ((accepted, f), st) ← runCore C qS Xs adv
    postForgeExtract C qS accepted f st

end Handlers

end Taproot.NestedEUF.Reduction
