import Taproot.MuSig2EUF.Guards
import VCVio.OracleComp.QueryTracking.QueryBound

open OracleComp OracleSpec GroupModel.Interaction

/-!
# Reduction state and step handlers (`agmReduction`, Theorem 2)

Defines `RedState`, `toEufState`, the lazy random-oracle and concurrent signing
step handlers (`redOracleHaggProb`, `redOracleHnonProb`, `redOracleHsigProb`,
`redOracleSignProb`, `redOracleSign'Prob`, `redOracleSign''`, `redHandler`,
`redFinishProb`), `runCore`, `postForgeExtract`, and `agmReduction`.
-/

namespace Taproot.MuSig2EUF.Reduction

open Curve BIP340 DLC MuSig2 MuSig2Security
open AOMDL (AlgRep Wins winsBool InteractiveState interactiveWinsBool
  AomdlFullSpec queryCh queryDLog oracleCh oracleDLog aomdlHandler
  InteractiveAdversary aomdlInteractiveExperiment interactiveAdvantage)
open Extraction (SessionEq signCoeff forgeRep embedPartialSignRep NonDeg postForgeSolve)

/-! ## Re-exports of 3-slot simulation helpers -/

export Extraction (partialSignRep simulate_sign_dlog_eq)

/-! ## Reduction state and state projection to `EufState` -/

/-- Open Round-1 session in the reduction: pre-allocated slot index `j < qS`
and its challenge nonce points `(R₁, R₂)`. -/
structure OpenRedSession (E : Type) where
  slot : ℕ
  R1 : E
  R2 : E

/-- Primed Round-2 session in the reduction awaiting `Sign''`. -/
structure PrimedRedSession (n : ℕ) (E M : Type) where
  slot : ℕ
  L : List E
  m : M
  sess : Session n E
  pubs : List (PubSigner E)
  ctx : KeyAggCtx n E

/-- Private state of `agmReduction` during the execution of `adv.main`. -/
structure RedState (n : ℕ) (E X M : Type) where
  reps : List (AlgRep (ZMod n))
  nextSlot : ℕ
  S : List (ℕ × OpenRedSession E)
  S' : List (ℕ × PrimedRedSession n E M)
  usedSids : List ℕ
  Q : List (List E × M)
  hagg : List (HaggDom E × ZMod n)
  hnon : List (HnonDom E X M × ZMod n)
  hsig : List (HsigDom X M × ZMod n)
  taggs : List (Guards.TaggEntry n E X M)
  tnons : List (Guards.TnonEntry n E M)
  tsigs : List (Guards.TsigEntry n E X M)
  linForms : List (Guards.LinForm (HsigDom X M) n)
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
  hnon := []
  hsig := []
  taggs := []
  tnons := []
  tsigs := []
  linForms := []
  slots := List.replicate qS none
  bad := false

/-- Project an `OpenRedSession` to `OpenSession` given challenge secrets `xs`. -/
def toOpenSession {n : ℕ} {E : Type} (xs : List (ZMod n))
    (os : OpenRedSession E) : OpenSession n :=
  ⟨(xs[1 + 2 * os.slot]?).getD 0, (xs[2 + 2 * os.slot]?).getD 0⟩

/-- Project a `PrimedRedSession` to `PrimedSession` given challenge secrets `xs`. -/
def toPrimedSession {n : ℕ} {E M : Type} (xs : List (ZMod n))
    (ps : PrimedRedSession n E M) : PrimedSession n E M :=
  ⟨ps.L, ps.m, ps.sess, ps.pubs,
    (xs[1 + 2 * ps.slot]?).getD 0, (xs[2 + 2 * ps.slot]?).getD 0, ps.ctx⟩

/-- Pure erasure from `(xs, RedState)` to the EUF-CMA challenger's `EufState`. -/
def toEufState {n : ℕ} {E X M : Type} (xs : List (ZMod n))
    (st : RedState n E X M) : EufState n E X M where
  sk1 := (xs[0]?).getD 0
  S := st.S.map fun p => (p.1, toOpenSession xs p.2)
  S' := st.S'.map fun p => (p.1, toPrimedSession xs p.2)
  usedSids := st.usedSids
  Q := st.Q
  hagg := st.hagg
  hnon := st.hnon
  hsig := st.hsig

/-! ## Lifting `StateT RedState ProbComp` into `AomdlFullSpec` -/

section SimHelpers

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]

instance : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩

/-- Lift a `StateT (RedState n E X M) ProbComp` step into the interactive AOMDL
oracle monad (`unifSpec` sub-spec of `AomdlFullSpec`). -/
def liftRedProb {α : Type} (m : StateT (RedState n E X M) ProbComp α) :
    StateT (RedState n E X M) (OracleComp (AomdlFullSpec n E)) α :=
  fun st => liftComp (m.run st) (AomdlFullSpec n E)

omit [Fact n.Prime] [AddCommGroup E] in
@[simp] theorem run_liftRedProb {α : Type}
    (m : StateT (RedState n E X M) ProbComp α) (st : RedState n E X M) :
    (liftRedProb m).run st = liftComp (m.run st) (AomdlFullSpec n E) := rfl

/-- Simulating any `liftComp mx` under `aomdlHandler C` runs `mx` in `ProbComp`
without modifying `aomdlSt`. -/
theorem simulate_liftComp_aomdl (C : Curve n E X) {α : Type} (mx : ProbComp α)
    (aomdlSt : InteractiveState n) :
    (simulateQ (aomdlHandler C) (liftComp mx (AomdlFullSpec n E))).run aomdlSt =
      (·, aomdlSt) <$> mx := by
  induction mx using OracleComp.inductionOn with
  | pure a =>
    simp
  | query_bind k next ih =>
    have hq :
        (simulateQ (aomdlHandler C)
          (liftM (unifSpec.query k) :
            OracleComp (AomdlFullSpec n E) (unifSpec.Range k))).run aomdlSt =
          (·, aomdlSt) <$> (liftM (unifSpec.query k) : ProbComp (unifSpec.Range k)) := by
      change (simulateQ (aomdlHandler C)
        (liftM ((AomdlFullSpec n E).query (.inl k)) :
          OracleComp (AomdlFullSpec n E) (unifSpec.Range k))).run aomdlSt = _
      rw [simulateQ_query]
      simp [aomdlHandler, OracleQuery.input_query, OracleQuery.cont_query,
        StateT.run_monadLift]
    simp only [liftComp_bind, liftComp_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, simulateQ_bind,
      StateT.run_bind, hq, bind_map_left, map_bind]
    exact bind_congr ih

/-- Simulating `liftRedProb m` under `aomdlHandler C` runs `m.run st` directly in
`ProbComp` and leaves `aomdlSt` unchanged. -/
@[simp] theorem simulate_liftRedProb (C : Curve n E X) {α : Type}
    (m : StateT (RedState n E X M) ProbComp α)
    (st : RedState n E X M) (aomdlSt : InteractiveState n) :
    (simulateQ (aomdlHandler C) ((liftRedProb m).run st)).run aomdlSt =
      (·, aomdlSt) <$> m.run st :=
  simulate_liftComp_aomdl C (m.run st) aomdlSt

private theorem simulate_queryCh_one (C : Curve n E X) (aomdlSt : InteractiveState n) :
    (simulateQ (aomdlHandler C) (queryCh (n := n) (E := E))).run aomdlSt =
      (fun x => (C.mulG x, { aomdlSt with xs := aomdlSt.xs ++ [x] })) <$>
        ($ᵗ (ZMod n) : ProbComp (ZMod n)) := by
  simp [queryCh, aomdlHandler, oracleCh, StateT.run_bind, StateT.run_get,
    StateT.run_set, StateT.run_map, StateT.run_monadLift, monadLift_self]

/-- Simulating `k` consecutive `queryCh` calls from `aomdlSt` appends `k` uniform
scalars to `aomdlSt.xs` and returns their curve points `ys.map C.mulG`. -/
theorem simulate_queryCh_replicate (C : Curve n E X) :
    ∀ (k : ℕ) (aomdlSt : InteractiveState n),
      (simulateQ (aomdlHandler C)
          ((List.range k).mapM fun _ => queryCh (n := n) (E := E))).run aomdlSt =
        (fun ys => (ys.map C.mulG, { aomdlSt with xs := aomdlSt.xs ++ ys })) <$>
          ((List.range k).mapM fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n)))
  | 0, aomdlSt => by simp
  | k + 1, aomdlSt => by
    rw [List.range_succ, List.mapM_append, List.mapM_append]
    simp only [simulateQ_bind, StateT.run_bind, List.mapM_cons, List.mapM_nil,
      bind_pure_comp, Functor.map_map, map_bind]
    rw [simulate_queryCh_replicate C k aomdlSt, bind_map_left]
    apply bind_congr
    intro ys
    simp only [simulate_queryCh_one, bind_map_left,
      simulateQ_pure, StateT.run_pure, map_pure,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

end SimHelpers

/-! ## Step handlers of `agmReduction` -/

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
noncomputable def redQueryHaggProb (dom : HaggDom E) :
    StateT (RedState n E X M) ProbComp (ZMod n) := do
  let st ← get
  match st.hagg.find? (fun p => decide (p.1 = dom)) with
  | some (_, v) => pure v
  | none => do
    let v ← monadLift ($ᵗ (ZMod n) : ProbComp (ZMod n))
    set { st with hagg := (dom, v) :: st.hagg }
    pure v

/-- Initialize `< n` key list `L` in `hagg` (matching `Fig. 9` batch initialization)
and passively record `TaggEntry` + `checkTagg` if `L` is fresh. -/
noncomputable def ensureKeyListProb (qS : ℕ) (pk1 : E) (L : List E)
    (rL : List (AlgRep (ZMod n))) :
    StateT (RedState n E X M) ProbComp E := do
  let st0 ← get
  let wasFresh := decide (L ∉ st0.taggs.map (·.L))
  let coefs ← L.mapM fun P' => redQueryHaggProb (n := n) (X := X) (M := M) (L, P')
  let Qpt := (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L coefs).sum
  if wasFresh then
    let st1 ← get
    let repQ := Guards.repQOf (2 * qS + 1) pk1 L rL coefs
    let aHonest := aggCoefOf st1.hagg L pk1
    let formB := Guards.buildLinForm C qS st0.taggs st0.tnons repQ
    let bTagg := Guards.checkTagg C pk1 st0.taggs st0.tnons st0.tsigs st0.hsig L Qpt formB
    let tgNew := Guards.mkTaggEntry C qS st0.taggs st0.tnons L Qpt repQ aHonest
    set { st1 with
      taggs := tgNew :: st0.taggs
      linForms := if pk1 ∈ L then formB :: st0.linForms else st0.linForms
      bad := st0.bad || bTagg }
    pure Qpt
  else
    pure Qpt

/-- Direct `Hagg` handler in `StateT RedState ProbComp`. -/
noncomputable def redOracleHaggProb (qS : ℕ) (pk1 : E) (L : List E)
    (rL : List (AlgRep (ZMod n))) (P : E) :
    StateT (RedState n E X M) ProbComp (ZMod n) := do
  if L.length < n then
    let _ ← ensureKeyListProb C qS pk1 L rL
    redQueryHaggProb (n := n) (X := X) (M := M) (L, P)
  else
    redQueryHaggProb (n := n) (X := X) (M := M) (L, P)

/-- Lazy `Hnon` lookup / sample on `Q ≠ 0`, passively recording `TnonEntry` + `checkTnon`. -/
noncomputable def redQueryHnonProb (qS : ℕ) (R1 R2 Q : E) (m : M) :
    StateT (RedState n E X M) ProbComp (ZMod n) := do
  let dom : HnonDom E X M := (R1, R2, C.x Q, m)
  let st ← get
  match st.hnon.find? (fun p => decide (p.1 = dom)) with
  | some (_, b) => pure b
  | none => do
    let b ← monadLift ($ᵗ (ZMod n) : ProbComp (ZMod n))
    let bTnon := Guards.checkTnon C qS st.taggs st.tnons st.tsigs b
    let tnNew : Guards.TnonEntry n E M := ⟨R1, R2, Q, m, b⟩
    set { st with
      hnon := (dom, b) :: st.hnon
      tnons := tnNew :: st.tnons
      bad := st.bad || bTnon }
    pure b

/-- Direct `Hnon` handler in `StateT RedState ProbComp`. -/
noncomputable def redOracleHnonProb (qS : ℕ) (R1 R2 Q : E) (m : M) :
    StateT (RedState n E X M) ProbComp (ZMod n) := do
  if Q = 0 then
    pure 0
  else
    redQueryHnonProb C qS R1 R2 Q m

/-- Lazy `Hsig` lookup / sample on `R ≠ 0, Q ≠ 0`, passively recording
`TsigEntry` + `checkTsig`. -/
noncomputable def redQueryHsigProb (qS : ℕ) (pk1 : E) (R : E)
    (repR : AlgRep (ZMod n)) (Q : E) (m : M) :
    StateT (RedState n E X M) ProbComp (ZMod n) := do
  let dom : HsigDom X M := (C.x R, C.x Q, m)
  let st ← get
  match st.hsig.find? (fun p => decide (p.1 = dom)) with
  | some (_, e) => pure e
  | none => do
    let e ← monadLift ($ᵗ (ZMod n) : ProbComp (ZMod n))
    let matched := Guards.matchedTaggOf C st.taggs Q
    let formA := Guards.buildLinForm C qS st.taggs st.tnons repR
    let bTsig := Guards.checkTsig C qS pk1 st.tnons st.hsig st.linForms
      dom R repR matched formA e
    let tsNew := Guards.mkTsigEntry C qS st.taggs st.tnons dom R Q repR e
    let newForms := Guards.newTsigForms C pk1 dom R matched formA e
    set { st with
      hsig := (dom, e) :: st.hsig
      tsigs := tsNew :: st.tsigs
      linForms := newForms ++ st.linForms
      bad := st.bad || bTsig }
    pure e

/-- Direct `Hsig` handler in `StateT RedState ProbComp`. -/
noncomputable def redOracleHsigProb (qS : ℕ) (pk1 : E) (R : E)
    (repR : AlgRep (ZMod n)) (Q : E) (m : M) :
    StateT (RedState n E X M) ProbComp (ZMod n) := do
  if R = 0 || Q = 0 then
    pure 0
  else
    redQueryHsigProb C qS pk1 R repR Q m

/-- Round-1 `Sign(sid)` handler: consumes pre-allocated slot `j = st.nextSlot < qS`
and appends `[unit len (1 + 2*j), unit len (2 + 2*j)]` to `st.reps`. -/
def redOracleSignProb (qS : ℕ) (Xs : List E) (sid : ℕ) :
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

/-- Representation of `sumR1` in `Sign'` for slot `slot`. -/
def signPrimeRepSum1 (qS slot numKeys honestIdx : ℕ)
    (reps : List (AlgRep (ZMod n)))
    (q : Explained (ZMod n) (Request M) (AGM.Group n E)) : AlgRep (ZMod n) :=
  let len := 2 * qS + 1
  AGM.sumReps len ((List.range numKeys).map fun k =>
    if k = honestIdx then
      AlgRep.unit len (1 + 2 * slot)
    else
      AGM.flattenAt len reps q (numKeys + 2 * k))

/-- Representation of `sumR2` in `Sign'` for slot `slot`. -/
def signPrimeRepSum2 (qS slot numKeys honestIdx : ℕ)
    (reps : List (AlgRep (ZMod n)))
    (q : Explained (ZMod n) (Request M) (AGM.Group n E)) : AlgRep (ZMod n) :=
  let len := 2 * qS + 1
  AGM.sumReps len ((List.range numKeys).map fun k =>
    if k = honestIdx then
      AlgRep.unit len (2 + 2 * slot)
    else
      AGM.flattenAt len reps q (numKeys + 2 * k + 1))

/-- Round-2 `Sign'(sid, m, numKeys, honestIdx)` handler in `StateT RedState ProbComp`. -/
noncomputable def redOracleSign'Prob (qS : ℕ) (Xs : List E)
    (sid : ℕ) (m : M) (numKeys honestIdx : ℕ)
    (q : Explained (ZMod n) (Request M) (AGM.Group n E)) :
    StateT (RedState n E X M) ProbComp (Option (ZMod n × ZMod n)) := do
  let st0 ← get
  match st0.S.find? (fun p => decide (p.1 = sid)) with
  | none => pure none
  | some (_, openS) => do
    let gs := q.value.groups ()
    let L := (List.range numKeys).map fun k => ((gs[k]?).getD 0).val
    let pk1 := (Xs[0]?).getD 0
    if !(decide (numKeys < n) && decide (honestIdx < numKeys) &&
        decide (L[honestIdx]? = some pk1)) then
      pure none
    else do
      let honest : PubSigner E := ⟨pk1, openS.R1, openS.R2⟩
      let pubs := decodeSignPrimePubs numKeys honestIdx L honest gs
      let rL := (List.range numKeys).map fun k =>
        AGM.flattenAt (2 * qS + 1) st0.reps q k
      let Qpt ← ensureKeyListProb C qS pk1 L rL
      if Qpt = 0 then
        pure none
      else do
        let ctx : KeyAggCtx n E := ⟨Qpt, 1, 0⟩
        let sumR1 := (pubs.map (·.R₁)).sum
        let sumR2 := (pubs.map (·.R₂)).sum
        let b ← redQueryHnonProb C qS sumR1 sumR2 ctx.Q m
        let R' := aggNonce pubs b (0 : E)
        let R := if R' = 0 then C.G else R'
        let repSum1 := signPrimeRepSum1 qS openS.slot numKeys honestIdx st0.reps q
        let repSum2 := signPrimeRepSum2 qS openS.slot numKeys honestIdx st0.reps q
        let repR := if R' = 0 then
            AlgRep.gen (2 * qS + 1)
          else
            repSum1.add (repSum2.smul b)
        let e ← redQueryHsigProb C qS pk1 R repR ctx.Q m
        let sess : Session n E := ⟨b, R, e⟩
        let stNow ← get
        set { stNow with
          S := stNow.S.filter (fun p => p.1 ≠ sid)
          S' := (sid, ⟨openS.slot, L, m, sess, pubs, ctx⟩) :: stNow.S'
          Q := (L, m) :: stNow.Q }
        pure (some (b, e))

/-- Round-3 `Sign''(sid)` handler: queries `AOMDL.queryDLog` on the embedded
partial-signature representation for `primed.slot` and records `SessionEq`. -/
def redOracleSign'' (qS : ℕ) (pk1 : E) (sid : ℕ) :
    StateT (RedState n E X M) (OracleComp (AomdlFullSpec n E)) (Option (ZMod n)) := do
  let st ← get
  match st.S'.find? (fun p => decide (p.1 = sid)) with
  | none => pure none
  | some (_, primed) => do
    let a := aggCoefOf st.hagg primed.L pk1
    let g := gOf C primed.ctx
    let evenR := C.hasEvenY primed.sess.R
    let r := embedPartialSignRep qS primed.slot primed.sess.b primed.sess.e
      a g primed.ctx.gacc evenR
    let ans ← monadLift (queryDLog (E := E) r)
    match ans with
    | none => pure none
    | some s => do
      let eq : SessionEq n :=
        ⟨primed.sess.b, primed.sess.e, a, g, primed.ctx.gacc, evenR, s⟩
      set { st with
        S' := st.S'.filter (fun p => p.1 ≠ sid)
        slots := st.slots.set primed.slot (some eq) }
      pure (some s)

/-- Explained query handler for `adv.main` inside `agmReduction`. -/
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
          let v ← redOracleHaggProb C qS pk1 L rL P
          pure (plainReply v)
      | .hnon m =>
        liftRedProb do
          let R1 := ((gs[0]?).getD 0).val
          let R2 := ((gs[1]?).getD 0).val
          let Q := ((gs[2]?).getD 0).val
          let b ← redOracleHnonProb C qS R1 R2 Q m
          pure (plainReply b)
      | .hsig m =>
        liftRedProb do
          let R := ((gs[0]?).getD 0).val
          let Q := ((gs[1]?).getD 0).val
          let st ← get
          let repR := AGM.flattenAt (2 * qS + 1) st.reps q 0
          let c ← redOracleHsigProb C qS pk1 R repR Q m
          pure (plainReply c)
      | .sign sid =>
        liftRedProb (redOracleSignProb qS Xs sid)
      | .sign' sid m numKeys honestIdx =>
        liftRedProb do
          let res ← redOracleSign'Prob C qS Xs sid m numKeys honestIdx q
          pure (plainReply res)
      | .sign'' sid => do
        let res ← redOracleSign'' C qS pk1 sid
        pure (plainReply res)

/-- Final verification step in `StateT RedState ProbComp` (mirroring `finishEuf`). -/
noncomputable def redFinishProb (qS : ℕ) (pk1 : E)
    (out : Explained (ZMod n) (M × ZMod n) (AGM.Group n E)) :
    StateT (RedState n E X M) ProbComp (Bool × EufForge n E M) := do
  let f := decodeExplainedForge out
  if !(decide (f.L.length < n) && decide (f.R ≠ 0)) then
    pure (false, f)
  else do
    let st0 ← get
    let repR := AGM.flattenAt (2 * qS + 1) st0.reps out 0
    let rL := (List.range f.L.length).map fun k =>
      AGM.flattenAt (2 * qS + 1) st0.reps out (k + 1)
    let Qpt ← ensureKeyListProb C qS pk1 f.L rL
    if Qpt = 0 then
      pure (false, f)
    else do
      let _ ← redQueryHsigProb C qS pk1 f.R repR Qpt f.m
      let st ← get
      let accepted := eufWinBool C (challengeFinalRed st) (aggCoefFinalRed st) pk1 st.Q f
      pure (accepted, f)

/-- Core adversary execution + verification phase before post-forge `DLog` solving. -/
noncomputable def runCore (qS : ℕ) (Xs : List E)
    (adv : AlgebraicEufAdversary n E M) :
    OracleComp (AomdlFullSpec n E) ((Bool × EufForge n E M) × RedState n E X M) :=
  let pk1 := (Xs[0]?).getD 0
  (do
    let out ← simulateQ (redHandler C qS Xs) (adv.main (AGM.initial C.G pk1))
    liftRedProb (redFinishProb C qS pk1 out)).run (RedState.init qS)

/-- Post-forge extraction step: look up `(tgStar, tsStar)` for an accepted forge `f`
and run `Extraction.postForgeSolve`. -/
def postForgeExtract (qS : ℕ) (accepted : Bool) (f : EufForge n E M)
    (st : RedState n E X M) :
    OracleComp (AomdlFullSpec n E) (List (ZMod n)) :=
  if !accepted then
    pure []
  else
    match st.taggs.find? (fun tg => decide (tg.L = f.L)) with
    | none => pure []
    | some tgStar =>
      match st.tsigs.find?
          (fun ts => decide (ts.dom = (C.x f.R, C.x tgStar.Q, f.m))) with
      | none => pure []
      | some tsStar =>
        postForgeSolve (E := E) qS f.s (Guards.tsigRepF C tsStar tgStar) st.slots

/-- **Full single-pass EUF-CMA → Interactive AOMDL reduction** (`Theorem 2`). -/
noncomputable def agmReduction (qS : ℕ) (adv : AlgebraicEufAdversary n E M) :
    InteractiveAdversary n E where
  main := do
    let Xs ← (List.range (2 * qS + 1)).mapM fun _ => queryCh (n := n) (E := E)
    let ((accepted, f), st) ← runCore C qS Xs adv
    postForgeExtract C qS accepted f st

end Handlers

end Taproot.MuSig2EUF.Reduction
