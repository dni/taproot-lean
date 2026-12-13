import Taproot.MuSig2EUF
import Taproot.NestedMuSig2

open OracleComp OracleSpec GroupModel.Interaction

/-!
# NestedMuSig2 EUF-CMA game (ePrint 2026/223 Fig. 1; RootFresh win) with ν = 2

Executable EUF-CMA game for NestedMuSig2 with **ν = 2**, one honest signer and a
cosigner tree controlled by the adversary, sealed behind `OracleSpec` and
`simulateQ` exactly as in the flat game `Taproot.MuSig2EUF`.

* The adversary chooses a tree of depth `Λ ≤ D` only at `Sign'` time. Level `d`
  (`0` is the root, `Λ - 1` holds the honest signer's key `pk*`) contributes an
  internal aggregate nonce `out_d = (R₁, R₂)` and a key list `L_d`. The entry at
  `honestIdx_d` in `L_d` is the honest side's key: `pk*` at depth `Λ - 1` and the
  aggregate of `L_{d+1}` above it.
* The game derives `a_{1,d}`, the intermediate nonce hashes `b_d` (`d ≥ 1`, no
  message), the root nonce hash `b_0` (with the message), `c`, `č = c ∏ a_{1,d}` and
  `b̌ = ∏ b_d`, and answers the honest partial signature
  `s = ±(k₁ + b̌ k₂) + č g gacc x*` through `Sign''` (reusing Phase A's
  `NestedMuSig2.partialSign`).
* As in the flat game, the second round is split in `Sign'` (hash evaluation and
  freshness bookkeeping) and `Sign''` (honest partial signature).
* Modeling choice: the intermediate nonce hash is uniform in `ℤ_n` (the paper uses
  `ℤ_n^*`); a zero value is covered by the bad events of the proof.
-/

namespace Taproot.NestedEUF

open Curve BIP340 DLC MuSig2 MuSig2Security
open Taproot.MuSig2EUF (HaggDom HnonDom HsigDom OpenSession plainReply aggCoefOf)
open Taproot.NestedMuSig2 (AggNonce NestedSession)

/-! ## Domains, requests, and session bookkeeping -/

/-- Intermediate nonce-coefficient RO domain: `(Σ R₁, Σ R₂, x(Q_d))` (no message). -/
abbrev HnonIntDom (E X : Type) := E × E × X

/-- Session after `Sign'`: tree, message, aggregate nonces, the honest side's key at each
level, the stored session values `(ctx, b̌, R, c)`, and the honest secret nonces until
`Sign''`. The key coefficient product `∏ a_{1,d}` is read from the frozen `Hagg` table at
`Sign''` time (lazy random oracles never change an assigned entry), using the honest side's
key at each level: `pk*` at the deepest level and the aggregate of the level below
otherwise. -/
structure PrimedSession (n : ℕ) (E M : Type) where
  tree : List (List E)
  m : M
  outs : List (AggNonce E)
  ctx : KeyAggCtx n E
  bCheck : ZMod n
  R : E
  c : ZMod n
  k₁ : ZMod n
  k₂ : ZMod n

/-- Private nested EUF challenger state. -/
structure NState (n : ℕ) (E X M : Type) where
  sk1 : ZMod n
  /-- Sessions that completed `Sign` but not yet `Sign'`. -/
  S : List (ℕ × OpenSession n)
  /-- Sessions that completed `Sign'` but not yet `Sign''`. -/
  S' : List (ℕ × PrimedSession n E M)
  /-- All session identifiers ever opened by `Sign`. -/
  usedSids : List ℕ
  /-- Trees and messages completed through `Sign'` (freshness set `Q`). -/
  Q : List (List (List E) × M)
  hagg : List (HaggDom E × ZMod n)
  hnonInt : List (HnonIntDom E X × ZMod n)
  hnon : List (HnonDom E X M × ZMod n)
  hsig : List (HsigDom X M × ZMod n)

/-- Initial challenger state for honest secret key `sk1`. -/
def NState.init {n : ℕ} {E X M : Type} (sk1 : ZMod n) : NState n E X M :=
  ⟨sk1, [], [], [], [], [], [], [], []⟩

/-- Plain query tags for the nested EUF-CMA game. Group arguments travel in
`GroupModel.Interaction.Message.groups`:
* `hagg arity`: `groups ()` carries `P :: L`.
* `hnonInt`: `groups ()` carries `[R₁, R₂, Q]`.
* `hnon m`: `groups ()` carries `[R₁, R₂, Q]`.
* `hsig m`: `groups ()` carries `[R, Q]`.
* `sign sid`: no group inputs, reply carries `[R₁, R₂]` when `true`.
* `sign' sid m sizes honestIdxs`: for each level `d < sizes.length`, in order, the block
  `out_d.R₁, out_d.R₂, L_d[0], …, L_d[sizes[d] - 1]`; `honestIdxs[d]` is the position of
  the honest side's key in `L_d`.
* `sign'' sid`: no group inputs, replies `Option (ZMod n)`. -/
inductive Request (M : Type) where
  | random (k : ℕ)
  | hagg (arity : ℕ)
  | hnonInt
  | hnon (m : M)
  | hsig (m : M)
  | sign (sid : ℕ)
  | sign' (sid : ℕ) (m : M) (sizes : List ℕ) (honestIdxs : List ℕ)
  | sign'' (sid : ℕ)

/-- Reply types for `Request M`. -/
def Reply (n : ℕ) (M : Type) : Request M → Type
  | .random k => Fin (k + 1)
  | .hagg _ => ZMod n
  | .hnonInt => ZMod n
  | .hnon _ => ZMod n
  | .hsig _ => ZMod n
  | .sign _ => Bool
  | .sign' _ _ _ _ => Option (ZMod n × ZMod n)
  | .sign'' _ => Option (ZMod n)

/-- Query budget predicate: Round-1 `Sign` queries. -/
def isSignQuery {n : ℕ} {E M : Type}
    (q : Explained (ZMod n) (Request M) (AGM.Group n E)) : Bool :=
  match q.value.data with
  | .sign _ => true
  | _ => false

/-- Query budget predicate: Round-2 `Sign'` queries. -/
def isSignPrimeQuery {n : ℕ} {E M : Type}
    (q : Explained (ZMod n) (Request M) (AGM.Group n E)) : Bool :=
  match q.value.data with
  | .sign' _ _ _ _ => true
  | _ => false

/-- Query budget predicate: direct random-oracle queries. -/
def isRoQuery {n : ℕ} {E M : Type}
    (q : Explained (ZMod n) (Request M) (AGM.Group n E)) : Bool :=
  match q.value.data with
  | .hagg _ | .hnonInt | .hnon _ | .hsig _ => true
  | _ => false

/-! ## Tree layout in the flattened group list -/

section Layout

variable {n : ℕ} {E : Type} [AddCommGroup E]

/-- Start of level `d`'s block in the flattened `sign'` group list. -/
def levelOffset (sizes : List ℕ) (d : ℕ) : ℕ :=
  ((sizes.take d).map (· + 2)).sum

/-- The key list `L_d` read from the flattened group list. -/
def levelKeysOf (sizes : List ℕ) (gs : List (AGM.GroupElem n E)) (d : ℕ) : List E :=
  (List.range (sizes[d]?.getD 0)).map fun k =>
    ((gs[levelOffset sizes d + 2 + k]?).getD ⟨0⟩ : AGM.GroupElem n E).val

/-- The internal aggregate nonce `out_d = (R₁, R₂)` read from the flattened group list. -/
def levelOutOf (sizes : List ℕ) (gs : List (AGM.GroupElem n E)) (d : ℕ) : AggNonce E :=
  ⟨((gs[levelOffset sizes d]?).getD ⟨0⟩ : AGM.GroupElem n E).val,
    ((gs[levelOffset sizes d + 1]?).getD ⟨0⟩ : AGM.GroupElem n E).val⟩

/-- Candidate forge `(tree, R, m, s)` decoded from the adversary's final message. -/
structure NForge (n : ℕ) (E M : Type) where
  levels : List (List E)
  R : E
  m : M
  s : ZMod n

/-- Decode the adversary's final AGM message into an `NForge`. The group list carries
`R` at index `0`, followed by `L_0, …, L_{Λ-1}` back to back, with `sizes` in the data. -/
def decodeForge {M : Type} (out : Message (M × ZMod n × List ℕ) (AGM.Group n E)) :
    NForge n E M :=
  let gs := out.groups ()
  let sizes := out.data.2.2
  { levels := (List.range sizes.length).map fun d =>
      (List.range (sizes[d]?.getD 0)).map fun k =>
        ((gs[1 + (sizes.take d).sum + k]?).getD ⟨0⟩ : AGM.GroupElem n E).val
    R := ((gs[0]?).getD ⟨0⟩ : AGM.GroupElem n E).val
    m := out.data.1
    s := out.data.2.1 }

end Layout

/-! ## Lazy random oracles and signing handlers -/

section Game

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

/-- Aggregate `Σ aᵢ • Pᵢ` of a key list against coefficients. -/
def aggPoint (L : List E) (coefs : List (ZMod n)) : E :=
  (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L coefs).sum

/-- Lazy `Hagg` lookup / sample on a single `(L, P)` entry. -/
noncomputable def queryHagg (dom : HaggDom E) :
    StateT (NState n E X M) ProbComp (ZMod n) := do
  let st ← get
  match st.hagg.find? (fun p => decide (p.1 = dom)) with
  | some (_, v) => pure v
  | none => do
    let v ← monadLift ($ᵗ (ZMod n) : ProbComp (ZMod n))
    set { st with hagg := (dom, v) :: st.hagg }
    pure v

/-- Lazy intermediate `Hnon'` lookup / sample. -/
noncomputable def queryHnonInt (dom : HnonIntDom E X) :
    StateT (NState n E X M) ProbComp (ZMod n) := do
  let st ← get
  match st.hnonInt.find? (fun p => decide (p.1 = dom)) with
  | some (_, v) => pure v
  | none => do
    let v ← monadLift ($ᵗ (ZMod n) : ProbComp (ZMod n))
    set { st with hnonInt := (dom, v) :: st.hnonInt }
    pure v

/-- Lazy root `Hnon` lookup / sample. -/
noncomputable def queryHnon (dom : HnonDom E X M) :
    StateT (NState n E X M) ProbComp (ZMod n) := do
  let st ← get
  match st.hnon.find? (fun p => decide (p.1 = dom)) with
  | some (_, v) => pure v
  | none => do
    let v ← monadLift ($ᵗ (ZMod n) : ProbComp (ZMod n))
    set { st with hnon := (dom, v) :: st.hnon }
    pure v

/-- Lazy `Hsig` lookup / sample. -/
noncomputable def queryHsig (dom : HsigDom X M) :
    StateT (NState n E X M) ProbComp (ZMod n) := do
  let st ← get
  match st.hsig.find? (fun p => decide (p.1 = dom)) with
  | some (_, v) => pure v
  | none => do
    let v ← monadLift ($ᵗ (ZMod n) : ProbComp (ZMod n))
    set { st with hsig := (dom, v) :: st.hsig }
    pure v

/-- Frozen `aggCoef` from `NState`. -/
def aggCoefFinal (st : NState n E X M) : List E → E → ZMod n :=
  aggCoefOf st.hagg

/-- Frozen `challenge` from `NState`. -/
def challengeFinal (st : NState n E X M) : X → X → M → ZMod n :=
  fun r q m =>
    match st.hsig.find? (fun p => decide (p.1 = (r, q, m))) with
    | some (_, v) => v
    | none => 0

/-- Direct `Hagg` oracle handler: batch-initializes all `(L, P')` for `P' ∈ L`
(in `L`-order) when `L.length < n` before returning `Hagg(L, P)`. -/
noncomputable def oracleHagg (L : List E) (P : E) :
    StateT (NState n E X M) ProbComp (ZMod n) := do
  if L.length < n then
    let _ ← L.mapM fun P' => queryHagg (X := X) (M := M) (L, P')
    queryHagg (X := X) (M := M) (L, P)
  else
    queryHagg (X := X) (M := M) (L, P)

/-- Direct intermediate `Hnon'` oracle handler (x-only `Q` requires `Q ≠ 0`). -/
noncomputable def oracleHnonInt (R₁ R₂ Q : E) :
    StateT (NState n E X M) ProbComp (ZMod n) := do
  if Q = 0 then
    pure 0
  else
    queryHnonInt (R₁, R₂, C.x Q)

/-- Direct root `Hnon` oracle handler (x-only `Q` requires `Q ≠ 0`). -/
noncomputable def oracleHnon (R₁ R₂ Q : E) (m : M) :
    StateT (NState n E X M) ProbComp (ZMod n) := do
  if Q = 0 then
    pure 0
  else
    queryHnon (R₁, R₂, C.x Q, m)

/-- Direct `Hsig` oracle handler (x-only `(R, Q)` requires `R ≠ 0` and `Q ≠ 0`). -/
noncomputable def oracleHsig (R Q : E) (m : M) :
    StateT (NState n E X M) ProbComp (ZMod n) := do
  if R = 0 || Q = 0 then
    pure 0
  else
    queryHsig (C.x R, C.x Q, m)

/-- Round-1 `Sign(sid)`: sample fresh `(k₁, k₂)` and return `[R₁, R₂]`. -/
noncomputable def oracleSign (sid : ℕ) :
    StateT (NState n E X M) ProbComp (Message Bool (AGM.Group n E)) := do
  let st ← get
  if sid ∈ st.usedSids then
    pure ⟨false, fun _ => []⟩
  else do
    let k₁ ← monadLift ($ᵗ (ZMod n) : ProbComp (ZMod n))
    let k₂ ← monadLift ($ᵗ (ZMod n) : ProbComp (ZMod n))
    set { st with
      S := (sid, ⟨k₁, k₂⟩) :: st.S
      usedSids := sid :: st.usedSids }
    pure ⟨true, fun _ => [⟨C.mulG k₁⟩, ⟨C.mulG k₂⟩]⟩

/-- Structural validity of a `Sign'` request: depth, sizes, honest positions, and the
honest key at the deepest level. -/
def signPrimeShapeOK (pk1 : E) (sizes honestIdxs : List ℕ) (Ls : List (List E)) : Bool :=
  decide (0 < sizes.length) && decide (honestIdxs.length = sizes.length) &&
    decide (∀ d < sizes.length, sizes[d]?.getD 0 < n ∧
      honestIdxs[d]?.getD 0 < sizes[d]?.getD 0) &&
    decide (((Ls.getLast?).getD [])[(honestIdxs.getLast?).getD 0]? = some pk1)

/-- The honest side's key at level `d < Λ - 1` must be the aggregate of the level below. -/
def signPrimeChainOK (honestIdxs : List ℕ) (Ls : List (List E)) (Qs : List E) : Bool :=
  decide (∀ d < Ls.length - 1,
    (Ls[d]?.getD [])[honestIdxs[d]?.getD 0]? = Qs[d + 1]?)

/-- Round-2 `Sign'(sid, m, sizes, honestIdxs)`: evaluates `Hagg` at every level,
the intermediate `Hnon'` for levels `d ≥ 1`, the root `Hnon` and `Hsig`, records
`(tree, m)` in `Q`, and returns `(b̌, c)`. -/
noncomputable def oracleSign' (sid : ℕ) (m : M) (sizes honestIdxs : List ℕ)
    (gs : List (AGM.GroupElem n E)) :
    StateT (NState n E X M) ProbComp (Option (ZMod n × ZMod n)) := do
  let st ← get
  match st.S.find? (fun p => decide (p.1 = sid)) with
  | none => pure none
  | some (_, openS) => do
    let Λ := sizes.length
    let Ls := (List.range Λ).map (levelKeysOf sizes gs)
    let outs := (List.range Λ).map (levelOutOf sizes gs)
    let pk1 := C.mulG st.sk1
    if !signPrimeShapeOK (n := n) pk1 sizes honestIdxs Ls then
      pure none
    else do
      let coefss ← Ls.mapM fun L => L.mapM fun P' => queryHagg (X := X) (M := M) (L, P')
      let Qs := List.zipWith aggPoint Ls coefss
      if !(decide (∀ Q ∈ Qs, Q ≠ 0) && signPrimeChainOK honestIdxs Ls Qs) then
        pure none
      else do
        let bInts ← (List.range (Λ - 1)).mapM fun j =>
          let outj := (outs[j + 1]?).getD ⟨0, 0⟩
          queryHnonInt (X := X) (M := M) (outj.R1, outj.R2, C.x ((Qs[j + 1]?).getD 0))
        let Q₀ := (Qs[0]?).getD 0
        let out₀ := (outs[0]?).getD ⟨0, 0⟩
        let b₀ ← queryHnon (out₀.R1, out₀.R2, C.x Q₀, m)
        let R' := out₀.R1 + b₀.val • out₀.R2
        let R := if R' = 0 then C.G else R'
        let c ← queryHsig (C.x R, C.x Q₀, m)
        let bCheck := b₀ * bInts.prod
        let st ← get
        set { st with
          S := st.S.filter (fun p => p.1 ≠ sid)
          S' := (sid, ⟨Ls, m, outs, ⟨Q₀, 1, 0⟩, bCheck, R, c,
            openS.k₁, openS.k₂⟩) :: st.S'
          Q := (Ls, m) :: st.Q }
        pure (some (bCheck, c))

/-- The honest side's key at level `d`: `pk*` at the deepest level, otherwise the aggregate
of the level below (read from the `Hagg` table). -/
def honestKeyAt (table : List (HaggDom E × ZMod n)) (pk1 : E) (tree : List (List E))
    (d : ℕ) : E :=
  if d + 1 = tree.length then pk1
  else
    aggPoint ((tree[d + 1]?).getD [])
      (((tree[d + 1]?).getD []).map fun P => aggCoefOf table ((tree[d + 1]?).getD []) P)

/-- Round-3 `Sign''(sid)`: honest nested partial signature. -/
noncomputable def oracleSign'' (sid : ℕ) :
    StateT (NState n E X M) ProbComp (Option (ZMod n)) := do
  let st ← get
  match st.S'.find? (fun p => decide (p.1 = sid)) with
  | none => pure none
  | some (_, primed) => do
    let aProd := ((List.range primed.tree.length).map fun d =>
      aggCoefOf st.hagg ((primed.tree[d]?).getD [])
        (honestKeyAt st.hagg (C.mulG st.sk1) primed.tree d)).prod
    let sess : NestedSession n E :=
      ⟨primed.ctx, primed.bCheck, primed.R, primed.c, primed.c * aProd, aProd⟩
    let s := NestedMuSig2.partialSign C sess st.sk1 primed.k₁ primed.k₂
    set { st with S' := st.S'.filter (fun p => p.1 ≠ sid) }
    pure (some s)

/-- Plain `QueryImpl` interpreting `Request M` against private `NState`. -/
noncomputable def nestedHandler :
    QueryImpl (plainSpec (AGM.Group n E) (Request M) (Reply n M))
      (StateT (NState n E X M) ProbComp) where
  toFun msg :=
    show StateT (NState n E X M) ProbComp
        (Message (Reply n M msg.data) (AGM.Group n E)) from
      match msg.data with
      | .random k => do
        let v ← (monadLift (unifSpec.query k) : StateT (NState n E X M) ProbComp (Fin (k + 1)))
        pure (plainReply v)
      | .hagg arity => do
        let gs := msg.groups ()
        let P := ((gs[0]?).getD 0).val
        let L := (List.range arity).map fun k => ((gs[k + 1]?).getD 0).val
        let v ← oracleHagg (n := n) (X := X) (M := M) L P
        pure (plainReply v)
      | .hnonInt => do
        let gs := msg.groups ()
        let R₁ := ((gs[0]?).getD 0).val
        let R₂ := ((gs[1]?).getD 0).val
        let Q := ((gs[2]?).getD 0).val
        let b ← oracleHnonInt (M := M) C R₁ R₂ Q
        pure (plainReply b)
      | .hnon m => do
        let gs := msg.groups ()
        let R₁ := ((gs[0]?).getD 0).val
        let R₂ := ((gs[1]?).getD 0).val
        let Q := ((gs[2]?).getD 0).val
        let b ← oracleHnon C R₁ R₂ Q m
        pure (plainReply b)
      | .hsig m => do
        let gs := msg.groups ()
        let R := ((gs[0]?).getD 0).val
        let Q := ((gs[1]?).getD 0).val
        let c ← oracleHsig C R Q m
        pure (plainReply c)
      | .sign sid =>
        oracleSign C sid
      | .sign' sid m sizes honestIdxs => do
        let res ← oracleSign' C sid m sizes honestIdxs (msg.groups ())
        pure (plainReply res)
      | .sign'' sid => do
        let res ← oracleSign'' C sid
        pure (plainReply res)

/-! ## Win condition (Fig. 1 with RootFresh) and sealed EUF-CMA experiment -/

/-- Aggregate points `Q_d = KeyAgg(L_d)` of every level; `none` if some level aggregates
to the point at infinity. -/
def levelAggs (aggCoef : List E → E → ZMod n) (Ls : List (List E)) : Option (List E) :=
  Ls.mapM fun L => (keyAgg aggCoef L).map (·.Q)

/-- Root-key-list freshness for message `m`. No completed signed tree in `Q` has root
equal to `L₀`. This is the nested EUF win freshness (bug fix for ePrint 2026/223
Fig. 1 (p. 13) exact-tree check, which admits a trivial depth-`≥ 2` attack). Matches the
`hnotSignedRoot` / former `hFreshRoot` extract shape.

Modeling residual. Freshness compares root key lists, not `KeyAgg` of those lists.
`Ver` checks under the root aggregate key, so distinct root lists that collide under
`KeyAgg` can still look fresh here. That case is expected to fall under RO collision
or bad events, and is not ruled out by this predicate alone. -/
def RootFresh (Q : List (List (List E) × M)) (m : M) (L₀ : Option (List E)) : Prop :=
  ∀ tree, (tree, m) ∈ Q → tree.head? ≠ L₀

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
@[simp] theorem RootFresh_iff (Q : List (List (List E) × M)) (m : M)
    (L₀ : Option (List E)) :
    RootFresh Q m L₀ ↔ ∀ tree, (tree, m) ∈ Q → tree.head? ≠ L₀ :=
  Iff.rfl

/-- Executable nested EUF win check: valid tree (`pk*` at the deepest level, each level's
aggregate in the level above), root-key-list freshness, and BIP340 verification under
the root key. -/
def nestedWinBool (challenge : X → X → M → ZMod n)
    (aggCoef : List E → E → ZMod n) (pk1 : E) (Q : List (List (List E) × M))
    (f : NForge n E M) : Bool :=
  decide (0 < f.levels.length) && decide (∀ L ∈ f.levels, L.length < n) &&
    decide (f.R ≠ 0) &&
    decide (∀ p ∈ Q, p.2 = f.m → p.1.head? ≠ f.levels.head?) &&
    match levelAggs aggCoef f.levels with
    | none => false
    | some Qs =>
      decide (pk1 ∈ (f.levels.getLast?).getD []) &&
        (f.levels.zip Qs.tail).all (fun p => decide (p.2 ∈ p.1)) &&
        match Qs.head? with
        | none => false
        | some Q₀ => verify C challenge (C.x Q₀) f.m (C.x f.R, f.s)

/-- Win implies `RootFresh` on the forged message and root key list. -/
theorem RootFresh_of_nestedWinBool
    (challenge : X → X → M → ZMod n) (aggCoef : List E → E → ZMod n)
    (pk1 : E) (Q : List (List (List E) × M)) (f : NForge n E M)
    (hwin : nestedWinBool C challenge aggCoef pk1 Q f = true) :
    RootFresh Q f.m f.levels.head? := by
  unfold nestedWinBool at hwin
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwin
  intro tree hmem
  exact hwin.1.2 (tree, f.m) hmem rfl

/-- Final verification step in the ROM: evaluates `Hagg` at every level and `Hsig` at
the root, then `nestedWinBool`. -/
noncomputable def finishNested (pk1 : E) (f : NForge n E M) :
    StateT (NState n E X M) ProbComp Bool := do
  if !(decide (0 < f.levels.length) && decide (∀ L ∈ f.levels, L.length < n) &&
      decide (f.R ≠ 0)) then
    pure false
  else do
    let coefss ← f.levels.mapM fun L => L.mapM fun P' => queryHagg (X := X) (M := M) (L, P')
    let Qs := List.zipWith aggPoint f.levels coefss
    if !(decide (∀ Q ∈ Qs, Q ≠ 0)) then
      pure false
    else do
      let _ ← queryHsig (C.x f.R, C.x ((Qs[0]?).getD 0), f.m)
      let st ← get
      pure (nestedWinBool C (challengeFinal st) (aggCoefFinal st) pk1 st.Q f)

/-- Sealed nested EUF-CMA adversary: interacts only via `plainSpec`. The final message
carries `R` then the tree levels in the group list, with the level sizes as data. -/
structure NestedAdversary (n : ℕ) (E M : Type) where
  main : Message Unit (AGM.Group n E) →
    OracleComp (plainSpec (AGM.Group n E) (Request M) (Reply n M))
      (Message (M × ZMod n × List ℕ) (AGM.Group n E))

/-- Certified algebraic nested EUF-CMA adversary (`GroupModel.Interaction.Adversary`). -/
structure AlgebraicNestedAdversary (n : ℕ) (E M : Type) [AddCommGroup E]
  extends GroupModel.Interaction.Adversary (ZMod n) (AGM.Group n E)
    Unit (Request M) (Reply n M) (M × ZMod n × List ℕ)

/-- Forget AGM explanations, yielding a plain `NestedAdversary`. -/
def AlgebraicNestedAdversary.toNestedAdversary {n : ℕ} {E M : Type} [AddCommGroup E]
    (adv : AlgebraicNestedAdversary n E M) : NestedAdversary n E M where
  main input :=
    Explained.value <$>
      simulateQ
        (forgetExplanations ⟨fun q =>
          liftM ((plainSpec (AGM.Group n E) (Request M) (Reply n M)).query q)⟩)
        (adv.main input)

/-- Nested EUF-CMA experiment via `simulateQ` (Fig. 1 with RootFresh win). -/
noncomputable def nestedCmaExperiment (adv : NestedAdversary n E M) : ProbComp Bool := do
  let sk1 ← ($ᵗ (ZMod n) : ProbComp (ZMod n))
  let pk1 := C.mulG sk1
  let (accepted, _) ← (do
    let out ← simulateQ (nestedHandler C) (adv.main (AGM.initial C.G pk1))
    finishNested C pk1 (decodeForge out)).run (NState.init sk1)
  return accepted

/-- Nested EUF-CMA advantage. -/
noncomputable def nestedAdvantage (adv : NestedAdversary n E M) : ENNReal :=
  Pr{let b ← nestedCmaExperiment C adv}[b = true]

end Game

end Taproot.NestedEUF
