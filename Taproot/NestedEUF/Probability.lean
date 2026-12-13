-- Copyright (c) The Bitcoin Core developers
-- Distributed under the MIT software license, see the accompanying
-- file COPYING or http://www.opensource.org/licenses/mit-license.php.
import Taproot.NestedEUF.ProbabilityStep
import Taproot.NestedEUF.Reduction

open OracleComp OracleSpec GroupModel.Interaction
open scoped ENNReal

/-!
# Multi-step table-size accounting and handler hazard induction (Nested MuSig2 EUF)

Phase 2.3: bounds single-step `redHandler` bad-event probability and `SizeInv` /
`taggs` key-list width preservation, then lifts both across `simulateQ` via
`OracleComp.inductionOn`.
-/

namespace Taproot.NestedEUF.Probability

open Curve BIP340 DLC MuSig2 MuSig2Security NestedMuSig2
open AOMDL (AlgRep InteractiveState AomdlFullSpec aomdlHandler)
open Taproot.MuSig2EUF (HaggDom plainReply)
open Reduction

/-- Per-query width/depth envelope: `Hagg` key lists have length `≤ capK`, and
`Sign'` trees have depth `≤ capD` and per-level key counts `≤ capK`. -/
def queryEnvelopeOK {n : ℕ} {E M : Type} (capD capK : ℕ)
    (q : Explained (ZMod n) (Request M) (AGM.Group n E)) : Bool :=
  match q.value.data with
  | .hagg arity => decide (arity ≤ capK)
  | .sign' _ _ sizes _ => decide (sizes.length ≤ capD ∧ ∀ s ∈ sizes, s ≤ capK)
  | _ => true

section HandlerInduction

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

/-! ## `taggs` key-list width preservation -/

private theorem redQueryHagg_taggs_eq {dom : HaggDom E}
    {st st' : RedState n E X M} {v : ZMod n}
    (hmem : (v, st') ∈ support ((redQueryHagg (n := n) (X := X) (M := M) dom).run st)) :
    st'.taggs = st.taggs := by
  unfold redQueryHagg at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.hagg.find? (fun p => decide (p.1 = dom)) with
  | some pv =>
    rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    exact congrArg RedState.taggs (Prod.mk.inj hmem).2
  | none =>
    rw [hfind] at hmem
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_set, pure_bind, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, _, _, rfl⟩ := hmem
    rfl

private theorem mapM_redQueryHagg_taggs_eq (L : List E) :
    ∀ {Ps : List E} {st st' : RedState n E X M} {vs : List (ZMod n)},
      (vs, st') ∈ support ((Ps.mapM fun P =>
        redQueryHagg (n := n) (X := X) (M := M) (L, P)).run st) →
      st'.taggs = st.taggs
  | [], _, _, _, hmem => by
    simp only [List.mapM_nil, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    exact congrArg RedState.taggs (Prod.mk.inj hmem).2
  | P :: Ps, st, st', vs, hmem => by
    simp only [List.mapM_cons, StateT.run_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨v, st1⟩, hm1, hm2⟩ := hmem
    have h1 := redQueryHagg_taggs_eq hm1
    simp only [StateT.run_bind, mem_support_bind_iff] at hm2
    obtain ⟨⟨vs', st2⟩, hm2, hm3⟩ := hm2
    have h2 := mapM_redQueryHagg_taggs_eq L hm2
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hm3
    rcases (Prod.mk.inj hm3).2 with rfl
    exact h2.trans h1

private theorem ensureKeyList_taggs_cap {qS capK : ℕ} {pk1 : E} {L : List E}
    {rL : List (AlgRep (ZMod n))} {st st' : RedState n E X M} {Qpt : E}
    (hLcap : L.length ≤ capK)
    (htgCap : ∀ tg ∈ st.taggs, tg.L.length ≤ capK)
    (hmem : (Qpt, st') ∈ support ((ensureKeyList C qS pk1 L rL).run st)) :
    ∀ tg ∈ st'.taggs, tg.L.length ≤ capK := by
  unfold ensureKeyList at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind,
    mem_support_bind_iff] at hmem
  obtain ⟨⟨coefs, st1⟩, hm1, hm2⟩ := hmem
  have htg1 := mapM_redQueryHagg_taggs_eq L hm1
  by_cases hf : L ∉ st.taggs.map (·.L)
  · have hdec : decide (L ∉ st.taggs.map (·.L)) = true := decide_eq_true hf
    simp only [hdec, ↓reduceIte, StateT.run_bind, StateT.run_get,
      StateT.run_set, pure_bind, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hm2
    obtain ⟨_, rfl⟩ := hm2
    intro tg htg
    simp only [List.mem_cons] at htg
    rcases htg with rfl | htg
    · exact hLcap
    · exact htgCap tg (htg1 ▸ htg)
  · have hdec : decide (L ∉ st.taggs.map (·.L)) = false := decide_eq_false hf
    simp only [hdec, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hm2
    obtain ⟨_, rfl⟩ := hm2
    intro tg htg
    exact htgCap tg (htg1 ▸ htg)

private theorem redOracleHagg_taggs_cap {qS capK : ℕ} {pk1 : E} {L : List E}
    {rL : List (AlgRep (ZMod n))} {P : E} {st st' : RedState n E X M} {v : ZMod n}
    (hLcap : L.length ≤ capK)
    (htgCap : ∀ tg ∈ st.taggs, tg.L.length ≤ capK)
    (hmem : (v, st') ∈ support ((redOracleHagg C qS pk1 L rL P).run st)) :
    ∀ tg ∈ st'.taggs, tg.L.length ≤ capK := by
  unfold redOracleHagg at hmem
  by_cases hlt : L.length < n
  · simp only [hlt, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨Qpt, st1⟩, hm1, hm2⟩ := hmem
    have h1 := ensureKeyList_taggs_cap C hLcap htgCap hm1
    have h2 := redQueryHagg_taggs_eq hm2
    intro tg htg
    exact h1 tg (h2 ▸ htg)
  · simp only [hlt, ↓reduceIte] at hmem
    have h2 := redQueryHagg_taggs_eq hmem
    intro tg htg
    exact htgCap tg (h2 ▸ htg)

private theorem redQueryHnonInt_taggs_eq {qS : ℕ} {R1 R2 Q : E}
    {st st' : RedState n E X M} {b : ZMod n}
    (hmem : (b, st') ∈ support ((redQueryHnonInt C qS R1 R2 Q).run st)) :
    st'.taggs = st.taggs := by
  unfold redQueryHnonInt at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.hnonInt.find? (fun p => decide (p.1 = (R1, R2, C.x Q))) with
  | some pb =>
    rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    exact congrArg RedState.taggs (Prod.mk.inj hmem).2
  | none =>
    rw [hfind] at hmem
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_set, pure_bind, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, _, _, rfl⟩ := hmem
    rfl

private theorem redOracleHnonInt_taggs_eq {qS : ℕ} {R1 R2 Q : E}
    {st st' : RedState n E X M} {b : ZMod n}
    (hmem : (b, st') ∈ support ((redOracleHnonInt C qS R1 R2 Q).run st)) :
    st'.taggs = st.taggs := by
  unfold redOracleHnonInt at hmem
  by_cases hQ : Q = 0
  · simp only [hQ, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    exact congrArg RedState.taggs (Prod.mk.inj hmem).2
  · simp only [hQ, ↓reduceIte] at hmem
    exact redQueryHnonInt_taggs_eq C hmem

private theorem redQueryHnon_taggs_eq {qS : ℕ} {R1 R2 Q : E} {m : M}
    {st st' : RedState n E X M} {b : ZMod n}
    (hmem : (b, st') ∈ support ((redQueryHnon C qS R1 R2 Q m).run st)) :
    st'.taggs = st.taggs := by
  unfold redQueryHnon at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.hnon.find? (fun p => decide (p.1 = (R1, R2, C.x Q, m))) with
  | some pb =>
    rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    exact congrArg RedState.taggs (Prod.mk.inj hmem).2
  | none =>
    rw [hfind] at hmem
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_set, pure_bind, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, _, _, rfl⟩ := hmem
    rfl

private theorem redOracleHnon_taggs_eq {qS : ℕ} {R1 R2 Q : E} {m : M}
    {st st' : RedState n E X M} {b : ZMod n}
    (hmem : (b, st') ∈ support ((redOracleHnon C qS R1 R2 Q m).run st)) :
    st'.taggs = st.taggs := by
  unfold redOracleHnon at hmem
  by_cases hQ : Q = 0
  · simp only [hQ, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    exact congrArg RedState.taggs (Prod.mk.inj hmem).2
  · simp only [hQ, ↓reduceIte] at hmem
    exact redQueryHnon_taggs_eq C hmem

private theorem redQueryHsig_taggs_eq {qS : ℕ} {pk1 R : E} {repR : AlgRep (ZMod n)}
    {Q : E} {m : M} {st st' : RedState n E X M} {e : ZMod n}
    (hmem : (e, st') ∈ support ((redQueryHsig C qS pk1 R repR Q m).run st)) :
    st'.taggs = st.taggs := by
  unfold redQueryHsig at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.hsig.find? (fun p => decide (p.1 = (C.x R, C.x Q, m))) with
  | some pe =>
    rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    exact congrArg RedState.taggs (Prod.mk.inj hmem).2
  | none =>
    rw [hfind] at hmem
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_set, pure_bind, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, _, _, rfl⟩ := hmem
    rfl

private theorem redOracleHsig_taggs_eq {qS : ℕ} {pk1 R : E} {repR : AlgRep (ZMod n)}
    {Q : E} {m : M} {st st' : RedState n E X M} {e : ZMod n}
    (hmem : (e, st') ∈ support ((redOracleHsig C qS pk1 R repR Q m).run st)) :
    st'.taggs = st.taggs := by
  unfold redOracleHsig at hmem
  by_cases hRQ : (R = 0 || Q = 0) = true
  · simp only [hRQ, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    exact congrArg RedState.taggs (Prod.mk.inj hmem).2
  · simp only [hRQ, Bool.false_eq_true, ↓reduceIte] at hmem
    exact redQueryHsig_taggs_eq C hmem

private theorem mapM_ensureKeyList_taggs_cap {qS capK : ℕ} {pk1 : E}
    (Ls : List (List E)) (rLs : List (List (AlgRep (ZMod n)))) :
    ∀ (ds : List ℕ) (st st' : RedState n E X M) (Qs : List E),
      (∀ d ∈ ds, ((Ls[d]?).getD []).length ≤ capK) →
      (∀ tg ∈ st.taggs, tg.L.length ≤ capK) →
      (Qs, st') ∈ support ((ds.mapM fun d =>
        ensureKeyList C qS pk1 ((Ls[d]?).getD []) ((rLs[d]?).getD [])).run st) →
      ∀ tg ∈ st'.taggs, tg.L.length ≤ capK
  | [], _, _, _, _, htgCap, hmem => by
    simp only [List.mapM_nil, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    rcases (Prod.mk.inj hmem).2 with rfl
    exact htgCap
  | d :: ds, st, st', Qs, hLcap, htgCap, hmem => by
    simp only [List.mapM_cons, StateT.run_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨Qpt, st1⟩, hm1, hm2⟩ := hmem
    have h1 := ensureKeyList_taggs_cap C (hLcap d (by simp)) htgCap hm1
    simp only [StateT.run_bind, mem_support_bind_iff] at hm2
    obtain ⟨⟨Qs', st2⟩, hm2, hm3⟩ := hm2
    have h2 := mapM_ensureKeyList_taggs_cap Ls rLs ds st1 st2 Qs'
      (fun d' hd' => hLcap d' (by simp [hd'])) h1 hm2
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hm3
    rcases (Prod.mk.inj hm3).2 with rfl
    exact h2

private theorem mapM_redQueryHnonInt_taggs_eq {qS : ℕ}
    (outs : List (NestedMuSig2.AggNonce E)) (Qs : List E) :
    ∀ (js : List ℕ) (st st' : RedState n E X M) (bs : List (ZMod n)),
      (bs, st') ∈ support ((js.mapM fun j =>
        let outj := (outs[j + 1]?).getD (⟨0, 0⟩ : NestedMuSig2.AggNonce E)
        redQueryHnonInt C qS outj.R1 outj.R2 ((Qs[j + 1]?).getD 0)).run st) →
      st'.taggs = st.taggs
  | [], _, _, _, hmem => by
    simp only [List.mapM_nil, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    exact congrArg RedState.taggs (Prod.mk.inj hmem).2
  | j :: js, st, st', bs, hmem => by
    simp only [List.mapM_cons, StateT.run_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨b, st1⟩, hm1, hm2⟩ := hmem
    have h1 := redQueryHnonInt_taggs_eq C hm1
    simp only [StateT.run_bind, mem_support_bind_iff] at hm2
    obtain ⟨⟨bs', st2⟩, hm2, hm3⟩ := hm2
    have h2 := mapM_redQueryHnonInt_taggs_eq outs Qs js st1 st2 bs' hm2
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hm3
    rcases (Prod.mk.inj hm3).2 with rfl
    exact h2.trans h1

private theorem redOracleSign'_taggs_cap {qS capK : ℕ} {Xs : List E} {sid : ℕ} {m : M}
    {sizes honestIdxs : List ℕ}
    {q : Explained (ZMod n) (Request M) (AGM.Group n E)}
    {st st' : RedState n E X M} {res : Option (ZMod n × ZMod n)}
    (hszCap : ∀ s ∈ sizes, s ≤ capK)
    (htgCap : ∀ tg ∈ st.taggs, tg.L.length ≤ capK)
    (hmem : (res, st') ∈ support ((redOracleSign' C qS Xs sid m sizes honestIdxs q).run st)) :
    ∀ tg ∈ st'.taggs, tg.L.length ≤ capK := by
  unfold redOracleSign' at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.S.find? (fun p => decide (p.1 = sid)) with
  | none =>
    rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    rcases (Prod.mk.inj hmem).2 with rfl
    exact htgCap
  | some pairS =>
    rcases pairS with ⟨sidFound, openS⟩
    rw [hfind] at hmem
    dsimp only at hmem
    set gs := q.value.groups ()
    set Λ := sizes.length
    set Ls := (List.range Λ).map (levelKeysOf sizes gs)
    set outs := (List.range Λ).map (levelOutOf sizes gs)
    set pk1 := (Xs[0]?).getD 0
    by_cases hshape : (!signPrimeShapeOK (n := n) pk1 sizes honestIdxs Ls) = true
    · simp only [hshape, ↓reduceIte, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hmem
      rcases (Prod.mk.inj hmem).2 with rfl
      exact htgCap
    · simp only [hshape, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
        mem_support_bind_iff] at hmem
      obtain ⟨⟨Qs, st1⟩, hm1, hm2⟩ := hmem
      have hLcap : ∀ d ∈ List.range Λ, ((Ls[d]?).getD []).length ≤ capK := by
        intro d hd
        have hdlt : d < Λ := List.mem_range.mp hd
        have hsd : sizes[d] ∈ sizes := List.getElem_mem hdlt
        have hlen : ((Ls[d]?).getD []).length = sizes[d] := by
          simp [Ls, levelKeysOf, hdlt, Λ]
        rw [hlen]
        exact hszCap sizes[d] hsd
      have htg1 := mapM_ensureKeyList_taggs_cap C Ls _ (List.range Λ) st st1 Qs hLcap htgCap hm1
      by_cases hQ0 : (!(decide (∀ Q ∈ Qs, Q ≠ 0) && signPrimeChainOK honestIdxs Ls Qs)) = true
      · simp only [hQ0, ↓reduceIte, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hm2
        rcases (Prod.mk.inj hm2).2 with rfl
        exact htg1
      · simp only [hQ0, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          mem_support_bind_iff] at hm2
        obtain ⟨⟨bInts, st2⟩, hm2a, hm2b⟩ := hm2
        have htg2 := mapM_redQueryHnonInt_taggs_eq C outs Qs (List.range (Λ - 1)) st1 st2 bInts hm2a
        simp only [StateT.run_bind, mem_support_bind_iff] at hm2b
        obtain ⟨⟨b0, st3⟩, hm3a, hm3b⟩ := hm2b
        have htg3 := redQueryHnon_taggs_eq C hm3a
        simp only [StateT.run_bind, mem_support_bind_iff] at hm3b
        obtain ⟨⟨c, st4⟩, hm4a, hm4b⟩ := hm3b
        have htg4 := redQueryHsig_taggs_eq C hm4a
        simp only [StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind,
          StateT.run_pure, support_pure, Set.mem_singleton_iff] at hm4b
        obtain ⟨_, rfl, _, rfl, hm4b⟩ := hm4b
        obtain ⟨_, rfl⟩ := Prod.mk.inj hm4b
        intro tg htg
        exact htg1 tg (htg2 ▸ htg3 ▸ htg4 ▸ htg)

/-! ## Handler step and multi-step induction -/

@[simp] private theorem simulate_liftRedProb {α : Type}
    (m : StateT (RedState n E X M) ProbComp α)
    (st : RedState n E X M) (aomdlSt : InteractiveState n) :
    (simulateQ (aomdlHandler C) ((liftRedProb m).run st)).run aomdlSt =
      (·, aomdlSt) <$> m.run st :=
  Taproot.MuSig2EUF.Reduction.simulate_liftComp_aomdl C (m.run st) aomdlSt

/-- A `plainReply`-wrapped `liftRedProb` step has the same bad-flag law as its inner step. -/
private theorem prEvent_liftRedProb_plainReply {α : Type}
    (mx : StateT (RedState n E X M) ProbComp α) (st : RedState n E X M)
    (aomdlSt : InteractiveState n) :
    Pr{let z ← (simulateQ (aomdlHandler C)
        ((liftRedProb (do let v ← mx; pure (plainReply (n := n) (E := E) v))).run st)).run
          aomdlSt}[z.1.2.bad = true] =
      Pr{let p ← mx.run st}[p.2.bad = true] := by
  rw [simulate_liftRedProb, bind_pure_comp, StateT.run_map, prEvent_map, prEvent_map]

/-- Support decomposition for a `plainReply`-wrapped `redOracleSign''` step. -/
private theorem mem_support_sign''_plainReply (qS : ℕ) (xs : List (ZMod n)) (sid : ℕ)
    (st : RedState n E X M) (aomdlSt : InteractiveState n)
    (z : (Message (Option (ZMod n)) (AGM.Group n E) × RedState n E X M) × InteractiveState n)
    (hz : z ∈ support ((simulateQ (aomdlHandler C)
        (((do
            let res ← redOracleSign'' C qS (((xs.map C.mulG)[0]?).getD 0) sid
            pure (plainReply (n := n) (E := E) res)).run st))).run aomdlSt)) :
    ∃ res stMid aomdlMid, z = ((plainReply (n := n) (E := E) res, stMid), aomdlMid) ∧
      ((res, stMid), aomdlMid) ∈ support ((simulateQ (aomdlHandler C)
        ((redOracleSign'' C qS (((xs.map C.mulG)[0]?).getD 0) sid).run st)).run aomdlSt) := by
  simp only [StateT.run_bind, simulateQ_bind, StateT.run_pure, simulateQ_pure,
    mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨⟨⟨res, stMid⟩, aomdlMid⟩, hm, hz⟩ := hz
  exact ⟨res, stMid, aomdlMid, hz, hm⟩

/-- Single-step bad-event hazard and `SizeInv` / `taggs`-width preservation for `redHandler`. -/
theorem redHandler_bad_and_size {qS capM capD capK bS u : ℕ}
    {xs : List (ZMod n)} {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (q : Explained (ZMod n) (Request M) (AGM.Group n E))
    (hinv : RedInv C qS xs bS st aomdlSt)
    (hq : q.Valid (AGM.representedBasis C (xs.map C.mulG) st.reps))
    (hsz : SizeInv u st)
    (htgCap : ∀ tg ∈ st.taggs, tg.L.length ≤ capK)
    (henv : queryEnvelopeOK capD capK q = true)
    (huRo : isRoQuery q = true → u ≤ capM)
    (huSp : isSignPrimeQuery q = true → u + 2 * capD ≤ capM) :
    (st.bad = false →
      Pr{let z ← (simulateQ (aomdlHandler C)
           ((redHandler C qS (xs.map C.mulG) q).run st)).run aomdlSt}[
           z.1.2.bad = true] ≤
        (if isRoQuery q = true then stepEps qS capM capK n
         else if isSignPrimeQuery q = true then
           ((2 * capD + 1 : ℕ) : ENNReal) * stepEps qS capM capK n
         else 0)) ∧
      ∀ z ∈ support ((simulateQ (aomdlHandler C)
          ((redHandler C qS (xs.map C.mulG) q).run st)).run aomdlSt),
        SizeInv (if isRoQuery q = true then u + 1
          else if isSignPrimeQuery q = true then u + capD + 1 else u) z.1.2 ∧
          ∀ tg ∈ z.1.2.taggs, tg.L.length ≤ capK := by
  rcases q with ⟨⟨req, groups⟩, coeffs⟩
  cases req with
  | random k =>
    simp only [isRoQuery, isSignPrimeQuery, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hb => ?_, fun z hz => ?_⟩
    · simp [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_pure, prEvent_map, hb]
    · simp only [redHandler, simulate_liftRedProb, StateT.run_bind,
        StateT.run_monadLift, monadLift_self, StateT.run_pure,
        support_map] at hz
      obtain ⟨⟨_, _⟩, hm0, hEq⟩ := hz
      change _ ∈ support (_ >>= _) at hm0
      rw [mem_support_bind_iff] at hm0
      obtain ⟨w, hw, hEq'⟩ := hm0
      simp only [support_pure, Set.mem_singleton_iff] at hEq'
      change w ∈ support (_ >>= _) at hw
      rw [mem_support_bind_iff] at hw
      obtain ⟨a, _, hw'⟩ := hw
      simp only [support_pure, Set.mem_singleton_iff] at hw'
      subst hw'
      obtain ⟨_, hsnd⟩ := Prod.mk.inj hEq'
      subst hsnd
      subst hEq
      exact ⟨hsz, htgCap⟩
  | hagg arity =>
    simp only [isRoQuery, ↓reduceIte]
    have huM : u ≤ capM := huRo rfl
    have hArityCap : arity ≤ capK := by
      simpa [queryEnvelopeOK] using henv
    set L := (List.range arity).map fun k => (((groups ())[k + 1]?).getD 0).val
    set rL := (List.range arity).map fun k =>
      AGM.flattenAt (2 * qS + 1) st.reps ⟨⟨Request.hagg arity, groups⟩, coeffs⟩ (k + 1)
    have hLcap : L.length ≤ capK := by simpa [L] using hArityCap
    have hrEval : ∀ k < L.length,
        ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C (xs.map C.mulG) =
          (L[k]?).getD 0 := by
      intro k hk
      simp only [L, List.length_map, List.length_range] at hk
      have hreps' : ∀ r ∈ st.reps, r.betas.length = xs.length := by
        rw [hinv.xs_len]; exact hinv.reps_len
      have hf := AGM.eval_flattenAt C xs st.reps hreps'
        ⟨⟨Request.hagg arity, groups⟩, coeffs⟩ hq (k + 1)
      rw [hinv.xs_len] at hf
      simpa [rL, L, hk] using hf
    refine ⟨fun hb => ?_, fun z hz => ?_⟩
    · dsimp only [redHandler]
      simp only [simulate_liftRedProb, StateT.run_bind, StateT.run_get, pure_bind,
        StateT.run_pure, bind_pure_comp, StateT.run_map, Functor.map_map, prEvent_map]
      have h := redOracleHagg_bad_le_stepEps C (capM := capM) (capK := capK) L rL
        ((((groups ())[0]?).getD 0).val) hinv hLcap htgCap hrEval hb (sizeInv_mono huM hsz)
      simpa only [L, rL] using h
    · simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_get,
        pure_bind, StateT.run_pure, support_map] at hz
      obtain ⟨_, hm0, hEq⟩ := hz
      change _ ∈ support (_ >>= _) at hm0
      rw [mem_support_bind_iff] at hm0
      obtain ⟨p, hp, hEq'⟩ := hm0
      simp only [support_pure, Set.mem_singleton_iff] at hEq'
      rcases hEq' with rfl
      subst hEq
      exact ⟨redOracleHagg_sizeInv C hsz hp, redOracleHagg_taggs_cap C hLcap htgCap hp⟩
  | hnonInt =>
    simp only [isRoQuery, ↓reduceIte]
    have huM : u ≤ capM := huRo rfl
    refine ⟨fun hb => ?_, fun z hz => ?_⟩
    · simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_pure,
        pure_bind, bind_pure_comp, StateT.run_map, Functor.map_map, prEvent_map]
      exact redOracleHnonInt_bad_le_stepEps C _ _ _ hinv hb (sizeInv_mono huM hsz)
    · simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_pure,
        support_map] at hz
      obtain ⟨_, hm0, hEq⟩ := hz
      change _ ∈ support (_ >>= _) at hm0
      rw [mem_support_bind_iff] at hm0
      obtain ⟨⟨b, st'⟩, hp, hEq'⟩ := hm0
      simp only [support_pure, Set.mem_singleton_iff] at hEq'
      rcases hEq' with rfl
      subst hEq
      exact ⟨redOracleHnonInt_sizeInv C hsz hp,
        fun tg htg => htgCap tg ((redOracleHnonInt_taggs_eq C hp) ▸ htg)⟩
  | hnon m =>
    simp only [isRoQuery, ↓reduceIte]
    have huM : u ≤ capM := huRo rfl
    refine ⟨fun hb => ?_, fun z hz => ?_⟩
    · simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_pure,
        pure_bind, bind_pure_comp, StateT.run_map, Functor.map_map, prEvent_map]
      exact redOracleHnon_bad_le_stepEps C _ _ _ m hinv hb (sizeInv_mono huM hsz)
    · simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_pure,
        support_map] at hz
      obtain ⟨_, hm0, hEq⟩ := hz
      change _ ∈ support (_ >>= _) at hm0
      rw [mem_support_bind_iff] at hm0
      obtain ⟨⟨b, st'⟩, hp, hEq'⟩ := hm0
      simp only [support_pure, Set.mem_singleton_iff] at hEq'
      rcases hEq' with rfl
      subst hEq
      exact ⟨redOracleHnon_sizeInv C hsz hp,
        fun tg htg => htgCap tg ((redOracleHnon_taggs_eq C hp) ▸ htg)⟩
  | hsig m =>
    simp only [isRoQuery, ↓reduceIte]
    have huM : u ≤ capM := huRo rfl
    refine ⟨fun hb => ?_, fun z hz => ?_⟩
    · simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_get,
        pure_bind, StateT.run_pure, bind_pure_comp, StateT.run_map, Functor.map_map,
        prEvent_map]
      exact redOracleHsig_bad_le_stepEps C _ _ _ m hinv (by simp) hb (sizeInv_mono huM hsz)
    · simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_get,
        pure_bind, StateT.run_pure, support_map] at hz
      obtain ⟨_, hm0, hEq⟩ := hz
      change _ ∈ support (_ >>= _) at hm0
      rw [mem_support_bind_iff] at hm0
      obtain ⟨⟨c, st'⟩, hp, hEq'⟩ := hm0
      simp only [support_pure, Set.mem_singleton_iff] at hEq'
      rcases hEq' with rfl
      subst hEq
      exact ⟨redOracleHsig_sizeInv C hsz hp,
        fun tg htg => htgCap tg ((redOracleHsig_taggs_eq C hp) ▸ htg)⟩
  | sign sid =>
    simp only [isRoQuery, isSignPrimeQuery, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hb => ?_, fun z hz => ?_⟩
    · change Pr{let z ← (simulateQ (aomdlHandler C)
          ((liftRedProb (redOracleSign qS (xs.map C.mulG) sid)).run st)).run aomdlSt}[
          z.1.2.bad = true] ≤ 0
      rw [simulate_liftRedProb, prEvent_map]
      apply le_of_eq
      apply prEvent_eq_zero_of_forall_mem_support
      rintro ⟨r, s⟩ hp hbad
      unfold redOracleSign at hp
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hp
      by_cases hused : sid ∈ st.usedSids
      · simp only [hused, ↓reduceIte, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hp
        rcases (Prod.mk.inj hp).2 with rfl
        simp [hb] at hbad
      · simp only [hused, ↓reduceIte] at hp
        by_cases hj : st.nextSlot < qS
        · simp only [hj, ↓reduceIte, StateT.run_bind, StateT.run_set, pure_bind,
            StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
          rcases (Prod.mk.inj hp).2 with rfl
          simp [hb] at hbad
        · simp only [hj, ↓reduceIte, StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at hp
          rcases (Prod.mk.inj hp).2 with rfl
          simp [hb] at hbad
    · change z ∈ support ((simulateQ (aomdlHandler C)
          ((liftRedProb (redOracleSign qS (xs.map C.mulG) sid)).run st)).run aomdlSt) at hz
      rw [simulate_liftRedProb, support_map] at hz
      obtain ⟨⟨r, s⟩, hp, rfl⟩ := hz
      have hsz' := redOracleSign_sizeInv hsz hp
      have htgEq : s.taggs = st.taggs := by
        unfold redOracleSign at hp
        rw [StateT.run_bind, StateT.run_get, pure_bind] at hp
        by_cases hused : sid ∈ st.usedSids
        · simp only [hused, ↓reduceIte, StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at hp
          exact congrArg RedState.taggs (Prod.mk.inj hp).2
        · simp only [hused, ↓reduceIte] at hp
          by_cases hj : st.nextSlot < qS
          · simp only [hj, ↓reduceIte, StateT.run_bind, StateT.run_set, pure_bind,
              StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
            rcases (Prod.mk.inj hp).2 with rfl
            rfl
          · simp only [hj, ↓reduceIte, StateT.run_pure, support_pure,
              Set.mem_singleton_iff] at hp
            exact congrArg RedState.taggs (Prod.mk.inj hp).2
      exact ⟨hsz', fun tg htg => htgCap tg (htgEq ▸ htg)⟩
  | sign' sid m sizes honestIdxs =>
    simp only [isRoQuery, isSignPrimeQuery, Bool.false_eq_true, ↓reduceIte]
    have hu2D : u + 2 * capD ≤ capM := huSp rfl
    have hEnv' : sizes.length ≤ capD ∧ ∀ s ∈ sizes, s ≤ capK := by
      simpa [queryEnvelopeOK] using henv
    obtain ⟨hDepth, hszCap⟩ := hEnv'
    refine ⟨fun hb => ?_, fun z hz => ?_⟩
    · simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_pure,
        pure_bind, bind_pure_comp, StateT.run_map, Functor.map_map, prEvent_map]
      refine (redOracleSign'_bad_le_stepEps C (capM := capM) (capK := capK)
        sid m sizes honestIdxs ⟨⟨Request.sign' sid m sizes honestIdxs, groups⟩, coeffs⟩
        hinv hq hb hsz (by omega) hszCap htgCap).trans ?_
      apply mul_le_mul_of_nonneg_right _ zero_le
      exact_mod_cast (show 2 * sizes.length + 1 ≤ 2 * capD + 1 by omega)
    · simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_pure,
        support_map] at hz
      obtain ⟨_, hm0, hEq⟩ := hz
      change _ ∈ support (_ >>= _) at hm0
      rw [mem_support_bind_iff] at hm0
      obtain ⟨p, hp, hEq'⟩ := hm0
      simp only [support_pure, Set.mem_singleton_iff] at hEq'
      rcases hEq' with rfl
      subst hEq
      exact ⟨sizeInv_mono (by omega) (redOracleSign'_sizeInv C hsz hp),
        redOracleSign'_taggs_cap C hszCap htgCap hp⟩
  | sign'' sid =>
    simp only [isRoQuery, isSignPrimeQuery, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun hb => ?_, fun z hz => ?_⟩
    · apply le_of_eq
      apply prEvent_eq_zero_of_forall_mem_support
      intro z hz hbad
      obtain ⟨res, stMid, aomdlMid, rfl, hm⟩ :=
        mem_support_sign''_plainReply C qS xs sid st aomdlSt z hz
      unfold redOracleSign'' at hm
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hm
      cases hf : st.S'.find? (fun p => decide (p.1 = sid)) with
      | none =>
        rw [hf, StateT.run_pure, simulateQ_pure, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hm
        rcases (Prod.mk.inj (Prod.mk.inj hm).1).2 with rfl
        simp [hb] at hbad
      | some pairS' =>
        rcases pairS' with ⟨_, primed⟩
        rw [hf] at hm
        dsimp only at hm
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
          bind_assoc, pure_bind, simulateQ_bind, mem_support_bind_iff] at hm
        obtain ⟨⟨optS, aomdl1⟩, _, hm2⟩ := hm
        cases optS with
        | none =>
          simp only [StateT.run_pure, simulateQ_pure, support_pure,
            Set.mem_singleton_iff] at hm2
          rcases (Prod.mk.inj (Prod.mk.inj hm2).1).2 with rfl
          simp [hb] at hbad
        | some sVal =>
          simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hm2
          rcases (Prod.mk.inj (Prod.mk.inj hm2).1).2 with rfl
          simp [hb] at hbad
    · obtain ⟨res, stMid, aomdlMid, rfl, hm⟩ :=
        mem_support_sign''_plainReply C qS xs sid st aomdlSt z hz
      have hsz' := redOracleSign''_sizeInv C hsz hm
      have htgEq : stMid.taggs = st.taggs := by
        unfold redOracleSign'' at hm
        rw [StateT.run_bind, StateT.run_get, pure_bind] at hm
        cases hf : st.S'.find? (fun p => decide (p.1 = sid)) with
        | none =>
          rw [hf, StateT.run_pure, simulateQ_pure, StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at hm
          exact congrArg RedState.taggs (Prod.mk.inj (Prod.mk.inj hm).1).2
        | some pairS' =>
          rcases pairS' with ⟨_, primed⟩
          rw [hf] at hm
          dsimp only at hm
          simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
            bind_assoc, pure_bind, simulateQ_bind, mem_support_bind_iff] at hm
          obtain ⟨⟨optS, aomdl1⟩, _, hm2⟩ := hm
          cases optS with
          | none =>
            simp only [StateT.run_pure, simulateQ_pure, support_pure,
              Set.mem_singleton_iff] at hm2
            exact congrArg RedState.taggs (Prod.mk.inj (Prod.mk.inj hm2).1).2
          | some sVal =>
            simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
              simulateQ_pure, support_pure, Set.mem_singleton_iff] at hm2
            rcases (Prod.mk.inj (Prod.mk.inj hm2).1).2 with rfl
            rfl
      exact ⟨hsz', fun tg htg => htgCap tg (htgEq ▸ htg)⟩

/-- Multi-step hazard and size induction across `program`. -/
theorem simulate_redHandler_bad_and_size {qS capM capD capK : ℕ} {xs : List (ZMod n)}
    (program : OracleComp
      (explainedSpec (ZMod n) (AGM.Group n E) (Request M) (Reply n M))
      (Explained (ZMod n) (M × ZMod n × List ℕ) (AGM.Group n E))) :
    ∀ {bS bS' bH u : ℕ} {st : RedState n E X M} {aomdlSt : InteractiveState n}
      (hinv : RedInv C qS xs bS st aomdlSt)
      (hsz : SizeInv u st)
      (htgCap : ∀ tg ∈ st.taggs, tg.L.length ≤ capK)
      (huCap : u + bH + (capD + 1) * bS' + capD ≤ capM)
      (halg : IsAlgebraic (AGM.representedBasis C (xs.map C.mulG) st.reps) program)
      (hS : IsQueryBoundP program (fun q => isSignQuery q = true) bS)
      (hS' : IsQueryBoundP program (fun q => isSignPrimeQuery q = true) bS')
      (hH : IsQueryBoundP program (fun q => isRoQuery q = true) bH)
      (hEnv : IsQueryBoundP program (fun q => queryEnvelopeOK capD capK q = false) 0),
      (st.bad = false →
        Pr{let z ← (simulateQ (aomdlHandler C)
             ((simulateQ (redHandler C qS (xs.map C.mulG)) program).run st)).run aomdlSt}[
             z.1.2.bad = true] ≤
          ((bH + (2 * capD + 1) * bS' : ℕ) : ENNReal) * stepEps qS capM capK n) ∧
        ∀ z ∈ support ((simulateQ (aomdlHandler C)
            ((simulateQ (redHandler C qS (xs.map C.mulG)) program).run st)).run aomdlSt),
          SizeInv (u + bH + (capD + 1) * bS') z.1.2 ∧
            ∀ tg ∈ z.1.2.taggs, tg.L.length ≤ capK := by
  induction program using OracleComp.inductionOn with
  | pure out =>
    intro bS bS' bH u st aomdlSt _ hsz htgCap _ _ _ _ _ _
    refine ⟨fun hb => by simp [hb], fun z hz => ?_⟩
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rcases (Prod.mk.inj (Prod.mk.inj hz).1).2 with rfl
    exact ⟨sizeInv_mono (by omega) hsz, htgCap⟩
  | query_bind q next ih =>
    intro bS bS' bH u st aomdlSt hinv hsz htgCap huCap halg hS hS' hH hEnv
    obtain ⟨hq, hn⟩ := (isAlgebraic_query _ _ _).mp halg
    rw [isQueryBoundP_query_bind_iff] at hS hS' hH hEnv
    have henvQ : queryEnvelopeOK capD capK q = true := by
      have h0 : ¬ (queryEnvelopeOK capD capK q = false) := by
        rcases hEnv.1 with h | h
        · exact h
        · omega
      exact Bool.eq_true_of_not_eq_false h0
    have hEnvNext : ∀ r, IsQueryBoundP (next r)
        (fun q => queryEnvelopeOK capD capK q = false) 0 := by
      intro r
      have h := hEnv.2 r
      simpa [henvQ] using h
    have huRo : isRoQuery q = true → u ≤ capM := by
      intro _
      omega
    have huSp : isSignPrimeQuery q = true → u + 2 * capD ≤ capM := by
      intro hsp
      have hbS'Pos : 0 < bS' := hS'.1.resolve_left (not_not.mpr hsp)
      have hmul : capD + 1 ≤ (capD + 1) * bS' :=
        Nat.le_mul_of_pos_right (capD + 1) hbS'Pos
      omega
    have hdisj : ¬ (isRoQuery q = true ∧ isSignPrimeQuery q = true) := by
      rcases q with ⟨⟨req, _⟩, _⟩
      cases req <;> simp [isRoQuery, isSignPrimeQuery]
    obtain ⟨hstepBad, hstepSz⟩ := redHandler_bad_and_size C (capM := capM)
      (capD := capD) (capK := capK) q hinv hq hsz htgCap henvQ huRo huSp
    set u' := if isRoQuery q = true then u + 1
      else if isSignPrimeQuery q = true then u + capD + 1 else u
    set bH' := if isRoQuery q = true then bH - 1 else bH
    set bS'' := if isSignPrimeQuery q = true then bS' - 1 else bS'
    have huEq : u' + bH' + (capD + 1) * bS'' ≤ u + bH + (capD + 1) * bS' := by
      by_cases hr : isRoQuery q = true
      · have hbHPos : 0 < bH := hH.1.resolve_left (not_not.mpr hr)
        have hsp : isSignPrimeQuery q = false :=
          Bool.eq_false_iff.mpr (fun h => hdisj ⟨hr, h⟩)
        simp [u', bH', bS'', hr, hsp]
        omega
      · by_cases hsp : isSignPrimeQuery q = true
        · have hbS'Pos : 0 < bS' := hS'.1.resolve_left (not_not.mpr hsp)
          simp only [u', bH', bS'', hr, hsp, ↓reduceIte, Bool.false_eq_true]
          have hmul : (capD + 1) * (bS' - 1) + (capD + 1) = (capD + 1) * bS' := by
            rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hbS'Pos]
          omega
        · simp [u', bH', bS'', hr, hsp]
    constructor
    · intro hb
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      have htail : ∀ z ∈ support ((simulateQ (aomdlHandler C)
            ((redHandler C qS (xs.map C.mulG) q).run st)).run aomdlSt),
          ¬ z.1.2.bad = true →
          Pr{let w ← (simulateQ (aomdlHandler C)
               ((simulateQ (redHandler C qS (xs.map C.mulG)) (next z.1.1)).run z.1.2)).run z.2}[
               w.1.2.bad = true] ≤
            ((bH' + (2 * capD + 1) * bS'' : ℕ) : ENNReal) * stepEps qS capM capK n := by
        rintro ⟨⟨reply, stMid⟩, aomdlMid⟩ hz hnb
        obtain ⟨hinvMid, hbasisEq⟩ := redHandler_spec C hinv hq hS.1 hz
        obtain ⟨hszMid, htgMid⟩ := hstepSz _ hz
        exact (ih reply hinvMid hszMid htgMid (by omega)
          (by rw [hbasisEq]; exact hn reply)
          (hS.2 reply) (hS'.2 reply) (hH.2 reply) (hEnvNext reply)).1 (Bool.eq_false_iff.mpr hnb)
      refine (prEvent_bind_le_prEvent_add_of_support _ _ _ _ htail).trans ?_
      refine (add_le_add (hstepBad hb) le_rfl).trans ?_
      by_cases hr : isRoQuery q = true
      · have hbHPos : 0 < bH := hH.1.resolve_left (not_not.mpr hr)
        have hsp : isSignPrimeQuery q = false :=
          Bool.eq_false_iff.mpr (fun h => hdisj ⟨hr, h⟩)
        simp only [hr, hsp, ↓reduceIte, bH', bS'', Bool.false_eq_true]
        have hnat : 1 + (bH - 1 + (2 * capD + 1) * bS') = bH + (2 * capD + 1) * bS' := by omega
        calc
          stepEps qS capM capK n +
              ((bH - 1 + (2 * capD + 1) * bS' : ℕ) : ENNReal) * stepEps qS capM capK n
              = (((1 + (bH - 1 + (2 * capD + 1) * bS') : ℕ) : ENNReal)) *
                  stepEps qS capM capK n := by
                push_cast; ring
          _ = ((bH + (2 * capD + 1) * bS' : ℕ) : ENNReal) * stepEps qS capM capK n := by
                rw [hnat]
        exact le_rfl
      · by_cases hsp : isSignPrimeQuery q = true
        · have hbS'Pos : 0 < bS' := hS'.1.resolve_left (not_not.mpr hsp)
          simp only [hr, hsp, ↓reduceIte, bH', bS'', Bool.false_eq_true]
          have hmul : (2 * capD + 1) + (2 * capD + 1) * (bS' - 1) = (2 * capD + 1) * bS' := by
            rw [Nat.add_comm, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hbS'Pos]
          have hnat : (2 * capD + 1) + (bH + (2 * capD + 1) * (bS' - 1)) =
              bH + (2 * capD + 1) * bS' := by omega
          calc
            ((2 * capD + 1 : ℕ) : ENNReal) * stepEps qS capM capK n +
                ((bH + (2 * capD + 1) * (bS' - 1) : ℕ) : ENNReal) * stepEps qS capM capK n
                = ((((2 * capD + 1) + (bH + (2 * capD + 1) * (bS' - 1)) : ℕ) : ENNReal)) *
                    stepEps qS capM capK n := by
                  push_cast; ring
            _ = ((bH + (2 * capD + 1) * bS' : ℕ) : ENNReal) * stepEps qS capM capK n := by
                  rw [hnat]
          exact le_rfl
        · simp [hr, hsp, bH', bS'']
    · intro w hw
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        mem_support_bind_iff] at hw
      obtain ⟨⟨⟨reply, stMid⟩, aomdlMid⟩, hz, hwTail⟩ := hw
      obtain ⟨hinvMid, hbasisEq⟩ := redHandler_spec C hinv hq hS.1 hz
      obtain ⟨hszMid, htgMid⟩ := hstepSz _ hz
      obtain ⟨hszEnd, htgEnd⟩ := (ih reply hinvMid hszMid htgMid (by omega)
        (by rw [hbasisEq]; exact hn reply)
        (hS.2 reply) (hS'.2 reply) (hH.2 reply) (hEnvNext reply)).2 w hwTail
      exact ⟨sizeInv_mono huEq hszEnd, htgEnd⟩

/-- Total bad-event probability bound across `qH` direct RO queries, `qS'`
Round-2 `Sign'` queries (depth `≤ capD`, key-list length `≤ capK`), `qS`
Round-1 `Sign` queries, and final verification: polynomial `O(q⁴ / n)` shape. -/
noncomputable def badBound (qS qS' qH capD capK n : ℕ) : ENNReal :=
  ((qH + (2 * capD + 1) * qS' + capD + 1 : ℕ) : ENNReal) *
    stepEps qS (qH + (capD + 1) * qS' + capD) capK n

/-- Final verification phase (`redFinishProb`) sets `bad = true` with probability
at most `(capD + 1) * stepEps qS capM capK n` when the decoded forge respects
`(capD, capK)`. -/
theorem redFinishProb_bad_le {qS capM capD capK budget u : ℕ}
    {xs : List (ZMod n)} {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (out : Explained (ZMod n) (M × ZMod n × List ℕ) (AGM.Group n E))
    (hinv : RedInv C qS xs budget st aomdlSt)
    (houtValid : out.Valid (AGM.representedBasis C (xs.map C.mulG) st.reps))
    (hsz : SizeInv u st)
    (htgCap : ∀ tg ∈ st.taggs, tg.L.length ≤ capK)
    (huM : u + capD ≤ capM)
    (hD : out.value.data.2.2.length ≤ capD)
    (hK : ∀ k ∈ out.value.data.2.2, k ≤ capK)
    (hb : st.bad = false) :
    Pr{let p ← (redFinishProb C qS (((xs.map C.mulG)[0]?).getD 0) out).run st}[
        p.2.bad = true] ≤
      ((capD + 1 : ℕ) : ENNReal) * stepEps qS capM capK n := by
  unfold redFinishProb
  set f := decodeForge out.value
  by_cases hcond : (!(decide (0 < f.levels.length) &&
      decide (∀ L ∈ f.levels, L.length < n) && decide (f.R ≠ 0))) = true
  · change Pr{let p ← StateT.run (if (!(decide (0 < f.levels.length) &&
        decide (∀ L ∈ f.levels, L.length < n) && decide (f.R ≠ 0))) = true then _ else _) st}[
        p.2.bad = true] ≤ _
    rw [hcond]
    simp [hb]
  · change Pr{let p ← StateT.run (if (!(decide (0 < f.levels.length) &&
        decide (∀ L ∈ f.levels, L.length < n) && decide (f.R ≠ 0))) = true then _ else _) st}[
        p.2.bad = true] ≤ _
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hAllLt : ∀ L ∈ f.levels, L.length < n :=
      (by simpa using hcond : (¬f.levels = [] ∧ ∀ L ∈ f.levels, L.length < n) ∧ f.R ≠ 0).1.2
    rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind]
    set sizes := out.value.data.2.2
    set repR := AGM.flattenAt (2 * qS + 1) st.reps out 0
    set rLs := (List.range sizes.length).map fun d =>
      (List.range (sizes[d]?.getD 0)).map fun k =>
        AGM.flattenAt (2 * qS + 1) st.reps out (1 + (sizes.take d).sum + k)
    have hfLen : f.levels.length = sizes.length := by
      simp [f, decodeForge, sizes]
    have hLlt : ∀ d ∈ List.range f.levels.length, ((f.levels[d]?).getD []).length < n := by
      intro d hd
      have hd' : d < f.levels.length := List.mem_range.mp hd
      have hget : (f.levels[d]?).getD [] = f.levels[d] := by simp [hd']
      rw [hget]
      exact hAllLt _ (List.getElem_mem hd')
    have hLcap : ∀ d ∈ List.range f.levels.length, ((f.levels[d]?).getD []).length ≤ capK := by
      intro d hd
      have hd' : d < f.levels.length := List.mem_range.mp hd
      have hds : d < sizes.length := hfLen ▸ hd'
      have hlen : ((f.levels[d]?).getD []).length = (sizes[d]?).getD 0 := by
        simp [f, decodeForge, sizes, hds]
      rw [hlen]
      have hmem : sizes[d] ∈ sizes := List.getElem_mem hds
      simpa [hds] using hK _ hmem
    have hrLen : ∀ d ∈ List.range f.levels.length,
        ∀ k < ((f.levels[d]?).getD []).length,
          ((((rLs[d]?).getD [])[k]?).getD (AlgRep.zero (2 * qS + 1))).betas.length =
            2 * qS + 1 := by
      intro d hd k hk
      have hd' : d < f.levels.length := List.mem_range.mp hd
      have hds : d < sizes.length := hfLen ▸ hd'
      have hk' : k < sizes[d] := by
        simpa [f, decodeForge, sizes, hds] using hk
      simp [rLs, hds, hk']
    have hrEval : ∀ d ∈ List.range f.levels.length,
        ∀ k < ((f.levels[d]?).getD []).length,
          ((((rLs[d]?).getD [])[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C (xs.map C.mulG) =
            (((f.levels[d]?).getD [])[k]?).getD 0 := by
      intro d hd k hk
      have hd' : d < f.levels.length := List.mem_range.mp hd
      have hds : d < sizes.length := hfLen ▸ hd'
      have hk' : k < sizes[d] := by
        simpa [f, decodeForge, sizes, hds] using hk
      have hreps' : ∀ r ∈ st.reps, r.betas.length = xs.length := by
        rw [hinv.xs_len]; exact hinv.reps_len
      have hf := AGM.eval_flattenAt C xs st.reps hreps' out houtValid
        (1 + (sizes.take d).sum + k)
      rw [hinv.xs_len] at hf
      simp only [rLs, f, decodeForge, sizes, List.getElem?_map, List.getElem?_range,
        hds, Option.map_some, Option.getD_some, List.getElem?_eq_getElem, hk']
      exact hf
    have hstep1 :
        Pr{let p ← ((List.range f.levels.length).mapM fun d =>
            ensureKeyList C qS (((xs.map C.mulG)[0]?).getD 0)
              ((f.levels[d]?).getD []) ((rLs[d]?).getD [])).run st}[p.2.bad = true] ≤
          (capD : ENNReal) * stepEps qS capM capK n := by
      have h1 := mapM_ensureKeyList_bad_le_stepEps C (capM := capM) (capK := capK)
        f.levels rLs (List.range f.levels.length) u st hinv hb hsz
        (by simp [hfLen]; omega) htgCap hLlt hLcap hrLen hrEval
      refine h1.trans ?_
      apply mul_le_mul_of_nonneg_right _ zero_le
      simp only [List.length_range]
      exact_mod_cast (hfLen ▸ hD)
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun x => x.2.bad = true) _
      (ε := stepEps qS capM capK n) ?_).trans ?_
    · rintro ⟨Qs, st1⟩ hm1 hnb1
      have hb1 : st1.bad = false := Bool.eq_false_iff.mpr hnb1
      obtain ⟨hinv1, _, _, _, _, _, _, _, _, _, _, _⟩ :=
        mapM_ensureKeyList_spec C
          (fun d => (f.levels[d]?).getD [])
          (fun d => (rLs[d]?).getD [])
          (List.range f.levels.length) hinv hLlt hrLen hrEval hm1
      obtain ⟨hsz1, hsz2, hsz3, hsz4, hsz5, hsz6⟩ :=
        mapM_ensureKeyList_size C f.levels rLs (List.range f.levels.length) st st1 Qs hm1
      have hszSt1 : SizeInv capM st1 := by
        obtain ⟨htg, htni, htn, hts, hlf, htp⟩ := hsz
        simp only [List.length_range] at hsz1 hsz5
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
      by_cases hQ0 : (!(decide (∀ Q ∈ Qs, Q ≠ 0))) = true
      · simp [hQ0, hb1]
      · simp only [hQ0, Bool.false_eq_true, ↓reduceIte]
        rw [StateT.run_bind]
        refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun x => x.2.bad = true) _
          (ε := 0) ?_).trans ?_
        · rintro ⟨_, st2⟩ _ hnb2
          have hb2 : st2.bad = false := Bool.eq_false_iff.mpr hnb2
          simp [StateT.run_get, hb2]
        · rw [add_zero]
          exact redQueryHsig_bad_le_stepEps C (capM := capM) (capK := capK)
            f.R repR ((Qs[0]?).getD 0) f.m hinv1 (by simp [repR]) hb1 hszSt1
    · refine (add_le_add hstep1 le_rfl).trans ?_
      apply le_of_eq
      push_cast
      ring

private theorem mem_support_simulate_redHandler_fst {qS : ℕ} {Xs : List E}
    (program : OracleComp
      (explainedSpec (ZMod n) (AGM.Group n E) (Request M) (Reply n M))
      (Explained (ZMod n) (M × ZMod n × List ℕ) (AGM.Group n E))) :
    ∀ {st : RedState n E X M} {aomdlSt : InteractiveState n} {z},
      z ∈ support ((simulateQ (aomdlHandler C)
        ((simulateQ (redHandler C qS Xs) program).run st)).run aomdlSt) →
      z.1.1 ∈ support program := by
  induction program using OracleComp.inductionOn with
  | pure out =>
    intro st aomdlSt z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp
  | query_bind q next ih =>
    intro st aomdlSt z hz
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      mem_support_bind_iff] at hz
    obtain ⟨⟨⟨reply, stMid⟩, aomdlMid⟩, _, hzTail⟩ := hz
    have hmem : z.1.1 ∈ support (next reply) := ih reply hzTail
    rw [mem_support_bind_iff]
    exact ⟨reply, by simp, hmem⟩

/-- **Total bad-event probability bound (Nested MuSig2 EUF-CMA, Theorem 2)**:
across `qS` Round-1 `Sign` queries, `qS'` Round-2 `Sign'` queries (depth `≤ capD`,
key-list length `≤ capK`), `qH` direct random-oracle queries, and a forge output
respecting `(capD, capK)`, `runCore` sets `bad = true` with probability at most
`badBound qS qS' qH capD capK n`. -/
theorem runCore_bad_le (qS qS' qH capD capK : ℕ)
    (adv : AlgebraicNestedAdversary n E M)
    (hS : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => isSignQuery q = true) qS)
    (hS' : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => isSignPrimeQuery q = true) qS')
    (hH : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => isRoQuery q = true) qH)
    (hEnv : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => queryEnvelopeOK capD capK q = false) 0)
    (hForgeEnv : ∀ pk1 out, out ∈ support (adv.main (AGM.initial C.G pk1)) →
      out.value.data.2.2.length ≤ capD ∧ ∀ k ∈ out.value.data.2.2, k ≤ capK) :
    Pr{let xs ← (List.range (2 * qS + 1)).mapM
         fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n))
       let p ← (simulateQ (aomdlHandler C)
         (runCore C qS (xs.map C.mulG) adv)).run ⟨xs, [], false⟩}[p.1.2.bad = true] ≤
      badBound qS qS' qH capD capK n := by
  suffices key : ∀ xs ∈ support ((List.range (2 * qS + 1)).mapM
        fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n))),
      Pr{let p ← (simulateQ (aomdlHandler C)
        (runCore C qS (xs.map C.mulG) adv)).run ⟨xs, [], false⟩}[p.1.2.bad = true] ≤
        badBound qS qS' qH capD capK n by
    have h0 := prEvent_bind_le_prEvent_add_of_support
      ((List.range (2 * qS + 1)).mapM fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n)))
      (fun xs => (simulateQ (aomdlHandler C)
        (runCore C qS (xs.map C.mulG) adv)).run ⟨xs, [], false⟩)
      (fun _ => False)
      (fun p => p.1.2.bad = true)
      (ε := badBound qS qS' qH capD capK n)
      (fun xs hxs _ => key xs hxs)
    simpa using h0
  intro xs hxsMem
  have hxsLen : xs.length = 2 * qS + 1 := by
    have hgen : ∀ (l : List ℕ) (ys : List (ZMod n)),
        ys ∈ support (l.mapM fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n))) →
        ys.length = l.length := by
      intro l
      induction l with
      | nil =>
        intro ys h
        simp only [List.mapM_nil, support_pure, Set.mem_singleton_iff] at h
        simp [h]
      | cons _ tl ih =>
        intro ys h
        simp only [List.mapM_cons, mem_support_bind_iff, support_pure,
          Set.mem_singleton_iff] at h
        obtain ⟨x, _, zs, hzs, rfl⟩ := h
        simp [ih zs hzs]
    simpa using hgen (List.range (2 * qS + 1)) xs hxsMem
  set capM := qH + (capD + 1) * qS' + capD
  set pk1 := ((xs.map C.mulG)[0]?).getD 0
  have hinv0 : RedInv C qS xs qS
      (RedState.init (n := n) (E := E) (X := X) (M := M) qS) ⟨xs, [], false⟩ :=
    redInv_init C qS xs hxsLen
  have halg0 : IsAlgebraic
      (AGM.representedBasis C (xs.map C.mulG)
        (RedState.init (n := n) (E := E) (X := X) (M := M) qS).reps)
      (adv.main (AGM.initial C.G pk1)) := by
    cases xs with
    | nil => simp at hxsLen
    | cons x0 xs' =>
      have hlen' : (x0 :: xs').length = 2 * qS + 1 := hxsLen
      have hpk1 : pk1 = C.mulG x0 := by simp [pk1]
      have hbasis := AGM.representedBasis_initial C x0 xs'
      simp only [RedState.init, hlen'] at hbasis ⊢
      rw [hbasis, hpk1]
      exact adv.algebraic (AGM.initial C.G (C.mulG x0))
  obtain ⟨hsimBad, hsimSz⟩ := simulate_redHandler_bad_and_size C (capM := capM)
    (capD := capD) (capK := capK)
    (adv.main (AGM.initial C.G pk1)) hinv0 (sizeInv_init qS) (by simp [RedState.init])
    (by omega) halg0 (hS pk1) (hS' pk1) (hH pk1) (hEnv pk1)
  have hrun :
      (simulateQ (aomdlHandler C) (runCore C qS (xs.map C.mulG) adv)).run ⟨xs, [], false⟩ =
      (do
        let z ← (simulateQ (aomdlHandler C)
          ((simulateQ (redHandler C qS (xs.map C.mulG))
            (adv.main (AGM.initial C.G pk1))).run (RedState.init qS))).run ⟨xs, [], false⟩
        (simulateQ (aomdlHandler C)
          ((liftRedProb (redFinishProb C qS pk1 z.1.1)).run z.1.2)).run z.2) := by
    simp [runCore, pk1, simulateQ_bind, StateT.run_bind]
  rw [hrun]
  have htail : ∀ z ∈ support ((simulateQ (aomdlHandler C)
        ((simulateQ (redHandler C qS (xs.map C.mulG))
          (adv.main (AGM.initial C.G pk1))).run (RedState.init qS))).run ⟨xs, [], false⟩),
      ¬ z.1.2.bad = true →
      Pr{let p ← (simulateQ (aomdlHandler C)
           ((liftRedProb (redFinishProb C qS pk1 z.1.1)).run z.1.2)).run z.2}[
           p.1.2.bad = true] ≤
        ((capD + 1 : ℕ) : ENNReal) * stepEps qS capM capK n := by
    rintro ⟨⟨out, stSim⟩, aomdlSim⟩ hz hnb
    obtain ⟨⟨bSim, hinvSim⟩, houtValid⟩ := simulate_redHandler_spec C
      (adv.main (AGM.initial C.G pk1)) hinv0 halg0 (hS pk1) hz
    obtain ⟨hszSim, htgSim⟩ := hsimSz _ hz
    have houtMem : out ∈ support (adv.main (AGM.initial C.G pk1)) :=
      mem_support_simulate_redHandler_fst C _ hz
    obtain ⟨hD, hK⟩ := hForgeEnv pk1 out houtMem
    rw [simulate_liftRedProb, prEvent_map]
    exact redFinishProb_bad_le C (capM := capM) (capD := capD) (capK := capK)
      out hinvSim houtValid hszSim htgSim (by omega) hD hK (Bool.eq_false_iff.mpr hnb)
  refine (prEvent_bind_le_prEvent_add_of_support _ _ _ _ htail).trans ?_
  refine (add_le_add (hsimBad rfl) le_rfl).trans ?_
  apply le_of_eq
  unfold badBound
  change (((qH + (2 * capD + 1) * qS' : ℕ) : ENNReal) * stepEps qS capM capK n) +
      ((capD + 1 : ℕ) : ENNReal) * stepEps qS capM capK n =
    ((qH + (2 * capD + 1) * qS' + capD + 1 : ℕ) : ENNReal) * stepEps qS capM capK n
  push_cast
  ring

end HandlerInduction

end Taproot.NestedEUF.Probability
