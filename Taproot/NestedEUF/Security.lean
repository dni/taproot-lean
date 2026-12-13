-- Copyright (c) The Bitcoin Core developers
-- Distributed under the MIT software license, see the accompanying
-- file COPYING or http://www.opensource.org/licenses/mit-license.php.
import Taproot.NestedEUF.Bridge
import Taproot.NestedEUF.Extract
import Taproot.NestedEUF.Probability

open OracleComp OracleSpec GroupModel.Interaction

/-!
# Nested MuSig2 EUF-CMA security under interactive AOMDL in AGM+ROM (Theorem 2)

Assembles:
1. Exact erasure equivalence (`Bridge.nestedAdvantage_eq_runCore`),
2. Deterministic Schur extraction on every accepted non-`bad` execution
   (`Reduction.run_extract` for depth `Λ ≥ 1`, with depth-one /
   depth-at-most-two specializations), and
3. Union-bound hazard bound on `st.bad` (`Probability.runCore_bad_le`),

yielding `nested_euf_cma_aomdl` (depth `Λ ≤ capD`) and `nested_euf_cma_aomdl_depth_one`
(depth `Λ = 1`). Corresponds to Theorem 2 of ePrint 2026/223 with `RootFresh`
win freshness (a deliberate correction of Fig. 1 exact-tree matching).
-/

namespace Taproot.NestedEUF.Security

open Curve BIP340 DLC MuSig2 MuSig2Security
open AOMDL (AlgRep InteractiveState interactiveWinsBool
  aomdlInteractiveExperiment interactiveAdvantage AomdlFullSpec queryCh aomdlHandler)
open Taproot.NestedEUF (AlgebraicNestedAdversary NForge Request Reply isSignQuery
  isSignPrimeQuery isRoQuery nestedAdvantage decodeForge)
open Reduction Bridge Probability

section Helpers

private theorem prEvent_const_probComp {β : Type} (my : ProbComp β) (p : Prop) :
    prEvent ((fun _ => p) <$> my) = prEvent (pure p : ProbComp Prop) := by
  rw [map_eq_bind_pure_comp]
  exact prEvent_bind_const my (pure p)

/-- If every possible continuation output satisfies `Q` whenever the first draw satisfies `P`,
then `Pr[P]` of the first draw is at most `Pr[Q]` of the final output. -/
private theorem prEvent_le_bind_of_forall_support {α β : Type}
    (mx : ProbComp α) (fy : α → ProbComp β) (P : α → Prop) (Q : β → Prop)
    (h : ∀ a ∈ support mx, P a → ∀ b ∈ support (fy a), Q b) :
    Pr{let a ← mx}[P a] ≤ Pr{let b ← mx >>= fy}[Q b] := by
  have hL : Pr{let a ← mx}[P a] =
      prEvent (mx >>= fun a => (fun _ => P a) <$> fy a) := by
    change prEvent (P <$> mx) = _
    rw [map_eq_bind_pure_comp]
    exact prEvent_bind_congr_of_support mx _ _
      fun a _ => (prEvent_const_probComp (fy a) (P a)).symm
  have hR : Pr{let b ← mx >>= fy}[Q b] = prEvent (mx >>= fun a => Q <$> fy a) := by
    change prEvent (Q <$> (mx >>= fy)) = _
    rw [map_bind]
  rw [hL, hR]
  exact prEvent_bind_mono_of_support mx _ _ fun a ha =>
    prEvent_mono_of_support (fy a) (fun _ => P a) Q fun b hb hPa => h a ha hPa b hb

/-- Splitting an event on a Boolean bad flag. -/
private theorem prEvent_le_and_flag_add {α : Type} (mx : ProbComp α) (p : α → Prop)
    (bad : α → Bool) :
    Pr{let x ← mx}[p x] ≤
      Pr{let x ← mx}[p x ∧ bad x = false] + Pr{let x ← mx}[bad x = true] := by
  refine (prEvent_mono mx p (fun x => (p x ∧ bad x = false) ∨ bad x = true) ?_).trans
    (prEvent_or_le mx _ _)
  intro x hx
  cases hb : bad x
  · exact Or.inl ⟨hx, rfl⟩
  · exact Or.inr rfl

end Helpers

section Main

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

private theorem mem_support_replicate_unif_length :
    ∀ (k : ℕ) (xs : List (ZMod n)),
      xs ∈ support ((List.range k).mapM fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n))) →
      xs.length = k := by
  have hgen : ∀ (l : List ℕ) (xs : List (ZMod n)),
      xs ∈ support (l.mapM fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n))) →
      xs.length = l.length := by
    intro l
    induction l with
    | nil =>
      intro xs h
      simp only [List.mapM_nil, support_pure, Set.mem_singleton_iff] at h
      simp [h]
    | cons _ tl ih =>
      intro xs h
      simp only [List.mapM_cons, mem_support_bind_iff, support_pure,
        Set.mem_singleton_iff] at h
      obtain ⟨x, _, zs, hzs, rfl⟩ := h
      simp [ih zs hzs]
  intro k xs h
  simpa using hgen (List.range k) xs h

private theorem mem_support_simulate_redHandler_fst' {α : Type} {qS : ℕ} {Xs : List E}
    (program : OracleComp
      (explainedSpec (ZMod n) (AGM.Group n E) (Request M) (Reply n M)) α)
    {st : RedState n E X M} {aomdlSt : InteractiveState n}
    {z : (α × RedState n E X M) × InteractiveState n}
    (hz : z ∈ support ((simulateQ (aomdlHandler C)
      ((simulateQ (redHandler C qS Xs) program).run st)).run aomdlSt)) :
    z.1.1 ∈ support program := by
  induction program using OracleComp.inductionOn generalizing st aomdlSt with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      mem_support_bind_iff] at hz
    obtain ⟨⟨⟨reply, stMid⟩, aomdlMid⟩, _, hzTail⟩ := hz
    have hmem : z.1.1 ∈ support (next reply) := ih reply hzTail
    rw [mem_support_bind_iff]
    exact ⟨reply, by simp, hmem⟩

private theorem simulate_liftRedProb' {α : Type}
    (m : StateT (RedState n E X M) ProbComp α)
    (st : RedState n E X M) (aomdlSt : InteractiveState n) :
    (simulateQ (aomdlHandler C) ((liftRedProb m).run st)).run aomdlSt =
      (·, aomdlSt) <$> m.run st :=
  Taproot.MuSig2EUF.Reduction.simulate_liftComp_aomdl C (m.run st) aomdlSt

private theorem redQueryHagg_Q_eq {dom : Taproot.MuSig2EUF.HaggDom E}
    {st st' : RedState n E X M} {v : ZMod n}
    (h : (v, st') ∈ support ((redQueryHagg (n := n) (X := X) (M := M) dom).run st)) :
    st'.Q = st.Q := by
  unfold redQueryHagg at h
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
  cases hf : st.hagg.find? (fun p => decide (p.1 = dom)) with
  | some _ =>
    rw [hf, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
    exact congrArg RedState.Q (Prod.mk.inj h).2
  | none =>
    rw [hf] at h
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_set, pure_bind, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, _, rfl⟩ := h
    rfl

private theorem mapM_redQueryHagg_Q_eq (L : List E) :
    ∀ (l' : List E) {st st' : RedState n E X M} {v : List (ZMod n)},
      (v, st') ∈ support ((l'.mapM fun P' =>
        redQueryHagg (n := n) (X := X) (M := M) (L, P')).run st) → st'.Q = st.Q
  | [], _, _, _, h => by
    simp only [List.mapM_nil, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at h
    exact congrArg RedState.Q h.2
  | P' :: tl, st, st', v, h => by
    simp only [List.mapM_cons, StateT.run_bind, mem_support_bind_iff] at h
    obtain ⟨⟨_, s1⟩, h1, h2⟩ := h
    simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2
    obtain ⟨⟨_, s2⟩, hm2, _, rfl⟩ := h2
    exact (mapM_redQueryHagg_Q_eq L tl hm2).trans (redQueryHagg_Q_eq h1)

private theorem mem_support_stateT_pure {α : Type} {a b : α} {st st' : RedState n E X M}
    (h : (a, st') ∈ support ((pure b : StateT (RedState n E X M) ProbComp α).run st)) :
    st' = st := by
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
  exact h.2

private theorem ensureKeyList_Q_eq {qS : ℕ} {pk1 : E} {L : List E}
    {keyReps : List (AlgRep (ZMod n))} {st st' : RedState n E X M} {Q : E}
    (h : (Q, st') ∈ support ((ensureKeyList C qS pk1 L keyReps).run st)) :
    st'.Q = st.Q := by
  unfold ensureKeyList at h
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
  split at h
  · rw [mem_support_bind_iff] at h
    obtain ⟨⟨_, stA⟩, hA, hB⟩ := h
    have hQA : stA.Q = st.Q := mapM_redQueryHagg_Q_eq L L hA
    simp only [StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind, StateT.run_pure,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hB
    rw [hB.2]; exact hQA
  · rw [mem_support_bind_iff] at h
    obtain ⟨⟨_, stA⟩, hA, hB⟩ := h
    rw [mem_support_stateT_pure hB]
    exact mapM_redQueryHagg_Q_eq L L hA

private theorem mapM_ensureKeyList_Q_eq {α : Type} {qS : ℕ} {pk1 : E}
    (fL : α → List E) (fR : α → List (AlgRep (ZMod n))) :
    ∀ (xs : List α) {st st' : RedState n E X M} {Qs : List E},
      (Qs, st') ∈ support ((xs.mapM fun x => ensureKeyList C qS pk1 (fL x) (fR x)).run st) →
      st'.Q = st.Q
  | [], _, _, _, h => by
    simp only [List.mapM_nil, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at h
    exact congrArg RedState.Q h.2
  | x :: tl, st, st', Qs, h => by
    simp only [List.mapM_cons, StateT.run_bind, mem_support_bind_iff] at h
    obtain ⟨⟨_, s1⟩, h1, h2⟩ := h
    simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2
    obtain ⟨⟨_, s2⟩, hm2, _, rfl⟩ := h2
    exact (mapM_ensureKeyList_Q_eq fL fR tl hm2).trans (ensureKeyList_Q_eq C h1)

private theorem redQueryHnonInt_Q_eq {qS : ℕ} {R1 R2 Q : E}
    {st st' : RedState n E X M} {b : ZMod n}
    (h : (b, st') ∈ support ((redQueryHnonInt C qS R1 R2 Q).run st)) :
    st'.Q = st.Q := by
  unfold redQueryHnonInt at h
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
  cases hf : st.hnonInt.find? _ with
  | some _ =>
    rw [hf, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
    exact congrArg RedState.Q (Prod.mk.inj h).2
  | none =>
    rw [hf] at h
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
      pure_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, _, rfl⟩ := h
    rfl

private theorem mapM_redQueryHnonInt_Q_eq {α : Type} {qS : ℕ}
    (fR1 fR2 fQ : α → E) :
    ∀ (xs : List α) {st st' : RedState n E X M} {bs : List (ZMod n)},
      (bs, st') ∈ support ((xs.mapM fun x => redQueryHnonInt C qS (fR1 x) (fR2 x) (fQ x)).run st) →
      st'.Q = st.Q
  | [], _, _, _, h => by
    simp only [List.mapM_nil, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at h
    exact congrArg RedState.Q h.2
  | x :: tl, st, st', bs, h => by
    simp only [List.mapM_cons, StateT.run_bind, mem_support_bind_iff] at h
    obtain ⟨⟨_, s1⟩, h1, h2⟩ := h
    simp only [StateT.run_bind, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2
    obtain ⟨⟨_, s2⟩, hm2, _, rfl⟩ := h2
    exact (mapM_redQueryHnonInt_Q_eq fR1 fR2 fQ tl hm2).trans (redQueryHnonInt_Q_eq C h1)

private theorem redQueryHnon_Q_eq {qS : ℕ} {R1 R2 Q : E} {m : M}
    {st st' : RedState n E X M} {b : ZMod n}
    (h : (b, st') ∈ support ((redQueryHnon C qS R1 R2 Q m).run st)) :
    st'.Q = st.Q := by
  unfold redQueryHnon at h
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
  cases hf : st.hnon.find? _ with
  | some _ =>
    rw [hf, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
    exact congrArg RedState.Q (Prod.mk.inj h).2
  | none =>
    rw [hf] at h
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
      pure_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, _, rfl⟩ := h
    rfl

private theorem redQueryHsig_Q_eq {qS : ℕ} {pk1 R Q : E} {repR : AlgRep (ZMod n)} {m : M}
    {st st' : RedState n E X M} {c : ZMod n}
    (h : (c, st') ∈ support ((redQueryHsig C qS pk1 R repR Q m).run st)) :
    st'.Q = st.Q := by
  unfold redQueryHsig at h
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
  cases hf : st.hsig.find? _ with
  | some _ =>
    rw [hf, StateT.run_pure, support_pure, Set.mem_singleton_iff] at h
    exact congrArg RedState.Q (Prod.mk.inj h).2
  | none =>
    rw [hf] at h
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
      pure_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨_, _, _, rfl⟩ := h
    rfl

private theorem redOracleSign'_Q_depth {qS capD : ℕ} {Xs : List E} {sid : ℕ} {m : M}
    {sizes honestIdxs : List ℕ} {q : Explained (ZMod n) (Request M) (AGM.Group n E)}
    {st st' : RedState n E X M} {res : Option (ZMod n × ZMod n)}
    (hcapD : sizes.length ≤ capD)
    (hQ : ∀ p ∈ st.Q, 0 < p.1.length ∧ p.1.length ≤ capD)
    (hprob : (res, st') ∈ support ((redOracleSign' C qS Xs sid m sizes honestIdxs q).run st)) :
    ∀ p ∈ st'.Q, 0 < p.1.length ∧ p.1.length ≤ capD := by
  unfold redOracleSign' at hprob
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hprob
  cases hfS : st.S.find? (fun p => decide (p.1 = sid)) with
  | none =>
    rw [hfS] at hprob
    rw [mem_support_stateT_pure hprob]; exact hQ
  | some pairS =>
    rcases pairS with ⟨sidFound, openS⟩
    rw [hfS] at hprob
    dsimp only at hprob
    split_ifs at hprob with hpre
    · rw [mem_support_stateT_pure hprob]; exact hQ
    · have hpos : 0 < sizes.length := by
        have hok : signPrimeShapeOK (n := n) ((Xs[0]?).getD 0) sizes honestIdxs
            ((List.range sizes.length).map (levelKeysOf sizes (q.value.groups ()))) = true := by
          simpa using hpre
        unfold signPrimeShapeOK at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        exact hok.1.1.1
      rw [StateT.run_bind, mem_support_bind_iff] at hprob
      obtain ⟨⟨Qs, stA⟩, hmA, hrestA⟩ := hprob
      have hQA : stA.Q = st.Q := mapM_ensureKeyList_Q_eq C _ _ _ hmA
      split_ifs at hrestA
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hrestA
        rw [hrestA.2, hQA]; exact hQ
      · rw [StateT.run_bind, mem_support_bind_iff] at hrestA
        obtain ⟨⟨_, stB⟩, hmB, hrestB⟩ := hrestA
        have hQB : stB.Q = stA.Q := mapM_redQueryHnonInt_Q_eq C _ _ _ _ hmB
        rw [StateT.run_bind, mem_support_bind_iff] at hrestB
        obtain ⟨⟨_, stC⟩, hmC, hrestC⟩ := hrestB
        have hQC : stC.Q = stB.Q := redQueryHnon_Q_eq C hmC
        rw [StateT.run_bind, mem_support_bind_iff] at hrestC
        obtain ⟨⟨_, stD⟩, hmD, hrestD⟩ := hrestC
        have hQD : stD.Q = stC.Q := redQueryHsig_Q_eq C hmD
        simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_set,
          StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hrestD
        obtain ⟨_, rfl⟩ := hrestD
        intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp'
        · simp [hpos, hcapD]
        · rw [hQD, hQC, hQB, hQA] at hp'
          exact hQ p hp'

private theorem redHandler_Q_depth {qS capD capK : ℕ} {Xs : List E}
    (q : Explained (ZMod n) (Request M) (AGM.Group n E))
    (hEnv : queryEnvelopeOK capD capK q = true)
    {st st' : RedState n E X M} {aomdlSt aomdlSt' : InteractiveState n}
    {reply : Message (Reply n M q.value.data) (AGM.Group n E)}
    (hQ : ∀ p ∈ st.Q, 0 < p.1.length ∧ p.1.length ≤ capD)
    (hstep : ((reply, st'), aomdlSt') ∈ support ((simulateQ (aomdlHandler C)
      ((redHandler C qS Xs q).run st)).run aomdlSt)) :
    ∀ p ∈ st'.Q, 0 < p.1.length ∧ p.1.length ≤ capD := by
  rcases q with ⟨⟨req, groups⟩, coeff⟩
  cases req with
  | random k =>
    obtain ⟨_, v, _, hm⟩ :=
      mem_support_liftRedProb_plainReply C _ st st' aomdlSt aomdlSt' reply hstep
    have hm' : (v, st') ∈ support
        (do
          let a ← (unifSpec.query k : ProbComp (Fin (k + 1)))
          pure (a, st)) := hm
    rw [mem_support_bind_iff] at hm'
    obtain ⟨_, _, hEq⟩ := hm'
    simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hEq
    obtain ⟨_, rfl⟩ := hEq
    exact hQ
  | hagg arity =>
    simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_get,
      pure_bind, StateT.run_pure, support_map] at hstep
    obtain ⟨⟨_, _⟩, hm0, hEq⟩ := hstep
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨⟨_, rfl⟩, _⟩ := hEq
    rw [mem_support_bind_iff] at hm0
    obtain ⟨⟨_, st2⟩, hprob, hEq2⟩ := hm0
    simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hEq2
    obtain ⟨_, rfl⟩ := hEq2
    unfold redOracleHagg at hprob
    split_ifs at hprob
    · rw [StateT.run_bind, mem_support_bind_iff] at hprob
      obtain ⟨⟨_, st3⟩, hm2, hrest⟩ := hprob
      have hQ3 := ensureKeyList_Q_eq C hm2
      rw [redQueryHagg_Q_eq hrest, hQ3]; exact hQ
    · rw [redQueryHagg_Q_eq hprob]; exact hQ
  | hnonInt =>
    obtain ⟨_, _, _, hm⟩ :=
      mem_support_liftRedProb_plainReply C _ st st' aomdlSt aomdlSt' reply hstep
    unfold redOracleHnonInt at hm
    split_ifs at hm
    · rw [mem_support_stateT_pure hm]; exact hQ
    · rw [redQueryHnonInt_Q_eq C hm]; exact hQ
  | hnon m =>
    obtain ⟨_, _, _, hm⟩ :=
      mem_support_liftRedProb_plainReply C _ st st' aomdlSt aomdlSt' reply hstep
    unfold redOracleHnon at hm
    split_ifs at hm
    · rw [mem_support_stateT_pure hm]; exact hQ
    · rw [redQueryHnon_Q_eq C hm]; exact hQ
  | hsig m =>
    simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_get,
      pure_bind, StateT.run_pure, support_map] at hstep
    obtain ⟨⟨_, _⟩, hm0, hEq⟩ := hstep
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨⟨_, rfl⟩, _⟩ := hEq
    rw [mem_support_bind_iff] at hm0
    obtain ⟨⟨_, st2⟩, hprob, hEq2⟩ := hm0
    simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hEq2
    obtain ⟨_, rfl⟩ := hEq2
    unfold redOracleHsig at hprob
    split_ifs at hprob
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hprob
      rw [hprob.2]; exact hQ
    · have hQeq := redQueryHsig_Q_eq C hprob
      rw [hQeq]; exact hQ
  | sign sid =>
    change _ ∈ support ((simulateQ (aomdlHandler C)
      ((liftRedProb (redOracleSign qS Xs sid)).run st)).run aomdlSt) at hstep
    rw [simulate_liftRedProb', support_map] at hstep
    obtain ⟨⟨_, _⟩, hprob, hEq⟩ := hstep
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨⟨_, rfl⟩, _⟩ := hEq
    unfold redOracleSign at hprob
    simp only [StateT.run_bind, StateT.run_get, pure_bind] at hprob
    split_ifs at hprob
    · rw [mem_support_stateT_pure hprob]; exact hQ
    · simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hprob
      obtain ⟨_, rfl⟩ := hprob; exact hQ
    · rw [mem_support_stateT_pure hprob]; exact hQ
  | sign' sid m sizes honestIdxs =>
    simp only [queryEnvelopeOK, decide_eq_true_eq] at hEnv
    obtain ⟨_, _, _, hprob⟩ :=
      mem_support_liftRedProb_plainReply C _ st st' aomdlSt aomdlSt' reply hstep
    exact redOracleSign'_Q_depth C hEnv.1 hQ hprob
  | sign'' sid =>
    simp only [redHandler, StateT.run_bind, simulateQ_bind, StateT.run_pure,
      simulateQ_pure, mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hstep
    obtain ⟨⟨⟨_, st1⟩, _⟩, h1, ⟨_, rfl⟩, _⟩ := hstep
    unfold redOracleSign'' at h1
    simp only [StateT.run_bind, StateT.run_get, pure_bind, simulateQ_bind,
      simulateQ_pure] at h1
    split at h1
    · simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at h1
      rw [h1.1.2]; exact hQ
    · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
        simulateQ_bind, mem_support_bind_iff] at h1
      obtain ⟨⟨⟨res, stMid⟩, aomdlMid⟩, hqdl, htail⟩ := h1
      have hstMid : stMid = st := by
        obtain ⟨_, _, hEq⟩ := hqdl
        simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at hEq
        exact hEq.1.2
      subst stMid
      cases res with
      | none =>
        simp only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff,
          Prod.mk.injEq] at htail
        rw [htail.1.2]; exact hQ
      | some s =>
        simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
          simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at htail
        obtain ⟨⟨_, rfl⟩, _⟩ := htail
        exact hQ

private theorem simulate_redHandler_Q_depth {α : Type} {qS capD capK : ℕ} {Xs : List E}
    (program : OracleComp
      (explainedSpec (ZMod n) (AGM.Group n E) (Request M) (Reply n M)) α)
    (hEnv : IsQueryBoundP program (fun q => queryEnvelopeOK capD capK q = false) 0)
    {st st' : RedState n E X M} {aomdlSt aomdlSt' : InteractiveState n} {a : α}
    (hQ : ∀ p ∈ st.Q, 0 < p.1.length ∧ p.1.length ≤ capD)
    (hmem : ((a, st'), aomdlSt') ∈ support ((simulateQ (aomdlHandler C)
      ((simulateQ (redHandler C qS Xs) program).run st)).run aomdlSt)) :
    ∀ p ∈ st'.Q, 0 < p.1.length ∧ p.1.length ≤ capD := by
  induction program using OracleComp.inductionOn generalizing st aomdlSt with
  | pure x =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at hmem
    obtain ⟨⟨_, rfl⟩, _⟩ := hmem
    exact hQ
  | query_bind q next ih =>
    rw [isQueryBoundP_query_bind_iff] at hEnv
    have hqOK : queryEnvelopeOK capD capK q = true := by
      cases hq : queryEnvelopeOK capD capK q
      · have h0 := hEnv.1.resolve_left (by simp [hq])
        omega
      · rfl
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      mem_support_bind_iff] at hmem
    obtain ⟨⟨⟨reply, stMid⟩, aomdlMid⟩, hstep, htail⟩ := hmem
    have hQMid := redHandler_Q_depth C q hqOK hQ hstep
    have hnextEnv := hEnv.2 reply
    simp only [hqOK, Bool.true_eq_false, ↓reduceIte] at hnextEnv
    exact ih reply hnextEnv hQMid htail

/-- Joint output distribution of sampling the `2 * qS + 1` challenge scalars and running
`runCore` under `aomdlHandler C`. -/
noncomputable def coreExp (qS : ℕ) (adv : AlgebraicNestedAdversary n E M) :
    ProbComp (((Bool × NForge n E M) × RedState n E X M) × InteractiveState n) :=
  (List.range (2 * qS + 1)).mapM (fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n))) >>= fun xs =>
    (simulateQ (aomdlHandler C) (runCore C qS (xs.map C.mulG) adv)).run ⟨xs, [], false⟩

/-- Events on the nested sampling form equal events on `coreExp`. -/
theorem prEvent_coreExp (qS : ℕ) (adv : AlgebraicNestedAdversary n E M)
    (P : (((Bool × NForge n E M) × RedState n E X M) × InteractiveState n) → Prop) :
    Pr{let xs ← (List.range (2 * qS + 1)).mapM
         fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n))
       let p ← (simulateQ (aomdlHandler C)
         (runCore C qS (xs.map C.mulG) adv)).run ⟨xs, [], false⟩}[P p] =
      Pr{let p ← coreExp C qS adv}[P p] := by
  unfold coreExp
  simp only [map_bind]

/-- Unfolds `aomdlInteractiveExperiment` on `agmReduction C qS adv` into `coreExp` followed
by `postForgeExtract`. -/
theorem aomdlExperiment_agmReduction_eq (qS : ℕ) (adv : AlgebraicNestedAdversary n E M) :
    aomdlInteractiveExperiment C (agmReduction C qS adv) =
      (do
        let z ← coreExp C qS adv
        let p ← (simulateQ (aomdlHandler C)
          (postForgeExtract C qS z.1.1.1 z.1.1.2 z.1.2)).run z.2
        pure (interactiveWinsBool p.2 p.1)) := by
  unfold aomdlInteractiveExperiment agmReduction
  simp only [simulateQ_bind, StateT.run_bind]
  rw [Taproot.MuSig2EUF.Reduction.simulate_queryCh_replicate C (2 * qS + 1)
    InteractiveState.empty]
  simp only [coreExp, bind_map_left, bind_assoc, InteractiveState.empty, List.nil_append]

private theorem runCore_Q_and_forge_depth {qS capD capK : ℕ} {xs : List (ZMod n)}
    (adv : AlgebraicNestedAdversary n E M)
    (hxs : xs.length = 2 * qS + 1)
    (hS : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => isSignQuery q = true) qS)
    (hEnv : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => queryEnvelopeOK capD capK q = false) 0)
    (hForgeEnv : ∀ pk1 out, out ∈ support (adv.main (AGM.initial C.G pk1)) →
      out.value.data.2.2.length ≤ capD ∧ ∀ k ∈ out.value.data.2.2, k ≤ capK)
    {accepted : Bool} {f : NForge n E M}
    {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (hmem : (((accepted, f), st), aomdlSt) ∈ support
      ((simulateQ (aomdlHandler C) (runCore C qS (xs.map C.mulG) adv)).run ⟨xs, [], false⟩))
    (hacc : accepted = true) :
    (∀ p ∈ st.Q, 0 < p.1.length ∧ p.1.length ≤ capD) ∧
      (0 < f.levels.length ∧ f.levels.length ≤ capD) := by
  subst hacc
  set Xs := xs.map C.mulG
  set pk1 := (Xs[0]?).getD 0
  unfold runCore at hmem
  simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨⟨out, stSim⟩, aomdlSim⟩, hsimMem, hfinMem⟩ := hmem
  have hQSim : ∀ p ∈ stSim.Q, 0 < p.1.length ∧ p.1.length ≤ capD :=
    simulate_redHandler_Q_depth C (adv.main (AGM.initial C.G pk1)) (hEnv pk1)
      (by simp [RedState.init]) hsimMem
  have houtMem : out ∈ support (adv.main (AGM.initial C.G pk1)) :=
    mem_support_simulate_redHandler_fst' C _ hsimMem
  have hD : out.value.data.2.2.length ≤ capD := (hForgeEnv pk1 out houtMem).1
  rw [simulate_liftRedProb', support_map] at hfinMem
  obtain ⟨⟨⟨accFin, fFin⟩, stFin⟩, hfinProb, hEqFin⟩ := hfinMem
  simp only [Prod.mk.injEq] at hEqFin
  obtain ⟨⟨⟨haccEq, hfEq⟩, hstEq0⟩, haomdlEq⟩ := hEqFin
  subst haccEq hfEq hstEq0 haomdlEq
  unfold redFinishProb at hfinProb
  set fDec := decodeForge out.value
  by_cases hgoodFin : 0 < fDec.levels.length ∧ (∀ L ∈ fDec.levels, L.length < n) ∧ fDec.R ≠ 0
  · obtain ⟨hpos, hLlt, hR0⟩ := hgoodFin
    have hpreFalse : (!(decide (0 < fDec.levels.length) &&
        decide (∀ L ∈ fDec.levels, L.length < n) && decide (fDec.R ≠ 0))) = false := by
      have h₁ := decide_eq_true_iff.mpr hpos
      have h₂ := decide_eq_true_iff.mpr hLlt
      have h₃ := decide_eq_true_iff.mpr hR0
      simp [h₁, h₂, h₃]
    change _ ∈ support (StateT.run (if (!(decide (0 < fDec.levels.length) &&
        decide (∀ L ∈ fDec.levels, L.length < n) && decide (fDec.R ≠ 0))) = true
        then _ else _) stSim) at hfinProb
    rw [hpreFalse] at hfinProb
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_get, pure_bind, mem_support_bind_iff] at hfinProb
    obtain ⟨⟨Qs, st1⟩, hm1, hfin1⟩ := hfinProb
    have hQ1 : st1.Q = stSim.Q :=
      mapM_ensureKeyList_Q_eq C (fun d => (fDec.levels[d]?).getD []) _
        (List.range fDec.levels.length) hm1
    by_cases hQ0all : ∀ Q ∈ Qs, Q ≠ 0
    · have hdecQ : decide (∀ Q ∈ Qs, Q ≠ 0) = true := decide_eq_true_iff.mpr hQ0all
      have hifQ : (!decide (∀ Q ∈ Qs, Q ≠ 0)) = false := by simp [hdecQ]
      simp only [hifQ, Bool.false_eq_true, ↓reduceIte] at hfin1
      rw [StateT.run_bind, mem_support_bind_iff] at hfin1
      obtain ⟨⟨_, st2⟩, hm2, hfin2⟩ := hfin1
      have hQ2 : st2.Q = st1.Q := redQueryHsig_Q_eq C hm2
      simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hfin2
      obtain ⟨⟨_, rfl⟩, hstFin⟩ := hfin2
      subst stFin
      have hflen : fDec.levels.length = out.value.data.2.2.length := by
        simp [fDec, decodeForge]
      refine ⟨?_, hpos, hflen ▸ hD⟩
      rw [hQ2, hQ1]; exact hQSim
    · simp only [hQ0all, decide_false, Bool.not_false, ↓reduceIte, StateT.run_pure,
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hfin1
      exact absurd hfin1.1.1 (by simp)
  · have hpreTrue : (!(decide (0 < fDec.levels.length) &&
        decide (∀ L ∈ fDec.levels, L.length < n) && decide (fDec.R ≠ 0))) = true := by
      by_cases h1 : 0 < fDec.levels.length <;>
        by_cases h2 : ∀ L ∈ fDec.levels, L.length < n <;> simp_all
    change _ ∈ support (StateT.run (if (!(decide (0 < fDec.levels.length) &&
        decide (∀ L ∈ fDec.levels, L.length < n) && decide (fDec.R ≠ 0))) = true
        then _ else _) stSim) at hfinProb
    rw [hpreTrue] at hfinProb
    simp at hfinProb

/-- Every accepted non-`bad` execution of `runCore` at depth `Λ ≤ capD` succeeds
deterministically in `postForgeExtract`, bounding `Pr[accepted ∧ ¬bad]` by
`interactiveAdvantage`. Root freshness is derived inside extract from the win. -/
theorem runCore_good_le_interactiveAdvantage (qS capD capK : ℕ)
    (adv : AlgebraicNestedAdversary n E M)
    (hS : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => isSignQuery q = true) qS)
    (hEnv : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => queryEnvelopeOK capD capK q = false) 0)
    (hForgeEnv : ∀ pk1 out, out ∈ support (adv.main (AGM.initial C.G pk1)) →
      out.value.data.2.2.length ≤ capD ∧ ∀ k ∈ out.value.data.2.2, k ≤ capK) :
    Pr{let z ← coreExp C qS adv}[z.1.1.1 = true ∧ z.1.2.bad = false] ≤
      interactiveAdvantage C (agmReduction C qS adv) := by
  unfold interactiveAdvantage
  rw [aomdlExperiment_agmReduction_eq]
  refine prEvent_le_bind_of_forall_support (coreExp C qS adv) _
    (fun z => z.1.1.1 = true ∧ z.1.2.bad = false) (fun b => b = true) ?_
  rintro ⟨⟨⟨accepted, f⟩, st⟩, aomdlSt⟩ hz ⟨hacc, hnb⟩ b hb
  simp only [coreExp, mem_support_bind_iff] at hz
  obtain ⟨xs, hxs, hzMem⟩ := hz
  have hxsLen := mem_support_replicate_unif_length (2 * qS + 1) xs hxs
  rw [mem_support_bind_iff] at hb
  obtain ⟨p, hp, hbp⟩ := hb
  simp only [support_pure, Set.mem_singleton_iff] at hbp
  subst hbp
  exact run_extract C adv hxsLen (hS _) hzMem hacc hnb p hp

/-- Single-level (`Λ = 1`) specialization: no separate `hFreshRoot` hypothesis is needed. -/
theorem runCore_good_le_interactiveAdvantage_depth_one (qS capK : ℕ)
    (adv : AlgebraicNestedAdversary n E M)
    (hS : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => isSignQuery q = true) qS)
    (hEnv : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => queryEnvelopeOK 1 capK q = false) 0)
    (hForgeEnv : ∀ pk1 out, out ∈ support (adv.main (AGM.initial C.G pk1)) →
      out.value.data.2.2.length ≤ 1 ∧ ∀ k ∈ out.value.data.2.2, k ≤ capK) :
    Pr{let z ← coreExp C qS adv}[z.1.1.1 = true ∧ z.1.2.bad = false] ≤
      interactiveAdvantage C (agmReduction C qS adv) := by
  unfold interactiveAdvantage
  rw [aomdlExperiment_agmReduction_eq]
  refine prEvent_le_bind_of_forall_support (coreExp C qS adv) _
    (fun z => z.1.1.1 = true ∧ z.1.2.bad = false) (fun b => b = true) ?_
  rintro ⟨⟨⟨accepted, f⟩, st⟩, aomdlSt⟩ hz ⟨hacc, hnb⟩ b hb
  simp only [coreExp, mem_support_bind_iff] at hz
  obtain ⟨xs, hxs, hzMem⟩ := hz
  have hxsLen := mem_support_replicate_unif_length (2 * qS + 1) xs hxs
  obtain ⟨hQDepth, hFDepth⟩ :=
    runCore_Q_and_forge_depth C adv hxsLen hS hEnv hForgeEnv hzMem hacc
  have hdepthQ : ∀ p ∈ st.Q, p.1.length = 1 := fun p hp => by
    have := hQDepth p hp; omega
  have hdepthF : f.levels.length = 1 := by omega
  rw [mem_support_bind_iff] at hb
  obtain ⟨p, hp, hbp⟩ := hb
  simp only [support_pure, Set.mem_singleton_iff] at hbp
  subst hbp
  exact run_extract_depth_one C adv hxsLen (hS _) hzMem hacc hnb hdepthQ hdepthF p hp

/-- **Nested MuSig2 EUF-CMA under interactive AOMDL, depth `Λ ≤ capD`**
(corresponds to ePrint 2026/223 Theorem 2 with `RootFresh` win freshness).
Concurrent `ν = 2` Nested MuSig2 EUF-CMA security under interactive `(2 * qS)`-AOMDL
in the Algebraic Group Model + Random Oracle Model. Win condition uses root-key-list
freshness, correcting Fig. 1 exact-tree matching. -/
theorem nested_euf_cma_aomdl (qS qS' qH capD capK : ℕ)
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
    nestedAdvantage C adv.toNestedAdversary ≤
      interactiveAdvantage C (agmReduction C qS adv) +
        badBound qS qS' qH capD capK n := by
  rw [nestedAdvantage_eq_runCore C qS adv hS, prEvent_coreExp]
  have hbad := runCore_bad_le C qS qS' qH capD capK adv hS hS' hH hEnv hForgeEnv
  rw [prEvent_coreExp] at hbad
  exact (prEvent_le_and_flag_add (coreExp C qS adv) (fun z => z.1.1.1 = true)
    (fun z => z.1.2.bad)).trans
    (add_le_add (runCore_good_le_interactiveAdvantage C qS capD capK adv hS hEnv hForgeEnv)
      hbad)

/-- **Nested MuSig2 EUF-CMA under interactive AOMDL, depth `Λ = 1`**
(corresponds to ePrint 2026/223 Theorem 2 specialized to depth one).
At depth one, `RootFresh` agrees with exact-tree freshness on singleton trees. -/
theorem nested_euf_cma_aomdl_depth_one (qS qS' qH capK : ℕ)
    (adv : AlgebraicNestedAdversary n E M)
    (hS : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => isSignQuery q = true) qS)
    (hS' : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => isSignPrimeQuery q = true) qS')
    (hH : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => isRoQuery q = true) qH)
    (hEnv : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => queryEnvelopeOK 1 capK q = false) 0)
    (hForgeEnv : ∀ pk1 out, out ∈ support (adv.main (AGM.initial C.G pk1)) →
      out.value.data.2.2.length ≤ 1 ∧ ∀ k ∈ out.value.data.2.2, k ≤ capK) :
    nestedAdvantage C adv.toNestedAdversary ≤
      interactiveAdvantage C (agmReduction C qS adv) +
        badBound qS qS' qH 1 capK n := by
  rw [nestedAdvantage_eq_runCore C qS adv hS, prEvent_coreExp]
  have hbad := runCore_bad_le C qS qS' qH 1 capK adv hS hS' hH hEnv hForgeEnv
  rw [prEvent_coreExp] at hbad
  exact (prEvent_le_and_flag_add (coreExp C qS adv) (fun z => z.1.1.1 = true)
    (fun z => z.1.2.bad)).trans
    (add_le_add (runCore_good_le_interactiveAdvantage_depth_one C qS capK adv hS hEnv hForgeEnv)
      hbad)

end Main

end Taproot.NestedEUF.Security
