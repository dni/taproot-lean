import Taproot.MuSig2EUF.ProbabilityStep

open OracleComp OracleSpec GroupModel.Interaction
open scoped ENNReal

/-!
# Multi-step table-size accounting and total hazard bound (`runCore_bad_le`)

Half 2 of Slice 3b: bounds the cumulative table sizes `(taggs, tnons, tsigs,
linForms)` across `adv.main` + `redFinishProb` under query budgets `(qS, qS', qH)`
and sums the single-step hazard bounds via `prEvent_bind_le_prEvent_add_of_support`.
-/

namespace Taproot.MuSig2EUF.Probability

open Curve BIP340 DLC MuSig2 MuSig2Security
open AOMDL (AlgRep InteractiveState AomdlFullSpec aomdlHandler)
open Reduction

/-- `omega`, retrying after reducing pair and structure projections. -/
macro "omega_dsimp" : tactic => `(tactic| first | omega | (dsimp only at *; omega))

/-- Per-primitive numerator unit at table envelope `M = qH + qS' + 1`. -/
def stepUnit (qS capM : ℕ) : ℕ :=
  6 * capM + 3 * capM * qS + qS + 1

/-- Per-primitive hazard upper bound `stepUnit qS capM / n`. -/
noncomputable def stepEps (qS capM n : ℕ) : ENNReal :=
  (stepUnit qS capM : ENNReal) * (n : ENNReal)⁻¹

/-- Total bad-event probability bound across `qH` direct RO queries, `qS'`
Round-2 `Sign'` queries, `qS` Round-1 `Sign` queries, and final verification:
explicitly $O((q_H + q_{S'} + q_S + 1)^2 / n) \subseteq O(q^3 / n)$. -/
noncomputable def badBound (qS qS' qH n : ℕ) : ENNReal :=
  ((qH + 3 * qS' + 2 : ℕ) : ENNReal) * stepEps qS (qH + qS' + 1) n

section TableSizes

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

/-- Cumulative table-size invariant after `u` RO / `Sign'` operations. -/
def SizeInv (u : ℕ) (st : RedState n E X M) : Prop :=
  st.taggs.length ≤ u ∧
    st.tnons.length ≤ u ∧
    st.tsigs.length ≤ u ∧
    st.linForms.length ≤ 2 * u

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
theorem sizeInv_init (qS : ℕ) :
    SizeInv 0 (RedState.init (n := n) (E := E) (X := X) (M := M) qS) := by
  simp [SizeInv, RedState.init]

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
theorem sizeInv_mono {u v : ℕ} {st : RedState n E X M}
    (huv : u ≤ v) (h : SizeInv u st) : SizeInv v st := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by omega_dsimp, by omega_dsimp, by omega_dsimp, by omega_dsimp⟩

theorem ensureKeyListProb_size {qS : ℕ} {pk1 : E} {L : List E}
    {rL : List (AlgRep (ZMod n))} {st st' : RedState n E X M} {Qpt : E}
    (hnd : (st.hagg.map Prod.fst).Nodup)
    (hmem : (Qpt, st') ∈ support ((ensureKeyListProb C qS pk1 L rL).run st)) :
    st'.taggs.length ≤ st.taggs.length + 1 ∧
      st'.tnons.length = st.tnons.length ∧
      st'.tsigs.length = st.tsigs.length ∧
      st'.linForms.length ≤ st.linForms.length + 1 := by
  unfold ensureKeyListProb at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind,
    mem_support_bind_iff] at hmem
  obtain ⟨⟨coefs, st1⟩, hm1, hm2⟩ := hmem
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
    htaggs1, htnons1, htsigs1, hlf1, _, _⟩ :=
    mapM_redQueryHaggProb_spec L L st st1 coefs hnd hm1
  by_cases hf : L ∉ st.taggs.map (·.L)
  · have hdec : decide (L ∉ st.taggs.map (·.L)) = true := decide_eq_true hf
    simp only [hdec, ↓reduceIte, StateT.run_bind, StateT.run_get,
      StateT.run_set, pure_bind, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hm2
    obtain ⟨_, rfl⟩ := hm2
    refine ⟨by simp, by simp [htnons1], by simp [htsigs1], ?_⟩
    by_cases hpk : pk1 ∈ L <;> simp [hpk]
  · have hdec : decide (L ∉ st.taggs.map (·.L)) = false := decide_eq_false hf
    simp only [hdec, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hm2
    obtain ⟨_, rfl⟩ := hm2
    exact ⟨by simp [htaggs1], by simp [htnons1], by simp [htsigs1], by simp [hlf1]⟩

theorem redQueryHnonProb_size {qS : ℕ} {R1 R2 Q : E} {m : M}
    {st st' : RedState n E X M} {b : ZMod n}
    (hmem : (b, st') ∈ support ((redQueryHnonProb C qS R1 R2 Q m).run st)) :
    st'.taggs.length = st.taggs.length ∧
      st'.tnons.length ≤ st.tnons.length + 1 ∧
      st'.tsigs.length = st.tsigs.length ∧
      st'.linForms.length = st.linForms.length := by
  unfold redQueryHnonProb at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.hnon.find? (fun p => decide (p.1 = (R1, R2, C.x Q, m))) with
  | some pb =>
    rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
    exact ⟨rfl, Nat.le_succ _, rfl, rfl⟩
  | none =>
    rw [hfind] at hmem
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_set, pure_bind, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, _, _, rfl⟩ := hmem
    exact ⟨rfl, le_rfl, rfl, rfl⟩

theorem redQueryHsigProb_size {qS : ℕ} {pk1 R : E} {repR : AlgRep (ZMod n)}
    {Q : E} {m : M} {st st' : RedState n E X M} {e : ZMod n}
    (hmem : (e, st') ∈ support ((redQueryHsigProb C qS pk1 R repR Q m).run st)) :
    st'.taggs.length = st.taggs.length ∧
      st'.tnons.length = st.tnons.length ∧
      st'.tsigs.length ≤ st.tsigs.length + 1 ∧
      st'.linForms.length ≤ st.linForms.length + 1 := by
  unfold redQueryHsigProb at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.hsig.find? (fun p => decide (p.1 = (C.x R, C.x Q, m))) with
  | some pe =>
    rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hmem
    obtain ⟨_, rfl⟩ := Prod.mk.inj hmem
    exact ⟨rfl, rfl, Nat.le_succ _, Nat.le_succ _⟩
  | none =>
    rw [hfind] at hmem
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_set, pure_bind, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨v, _, _, rfl⟩ := hmem
    refine ⟨rfl, rfl, le_rfl, ?_⟩
    dsimp only
    unfold Guards.newTsigForms
    cases Guards.matchedTaggOf C st.taggs Q with
    | none => simp
    | some tg =>
      dsimp only
      split_ifs <;> simp <;> omega

/-! ## Step-unit envelope comparisons -/

private theorem ensureKeyListProb_bad_le_stepEps {qS capM budget : ℕ}
    {xs : List (ZMod n)} {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (L : List E) (rL : List (AlgRep (ZMod n)))
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hLlt : L.length < n)
    (hrEval : ∀ k < L.length,
      ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C (xs.map C.mulG) = (L[k]?).getD 0)
    (hb : st.bad = false)
    (htg : st.taggs.length ≤ capM)
    (htn : st.tnons.length ≤ capM)
    (hts : st.tsigs.length ≤ capM) :
    Pr{let p ← (ensureKeyListProb C qS (((xs.map C.mulG)[0]?).getD 0) L rL).run st}[
        p.2.bad = true] ≤ stepEps qS capM n := by
  refine (ensureKeyListProb_bad C L rL hinv hLlt hrEval hb).trans ?_
  unfold stepEps stepUnit
  apply mul_le_mul_of_nonneg_right _ (zero_le)
  exact_mod_cast (show 2 * (st.taggs.length + st.tnons.length + st.tsigs.length) + 1 ≤
    6 * capM + 3 * capM * qS + qS + 1 by omega_dsimp)

private theorem redQueryHnonProb_bad_le_stepEps {qS capM : ℕ}
    (R1 R2 Q : E) (m : M) (st : RedState n E X M) (hb : st.bad = false)
    (htg : st.taggs.length ≤ capM)
    (htn : st.tnons.length ≤ capM)
    (hts : st.tsigs.length ≤ capM) :
    Pr{let p ← (redQueryHnonProb C qS R1 R2 Q m).run st}[p.2.bad = true] ≤
      stepEps qS capM n := by
  refine (redQueryHnonProb_bad C qS R1 R2 Q m st hb).trans ?_
  unfold stepEps stepUnit
  apply mul_le_mul_of_nonneg_right _ (zero_le)
  have hmul : (st.taggs.length + 2 * st.tsigs.length) * qS ≤ 3 * capM * qS := by
    have h1 : st.taggs.length + 2 * st.tsigs.length ≤ 3 * capM := by omega_dsimp
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right qS h1
  exact_mod_cast (show st.tnons.length + (st.taggs.length + 2 * st.tsigs.length) * qS ≤
    6 * capM + 3 * capM * qS + qS + 1 by omega_dsimp)

private theorem redOracleHnonProb_bad_le_stepEps {qS capM : ℕ}
    (R1 R2 Q : E) (m : M) (st : RedState n E X M) (hb : st.bad = false)
    (htg : st.taggs.length ≤ capM)
    (htn : st.tnons.length ≤ capM)
    (hts : st.tsigs.length ≤ capM) :
    Pr{let p ← (redOracleHnonProb C qS R1 R2 Q m).run st}[p.2.bad = true] ≤
      stepEps qS capM n := by
  unfold redOracleHnonProb
  by_cases hQ : Q = 0
  · simp [hQ, hb]
  · simp only [hQ, ↓reduceIte]
    exact redQueryHnonProb_bad_le_stepEps C R1 R2 Q m st hb htg htn hts

private theorem redQueryHsigProb_bad_le_stepEps {qS capM budget : ℕ}
    {xs : List (ZMod n)} {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (R : E) (repR : AlgRep (ZMod n)) (Q : E) (m : M)
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hrepRLen : repR.betas.length = 2 * qS + 1)
    (hb : st.bad = false)
    (htn : st.tnons.length ≤ capM)
    (hlf : st.linForms.length ≤ 2 * capM) :
    Pr{let p ← (redQueryHsigProb C qS (((xs.map C.mulG)[0]?).getD 0) R repR Q m).run st}[
        p.2.bad = true] ≤ stepEps qS capM n := by
  refine (redQueryHsigProb_bad C R repR Q m hinv hrepRLen hb).trans ?_
  unfold stepEps stepUnit
  apply mul_le_mul_of_nonneg_right _ (zero_le)
  have hmul1 : st.tnons.length * qS ≤ capM * qS := Nat.mul_le_mul_right qS htn
  have hmul2 : capM * qS ≤ 3 * capM * qS := by
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_right qS (show capM ≤ 3 * capM by omega_dsimp)
  exact_mod_cast (show st.linForms.length + st.tnons.length * qS + qS + 1 ≤
    6 * capM + 3 * capM * qS + qS + 1 by omega_dsimp)

private theorem redOracleHsigProb_bad_le_stepEps {qS capM budget : ℕ}
    {xs : List (ZMod n)} {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (R : E) (repR : AlgRep (ZMod n)) (Q : E) (m : M)
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hrepRLen : repR.betas.length = 2 * qS + 1)
    (hb : st.bad = false)
    (htn : st.tnons.length ≤ capM)
    (hlf : st.linForms.length ≤ 2 * capM) :
    Pr{let p ← (redOracleHsigProb C qS (((xs.map C.mulG)[0]?).getD 0) R repR Q m).run st}[
        p.2.bad = true] ≤ stepEps qS capM n := by
  unfold redOracleHsigProb
  by_cases hRQ : (R = 0 || Q = 0) = true
  · simp [hRQ, hb]
  · simp only [hRQ, Bool.false_eq_true, ↓reduceIte]
    exact redQueryHsigProb_bad_le_stepEps C R repR Q m hinv hrepRLen hb htn hlf

private theorem redOracleHaggProb_bad_and_size {qS capM budget u : ℕ}
    {xs : List (ZMod n)} {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (L : List E) (rL : List (AlgRep (ZMod n))) (P : E)
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hrLen : ∀ k < L.length,
      ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).betas.length = 2 * qS + 1)
    (hrEval : ∀ k < L.length,
      ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C (xs.map C.mulG) = (L[k]?).getD 0)
    (hsz : SizeInv u st) (huM : u + 1 ≤ capM) :
    (st.bad = false →
      Pr{let p ← (redOracleHaggProb C qS (((xs.map C.mulG)[0]?).getD 0) L rL P).run st}[
          p.2.bad = true] ≤ stepEps qS capM n) ∧
      ∀ p ∈ support ((redOracleHaggProb C qS (((xs.map C.mulG)[0]?).getD 0) L rL P).run st),
        SizeInv (u + 1) p.2 := by
  unfold redOracleHaggProb
  obtain ⟨htg, htn, hts, hlf⟩ := id hsz
  by_cases hlt : L.length < n
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro hb
      rw [StateT.run_bind]
      have htail : ∀ x ∈ support ((ensureKeyListProb C qS
            (((xs.map C.mulG)[0]?).getD 0) L rL).run st),
          ¬ x.2.bad = true →
          Pr{let p ← (redQueryHaggProb (n := n) (L, P)).run x.2}[p.2.bad = true] ≤ 0 := by
        rintro ⟨Qpt, st1⟩ hx hnx
        apply le_of_eq
        apply prEvent_eq_zero_of_forall_mem_support
        intro p hp hbad
        obtain ⟨hinvx, _⟩ := ensureKeyListProb_spec C hinv hlt hrLen hrEval hx
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbd⟩ :=
          redQueryHaggProb_spec (L, P) st1 p.2 p.1 hinvx.hagg_nodup hp
        exact hnx (hbd.symm.trans hbad)
      have h1 := prEvent_bind_le_prEvent_add_of_support _ _ _ _ htail
      rw [add_zero] at h1
      exact h1.trans (ensureKeyListProb_bad_le_stepEps C L rL hinv hlt hrEval hb
        (by omega_dsimp) (by omega_dsimp) (by omega_dsimp))
    · intro p hp
      rw [StateT.run_bind, mem_support_bind_iff] at hp
      obtain ⟨⟨Qpt, st1⟩, hm1, hm2⟩ := hp
      obtain ⟨htg1, htn1, hts1, hlf1⟩ := ensureKeyListProb_size C hinv.hagg_nodup hm1
      obtain ⟨hinv1, _⟩ := ensureKeyListProb_spec C hinv hlt hrLen hrEval hm1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, htg2, htn2, hts2, hlf2, _, _⟩ :=
        redQueryHaggProb_spec (L, P) st1 p.2 p.1 hinv1.hagg_nodup hm2
      exact ⟨by rw [htg2]; omega, by rw [htn2]; omega, by rw [hts2]; omega,
        by rw [hlf2]; omega⟩
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro hb
      have h0 : Pr{let p ← (redQueryHaggProb (n := n) (L, P)).run st}[p.2.bad = true] = 0 := by
        apply prEvent_eq_zero_of_forall_mem_support
        intro p hp hbad
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbd⟩ :=
          redQueryHaggProb_spec (L, P) st p.2 p.1 hinv.hagg_nodup hp
        rw [hbd, hb] at hbad
        cases hbad
      rw [h0]
      exact zero_le
    · intro p hp
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, htg2, htn2, hts2, hlf2, _, _⟩ :=
        redQueryHaggProb_spec (L, P) st p.2 p.1 hinv.hagg_nodup hp
      exact ⟨by rw [htg2]; omega, by rw [htn2]; omega, by rw [hts2]; omega,
        by rw [hlf2]; omega⟩

private theorem redOracleSign'Prob_bad_and_size {qS capM budget u : ℕ}
    {xs : List (ZMod n)} {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (sid : ℕ) (m : M) (numKeys honestIdx : ℕ)
    (q : Explained (ZMod n) (Request M) (AGM.Group n E))
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hq : q.Valid (AGM.representedBasis C (xs.map C.mulG) st.reps))
    (hsz : SizeInv u st) (huM : u + 1 ≤ capM) :
    (st.bad = false →
      Pr{let p ← (redOracleSign'Prob C qS (xs.map C.mulG) sid m numKeys honestIdx q).run st}[
          p.2.bad = true] ≤ 3 * stepEps qS capM n) ∧
      ∀ p ∈ support ((redOracleSign'Prob C qS (xs.map C.mulG) sid m numKeys honestIdx q).run st),
        SizeInv (u + 1) p.2 := by
  obtain ⟨htg, htn, hts, hlf⟩ := id hsz
  unfold redOracleSign'Prob
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  cases hfind : st.S.find? (fun p => decide (p.1 = sid)) with
  | none =>
    refine ⟨fun hb => by simp [hb], fun p hp => ?_⟩
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
    exact sizeInv_mono (Nat.le_succ u) ((Prod.mk.inj hp).2 ▸ hsz)
  | some pairS =>
    rcases pairS with ⟨sidFound, openS⟩
    dsimp only
    set gs := q.value.groups ()
    set L := (List.range numKeys).map fun k => ((gs[k]?).getD 0).val
    set pk1 := ((xs.map C.mulG)[0]?).getD 0
    by_cases hcond : (!(decide (numKeys < n) && decide (honestIdx < numKeys) &&
        decide (L[honestIdx]? = some pk1))) = true
    · change (_ → Pr{let p ← StateT.run (if (!(decide (numKeys < n) &&
          decide (honestIdx < numKeys) && decide (L[honestIdx]? = some pk1))) = true
          then _ else _) st}[p.2.bad = true] ≤ _) ∧
        ∀ p ∈ support (StateT.run (if (!(decide (numKeys < n) &&
          decide (honestIdx < numKeys) && decide (L[honestIdx]? = some pk1))) = true
          then _ else _) st), _
      rw [hcond]
      refine ⟨fun hb => by simp [hb], fun p hp => ?_⟩
      simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
      exact sizeInv_mono (Nat.le_succ u) ((Prod.mk.inj hp).2 ▸ hsz)
    · change (_ → Pr{let p ← StateT.run (if (!(decide (numKeys < n) &&
          decide (honestIdx < numKeys) && decide (L[honestIdx]? = some pk1))) = true
          then _ else _) st}[p.2.bad = true] ≤ _) ∧
        ∀ p ∈ support (StateT.run (if (!(decide (numKeys < n) &&
          decide (honestIdx < numKeys) && decide (L[honestIdx]? = some pk1))) = true
          then _ else _) st), _
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hnumLt : numKeys < n := by
        have hg : (decide (numKeys < n) && decide (honestIdx < numKeys) &&
            decide (L[honestIdx]? = some pk1)) = true := by simpa using hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        exact hg.1.1
      have hLlen : L.length = numKeys := by simp [L]
      have hLlt : L.length < n := hLlen ▸ hnumLt
      set rL := (List.range numKeys).map fun k => AGM.flattenAt (2 * qS + 1) st.reps q k
      have hrLen : ∀ k < L.length,
          ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).betas.length = 2 * qS + 1 := by
        intro k hk; rw [hLlen] at hk; simp [rL, hk]
      have hrEval : ∀ k < L.length,
          ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C (xs.map C.mulG) =
            (L[k]?).getD 0 := by
        intro k hk
        rw [hLlen] at hk
        have hreps' : ∀ r ∈ st.reps, r.betas.length = xs.length := by
          rw [hinv.xs_len]; exact hinv.reps_len
        have hf := AGM.eval_flattenAt C xs st.reps hreps' q hq k
        rw [hinv.xs_len] at hf
        simp [rL, L, gs, hk, hf]
      constructor
      · intro hb
        rw [StateT.run_bind]
        have hstep1 := ensureKeyListProb_bad_le_stepEps C (capM := capM) L rL
          hinv hLlt hrEval hb (by omega_dsimp) (by omega_dsimp) (by omega_dsimp)
        refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun x => x.2.bad = true) _
          (ε := 2 * stepEps qS capM n) ?_).trans ?_
        · rintro ⟨Qpt, st1⟩ hm1 hnb1
          have hb1 : st1.bad = false := Bool.eq_false_iff.mpr hnb1
          obtain ⟨hinv1, _, _, _, _, _, _, _, _, _, _, _⟩ :=
            ensureKeyListProb_spec C hinv hLlt hrLen hrEval hm1
          obtain ⟨htg1, htn1, hts1, hlf1⟩ := ensureKeyListProb_size C hinv.hagg_nodup hm1
          by_cases hQ0 : Qpt = 0
          · simp [hQ0, hb1]
          · simp only [hQ0, ↓reduceIte]
            rw [StateT.run_bind]
            refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun x => x.2.bad = true) _
              (ε := stepEps qS capM n) ?_).trans ?_
            · rintro ⟨b, st2⟩ hm2 hnb2
              have hb2 : st2.bad = false := Bool.eq_false_iff.mpr hnb2
              obtain ⟨hinv2, _, _, _, _, _, _, _, _, _, _, _⟩ :=
                redQueryHnonProb_spec C hinv1 hm2
              obtain ⟨_, htn2, _, hlf2⟩ := redQueryHnonProb_size C hm2
              rw [StateT.run_bind]
              refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun x => x.2.bad = true) _
                (ε := 0) ?_).trans ?_
              · rintro ⟨e, st3⟩ _ hnb3
                have hb3 : st3.bad = false := Bool.eq_false_iff.mpr hnb3
                simp [StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind,
                  StateT.run_pure, hb3]
              · rw [add_zero]
                exact redQueryHsigProb_bad_le_stepEps C _ _ Qpt m hinv2
                  (by split_ifs <;> simp [signPrimeRepSum1, signPrimeRepSum2]) hb2
                  (by omega_dsimp) (by omega_dsimp)
            · rw [two_mul]
              exact add_le_add (redQueryHnonProb_bad_le_stepEps C _ _ Qpt m st1 hb1
                (by omega_dsimp) (by omega_dsimp) (by omega_dsimp)) le_rfl
        · rw [show (3 : ENNReal) * stepEps qS capM n =
              stepEps qS capM n + 2 * stepEps qS capM n by ring]
          exact add_le_add hstep1 le_rfl
      · intro p hp
        rw [StateT.run_bind, mem_support_bind_iff] at hp
        obtain ⟨⟨Qpt, st1⟩, hm1, hp1⟩ := hp
        obtain ⟨htg1, htn1, hts1, hlf1⟩ := ensureKeyListProb_size C hinv.hagg_nodup hm1
        by_cases hQ0 : Qpt = 0
        · simp only [hQ0, ↓reduceIte, StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at hp1
          subst hp1
          exact ⟨by omega_dsimp, by omega_dsimp, by omega_dsimp, by omega_dsimp⟩
        · simp only [hQ0, ↓reduceIte] at hp1
          rw [StateT.run_bind, mem_support_bind_iff] at hp1
          obtain ⟨⟨b, st2⟩, hm2, hp2⟩ := hp1
          obtain ⟨htg2, htn2, hts2, hlf2⟩ := redQueryHnonProb_size C hm2
          rw [StateT.run_bind, mem_support_bind_iff] at hp2
          obtain ⟨⟨e, st3⟩, hm3, hp3⟩ := hp2
          obtain ⟨htg3, htn3, hts3, hlf3⟩ := redQueryHsigProb_size C hm3
          simp only [StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind,
            StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp3
          subst hp3
          exact ⟨by omega_dsimp, by omega_dsimp, by omega_dsimp, by omega_dsimp⟩

/-! ## Handler step and multi-step induction -/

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

private theorem redHandler_bad_and_size {qS capM bS u : ℕ}
    {xs : List (ZMod n)} {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (q : Explained (ZMod n) (Request M) (AGM.Group n E))
    (hinv : RedInv C qS xs bS st aomdlSt)
    (hq : q.Valid (AGM.representedBasis C (xs.map C.mulG) st.reps))
    (hsz : SizeInv u st)
    (huRo : isRoQuery q = true → u + 1 ≤ capM)
    (huSp : isSignPrimeQuery q = true → u + 1 ≤ capM) :
    (st.bad = false →
      Pr{let z ← (simulateQ (aomdlHandler C)
           ((redHandler C qS (xs.map C.mulG) q).run st)).run aomdlSt}[
           z.1.2.bad = true] ≤
        (if isRoQuery q = true then stepEps qS capM n
         else if isSignPrimeQuery q = true then 3 * stepEps qS capM n
         else 0)) ∧
      ∀ z ∈ support ((simulateQ (aomdlHandler C)
          ((redHandler C qS (xs.map C.mulG) q).run st)).run aomdlSt),
        SizeInv (if isRoQuery q = true ∨ isSignPrimeQuery q = true then u + 1 else u) z.1.2 := by
  rcases q with ⟨⟨req, groups⟩, coeffs⟩
  obtain ⟨htg, htn, hts, hlf⟩ := id hsz
  cases req with
  | random k =>
    simp only [isRoQuery, isSignPrimeQuery, Bool.false_eq_true, ↓reduceIte, or_self]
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
      exact hsz
  | hagg arity =>
    simp only [isRoQuery, ↓reduceIte, true_or]
    have hu1 : u + 1 ≤ capM := huRo rfl
    set L := (List.range arity).map fun k => (((groups ())[k + 1]?).getD 0).val
    set rL := (List.range arity).map fun k =>
      AGM.flattenAt (2 * qS + 1) st.reps ⟨⟨Request.hagg arity, groups⟩, coeffs⟩ (k + 1)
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
    have hrLen : ∀ k < L.length,
        ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).betas.length = 2 * qS + 1 := by
      intro k hk
      simp only [L, List.length_map, List.length_range] at hk
      simp [rL, hk]
    obtain ⟨hbad, hsize⟩ := redOracleHaggProb_bad_and_size C (capM := capM) L rL
      ((((groups ())[0]?).getD 0).val) hinv hrLen hrEval hsz hu1
    refine ⟨fun hb => ?_, fun z hz => ?_⟩
    · simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_get,
        pure_bind, StateT.run_pure, bind_pure_comp, StateT.run_map, Functor.map_map,
        prEvent_map]
      exact hbad hb
    · simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_get,
        pure_bind, StateT.run_pure, support_map] at hz
      obtain ⟨_, hm0, hEq⟩ := hz
      change _ ∈ support (_ >>= _) at hm0
      rw [mem_support_bind_iff] at hm0
      obtain ⟨p, hp, hEq'⟩ := hm0
      simp only [support_pure, Set.mem_singleton_iff] at hEq'
      rcases hEq' with rfl
      subst hEq
      exact hsize p hp
  | hnon m =>
    simp only [isRoQuery, ↓reduceIte, true_or]
    have hu1 : u + 1 ≤ capM := huRo rfl
    refine ⟨fun hb => ?_, fun z hz => ?_⟩
    · simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_pure,
        pure_bind, bind_pure_comp, StateT.run_map, Functor.map_map, prEvent_map]
      exact redOracleHnonProb_bad_le_stepEps C _ _ _ m st hb
        (by omega_dsimp) (by omega_dsimp) (by omega_dsimp)
    · simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_pure,
        support_map] at hz
      obtain ⟨_, hm0, hEq⟩ := hz
      change _ ∈ support (_ >>= _) at hm0
      rw [mem_support_bind_iff] at hm0
      obtain ⟨⟨b, st'⟩, hp, hEq'⟩ := hm0
      simp only [support_pure, Set.mem_singleton_iff] at hEq'
      rcases hEq' with rfl
      subst hEq
      unfold redOracleHnonProb at hp
      by_cases hQ : (((groups ())[2]?).getD 0).val = 0
      · simp only [hQ, ↓reduceIte, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hp
        rcases (Prod.mk.inj hp).2 with rfl
        exact sizeInv_mono (Nat.le_succ u) hsz
      · simp only [hQ, ↓reduceIte] at hp
        obtain ⟨htg', htn', hts', hlf'⟩ := redQueryHnonProb_size C hp
        exact ⟨by omega_dsimp, by omega_dsimp, by omega_dsimp, by omega_dsimp⟩
  | hsig m =>
    simp only [isRoQuery, ↓reduceIte, true_or]
    have hu1 : u + 1 ≤ capM := huRo rfl
    refine ⟨fun hb => ?_, fun z hz => ?_⟩
    · simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_get,
        pure_bind, StateT.run_pure, bind_pure_comp, StateT.run_map, Functor.map_map,
        prEvent_map]
      exact redOracleHsigProb_bad_le_stepEps C _ _ _ m hinv (by simp) hb
        (by omega_dsimp) (by omega_dsimp)
    · simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_get,
        pure_bind, StateT.run_pure, support_map] at hz
      obtain ⟨_, hm0, hEq⟩ := hz
      change _ ∈ support (_ >>= _) at hm0
      rw [mem_support_bind_iff] at hm0
      obtain ⟨⟨c, st'⟩, hp, hEq'⟩ := hm0
      simp only [support_pure, Set.mem_singleton_iff] at hEq'
      rcases hEq' with rfl
      subst hEq
      unfold redOracleHsigProb at hp
      by_cases hRQ : ((((groups ())[0]?).getD 0).val = 0 ||
          (((groups ())[1]?).getD 0).val = 0) = true
      · simp only [hRQ, ↓reduceIte, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hp
        rcases (Prod.mk.inj hp).2 with rfl
        exact sizeInv_mono (Nat.le_succ u) hsz
      · simp only [hRQ, Bool.false_eq_true, ↓reduceIte] at hp
        obtain ⟨htg', htn', hts', hlf'⟩ := redQueryHsigProb_size C hp
        exact ⟨by omega_dsimp, by omega_dsimp, by omega_dsimp, by omega_dsimp⟩
  | sign sid =>
    simp only [isRoQuery, isSignPrimeQuery, Bool.false_eq_true, ↓reduceIte, or_self]
    refine ⟨fun hb => ?_, fun z hz => ?_⟩
    · change Pr{let z ← (simulateQ (aomdlHandler C)
          ((liftRedProb (redOracleSignProb qS (xs.map C.mulG) sid)).run st)).run aomdlSt}[
          z.1.2.bad = true] ≤ 0
      rw [simulate_liftRedProb, prEvent_map]
      apply le_of_eq
      apply prEvent_eq_zero_of_forall_mem_support
      rintro ⟨r, s⟩ hp hbad
      unfold redOracleSignProb at hp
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
          ((liftRedProb (redOracleSignProb qS (xs.map C.mulG) sid)).run st)).run aomdlSt) at hz
      rw [simulate_liftRedProb, support_map] at hz
      obtain ⟨⟨r, s⟩, hp, rfl⟩ := hz
      unfold redOracleSignProb at hp
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hp
      by_cases hused : sid ∈ st.usedSids
      · simp only [hused, ↓reduceIte, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hp
        rcases (Prod.mk.inj hp).2 with rfl
        exact hsz
      · simp only [hused, ↓reduceIte] at hp
        by_cases hj : st.nextSlot < qS
        · simp only [hj, ↓reduceIte, StateT.run_bind, StateT.run_set, pure_bind,
            StateT.run_pure, support_pure, Set.mem_singleton_iff] at hp
          rcases (Prod.mk.inj hp).2 with rfl
          exact hsz
        · simp only [hj, ↓reduceIte, StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at hp
          rcases (Prod.mk.inj hp).2 with rfl
          exact hsz
  | sign' sid m numKeys honestIdx =>
    simp only [isRoQuery, isSignPrimeQuery, Bool.false_eq_true, ↓reduceIte, false_or]
    have hu1 : u + 1 ≤ capM := huSp rfl
    obtain ⟨hbad, hsize⟩ := redOracleSign'Prob_bad_and_size C (capM := capM)
      sid m numKeys honestIdx ⟨⟨Request.sign' sid m numKeys honestIdx, groups⟩, coeffs⟩
      hinv hq hsz hu1
    refine ⟨fun hb => ?_, fun z hz => ?_⟩
    · exact (le_of_eq (prEvent_liftRedProb_plainReply C
        (redOracleSign'Prob C qS (xs.map C.mulG) sid m numKeys honestIdx
          ⟨⟨Request.sign' sid m numKeys honestIdx, groups⟩, coeffs⟩) st aomdlSt)).trans
        (hbad hb)
    · simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_pure,
        support_map] at hz
      obtain ⟨_, hm0, hEq⟩ := hz
      change _ ∈ support (_ >>= _) at hm0
      rw [mem_support_bind_iff] at hm0
      obtain ⟨p, hp, hEq'⟩ := hm0
      simp only [support_pure, Set.mem_singleton_iff] at hEq'
      rcases hEq' with rfl
      subst hEq
      exact hsize p hp
  | sign'' sid =>
    simp only [isRoQuery, isSignPrimeQuery, Bool.false_eq_true, ↓reduceIte, or_self]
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
      unfold redOracleSign'' at hm
      rw [StateT.run_bind, StateT.run_get, pure_bind] at hm
      cases hf : st.S'.find? (fun p => decide (p.1 = sid)) with
      | none =>
        rw [hf, StateT.run_pure, simulateQ_pure, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hm
        rcases (Prod.mk.inj (Prod.mk.inj hm).1).2 with rfl
        exact hsz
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
          exact hsz
        | some sVal =>
          simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
            simulateQ_pure, support_pure, Set.mem_singleton_iff] at hm2
          rcases (Prod.mk.inj (Prod.mk.inj hm2).1).2 with rfl
          exact hsz

/-- Multi-step hazard and size induction across `program`. -/
theorem simulate_redHandler_bad_and_size {qS capM : ℕ} {xs : List (ZMod n)}
    (program : OracleComp
      (explainedSpec (ZMod n) (AGM.Group n E) (Request M) (Reply n M))
      (Explained (ZMod n) (M × ZMod n) (AGM.Group n E))) :
    ∀ {bS bS' bH u : ℕ} {st : RedState n E X M} {aomdlSt : InteractiveState n}
      (hinv : RedInv C qS xs bS st aomdlSt)
      (hsz : SizeInv u st)
      (huCap : u + bH + bS' + 1 ≤ capM)
      (halg : IsAlgebraic (AGM.representedBasis C (xs.map C.mulG) st.reps) program)
      (hS : IsQueryBoundP program (fun q => isSignQuery q = true) bS)
      (hS' : IsQueryBoundP program (fun q => isSignPrimeQuery q = true) bS')
      (hH : IsQueryBoundP program (fun q => isRoQuery q = true) bH),
      (st.bad = false →
        Pr{let z ← (simulateQ (aomdlHandler C)
             ((simulateQ (redHandler C qS (xs.map C.mulG)) program).run st)).run aomdlSt}[
             z.1.2.bad = true] ≤
          ((bH + 3 * bS' : ℕ) : ENNReal) * stepEps qS capM n) ∧
        ∀ z ∈ support ((simulateQ (aomdlHandler C)
            ((simulateQ (redHandler C qS (xs.map C.mulG)) program).run st)).run aomdlSt),
          SizeInv (u + bH + bS') z.1.2 := by
  induction program using OracleComp.inductionOn with
  | pure out =>
    intro bS bS' bH u st aomdlSt _ hsz _ _ _ _ _
    refine ⟨fun hb => by simp [hb], fun z hz => ?_⟩
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rcases (Prod.mk.inj (Prod.mk.inj hz).1).2 with rfl
    exact sizeInv_mono (by omega_dsimp) hsz
  | query_bind q next ih =>
    intro bS bS' bH u st aomdlSt hinv hsz huCap halg hS hS' hH
    obtain ⟨hq, hn⟩ := (isAlgebraic_query _ _ _).mp halg
    rw [isQueryBoundP_query_bind_iff] at hS hS' hH
    have huRo : isRoQuery q = true → u + 1 ≤ capM := by
      intro hr
      have hbHPos : 0 < bH := hH.1.resolve_left (not_not.mpr hr)
      omega
    have huSp : isSignPrimeQuery q = true → u + 1 ≤ capM := by
      intro hsp
      have hbS'Pos : 0 < bS' := hS'.1.resolve_left (not_not.mpr hsp)
      omega
    have hdisj : ¬ (isRoQuery q = true ∧ isSignPrimeQuery q = true) := by
      rcases q with ⟨⟨req, _⟩, _⟩
      cases req <;> simp [isRoQuery, isSignPrimeQuery]
    obtain ⟨hstepBad, hstepSz⟩ := redHandler_bad_and_size C (capM := capM) q
      hinv hq hsz huRo huSp
    set u' := if isRoQuery q = true ∨ isSignPrimeQuery q = true then u + 1 else u
    set bH' := if isRoQuery q = true then bH - 1 else bH
    set bS'' := if isSignPrimeQuery q = true then bS' - 1 else bS'
    have huEq : u' + bH' + bS'' ≤ u + bH + bS' := by
      by_cases hr : isRoQuery q = true
      · have hbHPos : 0 < bH := hH.1.resolve_left (not_not.mpr hr)
        have hsp : isSignPrimeQuery q = false :=
          Bool.eq_false_iff.mpr (fun h => hdisj ⟨hr, h⟩)
        simp [u', bH', bS'', hr, hsp]
        omega
      · by_cases hsp : isSignPrimeQuery q = true
        · have hbS'Pos : 0 < bS' := hS'.1.resolve_left (not_not.mpr hsp)
          simp [u', bH', bS'', hr, hsp]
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
            ((bH' + 3 * bS'' : ℕ) : ENNReal) * stepEps qS capM n := by
        rintro ⟨⟨reply, stMid⟩, aomdlMid⟩ hz hnb
        obtain ⟨hinvMid, hbasisEq⟩ := redHandler_spec C hinv hq hS.1 hz
        have hszMid := hstepSz _ hz
        exact (ih reply hinvMid hszMid (by omega_dsimp)
          (by rw [hbasisEq]; exact hn reply)
          (hS.2 reply) (hS'.2 reply) (hH.2 reply)).1 (Bool.eq_false_iff.mpr hnb)
      refine (prEvent_bind_le_prEvent_add_of_support _ _ _ _ htail).trans ?_
      refine (add_le_add (hstepBad hb) le_rfl).trans ?_
      by_cases hr : isRoQuery q = true
      · have hbHPos : 0 < bH := hH.1.resolve_left (not_not.mpr hr)
        have hsp : isSignPrimeQuery q = false :=
          Bool.eq_false_iff.mpr (fun h => hdisj ⟨hr, h⟩)
        simp only [hr, hsp, ↓reduceIte, bH', bS'', Bool.false_eq_true]
        have hnat : 1 + (bH - 1 + 3 * bS') = bH + 3 * bS' := by omega_dsimp
        calc
          stepEps qS capM n + ((bH - 1 + 3 * bS' : ℕ) : ENNReal) * stepEps qS capM n
              = (((1 + (bH - 1 + 3 * bS') : ℕ) : ENNReal)) * stepEps qS capM n := by
                push_cast; ring
          _ = ((bH + 3 * bS' : ℕ) : ENNReal) * stepEps qS capM n := by rw [hnat]
        exact le_rfl
      · by_cases hsp : isSignPrimeQuery q = true
        · have hbS'Pos : 0 < bS' := hS'.1.resolve_left (not_not.mpr hsp)
          simp only [hr, hsp, ↓reduceIte, bH', bS'', Bool.false_eq_true]
          have hnat : 3 + (bH + 3 * (bS' - 1)) = bH + 3 * bS' := by omega_dsimp
          calc
            3 * stepEps qS capM n + ((bH + 3 * (bS' - 1) : ℕ) : ENNReal) * stepEps qS capM n
                = (((3 + (bH + 3 * (bS' - 1)) : ℕ) : ENNReal)) * stepEps qS capM n := by
                  push_cast; ring
            _ = ((bH + 3 * bS' : ℕ) : ENNReal) * stepEps qS capM n := by rw [hnat]
          exact le_rfl
        · simp [hr, hsp, bH', bS'']
    · intro w hw
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        mem_support_bind_iff] at hw
      obtain ⟨⟨⟨reply, stMid⟩, aomdlMid⟩, hz, hwTail⟩ := hw
      obtain ⟨hinvMid, hbasisEq⟩ := redHandler_spec C hinv hq hS.1 hz
      have hszMid := hstepSz _ hz
      have hszEnd := (ih reply hinvMid hszMid (by omega_dsimp)
        (by rw [hbasisEq]; exact hn reply)
        (hS.2 reply) (hS'.2 reply) (hH.2 reply)).2 w hwTail
      exact sizeInv_mono huEq hszEnd

private theorem redFinishProb_bad_le {qS capM budget u : ℕ}
    {xs : List (ZMod n)} {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (out : Explained (ZMod n) (M × ZMod n) (AGM.Group n E))
    (hinv : RedInv C qS xs budget st aomdlSt)
    (houtValid : out.Valid (AGM.representedBasis C (xs.map C.mulG) st.reps))
    (hsz : SizeInv u st) (huM : u + 1 ≤ capM) (hb : st.bad = false) :
    Pr{let p ← (redFinishProb C qS (((xs.map C.mulG)[0]?).getD 0) out).run st}[
        p.2.bad = true] ≤ 2 * stepEps qS capM n := by
  obtain ⟨htg, htn, hts, hlf⟩ := id hsz
  unfold redFinishProb
  set f := decodeExplainedForge out
  by_cases hcond : (!(decide (f.L.length < n) && decide (f.R ≠ 0))) = true
  · change Pr{let p ← StateT.run (if (!(decide (f.L.length < n) &&
        decide (f.R ≠ 0))) = true then _ else _) st}[p.2.bad = true] ≤ _
    rw [hcond]
    simp [hb]
  · change Pr{let p ← StateT.run (if (!(decide (f.L.length < n) &&
        decide (f.R ≠ 0))) = true then _ else _) st}[p.2.bad = true] ≤ _
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hLlt : f.L.length < n := by
      have hg : (decide (f.L.length < n) && decide (f.R ≠ 0)) = true := by
        simpa using hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      exact hg.1
    rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind]
    set rL := (List.range f.L.length).map fun k =>
      AGM.flattenAt (2 * qS + 1) st.reps out (k + 1)
    have hrLen : ∀ k < f.L.length,
        ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).betas.length = 2 * qS + 1 := by
      intro k hk; simp [rL, hk]
    have hrEval : ∀ k < f.L.length,
        ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C (xs.map C.mulG) =
          (f.L[k]?).getD 0 := by
      intro k hk
      have hreps' : ∀ r ∈ st.reps, r.betas.length = xs.length := by
        rw [hinv.xs_len]; exact hinv.reps_len
      have hf := AGM.eval_flattenAt C xs st.reps hreps' out houtValid (k + 1)
      rw [hinv.xs_len] at hf
      have hLk : f.L[k] = (((out.value.groups ())[k + 1]?).getD 0).val := by
        have hkGs : k + 1 < (out.value.groups ()).length := by
          have hk' := hk
          simp only [f, decodeExplainedForge, decodeForge,
            List.length_map, List.length_drop] at hk'
          omega
        simp [f, decodeExplainedForge, decodeForge, hkGs]
      simp [rL, hk, hf, hLk]
    have hstep1 := ensureKeyListProb_bad_le_stepEps C (capM := capM) f.L rL
      hinv hLlt hrEval hb (by omega_dsimp) (by omega_dsimp) (by omega_dsimp)
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun x => x.2.bad = true) _
      (ε := stepEps qS capM n) ?_).trans ?_
    · rintro ⟨Qpt, st1⟩ hm1 hnb1
      have hb1 : st1.bad = false := Bool.eq_false_iff.mpr hnb1
      obtain ⟨hinv1, _, _, _, _, _, _, _, _, _, _, _⟩ :=
        ensureKeyListProb_spec C hinv hLlt hrLen hrEval hm1
      obtain ⟨_, htn1, _, hlf1⟩ := ensureKeyListProb_size C hinv.hagg_nodup hm1
      by_cases hQ0 : Qpt = 0
      · simp [hQ0, hb1]
      · simp only [hQ0, ↓reduceIte]
        rw [StateT.run_bind]
        refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun x => x.2.bad = true) _
          (ε := 0) ?_).trans ?_
        · rintro ⟨_, st2⟩ _ hnb2
          have hb2 : st2.bad = false := Bool.eq_false_iff.mpr hnb2
          simp [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure, hb2]
        · rw [add_zero]
          exact redQueryHsigProb_bad_le_stepEps C (capM := capM) f.R
            (AGM.flattenAt (2 * qS + 1) st.reps out 0) Qpt f.m hinv1 (by simp) hb1
            (by omega_dsimp) (by omega_dsimp)
    · exact (add_le_add hstep1 le_rfl).trans (le_of_eq (two_mul _).symm)

/-- **Total bad-event probability bound (Theorem 2, Slice 3b)**:
across `qS` Round-1 `Sign` queries, `qS'` Round-2 `Sign'` queries, and `qH`
direct random-oracle queries, `runCore` sets `bad = true` with probability at
most `badBound qS qS' qH n`. -/
theorem runCore_bad_le (qS qS' qH : ℕ) (adv : AlgebraicEufAdversary n E M)
    (hS : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => isSignQuery q = true) qS)
    (hS' : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => isSignPrimeQuery q = true) qS')
    (hH : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => isRoQuery q = true) qH) :
    Pr{let xs ← (List.range (2 * qS + 1)).mapM
         fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n))
       let p ← (simulateQ (aomdlHandler C)
         (runCore C qS (xs.map C.mulG) adv)).run ⟨xs, [], false⟩}[p.1.2.bad = true] ≤
      badBound qS qS' qH n := by
  suffices key : ∀ xs ∈ support ((List.range (2 * qS + 1)).mapM
        fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n))),
      Pr{let p ← (simulateQ (aomdlHandler C)
        (runCore C qS (xs.map C.mulG) adv)).run ⟨xs, [], false⟩}[p.1.2.bad = true] ≤
        badBound qS qS' qH n by
    have := prEvent_bind_le_const _ _ _ (badBound qS qS' qH n) key
    simpa only [map_bind] using this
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
  set capM := qH + qS' + 1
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
    (adv.main (AGM.initial C.G pk1)) hinv0 (sizeInv_init qS) (by omega_dsimp)
    halg0 (hS pk1) (hS' pk1) (hH pk1)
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
           p.1.2.bad = true] ≤ 2 * stepEps qS capM n := by
    rintro ⟨⟨out, stSim⟩, aomdlSim⟩ hz hnb
    obtain ⟨⟨bSim, hinvSim⟩, houtValid⟩ := simulate_redHandler_spec C
      (adv.main (AGM.initial C.G pk1)) hinv0 halg0 (hS pk1) hz
    have hszSim := hsimSz _ hz
    rw [simulate_liftRedProb, prEvent_map]
    exact redFinishProb_bad_le C (capM := capM) out hinvSim houtValid hszSim
      (by omega_dsimp) (Bool.eq_false_iff.mpr hnb)
  refine (prEvent_bind_le_prEvent_add_of_support _ _ _ _ htail).trans ?_
  refine (add_le_add (hsimBad rfl) le_rfl).trans ?_
  apply le_of_eq
  unfold badBound
  change (((qH + 3 * qS' : ℕ) : ENNReal) * stepEps qS capM n) + 2 * stepEps qS capM n =
    ((qH + 3 * qS' + 2 : ℕ) : ENNReal) * stepEps qS capM n
  push_cast
  ring

end TableSizes

end Taproot.MuSig2EUF.Probability
