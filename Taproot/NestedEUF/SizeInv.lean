-- Copyright (c) The Bitcoin Core developers
-- Distributed under the MIT software license, see the accompanying
-- file COPYING or http://www.opensource.org/licenses/mit-license.php.
import Taproot.NestedEUF.ReductionDefs

open OracleComp OracleSpec GroupModel.Interaction

/-!
# Table-size invariant and envelopes for the nested EUF reduction

Nested analogue of the `SizeInv` section in `Taproot.MuSig2EUF.Probability`.
Tracks upper bounds on the six dynamic reduction tables (`taggs`, `tnonInts`,
`tnons`, `tsigs`, `linForms`, `tprods`) across every RO, signing, and finish
primitive in `Taproot.NestedEUF.Reduction`.
-/

namespace Taproot.NestedEUF.Probability

open Curve BIP340 DLC MuSig2 MuSig2Security
open AOMDL (AlgRep InteractiveState AomdlFullSpec aomdlHandler)
open Taproot.MuSig2EUF (HaggDom)
open Taproot.NestedEUF.Reduction

/-- `omega`, retrying after reducing pair and structure projections. -/
macro "omega_dsimp" : tactic => `(tactic| first | omega | (dsimp only at *; omega))

/-- Cumulative table-size invariant after `u` table-growing units. -/
def SizeInv {n : ℕ} {E X M : Type} (u : ℕ) (st : RedState n E X M) : Prop :=
  st.taggs.length ≤ u ∧
    st.tnonInts.length ≤ u ∧
    st.tnons.length ≤ u ∧
    st.tsigs.length ≤ u ∧
    st.linForms.length ≤ 2 * u ∧
    st.tprods.length ≤ u

theorem sizeInv_init {n : ℕ} {E X M : Type} (qS : ℕ) :
    SizeInv 0 (RedState.init (n := n) (E := E) (X := X) (M := M) qS) := by
  simp [SizeInv, RedState.init]

theorem sizeInv_mono {n : ℕ} {E X M : Type} {u v : ℕ} {st : RedState n E X M}
    (huv : u ≤ v) (h : SizeInv u st) : SizeInv v st := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨by omega_dsimp, by omega_dsimp, by omega_dsimp,
    by omega_dsimp, by omega_dsimp, by omega_dsimp⟩

section TableSizes

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

omit [AddCommGroup E] [DecidableEq X] [DecidableEq M] in
theorem redQueryHagg_tables_eq {dom : HaggDom E}
    {st st' : RedState n E X M} {v : ZMod n}
    (hmem : (v, st') ∈ support ((redQueryHagg (n := n) (X := X) (M := M) dom).run st)) :
    st'.taggs = st.taggs ∧
      st'.tnonInts = st.tnonInts ∧
      st'.tnons = st.tnons ∧
      st'.tsigs = st.tsigs ∧
      st'.linForms = st.linForms ∧
      st'.tprods = st.tprods := by
  unfold redQueryHagg at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.hagg.find? (fun p => decide (p.1 = dom)) with
  | some pv =>
    rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    rw [hfind] at hmem
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_set, pure_bind, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, _, _, rfl⟩ := hmem
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

omit [AddCommGroup E] [DecidableEq X] [DecidableEq M] in
theorem mapM_redQueryHagg_tables_eq (L : List E) :
    ∀ (Ps : List E) (st st' : RedState n E X M) (coefs : List (ZMod n)),
      (coefs, st') ∈ support
        ((Ps.mapM fun P' => redQueryHagg (n := n) (X := X) (M := M) (L, P')).run st) →
      st'.taggs = st.taggs ∧
        st'.tnonInts = st.tnonInts ∧
        st'.tnons = st.tnons ∧
        st'.tsigs = st.tsigs ∧
        st'.linForms = st.linForms ∧
        st'.tprods = st.tprods
  | [], st, st', coefs, hmem => by
    simp only [List.mapM_nil, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | P :: Ps, st, st', coefs, hmem => by
    simp only [List.mapM_cons, StateT.run_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨v, st1⟩, hm1, ⟨⟨vs, st2⟩, hm2, hm3⟩⟩ := hmem
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm3
    obtain ⟨_, rfl⟩ := hm3
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := redQueryHagg_tables_eq hm1
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := mapM_redQueryHagg_tables_eq L Ps st1 st' vs hm2
    exact ⟨g1.trans h1, g2.trans h2, g3.trans h3, g4.trans h4, g5.trans h5, g6.trans h6⟩

theorem ensureKeyList_size {qS : ℕ} {pk1 : E} {L : List E}
    {rL : List (AlgRep (ZMod n))} {st st' : RedState n E X M} {Qpt : E}
    (hmem : (Qpt, st') ∈ support ((ensureKeyList C qS pk1 L rL).run st)) :
    st'.taggs.length ≤ st.taggs.length + 1 ∧
      st'.tnonInts.length = st.tnonInts.length ∧
      st'.tnons.length = st.tnons.length ∧
      st'.tsigs.length = st.tsigs.length ∧
      st'.linForms.length ≤ st.linForms.length + 1 ∧
      st'.tprods.length = st.tprods.length := by
  unfold ensureKeyList at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind,
    mem_support_bind_iff] at hmem
  obtain ⟨⟨coefs, st1⟩, hm1, hm2⟩ := hmem
  obtain ⟨htg1, htni1, htn1, hts1, hlf1, htp1⟩ :=
    mapM_redQueryHagg_tables_eq L L st st1 coefs hm1
  by_cases hf : L ∉ st.taggs.map (·.L)
  · have hdec : decide (L ∉ st.taggs.map (·.L)) = true := decide_eq_true hf
    simp only [hdec, ↓reduceIte, StateT.run_bind, StateT.run_get,
      StateT.run_set, pure_bind, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hm2
    obtain ⟨_, rfl⟩ := hm2
    refine ⟨by simp, by simp [htni1], by simp [htn1], by simp [hts1], ?_, by simp [htp1]⟩
    by_cases hpk : Guards.trackFormB qS pk1 st.taggs st.tnonInts st.tnons L
      (AGM.linComb (2 * qS + 1) coefs
        ((List.range L.length).map (canonKeyRep (2 * qS + 1) pk1 st.taggs L rL))) = true <;>
      simp [hpk]
  · have hdec : decide (L ∉ st.taggs.map (·.L)) = false := decide_eq_false hf
    simp only [hdec, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hm2
    obtain ⟨_, rfl⟩ := hm2
    exact ⟨by simp [htg1], by simp [htni1], by simp [htn1], by simp [hts1],
      by simp [hlf1], by simp [htp1]⟩

theorem redOracleHagg_size {qS : ℕ} {pk1 : E} {L : List E}
    {rL : List (AlgRep (ZMod n))} {P : E} {st st' : RedState n E X M} {v : ZMod n}
    (hmem : (v, st') ∈ support ((redOracleHagg C qS pk1 L rL P).run st)) :
    st'.taggs.length ≤ st.taggs.length + 1 ∧
      st'.tnonInts.length = st.tnonInts.length ∧
      st'.tnons.length = st.tnons.length ∧
      st'.tsigs.length = st.tsigs.length ∧
      st'.linForms.length ≤ st.linForms.length + 1 ∧
      st'.tprods.length = st.tprods.length := by
  unfold redOracleHagg at hmem
  by_cases hlt : L.length < n
  · simp only [hlt, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨Qpt, st1⟩, hm1, hm2⟩ := hmem
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ensureKeyList_size C hm1
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := redQueryHagg_tables_eq hm2
    exact ⟨by rw [g1]; exact h1, by rw [g2]; exact h2, by rw [g3]; exact h3,
      by rw [g4]; exact h4, by rw [g5]; exact h5, by rw [g6]; exact h6⟩
  · simp only [hlt, ↓reduceIte] at hmem
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := redQueryHagg_tables_eq hmem
    exact ⟨by rw [g1]; exact Nat.le_succ _, by rw [g2], by rw [g3],
      by rw [g4], by rw [g5]; exact Nat.le_succ _, by rw [g6]⟩

theorem redQueryHnonInt_size {qS : ℕ} {R1 R2 Q : E}
    {st st' : RedState n E X M} {b : ZMod n}
    (hmem : (b, st') ∈ support ((redQueryHnonInt C qS R1 R2 Q).run st)) :
    st'.taggs.length = st.taggs.length ∧
      st'.tnonInts.length ≤ st.tnonInts.length + 1 ∧
      st'.tnons.length = st.tnons.length ∧
      st'.tsigs.length = st.tsigs.length ∧
      st'.linForms.length = st.linForms.length ∧
      st'.tprods.length = st.tprods.length := by
  unfold redQueryHnonInt at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.hnonInt.find? (fun p => decide (p.1 = (R1, R2, C.x Q))) with
  | some pb =>
    rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    exact ⟨rfl, Nat.le_succ _, rfl, rfl, rfl, rfl⟩
  | none =>
    rw [hfind] at hmem
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_set, pure_bind, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, _, _, rfl⟩ := hmem
    exact ⟨rfl, le_rfl, rfl, rfl, rfl, rfl⟩

theorem redOracleHnonInt_size {qS : ℕ} {R1 R2 Q : E}
    {st st' : RedState n E X M} {b : ZMod n}
    (hmem : (b, st') ∈ support ((redOracleHnonInt C qS R1 R2 Q).run st)) :
    st'.taggs.length = st.taggs.length ∧
      st'.tnonInts.length ≤ st.tnonInts.length + 1 ∧
      st'.tnons.length = st.tnons.length ∧
      st'.tsigs.length = st.tsigs.length ∧
      st'.linForms.length = st.linForms.length ∧
      st'.tprods.length = st.tprods.length := by
  unfold redOracleHnonInt at hmem
  by_cases hQ : Q = 0
  · simp only [hQ, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    exact ⟨rfl, Nat.le_succ _, rfl, rfl, rfl, rfl⟩
  · simp only [hQ, ↓reduceIte] at hmem
    exact redQueryHnonInt_size C hmem

theorem redQueryHnon_size {qS : ℕ} {R1 R2 Q : E} {m : M}
    {st st' : RedState n E X M} {b : ZMod n}
    (hmem : (b, st') ∈ support ((redQueryHnon C qS R1 R2 Q m).run st)) :
    st'.taggs.length = st.taggs.length ∧
      st'.tnonInts.length = st.tnonInts.length ∧
      st'.tnons.length ≤ st.tnons.length + 1 ∧
      st'.tsigs.length = st.tsigs.length ∧
      st'.linForms.length = st.linForms.length ∧
      st'.tprods.length = st.tprods.length := by
  unfold redQueryHnon at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.hnon.find? (fun p => decide (p.1 = (R1, R2, C.x Q, m))) with
  | some pb =>
    rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    exact ⟨rfl, rfl, Nat.le_succ _, rfl, rfl, rfl⟩
  | none =>
    rw [hfind] at hmem
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_set, pure_bind, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, _, _, rfl⟩ := hmem
    exact ⟨rfl, rfl, le_rfl, rfl, rfl, rfl⟩

theorem redOracleHnon_size {qS : ℕ} {R1 R2 Q : E} {m : M}
    {st st' : RedState n E X M} {b : ZMod n}
    (hmem : (b, st') ∈ support ((redOracleHnon C qS R1 R2 Q m).run st)) :
    st'.taggs.length = st.taggs.length ∧
      st'.tnonInts.length = st.tnonInts.length ∧
      st'.tnons.length ≤ st.tnons.length + 1 ∧
      st'.tsigs.length = st.tsigs.length ∧
      st'.linForms.length = st.linForms.length ∧
      st'.tprods.length = st.tprods.length := by
  unfold redOracleHnon at hmem
  by_cases hQ : Q = 0
  · simp only [hQ, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    exact ⟨rfl, rfl, Nat.le_succ _, rfl, rfl, rfl⟩
  · simp only [hQ, ↓reduceIte] at hmem
    exact redQueryHnon_size C hmem

theorem redQueryHsig_size {qS : ℕ} {pk1 R : E} {repR : AlgRep (ZMod n)}
    {Q : E} {m : M} {st st' : RedState n E X M} {e : ZMod n}
    (hmem : (e, st') ∈ support ((redQueryHsig C qS pk1 R repR Q m).run st)) :
    st'.taggs.length = st.taggs.length ∧
      st'.tnonInts.length = st.tnonInts.length ∧
      st'.tnons.length = st.tnons.length ∧
      st'.tsigs.length ≤ st.tsigs.length + 1 ∧
      st'.linForms.length ≤ st.linForms.length + 1 ∧
      st'.tprods.length = st.tprods.length := by
  unfold redQueryHsig at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.hsig.find? (fun p => decide (p.1 = (C.x R, C.x Q, m))) with
  | some pe =>
    rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    exact ⟨rfl, rfl, rfl, Nat.le_succ _, Nat.le_succ _, rfl⟩
  | none =>
    rw [hfind] at hmem
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_set, pure_bind, StateT.run_pure, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, _, _, rfl⟩ := hmem
    refine ⟨rfl, rfl, rfl, le_rfl, ?_, rfl⟩
    dsimp only
    unfold Guards.newTsigForms
    cases Guards.matchedTaggOf C st.taggs Q with
    | none => simp
    | some tg =>
      dsimp only
      split_ifs <;> simp <;> omega

theorem redOracleHsig_size {qS : ℕ} {pk1 R : E} {repR : AlgRep (ZMod n)}
    {Q : E} {m : M} {st st' : RedState n E X M} {e : ZMod n}
    (hmem : (e, st') ∈ support ((redOracleHsig C qS pk1 R repR Q m).run st)) :
    st'.taggs.length = st.taggs.length ∧
      st'.tnonInts.length = st.tnonInts.length ∧
      st'.tnons.length = st.tnons.length ∧
      st'.tsigs.length ≤ st.tsigs.length + 1 ∧
      st'.linForms.length ≤ st.linForms.length + 1 ∧
      st'.tprods.length = st.tprods.length := by
  unfold redOracleHsig at hmem
  by_cases hRQ : (R = 0 || Q = 0) = true
  · simp only [hRQ, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    exact ⟨rfl, rfl, rfl, Nat.le_succ _, Nat.le_succ _, rfl⟩
  · simp only [hRQ, Bool.false_eq_true, ↓reduceIte] at hmem
    exact redQueryHsig_size C hmem

omit [Fact n.Prime] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
theorem redOracleSign_tables_eq {qS : ℕ} {Xs : List E} {sid : ℕ}
    {st st' : RedState n E X M} {res : Message Bool (AGM.Group n E)}
    (hmem : (res, st') ∈ support ((redOracleSign (n := n) (X := X) (M := M) qS Xs sid).run st)) :
    st'.taggs = st.taggs ∧
      st'.tnonInts = st.tnonInts ∧
      st'.tnons = st.tnons ∧
      st'.tsigs = st.tsigs ∧
      st'.linForms = st.linForms ∧
      st'.tprods = st.tprods := by
  unfold redOracleSign at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  split_ifs at hmem
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem mapM_ensureKeyList_size {qS : ℕ} {pk1 : E}
    (Ls : List (List E)) (rLs : List (List (AlgRep (ZMod n)))) :
    ∀ (ds : List ℕ) (st st' : RedState n E X M) (Qs : List E),
      (Qs, st') ∈ support
        ((ds.mapM fun d =>
          ensureKeyList C qS pk1 ((Ls[d]?).getD []) ((rLs[d]?).getD [])).run st) →
      st'.taggs.length ≤ st.taggs.length + ds.length ∧
        st'.tnonInts.length = st.tnonInts.length ∧
        st'.tnons.length = st.tnons.length ∧
        st'.tsigs.length = st.tsigs.length ∧
        st'.linForms.length ≤ st.linForms.length + ds.length ∧
        st'.tprods.length = st.tprods.length
  | [], st, st', Qs, hmem => by
    simp only [List.mapM_nil, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    exact ⟨by simp, rfl, rfl, rfl, by simp, rfl⟩
  | d :: ds, st, st', Qs, hmem => by
    simp only [List.mapM_cons, StateT.run_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨Qpt, st1⟩, hm1, ⟨⟨Qs', st2⟩, hm2, hm3⟩⟩ := hmem
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm3
    obtain ⟨_, rfl⟩ := hm3
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ensureKeyList_size C hm1
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := mapM_ensureKeyList_size Ls rLs ds st1 st' Qs' hm2
    exact ⟨by simp only [List.length_cons]; omega, g2.trans h2, g3.trans h3, g4.trans h4,
      by simp only [List.length_cons]; omega, g6.trans h6⟩

theorem mapM_redQueryHnonInt_size {qS : ℕ}
    (outs : List (NestedMuSig2.AggNonce E)) (Qs : List E) :
    ∀ (js : List ℕ) (st st' : RedState n E X M) (bs : List (ZMod n)),
      (bs, st') ∈ support
        ((js.mapM fun j =>
          let outj := (outs[j + 1]?).getD ⟨0, 0⟩
          redQueryHnonInt C qS outj.R1 outj.R2 ((Qs[j + 1]?).getD 0)).run st) →
      st'.taggs.length = st.taggs.length ∧
        st'.tnonInts.length ≤ st.tnonInts.length + js.length ∧
        st'.tnons.length = st.tnons.length ∧
        st'.tsigs.length = st.tsigs.length ∧
        st'.linForms.length = st.linForms.length ∧
        st'.tprods.length = st.tprods.length
  | [], st, st', bs, hmem => by
    simp only [List.mapM_nil, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    exact ⟨rfl, by simp, rfl, rfl, rfl, rfl⟩
  | j :: js, st, st', bs, hmem => by
    simp only [List.mapM_cons, StateT.run_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨b, st1⟩, hm1, ⟨⟨bs', st2⟩, hm2, hm3⟩⟩ := hmem
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm3
    obtain ⟨_, rfl⟩ := hm3
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := redQueryHnonInt_size C hm1
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := mapM_redQueryHnonInt_size outs Qs js st1 st' bs' hm2
    exact ⟨g1.trans h1, by simp only [List.length_cons]; omega, g3.trans h3, g4.trans h4,
      g5.trans h5, g6.trans h6⟩

theorem redOracleSign'_size {qS : ℕ} {Xs : List E} {sid : ℕ} {m : M}
    {sizes honestIdxs : List ℕ}
    {q : Explained (ZMod n) (Request M) (AGM.Group n E)}
    {st st' : RedState n E X M} {res : Option (ZMod n × ZMod n)}
    (hmem : (res, st') ∈ support ((redOracleSign' C qS Xs sid m sizes honestIdxs q).run st)) :
    st'.taggs.length ≤ st.taggs.length + sizes.length ∧
      st'.tnonInts.length ≤ st.tnonInts.length + (sizes.length - 1) ∧
      st'.tnons.length ≤ st.tnons.length + 1 ∧
      st'.tsigs.length ≤ st.tsigs.length + 1 ∧
      st'.linForms.length ≤ st.linForms.length + sizes.length + 1 ∧
      st'.tprods.length ≤ st.tprods.length + 1 := by
  unfold redOracleSign' at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.S.find? (fun p => decide (p.1 = sid)) with
  | none =>
    rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  | some pS =>
    rw [hfind] at hmem
    dsimp only at hmem
    split_ifs at hmem
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      obtain ⟨_, rfl⟩ := hmem
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    · rw [StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨Qs, st1⟩, hm1, hm2⟩ := hmem
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mapM_ensureKeyList_size C _ _ _ st st1 Qs hm1
      rw [List.length_range] at h1 h5
      split_ifs at hm2
      · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm2
        obtain ⟨_, rfl⟩ := hm2
        exact ⟨h1, by omega, by omega, by omega, by omega, by omega⟩
      · rw [StateT.run_bind, mem_support_bind_iff] at hm2
        obtain ⟨⟨bInts, st2⟩, hm2, hm3⟩ := hm2
        obtain ⟨i1, i2, i3, i4, i5, i6⟩ := mapM_redQueryHnonInt_size C _ _ _ st1 st2 bInts hm2
        rw [List.length_range] at i2
        rw [StateT.run_bind, mem_support_bind_iff] at hm3
        obtain ⟨⟨b0, st3⟩, hm3, hm4⟩ := hm3
        obtain ⟨j1, j2, j3, j4, j5, j6⟩ := redQueryHnon_size C hm3
        rw [StateT.run_bind, mem_support_bind_iff] at hm4
        obtain ⟨⟨c, st4⟩, hm4, hm5⟩ := hm4
        obtain ⟨k1, k2, k3, k4, k5, k6⟩ := redQueryHsig_size C hm4
        simp only [StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind,
          StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm5
        obtain ⟨_, rfl⟩ := hm5
        refine ⟨by omega_dsimp, by omega_dsimp, by omega_dsimp,
          by omega_dsimp, by omega_dsimp, ?_⟩
        simp only [List.length_cons]
        omega_dsimp

theorem redOracleSign''_tables_eq {qS : ℕ} {pk1 : E} {sid : ℕ}
    {st st' : RedState n E X M} {aomdlSt aomdlSt' : InteractiveState n}
    {res : Option (ZMod n)}
    (hmem : ((res, st'), aomdlSt') ∈ support
      ((simulateQ (aomdlHandler C) ((redOracleSign'' C qS pk1 sid).run st)).run aomdlSt)) :
    st'.taggs = st.taggs ∧
      st'.tnonInts = st.tnonInts ∧
      st'.tnons = st.tnons ∧
      st'.tsigs = st.tsigs ∧
      st'.linForms = st.linForms ∧
      st'.tprods = st.tprods := by
  unfold redOracleSign'' at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.S'.find? (fun p => decide (p.1 = sid)) with
  | none =>
    rw [hfind, StateT.run_pure, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq] at hmem
    obtain ⟨⟨_, rfl⟩, _⟩ := hmem
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | some pS' =>
    rw [hfind] at hmem
    simp only [StateT.run_bind, StateT.run_monadLift, simulateQ_bind,
      mem_support_bind_iff] at hmem
    obtain ⟨⟨⟨ans, st1⟩, aomdlSt1⟩, ⟨⟨ans0, aomdlSt0⟩, _, hpair⟩, hm2⟩ := hmem
    simp only [simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hpair
    obtain ⟨⟨_, rfl⟩, _⟩ := hpair
    cases ans with
    | none =>
      simp only [StateT.run_pure, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq, Prod.mk.injEq] at hm2
      obtain ⟨⟨_, rfl⟩, _⟩ := hm2
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    | some s =>
      simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
        simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq, Prod.mk.injEq] at hm2
      obtain ⟨⟨_, rfl⟩, _⟩ := hm2
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem redFinishProb_size {qS : ℕ} {pk1 : E}
    {out : Explained (ZMod n) (M × ZMod n × List ℕ) (AGM.Group n E)}
    {st st' : RedState n E X M} {res : Bool × NForge n E M}
    (hmem : (res, st') ∈ support ((redFinishProb C qS pk1 out).run st)) :
    st'.taggs.length ≤ st.taggs.length + (decodeForge out.value).levels.length ∧
      st'.tnonInts.length = st.tnonInts.length ∧
      st'.tnons.length = st.tnons.length ∧
      st'.tsigs.length ≤ st.tsigs.length + 1 ∧
      st'.linForms.length ≤ st.linForms.length + (decodeForge out.value).levels.length + 1 ∧
      st'.tprods.length = st.tprods.length := by
  unfold redFinishProb at hmem
  dsimp only at hmem
  split_ifs at hmem
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    exact ⟨by omega, rfl, rfl, by omega, by omega, rfl⟩
  · rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind,
      mem_support_bind_iff] at hmem
    obtain ⟨⟨Qs, st1⟩, hm1, hm2⟩ := hmem
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mapM_ensureKeyList_size C _ _ _ st st1 Qs hm1
    rw [List.length_range] at h1 h5
    split_ifs at hm2
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm2
      obtain ⟨_, rfl⟩ := hm2
      exact ⟨h1, h2, h3, by omega, by omega, h6⟩
    · rw [StateT.run_bind, mem_support_bind_iff] at hm2
      obtain ⟨⟨e, st2⟩, hm2, hm3⟩ := hm2
      obtain ⟨k1, k2, k3, k4, k5, k6⟩ := redQueryHsig_size C hm2
      simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure,
        support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm3
      obtain ⟨_, rfl⟩ := hm3
      exact ⟨by omega_dsimp, k2.trans h2, k3.trans h3, by omega_dsimp, by omega_dsimp, k6.trans h6⟩

/-! ## `SizeInv` envelopes per primitive -/

theorem redOracleHagg_sizeInv {qS u : ℕ} {pk1 : E} {L : List E}
    {rL : List (AlgRep (ZMod n))} {P : E} {st st' : RedState n E X M} {v : ZMod n}
    (hsz : SizeInv u st)
    (hmem : (v, st') ∈ support ((redOracleHagg C qS pk1 L rL P).run st)) :
    SizeInv (u + 1) st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsz
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := redOracleHagg_size C hmem
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem redOracleHnonInt_sizeInv {qS u : ℕ} {R1 R2 Q : E}
    {st st' : RedState n E X M} {b : ZMod n}
    (hsz : SizeInv u st)
    (hmem : (b, st') ∈ support ((redOracleHnonInt C qS R1 R2 Q).run st)) :
    SizeInv (u + 1) st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsz
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := redOracleHnonInt_size C hmem
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem redOracleHnon_sizeInv {qS u : ℕ} {R1 R2 Q : E} {m : M}
    {st st' : RedState n E X M} {b : ZMod n}
    (hsz : SizeInv u st)
    (hmem : (b, st') ∈ support ((redOracleHnon C qS R1 R2 Q m).run st)) :
    SizeInv (u + 1) st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsz
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := redOracleHnon_size C hmem
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem redOracleHsig_sizeInv {qS u : ℕ} {pk1 R : E} {repR : AlgRep (ZMod n)}
    {Q : E} {m : M} {st st' : RedState n E X M} {e : ZMod n}
    (hsz : SizeInv u st)
    (hmem : (e, st') ∈ support ((redOracleHsig C qS pk1 R repR Q m).run st)) :
    SizeInv (u + 1) st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsz
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := redOracleHsig_size C hmem
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

omit [Fact n.Prime] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
theorem redOracleSign_sizeInv {qS u : ℕ} {Xs : List E} {sid : ℕ}
    {st st' : RedState n E X M} {res : Message Bool (AGM.Group n E)}
    (hsz : SizeInv u st)
    (hmem : (res, st') ∈ support ((redOracleSign (n := n) (X := X) (M := M) qS Xs sid).run st)) :
    SizeInv u st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsz
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := redOracleSign_tables_eq hmem
  exact ⟨by rw [g1]; exact h1, by rw [g2]; exact h2, by rw [g3]; exact h3,
    by rw [g4]; exact h4, by rw [g5]; exact h5, by rw [g6]; exact h6⟩

theorem redOracleSign'_sizeInv {qS u : ℕ} {Xs : List E} {sid : ℕ} {m : M}
    {sizes honestIdxs : List ℕ}
    {q : Explained (ZMod n) (Request M) (AGM.Group n E)}
    {st st' : RedState n E X M} {res : Option (ZMod n × ZMod n)}
    (hsz : SizeInv u st)
    (hmem : (res, st') ∈ support ((redOracleSign' C qS Xs sid m sizes honestIdxs q).run st)) :
    SizeInv (u + sizes.length + 1) st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsz
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := redOracleSign'_size C hmem
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem redOracleSign''_sizeInv {qS u : ℕ} {pk1 : E} {sid : ℕ}
    {st st' : RedState n E X M} {aomdlSt aomdlSt' : InteractiveState n}
    {res : Option (ZMod n)}
    (hsz : SizeInv u st)
    (hmem : ((res, st'), aomdlSt') ∈ support
      ((simulateQ (aomdlHandler C) ((redOracleSign'' C qS pk1 sid).run st)).run aomdlSt)) :
    SizeInv u st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsz
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := redOracleSign''_tables_eq C hmem
  exact ⟨by rw [g1]; exact h1, by rw [g2]; exact h2, by rw [g3]; exact h3,
    by rw [g4]; exact h4, by rw [g5]; exact h5, by rw [g6]; exact h6⟩

theorem redFinishProb_sizeInv {qS u : ℕ} {pk1 : E}
    {out : Explained (ZMod n) (M × ZMod n × List ℕ) (AGM.Group n E)}
    {st st' : RedState n E X M} {res : Bool × NForge n E M}
    (hsz : SizeInv u st)
    (hmem : (res, st') ∈ support ((redFinishProb C qS pk1 out).run st)) :
    SizeInv (u + (decodeForge out.value).levels.length + 1) st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsz
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := redFinishProb_size C hmem
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

end TableSizes

end Taproot.NestedEUF.Probability
