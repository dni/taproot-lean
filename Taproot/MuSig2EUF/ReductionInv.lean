import Taproot.MuSig2EUF.ReductionDefs

open OracleComp OracleSpec GroupModel.Interaction

/-!
# Reduction trace invariant (`RedInv`) and oracle step preservation

Defines `RedInv` for `agmReduction` and proves step preservation across
`ensureKeyListProb`, `redOracleHaggProb`, `redOracleHnonProb`,
`redOracleHsigProb`, and `redOracleSignProb`.
-/

namespace Taproot.MuSig2EUF.Reduction

open Curve BIP340 DLC MuSig2 MuSig2Security
open AOMDL (AlgRep Wins winsBool InteractiveState interactiveWinsBool
  AomdlFullSpec queryCh queryDLog oracleCh oracleDLog aomdlHandler
  InteractiveAdversary aomdlInteractiveExperiment interactiveAdvantage)
open Extraction (SessionEq signCoeff forgeRep embedPartialSignRep NonDeg postForgeSolve)

section Inv

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

/-- Combined trace invariant of `agmReduction` across `(st, aomdlSt)` with remaining
Round-1 `Sign` budget `budget`. -/
structure RedInv (qS : ℕ) (xs : List (ZMod n)) (budget : ℕ)
    (st : RedState n E X M) (aomdlSt : InteractiveState n) : Prop where
  xs_len : xs.length = 2 * qS + 1
  aomdl_xs : aomdlSt.xs = xs
  aomdl_aborted : aomdlSt.aborted = false
  aomdl_reps : ∀ r ∈ aomdlSt.reps, r.betas.length = 2 * qS + 1
  reps_len : ∀ r ∈ st.reps, r.betas.length = 2 * qS + 1
  slots_len : st.slots.length = qS
  budget_le : st.nextSlot + budget ≤ qS
  aomdl_count : aomdlSt.reps.length =
    (List.range qS).countP (fun j => ((st.slots[j]?).getD none).isSome)
  slots_dlog : ∀ j < qS, ∀ eq, (st.slots[j]?).getD none = some eq →
    (eq.rep qS j).dlog xs = eq.s
  slots_future : ∀ j, st.nextSlot ≤ j → (st.slots[j]?).getD none = none
  s_nodup : (st.S.map Prod.fst).Nodup
  s'_nodup : (st.S'.map Prod.fst).Nodup
  slot_nodup : (st.S.map (·.2.slot) ++ st.S'.map (·.2.slot)).Nodup
  s_inv : ∀ p ∈ st.S,
    p.1 ∈ st.usedSids ∧ p.1 ∉ st.S'.map Prod.fst ∧
      p.2.slot < st.nextSlot ∧ (st.slots[p.2.slot]?).getD none = none ∧
      p.2.R1 = ((xs.map C.mulG)[1 + 2 * p.2.slot]?).getD 0 ∧
      p.2.R2 = ((xs.map C.mulG)[2 + 2 * p.2.slot]?).getD 0
  s'_inv : ∀ p ∈ st.S',
    p.1 ∈ st.usedSids ∧ p.2.slot < st.nextSlot ∧
      (st.slots[p.2.slot]?).getD none = none ∧
      ((xs.map C.mulG)[0]?).getD 0 ∈ p.2.L ∧
      p.2.ctx.Q ≠ 0 ∧ p.2.ctx.gacc = 1 ∧ p.2.ctx.tacc = 0 ∧
      (p.2.L, p.2.m) ∈ st.Q ∧
      (∃ tg ∈ st.taggs, tg.L = p.2.L ∧ tg.Q = p.2.ctx.Q) ∧
      (∃ tn ∈ st.tnons, C.x tn.Q = C.x p.2.ctx.Q ∧ tn.m = p.2.m ∧
        tn.b = p.2.sess.b ∧ tn.effR C = p.2.sess.R) ∧
      Guards.inTbl st.hsig (C.x p.2.sess.R, C.x p.2.ctx.Q, p.2.m) = true ∧
      Guards.lookupTbl st.hsig (C.x p.2.sess.R, C.x p.2.ctx.Q, p.2.m) = p.2.sess.e
  hagg_nodup : (st.hagg.map Prod.fst).Nodup
  hagg_taggs : ∀ p ∈ st.hagg, p.1.1.length < n → p.1.1 ∈ st.taggs.map (·.L)
  tagg_nodup_all : (st.taggs.map (·.L)).Nodup
  tagg_eval : ∀ tg ∈ st.taggs,
    tg.L.length < n ∧
      (∀ P' ∈ tg.L, Guards.inTbl st.hagg (tg.L, P') = true) ∧
      tg.Q = (tg.L.map fun P => (aggCoefOf st.hagg tg.L P).val • P).sum ∧
      tg.repQ.betas.length = 2 * qS + 1 ∧
      tg.repQ.eval C (xs.map C.mulG) = tg.Q ∧
      (((xs.map C.mulG)[0]?).getD 0 ∈ tg.L →
        tg.aHonest = aggCoefOf st.hagg tg.L (((xs.map C.mulG)[0]?).getD 0))
  hnon_nodup : (st.hnon.map Prod.fst).Nodup
  hnon_tnons : ∀ p ∈ st.hnon, ∃ tn ∈ st.tnons,
    p.1 = (tn.R1, tn.R2, C.x tn.Q, tn.m) ∧ p.2 = tn.b
  hsig_nodup_all : (st.hsig.map Prod.fst).Nodup
  hsig_tsigs : ∀ p ∈ st.hsig, ∃ ts ∈ st.tsigs, ts.dom = p.1 ∧ ts.e = p.2
  tsig_eval : ∀ ts ∈ st.tsigs,
    (∃ m, ts.dom = (C.x ts.R, C.x ts.Q, m)) ∧ ts.R ≠ 0 ∧ ts.Q ≠ 0 ∧
      ts.repR.betas.length = 2 * qS + 1 ∧
      ts.repR.eval C (xs.map C.mulG) = ts.R ∧
      Guards.inTbl st.hsig ts.dom = true ∧
      Guards.lookupTbl st.hsig ts.dom = ts.e
  guard_inv : st.bad = false →
    Guards.GuardInv C qS (((xs.map C.mulG)[0]?).getD 0)
      st.taggs st.tnons st.tsigs st.hsig st.linForms st.slots st.Q

/-- `RedInv` holds right after pre-allocating `2 * qS + 1` challenges. -/
theorem redInv_init (qS : ℕ) (xs : List (ZMod n)) (hxs : xs.length = 2 * qS + 1) :
    RedInv C qS xs qS (RedState.init (n := n) (E := E) (X := X) (M := M) qS)
      ⟨xs, [], false⟩ where
  xs_len := hxs
  aomdl_xs := rfl
  aomdl_aborted := rfl
  aomdl_reps := by intro _ h; cases h
  reps_len := by
    intro r hr
    simp only [RedState.init, AGM.initialRepresentations, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp
  slots_len := by simp [RedState.init]
  budget_le := by simp [RedState.init]
  aomdl_count := by
    simp only [List.length_nil]
    symm
    rw [List.countP_eq_zero]
    intro j hj
    have hjlt : j < qS := List.mem_range.mp hj
    simp [RedState.init, hjlt]
  slots_dlog := by
    intro j hj eq hs
    simp [RedState.init, hj] at hs
  slots_future := by
    intro j _
    by_cases hj : j < qS <;> simp [RedState.init, hj]
  s_nodup := List.nodup_nil
  s'_nodup := List.nodup_nil
  slot_nodup := List.nodup_nil
  s_inv := by intro _ h; cases h
  s'_inv := by intro _ h; cases h
  hagg_nodup := List.nodup_nil
  hagg_taggs := by intro _ h; cases h
  tagg_nodup_all := List.nodup_nil
  tagg_eval := by intro _ h; cases h
  hnon_nodup := List.nodup_nil
  hnon_tnons := by intro _ h; cases h
  hsig_nodup_all := List.nodup_nil
  hsig_tsigs := by intro _ h; cases h
  tsig_eval := by intro _ h; cases h
  guard_inv := fun _ => Guards.guardInv_empty C qS _

omit [AddCommGroup E] [DecidableEq X] [DecidableEq M] in
theorem aggCoefOf_eq_lookupTbl (hagg : List (HaggDom E × ZMod n))
    (L : List E) (P : E) :
    aggCoefOf hagg L P = Guards.lookupTbl hagg (L, P) := by
  unfold aggCoefOf Guards.lookupTbl
  induction hagg with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.find?_cons]
    by_cases h : hd.1 = (L, P) <;> simp [h, ih]

omit [DecidableEq X] [DecidableEq M] in
theorem zipWith_aggCoef_eq_map (hagg : List (HaggDom E × ZMod n))
    (L : List E) :
    List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L
        (L.map (aggCoefOf hagg L)) =
      L.map (fun P => (aggCoefOf hagg L P).val • P) := by
  have hgen : ∀ Ps : List E,
      List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) Ps
          (Ps.map (aggCoefOf hagg L)) =
        Ps.map (fun P => (aggCoefOf hagg L P).val • P) := by
    intro Ps
    induction Ps with
    | nil => rfl
    | cons P Ps ih => simp [ih]
  exact hgen L

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
theorem inTbl_cons_self {D : Type} [DecidableEq D]
    (tbl : List (D × ZMod n)) (d : D) (v : ZMod n) :
    Guards.inTbl ((d, v) :: tbl) d = true := by
  simp

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
theorem inTbl_cons_of_mem {D : Type} [DecidableEq D]
    (tbl : List (D × ZMod n)) (d d' : D) (v : ZMod n) (h : Guards.inTbl tbl d = true) :
    Guards.inTbl ((d', v) :: tbl) d = true := by
  simp [h]

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
theorem inTbl_eq_true_iff {D : Type} [DecidableEq D]
    (tbl : List (D × ZMod n)) (d : D) :
    Guards.inTbl tbl d = true ↔ d ∈ tbl.map Prod.fst := by
  unfold Guards.inTbl
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨q, hq⟩
    exact List.mem_map.mpr ⟨q, List.mem_of_find?_eq_some hq,
      of_decide_eq_true (List.find?_some (p := fun q : D × ZMod n => decide (q.1 = d)) hq)⟩
  · intro hm
    rw [List.mem_map] at hm
    obtain ⟨q, hqMem, hqEq⟩ := hm
    cases hf : tbl.find? (fun p => decide (p.1 = d)) with
    | some r => exact ⟨r, rfl⟩
    | none => exact absurd (decide_eq_true hqEq) (List.find?_eq_none.mp hf q hqMem)

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
theorem lookupTbl_cons_self {D : Type} [DecidableEq D]
    (tbl : List (D × ZMod n)) (d : D) (v : ZMod n) :
    Guards.lookupTbl ((d, v) :: tbl) d = v :=
  Guards.lookupTbl_cons_eq d v tbl

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
theorem lookupTbl_cons_ne {D : Type} [DecidableEq D]
    (tbl : List (D × ZMod n)) {d d' : D} (v : ZMod n) (hne : d ≠ d') :
    Guards.lookupTbl ((d', v) :: tbl) d = Guards.lookupTbl tbl d :=
  Guards.lookupTbl_cons_ne v tbl (Ne.symm hne)

omit [AddCommGroup E] [DecidableEq X] [DecidableEq M] in
/-- Specification of a single `redQueryHaggProb` step. -/
theorem redQueryHaggProb_spec (dom : HaggDom E)
    (st st' : RedState n E X M) (v : ZMod n)
    (hnd : (st.hagg.map Prod.fst).Nodup)
    (hmem : (v, st') ∈ support ((redQueryHaggProb (n := n) dom).run st)) :
    (st'.hagg.map Prod.fst).Nodup ∧
      Guards.inTbl st'.hagg dom = true ∧
      Guards.lookupTbl st'.hagg dom = v ∧
      (∀ d, Guards.inTbl st.hagg d = true →
        Guards.inTbl st'.hagg d = true ∧
          Guards.lookupTbl st'.hagg d = Guards.lookupTbl st.hagg d) ∧
      (∀ p ∈ st'.hagg, p ∈ st.hagg ∨ p.1 = dom) ∧
      st'.reps = st.reps ∧ st'.nextSlot = st.nextSlot ∧
      st'.S = st.S ∧ st'.S' = st.S' ∧ st'.usedSids = st.usedSids ∧
      st'.Q = st.Q ∧ st'.hnon = st.hnon ∧ st'.hsig = st.hsig ∧
      st'.taggs = st.taggs ∧ st'.tnons = st.tnons ∧ st'.tsigs = st.tsigs ∧
      st'.linForms = st.linForms ∧ st'.slots = st.slots ∧ st'.bad = st.bad := by
  unfold redQueryHaggProb at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.hagg.find? (fun p => decide (p.1 = dom)) with
  | some pv =>
    rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨hveq, hst'⟩ := hmem
    rw [hveq, hst']
    have hin : Guards.inTbl st.hagg dom = true := by
      unfold Guards.inTbl; rw [hfind]; rfl
    have hlook : Guards.lookupTbl st.hagg dom = pv.2 := by
      unfold Guards.lookupTbl; rw [hfind]
    exact ⟨hnd, hin, hlook, fun _ h => ⟨h, rfl⟩, fun _ hp => Or.inl hp,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    rw [hfind, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      mem_support_bind_iff] at hmem
    obtain ⟨⟨u, stMid⟩, h1, h2⟩ := hmem
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at h1
    obtain ⟨u', _, hEqU, hEqSt⟩ := h1
    rw [hEqU, hEqSt] at h2
    simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2
    obtain ⟨hveq, hst'⟩ := h2
    rw [hveq, hst']
    have hnotMem : dom ∉ st.hagg.map Prod.fst := by
      intro hm
      rw [List.mem_map] at hm
      obtain ⟨p, hp, hpEq⟩ := hm
      exact absurd (decide_eq_true hpEq) (List.find?_eq_none.mp hfind p hp)
    refine ⟨List.nodup_cons.mpr ⟨hnotMem, hnd⟩,
      inTbl_cons_self st.hagg dom u',
      lookupTbl_cons_self st.hagg dom u', ?_, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro d hd
      have hne : d ≠ dom := by
        intro heq
        subst heq
        exact hnotMem ((inTbl_eq_true_iff st.hagg d).mp hd)
      exact ⟨inTbl_cons_of_mem st.hagg d dom u' hd, lookupTbl_cons_ne st.hagg u' hne⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpOld
      · exact Or.inr rfl
      · exact Or.inl hpOld

omit [AddCommGroup E] [DecidableEq X] [DecidableEq M] in
/-- Specification of batch `Ps.mapM (fun P' => redQueryHaggProb (L, P'))`. -/
theorem mapM_redQueryHaggProb_spec (L : List E) :
    ∀ (Ps : List E) (st st' : RedState n E X M) (coefs : List (ZMod n)),
      (st.hagg.map Prod.fst).Nodup →
      (coefs, st') ∈ support
        ((Ps.mapM fun P' => redQueryHaggProb (n := n) (L, P')).run st) →
      (st'.hagg.map Prod.fst).Nodup ∧
        (∀ P' ∈ Ps, Guards.inTbl st'.hagg (L, P') = true) ∧
        coefs = Ps.map (aggCoefOf st'.hagg L) ∧
        (∀ d, Guards.inTbl st.hagg d = true →
          Guards.inTbl st'.hagg d = true ∧
            Guards.lookupTbl st'.hagg d = Guards.lookupTbl st.hagg d) ∧
        (∀ p ∈ st'.hagg, p ∈ st.hagg ∨ p.1.1 = L) ∧
        ((∀ P' ∈ Ps, Guards.inTbl st.hagg (L, P') = true) → st' = st) ∧
        st'.reps = st.reps ∧ st'.nextSlot = st.nextSlot ∧
        st'.S = st.S ∧ st'.S' = st.S' ∧ st'.usedSids = st.usedSids ∧
        st'.Q = st.Q ∧ st'.hnon = st.hnon ∧ st'.hsig = st.hsig ∧
        st'.taggs = st.taggs ∧ st'.tnons = st.tnons ∧ st'.tsigs = st.tsigs ∧
        st'.linForms = st.linForms ∧ st'.slots = st.slots ∧ st'.bad = st.bad
  | [], st, st', coefs, hnd, hmem => by
    simp only [List.mapM_nil, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨rfl, hst'⟩ := hmem
    subst hst'
    refine ⟨hnd, ?_, rfl, fun _ h => ⟨h, rfl⟩,
      fun _ hp => Or.inl hp, fun _ => rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro _ h; cases h
  | P :: Ps, st, st', coefs, hnd, hmem => by
    rw [List.mapM_cons, StateT.run_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨v, stMid⟩, h1, h2m⟩ := hmem
    rw [bind_pure_comp, StateT.run_map, support_map] at h2m
    obtain ⟨⟨vs, stEnd⟩, h2, hEqEnd⟩ := h2m
    simp only [Prod.mk.injEq] at hEqEnd
    obtain ⟨hcoefs, hst'⟩ := hEqEnd
    subst hcoefs hst'
    have hs1 := redQueryHaggProb_spec (L, P) st stMid v hnd h1
    obtain ⟨hndMid, hinMid, hlookMid, hpresMid, hmemMid, hfieldsMid⟩ := hs1
    have hs2 := mapM_redQueryHaggProb_spec L Ps stMid stEnd vs hndMid h2
    obtain ⟨hndEnd, hinPs, hvsEq, hpresEnd, hmemEnd, hhitPs, hfieldsEnd⟩ := hs2
    have hinPEnd : Guards.inTbl stEnd.hagg (L, P) = true := (hpresEnd _ hinMid).1
    have hlookPEnd : aggCoefOf stEnd.hagg L P = v := by
      rw [aggCoefOf_eq_lookupTbl, (hpresEnd _ hinMid).2, hlookMid]
    refine ⟨hndEnd, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro P' hP'
      rcases List.mem_cons.mp hP' with rfl | hPs
      · exact hinPEnd
      · exact hinPs P' hPs
    · simp [hlookPEnd, hvsEq]
    · intro d hd
      obtain ⟨hd1, hl1⟩ := hpresMid d hd
      obtain ⟨hd2, hl2⟩ := hpresEnd d hd1
      exact ⟨hd2, hl2.trans hl1⟩
    · intro p hp
      rcases hmemEnd p hp with hpMid | hL
      · rcases hmemMid p hpMid with hpOld | hLP
        · exact Or.inl hpOld
        · exact Or.inr (congrArg Prod.fst hLP)
      · exact Or.inr hL
    · intro hallHit
      have hhitP : stMid = st := by
        have hin0 := hallHit P List.mem_cons_self
        unfold redQueryHaggProb at h1
        rw [StateT.run_bind, StateT.run_get, pure_bind] at h1
        rw [inTbl_eq_true_iff, List.mem_map] at hin0
        obtain ⟨pv, hpv, hpvEq⟩ := hin0
        cases hfind : st.hagg.find? (fun p => decide (p.1 = (L, P))) with
        | none =>
          exact absurd (decide_eq_true hpvEq) (List.find?_eq_none.mp hfind pv hpv)
        | some qw =>
          rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff,
            Prod.mk.injEq] at h1
          exact h1.2
      subst hhitP
      exact hhitPs (fun P' hP' => hallHit P' (List.mem_cons_of_mem _ hP'))
    · exact ⟨hfieldsEnd.1.trans hfieldsMid.1,
        hfieldsEnd.2.1.trans hfieldsMid.2.1,
        hfieldsEnd.2.2.1.trans hfieldsMid.2.2.1,
        hfieldsEnd.2.2.2.1.trans hfieldsMid.2.2.2.1,
        hfieldsEnd.2.2.2.2.1.trans hfieldsMid.2.2.2.2.1,
        hfieldsEnd.2.2.2.2.2.1.trans hfieldsMid.2.2.2.2.2.1,
        hfieldsEnd.2.2.2.2.2.2.1.trans hfieldsMid.2.2.2.2.2.2.1,
        hfieldsEnd.2.2.2.2.2.2.2.1.trans hfieldsMid.2.2.2.2.2.2.2.1,
        hfieldsEnd.2.2.2.2.2.2.2.2.1.trans hfieldsMid.2.2.2.2.2.2.2.2.1,
        hfieldsEnd.2.2.2.2.2.2.2.2.2.1.trans hfieldsMid.2.2.2.2.2.2.2.2.2.1,
        hfieldsEnd.2.2.2.2.2.2.2.2.2.2.1.trans hfieldsMid.2.2.2.2.2.2.2.2.2.2.1,
        hfieldsEnd.2.2.2.2.2.2.2.2.2.2.2.1.trans hfieldsMid.2.2.2.2.2.2.2.2.2.2.2.1,
        hfieldsEnd.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hfieldsMid.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hfieldsEnd.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hfieldsMid.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- `ensureKeyListProb` preserves `RedInv`, leaves `reps`/`nextSlot`/`S`/`S'`/`usedSids`/`Q`/
`slots` unchanged, and ensures a matching `TaggEntry` in `st'.taggs`. -/
theorem ensureKeyListProb_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    {L : List E} {rL : List (AlgRep (ZMod n))} {Qpt : E}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hLlt : L.length < n)
    (hrLen : ∀ k < L.length,
      ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).betas.length = 2 * qS + 1)
    (hrEval : ∀ k < L.length,
      ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C (xs.map C.mulG) = (L[k]?).getD 0)
    (hmem : (Qpt, st') ∈ support
      ((ensureKeyListProb C qS (((xs.map C.mulG)[0]?).getD 0) L rL).run st)) :
    RedInv C qS xs budget st' aomdlSt ∧
      (∃ tg ∈ st'.taggs, tg.L = L ∧ tg.Q = Qpt) ∧
      (∀ tg ∈ st.taggs, tg ∈ st'.taggs) ∧
      (∀ tn ∈ st.tnons, tn ∈ st'.tnons) ∧
      (∀ d, Guards.inTbl st.hsig d = true →
        Guards.inTbl st'.hsig d = true ∧
          Guards.lookupTbl st'.hsig d = Guards.lookupTbl st.hsig d) ∧
      st'.reps = st.reps ∧ st'.nextSlot = st.nextSlot ∧
      st'.S = st.S ∧ st'.S' = st.S' ∧ st'.usedSids = st.usedSids ∧
      st'.Q = st.Q ∧ st'.slots = st.slots := by
  set pk1 := ((xs.map C.mulG)[0]?).getD 0
  unfold ensureKeyListProb at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨coefs, st1⟩, hm1, hrest⟩ := hmem
  have hms := mapM_redQueryHaggProb_spec L L st st1 coefs hinv.hagg_nodup hm1
  obtain ⟨hnd1, hinL1, hcoefsEq, hpres1, hmem1, hhit1,
    hreps1, hns1, hS1, hS'1, hus1, hQ1, hhnon1, hhsig1,
    _, htnons1, htsigs1, _, hslots1, _⟩ := hms
  by_cases hfresh : L ∉ st.taggs.map (·.L)
  · simp only [decide_eq_true hfresh, ↓reduceIte, StateT.run_bind, StateT.run_get,
      StateT.run_set, pure_bind, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hrest
    obtain ⟨hQptEq, hst'⟩ := hrest
    subst hQptEq hst'
    set Qsum := (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L coefs).sum
    set repQ := Guards.repQOf (2 * qS + 1) pk1 L rL coefs
    set aHonest := aggCoefOf st1.hagg L pk1
    set formB := Guards.buildLinForm C qS st.taggs st.tnons repQ
    set bTagg := Guards.checkTagg C pk1 st.taggs st.tnons st.tsigs st.hsig L Qsum formB
    set tgNew := Guards.mkTaggEntry C qS st.taggs st.tnons L Qsum repQ aHonest
    have hx0 : C.mulG ((xs[0]?).getD 0) = pk1 := by
      have hpos : 0 < xs.length := by have := hinv.xs_len; omega
      simp [pk1, hpos]
    have hrepQEval : repQ.eval C (xs.map C.mulG) = Qsum := by
      have h := Guards.repQOf_eval C xs pk1 L rL coefs hx0
        (by rw [hinv.xs_len]; exact hrLen) (by rw [hinv.xs_len]; exact hrEval)
      rw [hinv.xs_len] at h
      exact h
    have hQsum : Qsum = (L.map fun P => (aggCoefOf st1.hagg L P).val • P).sum := by
      dsimp only [Qsum]
      rw [hcoefsEq, zipWith_aggCoef_eq_map]
    refine ⟨?_, ⟨tgNew, List.mem_cons_self, rfl, rfl⟩,
      fun _ h => List.mem_cons_of_mem _ h,
      fun _ h => htnons1 ▸ h,
      fun _ hd => by dsimp only; rw [hhsig1]; exact ⟨hd, rfl⟩,
      hreps1, hns1, hS1, hS'1, hus1, hQ1, hslots1⟩
    refine
      { xs_len := hinv.xs_len
        aomdl_xs := hinv.aomdl_xs
        aomdl_aborted := hinv.aomdl_aborted
        aomdl_reps := hinv.aomdl_reps
        reps_len := hreps1 ▸ hinv.reps_len
        slots_len := hslots1 ▸ hinv.slots_len
        budget_le := hns1 ▸ hinv.budget_le
        aomdl_count := hslots1 ▸ hinv.aomdl_count
        slots_dlog := hslots1 ▸ hinv.slots_dlog
        slots_future := by dsimp only; rw [hns1, hslots1]; exact hinv.slots_future
        s_nodup := hS1 ▸ hinv.s_nodup
        s'_nodup := hS'1 ▸ hinv.s'_nodup
        slot_nodup := by dsimp only; rw [hS1, hS'1]; exact hinv.slot_nodup
        s_inv := by dsimp only; rw [hS1, hS'1, hus1, hns1, hslots1]; exact hinv.s_inv
        s'_inv := ?_
        hagg_nodup := hnd1
        hagg_taggs := ?_
        tagg_nodup_all := by
          dsimp only
          rw [List.map_cons]
          exact List.nodup_cons.mpr ⟨hfresh, hinv.tagg_nodup_all⟩
        tagg_eval := ?_
        hnon_nodup := hhnon1 ▸ hinv.hnon_nodup
        hnon_tnons := by dsimp only; rw [hhnon1, htnons1]; exact hinv.hnon_tnons
        hsig_nodup_all := hhsig1 ▸ hinv.hsig_nodup_all
        hsig_tsigs := by dsimp only; rw [hhsig1, htsigs1]; exact hinv.hsig_tsigs
        tsig_eval := by dsimp only; rw [htsigs1, hhsig1]; exact hinv.tsig_eval
        guard_inv := ?_ }
    · intro p hp
      dsimp only at hp ⊢
      rw [hS'1] at hp
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨tg, htg, htgL, htgQ⟩, h10, h11, h12⟩ :=
        hinv.s'_inv p hp
      rw [hus1, hns1, hslots1, hQ1, htnons1, hhsig1]
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
        ⟨tg, List.mem_cons_of_mem _ htg, htgL, htgQ⟩, h10, h11, h12⟩
    · intro p hp hlt
      dsimp only at hp ⊢
      rw [List.map_cons]
      rcases hmem1 p hp with hpOld | hpL
      · exact List.mem_cons_of_mem _ (hinv.hagg_taggs p hpOld hlt)
      · exact hpL ▸ List.mem_cons_self
    · intro tg htg
      dsimp only at htg ⊢
      rcases List.mem_cons.mp htg with rfl | htgOld
      · exact ⟨hLlt, hinL1, hQsum, Guards.repQOf_betas_length _ _ _ _ _,
          hrepQEval, fun _ => rfl⟩
      · obtain ⟨hl, hinOld, hQOld, hlenOld, hevOld, haOld⟩ := hinv.tagg_eval tg htgOld
        refine ⟨hl, fun P' hP' => (hpres1 _ (hinOld P' hP')).1, ?_, hlenOld, hevOld, ?_⟩
        · rw [hQOld]
          congr 1
          apply List.map_congr_left
          intro P' hP'
          have hlk := (hpres1 (tg.L, P') (hinOld P' hP')).2
          rw [aggCoefOf_eq_lookupTbl, aggCoefOf_eq_lookupTbl, hlk]
        · intro hpkIn
          rw [haOld hpkIn, aggCoefOf_eq_lookupTbl, aggCoefOf_eq_lookupTbl,
            (hpres1 (tg.L, pk1) (hinOld pk1 hpkIn)).2]
    · intro hbadFalse
      dsimp only at hbadFalse ⊢
      simp only [Bool.or_eq_false_iff] at hbadFalse
      rw [htnons1, htsigs1, hhsig1, hslots1, hQ1]
      exact Guards.guardInv_step_tagg C (hinv.guard_inv hbadFalse.1) hfresh
        (Guards.repQOf_betas_length _ _ _ _ _) hbadFalse.2
  · have hmemL : L ∈ st.taggs.map (·.L) := by simpa using hfresh
    rw [List.mem_map] at hmemL
    obtain ⟨tg, htg, htgL⟩ := hmemL
    obtain ⟨_, hinTg, hQTg, _⟩ := hinv.tagg_eval tg htg
    have hstEq : st1 = st := hhit1 (htgL ▸ hinTg)
    subst hstEq
    simp only [decide_eq_false hfresh, Bool.false_eq_true, ↓reduceIte,
      StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hrest
    obtain ⟨hQptEq, hst'⟩ := hrest
    rw [hst']
    have hQeq : Qpt = tg.Q := by
      rw [hQptEq, hcoefsEq, zipWith_aggCoef_eq_map, ← htgL, hQTg]
    exact ⟨hinv, ⟨tg, htg, htgL, hQeq.symm⟩,
      fun _ h => h, fun _ h => h, fun _ hd => ⟨hd, rfl⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `redQueryHaggProb (L, P)` preserves `RedInv` when
`L.length < n → L ∈ st.taggs.map (·.L)`. -/
theorem redQueryHaggProb_preserves_inv {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    {L : List E} {P : E} {v : ZMod n}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hLin : L.length < n → L ∈ st.taggs.map (·.L))
    (hmem : (v, st') ∈ support ((redQueryHaggProb (n := n) (L, P)).run st)) :
    RedInv C qS xs budget st' aomdlSt ∧ st'.reps = st.reps := by
  have hs := redQueryHaggProb_spec (L, P) st st' v hinv.hagg_nodup hmem
  obtain ⟨hnd, _, _, hpres, hmemH,
    hreps, hns, hS, hS', hus, hQ, hhnon, hhsig,
    htaggs, htnons, htsigs, hlf, hslots, hbad⟩ := hs
  refine ⟨?_, hreps⟩
  refine
    { xs_len := hinv.xs_len
      aomdl_xs := hinv.aomdl_xs
      aomdl_aborted := hinv.aomdl_aborted
      aomdl_reps := hinv.aomdl_reps
      reps_len := hreps ▸ hinv.reps_len
      slots_len := hslots ▸ hinv.slots_len
      budget_le := hns ▸ hinv.budget_le
      aomdl_count := hslots ▸ hinv.aomdl_count
      slots_dlog := hslots ▸ hinv.slots_dlog
      slots_future := by rw [hns, hslots]; exact hinv.slots_future
      s_nodup := hS ▸ hinv.s_nodup
      s'_nodup := hS' ▸ hinv.s'_nodup
      slot_nodup := by rw [hS, hS']; exact hinv.slot_nodup
      s_inv := by rw [hS, hS', hus, hns, hslots]; exact hinv.s_inv
      s'_inv := by rw [hS', hus, hns, hslots, hQ, htaggs, htnons, hhsig]; exact hinv.s'_inv
      hagg_nodup := hnd
      hagg_taggs := fun p hp hlt => by
        rw [htaggs]
        rcases hmemH p hp with hpOld | hpEq
        · exact hinv.hagg_taggs p hpOld hlt
        · have hLeq : p.1.1 = L := congrArg Prod.fst hpEq
          rw [hLeq] at hlt ⊢
          exact hLin hlt
      tagg_nodup_all := htaggs ▸ hinv.tagg_nodup_all
      tagg_eval := fun tg htg => by
        rw [htaggs] at htg
        obtain ⟨hl, hinOld, hQOld, hlenOld, hevOld, haOld⟩ := hinv.tagg_eval tg htg
        refine ⟨hl, fun P' hP' => (hpres _ (hinOld P' hP')).1, ?_, hlenOld, hevOld, ?_⟩
        · rw [hQOld]
          congr 1
          apply List.map_congr_left
          intro P' hP'
          rw [aggCoefOf_eq_lookupTbl, aggCoefOf_eq_lookupTbl,
            (hpres (tg.L, P') (hinOld P' hP')).2]
        · intro hpkIn
          rw [haOld hpkIn, aggCoefOf_eq_lookupTbl, aggCoefOf_eq_lookupTbl,
            (hpres (tg.L, _) (hinOld _ hpkIn)).2]
      hnon_nodup := hhnon ▸ hinv.hnon_nodup
      hnon_tnons := by rw [hhnon, htnons]; exact hinv.hnon_tnons
      hsig_nodup_all := hhsig ▸ hinv.hsig_nodup_all
      hsig_tsigs := by rw [hhsig, htsigs]; exact hinv.hsig_tsigs
      tsig_eval := by rw [htsigs, hhsig]; exact hinv.tsig_eval
      guard_inv := fun hb => by
        rw [htaggs, htnons, htsigs, hhsig, hlf, hslots, hQ]
        exact hinv.guard_inv (hbad ▸ hb) }

/-- `redOracleHaggProb` preserves `RedInv` and `st.reps`. -/
theorem redOracleHaggProb_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    {L : List E} {rL : List (AlgRep (ZMod n))} {P : E} {v : ZMod n}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hrLen : ∀ k < L.length,
      ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).betas.length = 2 * qS + 1)
    (hrEval : ∀ k < L.length,
      ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C (xs.map C.mulG) = (L[k]?).getD 0)
    (hmem : (v, st') ∈ support
      ((redOracleHaggProb C qS (((xs.map C.mulG)[0]?).getD 0) L rL P).run st)) :
    RedInv C qS xs budget st' aomdlSt ∧ st'.reps = st.reps := by
  unfold redOracleHaggProb at hmem
  by_cases hlt : L.length < n
  · simp only [hlt, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨Qpt, stMid⟩, hm1, hm2⟩ := hmem
    obtain ⟨hinvMid, ⟨tg, htg, htgL, _⟩, _, _, _, hrepsMid, _⟩ :=
      ensureKeyListProb_spec C hinv hlt hrLen hrEval hm1
    have hLin : L.length < n → L ∈ stMid.taggs.map (·.L) :=
      fun _ => List.mem_map.mpr ⟨tg, htg, htgL⟩
    obtain ⟨hinvEnd, hrepsEnd⟩ := redQueryHaggProb_preserves_inv C hinvMid hLin hm2
    exact ⟨hinvEnd, hrepsEnd.trans hrepsMid⟩
  · simp only [hlt, ↓reduceIte] at hmem
    exact redQueryHaggProb_preserves_inv C hinv (fun h => (hlt h).elim) hmem

/-- `redQueryHnonProb` preserves `RedInv`, leaves `reps`/`S`/`S'`/`Q`/`slots` unchanged,
and guarantees a matching `TnonEntry` in `st'.tnons`. -/
theorem redQueryHnonProb_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    {R1 R2 Q : E} {m : M} {b : ZMod n}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hmem : (b, st') ∈ support ((redQueryHnonProb C qS R1 R2 Q m).run st)) :
    RedInv C qS xs budget st' aomdlSt ∧
      (∃ tn ∈ st'.tnons, tn.R1 = R1 ∧ tn.R2 = R2 ∧ C.x tn.Q = C.x Q ∧ tn.m = m ∧ tn.b = b) ∧
      (∀ tg ∈ st.taggs, tg ∈ st'.taggs) ∧
      (∀ tn ∈ st.tnons, tn ∈ st'.tnons) ∧
      (∀ d, Guards.inTbl st.hsig d = true →
        Guards.inTbl st'.hsig d = true ∧
          Guards.lookupTbl st'.hsig d = Guards.lookupTbl st.hsig d) ∧
      st'.reps = st.reps ∧ st'.nextSlot = st.nextSlot ∧
      st'.S = st.S ∧ st'.S' = st.S' ∧ st'.usedSids = st.usedSids ∧
      st'.Q = st.Q ∧ st'.slots = st.slots := by
  set dom : HnonDom E X M := (R1, R2, C.x Q, m)
  unfold redQueryHnonProb at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.hnon.find? (fun p => decide (p.1 = dom)) with
  | some pb =>
    rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨hbeq, hst'⟩ := hmem
    rw [hbeq, hst']
    have hpbMem := List.mem_of_find?_eq_some hfind
    have hpbEq : pb.1 = dom :=
      of_decide_eq_true
        (List.find?_some (p := fun p : HnonDom E X M × ZMod n => decide (p.1 = dom)) hfind)
    obtain ⟨tn, htn, htnDom, htnB⟩ := hinv.hnon_tnons pb hpbMem
    have hEqDom : (R1, R2, C.x Q, m) = (tn.R1, tn.R2, C.x tn.Q, tn.m) :=
      hpbEq.symm.trans htnDom
    simp only [Prod.mk.injEq] at hEqDom
    obtain ⟨hR1, hR2, hxQ, hmEq⟩ := hEqDom
    exact ⟨hinv, ⟨tn, htn, hR1.symm, hR2.symm, hxQ.symm, hmEq.symm, htnB.symm⟩,
      fun _ h => h, fun _ h => h, fun _ hd => ⟨hd, rfl⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    rw [hfind, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      mem_support_bind_iff] at hmem
    obtain ⟨⟨u, stMid⟩, h1, h2⟩ := hmem
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at h1
    obtain ⟨u', _, hEqU, hEqSt⟩ := h1
    rw [hEqU, hEqSt] at h2
    simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2
    obtain ⟨hbeq, hst'⟩ := h2
    rw [hbeq, hst']
    have hnotMem : dom ∉ st.hnon.map Prod.fst := by
      intro hm
      rw [List.mem_map] at hm
      obtain ⟨p, hp, hpEq⟩ := hm
      exact absurd (decide_eq_true hpEq) (List.find?_eq_none.mp hfind p hp)
    set tnNew : Guards.TnonEntry n E M := ⟨R1, R2, Q, m, u'⟩
    refine ⟨?_, ⟨tnNew, List.mem_cons_self, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ h => h, fun _ h => List.mem_cons_of_mem _ h,
      fun _ hd => ⟨hd, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine
      { xs_len := hinv.xs_len
        aomdl_xs := hinv.aomdl_xs
        aomdl_aborted := hinv.aomdl_aborted
        aomdl_reps := hinv.aomdl_reps
        reps_len := hinv.reps_len
        slots_len := hinv.slots_len
        budget_le := hinv.budget_le
        aomdl_count := hinv.aomdl_count
        slots_dlog := hinv.slots_dlog
        slots_future := hinv.slots_future
        s_nodup := hinv.s_nodup
        s'_nodup := hinv.s'_nodup
        slot_nodup := hinv.slot_nodup
        s_inv := hinv.s_inv
        s'_inv := fun p hp => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9,
            ⟨tn, htn, htn1, htn2, htn3, htn4⟩, h11, h12⟩ := hinv.s'_inv p hp
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9,
            ⟨tn, List.mem_cons_of_mem _ htn, htn1, htn2, htn3, htn4⟩, h11, h12⟩
        hagg_nodup := hinv.hagg_nodup
        hagg_taggs := hinv.hagg_taggs
        tagg_nodup_all := hinv.tagg_nodup_all
        tagg_eval := hinv.tagg_eval
        hnon_nodup := List.nodup_cons.mpr ⟨hnotMem, hinv.hnon_nodup⟩
        hnon_tnons := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hpOld
          · exact ⟨tnNew, List.mem_cons_self, rfl, rfl⟩
          · obtain ⟨tn, htn, h1, h2⟩ := hinv.hnon_tnons p hpOld
            exact ⟨tn, List.mem_cons_of_mem _ htn, h1, h2⟩
        hsig_nodup_all := hinv.hsig_nodup_all
        hsig_tsigs := hinv.hsig_tsigs
        tsig_eval := hinv.tsig_eval
        guard_inv := fun hb => by
          dsimp only at hb ⊢
          simp only [Bool.or_eq_false_iff] at hb
          exact Guards.guardInv_step_tnon C (hinv.guard_inv hb.1) hb.2 }

/-- `redOracleHnonProb` preserves `RedInv` and `st.reps`. -/
theorem redOracleHnonProb_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    {R1 R2 Q : E} {m : M} {b : ZMod n}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hmem : (b, st') ∈ support ((redOracleHnonProb C qS R1 R2 Q m).run st)) :
    RedInv C qS xs budget st' aomdlSt ∧ st'.reps = st.reps := by
  unfold redOracleHnonProb at hmem
  by_cases hQ : Q = 0
  · simp only [hQ, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    exact ⟨hmem.2 ▸ hinv, hmem.2 ▸ rfl⟩
  · simp only [hQ, ↓reduceIte] at hmem
    obtain ⟨hinv', _, _, _, _, hreps, _⟩ := redQueryHnonProb_spec C hinv hmem
    exact ⟨hinv', hreps⟩

/-- `redQueryHsigProb` (when `R ≠ 0` and `Q ≠ 0`) preserves `RedInv`, leaves `reps`/`S`/`S'`/`Q`/
`slots` unchanged, and guarantees `(C.x R, C.x Q, m)` in `st'.hsig` + `st'.tsigs`. -/
theorem redQueryHsigProb_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    {R : E} {repR : AlgRep (ZMod n)} {Q : E} {m : M} {e : ZMod n}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hR0 : R ≠ 0) (hQ0 : Q ≠ 0)
    (hrLen : repR.betas.length = 2 * qS + 1)
    (hrEval : repR.eval C (xs.map C.mulG) = R)
    (hmem : (e, st') ∈ support
      ((redQueryHsigProb C qS (((xs.map C.mulG)[0]?).getD 0) R repR Q m).run st)) :
    RedInv C qS xs budget st' aomdlSt ∧
      Guards.inTbl st'.hsig (C.x R, C.x Q, m) = true ∧
      Guards.lookupTbl st'.hsig (C.x R, C.x Q, m) = e ∧
      (∃ ts ∈ st'.tsigs, ts.dom = (C.x R, C.x Q, m) ∧ ts.e = e) ∧
      (∀ tg ∈ st.taggs, tg ∈ st'.taggs) ∧
      (∀ tn ∈ st.tnons, tn ∈ st'.tnons) ∧
      st'.reps = st.reps ∧ st'.nextSlot = st.nextSlot ∧
      st'.S = st.S ∧ st'.S' = st.S' ∧ st'.usedSids = st.usedSids ∧
      st'.Q = st.Q ∧ st'.slots = st.slots ∧ st'.hagg = st.hagg := by
  set pk1 := ((xs.map C.mulG)[0]?).getD 0
  set dom : HsigDom X M := (C.x R, C.x Q, m)
  unfold redQueryHsigProb at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.hsig.find? (fun p => decide (p.1 = dom)) with
  | some pe =>
    rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨heeq, hst'⟩ := hmem
    rw [heeq, hst']
    have hpeMem := List.mem_of_find?_eq_some hfind
    have hpeEq : pe.1 = dom :=
      of_decide_eq_true
        (List.find?_some (p := fun p : HsigDom X M × ZMod n => decide (p.1 = dom)) hfind)
    have hin : Guards.inTbl st.hsig dom = true := by
      unfold Guards.inTbl; rw [hfind]; rfl
    have hlook : Guards.lookupTbl st.hsig dom = pe.2 := by
      unfold Guards.lookupTbl; rw [hfind]
    obtain ⟨ts, hts, htsDom, htsE⟩ := hinv.hsig_tsigs pe hpeMem
    exact ⟨hinv, hin, hlook, ⟨ts, hts, htsDom.trans hpeEq, htsE⟩,
      fun _ h => h, fun _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | none =>
    rw [hfind, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      mem_support_bind_iff] at hmem
    obtain ⟨⟨u, stMid⟩, h1, h2⟩ := hmem
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at h1
    obtain ⟨u', _, hEqU, hEqSt⟩ := h1
    rw [hEqU, hEqSt] at h2
    simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2
    obtain ⟨heeq, hst'⟩ := h2
    rw [heeq, hst']
    have hnotMem : dom ∉ st.hsig.map Prod.fst := by
      intro hm
      rw [List.mem_map] at hm
      obtain ⟨p, hp, hpEq⟩ := hm
      exact absurd (decide_eq_true hpEq) (List.find?_eq_none.mp hfind p hp)
    set tsNew := Guards.mkTsigEntry C qS st.taggs st.tnons dom R Q repR u'
    have hpresHsig : ∀ d, Guards.inTbl st.hsig d = true →
        Guards.inTbl ((dom, u') :: st.hsig) d = true ∧
          Guards.lookupTbl ((dom, u') :: st.hsig) d = Guards.lookupTbl st.hsig d := by
      intro d hd
      have hne : d ≠ dom := by
        intro heq
        exact hnotMem (heq ▸ (inTbl_eq_true_iff st.hsig d).mp hd)
      exact ⟨inTbl_cons_of_mem st.hsig d dom u' hd, lookupTbl_cons_ne st.hsig u' hne⟩
    refine ⟨?_, inTbl_cons_self st.hsig dom u',
      lookupTbl_cons_self st.hsig dom u',
      ⟨tsNew, List.mem_cons_self, rfl, rfl⟩,
      fun _ h => h, fun _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine
      { xs_len := hinv.xs_len
        aomdl_xs := hinv.aomdl_xs
        aomdl_aborted := hinv.aomdl_aborted
        aomdl_reps := hinv.aomdl_reps
        reps_len := hinv.reps_len
        slots_len := hinv.slots_len
        budget_le := hinv.budget_le
        aomdl_count := hinv.aomdl_count
        slots_dlog := hinv.slots_dlog
        slots_future := hinv.slots_future
        s_nodup := hinv.s_nodup
        s'_nodup := hinv.s'_nodup
        slot_nodup := hinv.slot_nodup
        s_inv := hinv.s_inv
        s'_inv := fun p hp => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
            hinv.s'_inv p hp
          obtain ⟨hin', hlk'⟩ := hpresHsig _ h11
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hin', hlk'.trans h12⟩
        hagg_nodup := hinv.hagg_nodup
        hagg_taggs := hinv.hagg_taggs
        tagg_nodup_all := hinv.tagg_nodup_all
        tagg_eval := hinv.tagg_eval
        hnon_nodup := hinv.hnon_nodup
        hnon_tnons := hinv.hnon_tnons
        hsig_nodup_all := List.nodup_cons.mpr ⟨hnotMem, hinv.hsig_nodup_all⟩
        hsig_tsigs := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hpOld
          · exact ⟨tsNew, List.mem_cons_self, rfl, rfl⟩
          · obtain ⟨ts, hts, h1, h2⟩ := hinv.hsig_tsigs p hpOld
            exact ⟨ts, List.mem_cons_of_mem _ hts, h1, h2⟩
        tsig_eval := fun ts hts => by
          rcases List.mem_cons.mp hts with rfl | htsOld
          · exact ⟨⟨m, rfl⟩, hR0, hQ0, hrLen, hrEval,
              inTbl_cons_self st.hsig dom u',
              lookupTbl_cons_self st.hsig dom u'⟩
          · obtain ⟨hd, hr0, hq0, hrl, hre, hinOld, hlkOld⟩ := hinv.tsig_eval ts htsOld
            obtain ⟨hin', hlk'⟩ := hpresHsig _ hinOld
            exact ⟨hd, hr0, hq0, hrl, hre, hin', hlk'.trans hlkOld⟩
        guard_inv := fun hb => by
          dsimp only at hb ⊢
          simp only [Bool.or_eq_false_iff] at hb
          exact Guards.guardInv_step_tsig C (hinv.guard_inv hb.1) hnotMem hrLen hb.2 }

/-- `redOracleHsigProb` preserves `RedInv` and `st.reps`. -/
theorem redOracleHsigProb_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    {R : E} {repR : AlgRep (ZMod n)} {Q : E} {m : M} {e : ZMod n}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hrLen : repR.betas.length = 2 * qS + 1)
    (hrEval : repR.eval C (xs.map C.mulG) = R)
    (hmem : (e, st') ∈ support
      ((redOracleHsigProb C qS (((xs.map C.mulG)[0]?).getD 0) R repR Q m).run st)) :
    RedInv C qS xs budget st' aomdlSt ∧ st'.reps = st.reps := by
  unfold redOracleHsigProb at hmem
  by_cases hRQ : (R = 0 || Q = 0) = true
  · simp only [hRQ, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    exact ⟨hmem.2 ▸ hinv, hmem.2 ▸ rfl⟩
  · simp only [hRQ, Bool.false_eq_true, ↓reduceIte] at hmem
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hRQ
    obtain ⟨hinv', _, _, _, _, _, hreps, _⟩ :=
      redQueryHsigProb_spec C hinv hRQ.1 hRQ.2 hrLen hrEval hmem
    exact ⟨hinv', hreps⟩

/-- `redOracleSignProb` (when `0 < budget`) preserves `RedInv` with budget `budget - 1`
and updates `representedBasis` to `extend ... reply.groups`. -/
theorem redOracleSignProb_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    {sid : ℕ} {reply : Message Bool (AGM.Group n E)}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hbud : 0 < budget)
    (hmem : (reply, st') ∈ support
      ((redOracleSignProb qS (xs.map C.mulG) sid).run st)) :
    RedInv C qS xs (budget - 1) st' aomdlSt ∧
      AGM.representedBasis C (xs.map C.mulG) st'.reps =
        extend (AGM.representedBasis C (xs.map C.mulG) st.reps) reply.groups := by
  have hjlt : st.nextSlot < qS := by have := hinv.budget_le; omega
  unfold redOracleSignProb at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases hused : sid ∈ st.usedSids
  · simp only [hused, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨rfl, hst'⟩ := hmem
    subst hst'
    refine ⟨{ hinv with budget_le := by have := hinv.budget_le; omega }, ?_⟩
    funext u; simp [extend]
  · simp only [hused, ↓reduceIte, hjlt, StateT.run_bind, StateT.run_set,
      pure_bind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨rfl, hst'⟩ := hmem
    subst hst'
    set j := st.nextSlot
    set len := 2 * qS + 1
    set Xs := xs.map C.mulG
    have hlenEq : len = xs.length := hinv.xs_len.symm
    have hsidNotS : sid ∉ st.S.map Prod.fst := by
      intro hm
      rw [List.mem_map] at hm
      obtain ⟨p, hp, rfl⟩ := hm
      exact hused (hinv.s_inv p hp).1
    have hsidNotS' : sid ∉ st.S'.map Prod.fst := by
      intro hm
      rw [List.mem_map] at hm
      obtain ⟨p, hp, rfl⟩ := hm
      exact hused (hinv.s'_inv p hp).1
    have hjNotSlots : j ∉ st.S.map (·.2.slot) ++ st.S'.map (·.2.slot) := by
      intro hm
      rcases List.mem_append.mp hm with hmS | hmS'
      · rw [List.mem_map] at hmS
        obtain ⟨p, hp, heq⟩ := hmS
        have hlt := (hinv.s_inv p hp).2.2.1
        omega
      · rw [List.mem_map] at hmS'
        obtain ⟨p, hp, heq⟩ := hmS'
        have hlt := (hinv.s'_inv p hp).2.1
        omega
    refine ⟨?_, ?_⟩
    · refine
        { xs_len := hinv.xs_len
          aomdl_xs := hinv.aomdl_xs
          aomdl_aborted := hinv.aomdl_aborted
          aomdl_reps := hinv.aomdl_reps
          reps_len := fun r hr => by
            rcases List.mem_append.mp hr with hrOld | hrNew
            · exact hinv.reps_len r hrOld
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hrNew
              rcases hrNew with rfl | rfl <;> simp [len]
          slots_len := hinv.slots_len
          budget_le := by dsimp only [j]; have := hinv.budget_le; omega
          aomdl_count := hinv.aomdl_count
          slots_dlog := hinv.slots_dlog
          slots_future := fun k hk => by
            dsimp only [j] at hk
            exact hinv.slots_future k (by omega)
          s_nodup := List.nodup_cons.mpr ⟨hsidNotS, hinv.s_nodup⟩
          s'_nodup := hinv.s'_nodup
          slot_nodup := by
            rw [List.map_cons, List.cons_append]
            exact List.nodup_cons.mpr ⟨hjNotSlots, hinv.slot_nodup⟩
          s_inv := fun p hp => by
            rcases List.mem_cons.mp hp with rfl | hpOld
            · exact ⟨List.mem_cons_self, hsidNotS', Nat.lt_succ_self j,
                hinv.slots_future j le_rfl, rfl, rfl⟩
            · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv.s_inv p hpOld
              exact ⟨List.mem_cons_of_mem _ h1, h2, Nat.lt_succ_of_lt h3, h4, h5, h6⟩
          s'_inv := fun p hp => by
            obtain ⟨h1, h2, rest⟩ := hinv.s'_inv p hp
            exact ⟨List.mem_cons_of_mem _ h1, Nat.lt_succ_of_lt h2, rest⟩
          hagg_nodup := hinv.hagg_nodup
          hagg_taggs := hinv.hagg_taggs
          tagg_nodup_all := hinv.tagg_nodup_all
          tagg_eval := hinv.tagg_eval
          hnon_nodup := hinv.hnon_nodup
          hnon_tnons := hinv.hnon_tnons
          hsig_nodup_all := hinv.hsig_nodup_all
          hsig_tsigs := hinv.hsig_tsigs
          tsig_eval := hinv.tsig_eval
          guard_inv := hinv.guard_inv }
    · funext u
      cases u
      simp only [AGM.representedBasis, extend, List.map_append, List.map_cons, List.map_nil]
      congr 2
      · ext
        have h1 : 1 + 2 * j < xs.length := by have := hinv.xs_len; omega
        have hd : (AlgRep.unit len (1 + 2 * j)).dlog xs = xs[1 + 2 * j] := by
          rw [hlenEq, AlgRep.dlog_unit]
          simp [h1]
        simp [AGM.evalElem_val, AlgRep.eval_eq_mulG_dlog, hd, Xs, h1]
      · congr 1
        ext
        have h2 : 2 + 2 * j < xs.length := by have := hinv.xs_len; omega
        have hd : (AlgRep.unit len (2 + 2 * j)).dlog xs = xs[2 + 2 * j] := by
          rw [hlenEq, AlgRep.dlog_unit]
          simp [h2]
        simp [AGM.evalElem_val, AlgRep.eval_eq_mulG_dlog, hd, Xs, h2]

omit [DecidableEq E] [DecidableEq X] [DecidableEq M] in
/-- Evaluation of `signPrimeRepSum1` and `signPrimeRepSum2` on a valid `Sign'` query. -/
theorem signPrimeRepSum_eval {qS slot numKeys honestIdx : ℕ}
    {xs : List (ZMod n)} {reps : List (AlgRep (ZMod n))}
    (L : List E) {honest : PubSigner E}
    {q : Explained (ZMod n) (Request M) (AGM.Group n E)}
    (hxs : xs.length = 2 * qS + 1)
    (hslot : slot < qS)
    (hreps : ∀ r ∈ reps, r.betas.length = 2 * qS + 1)
    (hq : q.Valid (AGM.representedBasis C (xs.map C.mulG) reps))
    (hR1 : honest.R₁ = ((xs.map C.mulG)[1 + 2 * slot]?).getD 0)
    (hR2 : honest.R₂ = ((xs.map C.mulG)[2 + 2 * slot]?).getD 0) :
    (signPrimeRepSum1 qS slot numKeys honestIdx reps q).eval C (xs.map C.mulG) =
        ((decodeSignPrimePubs numKeys honestIdx L honest (q.value.groups ())).map (·.R₁)).sum ∧
      (signPrimeRepSum2 qS slot numKeys honestIdx reps q).eval C (xs.map C.mulG) =
        ((decodeSignPrimePubs numKeys honestIdx L honest (q.value.groups ())).map (·.R₂)).sum := by
  have hrs1 : ∀ r ∈ ((List.range numKeys).map fun k =>
      if k = honestIdx then AlgRep.unit xs.length (1 + 2 * slot)
      else AGM.flattenAt xs.length reps q (numKeys + 2 * k)),
      r.betas.length = xs.length := by
    intro r hr
    rw [List.mem_map] at hr
    obtain ⟨k, _, rfl⟩ := hr
    split_ifs <;> simp
  have hrs2 : ∀ r ∈ ((List.range numKeys).map fun k =>
      if k = honestIdx then AlgRep.unit xs.length (2 + 2 * slot)
      else AGM.flattenAt xs.length reps q (numKeys + 2 * k + 1)),
      r.betas.length = xs.length := by
    intro r hr
    rw [List.mem_map] at hr
    obtain ⟨k, _, rfl⟩ := hr
    split_ifs <;> simp
  have hreps' : ∀ r ∈ reps, r.betas.length = xs.length := by
    rw [hxs]; exact hreps
  refine ⟨?_, ?_⟩
  · unfold signPrimeRepSum1 decodeSignPrimePubs
    rw [← hxs, AGM.eval_sumReps C xs _ hrs1, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    by_cases hk : k = honestIdx
    · have h1 : 1 + 2 * slot < xs.length := by omega
      simp [hk, hR1, AlgRep.eval_eq_mulG_dlog, AlgRep.dlog_unit, h1]
    · simp [hk, AGM.eval_flattenAt C xs reps hreps' q hq (numKeys + 2 * k)]
  · unfold signPrimeRepSum2 decodeSignPrimePubs
    rw [← hxs, AGM.eval_sumReps C xs _ hrs2, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    by_cases hk : k = honestIdx
    · have h2 : 2 + 2 * slot < xs.length := by omega
      simp [hk, hR2, AlgRep.eval_eq_mulG_dlog, AlgRep.dlog_unit, h2]
    · simp [hk, AGM.eval_flattenAt C xs reps hreps' q hq (numKeys + 2 * k + 1)]

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
theorem nodup_move_slot {α β : Type} (f : α → ℕ) (g : β → ℕ) :
    ∀ (S : List (ℕ × α)) (R : List (ℕ × β)) (sid : ℕ) (x : α) (y : β),
      (S.map Prod.fst).Nodup →
      (S.map (f ∘ Prod.snd) ++ R.map (g ∘ Prod.snd)).Nodup →
      (sid, x) ∈ S →
      f x = g y →
      ((S.filter (fun p => decide (p.1 ≠ sid))).map (f ∘ Prod.snd) ++
        ((sid, y) :: R).map (g ∘ Prod.snd)).Nodup
  | [], _, _, _, _, _, _, hmem, _ => by cases hmem
  | p :: S, R, sid, x, y, hndFst, hndSlot, hmem, hfg => by
    rw [List.map_cons, List.nodup_cons] at hndFst
    rw [List.map_cons, List.cons_append, List.nodup_cons] at hndSlot
    rcases List.mem_cons.mp hmem with rfl | hmemS
    · have hfilt : S.filter (fun q => decide (q.1 ≠ sid)) = S := by
        rw [List.filter_eq_self]
        intro q hq
        rw [decide_eq_true_eq]
        intro heq
        exact hndFst.1 (List.mem_map.mpr ⟨q, hq, heq⟩)
      have hhead : ((sid, x) :: S).filter (fun q => decide (q.1 ≠ sid)) = S := by
        rw [List.filter_cons]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hfilt
      rw [hhead, List.map_cons, Function.comp_apply, ← hfg]
      rw [List.nodup_append] at hndSlot ⊢
      obtain ⟨hndS, hndR, hdisj⟩ := hndSlot.2
      refine ⟨hndS, List.nodup_cons.mpr ⟨?_, hndR⟩, ?_⟩
      · intro hmR
        exact hndSlot.1 (List.mem_append_right _ hmR)
      · intro a haS b hbR
        rcases List.mem_cons.mp hbR with rfl | hbOld
        · intro hab
          have : (f ∘ Prod.snd) (sid, x) ∈ S.map (f ∘ Prod.snd) ++ R.map (g ∘ Prod.snd) := by
            change f x ∈ _
            rw [← hab]
            exact List.mem_append_left _ haS
          exact hndSlot.1 this
        · exact hdisj a haS b hbOld
    · have hpNe : p.1 ≠ sid := by
        intro heq
        exact hndFst.1 (heq ▸ List.mem_map.mpr ⟨(sid, x), hmemS, rfl⟩)
      have hhead : (p :: S).filter (fun q => decide (q.1 ≠ sid)) =
          p :: S.filter (fun q => decide (q.1 ≠ sid)) := by
        simp [hpNe]
      rw [hhead, List.map_cons, List.cons_append]
      refine List.nodup_cons.mpr ⟨?_, nodup_move_slot f g S R sid x y hndFst.2 hndSlot.2 hmemS hfg⟩
      intro hm
      apply hndSlot.1
      rcases List.mem_append.mp hm with hmF | hmR
      · rw [List.mem_map] at hmF
        obtain ⟨q, hq, hqEq⟩ := hmF
        exact List.mem_append_left _
          (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hqEq⟩)
      · rw [List.map_cons] at hmR
        rcases List.mem_cons.mp hmR with hEqY | hmROld
        · simp only [Function.comp_apply, ← hfg] at hEqY
          exact List.mem_append_left _
            (List.mem_map.mpr ⟨(sid, x), hmemS, hEqY.symm⟩)
        · exact List.mem_append_right _ hmROld

theorem guardInv_cons_signed {qS : ℕ} {pk1 : E}
    {taggs : List (Guards.TaggEntry n E X M)}
    {tnons : List (Guards.TnonEntry n E M)}
    {tsigs : List (Guards.TsigEntry n E X M)}
    {hsig : List (HsigDom X M × ZMod n)}
    {linForms : List (Guards.LinForm (HsigDom X M) n)}
    {slots : List (Option (SessionEq n))}
    {signed : List (List E × M)} {pair : List E × M}
    (hinv : Guards.GuardInv C qS pk1 taggs tnons tsigs hsig linForms slots signed) :
    Guards.GuardInv C qS pk1 taggs tnons tsigs hsig linForms slots (pair :: signed) :=
  { hinv with
    slots_ok := fun j hj eq hs => by
      obtain ⟨tg, htg, tn, htn, hmem, rest⟩ := hinv.slots_ok j hj eq hs
      exact ⟨tg, htg, tn, htn, List.mem_cons_of_mem _ hmem, rest⟩ }

end Inv

end Taproot.MuSig2EUF.Reduction
