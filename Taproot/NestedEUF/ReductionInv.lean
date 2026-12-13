import Taproot.NestedEUF.ReductionDefs

open OracleComp OracleSpec GroupModel.Interaction

/-!
# Nested reduction trace invariant (`RedInv`)

Nested analogue of `Taproot.MuSig2EUF.ReductionInv`. Step preservation of oracle
handlers and `redHandler_spec` land in later commits.
-/

namespace Taproot.NestedEUF.Reduction

open Curve BIP340 DLC MuSig2 MuSig2Security
open AOMDL (AlgRep InteractiveState)
open Taproot.MuSig2EUF (HaggDom HnonDom HsigDom aggCoefOf)
open Taproot.MuSig2EUF.Extraction (SessionEq)
open Taproot.MuSig2EUF.Guards
  (inTbl lookupTbl lookupTbl_cons_eq lookupTbl_cons_ne)
open Taproot.NestedEUF (HnonIntDom)
open Taproot.NestedEUF.Guards

section Inv

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

/-- Combined trace invariant of the nested AOMDL reduction across `(st, aomdlSt)`
with remaining Round-1 `Sign` budget `budget`. -/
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
      -- Honest key sits at the deepest level (getLast). Root head is the top key list.
      ((xs.map C.mulG)[0]?).getD 0 ∈ (p.2.tree.getLast?.getD []) ∧
      (∃ tgs, NestedTaggs (((xs.map C.mulG)[0]?).getD 0) st.taggs p.2.tree tgs) ∧
      p.2.ctx.Q ≠ 0 ∧ p.2.ctx.gacc = 1 ∧ p.2.ctx.tacc = 0 ∧
      (p.2.tree, p.2.m) ∈ st.Q ∧
      ⟨p.2.bCheck⟩ ∈ st.tprods ∧
      (∃ tg ∈ st.taggs, tg.L = (p.2.tree.head?.getD []) ∧ tg.Q = p.2.ctx.Q) ∧
      -- Root `Tnon` matches session `R` and `bCheck` is `tn.b` times the product of
      -- intermediate `TnonInt` hashes along the signing tree.
      (∃ tn ∈ st.tnons, C.x tn.Q = C.x p.2.ctx.Q ∧ tn.m = p.2.m ∧
        tn.effR C = p.2.R ∧
        (∃ tis : List (TnonIntEntry n E),
          tis.length = p.2.tree.length - 1 ∧
          (∀ ti ∈ tis, ti ∈ st.tnonInts) ∧
          p.2.bCheck = tn.b * (tis.map (·.b)).prod ∧
          (∃ tgs, NestedTaggs (((xs.map C.mulG)[0]?).getD 0) st.taggs p.2.tree tgs ∧
            ∀ d < tis.length, ∃ ti tg',
              tis[d]? = some ti ∧ tgs[d + 1]? = some tg' ∧ tg'.Q ≠ 0 ∧ C.x ti.Q = C.x tg'.Q))) ∧
      inTbl st.hsig (C.x p.2.R, C.x p.2.ctx.Q, p.2.m) = true ∧
      lookupTbl st.hsig (C.x p.2.R, C.x p.2.ctx.Q, p.2.m) = p.2.c
  hagg_nodup : (st.hagg.map Prod.fst).Nodup
  hagg_taggs : ∀ p ∈ st.hagg, p.1.1.length < n → p.1.1 ∈ st.taggs.map (·.L)
  tagg_nodup_all : (st.taggs.map (·.L)).Nodup
  tagg_eval : ∀ tg ∈ st.taggs,
    tg.L.length < n ∧
      (∀ P' ∈ tg.L, inTbl st.hagg (tg.L, P') = true) ∧
      tg.coefs = tg.L.map (aggCoefOf st.hagg tg.L) ∧
      tg.Q = (tg.L.map fun P => (aggCoefOf st.hagg tg.L P).val • P).sum ∧
      tg.repQ.betas.length = 2 * qS + 1 ∧
      tg.repQ.eval C (xs.map C.mulG) = tg.Q ∧
      (((xs.map C.mulG)[0]?).getD 0 ∈ tg.L →
        tg.aHonest (((xs.map C.mulG)[0]?).getD 0) =
          aggCoefOf st.hagg tg.L (((xs.map C.mulG)[0]?).getD 0))
  hnonInt_nodup : (st.hnonInt.map Prod.fst).Nodup
  hnonInt_tnonInts : ∀ p ∈ st.hnonInt, ∃ ti ∈ st.tnonInts,
    p.1 = (ti.R1, ti.R2, C.x ti.Q) ∧ p.2 = ti.b
  hnon_nodup : (st.hnon.map Prod.fst).Nodup
  hnon_tnons : ∀ p ∈ st.hnon, ∃ tn ∈ st.tnons,
    p.1 = (tn.R1, tn.R2, C.x tn.Q, tn.m) ∧ p.2 = tn.b
  hsig_nodup_all : (st.hsig.map Prod.fst).Nodup
  hsig_tsigs : ∀ p ∈ st.hsig, ∃ ts ∈ st.tsigs, ts.dom = p.1 ∧ ts.e = p.2
  tsig_eval : ∀ ts ∈ st.tsigs,
    (∃ m, ts.dom = (C.x ts.R, C.x ts.Q, m)) ∧ ts.R ≠ 0 ∧ ts.Q ≠ 0 ∧
      ts.repR.betas.length = 2 * qS + 1 ∧
      ts.repR.eval C (xs.map C.mulG) = ts.R ∧
      inTbl st.hsig ts.dom = true ∧
      lookupTbl st.hsig ts.dom = ts.e
  guard_inv : st.bad = false →
    GuardInv C qS (((xs.map C.mulG)[0]?).getD 0)
      st.taggs st.tnonInts st.tnons st.tsigs st.hsig st.linForms st.tprods st.slots st.Q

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
  hnonInt_nodup := List.nodup_nil
  hnonInt_tnonInts := by intro _ h; cases h
  hnon_nodup := List.nodup_nil
  hnon_tnons := by intro _ h; cases h
  hsig_nodup_all := List.nodup_nil
  hsig_tsigs := by intro _ h; cases h
  tsig_eval := by intro _ h; cases h
  guard_inv := fun _ => guardInv_empty C qS _

omit [AddCommGroup E] [DecidableEq X] [DecidableEq M] in
theorem aggCoefOf_eq_lookupTbl (hagg : List (HaggDom E × ZMod n))
    (L : List E) (P : E) :
    aggCoefOf hagg L P = lookupTbl hagg (L, P) := by
  unfold aggCoefOf lookupTbl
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
    inTbl ((d, v) :: tbl) d = true := by
  simp

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
theorem inTbl_cons_of_mem {D : Type} [DecidableEq D]
    (tbl : List (D × ZMod n)) (d d' : D) (v : ZMod n) (h : inTbl tbl d = true) :
    inTbl ((d', v) :: tbl) d = true := by
  simp [h]

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
theorem inTbl_eq_true_iff {D : Type} [DecidableEq D]
    (tbl : List (D × ZMod n)) (d : D) :
    inTbl tbl d = true ↔ d ∈ tbl.map Prod.fst := by
  unfold inTbl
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
    lookupTbl ((d, v) :: tbl) d = v :=
  lookupTbl_cons_eq d v tbl

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
theorem lookupTbl_cons_ne' {D : Type} [DecidableEq D]
    (tbl : List (D × ZMod n)) {d d' : D} (v : ZMod n) (hne : d ≠ d') :
    lookupTbl ((d', v) :: tbl) d = lookupTbl tbl d :=
  lookupTbl_cons_ne v tbl (Ne.symm hne)

/-- Field bundle preserved by pure `hagg`-only updates. -/
structure HaggFramePres (st st' : RedState n E X M) : Prop where
  reps : st'.reps = st.reps
  nextSlot : st'.nextSlot = st.nextSlot
  S : st'.S = st.S
  S' : st'.S' = st.S'
  usedSids : st'.usedSids = st.usedSids
  Q : st'.Q = st.Q
  hnonInt : st'.hnonInt = st.hnonInt
  hnon : st'.hnon = st.hnon
  hsig : st'.hsig = st.hsig
  taggs : st'.taggs = st.taggs
  tnonInts : st'.tnonInts = st.tnonInts
  tnons : st'.tnons = st.tnons
  tsigs : st'.tsigs = st.tsigs
  linForms : st'.linForms = st.linForms
  tprods : st'.tprods = st.tprods
  slots : st'.slots = st.slots
  bad : st'.bad = st.bad

omit [AddCommGroup E] [DecidableEq X] [DecidableEq M] in
theorem redQueryHagg_spec (dom : HaggDom E)
    (st st' : RedState n E X M) (v : ZMod n)
    (hnd : (st.hagg.map Prod.fst).Nodup)
    (hmem : (v, st') ∈ support ((redQueryHagg (n := n) (X := X) (M := M) dom).run st)) :
    (st'.hagg.map Prod.fst).Nodup ∧
      inTbl st'.hagg dom = true ∧
      lookupTbl st'.hagg dom = v ∧
      (∀ d, inTbl st.hagg d = true →
        inTbl st'.hagg d = true ∧
          lookupTbl st'.hagg d = lookupTbl st.hagg d) ∧
      (∀ p ∈ st'.hagg, p ∈ st.hagg ∨ p.1 = dom) ∧
      HaggFramePres st st' := by
  unfold redQueryHagg at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.hagg.find? (fun p => decide (p.1 = dom)) with
  | some pv =>
    rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨hveq, hst'⟩ := hmem
    rw [hveq, hst']
    have hin : inTbl st.hagg dom = true := by
      unfold inTbl; rw [hfind]; rfl
    have hlook : lookupTbl st.hagg dom = pv.2 := by
      unfold lookupTbl; rw [hfind]
    exact ⟨hnd, hin, hlook, fun _ h => ⟨h, rfl⟩, fun _ hp => Or.inl hp,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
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
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · intro d hd
      have hne : d ≠ dom := by
        intro heq
        subst heq
        exact hnotMem ((inTbl_eq_true_iff st.hagg d).mp hd)
      exact ⟨inTbl_cons_of_mem st.hagg d dom u' hd, lookupTbl_cons_ne' st.hagg u' hne⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpOld
      · exact Or.inr rfl
      · exact Or.inl hpOld

omit [AddCommGroup E] [DecidableEq X] [DecidableEq M] in
theorem mapM_redQueryHagg_spec (L : List E) :
    ∀ (Ps : List E) (st st' : RedState n E X M) (coefs : List (ZMod n)),
      (st.hagg.map Prod.fst).Nodup →
      (coefs, st') ∈ support
        ((Ps.mapM fun P' => redQueryHagg (n := n) (X := X) (M := M) (L, P')).run st) →
      (st'.hagg.map Prod.fst).Nodup ∧
        (∀ P' ∈ Ps, inTbl st'.hagg (L, P') = true) ∧
        coefs = Ps.map (aggCoefOf st'.hagg L) ∧
        (∀ d, inTbl st.hagg d = true →
          inTbl st'.hagg d = true ∧
            lookupTbl st'.hagg d = lookupTbl st.hagg d) ∧
        (∀ p ∈ st'.hagg, p ∈ st.hagg ∨ p.1.1 = L) ∧
        ((∀ P' ∈ Ps, inTbl st.hagg (L, P') = true) → st' = st) ∧
        HaggFramePres st st'
  | [], st, st', coefs, hnd, hmem => by
    simp only [List.mapM_nil, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨rfl, hst'⟩ := hmem
    subst hst'
    refine ⟨hnd, ?_, rfl, fun _ h => ⟨h, rfl⟩,
      fun _ hp => Or.inl hp, fun _ => rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    intro _ h; cases h
  | P :: Ps, st, st', coefs, hnd, hmem => by
    rw [List.mapM_cons, StateT.run_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨v, stMid⟩, h1, h2m⟩ := hmem
    rw [bind_pure_comp, StateT.run_map, support_map] at h2m
    obtain ⟨⟨vs, stEnd⟩, h2, hEqEnd⟩ := h2m
    simp only [Prod.mk.injEq] at hEqEnd
    obtain ⟨hcoefs, hst'⟩ := hEqEnd
    subst hcoefs hst'
    have hs1 := redQueryHagg_spec (L, P) st stMid v hnd h1
    obtain ⟨hndMid, hinMid, hlookMid, hpresMid, hmemMid, hframeMid⟩ := hs1
    have hs2 := mapM_redQueryHagg_spec L Ps stMid stEnd vs hndMid h2
    obtain ⟨hndEnd, hinPs, hvsEq, hpresEnd, hmemEnd, hhitPs, hframeEnd⟩ := hs2
    have hinPEnd : inTbl stEnd.hagg (L, P) = true := (hpresEnd _ hinMid).1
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
        unfold redQueryHagg at h1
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
    · exact ⟨hframeEnd.reps.trans hframeMid.reps,
        hframeEnd.nextSlot.trans hframeMid.nextSlot,
        hframeEnd.S.trans hframeMid.S,
        hframeEnd.S'.trans hframeMid.S',
        hframeEnd.usedSids.trans hframeMid.usedSids,
        hframeEnd.Q.trans hframeMid.Q,
        hframeEnd.hnonInt.trans hframeMid.hnonInt,
        hframeEnd.hnon.trans hframeMid.hnon,
        hframeEnd.hsig.trans hframeMid.hsig,
        hframeEnd.taggs.trans hframeMid.taggs,
        hframeEnd.tnonInts.trans hframeMid.tnonInts,
        hframeEnd.tnons.trans hframeMid.tnons,
        hframeEnd.tsigs.trans hframeMid.tsigs,
        hframeEnd.linForms.trans hframeMid.linForms,
        hframeEnd.tprods.trans hframeMid.tprods,
        hframeEnd.slots.trans hframeMid.slots,
        hframeEnd.bad.trans hframeMid.bad⟩

omit [Fact n.Prime] [DecidableEq X] [DecidableEq M] in
theorem canonKeyRep_betas_length (len : ℕ) (pk1 : E)
    (taggs : List (TaggEntry n E)) (L : List E)
    (rL : List (AlgRep (ZMod n))) (k : ℕ)
    (hrLen : ((rL[k]?).getD (AlgRep.zero len)).betas.length = len)
    (htagLen : ∀ tg ∈ taggs, tg.repQ.betas.length = len) :
    (canonKeyRep len pk1 taggs L rL k).betas.length = len := by
  unfold canonKeyRep
  by_cases hpk : (L[k]?).getD 0 = pk1
  · simp [hpk]
  · simp only [hpk, ↓reduceIte]
    cases htg : taggs.find? (fun tg => decide (tg.Q ≠ 0 ∧ tg.Q = (L[k]?).getD 0)) with
    | none => exact hrLen
    | some tg =>
      exact htagLen tg (List.mem_of_find?_eq_some htg)

omit [DecidableEq X] [DecidableEq M] in
theorem canonKeyRep_eval (C : Curve n E X) (xs : List (ZMod n)) (pk1 : E)
    (taggs : List (TaggEntry n E)) (L : List E)
    (rL : List (AlgRep (ZMod n))) (k : ℕ)
    (hx0 : C.mulG ((xs[0]?).getD 0) = pk1)
    (hrLen : ((rL[k]?).getD (AlgRep.zero xs.length)).betas.length = xs.length)
    (hrEval : ((rL[k]?).getD (AlgRep.zero xs.length)).eval C (xs.map C.mulG) =
      (L[k]?).getD 0)
    (htagLen : ∀ tg ∈ taggs, tg.repQ.betas.length = xs.length)
    (htagEval : ∀ tg ∈ taggs, tg.repQ.eval C (xs.map C.mulG) = tg.Q) :
    (canonKeyRep xs.length pk1 taggs L rL k).eval C (xs.map C.mulG) =
      (L[k]?).getD 0 := by
  unfold canonKeyRep
  by_cases hpk : (L[k]?).getD 0 = pk1
  · simp only [hpk, ↓reduceIte, AlgRep.eval_eq_mulG_dlog, AlgRep.dlog_unit, hx0]
  · simp only [hpk, ↓reduceIte]
    cases htg : taggs.find? (fun tg => decide (tg.Q ≠ 0 ∧ tg.Q = (L[k]?).getD 0)) with
    | none => exact hrEval
    | some tg =>
      have hmem := List.mem_of_find?_eq_some htg
      have hdec := of_decide_eq_true (List.find?_some
        (p := fun tg : TaggEntry n E => decide (tg.Q ≠ 0 ∧ tg.Q = (L[k]?).getD 0)) htg)
      rw [htagEval tg hmem, hdec.2]

omit [AddCommGroup E] [DecidableEq X] [DecidableEq M] in
theorem aHonest_eq_aggCoefOf (tg : TaggEntry n E)
    (hagg : List (HaggDom E × ZMod n)) (pk1 : E)
    (hcoefs : tg.coefs = tg.L.map (aggCoefOf hagg tg.L))
    (hmem : pk1 ∈ tg.L) :
    tg.aHonest pk1 = aggCoefOf hagg tg.L pk1 := by
  unfold TaggEntry.aHonest
  have hex : ∃ x ∈ tg.L, decide (x = pk1) = true :=
    ⟨pk1, hmem, decide_eq_true rfl⟩
  have hsome := List.findIdx?_eq_some_of_exists (p := fun P => decide (P = pk1)) hex
  simp only [hsome]
  set i := tg.L.findIdx (fun P => decide (P = pk1))
  have hi : i < tg.L.length := List.findIdx_lt_length_of_exists hex
  have hLEq : tg.L[i] = pk1 :=
    of_decide_eq_true (List.findIdx?_eq_some_iff_getElem.mp hsome).2.1
  have hiC : i < (tg.L.map (aggCoefOf hagg tg.L)).length := by
    simpa [List.length_map] using hi
  rw [hcoefs, List.getElem?_eq_getElem hiC, Option.getD_some, List.getElem_map, hLEq]

omit [Fact n.Prime] [DecidableEq X] [DecidableEq M] in
@[simp] theorem linComb_canonKeyRep_betas_length (len : ℕ) (pk1 : E)
    (taggs : List (TaggEntry n E)) (L : List E)
    (rL : List (AlgRep (ZMod n))) (coefs : List (ZMod n)) :
    (AGM.linComb len coefs
      ((List.range L.length).map (canonKeyRep len pk1 taggs L rL))).betas.length = len :=
  AGM.linComb_betas_length _ _ _

omit [DecidableEq X] [DecidableEq M] in
theorem linComb_canonKeyRep_eval (xs : List (ZMod n)) (pk1 : E)
    (taggs : List (TaggEntry n E)) (L : List E)
    (rL : List (AlgRep (ZMod n))) (coefs : List (ZMod n))
    (hx0 : C.mulG ((xs[0]?).getD 0) = pk1)
    (hrLen : ∀ k < L.length,
      ((rL[k]?).getD (AlgRep.zero xs.length)).betas.length = xs.length)
    (hrEval : ∀ k < L.length,
      ((rL[k]?).getD (AlgRep.zero xs.length)).eval C (xs.map C.mulG) =
        (L[k]?).getD 0)
    (htagLen : ∀ tg ∈ taggs, tg.repQ.betas.length = xs.length)
    (htagEval : ∀ tg ∈ taggs, tg.repQ.eval C (xs.map C.mulG) = tg.Q) :
    (AGM.linComb xs.length coefs
      ((List.range L.length).map (canonKeyRep xs.length pk1 taggs L rL))).eval
        C (xs.map C.mulG) =
      (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L coefs).sum := by
  refine AGM.eval_linComb C xs coefs _ L ?_ (by simp) ?_
  · intro r hr
    rw [List.mem_map] at hr
    obtain ⟨k, hk, rfl⟩ := hr
    exact canonKeyRep_betas_length xs.length pk1 taggs L rL k
      (hrLen k (List.mem_range.mp hk)) htagLen
  · intro k hk
    rw [List.getElem_map, List.getElem_range]
    have he := canonKeyRep_eval C xs pk1 taggs L rL k hx0
      (hrLen k hk) (hrEval k hk) htagLen htagEval
    simpa [List.getElem?_eq_getElem hk] using he

/-- `ensureKeyList` preserves `RedInv`, leaves `reps`/`nextSlot`/`S`/`S'`/`usedSids`/`Q`/
`slots` unchanged, and ensures a matching `TaggEntry` in `st'.taggs`. -/
theorem ensureKeyList_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    {L : List E} {rL : List (AlgRep (ZMod n))} {Qpt : E}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hLlt : L.length < n)
    (hrLen : ∀ k < L.length,
      ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).betas.length = 2 * qS + 1)
    (hrEval : ∀ k < L.length,
      ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C (xs.map C.mulG) = (L[k]?).getD 0)
    (hmem : (Qpt, st') ∈ support
      ((ensureKeyList C qS (((xs.map C.mulG)[0]?).getD 0) L rL).run st)) :
    RedInv C qS xs budget st' aomdlSt ∧
      (∃ tg ∈ st'.taggs, tg.L = L ∧ tg.Q = Qpt) ∧
      (∀ tg ∈ st.taggs, tg ∈ st'.taggs) ∧
      (∀ tn ∈ st.tnons, tn ∈ st'.tnons) ∧
      (∀ d, inTbl st.hsig d = true →
        inTbl st'.hsig d = true ∧
          lookupTbl st'.hsig d = lookupTbl st.hsig d) ∧
      st'.reps = st.reps ∧ st'.nextSlot = st.nextSlot ∧
      st'.S = st.S ∧ st'.S' = st.S' ∧ st'.usedSids = st.usedSids ∧
      st'.Q = st.Q ∧ st'.slots = st.slots := by
  set pk1 := ((xs.map C.mulG)[0]?).getD 0
  unfold ensureKeyList at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨coefs, st1⟩, hm1, hrest⟩ := hmem
  have hms := mapM_redQueryHagg_spec L L st st1 coefs hinv.hagg_nodup hm1
  obtain ⟨hnd1, hinL1, hcoefsEq, hpres1, hmem1, hhit1, hframe1⟩ := hms
  by_cases hfresh : L ∉ st.taggs.map (·.L)
  · simp only [decide_eq_true hfresh, ↓reduceIte, StateT.run_bind, StateT.run_get,
      StateT.run_set, pure_bind, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hrest
    obtain ⟨hQptEq, hst'⟩ := hrest
    subst hQptEq hst'
    set Qsum := (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L coefs).sum
    set keyReps := (List.range L.length).map
      (canonKeyRep (2 * qS + 1) pk1 st.taggs L rL)
    set repQ := AGM.linComb (2 * qS + 1) coefs keyReps
    set formB := buildLinForm C pk1 qS st.taggs st.tnonInts st.tnons repQ
    set bTagg := checkTagg C qS pk1 st.taggs st.tnonInts st.tnons st.tsigs st.hsig
      L Qsum repQ formB
    set tgNew := mkTaggEntry L Qsum coefs keyReps repQ
    have hx0 : C.mulG ((xs[0]?).getD 0) = pk1 := by
      have hpos : 0 < xs.length := by have := hinv.xs_len; omega
      simp [pk1, hpos]
    have hrepQEval : repQ.eval C (xs.map C.mulG) = Qsum := by
      have h := linComb_canonKeyRep_eval C xs pk1 st.taggs L rL coefs hx0
        (by rw [hinv.xs_len]; exact hrLen)
        (by rw [hinv.xs_len]; exact hrEval)
        (by
          intro tg htg
          obtain ⟨_, _, _, _, hlen, _⟩ := hinv.tagg_eval tg htg
          rw [hinv.xs_len]; exact hlen)
        (fun tg htg => by
          obtain ⟨_, _, _, _, _, hev, _⟩ := hinv.tagg_eval tg htg
          exact hev)
      rw [hinv.xs_len] at h
      exact h
    have hQsum : Qsum = (L.map fun P => (aggCoefOf st1.hagg L P).val • P).sum := by
      dsimp only [Qsum]
      rw [hcoefsEq, zipWith_aggCoef_eq_map]
    have hreps1 := hframe1.reps
    have hns1 := hframe1.nextSlot
    have hS1 := hframe1.S
    have hS'1 := hframe1.S'
    have hus1 := hframe1.usedSids
    have hQ1 := hframe1.Q
    have hhnonInt1 := hframe1.hnonInt
    have hhnon1 := hframe1.hnon
    have hhsig1 := hframe1.hsig
    have htnons1 := hframe1.tnons
    have htnonInts1 := hframe1.tnonInts
    have htsigs1 := hframe1.tsigs
    have htprods1 := hframe1.tprods
    have hslots1 := hframe1.slots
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
        hnonInt_nodup := hhnonInt1 ▸ hinv.hnonInt_nodup
        hnonInt_tnonInts := by dsimp only; rw [hhnonInt1, htnonInts1]; exact hinv.hnonInt_tnonInts
        hnon_nodup := hhnon1 ▸ hinv.hnon_nodup
        hnon_tnons := by dsimp only; rw [hhnon1, htnons1]; exact hinv.hnon_tnons
        hsig_nodup_all := hhsig1 ▸ hinv.hsig_nodup_all
        hsig_tsigs := by dsimp only; rw [hhsig1, htsigs1]; exact hinv.hsig_tsigs
        tsig_eval := by dsimp only; rw [htsigs1, hhsig1]; exact hinv.tsig_eval
        guard_inv := ?_ }
    · intro p hp
      dsimp only at hp ⊢
      rw [hS'1] at hp
      obtain ⟨h1, h2, h3, h4, ⟨tgs, hnested⟩, h5, h6, h7, h8, h9,
        ⟨tg, htg, htgL, htgQ⟩, h10, h11, h12⟩ := hinv.s'_inv p hp
      rw [hus1, hns1, hslots1, hQ1, htprods1, htnons1, hhsig1, htnonInts1]
      obtain ⟨tnW, htnW, c1, c2, c3, ⟨tis, htisLen, htisMem, htisProd, tgs', hnest', htisMatch⟩⟩ := h10
      exact ⟨h1, h2, h3, h4,
        ⟨tgs, hnested.mono (fun _ h => List.mem_cons_of_mem _ h)⟩, h5, h6, h7, h8, h9,
        ⟨tg, List.mem_cons_of_mem _ htg, htgL, htgQ⟩,
        ⟨tnW, htnW, c1, c2, c3,
          ⟨tis, htisLen, htisMem, htisProd,
            tgs', hnest'.mono (fun _ h => List.mem_cons_of_mem _ h), htisMatch⟩⟩,
        h11, h12⟩
    · intro p hp hlt
      dsimp only at hp ⊢
      rw [List.map_cons]
      rcases hmem1 p hp with hpOld | hpL
      · exact List.mem_cons_of_mem _ (hinv.hagg_taggs p hpOld hlt)
      · exact hpL ▸ List.mem_cons_self
    · intro tg htg
      dsimp only at htg ⊢
      rcases List.mem_cons.mp htg with rfl | htgOld
      · refine ⟨hLlt, hinL1, hcoefsEq, hQsum,
          linComb_canonKeyRep_betas_length _ _ _ _ _ _,
          hrepQEval, ?_⟩
        intro hpkIn
        exact aHonest_eq_aggCoefOf tgNew st1.hagg pk1
          (by change coefs = L.map (aggCoefOf st1.hagg L); exact hcoefsEq) hpkIn
      · obtain ⟨hl, hinOld, hcoefsOld, hQOld, hlenOld, hevOld, haOld⟩ :=
          hinv.tagg_eval tg htgOld
        refine ⟨hl, fun P' hP' => (hpres1 _ (hinOld P' hP')).1, ?_, ?_,
          hlenOld, hevOld, ?_⟩
        · rw [hcoefsOld]
          apply List.map_congr_left
          intro P' hP'
          have hlk := (hpres1 (tg.L, P') (hinOld P' hP')).2
          rw [aggCoefOf_eq_lookupTbl, aggCoefOf_eq_lookupTbl, hlk]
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
      simp only [Bool.or_eq_false_iff] at hbadFalse
      dsimp only [RedState.taggs, RedState.tnonInts, RedState.tnons, RedState.tsigs,
        RedState.hsig, RedState.linForms, RedState.tprods, RedState.slots, RedState.Q]
      rw [htnonInts1, htnons1, htsigs1, hhsig1, htprods1, hslots1, hQ1]
      exact guardInv_step_tagg C (hinv.guard_inv hbadFalse.1) hfresh
        (linComb_canonKeyRep_betas_length _ _ _ _ _ _) hbadFalse.2
  · have hmemL : L ∈ st.taggs.map (·.L) := by simpa using hfresh
    rw [List.mem_map] at hmemL
    obtain ⟨tg, htg, htgL⟩ := hmemL
    obtain ⟨_, hinTg, _, hQTg, _⟩ := hinv.tagg_eval tg htg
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

/-- `redQueryHagg (L, P)` preserves `RedInv` when
`L.length < n → L ∈ st.taggs.map (·.L)`. -/
theorem redQueryHagg_preserves_inv {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    {L : List E} {P : E} {v : ZMod n}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hLin : L.length < n → L ∈ st.taggs.map (·.L))
    (hmem : (v, st') ∈ support ((redQueryHagg (n := n) (X := X) (M := M) (L, P)).run st)) :
    RedInv C qS xs budget st' aomdlSt ∧ st'.reps = st.reps := by
  have hs := redQueryHagg_spec (L, P) st st' v hinv.hagg_nodup hmem
  obtain ⟨hnd, _, _, hpres, hmemH, hframe⟩ := hs
  refine ⟨?_, hframe.reps⟩
  refine
    { xs_len := hinv.xs_len
      aomdl_xs := hinv.aomdl_xs
      aomdl_aborted := hinv.aomdl_aborted
      aomdl_reps := hinv.aomdl_reps
      reps_len := hframe.reps ▸ hinv.reps_len
      slots_len := hframe.slots ▸ hinv.slots_len
      budget_le := hframe.nextSlot ▸ hinv.budget_le
      aomdl_count := hframe.slots ▸ hinv.aomdl_count
      slots_dlog := hframe.slots ▸ hinv.slots_dlog
      slots_future := by rw [hframe.nextSlot, hframe.slots]; exact hinv.slots_future
      s_nodup := hframe.S ▸ hinv.s_nodup
      s'_nodup := hframe.S' ▸ hinv.s'_nodup
      slot_nodup := by rw [hframe.S, hframe.S']; exact hinv.slot_nodup
      s_inv := by
        rw [hframe.S, hframe.S', hframe.usedSids, hframe.nextSlot, hframe.slots]
        exact hinv.s_inv
      s'_inv := by
        rw [hframe.S', hframe.usedSids, hframe.nextSlot, hframe.slots, hframe.Q,
          hframe.tprods, hframe.taggs, hframe.tnons, hframe.tnonInts, hframe.hsig]
        exact hinv.s'_inv
      hagg_nodup := hnd
      hagg_taggs := fun p hp hlt => by
        rw [hframe.taggs]
        rcases hmemH p hp with hpOld | hpEq
        · exact hinv.hagg_taggs p hpOld hlt
        · have hLeq : p.1.1 = L := congrArg Prod.fst hpEq
          rw [hLeq] at hlt ⊢
          exact hLin hlt
      tagg_nodup_all := hframe.taggs ▸ hinv.tagg_nodup_all
      tagg_eval := fun tg htg => by
        rw [hframe.taggs] at htg
        obtain ⟨hl, hinOld, hcoefsOld, hQOld, hlenOld, hevOld, haOld⟩ :=
          hinv.tagg_eval tg htg
        refine ⟨hl, fun P' hP' => (hpres _ (hinOld P' hP')).1, ?_, ?_,
          hlenOld, hevOld, ?_⟩
        · rw [hcoefsOld]
          apply List.map_congr_left
          intro P' hP'
          have hlk := (hpres (tg.L, P') (hinOld P' hP')).2
          rw [aggCoefOf_eq_lookupTbl, aggCoefOf_eq_lookupTbl, hlk]
        · rw [hQOld]
          congr 1
          apply List.map_congr_left
          intro P' hP'
          rw [aggCoefOf_eq_lookupTbl, aggCoefOf_eq_lookupTbl,
            (hpres (tg.L, P') (hinOld P' hP')).2]
        · intro hpkIn
          rw [haOld hpkIn, aggCoefOf_eq_lookupTbl, aggCoefOf_eq_lookupTbl,
            (hpres (tg.L, _) (hinOld _ hpkIn)).2]
      hnonInt_nodup := hframe.hnonInt ▸ hinv.hnonInt_nodup
      hnonInt_tnonInts := by
        rw [hframe.hnonInt, hframe.tnonInts]; exact hinv.hnonInt_tnonInts
      hnon_nodup := hframe.hnon ▸ hinv.hnon_nodup
      hnon_tnons := by rw [hframe.hnon, hframe.tnons]; exact hinv.hnon_tnons
      hsig_nodup_all := hframe.hsig ▸ hinv.hsig_nodup_all
      hsig_tsigs := by rw [hframe.hsig, hframe.tsigs]; exact hinv.hsig_tsigs
      tsig_eval := by rw [hframe.tsigs, hframe.hsig]; exact hinv.tsig_eval
      guard_inv := fun hb => by
        rw [hframe.taggs, hframe.tnonInts, hframe.tnons, hframe.tsigs, hframe.hsig,
          hframe.linForms, hframe.tprods, hframe.slots, hframe.Q]
        exact hinv.guard_inv (hframe.bad ▸ hb) }

/-- `redOracleHagg` preserves `RedInv` and `st.reps`. -/
theorem redOracleHagg_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    {L : List E} {rL : List (AlgRep (ZMod n))} {P : E} {v : ZMod n}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hrLen : ∀ k < L.length,
      ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).betas.length = 2 * qS + 1)
    (hrEval : ∀ k < L.length,
      ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C (xs.map C.mulG) = (L[k]?).getD 0)
    (hmem : (v, st') ∈ support
      ((redOracleHagg C qS (((xs.map C.mulG)[0]?).getD 0) L rL P).run st)) :
    RedInv C qS xs budget st' aomdlSt ∧ st'.reps = st.reps := by
  unfold redOracleHagg at hmem
  by_cases hlt : L.length < n
  · simp only [hlt, ↓reduceIte, StateT.run_bind, mem_support_bind_iff] at hmem
    obtain ⟨⟨Qpt, stMid⟩, hm1, hm2⟩ := hmem
    obtain ⟨hinvMid, ⟨tg, htg, htgL, _⟩, _, _, _, hrepsMid, _⟩ :=
      ensureKeyList_spec C hinv hlt hrLen hrEval hm1
    have hLin : L.length < n → L ∈ stMid.taggs.map (·.L) :=
      fun _ => List.mem_map.mpr ⟨tg, htg, htgL⟩
    obtain ⟨hinvEnd, hrepsEnd⟩ := redQueryHagg_preserves_inv C hinvMid hLin hm2
    exact ⟨hinvEnd, hrepsEnd.trans hrepsMid⟩
  · simp only [hlt, ↓reduceIte] at hmem
    exact redQueryHagg_preserves_inv C hinv (fun h => (hlt h).elim) hmem

/-- `redQueryHnonInt` preserves `RedInv`, leaves `reps`/`S`/`S'`/`Q`/`slots` unchanged,
and guarantees a matching `TnonIntEntry` in `st'.tnonInts`. -/
theorem redQueryHnonInt_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    {R1 R2 Q : E} {b : ZMod n}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hmem : (b, st') ∈ support ((redQueryHnonInt C qS R1 R2 Q).run st)) :
    RedInv C qS xs budget st' aomdlSt ∧
      (∃ ti ∈ st'.tnonInts, ti.R1 = R1 ∧ ti.R2 = R2 ∧ C.x ti.Q = C.x Q ∧ ti.b = b) ∧
      (∀ tg ∈ st.taggs, tg ∈ st'.taggs) ∧
      (∀ tn ∈ st.tnons, tn ∈ st'.tnons) ∧
      (∀ d, inTbl st.hsig d = true →
        inTbl st'.hsig d = true ∧
          lookupTbl st'.hsig d = lookupTbl st.hsig d) ∧
      st'.reps = st.reps ∧ st'.nextSlot = st.nextSlot ∧
      st'.S = st.S ∧ st'.S' = st.S' ∧ st'.usedSids = st.usedSids ∧
      st'.Q = st.Q ∧ st'.slots = st.slots := by
  set dom : HnonIntDom E X := (R1, R2, C.x Q)
  unfold redQueryHnonInt at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.hnonInt.find? (fun p => decide (p.1 = dom)) with
  | some pb =>
    rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨hbeq, hst'⟩ := hmem
    rw [hbeq, hst']
    have hpbMem := List.mem_of_find?_eq_some hfind
    have hpbEq : pb.1 = dom :=
      of_decide_eq_true
        (List.find?_some (p := fun p : HnonIntDom E X × ZMod n => decide (p.1 = dom)) hfind)
    obtain ⟨ti, hti, htiDom, htiB⟩ := hinv.hnonInt_tnonInts pb hpbMem
    have hEqDom : (R1, R2, C.x Q) = (ti.R1, ti.R2, C.x ti.Q) :=
      hpbEq.symm.trans htiDom
    simp only [Prod.mk.injEq] at hEqDom
    obtain ⟨hR1, hR2, hxQ⟩ := hEqDom
    exact ⟨hinv, ⟨ti, hti, hR1.symm, hR2.symm, hxQ.symm, htiB.symm⟩,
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
    have hnotMem : dom ∉ st.hnonInt.map Prod.fst := by
      intro hm
      rw [List.mem_map] at hm
      obtain ⟨p, hp, hpEq⟩ := hm
      exact absurd (decide_eq_true hpEq) (List.find?_eq_none.mp hfind p hp)
    set tiNew : TnonIntEntry n E := ⟨R1, R2, Q, u'⟩
    refine ⟨?_, ⟨tiNew, List.mem_cons_self, rfl, rfl, rfl, rfl⟩,
      fun _ h => h, fun _ h => h,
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
        hagg_nodup := hinv.hagg_nodup
        hagg_taggs := hinv.hagg_taggs
        tagg_nodup_all := hinv.tagg_nodup_all
        tagg_eval := hinv.tagg_eval
        hnonInt_nodup := List.nodup_cons.mpr ⟨hnotMem, hinv.hnonInt_nodup⟩
        s'_inv := fun p hp => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
            ⟨tn, htn, htn1, htn2, htn3, ⟨tis, htisLen, htisMem, htisProd, htisMatch⟩⟩, h12, h13⟩ :=
            hinv.s'_inv p hp
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
            ⟨tn, htn, htn1, htn2, htn3,
              ⟨tis, htisLen, fun ti hti => List.mem_cons_of_mem _ (htisMem ti hti),
                htisProd, htisMatch⟩⟩, h12, h13⟩
        hnonInt_tnonInts := fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hpOld
          · exact ⟨tiNew, List.mem_cons_self, rfl, rfl⟩
          · obtain ⟨ti, hti, h1, h2⟩ := hinv.hnonInt_tnonInts p hpOld
            exact ⟨ti, List.mem_cons_of_mem _ hti, h1, h2⟩
        hnon_nodup := hinv.hnon_nodup
        hnon_tnons := hinv.hnon_tnons
        hsig_nodup_all := hinv.hsig_nodup_all
        hsig_tsigs := hinv.hsig_tsigs
        tsig_eval := hinv.tsig_eval
        guard_inv := fun hb => by
          simp only [Bool.or_eq_false_iff] at hb
          exact guardInv_step_tnonInt C (hinv.guard_inv hb.1) hb.2 }

/-- `redOracleHnonInt` preserves `RedInv` and `st.reps`. -/
theorem redOracleHnonInt_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    {R1 R2 Q : E} {b : ZMod n}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hmem : (b, st') ∈ support ((redOracleHnonInt C qS R1 R2 Q).run st)) :
    RedInv C qS xs budget st' aomdlSt ∧ st'.reps = st.reps := by
  unfold redOracleHnonInt at hmem
  by_cases hQ : Q = 0
  · simp only [hQ, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    exact ⟨hmem.2 ▸ hinv, hmem.2 ▸ rfl⟩
  · simp only [hQ, ↓reduceIte] at hmem
    obtain ⟨hinv', _, _, _, _, hreps, _⟩ := redQueryHnonInt_spec C hinv hmem
    exact ⟨hinv', hreps⟩

/-- `redQueryHnon` preserves `RedInv`, leaves `reps`/`S`/`S'`/`Q`/`slots` unchanged,
and guarantees a matching `TnonEntry` in `st'.tnons`. -/
theorem redQueryHnon_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    {R1 R2 Q : E} {m : M} {b : ZMod n}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hmem : (b, st') ∈ support ((redQueryHnon C qS R1 R2 Q m).run st)) :
    RedInv C qS xs budget st' aomdlSt ∧
      (∃ tn ∈ st'.tnons, tn.R1 = R1 ∧ tn.R2 = R2 ∧ C.x tn.Q = C.x Q ∧ tn.m = m ∧ tn.b = b) ∧
      (∀ tg ∈ st.taggs, tg ∈ st'.taggs) ∧
      (∀ tn ∈ st.tnons, tn ∈ st'.tnons) ∧
      (∀ d, inTbl st.hsig d = true →
        inTbl st'.hsig d = true ∧
          lookupTbl st'.hsig d = lookupTbl st.hsig d) ∧
      st'.reps = st.reps ∧ st'.nextSlot = st.nextSlot ∧
      st'.S = st.S ∧ st'.S' = st.S' ∧ st'.usedSids = st.usedSids ∧
      st'.Q = st.Q ∧ st'.slots = st.slots ∧ st'.tnonInts = st.tnonInts := by
  set dom : HnonDom E X M := (R1, R2, C.x Q, m)
  unfold redQueryHnon at hmem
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
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
    set tnNew : TnonEntry n E M := ⟨R1, R2, Q, m, u'⟩
    refine ⟨?_, ⟨tnNew, List.mem_cons_self, rfl, rfl, rfl, rfl, rfl⟩,
      fun _ h => h, fun _ h => List.mem_cons_of_mem _ h,
      fun _ hd => ⟨hd, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
            ⟨tn, htn, htn1, htn2, htn3⟩, h12, h13⟩ := hinv.s'_inv p hp
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
            ⟨tn, List.mem_cons_of_mem _ htn, htn1, htn2, htn3⟩, h12, h13⟩
        hagg_nodup := hinv.hagg_nodup
        hagg_taggs := hinv.hagg_taggs
        tagg_nodup_all := hinv.tagg_nodup_all
        tagg_eval := hinv.tagg_eval
        hnonInt_nodup := hinv.hnonInt_nodup
        hnonInt_tnonInts := hinv.hnonInt_tnonInts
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
          simp only [Bool.or_eq_false_iff] at hb
          exact guardInv_step_tnon C (hinv.guard_inv hb.1) hb.2 }

/-- `redOracleHnon` preserves `RedInv` and `st.reps`. -/
theorem redOracleHnon_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    {R1 R2 Q : E} {m : M} {b : ZMod n}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hmem : (b, st') ∈ support ((redOracleHnon C qS R1 R2 Q m).run st)) :
    RedInv C qS xs budget st' aomdlSt ∧ st'.reps = st.reps := by
  unfold redOracleHnon at hmem
  by_cases hQ : Q = 0
  · simp only [hQ, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    exact ⟨hmem.2 ▸ hinv, hmem.2 ▸ rfl⟩
  · simp only [hQ, ↓reduceIte] at hmem
    obtain ⟨hinv', _, _, _, _, hreps, _⟩ := redQueryHnon_spec C hinv hmem
    exact ⟨hinv', hreps⟩

/-- `redQueryHsig` (when `R ≠ 0` and `Q ≠ 0`) preserves `RedInv`, leaves `reps`/`S`/`S'`/`Q`/
`slots` unchanged, and guarantees `(C.x R, C.x Q, m)` in `st'.hsig` + `st'.tsigs`. -/
theorem redQueryHsig_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    {R : E} {repR : AlgRep (ZMod n)} {Q : E} {m : M} {e : ZMod n}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hR0 : R ≠ 0) (hQ0 : Q ≠ 0)
    (hrLen : repR.betas.length = 2 * qS + 1)
    (hrEval : repR.eval C (xs.map C.mulG) = R)
    (hmem : (e, st') ∈ support
      ((redQueryHsig C qS (((xs.map C.mulG)[0]?).getD 0) R repR Q m).run st)) :
    RedInv C qS xs budget st' aomdlSt ∧
      inTbl st'.hsig (C.x R, C.x Q, m) = true ∧
      lookupTbl st'.hsig (C.x R, C.x Q, m) = e ∧
      (∃ ts ∈ st'.tsigs, ts.dom = (C.x R, C.x Q, m) ∧ ts.e = e) ∧
      (∀ tg ∈ st.taggs, tg ∈ st'.taggs) ∧
      (∀ tn ∈ st.tnons, tn ∈ st'.tnons) ∧
      st'.reps = st.reps ∧ st'.nextSlot = st.nextSlot ∧
      st'.S = st.S ∧ st'.S' = st.S' ∧ st'.usedSids = st.usedSids ∧
      st'.Q = st.Q ∧ st'.slots = st.slots ∧ st'.hagg = st.hagg ∧
      st'.tnonInts = st.tnonInts := by
  set pk1 := ((xs.map C.mulG)[0]?).getD 0
  set dom : HsigDom X M := (C.x R, C.x Q, m)
  unfold redQueryHsig at hmem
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
    have hin : inTbl st.hsig dom = true := by
      unfold inTbl; rw [hfind]; rfl
    have hlook : lookupTbl st.hsig dom = pe.2 := by
      unfold lookupTbl; rw [hfind]
    obtain ⟨ts, hts, htsDom, htsE⟩ := hinv.hsig_tsigs pe hpeMem
    exact ⟨hinv, hin, hlook, ⟨ts, hts, htsDom.trans hpeEq, htsE⟩,
      fun _ h => h, fun _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
    set tsNew := mkTsigEntry dom R Q repR u'
    have hpresHsig : ∀ d, inTbl st.hsig d = true →
        inTbl ((dom, u') :: st.hsig) d = true ∧
          lookupTbl ((dom, u') :: st.hsig) d = lookupTbl st.hsig d := by
      intro d hd
      have hne : d ≠ dom := by
        intro heq
        exact hnotMem (heq ▸ (inTbl_eq_true_iff st.hsig d).mp hd)
      exact ⟨inTbl_cons_of_mem st.hsig d dom u' hd, lookupTbl_cons_ne' st.hsig u' hne⟩
    refine ⟨?_, inTbl_cons_self st.hsig dom u',
      lookupTbl_cons_self st.hsig dom u',
      ⟨tsNew, List.mem_cons_self, rfl, rfl⟩,
      fun _ h => h, fun _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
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
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
            hinv.s'_inv p hp
          obtain ⟨hin', hlk'⟩ := hpresHsig _ h13
          exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
            hin', hlk'.trans h14⟩
        hagg_nodup := hinv.hagg_nodup
        hagg_taggs := hinv.hagg_taggs
        tagg_nodup_all := hinv.tagg_nodup_all
        tagg_eval := hinv.tagg_eval
        hnonInt_nodup := hinv.hnonInt_nodup
        hnonInt_tnonInts := hinv.hnonInt_tnonInts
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
          simp only [Bool.or_eq_false_iff] at hb
          exact guardInv_step_tsig C (hinv.guard_inv hb.1) hnotMem hrLen hb.2 }

/-- `redOracleHsig` preserves `RedInv` and `st.reps`. -/
theorem redOracleHsig_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    {R : E} {repR : AlgRep (ZMod n)} {Q : E} {m : M} {e : ZMod n}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hrLen : repR.betas.length = 2 * qS + 1)
    (hrEval : repR.eval C (xs.map C.mulG) = R)
    (hmem : (e, st') ∈ support
      ((redOracleHsig C qS (((xs.map C.mulG)[0]?).getD 0) R repR Q m).run st)) :
    RedInv C qS xs budget st' aomdlSt ∧ st'.reps = st.reps := by
  unfold redOracleHsig at hmem
  by_cases hRQ : (R = 0 || Q = 0) = true
  · simp only [hRQ, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    exact ⟨hmem.2 ▸ hinv, hmem.2 ▸ rfl⟩
  · simp only [hRQ, Bool.false_eq_true, ↓reduceIte] at hmem
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hRQ
    obtain ⟨hinv', _, _, _, _, _, hreps, _⟩ :=
      redQueryHsig_spec C hinv hRQ.1 hRQ.2 hrLen hrEval hmem
    exact ⟨hinv', hreps⟩

/-- `redOracleSign` (when `0 < budget`) preserves `RedInv` with budget `budget - 1`
and updates `representedBasis` to `extend ... reply.groups`. -/
theorem redOracleSign_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    {sid : ℕ} {reply : Message Bool (AGM.Group n E)}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hbud : 0 < budget)
    (hmem : (reply, st') ∈ support
      ((redOracleSign qS (xs.map C.mulG) sid).run st)) :
    RedInv C qS xs (budget - 1) st' aomdlSt ∧
      AGM.representedBasis C (xs.map C.mulG) st'.reps =
        extend (AGM.representedBasis C (xs.map C.mulG) st.reps) reply.groups := by
  have hjlt : st.nextSlot < qS := by have := hinv.budget_le; omega
  unfold redOracleSign at hmem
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
          hnonInt_nodup := hinv.hnonInt_nodup
          hnonInt_tnonInts := hinv.hnonInt_tnonInts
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

end Inv

end Taproot.NestedEUF.Reduction
