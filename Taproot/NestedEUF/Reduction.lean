-- Copyright (c) The Bitcoin Core developers
-- Distributed under the MIT software license, see the accompanying
-- file COPYING or http://www.opensource.org/licenses/mit-license.php.
import Taproot.NestedEUF.ReductionInv
import Taproot.MuSig2EUF.ReductionInv

open OracleComp OracleSpec GroupModel.Interaction

/-!
# Nested EUF → interactive AOMDL reduction (soundness)

Nested analogue of `Taproot.MuSig2EUF.Reduction`. Proves `Sign'` / `Sign''`
preservation, then `redHandler_spec` and multi-step simulation soundness.
-/

namespace Taproot.NestedEUF.Reduction

open Curve BIP340 DLC MuSig2 MuSig2Security NestedMuSig2
open AOMDL (AlgRep Wins winsBool InteractiveState interactiveWinsBool
  AomdlFullSpec queryCh queryDLog oracleCh oracleDLog aomdlHandler
  InteractiveAdversary aomdlInteractiveExperiment interactiveAdvantage)
open Taproot.MuSig2EUF (HaggDom HnonDom HsigDom aggCoefOf plainReply)
open Taproot.MuSig2EUF.Extraction (SessionEq signCoeff forgeRep embedPartialSignRep
  NonDeg postForgeSolve)
open Taproot.MuSig2EUF.Guards (inTbl lookupTbl LinForm)
open Taproot.MuSig2EUF.Reduction (nodup_move_slot)
open Taproot.NestedEUF (HnonIntDom isSignQuery levelKeysOf levelOutOf levelOffset
  signPrimeShapeOK signPrimeChainOK)
open Taproot.NestedEUF.Guards

section Soundness

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

/-- Extending the signed-session list preserves `GuardInv`. -/
theorem guardInv_cons_signed {qS : ℕ} {pk1 : E}
    {taggs : List (TaggEntry n E)}
    {tnonInts : List (TnonIntEntry n E)}
    {tnons : List (TnonEntry n E M)}
    {tsigs : List (TsigEntry n E X M)}
    {hsig : List (HsigDom X M × ZMod n)}
    {linForms : List (LinForm (HsigDom X M) n)}
    {tprods : List (TprodEntry n)} {bCheck : ZMod n}
    {slots : List (Option (SessionEq n))}
    {signed : List (List (List E) × M)} {pair : List (List E) × M}
    (hinv : GuardInv C qS pk1 taggs tnonInts tnons tsigs hsig linForms tprods slots signed) :
    GuardInv C qS pk1 taggs tnonInts tnons tsigs hsig linForms
      (⟨bCheck⟩ :: tprods) slots (pair :: signed) :=
  { hinv with
    slots_ok := fun j hj eq hs => by
      obtain ⟨tg, htg, tn, htn, tree, tgs, htree, hhead, hnested,
        hq0, hxeq, hbprod, rest⟩ := hinv.slots_ok j hj eq hs
      exact ⟨tg, htg, tn, htn, tree, tgs, List.mem_cons_of_mem _ htree, hhead,
        hnested, hq0, hxeq, List.mem_cons_of_mem _ hbprod, rest⟩ }

/-- Batch `ensureKeyList` preserves `RedInv` and records the aggregate for every input. -/
theorem mapM_ensureKeyList_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {aomdlSt : InteractiveState n}
    (Ls : ℕ → List E) (rLs : ℕ → List (AlgRep (ZMod n))) :
    ∀ (ds : List ℕ) {st st' : RedState n E X M} {Qs : List E},
      RedInv C qS xs budget st aomdlSt →
      (∀ d ∈ ds, (Ls d).length < n) →
      (∀ d ∈ ds, ∀ k < (Ls d).length,
        (((rLs d)[k]?).getD (AlgRep.zero (2 * qS + 1))).betas.length =
          2 * qS + 1) →
      (∀ d ∈ ds, ∀ k < (Ls d).length,
        (((rLs d)[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C (xs.map C.mulG) =
          ((Ls d)[k]?).getD 0) →
      (Qs, st') ∈ support
        ((ds.mapM fun d =>
          ensureKeyList C qS (((xs.map C.mulG)[0]?).getD 0) (Ls d) (rLs d)).run st) →
      RedInv C qS xs budget st' aomdlSt ∧
        List.Forall₂
          (fun d Q => ∃ tg ∈ st'.taggs, tg.L = Ls d ∧ tg.Q = Q) ds Qs ∧
        (∀ tg ∈ st.taggs, tg ∈ st'.taggs) ∧
        (∀ tn ∈ st.tnons, tn ∈ st'.tnons) ∧
        (∀ dom, inTbl st.hsig dom = true →
          inTbl st'.hsig dom = true ∧
            lookupTbl st'.hsig dom = lookupTbl st.hsig dom) ∧
        st'.reps = st.reps ∧ st'.nextSlot = st.nextSlot ∧
        st'.S = st.S ∧ st'.S' = st.S' ∧ st'.usedSids = st.usedSids ∧
        st'.Q = st.Q ∧ st'.slots = st.slots
  | [], st, st', Qs, hinv, _, _, _, hmem => by
      simp only [List.mapM_nil, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      obtain ⟨rfl, hst'⟩ := hmem
      subst hst'
      exact ⟨hinv, .nil, fun _ h => h, fun _ h => h,
        fun _ h => ⟨h, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | d :: ds, st, st', Qs, hinv, hlt, hrLen, hrEval, hmem => by
      rw [List.mapM_cons, StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨Q, stMid⟩, h1, h2m⟩ := hmem
      rw [bind_pure_comp, StateT.run_map, support_map] at h2m
      obtain ⟨⟨QsTail, stEnd⟩, h2, hEq⟩ := h2m
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      obtain ⟨hinvMid, htg, htaggMid, htnMid, hhsigMid,
        hrepsMid, hnextMid, hSMid, hS'Mid, husedMid, hQMid, hslotsMid⟩ :=
        ensureKeyList_spec C hinv (hlt d List.mem_cons_self)
          (hrLen d List.mem_cons_self) (hrEval d List.mem_cons_self) h1
      obtain ⟨hinvEnd, hforEnd, htaggEnd, htnEnd, hhsigEnd,
        hrepsEnd, hnextEnd, hSEnd, hS'End, husedEnd, hQEnd, hslotsEnd⟩ :=
        mapM_ensureKeyList_spec Ls rLs ds hinvMid
          (fun d hd => hlt d (List.mem_cons_of_mem _ hd))
          (fun d hd => hrLen d (List.mem_cons_of_mem _ hd))
          (fun d hd => hrEval d (List.mem_cons_of_mem _ hd)) h2
      obtain ⟨tg, htgMem, htgL, htgQ⟩ := htg
      refine ⟨hinvEnd,
        .cons ⟨tg, htaggEnd tg htgMem, htgL, htgQ⟩ hforEnd,
        ?_, ?_, ?_, hrepsEnd.trans hrepsMid, hnextEnd.trans hnextMid,
        hSEnd.trans hSMid, hS'End.trans hS'Mid, husedEnd.trans husedMid,
        hQEnd.trans hQMid, hslotsEnd.trans hslotsMid⟩
      · exact fun tg htgOld => htaggEnd tg (htaggMid tg htgOld)
      · exact fun tn htnOld => htnEnd tn (htnMid tn htnOld)
      · intro dom hdom
        obtain ⟨hinMid, hlkMid⟩ := hhsigMid dom hdom
        obtain ⟨hinEnd, hlkEnd⟩ := hhsigEnd dom hinMid
        exact ⟨hinEnd, hlkEnd.trans hlkMid⟩

/-- Batch intermediate nonce queries preserve `RedInv` and the session frame. -/
theorem mapM_redQueryHnonInt_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {aomdlSt : InteractiveState n} (f : ℕ → E × E × E) :
    ∀ (js : List ℕ) {st st' : RedState n E X M} {bs : List (ZMod n)},
      RedInv C qS xs budget st aomdlSt →
      (bs, st') ∈ support
        ((js.mapM fun j => redQueryHnonInt C qS (f j).1 (f j).2.1 (f j).2.2).run st) →
      RedInv C qS xs budget st' aomdlSt ∧
        (∀ tg ∈ st.taggs, tg ∈ st'.taggs) ∧
        (∀ tn ∈ st.tnons, tn ∈ st'.tnons) ∧
        (∀ dom, inTbl st.hsig dom = true →
          inTbl st'.hsig dom = true ∧
            lookupTbl st'.hsig dom = lookupTbl st.hsig dom) ∧
        st'.reps = st.reps ∧ st'.nextSlot = st.nextSlot ∧
        st'.S = st.S ∧ st'.S' = st.S' ∧ st'.usedSids = st.usedSids ∧
        st'.Q = st.Q ∧ st'.slots = st.slots
  | [], st, st', bs, hinv, hmem => by
      simp only [List.mapM_nil, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      obtain ⟨rfl, hst'⟩ := hmem
      subst hst'
      exact ⟨hinv, fun _ h => h, fun _ h => h, fun _ h => ⟨h, rfl⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | j :: js, st, st', bs, hinv, hmem => by
      rw [List.mapM_cons, StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨b, stMid⟩, h1, h2m⟩ := hmem
      rw [bind_pure_comp, StateT.run_map, support_map] at h2m
      obtain ⟨⟨bsTail, stEnd⟩, h2, hEq⟩ := h2m
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      obtain ⟨hinvMid, _, htaggMid, htnMid, hhsigMid,
        hrepsMid, hnextMid, hSMid, hS'Mid, husedMid, hQMid, hslotsMid⟩ :=
        redQueryHnonInt_spec C hinv h1
      obtain ⟨hinvEnd, htaggEnd, htnEnd, hhsigEnd,
        hrepsEnd, hnextEnd, hSEnd, hS'End, husedEnd, hQEnd, hslotsEnd⟩ :=
        mapM_redQueryHnonInt_spec f js hinvMid h2
      refine ⟨hinvEnd, ?_, ?_, ?_, hrepsEnd.trans hrepsMid,
        hnextEnd.trans hnextMid, hSEnd.trans hSMid, hS'End.trans hS'Mid,
        husedEnd.trans husedMid, hQEnd.trans hQMid, hslotsEnd.trans hslotsMid⟩
      · exact fun tg htg => htaggEnd tg (htaggMid tg htg)
      · exact fun tn htn => htnEnd tn (htnMid tn htn)
      · intro dom hdom
        obtain ⟨hinMid, hlkMid⟩ := hhsigMid dom hdom
        obtain ⟨hinEnd, hlkEnd⟩ := hhsigEnd dom hinMid
        exact ⟨hinEnd, hlkEnd.trans hlkMid⟩

private theorem redQueryHnonInt_tnonInts_sub {qS : ℕ} {R1 R2 Q : E}
    {st st' : RedState n E X M} {b : ZMod n}
    (h : (b, st') ∈ support ((redQueryHnonInt C qS R1 R2 Q).run st)) :
    ∀ ti ∈ st.tnonInts, ti ∈ st'.tnonInts := by
  unfold redQueryHnonInt at h
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
  cases hf : st.hnonInt.find? (fun p => decide (p.1 = (R1, R2, C.x Q))) with
  | some p =>
    rw [hf] at h
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rw [← h.2]; exact fun _ ht => ht
  | none =>
    rw [hf] at h
    simp only [StateT.run_bind, StateT.run_monadLift, mem_support_bind_iff,
      StateT.run_set, StateT.run_pure, support_pure, Set.mem_singleton_iff,
      Prod.mk.injEq] at h
    obtain ⟨⟨b0, st1⟩, _, h2⟩ := h
    obtain ⟨_, rfl, _, hst'⟩ := h2
    rw [hst']
    exact fun _ ht => List.mem_cons_of_mem _ ht

private theorem mapM_redQueryHnonInt_tnonInts_sub {qS : ℕ} (f : ℕ → E × E × E) :
    ∀ (js : List ℕ) {st st' : RedState n E X M} {bs : List (ZMod n)},
      (bs, st') ∈ support
        ((js.mapM fun j => redQueryHnonInt C qS (f j).1 (f j).2.1 (f j).2.2).run st) →
      ∀ ti ∈ st.tnonInts, ti ∈ st'.tnonInts
  | [], st, st', bs, hmem => by
      simp only [List.mapM_nil, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rw [← hmem.2]; exact fun _ ht => ht
  | j :: js, st, st', bs, hmem => by
      rw [List.mapM_cons, StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨b, stMid⟩, h1, h2m⟩ := hmem
      rw [bind_pure_comp, StateT.run_map, support_map] at h2m
      obtain ⟨⟨bsTail, stEnd⟩, h2, hEq⟩ := h2m
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      exact fun ti hti =>
        mapM_redQueryHnonInt_tnonInts_sub f js h2 ti (redQueryHnonInt_tnonInts_sub C h1 ti hti)

private theorem mapM_redQueryHnonInt_tis {qS budget : ℕ} {xs : List (ZMod n)}
    {aomdlSt : InteractiveState n} (f : ℕ → E × E × E) :
    ∀ (js : List ℕ) {st st' : RedState n E X M} {bs : List (ZMod n)},
      RedInv C qS xs budget st aomdlSt →
      (bs, st') ∈ support
        ((js.mapM fun j => redQueryHnonInt C qS (f j).1 (f j).2.1 (f j).2.2).run st) →
      ∃ tis : List (TnonIntEntry n E),
        tis.length = js.length ∧
        (∀ ti ∈ tis, ti ∈ st'.tnonInts) ∧
        tis.map (·.b) = bs ∧
        (∀ d < js.length, ∃ ti j,
          tis[d]? = some ti ∧ js[d]? = some j ∧ C.x ti.Q = C.x (f j).2.2)
  | [], st, st', bs, _, hmem => by
      simp only [List.mapM_nil, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨[], rfl, (fun _ h => by cases h), rfl, (fun _ hd => by simp at hd)⟩
  | j :: js, st, st', bs, hinv, hmem => by
      rw [List.mapM_cons, StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨b, stMid⟩, h1, h2m⟩ := hmem
      rw [bind_pure_comp, StateT.run_map, support_map] at h2m
      obtain ⟨⟨bsTail, stEnd⟩, h2, hEq⟩ := h2m
      simp only [Prod.mk.injEq] at hEq
      obtain ⟨rfl, rfl⟩ := hEq
      have hspec1 := redQueryHnonInt_spec C hinv h1
      obtain ⟨ti, hti, -, -, hxQi, hbti⟩ := hspec1.2.1
      obtain ⟨tisTail, hlenTail, hmemTail, hmapTail, hmatchTail⟩ :=
        mapM_redQueryHnonInt_tis f js hspec1.1 h2
      refine ⟨ti :: tisTail, by simp [hlenTail], ?_, by simp [hbti, hmapTail], ?_⟩
      · intro ti' hti'
        rcases List.mem_cons.mp hti' with rfl | htl
        · exact mapM_redQueryHnonInt_tnonInts_sub C f js h2 _ hti
        · exact hmemTail ti' htl
      · intro d hd
        cases d with
        | zero => exact ⟨ti, j, rfl, rfl, hxQi⟩
        | succ d' =>
          have hd' : d' < js.length := by simpa using hd
          simpa using hmatchTail d' hd'

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem forall₂_getD_zero {α β : Type} {R : α → β → Prop}
    {as : List α} {bs : List β} (h : List.Forall₂ R as bs)
    (a0 : α) (b0 : β) (hne : as ≠ []) :
    R ((as[0]?).getD a0) ((bs[0]?).getD b0) := by
  cases h with
  | nil => exact (hne rfl).elim
  | cons hxy _ => simpa using hxy

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem forall₂_factor {α β γ : Type} {R : α → γ → Prop}
    {S : γ → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ (fun a b => ∃ c, R a c ∧ S c b) as bs) :
    ∃ cs, List.Forall₂ R as cs ∧ List.Forall₂ S cs bs := by
  induction h with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons hex _ ih =>
      obtain ⟨c, hR, hS⟩ := hex
      obtain ⟨cs, hRtail, hStail⟩ := ih
      exact ⟨c :: cs, .cons hR hRtail, .cons hS hStail⟩

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem forall₂_map_left {α β γ : Type} {R : α → β → Prop}
    {S : γ → β → Prop} (f : α → γ)
    (hstep : ∀ a b, R a b → S (f a) b)
    {as : List α} {bs : List β} (h : List.Forall₂ R as bs) :
    List.Forall₂ S (as.map f) bs := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (hstep _ _ hab) ih

private theorem nestedAProd_eq_haggProduct
    (pk1 : E) (hagg : List (HaggDom E × ZMod n))
    (taggs : List (TaggEntry n E)) (tree : List (List E))
    (tgs : List (TaggEntry n E))
    (hnested : NestedTaggs pk1 taggs tree tgs)
    (htag : ∀ tg ∈ taggs,
      tg.coefs = tg.L.map (aggCoefOf hagg tg.L) ∧
      tg.Q = (tg.L.map fun P => (aggCoefOf hagg tg.L P).val • P).sum) :
    nestedAProd pk1 tgs =
      ((List.range tree.length).map fun d =>
        aggCoefOf hagg ((tree[d]?).getD [])
          (honestKeyAt hagg pk1 tree d)).prod := by
  have hlen : tree.length = tgs.length := hnested.aligned.length_eq
  unfold nestedAProd
  rw [← hlen]
  congr 1
  apply List.map_congr_left
  intro d hd
  have hdlt : d < tree.length := List.mem_range.mp hd
  have hdltTgs : d < tgs.length := hlen ▸ hdlt
  have hcur := hnested.aligned.get hdlt hdltTgs
  have hcurL : (tgs[d]).L = (tree[d]?).getD [] := by
    simpa [List.getElem?_eq_getElem hdlt] using hcur.1
  rw [List.getElem?_eq_getElem hdltTgs]
  simp only [Option.map_some, Option.getD_some]
  have hkeyMem : nestedHonestKey pk1 tgs d ∈ (tree[d]?).getD [] := by
    by_cases hlast : d + 1 = tgs.length
    · have hdLast : d = tree.length - 1 := by omega
      simp only [nestedHonestKey, hlast, ↓reduceIte]
      rw [hdLast]
      exact hnested.deepest
    · have hdChain : d < tree.length - 1 := by omega
      simpa [nestedHonestKey, hlast] using hnested.chain d hdChain
  have hcoef := aHonest_eq_aggCoefOf (tgs[d]) hagg
    (nestedHonestKey pk1 tgs d) (htag _ hcur.2).1 (hcurL.symm ▸ hkeyMem)
  rw [hcoef, hcurL]
  apply congrArg (aggCoefOf hagg ((tree[d]?).getD []))
  by_cases hlast : d + 1 = tgs.length
  · simp [nestedHonestKey, honestKeyAt, hlast, hlen]
  · have hlastTree : d + 1 ≠ tree.length := by omega
    have hdNext : d + 1 < tree.length := by omega
    have hdNextTgs : d + 1 < tgs.length := by omega
    have hnext := hnested.aligned.get hdNext hdNextTgs
    have hnextL : (tgs[d + 1]).L = (tree[d + 1]?).getD [] := by
      simpa [List.getElem?_eq_getElem hdNext] using hnext.1
    have hQNext := (htag _ hnext.2).2
    have hQNext' :
        (tgs[d + 1]).Q =
          ((tree[d + 1]?.getD []).map fun P =>
            (aggCoefOf hagg (tree[d + 1]?.getD []) P).val • P).sum := by
      simpa [hnextL] using hQNext
    simp only [nestedHonestKey, honestKeyAt, hlast, hlastTree, ↓reduceIte]
    rw [
      List.getElem?_eq_getElem hdNextTgs, Option.map_some, Option.getD_some, hQNext']
    exact congrArg _ (zipWith_aggCoef_eq_map hagg ((tree[d + 1]?).getD [])).symm

/-- `redOracleSign'` preserves `RedInv` and the algebraic representation list. -/
theorem redOracleSign'_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    {sid : ℕ} {m : M} {sizes honestIdxs : List ℕ}
    {q : Explained (ZMod n) (Request M) (AGM.Group n E)}
    {res : Option (ZMod n × ZMod n)}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hq : q.Valid (AGM.representedBasis C (xs.map C.mulG) st.reps))
    (hmem : (res, st') ∈ support
      ((redOracleSign' C qS (xs.map C.mulG) sid m sizes honestIdxs q).run st)) :
    RedInv C qS xs budget st' aomdlSt ∧ st'.reps = st.reps := by
  set Xs := xs.map C.mulG
  set pk1 := (Xs[0]?).getD 0
  unfold redOracleSign' at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.S.find? (fun p => decide (p.1 = sid)) with
  | none =>
      rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hmem
      exact ⟨hmem.2 ▸ hinv, hmem.2 ▸ rfl⟩
  | some pairS =>
      rcases pairS with ⟨sidFound, openS⟩
      rw [hfind] at hmem
      have hmemS := List.mem_of_find?_eq_some hfind
      have hsidEq : sidFound = sid :=
        of_decide_eq_true
          (List.find?_some
            (p := fun p : ℕ × OpenRedSession E => decide (p.1 = sid)) hfind)
      subst hsidEq
      set gs := q.value.groups () with hgs
      have hgroupGetD : ∀ i : ℕ,
          ((gs[i]?).getD (0 : AGM.GroupElem n E)).val =
            ((gs[i]?).getD (⟨0⟩ : AGM.GroupElem n E)).val := by
        intro i
        cases gs[i]? <;> rfl
      set Λ := sizes.length
      set Ls : List (List E) := (List.range Λ).map (levelKeysOf sizes gs)
      set outs := (List.range Λ).map (levelOutOf sizes gs)
      change _ ∈ support (StateT.run
        (if (!signPrimeShapeOK (n := n) pk1 sizes honestIdxs Ls) = true then
          pure none
        else _) st) at hmem
      by_cases hshape : signPrimeShapeOK (n := n) pk1 sizes honestIdxs Ls = true
      · have hnotShape : (!signPrimeShapeOK (n := n) pk1 sizes honestIdxs Ls) = false := by
          simp [hshape]
        simp only [hnotShape, Bool.false_eq_true, ↓reduceIte] at hmem
        obtain ⟨⟨⟨hΛpos, hidxLen⟩, hsizes⟩, hlast⟩ :
            ((0 < sizes.length ∧ honestIdxs.length = sizes.length) ∧
              (∀ d < sizes.length, sizes[d]?.getD 0 < n ∧
                honestIdxs[d]?.getD 0 < sizes[d]?.getD 0)) ∧
              ((Ls.getLast?.getD [])[(honestIdxs.getLast?).getD 0]? = some pk1) := by
          simpa only [signPrimeShapeOK, Bool.and_eq_true, decide_eq_true_eq] using hshape
        have hΛeq : Λ = sizes.length := rfl
        have hΛpos' : 0 < Λ := by rw [hΛeq]; exact hΛpos
        have hLsLen : Ls.length = Λ := by simp [Ls]
        have hpkDeep : pk1 ∈ Ls.getLast?.getD [] := List.mem_of_getElem? hlast
        set rLs := (List.range Λ).map fun d =>
          (List.range (sizes[d]?.getD 0)).map fun k =>
            AGM.flattenAt (2 * qS + 1) st.reps q (levelOffset sizes d + 2 + k)
        have hLevelLen : ∀ d < Λ,
            ((Ls[d]?).getD []).length = sizes[d]?.getD 0 := by
          intro d hd
          simp [Ls, levelKeysOf, hd]
        have hrepsLen : ∀ r ∈ st.reps, r.betas.length = xs.length := by
          rw [hinv.xs_len]
          exact hinv.reps_len
        rw [StateT.run_bind, mem_support_bind_iff] at hmem
        obtain ⟨⟨Qs, st1⟩, hm1, hmem1⟩ := hmem
        obtain ⟨hinv1, hforQs, htagg1, htn1, hhsig1,
          hreps1, hnext1, hS1, hS'1, hused1, hQ1, hslots1⟩ :=
          mapM_ensureKeyList_spec C
            (fun d => (Ls[d]?).getD []) (fun d => (rLs[d]?).getD [])
            (List.range Λ) hinv
            (by
              intro d hd
              have hdlt := List.mem_range.mp hd
              rw [hLevelLen d hdlt]
              exact (hsizes d (hΛeq ▸ hdlt)).1)
            (by
              intro d hd k hk
              have hdlt := List.mem_range.mp hd
              have hk' : k < sizes[d]?.getD 0 := hLevelLen d hdlt ▸ hk
              simp [rLs, hdlt, hk'])
            (by
              intro d hd k hk
              have hdlt := List.mem_range.mp hd
              have hk' : k < sizes[d]?.getD 0 := hLevelLen d hdlt ▸ hk
              have hf := AGM.eval_flattenAt C xs st.reps hrepsLen q hq
                (levelOffset sizes d + 2 + k)
              rw [hinv.xs_len] at hf
              rw [← hgs] at hf
              rw [hgroupGetD] at hf
              simpa [rLs, Ls, levelKeysOf, hdlt, hk'] using hf)
            hm1
        have hQsLen : Qs.length = Λ := by
          simpa using hforQs.length_eq.symm
        change _ ∈ support (StateT.run
          (if
              (!(decide (∀ Q ∈ Qs, Q ≠ 0) &&
                signPrimeChainOK honestIdxs Ls Qs)) = true then
            pure none
          else _) st1) at hmem1
        by_cases hchain :
            (decide (∀ Q ∈ Qs, Q ≠ 0) && signPrimeChainOK honestIdxs Ls Qs) = true
        · have hnotChain :
              (!(decide (∀ Q ∈ Qs, Q ≠ 0) && signPrimeChainOK honestIdxs Ls Qs)) =
                false := by
            simp [hchain]
          simp only [hnotChain, Bool.false_eq_true, ↓reduceIte] at hmem1
          have hchain' := hchain
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hchain'
          have hQall : ∀ Q ∈ Qs, Q ≠ 0 := hchain'.1
          have hQ0mem : (Qs[0]?).getD 0 ∈ Qs := by
            have h0 : 0 < Qs.length := by rw [hQsLen, hΛeq]; exact hΛpos
            rw [List.getElem?_eq_getElem h0]
            exact List.getElem_mem h0
          have hQ0 : (Qs[0]?).getD 0 ≠ 0 := hQall _ hQ0mem
          have hrange : List.range Λ ≠ [] := by
            intro hnil
            have hz : Λ = 0 := by
              simpa using congrArg List.length hnil
            omega
          obtain ⟨tg0, htg0, htg0L, htg0Q⟩ :=
            forall₂_getD_zero hforQs 0 0 hrange
          rw [StateT.run_bind, mem_support_bind_iff] at hmem1
          obtain ⟨⟨bInts, st2⟩, hm2, hmem2⟩ := hmem1
          obtain ⟨hinv2, htagg2, htn2, hhsig2,
            hreps2, hnext2, hS2, hS'2, hused2, hQ2, hslots2⟩ :=
            mapM_redQueryHnonInt_spec C
              (fun j =>
                let outj := (outs[j + 1]?).getD ⟨0, 0⟩
                (outj.R1, outj.R2, (Qs[j + 1]?).getD 0))
              (List.range (Λ - 1)) hinv1 hm2
          set Q₀ := (Qs[0]?).getD 0
          set out₀ := (outs[0]?).getD ⟨0, 0⟩
          rw [StateT.run_bind, mem_support_bind_iff] at hmem2
          obtain ⟨⟨b₀, st3⟩, hm3, hmem3⟩ := hmem2
          obtain ⟨hinv3, ⟨tn0, htn0, htnR1, htnR2, htnxQ, htnM, htnB⟩,
            htagg3, htn3, hhsig3, hreps3, hnext3, hS3, hS'3, hused3, hQ3, hslots3, htnI3⟩ :=
            redQueryHnon_spec C hinv2 hm3
          set R' := out₀.R1 + b₀.val • out₀.R2
          set R := if R' = 0 then C.G else R'
          set repR := if R' = 0 then
              AlgRep.gen (2 * qS + 1)
            else
              (AGM.flattenAt (2 * qS + 1) st.reps q (levelOffset sizes 0)).add
                ((AGM.flattenAt (2 * qS + 1) st.reps q
                  (levelOffset sizes 0 + 1)).smul b₀)
          have hev1 :
              (AGM.flattenAt (2 * qS + 1) st.reps q
                (levelOffset sizes 0)).eval C Xs = out₀.R1 := by
            have hf := AGM.eval_flattenAt C xs st.reps hrepsLen q hq
              (levelOffset sizes 0)
            rw [hinv.xs_len] at hf
            rw [← hgs] at hf
            rw [hgroupGetD] at hf
            simpa [Xs, out₀, outs, levelOutOf, levelOffset, hΛpos'] using hf
          have hev2 :
              (AGM.flattenAt (2 * qS + 1) st.reps q
                (levelOffset sizes 0 + 1)).eval C Xs = out₀.R2 := by
            have hf := AGM.eval_flattenAt C xs st.reps hrepsLen q hq
              (levelOffset sizes 0 + 1)
            rw [hinv.xs_len] at hf
            rw [← hgs] at hf
            rw [hgroupGetD] at hf
            simpa [Xs, out₀, outs, levelOutOf, levelOffset, hΛpos'] using hf
          have hR0 : R ≠ 0 := by
            by_cases hR' : R' = 0
            · simp [R, hR', C.G_ne_zero]
            · simp [R, hR']
          have hrepRLen : repR.betas.length = 2 * qS + 1 := by
            by_cases hR' : R' = 0 <;> simp [repR, hR']
          have hrepREval : repR.eval C Xs = R := by
            by_cases hR' : R' = 0
            · simp [repR, R, hR', Xs, AlgRep.eval_eq_mulG_dlog,
                AlgRep.dlog_gen, AGM.mulG_one]
            · simp only [repR, R, hR', ↓reduceIte]
              rw [AlgRep.eval_eq_mulG_dlog,
                AlgRep.dlog_add xs (by simp), AlgRep.dlog_smul, map_add,
                ← C.val_smul_mulG, ← AlgRep.eval_eq_mulG_dlog,
                ← AlgRep.eval_eq_mulG_dlog, hev1, hev2]
          have heffR : tn0.effR C = R := by
            unfold TnonEntry.effR
            rw [htnR1, htnR2, htnB]
          rw [StateT.run_bind, mem_support_bind_iff] at hmem3
          obtain ⟨⟨c, st4⟩, hm4, hmem4⟩ := hmem3
          obtain ⟨hinv4, hinHsig4, hlkHsig4, _, htagg4, htn4,
            hreps4, hnext4, hS4, hS'4, hused4, hQ4, hslots4, _, htnI4⟩ :=
            redQueryHsig_spec C hinv3 hR0 hQ0 hrepRLen hrepREval hm4
          simp only [StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind,
            StateT.run_pure, support_pure, Set.mem_singleton_iff,
            Prod.mk.injEq] at hmem4
          obtain ⟨_, hst'⟩ := hmem4
          subst st'
          have hS4eq : st4.S = st.S := hS4.trans (hS3.trans (hS2.trans hS1))
          have hS'4eq : st4.S' = st.S' := hS'4.trans (hS'3.trans (hS'2.trans hS'1))
          have hused4eq : st4.usedSids = st.usedSids :=
            hused4.trans (hused3.trans (hused2.trans hused1))
          have hnext4eq : st4.nextSlot = st.nextSlot :=
            hnext4.trans (hnext3.trans (hnext2.trans hnext1))
          have hslots4eq : st4.slots = st.slots :=
            hslots4.trans (hslots3.trans (hslots2.trans hslots1))
          have hQ4eq : st4.Q = st.Q := hQ4.trans (hQ3.trans (hQ2.trans hQ1))
          have hreps4eq : st4.reps = st.reps :=
            hreps4.trans (hreps3.trans (hreps2.trans hreps1))
          have hopenInv := hinv.s_inv (sidFound, openS) hmemS
          set primed : PrimedRedSession n E M :=
            ⟨openS.slot, Ls, m, outs, ⟨Q₀, 1, 0⟩, b₀ * bInts.prod, R, c⟩
          have htg0' : tg0 ∈ st4.taggs :=
            htagg4 tg0 (htagg3 tg0 (htagg2 tg0 htg0))
          have htn0' : tn0 ∈ st4.tnons := htn4 tn0 htn0
          have hforQs4 : List.Forall₂
              (fun d Q => ∃ tg,
                (tg.L = (Ls[d]?).getD [] ∧ tg ∈ st4.taggs) ∧ tg.Q = Q)
              (List.range Λ) Qs :=
            hforQs.imp fun d Q h => by
              obtain ⟨tg, htg, htgL, htgQ⟩ := h
              exact ⟨tg, ⟨htgL, htagg4 tg (htagg3 tg (htagg2 tg htg))⟩, htgQ⟩
          obtain ⟨tgs, hdtg, hqtg⟩ := forall₂_factor hforQs4
          have halign0 : List.Forall₂
              (fun L tg => tg.L = L ∧ tg ∈ st4.taggs)
              ((List.range Λ).map fun d => (Ls[d]?).getD []) tgs :=
            forall₂_map_left (fun d => (Ls[d]?).getD [])
              (fun _ _ h => h) hdtg
          have hLsEq :
              (List.range Λ).map (fun d => (Ls[d]?).getD []) = Ls := by
            apply List.ext_getElem
            · simp [hLsLen]
            · intro i h1 h2
              simp [List.getElem?_eq_getElem h2]
          rw [hLsEq] at halign0
          have hpkDeepIdx : pk1 ∈ (Ls[Ls.length - 1]?).getD [] := by
            simpa [List.getLast?_eq_getElem?] using hpkDeep
          have hchainProp : ∀ d < Ls.length - 1,
              (Ls[d]?.getD [])[honestIdxs[d]?.getD 0]? = Qs[d + 1]? := by
            simpa [signPrimeChainOK] using hchain'.2
          have hnested4 : NestedTaggs pk1 st4.taggs Ls tgs := by
            refine ⟨halign0, hpkDeepIdx, ?_⟩
            intro d hd
            have hdNextLs : d + 1 < Ls.length := by omega
            have hdNextTgs : d + 1 < tgs.length := by
              rw [← halign0.length_eq]
              exact hdNextLs
            have hdNextQs : d + 1 < Qs.length := by
              rw [hQsLen]
              rw [hLsLen] at hdNextLs
              exact hdNextLs
            have hqRel := hqtg.get hdNextTgs hdNextQs
            have hqSome :
                Qs[d + 1]? = some (tgs[d + 1]).Q := by
              rw [List.getElem?_eq_getElem hdNextQs]
              exact congrArg some hqRel.symm
            have hm := List.mem_of_getElem? ((hchainProp d hd).trans hqSome)
            simpa [List.getElem?_eq_getElem hdNextTgs] using hm
          refine ⟨?_, hreps4eq⟩
          refine
            { xs_len := hinv4.xs_len
              aomdl_xs := hinv4.aomdl_xs
              aomdl_aborted := hinv4.aomdl_aborted
              aomdl_reps := hinv4.aomdl_reps
              reps_len := hinv4.reps_len
              slots_len := hinv4.slots_len
              budget_le := hinv4.budget_le
              aomdl_count := hinv4.aomdl_count
              slots_dlog := hinv4.slots_dlog
              slots_future := hinv4.slots_future
              s_nodup := by
                dsimp only
                rw [hS4eq]
                exact hinv.s_nodup.sublist (List.filter_sublist.map _)
              s'_nodup := by
                dsimp only
                rw [hS'4eq, List.map_cons]
                exact List.nodup_cons.mpr ⟨hopenInv.2.1, hinv.s'_nodup⟩
              slot_nodup := by
                dsimp only
                rw [hS4eq, hS'4eq]
                exact nodup_move_slot
                  (fun x : OpenRedSession E => x.slot)
                  (fun x : PrimedRedSession n E M => x.slot)
                  st.S st.S' sidFound openS primed hinv.s_nodup hinv.slot_nodup hmemS rfl
              s_inv := fun p hp => by
                dsimp only at hp ⊢
                rw [hS4eq, List.mem_filter, decide_eq_true_eq] at hp
                obtain ⟨hpS, hpNe⟩ := hp
                obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv.s_inv p hpS
                rw [hused4eq, hS'4eq, hnext4eq, hslots4eq]
                refine ⟨h1, ?_, h3, h4, h5, h6⟩
                rw [List.map_cons, List.mem_cons]
                rintro (rfl | hm)
                · exact hpNe rfl
                · exact h2 hm
              s'_inv := fun p hp => by
                dsimp only at hp ⊢
                rcases List.mem_cons.mp hp with rfl | hpOld
                · dsimp only
                  rw [hused4eq, hnext4eq, hslots4eq]
                  refine ⟨hopenInv.1, hopenInv.2.2.1, hopenInv.2.2.2.1,
                    ?_, ⟨tgs, hnested4⟩, hQ0, rfl, rfl, List.mem_cons_self,
                    List.mem_cons_self, ?_, ?_, hinHsig4, hlkHsig4⟩
                  · simpa [pk1, Xs] using hpkDeep
                  · refine ⟨tg0, htg0', ?_, htg0Q⟩
                    rw [List.head?_eq_getElem?]
                    simpa [primed, hΛpos'] using htg0L
                  · refine ⟨tn0, htn0', htnxQ, htnM, heffR, ?_⟩
                    obtain ⟨tis, htisLen, htisMem, htisMap, htisMatch⟩ :=
                      mapM_redQueryHnonInt_tis C
                        (fun j => ((outs[j + 1]?).getD ⟨0, 0⟩ |>.R1,
                          (outs[j + 1]?).getD ⟨0, 0⟩ |>.R2, (Qs[j + 1]?).getD 0))
                        (List.range (Λ - 1)) hinv1 hm2
                    have htisLen' : tis.length = primed.tree.length - 1 := by
                      simpa [primed, List.length_range, hLsLen] using htisLen
                    have htisMem4 : ∀ ti ∈ tis, ti ∈ st4.tnonInts := by
                      intro ti hti
                      rw [htnI4, htnI3]
                      exact htisMem ti hti
                    have htisProd : primed.bCheck = tn0.b * (tis.map (·.b)).prod := by
                      simp [primed, htnB, htisMap]
                    refine ⟨tis, htisLen', htisMem4, htisProd, tgs, hnested4, ?_⟩
                    intro d hd
                    have hdRange : d < (List.range (Λ - 1)).length := by
                      simpa [htisLen] using hd
                    obtain ⟨ti, j, htiAt, hjAt, hxQi⟩ := htisMatch d hdRange
                    have hjEq : j = d := by
                      have hlt : d < Λ - 1 := by simpa [List.length_range] using hdRange
                      rw [List.getElem?_range hlt] at hjAt
                      exact Option.some.inj hjAt.symm
                    rw [hjEq] at hxQi
                    have hdNextTgs : d + 1 < tgs.length := by
                      have := halign0.length_eq
                      have hlt : d < Λ - 1 := by simpa [List.length_range] using hdRange
                      omega
                    have hdNextQs : d + 1 < Qs.length := by
                      have hlt : d < Λ - 1 := by simpa [List.length_range] using hdRange
                      rw [hQsLen]; omega
                    have hqRel := hqtg.get hdNextTgs hdNextQs
                    refine ⟨ti, tgs[d + 1], htiAt, List.getElem?_eq_getElem hdNextTgs, ?_, ?_⟩
                    · have hqRel' : tgs[d + 1].Q = Qs[d + 1] := by simpa using hqRel
                      rw [hqRel']
                      exact hQall Qs[d + 1] (List.getElem_mem hdNextQs)
                    · have hxQi' : C.x ti.Q = C.x Qs[d + 1] := by
                        simpa [List.getElem?_eq_getElem hdNextQs] using hxQi
                      exact hxQi'.trans (congrArg C.x hqRel.symm)
                · rw [hS'4eq] at hpOld
                  have hpOld4 : p ∈ st4.S' := hS'4eq.symm ▸ hpOld
                  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9,
                    h10, h11, h12, h13, h14⟩ := hinv4.s'_inv p hpOld4
                  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
                    List.mem_cons_of_mem _ h9, List.mem_cons_of_mem _ h10,
                    h11, h12, h13, h14⟩
              hagg_nodup := hinv4.hagg_nodup
              hagg_taggs := hinv4.hagg_taggs
              tagg_nodup_all := hinv4.tagg_nodup_all
              tagg_eval := hinv4.tagg_eval
              hnonInt_nodup := hinv4.hnonInt_nodup
              hnonInt_tnonInts := hinv4.hnonInt_tnonInts
              hnon_nodup := hinv4.hnon_nodup
              hnon_tnons := hinv4.hnon_tnons
              hsig_nodup_all := hinv4.hsig_nodup_all
              hsig_tsigs := hinv4.hsig_tsigs
              tsig_eval := hinv4.tsig_eval
              guard_inv := fun hb => guardInv_cons_signed C (hinv4.guard_inv hb) }
        · have hbadChain :
              (!(decide (∀ Q ∈ Qs, Q ≠ 0) && signPrimeChainOK honestIdxs Ls Qs)) =
                true := by
            simp [hchain]
          simp only [hbadChain, ↓reduceIte, StateT.run_pure, support_pure,
            Set.mem_singleton_iff, Prod.mk.injEq] at hmem1
          exact ⟨hmem1.2 ▸ hinv1, hmem1.2 ▸ hreps1⟩
      · have hbadShape :
            (!signPrimeShapeOK (n := n) pk1 sizes honestIdxs Ls) = true := by
          simp [hshape]
        simp only [hbadShape, ↓reduceIte, StateT.run_pure, support_pure,
          Set.mem_singleton_iff, Prod.mk.injEq] at hmem
        exact ⟨hmem.2 ▸ hinv, hmem.2 ▸ rfl⟩

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem countP_set_some {α : Type} (slots : List (Option α)) (j : ℕ) (v : α)
    (hj : j < slots.length) (hnone : (slots[j]?).getD none = none) :
    ∀ (l : List ℕ), l.Nodup → j ∈ l →
      l.countP (fun k => (((slots.set j (some v))[k]?).getD none).isSome) =
        l.countP (fun k => ((slots[k]?).getD none).isSome) + 1
  | [], _, hmem => by cases hmem
  | k :: ks, hnd, hmem => by
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with hjk | hmemKs
    · subst hjk
      have hcongr : ks.countP (fun m => (((slots.set j (some v))[m]?).getD none).isSome) =
          ks.countP (fun m => ((slots[m]?).getD none).isSome) := by
        apply List.countP_congr
        intro m hm
        have hne : j ≠ m := fun heq => hnd.1 (heq ▸ hm)
        rw [List.getElem?_set_ne hne]
      have hsetSelf : ((slots.set j (some v))[j]?).getD none = some v := by
        rw [List.getElem?_set_self hj]
        rfl
      simp [hsetSelf, hnone, hcongr]
    · have hne : j ≠ k := fun heq => hnd.1 (heq ▸ hmemKs)
      simp only [List.countP_cons, List.getElem?_set_ne hne,
        countP_set_some slots j v hj hnone ks hnd.2 hmemKs]
      omega

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem distinct_slot_of_nodup_s' {α : Type} (f : α → ℕ) :
    ∀ (S' : List (ℕ × α)) (sid1 sid2 : ℕ) (x1 x2 : α),
      (S'.map Prod.fst).Nodup →
      (S'.map (f ∘ Prod.snd)).Nodup →
      (sid1, x1) ∈ S' → (sid2, x2) ∈ S' → sid1 ≠ sid2 →
      f x1 ≠ f x2
  | [], _, _, _, _, _, _, h1, _, _ => by cases h1
  | p :: S', sid1, sid2, x1, x2, hnd1, hnd2, h1, h2, hne => by
    rw [List.map_cons, List.nodup_cons] at hnd1 hnd2
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with hEq | h2'
      · exact (hne (Prod.mk.inj hEq).1.symm).elim
      · intro hfEq
        have hm : (f ∘ Prod.snd) (sid1, x1) ∈ S'.map (f ∘ Prod.snd) := by
          change f x1 ∈ _
          rw [hfEq]
          exact List.mem_map.mpr ⟨(sid2, x2), h2', rfl⟩
        exact hnd2.1 hm
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · intro hfEq
        have hm : (f ∘ Prod.snd) (sid2, x2) ∈ S'.map (f ∘ Prod.snd) := by
          change f x2 ∈ _
          rw [← hfEq]
          exact List.mem_map.mpr ⟨(sid1, x1), h1', rfl⟩
        exact hnd2.1 hm
      · exact distinct_slot_of_nodup_s' f S' sid1 sid2 x1 x2
          hnd1.2 hnd2.2 h1' h2' hne

/-- `redOracleSign''` preserves `RedInv` and the algebraic representation list. -/
theorem redOracleSign''_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt aomdlSt' : InteractiveState n}
    {sid : ℕ} {res : Option (ZMod n)}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hmem : ((res, st'), aomdlSt') ∈ support
      ((simulateQ (aomdlHandler C)
        ((redOracleSign'' C qS (((xs.map C.mulG)[0]?).getD 0) sid).run st)).run aomdlSt)) :
    RedInv C qS xs budget st' aomdlSt' ∧ st'.reps = st.reps := by
  set Xs := xs.map C.mulG
  set pk1 := (Xs[0]?).getD 0
  unfold redOracleSign'' at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.S'.find? (fun p => decide (p.1 = sid)) with
  | none =>
    rw [hfind] at hmem
    simp only [StateT.run_pure, simulateQ_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨⟨rfl, hst'⟩, haomdl'⟩ := hmem
    rw [hst', haomdl']
    exact ⟨hinv, rfl⟩
  | some pairS' =>
    rcases pairS' with ⟨sidFound, primed⟩
    rw [hfind] at hmem
    have hmemS' := List.mem_of_find?_eq_some hfind
    have hsidEq : sidFound = sid :=
      of_decide_eq_true
        (List.find?_some
          (p := fun p : ℕ × PrimedRedSession n E M => decide (p.1 = sid)) hfind)
    subst sidFound
    have hs' := hinv.s'_inv (sid, primed) hmemS'
    dsimp only at hs'
    obtain ⟨_, hslotNext, hslotNone, _, ⟨tgs, hnested⟩,
      hctxQ0, hgacc1, _, hQmem, hbprod,
      ⟨tg, htg, htgL, htgQ⟩,
      ⟨tn, htn, htnxQ, htnM, heffR, ⟨tis, htisLen, htisMem, htisProd, tgs', hnest', htisMatch⟩⟩, hinHsig, hlkHsig⟩ := hs'
    have hslotLt : primed.slot < qS := by
      have := hinv.budget_le
      omega
    have hslotLen : primed.slot < st.slots.length := hinv.slots_len ▸ hslotLt
    set aProd := ((List.range primed.tree.length).map fun d =>
      aggCoefOf st.hagg ((primed.tree[d]?).getD [])
        (honestKeyAt st.hagg pk1 primed.tree d)).prod
    set g := gOf C primed.ctx
    set evenR := C.hasEvenY primed.R
    set r := embedPartialSignRep qS primed.slot primed.bCheck primed.c
      aProd g primed.ctx.gacc evenR
    set eq : SessionEq n :=
      ⟨primed.bCheck, primed.c, aProd, g, primed.ctx.gacc, evenR,
        r.dlog aomdlSt.xs⟩
    have hcountStep := countP_set_some st.slots primed.slot eq hslotLen hslotNone
      (List.range qS) List.nodup_range (List.mem_range.mpr hslotLt)
    have hrLen : r.betas.length = aomdlSt.xs.length := by
      simp [r, hinv.aomdl_xs, hinv.xs_len]
    have hdlogSim :
        (simulateQ (aomdlHandler C) (queryDLog (E := E) r)).run aomdlSt =
          pure (some (r.dlog aomdlSt.xs),
            { aomdlSt with reps := aomdlSt.reps ++ [r] }) := by
      simp [queryDLog, aomdlHandler, oracleDLog, hrLen, StateT.run_bind,
        StateT.run_get, StateT.run_set, StateT.run_map]
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc,
      pure_bind, simulateQ_bind] at hmem
    rw [hdlogSim, pure_bind] at hmem
    simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
      simulateQ_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨⟨_, hst'⟩, haomdl'⟩ := hmem
    rw [hst', haomdl']
    have haEq : aProd = nestedAProd pk1 tgs := by
      symm
      exact nestedAProd_eq_haggProduct pk1 st.hagg st.taggs primed.tree tgs
        hnested (fun tg htgMem => by
          obtain ⟨_, _, hcoefs, hQ, _⟩ := hinv.tagg_eval tg htgMem
          exact ⟨hcoefs, hQ⟩)
    have hgEq : g = signCoeff (C.hasEvenY tg.Q) := by
      unfold g gOf signCoeff
      rw [htgQ]
    have hhead : primed.tree.head? = some tg.L := by
      have htreePos : 0 < primed.tree.length := by
        by_contra hnot
        have hz : primed.tree.length = 0 := Nat.eq_zero_of_not_pos hnot
        have hdeep := hnested.deepest
        simp [hz] at hdeep
      have hheadSome : primed.tree.head? = some primed.tree[0] := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem htreePos]
      have htgHead : tg.L = primed.tree[0] := by
        simpa [hheadSome] using htgL
      exact hheadSome.trans (congrArg some htgHead.symm)
    refine ⟨?_, rfl⟩
    refine
      { xs_len := hinv.xs_len
        aomdl_xs := hinv.aomdl_xs
        aomdl_aborted := hinv.aomdl_aborted
        aomdl_reps := fun r' hr' => by
          rcases List.mem_append.mp hr' with hrOld | hrNew
          · exact hinv.aomdl_reps r' hrOld
          · simp only [List.mem_singleton] at hrNew
            subst hrNew
            simp [r]
        reps_len := hinv.reps_len
        slots_len := by simp [hinv.slots_len]
        budget_le := hinv.budget_le
        aomdl_count := by
          dsimp only
          rw [List.length_append, List.length_singleton, hcountStep, hinv.aomdl_count]
        slots_dlog := fun j hj eq' hs => by
          dsimp only at hs
          by_cases hjeq : primed.slot = j
          · subst hjeq
            rw [List.getElem?_set_self hslotLen] at hs
            simp only [Option.getD_some, Option.some.injEq] at hs
            subst hs
            rw [← hinv.aomdl_xs]
            rfl
          · rw [List.getElem?_set_ne hjeq] at hs
            exact hinv.slots_dlog j hj eq' hs
        slots_future := fun k hk => by
          dsimp only at hk ⊢
          have hne : primed.slot ≠ k := by omega
          rw [List.getElem?_set_ne hne]
          exact hinv.slots_future k hk
        s_nodup := hinv.s_nodup
        s'_nodup := hinv.s'_nodup.sublist (List.filter_sublist.map _)
        slot_nodup := by
          dsimp only
          have hsub :
              ((st.S'.filter (fun p => decide (p.1 ≠ sid))).map (·.2.slot)).Sublist
                (st.S'.map (·.2.slot)) :=
            List.filter_sublist.map _
          exact hinv.slot_nodup.sublist
            (List.Sublist.append (List.Sublist.refl _) hsub)
        s_inv := fun p hp => by
          dsimp only at hp ⊢
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv.s_inv p hp
          have hdisj := (List.nodup_append.mp hinv.slot_nodup).2.2
          have hslNe : primed.slot ≠ p.2.slot := by
            intro heq
            exact hdisj p.2.slot (List.mem_map.mpr ⟨p, hp, rfl⟩)
              primed.slot (List.mem_map.mpr ⟨(sid, primed), hmemS', rfl⟩) heq.symm
          refine ⟨h1, ?_, h3, ?_, h5, h6⟩
          · intro hm
            rw [List.mem_map] at hm
            obtain ⟨q, hq, hqEq⟩ := hm
            exact h2 (List.mem_map.mpr ⟨q, (List.mem_filter.mp hq).1, hqEq⟩)
          · rw [List.getElem?_set_ne hslNe]
            exact h4
        s'_inv := fun p hp => by
          dsimp only at hp ⊢
          rw [List.mem_filter, decide_eq_true_eq] at hp
          obtain ⟨hpS', hpNe⟩ := hp
          obtain ⟨h1, h2, h3, rest⟩ := hinv.s'_inv p hpS'
          have hndS'Slot :
              (st.S'.map ((fun x : PrimedRedSession n E M => x.slot) ∘
                Prod.snd)).Nodup :=
            (List.nodup_append.mp hinv.slot_nodup).2.1
          have hslNe : primed.slot ≠ p.2.slot :=
            distinct_slot_of_nodup_s' (·.slot) st.S' sid p.1 primed p.2
              hinv.s'_nodup hndS'Slot hmemS' hpS' (Ne.symm hpNe)
          rw [List.getElem?_set_ne hslNe]
          exact ⟨h1, h2, h3, rest⟩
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
        guard_inv := fun hb => by
          dsimp only at hb ⊢
          have hgInv := hinv.guard_inv hb
          refine { hgInv with slots_ok := ?_ }
          intro j hj eq' hs
          by_cases hjeq : primed.slot = j
          · subst hjeq
            rw [List.getElem?_set_self hslotLen] at hs
            simp only [Option.getD_some, Option.some.injEq] at hs
            subst hs
            refine ⟨tg, htg, tn, htn, primed.tree, tgs, ?_, hhead, hnested,
              ?_, ?_, hbprod, ⟨tis, htisLen, htisMem, htisProd, ?_⟩, haEq, hgEq, hgacc1,
              heffR ▸ rfl, ?_, ?_⟩
            · rw [htnM]
              exact hQmem
            · rw [htgQ]
              exact hctxQ0
            · rw [htgQ]
              exact htnxQ.symm
            · have hteq : tgs' = tgs := NestedTaggs.tgs_eq hinv.tagg_nodup_all hnest' hnested
              rw [← hteq]
              exact htisMatch
            · rw [heffR, htgQ, htnM]
              exact hinHsig
            · rw [heffR, htgQ, htnM]
              exact hlkHsig
          · rw [List.getElem?_set_ne hjeq] at hs
            exact hgInv.slots_ok j hj eq' hs }

/-- Simulating `liftRedProb m` under `aomdlHandler C` runs `m.run st` in `ProbComp`
and leaves `aomdlSt` unchanged. -/
@[simp] private theorem simulate_liftRedProb {α : Type}
    (m : StateT (RedState n E X M) ProbComp α)
    (st : RedState n E X M) (aomdlSt : InteractiveState n) :
    (simulateQ (aomdlHandler C) ((liftRedProb m).run st)).run aomdlSt =
      (·, aomdlSt) <$> m.run st :=
  Taproot.MuSig2EUF.Reduction.simulate_liftComp_aomdl C (m.run st) aomdlSt

private theorem mem_support_liftRedProb_plainReply {α : Type}
    (mx : StateT (RedState n E X M) ProbComp α)
    (st st' : RedState n E X M) (aomdlSt aomdlSt' : InteractiveState n)
    (reply : Message α (AGM.Group n E))
    (hmem : ((reply, st'), aomdlSt') ∈ support
      ((simulateQ (aomdlHandler C)
        ((liftRedProb (do let v ← mx; pure (plainReply v))).run st)).run aomdlSt)) :
    aomdlSt' = aomdlSt ∧ ∃ v, reply = plainReply v ∧ (v, st') ∈ support (mx.run st) := by
  rw [simulate_liftRedProb, bind_pure_comp, StateT.run_map, support_map] at hmem
  obtain ⟨⟨repMid, stMid⟩, h1, hEq⟩ := hmem
  rw [support_map] at h1
  obtain ⟨⟨v, stInner⟩, hm, hEq1⟩ := h1
  simp only [Prod.mk.injEq] at hEq hEq1
  obtain ⟨⟨hrep, hst⟩, haomdl⟩ := hEq
  obtain ⟨hrep1, hst1⟩ := hEq1
  exact ⟨haomdl.symm, v, hrep.symm.trans hrep1.symm, hst1.trans hst ▸ hm⟩

/-- Single-query soundness of `redHandler` under `aomdlHandler C`. -/
theorem redHandler_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt aomdlSt' : InteractiveState n}
    {q : Explained (ZMod n) (Request M) (AGM.Group n E)}
    {reply : Message (Reply n M q.value.data) (AGM.Group n E)}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hq : q.Valid (AGM.representedBasis C (xs.map C.mulG) st.reps))
    (hbud : ¬ (isSignQuery q = true) ∨ 0 < budget)
    (hmem : ((reply, st'), aomdlSt') ∈ support
      ((simulateQ (aomdlHandler C)
        ((redHandler C qS (xs.map C.mulG) q).run st)).run aomdlSt)) :
    RedInv C qS xs (if isSignQuery q = true then budget - 1 else budget) st' aomdlSt' ∧
      AGM.representedBasis C (xs.map C.mulG) st'.reps =
        extend (AGM.representedBasis C (xs.map C.mulG) st.reps) reply.groups := by
  rcases q with ⟨⟨req, groups⟩, coeffs⟩
  cases req with
  | random k =>
    simp only [isSignQuery, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Reply] at reply hmem
    change _ ∈ support ((simulateQ (aomdlHandler C)
      ((liftRedProb (do
          let v ← (monadLift (unifSpec.query k) :
            StateT (RedState n E X M) ProbComp (Fin (k + 1)))
          pure (plainReply v))).run st)).run aomdlSt) at hmem
    obtain ⟨haomdl, v, hrep, hm⟩ :=
      mem_support_liftRedProb_plainReply C _ st st' aomdlSt aomdlSt' reply hmem
    have hm' : (v, st') ∈ support
        (do
          let a ← (unifSpec.query k : ProbComp (Fin (k + 1)))
          pure (a, st)) := hm
    rw [mem_support_bind_iff] at hm'
    obtain ⟨u, _, hstEq⟩ := hm'
    simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hstEq
    rw [hstEq.2, haomdl, hrep]
    exact ⟨hinv, by funext u; simp [extend, plainReply]⟩
  | hagg arity =>
    simp only [isSignQuery, Bool.false_eq_true, ↓reduceIte]
    simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_get,
      pure_bind, StateT.run_pure, support_map] at hmem
    obtain ⟨⟨repMid, stMid⟩, hm0, hEq⟩ := hmem
    change (repMid, stMid) ∈ support (_ >>= _) at hm0
    rw [mem_support_bind_iff] at hm0
    obtain ⟨⟨v, stInner⟩, hm', hEq'⟩ := hm0
    simp only [support_pure, Set.mem_singleton_iff] at hEq'
    dsimp only at hEq hEq'
    rcases hEq' with ⟨rfl, rfl⟩
    rcases hEq with ⟨⟨hrep, rfl⟩, rfl⟩
    set L := (List.range arity).map fun k => (((groups ())[k + 1]?).getD 0).val
    set rL := (List.range arity).map fun k =>
      AGM.flattenAt (2 * qS + 1) st.reps ⟨⟨Request.hagg arity, groups⟩, coeffs⟩ (k + 1)
    have hrLen : ∀ k < L.length,
        ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).betas.length = 2 * qS + 1 := by
      intro k hk; simp [L] at hk; simp [rL, hk]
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
      simp [rL, L, hk, hf]
    obtain ⟨hinv', hreps'⟩ := redOracleHagg_spec C hinv hrLen hrEval hm'
    exact ⟨hinv', by rw [hreps']; funext u; simp [extend, plainReply]⟩
  | hnonInt =>
    simp only [isSignQuery, Bool.false_eq_true, ↓reduceIte]
    simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_pure,
      support_map] at hmem
    obtain ⟨⟨repMid, stMid⟩, hm0, hEq⟩ := hmem
    change (repMid, stMid) ∈ support (_ >>= _) at hm0
    rw [mem_support_bind_iff] at hm0
    obtain ⟨⟨b, stInner⟩, hm, hEq'⟩ := hm0
    simp only [support_pure, Set.mem_singleton_iff] at hEq'
    dsimp only at hEq hEq'
    rcases hEq' with ⟨rfl, rfl⟩
    rcases hEq with ⟨⟨rfl, rfl⟩, rfl⟩
    obtain ⟨hinv', hreps'⟩ := redOracleHnonInt_spec C hinv hm
    exact ⟨hinv', by rw [hreps']; funext u; simp [extend, plainReply]⟩
  | hnon m =>
    simp only [isSignQuery, Bool.false_eq_true, ↓reduceIte]
    simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_pure,
      support_map] at hmem
    obtain ⟨⟨repMid, stMid⟩, hm0, hEq⟩ := hmem
    change (repMid, stMid) ∈ support (_ >>= _) at hm0
    rw [mem_support_bind_iff] at hm0
    obtain ⟨⟨b, stInner⟩, hm, hEq'⟩ := hm0
    simp only [support_pure, Set.mem_singleton_iff] at hEq'
    dsimp only at hEq hEq'
    rcases hEq' with ⟨rfl, rfl⟩
    rcases hEq with ⟨⟨rfl, rfl⟩, rfl⟩
    obtain ⟨hinv', hreps'⟩ := redOracleHnon_spec C hinv hm
    exact ⟨hinv', by rw [hreps']; funext u; simp [extend, plainReply]⟩
  | hsig m =>
    simp only [isSignQuery, Bool.false_eq_true, ↓reduceIte]
    simp only [redHandler, simulate_liftRedProb, StateT.run_bind, StateT.run_get,
      pure_bind, StateT.run_pure, support_map] at hmem
    obtain ⟨⟨repMid, stMid⟩, hm0, hEq⟩ := hmem
    change (repMid, stMid) ∈ support (_ >>= _) at hm0
    rw [mem_support_bind_iff] at hm0
    obtain ⟨⟨c, stInner⟩, hm', hEq'⟩ := hm0
    simp only [support_pure, Set.mem_singleton_iff] at hEq'
    dsimp only at hEq hEq'
    rcases hEq' with ⟨rfl, rfl⟩
    rcases hEq with ⟨⟨rfl, rfl⟩, rfl⟩
    have hreps' : ∀ r ∈ st.reps, r.betas.length = xs.length := by
      rw [hinv.xs_len]; exact hinv.reps_len
    have hf := AGM.eval_flattenAt C xs st.reps hreps'
      ⟨⟨Request.hsig m, groups⟩, coeffs⟩ hq 0
    rw [hinv.xs_len] at hf
    obtain ⟨hinv', hrEq⟩ := redOracleHsig_spec C hinv (by simp) hf hm'
    exact ⟨hinv', by rw [hrEq]; funext u; simp [extend, plainReply]⟩
  | sign sid =>
    have hbPos : 0 < budget := hbud.resolve_left (by simp [isSignQuery])
    simp only [isSignQuery, ↓reduceIte]
    dsimp only [Reply] at reply hmem
    change _ ∈ support ((simulateQ (aomdlHandler C)
        ((liftRedProb (redOracleSign qS (xs.map C.mulG) sid)).run st)).run aomdlSt) at hmem
    rw [simulate_liftRedProb, support_map] at hmem
    obtain ⟨⟨repMid, stMid⟩, hm, hEq⟩ := hmem
    dsimp only at hEq
    rcases hEq with ⟨⟨rfl, rfl⟩, rfl⟩
    exact redOracleSign_spec C hinv hbPos hm
  | sign' sid m sizes honestIdxs =>
    simp only [isSignQuery, Bool.false_eq_true, ↓reduceIte]
    dsimp only [redHandler, Reply] at reply hmem
    obtain ⟨haomdl, res, hrep, hm⟩ :=
      mem_support_liftRedProb_plainReply C _ st st' aomdlSt aomdlSt' reply hmem
    obtain ⟨hinv', hrEq⟩ := redOracleSign'_spec C hinv hq hm
    rw [haomdl, hrep]
    exact ⟨hinv', by rw [hrEq]; funext u; simp [extend, plainReply]⟩
  | sign'' sid =>
    simp only [isSignQuery, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Reply] at reply hmem
    change _ ∈ support ((simulateQ (aomdlHandler C)
      (((do
          let res ← redOracleSign'' C qS (((xs.map C.mulG)[0]?).getD 0) sid
          pure (plainReply res)).run st))).run aomdlSt) at hmem
    rw [bind_pure_comp, StateT.run_map, simulateQ_map, StateT.run_map, support_map] at hmem
    obtain ⟨⟨⟨res, stMid⟩, aomdlMid⟩, hm, hEq⟩ := hmem
    dsimp only at hEq
    rcases hEq with ⟨⟨rfl, rfl⟩, rfl⟩
    obtain ⟨hinv', hrEq⟩ := redOracleSign''_spec C hinv hm
    exact ⟨hinv', by rw [hrEq]; funext u; simp [extend, plainReply]⟩

/-- Multi-step simulation soundness over `program` by `OracleComp.inductionOn`. -/
theorem simulate_redHandler_spec {qS : ℕ} {xs : List (ZMod n)}
    (program : OracleComp (explainedSpec (ZMod n) (AGM.Group n E) (Request M) (Reply n M))
      (Explained (ZMod n) (M × ZMod n × List ℕ) (AGM.Group n E)))
    {budget : ℕ} {st st' : RedState n E X M} {aomdlSt aomdlSt' : InteractiveState n}
    {out : Explained (ZMod n) (M × ZMod n × List ℕ) (AGM.Group n E)}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (halg : IsAlgebraic (AGM.representedBasis C (xs.map C.mulG) st.reps) program)
    (hbud : IsQueryBoundP program (fun q => isSignQuery q = true) budget)
    (hmem : ((out, st'), aomdlSt') ∈ support
      ((simulateQ (aomdlHandler C)
        ((simulateQ (redHandler C qS (xs.map C.mulG)) program).run st)).run aomdlSt)) :
    (∃ b', RedInv C qS xs b' st' aomdlSt') ∧
      out.Valid (AGM.representedBasis C (xs.map C.mulG) st'.reps) := by
  induction program using OracleComp.inductionOn
      generalizing budget st st' aomdlSt aomdlSt' out with
  | pure val =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    rcases hmem with ⟨⟨rfl, rfl⟩, rfl⟩
    exact ⟨⟨budget, hinv⟩, halg⟩
  | query_bind q next ih =>
    obtain ⟨hq, hnextAlg⟩ := (isAlgebraic_query _ _ _).mp halg
    rw [isQueryBoundP_query_bind_iff] at hbud
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      mem_support_bind_iff] at hmem
    obtain ⟨⟨⟨reply, stMid⟩, aomdlMid⟩, hstepMem, htailMem⟩ := hmem
    obtain ⟨hinvMid, hbasisEq⟩ := redHandler_spec C hinv hq hbud.1 hstepMem
    exact ih reply hinvMid (by rw [hbasisEq]; exact hnextAlg reply)
      (hbud.2 reply) htailMem

end Soundness

end Taproot.NestedEUF.Reduction
