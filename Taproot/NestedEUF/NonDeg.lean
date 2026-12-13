-- Copyright (c) The Bitcoin Core developers
-- Distributed under the MIT software license, see the accompanying
-- file COPYING or http://www.opensource.org/licenses/mit-license.php.
import Taproot.NestedEUF.Guards

/-!
# Nested rank non-degeneracy (`nondeg_of_win_and_not_bad`)

Nested analogue of `Taproot.MuSig2EUF.Guards.nondeg_of_win_and_not_bad`
(ePrint 2026/223, pp. 44 to 47). The conclusion is the unchanged flat
`Extraction.NonDeg` predicate on the recorded forgery representation, so the flat
`postForgeSolve` applies as is.

This module proves `nondeg_of_win_and_not_bad` for arbitrary signing-tree depth `Λ ≥ 1`,
with `nondeg_of_win_and_not_bad_depth_one` and `nondeg_of_win_and_not_bad_depth_le_two`
as corollaries.
-/

namespace Taproot.NestedEUF.Guards

open Curve BIP340 MuSig2
open AOMDL (AlgRep)
open Taproot.MuSig2EUF (HsigDom)
open Taproot.MuSig2EUF.Extraction
  (SessionEq signCoeff signCoeff_sq forgeRep delta0 deltaSlot NonDeg)
open Taproot.MuSig2EUF.Guards (LinForm lookupTbl inTbl)

section NonDeg

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

omit [Fact n.Prime] in
private theorem taggs_find?_eq_some {taggs : List (TaggEntry n E)}
    {tg : TaggEntry n E} {Q : E}
    (htaggInj : ∀ tg1 ∈ taggs, ∀ tg2 ∈ taggs,
      tg1.Q ≠ 0 → tg2.Q ≠ 0 → C.x tg1.Q = C.x tg2.Q → tg1 = tg2)
    (htg : tg ∈ taggs) (hq0 : tg.Q ≠ 0) (hxeq : C.x tg.Q = C.x Q) :
    taggs.find? (fun t => decide (t.Q ≠ 0 ∧ C.x t.Q = C.x Q)) = some tg := by
  induction taggs with
  | nil => cases htg
  | cons hd tl ih =>
    simp only [List.find?_cons]
    rcases List.mem_cons.mp htg with rfl | htl
    · simp [hq0, hxeq]
    · by_cases hhd : hd.Q ≠ 0 ∧ C.x hd.Q = C.x Q
      · have heqTg := htaggInj hd List.mem_cons_self tg
          (List.mem_cons_of_mem _ htl) hhd.1 hq0 (hhd.2.trans hxeq.symm)
        subst heqTg
        simp [hhd]
      · simp only [decide_eq_false hhd]
        exact ih (fun a ha b hb => htaggInj a (List.mem_cons_of_mem _ ha)
          b (List.mem_cons_of_mem _ hb)) htl

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem exists_sublist_perm_of_nodup {α : Type} :
    ∀ (l tis : List α), tis.Nodup → (∀ x ∈ tis, x ∈ l) →
      ∃ S ∈ l.sublists, S.Perm tis
  | [], tis, _, hsub => by
      cases tis with
      | nil => exact ⟨[], by simp, List.Perm.refl _⟩
      | cons a _ => exact absurd (hsub a List.mem_cons_self) (by simp)
  | a :: tl, tis, hnd, hsub => by
      classical
      by_cases ha : a ∈ tis
      · have hnd' : (tis.erase a).Nodup := hnd.erase a
        have hsub' : ∀ x ∈ tis.erase a, x ∈ tl := by
          intro x hx
          have hne : x ≠ a := fun h => by
            subst h
            exact (List.Nodup.mem_erase_iff hnd).mp hx |>.1 rfl
          rcases List.mem_cons.mp (hsub x (List.mem_of_mem_erase hx)) with rfl | htl
          · exact (hne rfl).elim
          · exact htl
        obtain ⟨S', hS', hperm'⟩ := exists_sublist_perm_of_nodup tl (tis.erase a) hnd' hsub'
        refine ⟨a :: S', List.mem_sublists.mpr (List.Sublist.cons_cons a (List.mem_sublists.mp hS')), ?_⟩
        exact (hperm'.cons a).trans (List.perm_cons_erase ha).symm
      · have hsub' : ∀ x ∈ tis, x ∈ tl := by
          intro x hx
          rcases List.mem_cons.mp (hsub x hx) with rfl | htl
          · exact (ha hx).elim
          · exact htl
        obtain ⟨S, hS, hperm⟩ := exists_sublist_perm_of_nodup tl tis hnd hsub'
        exact ⟨S, List.mem_sublists.mpr (List.Sublist.cons a (List.mem_sublists.mp hS)), hperm⟩

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem filter_sublist_of_nodup {α : Type} {l s : List α} {p : α → Bool}
    (hnd : l.Nodup) (hsub : s.Sublist l)
    (hp : ∀ x ∈ l, p x = true ↔ x ∈ s) :
    l.filter p = s := by
  induction hsub with
  | slnil => simp
  | cons a hsub' ih =>
    rw [List.nodup_cons] at hnd
    have haNotIn : a ∉ _ := fun h => hnd.1 (hsub'.subset h)
    have hpa : p a = false := by
      cases h : p a with
      | false => rfl
      | true => exact (haNotIn ((hp a List.mem_cons_self).mp h)).elim
    simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte]
    exact ih hnd.2 (fun x hx => hp x (List.mem_cons_of_mem _ hx))
  | cons_cons a hsub' ih =>
    rw [List.nodup_cons] at hnd
    have hpa : p a = true := (hp a List.mem_cons_self).mpr List.mem_cons_self
    simp only [List.filter_cons, hpa, ↓reduceIte]
    congr 1
    refine ih hnd.2 (fun x hx => ?_)
    have hne : x ≠ a := fun h => hnd.1 (h ▸ hx)
    rw [hp x (List.mem_cons_of_mem _ hx)]
    simp [hne]

omit [Fact n.Prime] [DecidableEq X] [DecidableEq M] in
private theorem pairwise_sublist_of_dag :
    ∀ {taggs tgs : List (TaggEntry n E)},
      taggs.Pairwise (fun tgNew tgOld => tgNew.Q ≠ 0 → tgNew.Q ∉ tgOld.L) →
      (∀ tg ∈ taggs, tg.Q ≠ 0 → tg.Q ∉ tg.L) →
      (∀ tg ∈ tgs, tg ∈ taggs) →
      (∀ d, d + 1 < tgs.length →
        ∃ tg0 tg1, tgs[d]? = some tg0 ∧ tgs[d + 1]? = some tg1 ∧
          tg1.Q ≠ 0 ∧ tg1.Q ∈ tg0.L) →
      tgs.Sublist taggs
  | [], [], _, _, _, _ => List.Sublist.slnil
  | [], _ :: _, _, _, hmem, _ => absurd (hmem _ List.mem_cons_self) (by simp)
  | hd :: tl, [], _, _, _, _ => List.Sublist.cons hd (List.nil_sublist tl)
  | hd :: tl, tg :: rest, hdag, hnoSelf, hmem, hchain => by
      rw [List.pairwise_cons] at hdag
      have hnoSelfTl : ∀ t ∈ tl, t.Q ≠ 0 → t.Q ∉ t.L :=
        fun t ht => hnoSelf t (List.mem_cons_of_mem _ ht)
      rcases List.mem_cons.mp (hmem tg List.mem_cons_self) with rfl | htgTl
      · refine List.Sublist.cons_cons tg ?_
        have hrestTl : ∀ t ∈ rest, t ∈ tl := by
          intro t ht
          rcases List.mem_cons.mp (hmem t (List.mem_cons_of_mem _ ht)) with hEq | htl
          · subst hEq
            exfalso
            obtain ⟨k, hk, hkEq⟩ := List.getElem_of_mem ht
            have hk1 : k + 1 < (t :: rest).length := by simpa using Nat.succ_lt_succ hk
            obtain ⟨tgPrev, tgNext, hprevAt, hnextAt, hnextQ0, hnextIn⟩ := hchain k hk1
            have hnextEq : tgNext = t := by
              have h1 : (t :: rest)[k + 1]? = some rest[k] := by
                simp [List.getElem?_eq_getElem hk]
              rw [h1, Option.some.injEq] at hnextAt
              exact hnextAt.symm.trans hkEq
            subst hnextEq
            have hprevMem : tgPrev ∈ tgNext :: tl := by
              have hlt : k < (tgNext :: rest).length := by omega
              have h1 : (tgNext :: rest)[k]? = some (tgNext :: rest)[k] := List.getElem?_eq_getElem hlt
              rw [h1, Option.some.injEq] at hprevAt
              rw [← hprevAt]
              exact hmem _ (List.getElem_mem hlt)
            rcases List.mem_cons.mp hprevMem with rfl | hprevTl
            · exact hnoSelf _ List.mem_cons_self hnextQ0 hnextIn
            · exact hdag.1 tgPrev hprevTl hnextQ0 hnextIn
          · exact htl
        refine pairwise_sublist_of_dag hdag.2 hnoSelfTl hrestTl ?_
        intro d hd'
        have hd1 : d + 1 + 1 < (tg :: rest).length := by simpa using Nat.succ_lt_succ hd'
        simpa using hchain (d + 1) hd1
      · refine List.Sublist.cons hd ?_
        have hmemTl : ∀ t ∈ tg :: rest, t ∈ tl := by
          intro t ht
          rcases List.mem_cons.mp ht with rfl | hrest
          · exact htgTl
          · rcases List.mem_cons.mp (hmem t (List.mem_cons_of_mem _ hrest)) with hEq | htl
            · subst hEq
              exfalso
              obtain ⟨k, hk, hkEq⟩ := List.getElem_of_mem hrest
              have hk1 : k + 1 < (tg :: rest).length := by simpa using Nat.succ_lt_succ hk
              obtain ⟨tgPrev, tgNext, hprevAt, hnextAt, hnextQ0, hnextIn⟩ := hchain k hk1
              have hnextEq : tgNext = t := by
                have h1 : (tg :: rest)[k + 1]? = some rest[k] := by
                  simp [List.getElem?_eq_getElem hk]
                rw [h1, Option.some.injEq] at hnextAt
                exact hnextAt.symm.trans hkEq
              subst hnextEq
              have hprevMem : tgPrev ∈ tgNext :: tl := by
                have hlt : k < (tg :: rest).length := by omega
                have h1 : (tg :: rest)[k]? = some (tg :: rest)[k] := List.getElem?_eq_getElem hlt
                rw [h1, Option.some.injEq] at hprevAt
                rw [← hprevAt]
                exact hmem _ (List.getElem_mem hlt)
              rcases List.mem_cons.mp hprevMem with rfl | hprevTl
              · exact hnoSelf _ List.mem_cons_self hnextQ0 hnextIn
              · exact hdag.1 tgPrev hprevTl hnextQ0 hnextIn
            · exact htl
        exact pairwise_sublist_of_dag hdag.2 hnoSelfTl hmemTl hchain

/-- General-depth `rawLinTerms` evaluation: under `GuardInv`, `buildLinForm` matches
`delta0 qS rep slots` for signing trees of arbitrary depth `Λ ≥ 1`. -/
private theorem rawLinTerms_eval_eq_delta0_general {qS : ℕ} {pk1 : E}
    {taggs : List (TaggEntry n E)}
    {tnonInts : List (TnonIntEntry n E)}
    {tnons : List (TnonEntry n E M)}
    {tsigs : List (TsigEntry n E X M)}
    {hsig : List (HsigDom X M × ZMod n)}
    {linForms : List (LinForm (HsigDom X M) n)}
    {tprods : List (TprodEntry n)}
    {slots : List (Option (SessionEq n))}
    {signed : List (List (List E) × M)}
    {rep : AlgRep (ZMod n)} {domStar : HsigDom X M}
    (hinv : GuardInv C qS pk1 taggs tnonInts tnons tsigs hsig linForms tprods slots signed)
    (hdomNe : ∀ tg ∈ taggs, tg.Q ≠ 0 → ∀ tree m,
      (tree, m) ∈ signed → tree.head? = some tg.L →
      ∀ r, (r, C.x tg.Q, m) ≠ domStar)
    (hactive : ∀ j < qS, rep.coeff (1 + 2 * j) ≠ 0 →
      ∃ eq, (slots[j]?).getD none = some eq ∧
        rep.coeff (2 + 2 * j) - eq.b * rep.coeff (1 + 2 * j) = 0) :
    domStar ∉ (buildLinForm C pk1 qS taggs tnonInts tnons rep).keys ∧
      (buildLinForm C pk1 qS taggs tnonInts tnons rep).isResolved hsig = true ∧
      (buildLinForm C pk1 qS taggs tnonInts tnons rep).eval hsig = delta0 qS rep slots := by
  have hstep : ∀ j < qS,
      (rep.coeff (1 + 2 * j) = 0 ∧ rawLinStep C pk1 taggs tnonInts tnons rep j = none) ∨
      (∃ eq dom w, (slots[j]?).getD none = some eq ∧
        rawLinStep C pk1 taggs tnonInts tnons rep j = some (dom, w) ∧
        dom ≠ domStar ∧ inTbl hsig dom = true ∧
        w * lookupTbl hsig dom = -(rep.coeff (1 + 2 * j) * eq.d)) := by
    intro j hj
    by_cases hc1 : rep.coeff (1 + 2 * j) = 0
    · exact Or.inl ⟨hc1, by simp [rawLinStep, hc1]⟩
    · obtain ⟨eq, hs, hrat⟩ := hactive j hj hc1
      obtain ⟨tg, htg, tn, htn, tree, tgs, hsigMem, hhead, hnested, hq0, hxeq, _,
        ⟨tis, htisLen, htisMem, htisProd, htisMatch⟩, ha, hg, hgacc, hev, hin, hlk⟩ :=
        hinv.slots_ok j hj eq hs
      have hbCandEq : rep.coeff (2 + 2 * j) / rep.coeff (1 + 2 * j) = eq.b := by
        rw [div_eq_iff hc1]
        linear_combination hrat
      have hfindTg := taggs_find?_eq_some C hinv.tagg_x_inj htg hq0 hxeq
      have htreeLenPos : 0 < tree.length := by
        cases tree with
        | nil => simp at hhead
        | cons _ _ => simp
      have htgsLen : tgs.length = tree.length := hnested.aligned.length_eq.symm
      have htgsCons : ∃ tgsTail, tgs = tg :: tgsTail := by
        cases htree : tree with
        | nil => simp [htree] at hhead
        | cons L0 rest =>
          have hL0 : tg.L = L0 := by
            simp only [htree, List.head?_cons, Option.some.injEq] at hhead
            exact hhead.symm
          have hal := hnested.aligned
          rw [htree] at hal
          cases hal with
          | cons h0 hrest =>
            rename_i tg0' tgsTail
            have htgEq : tg0' = tg :=
              List.inj_on_of_nodup_map hinv.tagg_nodup h0.2 htg (h0.1.trans hL0.symm)
            exact ⟨tgsTail, by rw [htgEq]⟩
      obtain ⟨tgsTail, htgsEq⟩ := htgsCons
      have htgsMem : ∀ t ∈ tgs, t ∈ taggs := fun t ht => by
        obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem ht
        have hal := (List.forall₂_iff_get.mp hnested.aligned).2 idx (htgsLen ▸ hidx) hidx
        exact hEq ▸ hal.2
      have htgsChain : ∀ d, d + 1 < tgs.length →
          ∃ tg0 tg1, tgs[d]? = some tg0 ∧ tgs[d + 1]? = some tg1 ∧
            tg1.Q ≠ 0 ∧ tg1.Q ∈ tg0.L := by
        intro d hd1
        have hdTree : d < tree.length - 1 := by omega
        have hdTis : d < tis.length := by omega
        obtain ⟨_, tg1, _, htg1At, htg1Q0, _⟩ := htisMatch d hdTis
        have hd0 : d < tgs.length := by omega
        have hal0 := (List.forall₂_iff_get.mp hnested.aligned).2 d (htgsLen ▸ hd0) hd0
        have hch := hnested.chain d hdTree
        rw [htg1At] at hch
        simp only [Option.map_some, Option.getD_some, List.getElem?_eq_getElem (htgsLen ▸ hd0)] at hch
        refine ⟨tgs[d], tg1, List.getElem?_eq_getElem hd0, htg1At, htg1Q0, ?_⟩
        have hLeq : tgs[d].L = tree[d]'(htgsLen ▸ hd0) := by simpa using hal0.1
        rw [hLeq]; exact hch
      have htgsSub : tgs.Sublist taggs :=
        pairwise_sublist_of_dag hinv.tagg_dag hinv.tagg_no_self htgsMem htgsChain
      have htaggsNd : taggs.Nodup := List.Nodup.of_map (·.L) hinv.tagg_nodup
      have htgsNd : tgs.Nodup := htgsSub.nodup htaggsNd
      have htisNd : tis.Nodup := by
        rw [List.nodup_iff_injective_get]
        intro ⟨i, hi⟩ ⟨k, hk⟩ hik
        simp only [Fin.mk.injEq]
        obtain ⟨ti1, tg1, hti1At, htg1At, htg1Q0, hx1⟩ := htisMatch i hi
        obtain ⟨ti2, tg2, hti2At, htg2At, htg2Q0, hx2⟩ := htisMatch k hk
        have hti1Eq : tis[i] = ti1 := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hti1At)
        have hti2Eq : tis[k] = ti2 := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hti2At)
        have htiEq : ti1 = ti2 := hti1Eq.symm.trans (hik.trans hti2Eq)
        have htg1Mem : tg1 ∈ taggs := htgsMem tg1 (List.mem_of_getElem? htg1At)
        have htg2Mem : tg2 ∈ taggs := htgsMem tg2 (List.mem_of_getElem? htg2At)
        have htgEq : tg1 = tg2 := hinv.tagg_x_inj tg1 htg1Mem tg2 htg2Mem htg1Q0 htg2Q0
          (hx1.symm.trans ((congrArg (fun x => C.x x.Q) htiEq).trans hx2))
        have hi1 : i + 1 < tgs.length := by omega
        have hk1 : k + 1 < tgs.length := by omega
        have h1 : tgs[i + 1] = tg1 := Option.some.inj ((List.getElem?_eq_getElem hi1).symm.trans htg1At)
        have h2 : tgs[k + 1] = tg2 := Option.some.inj ((List.getElem?_eq_getElem hk1).symm.trans htg2At)
        have hidx := (List.nodup_iff_injective_get.mp htgsNd) (a₁ := ⟨i + 1, hi1⟩) (a₂ := ⟨k + 1, hk1⟩)
          (h1.trans (htgEq.trans h2.symm))
        simp only [Fin.mk.injEq] at hidx
        omega
      obtain ⟨S, hS, hSperm⟩ := exists_sublist_perm_of_nodup tnonInts tis htisNd htisMem
      have hSprod : sublistProd S = (tis.map (·.b)).prod := by
        unfold sublistProd
        exact (hSperm.map (·.b)).prod_eq
      have hbeqS : eq.b = tn.b * sublistProd S := by
        rw [htisProd, hSprod]
      have hfindSlot : findLinBSlot tnonInts tnons eq.b = some (tn, S) := by
        rw [hbeqS]
        exact findLinBSlot_eq_some htn hS hinv.tnon_sublists_prod_inj
      have htgsTailSub : tgsTail.Sublist taggs := by
        rw [htgsEq] at htgsSub
        exact (List.sublist_cons_self tg tgsTail).trans htgsSub
      have hfilterEq : taggs.filter (fun t =>
          S.any fun ti => decide (t.Q ≠ 0 ∧ C.x t.Q = C.x ti.Q)) = tgsTail := by
        refine filter_sublist_of_nodup htaggsNd htgsTailSub ?_
        intro t htTaggs
        rw [List.any_eq_true]
        constructor
        · rintro ⟨ti, htiS, hdec⟩
          obtain ⟨htQ0, hxEq⟩ := of_decide_eq_true hdec
          have htiTis : ti ∈ tis := hSperm.subset htiS
          obtain ⟨d, hd, htiAt⟩ := List.getElem_of_mem htiTis
          obtain ⟨ti', tg', hti'At, htg'At, htg'Q0, hx'⟩ := htisMatch d hd
          have htiEq : ti' = ti := Option.some.inj (hti'At.symm.trans ((List.getElem?_eq_getElem hd).trans (congrArg some htiAt)))
          subst htiEq
          have htg'Mem : tg' ∈ taggs := htgsMem tg' (List.mem_of_getElem? htg'At)
          have htEq : t = tg' := hinv.tagg_x_inj t htTaggs tg' htg'Mem htQ0 htg'Q0 (hxEq.trans hx')
          subst htEq
          rw [htgsEq, List.getElem?_cons_succ] at htg'At
          exact List.mem_of_getElem? htg'At
        · intro htTail
          obtain ⟨d, hd, htAt⟩ := List.getElem_of_mem htTail
          have hdTis : d < tis.length := by
            have : tgsTail.length = tree.length - 1 := by
              rw [htgsEq, List.length_cons] at htgsLen; omega
            omega
          obtain ⟨ti, tg', htiAt, htg'At, htg'Q0, hx'⟩ := htisMatch d hdTis
          have htg'Eq : tg' = t := by
            rw [htgsEq, List.getElem?_cons_succ, List.getElem?_eq_getElem hd, Option.some.injEq] at htg'At
            exact htg'At.symm.trans htAt
          subst htg'Eq
          exact ⟨ti, hSperm.symm.subset (List.mem_of_getElem? htiAt),
            decide_eq_true ⟨htg'Q0, hx'.symm⟩⟩
      refine Or.inr ⟨eq, (C.x (tn.effR C), C.x tg.Q, tn.m),
        -(rep.coeff (1 + 2 * j) *
          (signCoeff (C.hasEvenY (tn.effR C)) *
            (nestedAProd pk1 tgs * signCoeff (C.hasEvenY tg.Q)))),
        hs, ?_, ?_, hin, ?_⟩
      · simp only [rawLinStep, rawLinHonestWeight, matchedTaggOf,
          hc1, ↓reduceIte, hbCandEq, hfindSlot, hfindTg, hfilterEq, ← htgsEq]
      · exact hdomNe tg htg hq0 tree tn.m hsigMem hhead (C.x (tn.effR C))
      · rw [hlk]
        unfold SessionEq.d SessionEq.eps
        rw [ha, hg, hgacc, hev]
        ring
  have hrawMem : ∀ p ∈ rawLinTerms C pk1 qS taggs tnonInts tnons rep,
      p.1 ≠ domStar ∧ inTbl hsig p.1 = true := by
    intro p hp
    unfold rawLinTerms at hp
    rw [List.mem_filterMap] at hp
    obtain ⟨j, hj, hfn⟩ := hp
    rcases hstep j (List.mem_range.mp hj) with ⟨_, hnone⟩ |
        ⟨_, dom, w, _, hsome, hne, hin, _⟩
    · rw [hnone] at hfn; cases hfn
    · rw [hsome, Option.some.injEq] at hfn
      subst hfn
      exact ⟨hne, hin⟩
  refine ⟨?_, ?_, ?_⟩
  · exact LinForm.mkCanon_not_mem_keys_of_raw _ _ (fun p hp => (hrawMem p hp).1)
  · exact LinForm.mkCanon_isResolved_of_raw _ _ hsig (fun p hp => (hrawMem p hp).2)
  · unfold buildLinForm
    rw [LinForm.mkCanon_eval]
    have hsum :
        ((rawLinTerms C pk1 qS taggs tnonInts tnons rep).map
          (fun p => p.2 * lookupTbl hsig p.1)).sum =
        -((List.range qS).map fun j =>
          match (slots[j]?).getD none with
          | none => (0 : ZMod n)
          | some eq => rep.coeff (1 + 2 * j) * eq.d).sum := by
      have hgen : ∀ l : List ℕ, (∀ j ∈ l, j < qS) →
          ((l.filterMap (rawLinStep C pk1 taggs tnonInts tnons rep)).map
            (fun p => p.2 * lookupTbl hsig p.1)).sum =
            -(l.map fun j =>
              match (slots[j]?).getD none with
              | none => (0 : ZMod n)
              | some eq => rep.coeff (1 + 2 * j) * eq.d).sum := by
        intro l hl
        induction l with
        | nil => simp
        | cons j js ih =>
          have hj : j < qS := hl j List.mem_cons_self
          have hjs : ∀ k ∈ js, k < qS := fun k hk => hl k (List.mem_cons_of_mem _ hk)
          rcases hstep j hj with ⟨hc1, hnone⟩ | ⟨eq, dom, w, hs, hsome, _, _, hval⟩
          · simp only [List.filterMap_cons_none hnone, List.map_cons, List.sum_cons,
              ih hjs]
            cases (slots[j]?).getD none <;> simp [hc1]
          · simp only [List.filterMap_cons_some hsome, List.map_cons, List.sum_cons,
              hs, hval, ih hjs]
            ring
      exact hgen (List.range qS) (fun _ hj => List.mem_range.mp hj)
    rw [hsum]
    unfold delta0
    rw [← sub_eq_add_neg]
    congr 2

/-- Helper: extract the unique `S ∈ tnonInts.sublists` for a filled slot `j` under `GuardInv`. -/
private theorem slot_exists_sublist {qS : ℕ} {pk1 : E}
    {taggs : List (TaggEntry n E)}
    {tnonInts : List (TnonIntEntry n E)}
    {tnons : List (TnonEntry n E M)}
    {tsigs : List (TsigEntry n E X M)}
    {hsig : List (HsigDom X M × ZMod n)}
    {linForms : List (LinForm (HsigDom X M) n)}
    {tprods : List (TprodEntry n)}
    {slots : List (Option (SessionEq n))}
    {signed : List (List (List E) × M)}
    (hinv : GuardInv C qS pk1 taggs tnonInts tnons tsigs hsig linForms tprods slots signed)
    {j : ℕ} (hj : j < qS) {eq : SessionEq n} (hs : (slots[j]?).getD none = some eq) :
    ∃ tn ∈ tnons, ∃ S ∈ tnonInts.sublists, eq.b = tn.b * sublistProd S := by
  obtain ⟨tg, htg, tn, htn, tree, tgs, _, hhead, hnested, _, _, _,
    ⟨tis, htisLen, htisMem, htisProd, htisMatch⟩, _⟩ := hinv.slots_ok j hj eq hs
  have htgsLen : tgs.length = tree.length := hnested.aligned.length_eq.symm
  have htgsMem : ∀ t ∈ tgs, t ∈ taggs := fun t ht => by
    obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem ht
    exact hEq ▸ ((List.forall₂_iff_get.mp hnested.aligned).2 idx (htgsLen ▸ hidx) hidx).2
  have htgsChain : ∀ d, d + 1 < tgs.length →
      ∃ tg0 tg1, tgs[d]? = some tg0 ∧ tgs[d + 1]? = some tg1 ∧
        tg1.Q ≠ 0 ∧ tg1.Q ∈ tg0.L := by
    intro d hd1
    have hdTree : d < tree.length - 1 := by omega
    have hdTis : d < tis.length := by omega
    obtain ⟨_, tg1, _, htg1At, htg1Q0, _⟩ := htisMatch d hdTis
    have hd0 : d < tgs.length := by omega
    have hal0 := (List.forall₂_iff_get.mp hnested.aligned).2 d (htgsLen ▸ hd0) hd0
    have hch := hnested.chain d hdTree
    rw [htg1At] at hch
    simp only [Option.map_some, Option.getD_some, List.getElem?_eq_getElem (htgsLen ▸ hd0)] at hch
    refine ⟨tgs[d], tg1, List.getElem?_eq_getElem hd0, htg1At, htg1Q0, ?_⟩
    have hLeq : tgs[d].L = tree[d]'(htgsLen ▸ hd0) := by simpa using hal0.1
    rw [hLeq]; exact hch
  have htgsSub : tgs.Sublist taggs :=
    pairwise_sublist_of_dag hinv.tagg_dag hinv.tagg_no_self htgsMem htgsChain
  have htgsNd : tgs.Nodup := htgsSub.nodup (List.Nodup.of_map (·.L) hinv.tagg_nodup)
  have htisNd : tis.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro ⟨i, hi⟩ ⟨k, hk⟩ hik
    simp only [Fin.mk.injEq]
    obtain ⟨ti1, tg1, hti1At, htg1At, htg1Q0, hx1⟩ := htisMatch i hi
    obtain ⟨ti2, tg2, hti2At, htg2At, htg2Q0, hx2⟩ := htisMatch k hk
    have hti1Eq : tis[i] = ti1 := Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans hti1At)
    have hti2Eq : tis[k] = ti2 := Option.some.inj ((List.getElem?_eq_getElem hk).symm.trans hti2At)
    have htiEq : ti1 = ti2 := hti1Eq.symm.trans (hik.trans hti2Eq)
    have htgEq : tg1 = tg2 := hinv.tagg_x_inj tg1 (htgsMem tg1 (List.mem_of_getElem? htg1At))
      tg2 (htgsMem tg2 (List.mem_of_getElem? htg2At)) htg1Q0 htg2Q0
      (hx1.symm.trans ((congrArg (fun x => C.x x.Q) htiEq).trans hx2))
    have hi1 : i + 1 < tgs.length := by omega
    have hk1 : k + 1 < tgs.length := by omega
    have h1 : tgs[i + 1] = tg1 := Option.some.inj ((List.getElem?_eq_getElem hi1).symm.trans htg1At)
    have h2 : tgs[k + 1] = tg2 := Option.some.inj ((List.getElem?_eq_getElem hk1).symm.trans htg2At)
    have hidx := (List.nodup_iff_injective_get.mp htgsNd) (a₁ := ⟨i + 1, hi1⟩) (a₂ := ⟨k + 1, hk1⟩)
      (h1.trans (htgEq.trans h2.symm))
    simp only [Fin.mk.injEq] at hidx
    omega
  obtain ⟨S, hS, hSperm⟩ := exists_sublist_perm_of_nodup tnonInts tis htisNd htisMem
  exact ⟨tn, htn, S, hS, by rw [htisProd]; unfold sublistProd; rw [(hSperm.map (·.b)).prod_eq]⟩

/-- Linearity of `delta0` in `forgeRep`. -/
private theorem delta0_forgeRep {qS : ℕ} {repR repQ : AlgRep (ZMod n)}
    (hlen : repR.betas.length = repQ.betas.length)
    (evenR : Bool) (e gQ : ZMod n) (slots : List (Option (SessionEq n))) :
    delta0 qS (forgeRep repR repQ evenR e gQ) slots =
      signCoeff evenR * delta0 qS repR slots + e * gQ * delta0 qS repQ slots := by
  unfold delta0
  rw [Taproot.MuSig2EUF.Extraction.forgeRep_coeff hlen]
  generalize List.range qS = l
  induction l with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons, List.sum_cons]
    cases (slots[j]?).getD none with
    | none => dsimp only; linear_combination ih
    | some eq =>
      dsimp only
      rw [Taproot.MuSig2EUF.Extraction.forgeRep_coeff hlen]
      linear_combination ih

/-- **General-depth nested rank theorem**: under `GuardInv`, for signing trees of
arbitrary depth `Λ ≥ 1`, any forgery entry `(tsStar, tgStar)` with
`hasHonestKey pk1 taggs tgStar.L = true` and no signed tree sharing root `tgStar.L` on
message `mStar` yields a non-degenerate Schur linear system
`NonDeg qS (tsigRepF C tsStar tgStar) slots`. -/
theorem nondeg_of_win_and_not_bad {qS : ℕ} {pk1 : E}
    {taggs : List (TaggEntry n E)}
    {tnonInts : List (TnonIntEntry n E)}
    {tnons : List (TnonEntry n E M)}
    {tsigs : List (TsigEntry n E X M)}
    {hsig : List (HsigDom X M × ZMod n)}
    {linForms : List (LinForm (HsigDom X M) n)}
    {tprods : List (TprodEntry n)}
    {slots : List (Option (SessionEq n))}
    {signed : List (List (List E) × M)}
    {tsStar : TsigEntry n E X M} {tgStar : TaggEntry n E}
    {xR : X} {mStar : M}
    (hinv : GuardInv C qS pk1 taggs tnonInts tnons tsigs hsig linForms tprods slots signed)
    (htsMem : tsStar ∈ tsigs)
    (htgMem : tgStar ∈ taggs)
    (htgQ0 : tgStar.Q ≠ 0)
    (hxQ : C.x tgStar.Q = C.x tsStar.Q)
    (hdom : tsStar.dom = (xR, C.x tgStar.Q, mStar))
    (hpkIn : hasHonestKey pk1 taggs tgStar.L = true)
    (hnotSigned : ∀ tree, (tree, mStar) ∈ signed → tree.head? ≠ some tgStar.L) :
    NonDeg qS (tsigRepF C tsStar tgStar) slots := by
  by_contra hdeg
  have hd0 : delta0 qS (tsigRepF C tsStar tgStar) slots = 0 := by
    by_contra h; exact hdeg (Or.inl h)
  have hdSlot : ∀ j < qS, deltaSlot (tsigRepF C tsStar tgStar) slots j = 0 := by
    intro j hj; by_contra h; exact hdeg (Or.inr (Or.inl ⟨j, hj, h⟩))
  have hinact : ∀ j < qS, (slots[j]?).getD none = none →
      (tsigRepF C tsStar tgStar).coeff (1 + 2 * j) = 0 ∧
        (tsigRepF C tsStar tgStar).coeff (2 + 2 * j) = 0 := by
    intro j hj hs
    refine ⟨?_, ?_⟩ <;> (by_contra h; exact hdeg (Or.inr (Or.inr ⟨j, hj, hs, by tauto⟩)))
  have hmatched : matchedTaggOf C taggs tsStar.Q = some tgStar := by
    unfold matchedTaggOf
    exact taggs_find?_eq_some C hinv.tagg_x_inj htgMem htgQ0 hxQ
  obtain ⟨hrRLen, htsRest⟩ := hinv.tsig_props tsStar htsMem
  obtain ⟨hrQLen, _⟩ := hinv.tagg_props tgStar htgMem
  obtain ⟨hnoCancelQ, hratQR, hformDMem⟩ := htsRest tgStar hmatched
  have hlenEq : tsStar.repR.betas.length = tgStar.repQ.betas.length :=
    hrRLen.trans hrQLen.symm
  have hdomNe : ∀ tg ∈ taggs, tg.Q ≠ 0 → ∀ tree m,
      (tree, m) ∈ signed → tree.head? = some tg.L →
      ∀ r, (r, C.x tg.Q, m) ≠ tsStar.dom := by
    intro tg htg hq0 tree m hsigPair hhead r heq
    rw [hdom] at heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨_, hxeq, hmeq⟩ := heq
    have htgEq := hinv.tagg_x_inj tg htg tgStar htgMem hq0 htgQ0 hxeq
    subst htgEq hmeq
    exact hnotSigned tree hsigPair hhead
  have hactiveF : ∀ j < qS, (tsigRepF C tsStar tgStar).coeff (1 + 2 * j) ≠ 0 →
      ∃ eq, (slots[j]?).getD none = some eq ∧
        (tsigRepF C tsStar tgStar).coeff (2 + 2 * j) -
          eq.b * (tsigRepF C tsStar tgStar).coeff (1 + 2 * j) = 0 := by
    intro j hj hrf1
    cases hs : (slots[j]?).getD none with
    | none => exact (hrf1 (hinact j hj hs).1).elim
    | some eq =>
      have hds := hdSlot j hj
      unfold deltaSlot at hds
      rw [hs] at hds
      exact ⟨eq, rfl, hds⟩
  have hactiveQ : ∀ j < qS, tgStar.repQ.coeff (1 + 2 * j) ≠ 0 →
      ∃ eq, (slots[j]?).getD none = some eq ∧
        tgStar.repQ.coeff (2 + 2 * j) -
          eq.b * tgStar.repQ.coeff (1 + 2 * j) = 0 := by
    intro j hj hq1
    have hrf1 := hnoCancelQ j hj hq1
    obtain ⟨eq, hs, hrfRat⟩ := hactiveF j hj hrf1
    obtain ⟨tn, htn, S, hS, hbeq⟩ := slot_exists_sublist C hinv hj hs
    refine ⟨eq, hs, ?_⟩
    rw [hbeq] at hrfRat ⊢
    exact (hratQR tn htn S hS j hj hrf1 hrfRat).2
  have hactiveR : ∀ j < qS, tsStar.repR.coeff (1 + 2 * j) ≠ 0 →
      ∃ eq, (slots[j]?).getD none = some eq ∧
        tsStar.repR.coeff (2 + 2 * j) -
          eq.b * tsStar.repR.coeff (1 + 2 * j) = 0 := by
    intro j hj hr1
    have hrf1 : (tsigRepF C tsStar tgStar).coeff (1 + 2 * j) ≠ 0 := by
      by_contra hrf0
      have hq0 : tgStar.repQ.coeff (1 + 2 * j) = 0 := by
        by_contra hq1
        exact hnoCancelQ j hj hq1 hrf0
      have hc := Taproot.MuSig2EUF.Extraction.forgeRep_coeff hlenEq
        (C.hasEvenY tsStar.R) tsStar.e (signCoeff (C.hasEvenY tgStar.Q)) (1 + 2 * j)
      change (forgeRep tsStar.repR tgStar.repQ (C.hasEvenY tsStar.R) tsStar.e
        (signCoeff (C.hasEvenY tgStar.Q))).coeff (1 + 2 * j) = 0 at hrf0
      rw [hc, hq0, mul_zero, add_zero] at hrf0
      set eps := signCoeff (n := n) (C.hasEvenY tsStar.R)
      have hsq := signCoeff_sq (n := n) (C.hasEvenY tsStar.R)
      have : tsStar.repR.coeff (1 + 2 * j) = 0 := by
        calc tsStar.repR.coeff (1 + 2 * j)
            = (eps * eps) * tsStar.repR.coeff (1 + 2 * j) := by rw [hsq, one_mul]
          _ = eps * (eps * tsStar.repR.coeff (1 + 2 * j)) := by ring
          _ = eps * 0 := by rw [hrf0]
          _ = 0 := mul_zero _
      exact hr1 this
    obtain ⟨eq, hs, hrfRat⟩ := hactiveF j hj hrf1
    obtain ⟨tn, htn, S, hS, hbeq⟩ := slot_exists_sublist C hinv hj hs
    refine ⟨eq, hs, ?_⟩
    rw [hbeq] at hrfRat ⊢
    exact (hratQR tn htn S hS j hj hrf1 hrfRat).1
  obtain ⟨hnotDomA, hresA, hevalA⟩ := rawLinTerms_eval_eq_delta0_general C
    hinv hdomNe hactiveR
  obtain ⟨hnotDomB, hresB, hevalB⟩ := rawLinTerms_eval_eq_delta0_general C
    hinv hdomNe hactiveQ
  set eps := signCoeff (n := n) (C.hasEvenY tsStar.R)
  set gQ := signCoeff (n := n) (C.hasEvenY tgStar.Q)
  set formD := LinForm.scaleAdd eps
    (buildLinForm C pk1 qS taggs tnonInts tnons tsStar.repR)
    (tsStar.e * gQ) (buildLinForm C pk1 qS taggs tnonInts tnons tgStar.repQ)
  have hallRatios : allRatiosMatched qS tnonInts tnons tgStar.repQ = true := by
    unfold allRatiosMatched
    rw [List.all_eq_true]
    intro j hj
    have hjlt : j < qS := List.mem_range.mp hj
    by_cases hc1 : tgStar.repQ.coeff (1 + 2 * j) = 0
    · simp [hc1]
    · simp only [hc1, decide_false, Bool.false_or]
      obtain ⟨eq, hs, hrat⟩ := hactiveQ j hjlt hc1
      obtain ⟨tn, htn, S, hS, hbeq⟩ := slot_exists_sublist C hinv hjlt hs
      have hdiv : tgStar.repQ.coeff (2 + 2 * j) / tgStar.repQ.coeff (1 + 2 * j) = eq.b := by
        rw [div_eq_iff hc1]
        exact sub_eq_zero.mp hrat
      rw [hdiv, hbeq, findLinBSlot_eq_some htn hS hinv.tnon_sublists_prod_inj]
      rfl
  have htrack : trackFormB qS pk1 taggs tnonInts tnons tgStar.L tgStar.repQ = true := by
    simp [trackFormB, hpkIn, hallRatios]
  have hmemD : formD ∈ linForms := hformDMem htrack hnotDomA hnotDomB
  have hresD : formD.isResolved hsig = true :=
    LinForm.scaleAdd_isResolved_of_both hresA hresB
  have hnzD : formD.eval hsig ≠ 0 := (hinv.linForms_ok formD hmemD).2 hresD
  have heqD : formD.eval hsig = delta0 qS (tsigRepF C tsStar tgStar) slots := by
    rw [LinForm.scaleAdd_eval, hevalA, hevalB, tsigRepF,
      delta0_forgeRep hlenEq]
  exact hnzD (heqD.trans hd0)

/-- Depth-one specialization of `nondeg_of_win_and_not_bad`. -/
theorem nondeg_of_win_and_not_bad_depth_one {qS : ℕ} {pk1 : E}
    {taggs : List (TaggEntry n E)}
    {tnonInts : List (TnonIntEntry n E)}
    {tnons : List (TnonEntry n E M)}
    {tsigs : List (TsigEntry n E X M)}
    {hsig : List (HsigDom X M × ZMod n)}
    {linForms : List (LinForm (HsigDom X M) n)}
    {tprods : List (TprodEntry n)}
    {slots : List (Option (SessionEq n))}
    {signed : List (List (List E) × M)}
    {tsStar : TsigEntry n E X M} {tgStar : TaggEntry n E}
    {xR : X} {mStar : M}
    (hinv : GuardInv C qS pk1 taggs tnonInts tnons tsigs hsig linForms tprods slots signed)
    (hdepth : ∀ p ∈ signed, p.1.length = 1)
    (htsMem : tsStar ∈ tsigs)
    (htgMem : tgStar ∈ taggs)
    (htgQ0 : tgStar.Q ≠ 0)
    (hxQ : C.x tgStar.Q = C.x tsStar.Q)
    (hdom : tsStar.dom = (xR, C.x tgStar.Q, mStar))
    (hpkIn : pk1 ∈ tgStar.L)
    (hnotSigned : ([tgStar.L], mStar) ∉ signed) :
    NonDeg qS (tsigRepF C tsStar tgStar) slots :=
  nondeg_of_win_and_not_bad C hinv htsMem htgMem htgQ0 hxQ hdom (hasHonestKey_of_mem hpkIn)
    (fun tree hmem hhead => by
      have hlen1 := hdepth (tree, mStar) hmem
      obtain ⟨L0, rfl⟩ := List.length_eq_one_iff.mp hlen1
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact hnotSigned hmem)

/-- Depth-at-most-two specialization of `nondeg_of_win_and_not_bad`. -/
theorem nondeg_of_win_and_not_bad_depth_le_two {qS : ℕ} {pk1 : E}
    {taggs : List (TaggEntry n E)}
    {tnonInts : List (TnonIntEntry n E)}
    {tnons : List (TnonEntry n E M)}
    {tsigs : List (TsigEntry n E X M)}
    {hsig : List (HsigDom X M × ZMod n)}
    {linForms : List (LinForm (HsigDom X M) n)}
    {tprods : List (TprodEntry n)}
    {slots : List (Option (SessionEq n))}
    {signed : List (List (List E) × M)}
    {tsStar : TsigEntry n E X M} {tgStar : TaggEntry n E}
    {xR : X} {mStar : M}
    (hinv : GuardInv C qS pk1 taggs tnonInts tnons tsigs hsig linForms tprods slots signed)
    (_hdepth : ∀ p ∈ signed, p.1.length = 1 ∨ p.1.length = 2)
    (htsMem : tsStar ∈ tsigs)
    (htgMem : tgStar ∈ taggs)
    (htgQ0 : tgStar.Q ≠ 0)
    (hxQ : C.x tgStar.Q = C.x tsStar.Q)
    (hdom : tsStar.dom = (xR, C.x tgStar.Q, mStar))
    (hpkIn : hasHonestKey pk1 taggs tgStar.L = true)
    (hnotSigned : ∀ tree, (tree, mStar) ∈ signed → tree.head? ≠ some tgStar.L) :
    NonDeg qS (tsigRepF C tsStar tgStar) slots :=
  nondeg_of_win_and_not_bad C hinv htsMem htgMem htgQ0 hxQ hdom hpkIn hnotSigned

end NonDeg

end Taproot.NestedEUF.Guards
