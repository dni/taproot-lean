import Taproot.MuSig2EUF.ReductionInv

open OracleComp OracleSpec GroupModel.Interaction

/-!
# Concurrent MuSig2 EUF → AOMDL single-pass reduction (ν = 2, AGM+ROM)

Proves `Sign'` and `Sign''` preservation, multi-step simulation soundness,
and the deterministic trace extraction theorem `run_extract` (`Theorem 2`,
Nick, Ruffing, Seurin, ePrint 2020/1261, pp. 29–35).
-/

namespace Taproot.MuSig2EUF.Reduction

open Curve BIP340 DLC MuSig2 MuSig2Security
open AOMDL (AlgRep Wins winsBool InteractiveState interactiveWinsBool
  AomdlFullSpec queryCh queryDLog oracleCh oracleDLog aomdlHandler
  InteractiveAdversary aomdlInteractiveExperiment interactiveAdvantage)
open Extraction (SessionEq signCoeff forgeRep embedPartialSignRep NonDeg postForgeSolve)

section Soundness

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

/-- `redOracleSign'Prob` preserves `RedInv` and `st.reps`. -/
theorem redOracleSign'Prob_spec {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    {sid : ℕ} {m : M} {numKeys honestIdx : ℕ}
    {q : Explained (ZMod n) (Request M) (AGM.Group n E)}
    {res : Option (ZMod n × ZMod n)}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hq : q.Valid (AGM.representedBasis C (xs.map C.mulG) st.reps))
    (hmem : (res, st') ∈ support
      ((redOracleSign'Prob C qS (xs.map C.mulG) sid m numKeys honestIdx q).run st)) :
    RedInv C qS xs budget st' aomdlSt ∧ st'.reps = st.reps := by
  set Xs := xs.map C.mulG
  set pk1 := (Xs[0]?).getD 0
  unfold redOracleSign'Prob at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.S.find? (fun p => decide (p.1 = sid)) with
  | none =>
    rw [hfind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    exact ⟨hmem.2 ▸ hinv, hmem.2 ▸ rfl⟩
  | some pairS =>
    rcases pairS with ⟨sidFound, openS⟩
    rw [hfind] at hmem
    have hmemS := List.mem_of_find?_eq_some hfind
    have hsidEq : sidFound = sid :=
      of_decide_eq_true
        (List.find?_some (p := fun p : ℕ × OpenRedSession E => decide (p.1 = sid)) hfind)
    subst hsidEq
    set gs := q.value.groups ()
    set L := (List.range numKeys).map fun k => ((gs[k]?).getD 0).val
    by_cases hgood : numKeys < n ∧ honestIdx < numKeys ∧ L[honestIdx]? = some pk1
    · obtain ⟨hnumLt, hhonLt, hLhon⟩ := hgood
      have hcondFalse : (!(decide (numKeys < n) && decide (honestIdx < numKeys) &&
          decide (L[honestIdx]? = some pk1))) = false := by
        simp [hnumLt, hhonLt, hLhon]
      change _ ∈ support (StateT.run (if (!(decide (numKeys < n) && decide (honestIdx < numKeys) &&
          decide (L[honestIdx]? = some pk1))) = true then _ else _) st) at hmem
      rw [hcondFalse] at hmem
      simp only [Bool.false_eq_true, ↓reduceIte] at hmem
      have hpkInL : pk1 ∈ L := List.mem_of_getElem? hLhon
      have hLlen : L.length = numKeys := by simp [L]
      have hLlt : L.length < n := hLlen ▸ hnumLt
      set rL := (List.range numKeys).map fun k => AGM.flattenAt (2 * qS + 1) st.reps q k
      have hrLen : ∀ k < L.length,
          ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).betas.length = 2 * qS + 1 := by
        intro k hk
        rw [hLlen] at hk
        simp [rL, hk]
      have hrEval : ∀ k < L.length,
          ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C Xs = (L[k]?).getD 0 := by
        intro k hk
        rw [hLlen] at hk
        have hreps' : ∀ r ∈ st.reps, r.betas.length = xs.length := by
          rw [hinv.xs_len]; exact hinv.reps_len
        have hf := AGM.eval_flattenAt C xs st.reps hreps' q hq k
        rw [hinv.xs_len] at hf
        simp [rL, L, gs, hk, Xs, hf]
      rw [StateT.run_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨Qpt, st1⟩, hm1, hmem1⟩ := hmem
      obtain ⟨hinv1, ⟨tg0, htg0, htg0L, htg0Q⟩, _, _, _,
        hreps1, hns1, hS1, hS'1, hus1, hQ1, hslots1⟩ :=
        ensureKeyListProb_spec C hinv hLlt hrLen hrEval hm1
      by_cases hQ0 : Qpt = 0
      · simp only [hQ0, ↓reduceIte, StateT.run_pure, support_pure,
          Set.mem_singleton_iff, Prod.mk.injEq] at hmem1
        exact ⟨hmem1.2 ▸ hinv1, (hmem1.2 ▸ hreps1)⟩
      · simp only [hQ0, ↓reduceIte] at hmem1
        rw [StateT.run_bind, mem_support_bind_iff] at hmem1
        set honest : PubSigner E := ⟨pk1, openS.R1, openS.R2⟩
        set pubs := decodeSignPrimePubs numKeys honestIdx L honest gs
        set ctx : KeyAggCtx n E := ⟨Qpt, 1, 0⟩
        set sumR1 := (pubs.map (·.R₁)).sum
        set sumR2 := (pubs.map (·.R₂)).sum
        obtain ⟨⟨b, st2⟩, hm2, hmem2⟩ := hmem1
        obtain ⟨hinv2, ⟨tn0, htn0, htnR1, htnR2, htnxQ, htnM, htnB⟩,
          htgSub2, _, _, hreps2, hns2, hS2, hS'2, hus2, hQ2, hslots2⟩ :=
          redQueryHnonProb_spec C hinv1 hm2
        set R' := aggNonce pubs b (0 : E)
        set R := if R' = 0 then C.G else R'
        set repSum1 := signPrimeRepSum1 qS openS.slot numKeys honestIdx st.reps q
        set repSum2 := signPrimeRepSum2 qS openS.slot numKeys honestIdx st.reps q
        set repR := if R' = 0 then AlgRep.gen (2 * qS + 1) else repSum1.add (repSum2.smul b)
        have hopenInv := hinv.s_inv (sidFound, openS) hmemS
        dsimp only at hopenInv
        have hslotLt : openS.slot < qS := by
          have := hopenInv.2.2.1; have := hinv.budget_le; omega
        obtain ⟨hev1, hev2⟩ := signPrimeRepSum_eval C L (honest := honest)
          hinv.xs_len hslotLt hinv.reps_len hq
          hopenInv.2.2.2.2.1 hopenInv.2.2.2.2.2
        have hR0 : R ≠ 0 := by
          by_cases hR' : R' = 0
          · simp [R, hR', C.G_ne_zero]
          · simp [R, hR']
        have hrepRLen : repR.betas.length = 2 * qS + 1 := by
          by_cases hR' : R' = 0 <;> simp [repR, hR', repSum1, repSum2,
            signPrimeRepSum1, signPrimeRepSum2]
        have hrepREval : repR.eval C Xs = R := by
          by_cases hR' : R' = 0
          · simp [repR, R, hR', Xs, AlgRep.eval_eq_mulG_dlog, AlgRep.dlog_gen, AGM.mulG_one]
          · simp only [repR, R, hR', ↓reduceIte]
            change (repSum1.add (repSum2.smul b)).eval C (xs.map C.mulG) = R'
            rw [AlgRep.eval_eq_mulG_dlog,
              AlgRep.dlog_add xs (by simp [repSum1, repSum2, signPrimeRepSum1, signPrimeRepSum2]),
              AlgRep.dlog_smul, map_add, ← C.val_smul_mulG,
              ← AlgRep.eval_eq_mulG_dlog, ← AlgRep.eval_eq_mulG_dlog, hev1, hev2]
            simp [R', aggNonce, pubs, gs]
        have heffR : tn0.effR C = R := by
          unfold Guards.TnonEntry.effR
          rw [htnR1, htnR2, htnB]
          simp [R, R', aggNonce, sumR1, sumR2]
        rw [StateT.run_bind, mem_support_bind_iff] at hmem2
        obtain ⟨⟨e, st3⟩, hm3, hmem3⟩ := hmem2
        obtain ⟨hinv3, hinHsig3, hlkHsig3, _, htgSub3, htnSub3,
          hreps3, hns3, hS3, hS'3, hus3, hQ3, hslots3, _⟩ :=
          redQueryHsigProb_spec C hinv2 hR0 hQ0 hrepRLen hrepREval hm3
        simp only [StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind,
          StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem3
        obtain ⟨_, hst'⟩ := hmem3
        subst st'
        have hS3eq : st3.S = st.S := hS3.trans (hS2.trans hS1)
        have hS'3eq : st3.S' = st.S' := hS'3.trans (hS'2.trans hS'1)
        have hus3eq : st3.usedSids = st.usedSids := hus3.trans (hus2.trans hus1)
        have hns3eq : st3.nextSlot = st.nextSlot := hns3.trans (hns2.trans hns1)
        have hslots3eq : st3.slots = st.slots := hslots3.trans (hslots2.trans hslots1)
        have hQ3eq : st3.Q = st.Q := hQ3.trans (hQ2.trans hQ1)
        have hreps3eq : st3.reps = st.reps := hreps3.trans (hreps2.trans hreps1)
        refine ⟨?_, hreps3eq⟩
        set primed : PrimedRedSession n E M := ⟨openS.slot, L, m, ⟨b, R, e⟩, pubs, ctx⟩
        refine
          { xs_len := hinv3.xs_len
            aomdl_xs := hinv3.aomdl_xs
            aomdl_aborted := hinv3.aomdl_aborted
            aomdl_reps := hinv3.aomdl_reps
            reps_len := hinv3.reps_len
            slots_len := hinv3.slots_len
            budget_le := hinv3.budget_le
            aomdl_count := hinv3.aomdl_count
            slots_dlog := hinv3.slots_dlog
            slots_future := hinv3.slots_future
            s_nodup := by
              dsimp only
              rw [hS3eq]
              exact (hinv.s_nodup.sublist (List.filter_sublist.map _))
            s'_nodup := by
              dsimp only
              rw [hS'3eq, List.map_cons]
              exact List.nodup_cons.mpr ⟨hopenInv.2.1, hinv.s'_nodup⟩
            slot_nodup := by
              dsimp only
              rw [hS3eq, hS'3eq]
              have hndSlot : (st.S.map ((fun x : OpenRedSession E => x.slot) ∘ Prod.snd) ++
                  st.S'.map ((fun x : PrimedRedSession n E M => x.slot) ∘ Prod.snd)).Nodup :=
                hinv.slot_nodup
              exact nodup_move_slot (·.slot) (·.slot) st.S st.S' sidFound openS primed
                hinv.s_nodup hndSlot hmemS rfl
            s_inv := fun p hp => by
              dsimp only at hp ⊢
              rw [hS3eq, List.mem_filter, decide_eq_true_eq] at hp
              obtain ⟨hpS, hpNe⟩ := hp
              obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hinv.s_inv p hpS
              rw [hus3eq, hS'3eq, hns3eq, hslots3eq]
              refine ⟨h1, ?_, h3, h4, h5, h6⟩
              rw [List.map_cons, List.mem_cons]
              rintro (rfl | hm)
              · exact hpNe rfl
              · exact h2 hm
            s'_inv := fun p hp => by
              dsimp only at hp ⊢
              rcases List.mem_cons.mp hp with rfl | hpOld
              · dsimp only
                rw [hus3eq, hns3eq, hslots3eq, hQ3eq]
                exact ⟨hopenInv.1, hopenInv.2.2.1, hopenInv.2.2.2.1, hpkInL,
                  hQ0, rfl, rfl, List.mem_cons_self,
                  ⟨tg0, htgSub3 _ (htgSub2 _ htg0), htg0L, htg0Q⟩,
                  ⟨tn0, htnSub3 _ htn0, htnxQ, htnM, htnB, heffR⟩,
                  hinHsig3, hlkHsig3⟩
              · rw [hS'3eq] at hpOld
                have hpOld3 : p ∈ st3.S' := hS'3eq.symm ▸ hpOld
                obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
                  hinv3.s'_inv p hpOld3
                exact ⟨h1, h2, h3, h4, h5, h6, h7, List.mem_cons_of_mem _ h8,
                  h9, h10, h11, h12⟩
            hagg_nodup := hinv3.hagg_nodup
            hagg_taggs := hinv3.hagg_taggs
            tagg_nodup_all := hinv3.tagg_nodup_all
            tagg_eval := hinv3.tagg_eval
            hnon_nodup := hinv3.hnon_nodup
            hnon_tnons := hinv3.hnon_tnons
            hsig_nodup_all := hinv3.hsig_nodup_all
            hsig_tsigs := hinv3.hsig_tsigs
            tsig_eval := hinv3.tsig_eval
            guard_inv := fun hb => guardInv_cons_signed C (hinv3.guard_inv hb) }
    · have hcondTrue : (!(decide (numKeys < n) && decide (honestIdx < numKeys) &&
          decide (L[honestIdx]? = some pk1))) = true := by
        by_cases h1 : numKeys < n <;> by_cases h2 : honestIdx < numKeys <;> simp_all
      change _ ∈ support (StateT.run (if (!(decide (numKeys < n) && decide (honestIdx < numKeys) &&
          decide (L[honestIdx]? = some pk1))) = true then _ else _) st) at hmem
      rw [hcondTrue] at hmem
      simp only [↓reduceIte, StateT.run_pure, support_pure,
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
        rw [List.getElem?_set_self hj]; rfl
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
      · exact distinct_slot_of_nodup_s' f S' sid1 sid2 x1 x2 hnd1.2 hnd2.2 h1' h2' hne

/-- `redOracleSign''` (simulated under `aomdlHandler C`) preserves `RedInv` and `st.reps`. -/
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
        (List.find?_some (p := fun p : ℕ × PrimedRedSession n E M => decide (p.1 = sid)) hfind)
    subst sidFound
    have hs' := hinv.s'_inv (sid, primed) hmemS'
    dsimp only at hs'
    obtain ⟨_, hslotNext, hslotNone, hpkInL, hctxQ0, hgacc1, _, hQmem,
      ⟨tg, htg, htgL, htgQ⟩, ⟨tn, htn, htnxQ, htnM, htnB, heffR⟩,
      hinHsig, hlkHsig⟩ := hs'
    have hslotLt : primed.slot < qS := by have := hinv.budget_le; omega
    have hslotLen : primed.slot < st.slots.length := hinv.slots_len ▸ hslotLt
    set a := aggCoefOf st.hagg primed.L pk1
    set g := gOf C primed.ctx
    set evenR := C.hasEvenY primed.sess.R
    set r := embedPartialSignRep qS primed.slot primed.sess.b primed.sess.e
      a g primed.ctx.gacc evenR
    set eq : SessionEq n := ⟨primed.sess.b, primed.sess.e, a, g, primed.ctx.gacc, evenR,
      r.dlog aomdlSt.xs⟩
    have hcountStep := countP_set_some st.slots primed.slot eq hslotLen hslotNone
      (List.range qS) List.nodup_range (List.mem_range.mpr hslotLt)
    have hrLen : r.betas.length = aomdlSt.xs.length := by
      simp [r, hinv.aomdl_xs, hinv.xs_len]
    have hdlogSim :
        (simulateQ (aomdlHandler C) (queryDLog (E := E) r)).run aomdlSt =
          pure (some (r.dlog aomdlSt.xs), { aomdlSt with reps := aomdlSt.reps ++ [r] }) := by
      simp [queryDLog, aomdlHandler, oracleDLog, hrLen, StateT.run_bind,
        StateT.run_get, StateT.run_set, StateT.run_map]
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
      simulateQ_bind] at hmem
    rw [hdlogSim, pure_bind] at hmem
    simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure, simulateQ_pure,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨⟨_, hst'⟩, haomdl'⟩ := hmem
    rw [hst', haomdl']
    obtain ⟨_, _, _, _, _, haHon⟩ := hinv.tagg_eval tg htg
    have haEq : a = tg.aHonest := by
      dsimp only [a, pk1, Xs]
      rw [← htgL]
      exact (haHon (htgL.symm ▸ hpkInL)).symm
    have hgEq : g = signCoeff (C.hasEvenY tg.Q) := by
      unfold g gOf signCoeff
      rw [htgQ]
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
          have hsub : ((st.S'.filter (fun p => decide (p.1 ≠ sid))).map (·.2.slot)).Sublist
              (st.S'.map (·.2.slot)) := List.filter_sublist.map _
          exact hinv.slot_nodup.sublist (List.Sublist.append (List.Sublist.refl _) hsub)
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
          have hndS'Slot : (st.S'.map ((fun x : PrimedRedSession n E M => x.slot) ∘
              Prod.snd)).Nodup := (List.nodup_append.mp hinv.slot_nodup).2.1
          have hslNe : primed.slot ≠ p.2.slot :=
            distinct_slot_of_nodup_s' (·.slot) st.S' sid p.1 primed p.2
              hinv.s'_nodup hndS'Slot hmemS' hpS' (Ne.symm hpNe)
          rw [List.getElem?_set_ne hslNe]
          exact ⟨h1, h2, h3, rest⟩
        hagg_nodup := hinv.hagg_nodup
        hagg_taggs := hinv.hagg_taggs
        tagg_nodup_all := hinv.tagg_nodup_all
        tagg_eval := hinv.tagg_eval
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
            refine ⟨tg, htg, tn, htn, ?_, htgQ ▸ hctxQ0, htgQ ▸ htnxQ.symm, htnB,
              haEq, hgEq, hgacc1, heffR ▸ rfl, ?_, ?_⟩
            · rw [htgL, htnM]; exact hQmem
            · rw [heffR, htgQ, htnM]; exact hinHsig
            · rw [heffR, htgQ, htnM]; exact hlkHsig
          · rw [List.getElem?_set_ne hjeq] at hs
            exact hgInv.slots_ok j hj eq' hs }

omit [DecidableEq E] [DecidableEq X] [DecidableEq M] in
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
        ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C (xs.map C.mulG) = (L[k]?).getD 0 := by
      intro k hk
      simp only [L, List.length_map, List.length_range] at hk
      have hreps' : ∀ r ∈ st.reps, r.betas.length = xs.length := by
        rw [hinv.xs_len]; exact hinv.reps_len
      have hf := AGM.eval_flattenAt C xs st.reps hreps'
        ⟨⟨Request.hagg arity, groups⟩, coeffs⟩ hq (k + 1)
      rw [hinv.xs_len] at hf
      simp [rL, L, hk, hf]
    obtain ⟨hinv', hreps'⟩ := redOracleHaggProb_spec C hinv hrLen hrEval hm'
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
    obtain ⟨hinv', hreps'⟩ := redOracleHnonProb_spec C hinv hm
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
    have hf := AGM.eval_flattenAt C xs st.reps hreps' ⟨⟨Request.hsig m, groups⟩, coeffs⟩ hq 0
    rw [hinv.xs_len] at hf
    obtain ⟨hinv', hrEq⟩ := redOracleHsigProb_spec C hinv (by simp) hf hm'
    exact ⟨hinv', by rw [hrEq]; funext u; simp [extend, plainReply]⟩
  | sign sid =>
    have hbPos : 0 < budget := hbud.resolve_left (by simp [isSignQuery])
    simp only [isSignQuery, ↓reduceIte]
    dsimp only [Reply] at reply hmem
    change _ ∈ support ((simulateQ (aomdlHandler C)
        ((liftRedProb (redOracleSignProb qS (xs.map C.mulG) sid)).run st)).run aomdlSt) at hmem
    rw [simulate_liftRedProb, support_map] at hmem
    obtain ⟨⟨repMid, stMid⟩, hm, hEq⟩ := hmem
    dsimp only at hEq
    rcases hEq with ⟨⟨rfl, rfl⟩, rfl⟩
    exact redOracleSignProb_spec C hinv hbPos hm
  | sign' sid m numKeys honestIdx =>
    simp only [isSignQuery, Bool.false_eq_true, ↓reduceIte]
    dsimp only [redHandler, Reply] at reply hmem
    obtain ⟨haomdl, res, hrep, hm⟩ :=
      mem_support_liftRedProb_plainReply C _ st st' aomdlSt aomdlSt' reply hmem
    obtain ⟨hinv', hrEq⟩ := redOracleSign'Prob_spec C hinv hq hm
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
      (Explained (ZMod n) (M × ZMod n) (AGM.Group n E)))
    {budget : ℕ} {st st' : RedState n E X M} {aomdlSt aomdlSt' : InteractiveState n}
    {out : Explained (ZMod n) (M × ZMod n) (AGM.Group n E)}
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

/-- Deterministic extraction on any accepted non-`bad` trace of `runCore`. -/
theorem run_extract {qS : ℕ} {xs : List (ZMod n)}
    (adv : AlgebraicEufAdversary n E M)
    (hxs : xs.length = 2 * qS + 1)
    (hbud : IsQueryBoundP
      (adv.main (AGM.initial C.G (((xs.map C.mulG)[0]?).getD 0)))
      (fun q => isSignQuery q = true) qS)
    {accepted : Bool} {f : EufForge n E M}
    {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (hmem : (((accepted, f), st), aomdlSt) ∈ support
      ((simulateQ (aomdlHandler C) (runCore C qS (xs.map C.mulG) adv)).run ⟨xs, [], false⟩))
    (hacc : accepted = true)
    (hnotBad : st.bad = false) :
    ∀ p ∈ support
      ((simulateQ (aomdlHandler C) (postForgeExtract C qS accepted f st)).run aomdlSt),
      interactiveWinsBool p.2 p.1 = true := by
  subst hacc
  set Xs := xs.map C.mulG
  set pk1 := (Xs[0]?).getD 0
  have hinitAlg : IsAlgebraic
      (AGM.representedBasis C Xs (RedState.init (n := n) (E := E) (X := X) (M := M) qS).reps)
      (adv.main (AGM.initial C.G pk1)) := by
    cases xs with
    | nil => simp at hxs
    | cons x0 xs' =>
      have hlen' : (x0 :: xs').length = 2 * qS + 1 := hxs
      have hpk1 : pk1 = C.mulG x0 := by simp [pk1, Xs]
      have hbasis := AGM.representedBasis_initial C x0 xs'
      simp only [RedState.init, hlen'] at hbasis ⊢
      rw [hbasis, hpk1]
      exact adv.algebraic (AGM.initial C.G (C.mulG x0))
  unfold runCore at hmem
  simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨⟨out, stSim⟩, aomdlSim⟩, hsimMem, hfinMem⟩ := hmem
  obtain ⟨⟨bSim, hinvSim⟩, houtValid⟩ := simulate_redHandler_spec C
    (adv.main (AGM.initial C.G pk1)) (redInv_init C qS xs hxs) hinitAlg hbud hsimMem
  rw [simulate_liftRedProb, support_map] at hfinMem
  obtain ⟨⟨⟨accFin, fFin⟩, stFin⟩, hfinProb, hEqFin⟩ := hfinMem
  simp only [Prod.mk.injEq] at hEqFin
  obtain ⟨⟨⟨haccEq, hfEq⟩, hstEq0⟩, haomdlEq⟩ := hEqFin
  subst haccEq hfEq hstEq0 haomdlEq
  unfold redFinishProb at hfinProb
  set fDec := decodeExplainedForge out
  by_cases hgoodFin : fDec.L.length < n ∧ fDec.R ≠ 0
  · obtain ⟨hLlt, hR0⟩ := hgoodFin
    have hpreFalse : (!(decide (fDec.L.length < n) && decide (fDec.R ≠ 0))) = false := by
      simp [hLlt, hR0]
    change _ ∈ support (StateT.run (if (!(decide (fDec.L.length < n) &&
        decide (fDec.R ≠ 0))) = true then _ else _) stSim) at hfinProb
    rw [hpreFalse] at hfinProb
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
      StateT.run_get, pure_bind, mem_support_bind_iff] at hfinProb
    set repR := AGM.flattenAt (2 * qS + 1) stSim.reps out 0
    set rL := (List.range fDec.L.length).map fun k =>
      AGM.flattenAt (2 * qS + 1) stSim.reps out (k + 1)
    have hreps' : ∀ r ∈ stSim.reps, r.betas.length = xs.length := by
      rw [hinvSim.xs_len]; exact hinvSim.reps_len
    have hrepREval : repR.eval C Xs = fDec.R := by
      have hf := AGM.eval_flattenAt C xs stSim.reps hreps' out houtValid 0
      rw [hinvSim.xs_len] at hf
      simpa [repR, fDec, decodeExplainedForge, decodeForge, Xs] using hf
    have hrLen : ∀ k < fDec.L.length,
        ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).betas.length = 2 * qS + 1 := by
      intro k hk; simp [rL, hk]
    have hrEval : ∀ k < fDec.L.length,
        ((rL[k]?).getD (AlgRep.zero (2 * qS + 1))).eval C Xs = (fDec.L[k]?).getD 0 := by
      intro k hk
      have hf := AGM.eval_flattenAt C xs stSim.reps hreps' out houtValid (k + 1)
      rw [hinvSim.xs_len] at hf
      have hLk : fDec.L[k] = (((out.value.groups ())[k + 1]?).getD 0).val := by
        have hkGs : k + 1 < (out.value.groups ()).length := by
          have hk' := hk
          simp only [fDec, decodeExplainedForge, decodeForge,
            List.length_map, List.length_drop] at hk'
          omega
        simp [fDec, decodeExplainedForge, decodeForge, hkGs]
      simp [rL, hk, Xs, hf, hLk]
    obtain ⟨⟨Qpt, st1⟩, hm1, hfin1⟩ := hfinProb
    obtain ⟨hinv1, ⟨tg0, htg0, htg0L, htg0Q⟩, _, _, _, _, _, _, _, _, _, _⟩ :=
      ensureKeyListProb_spec C hinvSim hLlt hrLen hrEval hm1
    by_cases hQ0 : Qpt = 0
    · simp [hQ0] at hfin1
    · simp only [hQ0, ↓reduceIte] at hfin1
      rw [StateT.run_bind, mem_support_bind_iff] at hfin1
      obtain ⟨⟨eFin, st2⟩, hm2, hfin2⟩ := hfin1
      obtain ⟨hinv2, _, _, ⟨ts0, hts0, hts0Dom, _⟩, htgSub2, _, _, _, _, _, _, _, _, _⟩ :=
        redQueryHsigProb_spec C hinv1 hR0 hQ0 (by simp [repR]) hrepREval hm2
      simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hfin2
      obtain ⟨⟨hwinBool, rfl⟩, hstFin⟩ := hfin2
      subst stFin
      have hwin : eufWin C (challengeFinalRed st2) (aggCoefFinalRed st2) pk1 st2.Q fDec := by
        have hwinBool' : eufWinBool C (challengeFinalRed st2) (aggCoefFinalRed st2)
            pk1 st2.Q fDec = true := hwinBool.symm
        unfold eufWinBool at hwinBool'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hwinBool'
        obtain ⟨⟨⟨⟨hpk, hlt⟩, hr⟩, hns⟩, hka⟩ := hwinBool'
        cases hkey : keyAgg (aggCoefFinalRed st2) fDec.L with
        | none => simp [hkey] at hka
        | some ctx =>
          simp only [hkey] at hka
          exact ⟨hpk, hlt, hr, hns, ctx, hkey, hka⟩
      obtain ⟨hpkIn, _, _, hnotSigned, ctx, hkeyAgg, hver⟩ := hwin
      have htg0Mem : tg0 ∈ st2.taggs := htgSub2 tg0 htg0
      unfold postForgeExtract
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hfTg : st2.taggs.find? (fun tg => decide (tg.L = fDec.L)) with
      | none =>
        exact absurd (decide_eq_true htg0L) (List.find?_eq_none.mp hfTg tg0 htg0Mem)
      | some tgStar =>
        have htgMem := List.mem_of_find?_eq_some hfTg
        have htgL : tgStar.L = fDec.L :=
          of_decide_eq_true (List.find?_some
            (p := fun tg : Guards.TaggEntry n E X M => decide (tg.L = fDec.L)) hfTg)
        obtain ⟨_, _, htgQsum, htgQLen, htgQEval, _⟩ := hinv2.tagg_eval tgStar htgMem
        obtain ⟨_, _, htg0Qsum, _, _, _⟩ := hinv2.tagg_eval tg0 htg0Mem
        have htgQEq : tgStar.Q = Qpt := by
          rw [htgQsum, htgL, ← htg0L, ← htg0Qsum, htg0Q]
        have hdomEq0 : ts0.dom = (C.x fDec.R, C.x tgStar.Q, fDec.m) := by
          rw [hts0Dom, htgQEq]
        cases hfTs : st2.tsigs.find?
            (fun ts => decide (ts.dom = (C.x fDec.R, C.x tgStar.Q, fDec.m))) with
        | none =>
          exact absurd (decide_eq_true hdomEq0) (List.find?_eq_none.mp hfTs ts0 hts0)
        | some tsStar =>
          have htsMem := List.mem_of_find?_eq_some hfTs
          have htsDom : tsStar.dom = (C.x fDec.R, C.x tgStar.Q, fDec.m) :=
            of_decide_eq_true
              (List.find?_some
                (p := fun ts : Guards.TsigEntry n E X M =>
                  decide (ts.dom = (C.x fDec.R, C.x tgStar.Q, fDec.m))) hfTs)
          obtain ⟨⟨mTs, htsDomDef⟩, htsR0, _, htsRLen, htsREval, _, htsLk⟩ :=
            hinv2.tsig_eval tsStar htsMem
          have hdomPair : (C.x tsStar.R, C.x tsStar.Q, mTs) =
              (C.x fDec.R, C.x tgStar.Q, fDec.m) := htsDomDef.symm.trans htsDom
          simp only [Prod.mk.injEq] at hdomPair
          obtain ⟨hxR, hxQ, hmEq⟩ := hdomPair
          have hctxQ : ctx.Q = tgStar.Q := by
            unfold keyAgg aggCoefFinalRed at hkeyAgg
            dsimp only at hkeyAgg
            split_ifs at hkeyAgg with hsum0
            cases hkeyAgg
            rw [htgQsum, htgL]
          have hverTs : verify C (challengeFinalRed st2) (C.x tgStar.Q) mTs
              (C.x tsStar.R, fDec.s) = true := by
            rw [hxR, hmEq, ← hctxQ]
            exact hver
          have hchalEq : challengeFinalRed st2 (C.x tsStar.R) (C.x tgStar.Q) mTs =
              tsStar.e := by
            unfold challengeFinalRed
            have hd : (C.x tsStar.R, C.x tgStar.Q, mTs) = tsStar.dom := by
              rw [htsDomDef, hxQ]
            rw [hd]
            unfold Guards.lookupTbl at htsLk
            cases hf : st2.hsig.find? (fun p => decide (p.1 = tsStar.dom)) with
            | none => simpa [hf] using htsLk
            | some pv => simpa [hf] using htsLk
          have hforgeScalar : (Guards.tsigRepF C tsStar tgStar).dlog aomdlSim.xs = fDec.s := by
            rw [hinvSim.aomdl_xs]
            have hf := Extraction.forge_scalar_eq C htsR0 (htgQEq ▸ hQ0) htsREval htgQEval
              (htsRLen.trans htgQLen.symm) hverTs
            rw [hchalEq] at hf
            exact hf
          have hnd : NonDeg qS (Guards.tsigRepF C tsStar tgStar) st2.slots :=
            Guards.nondeg_of_win_and_not_bad C (hinv2.guard_inv hnotBad)
              htsMem htgMem (htgQEq ▸ hQ0) hxQ.symm htsDom
              (htgL ▸ hpkIn) (htgL ▸ hnotSigned)
          dsimp only
          rw [hfTs]
          exact Extraction.postForgeSolve_wins C qS fDec.s (Guards.tsigRepF C tsStar tgStar)
            st2.slots aomdlSim
            hinv2.aomdl_aborted
            ((congrArg List.length hinv2.aomdl_xs).trans hinv2.xs_len)
            hinv2.aomdl_count hinv2.aomdl_reps
            (by simp [Guards.tsigRepF, htsRLen, htgQLen])
            hforgeScalar hnd
            (fun j hj eq hs => by rw [hinv2.aomdl_xs]; exact hinv2.slots_dlog j hj eq hs)
  · have hpreTrue : (!(decide (fDec.L.length < n) && decide (fDec.R ≠ 0))) = true := by
      by_cases h1 : fDec.L.length < n <;> simp_all
    change _ ∈ support (StateT.run (if (!(decide (fDec.L.length < n) &&
        decide (fDec.R ≠ 0))) = true then _ else _) stSim) at hfinProb
    rw [hpreTrue] at hfinProb
    simp at hfinProb

end Soundness

end Taproot.MuSig2EUF.Reduction
