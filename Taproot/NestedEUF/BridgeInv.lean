import Taproot.NestedEUF.ReductionDefs
import Taproot.MuSig2EUF.ReductionDefs

open OracleComp OracleSpec GroupModel.Interaction

/-!
# Slot invariant for the nested erasure bridge

Minimal invariant of `agmReduction` needed to erase the algebraic metadata of `RedState`.
Every handler of the reduction either leaves the Round 1 session list `S` and the slot
counter `nextSlot` untouched (`SlotPres`), or is the Round 1 `Sign` step, which opens
exactly the next pre-allocated slot, or is `Sign''`, which only changes the interactive
AOMDL state through `DLog` (leaving the challenge secrets `xs` fixed).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.style.setOption false
set_option linter.flexible false

namespace Taproot.NestedEUF.Bridge

open Curve BIP340 DLC MuSig2 MuSig2Security
open AOMDL (AlgRep InteractiveState AomdlFullSpec queryCh queryDLog aomdlHandler)
open Taproot.MuSig2EUF (HaggDom HnonDom HsigDom plainReply aggCoefOf)
open Taproot.MuSig2EUF.Extraction (embedPartialSignRep signCoeff)
open Reduction

section Inv

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

/-- Slot invariant across `(st, aomdlSt)` with remaining Round 1 `Sign` budget `budget`. -/
structure BridgeInv (qS : ℕ) (xs : List (ZMod n)) (budget : ℕ)
    (st : RedState n E X M) (aomdlSt : InteractiveState n) : Prop where
  xs_len : xs.length = 2 * qS + 1
  aomdl_xs : aomdlSt.xs = xs
  budget_le : st.nextSlot + budget ≤ qS
  s_inv : ∀ p ∈ st.S,
    p.2.slot < st.nextSlot ∧
      p.2.R1 = ((xs.map C.mulG)[1 + 2 * p.2.slot]?).getD 0 ∧
      p.2.R2 = ((xs.map C.mulG)[2 + 2 * p.2.slot]?).getD 0

/-- `BridgeInv` holds right after pre-allocating `2 * qS + 1` challenges. -/
theorem bridgeInv_init (qS : ℕ) (xs : List (ZMod n)) (hxs : xs.length = 2 * qS + 1) :
    BridgeInv C qS xs qS (RedState.init (n := n) (E := E) (X := X) (M := M) qS)
      ⟨xs, [], false⟩ where
  xs_len := hxs
  aomdl_xs := rfl
  budget_le := by simp [RedState.init]
  s_inv := by intro _ h; cases h

/-- A `StateT RedState ProbComp` step leaves `nextSlot` alone and never adds to `S`. -/
def SlotPres {α : Type} (mx : StateT (RedState n E X M) ProbComp α) : Prop :=
  ∀ (st : RedState n E X M) (a : α) (st' : RedState n E X M),
    (a, st') ∈ support (mx.run st) →
      st'.nextSlot = st.nextSlot ∧ ∀ p ∈ st'.S, p ∈ st.S

theorem BridgeInv.of_slotPres {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    (hinv : BridgeInv C qS xs budget st aomdlSt)
    (hnext : st'.nextSlot = st.nextSlot) (hS : ∀ p ∈ st'.S, p ∈ st.S) :
    BridgeInv C qS xs budget st' aomdlSt where
  xs_len := hinv.xs_len
  aomdl_xs := hinv.aomdl_xs
  budget_le := by rw [hnext]; exact hinv.budget_le
  s_inv := fun p hp => by
    rw [hnext]; exact hinv.s_inv p (hS p hp)

theorem slotPres_bind {α β : Type} {mx : StateT (RedState n E X M) ProbComp α}
    {f : α → StateT (RedState n E X M) ProbComp β}
    (hm : SlotPres mx) (hf : ∀ a, SlotPres (f a)) : SlotPres (mx >>= f) := by
  intro st b st' hmem
  rw [StateT.run_bind, mem_support_bind_iff] at hmem
  obtain ⟨⟨a, s1⟩, h1, h2⟩ := hmem
  obtain ⟨hn1, hS1⟩ := hm st a s1 h1
  obtain ⟨hn2, hS2⟩ := hf a s1 b st' h2
  exact ⟨hn2.trans hn1, fun p hp => hS1 p (hS2 p hp)⟩

theorem slotPres_pure {α : Type} (a : α) :
    SlotPres (pure a : StateT (RedState n E X M) ProbComp α) := by
  intro st b st' hmem
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  obtain ⟨_, rfl⟩ := hmem
  exact ⟨rfl, fun p hp => hp⟩

theorem slotPres_get_bind {α : Type} {f : RedState n E X M → StateT (RedState n E X M) ProbComp α}
    (hf : ∀ st (a : α) st', (a, st') ∈ support ((f st).run st) →
      st'.nextSlot = st.nextSlot ∧ ∀ p ∈ st'.S, p ∈ st.S) :
    SlotPres (get >>= f) := by
  intro st a st' hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  exact hf st a st' hmem

theorem slotPres_mapM {α β : Type} {f : α → StateT (RedState n E X M) ProbComp β}
    (hf : ∀ a, SlotPres (f a)) : ∀ l : List α, SlotPres (l.mapM f)
  | [] => by simpa using slotPres_pure []
  | a :: l => by
    simp only [List.mapM_cons]
    exact slotPres_bind (hf a) fun b =>
      slotPres_bind (slotPres_mapM hf l) fun bs => by simpa using slotPres_pure (b :: bs)

theorem slotPres_get_bind' {α : Type}
    {f : RedState n E X M → StateT (RedState n E X M) ProbComp α}
    (hf : ∀ st, SlotPres (f st)) : SlotPres (get >>= f) := by
  intro st a st' hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  exact hf st st a st' hmem

theorem slotPres_redQueryHagg (dom : HaggDom E) :
    SlotPres (redQueryHagg (n := n) (X := X) (M := M) dom) := by
  unfold redQueryHagg
  refine slotPres_get_bind ?_
  intro st a st' hmem
  cases hf : st.hagg.find? (fun p => decide (p.1 = dom)) with
  | some pv =>
    rw [hf] at hmem
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    exact ⟨rfl, fun p hp => hp⟩
  | none =>
    rw [hf] at hmem
    simp [StateT.run_bind, StateT.run_monadLift, StateT.run_set] at hmem
    subst hmem
    exact ⟨rfl, fun _ hp => hp⟩

theorem slotPres_ensureKeyList (qS : ℕ) (pk1 : E) (L : List E)
    (rL : List (AlgRep (ZMod n))) :
    SlotPres (ensureKeyList (n := n) (X := X) (M := M) C qS pk1 L rL) := by
  -- After sampling coefficients, a fresh list only updates `taggs` / `linForms` / `bad`.
  intro st Qpt st' hmem
  revert hmem
  simp only [ensureKeyList, StateT.run_bind, StateT.run_get, pure_bind]
  intro hmem
  rw [mem_support_bind_iff] at hmem
  obtain ⟨⟨coefs, s1⟩, h1, h2⟩ := hmem
  obtain ⟨hn1, hS1⟩ := slotPres_mapM (fun P' => slotPres_redQueryHagg (n := n) (X := X)
    (M := M) (L, P')) L st coefs s1 h1
  by_cases hfresh : decide (L ∉ st.taggs.map (·.L)) = true
  · -- `wasFresh` is computed from `st0 = st`, not `s1`.
    have hfresh' : decide (L ∉ st.taggs.map (·.L)) = true := hfresh
    simp only [hfresh', ↓reduceIte] at h2
    simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_set, StateT.run_pure,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨hn1, hS1⟩
  · have hfreshF : decide (L ∉ st.taggs.map (·.L)) = false :=
      Bool.eq_false_iff.mpr hfresh
    simp only [hfreshF, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at h2
    obtain ⟨_, rfl⟩ := h2
    exact ⟨hn1, hS1⟩

theorem slotPres_redOracleHagg (qS : ℕ) (pk1 : E) (L : List E)
    (rL : List (AlgRep (ZMod n))) (P : E) :
    SlotPres (redOracleHagg (n := n) (X := X) (M := M) C qS pk1 L rL P) := by
  unfold redOracleHagg
  split_ifs
  · exact slotPres_bind (slotPres_ensureKeyList C qS pk1 L rL) fun _ =>
      slotPres_redQueryHagg (L, P)
  · exact slotPres_redQueryHagg (L, P)

theorem slotPres_redQueryHnonInt (qS : ℕ) (R1 R2 Q : E) :
    SlotPres (redQueryHnonInt (n := n) (X := X) (M := M) C qS R1 R2 Q) := by
  unfold redQueryHnonInt
  refine slotPres_get_bind ?_
  intro st a st' hmem
  cases hf : st.hnonInt.find? (fun p => decide (p.1 = (R1, R2, C.x Q))) with
  | some pv =>
    rw [hf] at hmem
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    exact ⟨rfl, fun p hp => hp⟩
  | none =>
    rw [hf] at hmem
    simp [StateT.run_bind, StateT.run_monadLift, StateT.run_set] at hmem
    subst hmem
    exact ⟨rfl, fun _ hp => hp⟩

theorem slotPres_redOracleHnonInt (qS : ℕ) (R1 R2 Q : E) :
    SlotPres (redOracleHnonInt (n := n) (X := X) (M := M) C qS R1 R2 Q) := by
  unfold redOracleHnonInt
  split_ifs
  · exact slotPres_pure _
  · exact slotPres_redQueryHnonInt C qS R1 R2 Q

theorem slotPres_redQueryHnon (qS : ℕ) (R1 R2 Q : E) (m : M) :
    SlotPres (redQueryHnon (n := n) (X := X) C qS R1 R2 Q m) := by
  unfold redQueryHnon
  refine slotPres_get_bind ?_
  intro st a st' hmem
  cases hf : st.hnon.find? (fun p => decide (p.1 = (R1, R2, C.x Q, m))) with
  | some pv =>
    rw [hf] at hmem
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    exact ⟨rfl, fun p hp => hp⟩
  | none =>
    rw [hf] at hmem
    simp [StateT.run_bind, StateT.run_monadLift, StateT.run_set] at hmem
    subst hmem
    exact ⟨rfl, fun _ hp => hp⟩

theorem slotPres_redOracleHnon (qS : ℕ) (R1 R2 Q : E) (m : M) :
    SlotPres (redOracleHnon (n := n) (X := X) C qS R1 R2 Q m) := by
  unfold redOracleHnon
  split_ifs
  · exact slotPres_pure _
  · exact slotPres_redQueryHnon C qS R1 R2 Q m

theorem slotPres_redQueryHsig (qS : ℕ) (pk1 : E) (R : E) (repR : AlgRep (ZMod n))
    (Q : E) (m : M) :
    SlotPres (redQueryHsig (n := n) (E := E) C qS pk1 R repR Q m) := by
  unfold redQueryHsig
  refine slotPres_get_bind ?_
  intro st a st' hmem
  cases hf : st.hsig.find? (fun p => decide (p.1 = (C.x R, C.x Q, m))) with
  | some pv =>
    rw [hf] at hmem
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    exact ⟨rfl, fun p hp => hp⟩
  | none =>
    rw [hf] at hmem
    simp [StateT.run_bind, StateT.run_monadLift, StateT.run_set] at hmem
    subst hmem
    exact ⟨rfl, fun _ hp => hp⟩

theorem slotPres_redOracleHsig (qS : ℕ) (pk1 : E) (R : E) (repR : AlgRep (ZMod n))
    (Q : E) (m : M) :
    SlotPres (redOracleHsig (n := n) (E := E) C qS pk1 R repR Q m) := by
  unfold redOracleHsig
  split_ifs
  · exact slotPres_pure _
  · exact slotPres_redQueryHsig C qS pk1 R repR Q m

theorem slotPres_redOracleSign' (qS : ℕ) (Xs : List E)
    (sid : ℕ) (m : M) (sizes honestIdxs : List ℕ)
    (q : Explained (ZMod n) (Request M) (AGM.Group n E)) :
    SlotPres (redOracleSign' (n := n) (X := X) C qS Xs sid m sizes honestIdxs q) := by
  unfold redOracleSign'
  refine slotPres_get_bind' fun st0 => ?_
  split
  · exact slotPres_pure _
  · dsimp only
    split_ifs
    · exact slotPres_pure _
    · refine slotPres_bind (slotPres_mapM (fun d =>
        slotPres_ensureKeyList (n := n) (X := X) (M := M) C qS _ _ _) _) fun Qs => ?_
      split_ifs
      · exact slotPres_pure _
      · refine slotPres_bind (slotPres_mapM (fun j =>
          slotPres_redQueryHnonInt (n := n) (X := X) (M := M) C qS _ _ _) _) fun bInts => ?_
        refine slotPres_bind (slotPres_redQueryHnon C qS _ _ _ _) fun b₀ => ?_
        refine slotPres_bind (slotPres_redQueryHsig C qS _ _ _ _ _) fun c => ?_
        intro st a st' hmem
        simp [StateT.run_bind, StateT.run_get, StateT.run_set] at hmem
        obtain ⟨_, rfl⟩ := hmem
        exact ⟨rfl, fun p hp => (List.mem_filter.mp hp).1⟩

/-- Simulating `liftRedProb m` under `aomdlHandler C` runs `m.run st` directly in
`ProbComp` and leaves `aomdlSt` unchanged. -/
@[simp] theorem simulate_liftRedProb {α : Type}
    (m : StateT (RedState n E X M) ProbComp α)
    (st : RedState n E X M) (aomdlSt : InteractiveState n) :
    (simulateQ (aomdlHandler C) ((liftRedProb m).run st)).run aomdlSt =
      (·, aomdlSt) <$> m.run st :=
  Taproot.MuSig2EUF.Reduction.simulate_liftComp_aomdl C (m.run st) aomdlSt

theorem mem_support_liftRedProb_plainReply {α : Type}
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

/-- Round 1 `Sign` opens exactly the next pre-allocated slot. -/
theorem bridgeInv_redOracleSign {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt : InteractiveState n}
    {sid : ℕ} {reply : Message Bool (AGM.Group n E)}
    (hinv : BridgeInv C qS xs budget st aomdlSt) (hbud : 0 < budget)
    (hmem : (reply, st') ∈ support
      ((redOracleSign qS (xs.map C.mulG) sid).run st)) :
    BridgeInv C qS xs (budget - 1) st' aomdlSt := by
  have hjlt : st.nextSlot < qS := by have := hinv.budget_le; omega
  unfold redOracleSign at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases hused : sid ∈ st.usedSids
  · simp only [hused, ↓reduceIte, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    exact { hinv with budget_le := by have := hinv.budget_le; omega }
  · simp only [hused, ↓reduceIte, hjlt, StateT.run_bind, StateT.run_set,
      pure_bind, StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨_, rfl⟩ := hmem
    refine
      { xs_len := hinv.xs_len
        aomdl_xs := hinv.aomdl_xs
        budget_le := by dsimp only; have := hinv.budget_le; omega
        s_inv := fun p hp => ?_ }
    rcases List.mem_cons.mp hp with rfl | hpOld
    · exact ⟨Nat.lt_succ_self _, rfl, rfl⟩
    · obtain ⟨h1, h2, h3⟩ := hinv.s_inv p hpOld
      exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩

/-- `Sign''` queries `DLog` only: slot counter, `S` and the challenge secrets are fixed. -/
theorem bridgeInv_redOracleSign'' {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt aomdlSt' : InteractiveState n}
    {sid : ℕ} {res : Option (ZMod n)}
    (hinv : BridgeInv C qS xs budget st aomdlSt)
    (hmem : ((res, st'), aomdlSt') ∈ support
      ((simulateQ (aomdlHandler C)
        ((redOracleSign'' C qS (((xs.map C.mulG)[0]?).getD 0) sid).run st)).run aomdlSt)) :
    BridgeInv C qS xs budget st' aomdlSt' := by
  unfold redOracleSign'' at hmem
  rw [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases hfind : st.S'.find? (fun p => decide (p.1 = sid)) with
  | none =>
    rw [hfind] at hmem
    simp only [StateT.run_pure, simulateQ_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hmem
    exact hinv
  | some pairS' =>
    rcases pairS' with ⟨sidFound, primed⟩
    rw [hfind] at hmem
    set aProd := ((List.range primed.tree.length).map fun d =>
      aggCoefOf st.hagg ((primed.tree[d]?).getD [])
        (honestKeyAt st.hagg (((xs.map C.mulG)[0]?).getD 0) primed.tree d)).prod
    set r := embedPartialSignRep qS primed.slot primed.bCheck primed.c
      aProd (gOf C primed.ctx) primed.ctx.gacc (C.hasEvenY primed.R)
    have hrLen : r.betas.length = aomdlSt.xs.length := by
      simp [r, hinv.aomdl_xs, hinv.xs_len]
    have hdlogSim :
        (simulateQ (aomdlHandler C) (queryDLog (E := E) r)).run aomdlSt =
          pure (some (r.dlog aomdlSt.xs), { aomdlSt with reps := aomdlSt.reps ++ [r] }) := by
      simp [queryDLog, aomdlHandler, AOMDL.oracleDLog, hrLen, StateT.run_bind,
        StateT.run_get, StateT.run_set, StateT.run_map]
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
      simulateQ_bind] at hmem
    rw [hdlogSim, pure_bind] at hmem
    simp only [StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure, simulateQ_pure,
      support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
    obtain ⟨⟨_, rfl⟩, rfl⟩ := hmem
    exact { xs_len := hinv.xs_len
            aomdl_xs := hinv.aomdl_xs
            budget_le := hinv.budget_le
            s_inv := hinv.s_inv }

theorem slotPres_getHagg {α : Type}
    (rLf : RedState n E X M → List (AlgRep (ZMod n))) (qS : ℕ) (pk1 : E) (L : List E)
    (P : E) (g : ZMod n → α) :
    SlotPres (do
      let st ← get
      let v ← redOracleHagg C qS pk1 L (rLf st) P
      pure (g v) : StateT (RedState n E X M) ProbComp α) := by
  refine slotPres_get_bind' fun st0 => ?_
  exact slotPres_bind (slotPres_redOracleHagg C qS pk1 L (rLf st0) P) fun v =>
    slotPres_pure _

theorem slotPres_getHsig {α : Type} (qS : ℕ) (pk1 : E)
    (repRf : RedState n E X M → AlgRep (ZMod n)) (R Q : E) (m : M) (g : ZMod n → α) :
    SlotPres (do
      let st ← get
      let c ← redOracleHsig C qS pk1 R (repRf st) Q m
      pure (g c) : StateT (RedState n E X M) ProbComp α) := by
  refine slotPres_get_bind' fun st0 => ?_
  exact slotPres_bind (slotPres_redOracleHsig C qS pk1 R (repRf st0) Q m) fun v =>
    slotPres_pure _

/-- Single-query invariant preservation of `redHandler` under `aomdlHandler C`. -/
theorem bridgeInv_redHandler {qS budget : ℕ} {xs : List (ZMod n)}
    {st st' : RedState n E X M} {aomdlSt aomdlSt' : InteractiveState n}
    {q : Explained (ZMod n) (Request M) (AGM.Group n E)}
    {reply : Message (Reply n M q.value.data) (AGM.Group n E)}
    (hinv : BridgeInv C qS xs budget st aomdlSt)
    (hbud : ¬ (isSignQuery q = true) ∨ 0 < budget)
    (hmem : ((reply, st'), aomdlSt') ∈ support
      ((simulateQ (aomdlHandler C)
        ((redHandler C qS (xs.map C.mulG) q).run st)).run aomdlSt)) :
    BridgeInv C qS xs (if isSignQuery q = true then budget - 1 else budget) st' aomdlSt' := by
  have hslot : ∀ {α : Type} (mx : StateT (RedState n E X M) ProbComp α), SlotPres mx →
      ∀ (reply' : α)
        (hmem' : ((reply', st'), aomdlSt') ∈ support
          ((simulateQ (aomdlHandler C)
            ((liftRedProb mx).run st)).run aomdlSt)),
        BridgeInv C qS xs budget st' aomdlSt' := by
    intro α mx hmx reply' hmem'
    rw [simulate_liftRedProb, support_map] at hmem'
    obtain ⟨⟨v, stMid⟩, hm, hEq⟩ := hmem'
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨⟨_, rfl⟩, rfl⟩
    obtain ⟨hn, hS⟩ := hmx st v stMid hm
    exact hinv.of_slotPres C hn hS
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
    rw [hstEq.2, haomdl]
    exact hinv
  | hagg arity =>
    simp only [isSignQuery, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Reply] at reply hmem
    simp only [redHandler] at hmem
    exact hslot _ (slotPres_getHagg _ _ _ _ _ _ _) _ hmem
  | hnonInt =>
    simp only [isSignQuery, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Reply] at reply hmem
    simp only [redHandler] at hmem
    exact hslot _ (slotPres_bind (slotPres_redOracleHnonInt C qS _ _ _) fun _ =>
      slotPres_pure _) _ hmem
  | hnon m =>
    simp only [isSignQuery, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Reply] at reply hmem
    simp only [redHandler] at hmem
    exact hslot _ (slotPres_bind (slotPres_redOracleHnon C qS _ _ _ _) fun _ =>
      slotPres_pure _) _ hmem
  | hsig m =>
    simp only [isSignQuery, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Reply] at reply hmem
    simp only [redHandler] at hmem
    exact hslot _ (slotPres_getHsig C qS _ _ _ _ _ _) _ hmem
  | sign sid =>
    have hbPos : 0 < budget := hbud.resolve_left (by simp [isSignQuery])
    simp only [isSignQuery, ↓reduceIte]
    dsimp only [Reply] at reply hmem
    change _ ∈ support ((simulateQ (aomdlHandler C)
        ((liftRedProb (redOracleSign qS (xs.map C.mulG) sid)).run st)).run aomdlSt) at hmem
    rw [simulate_liftRedProb, support_map] at hmem
    obtain ⟨⟨repMid, stMid⟩, hm, hEq⟩ := hmem
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨⟨rfl, rfl⟩, rfl⟩
    exact bridgeInv_redOracleSign C hinv hbPos hm
  | sign' sid m sizes honestIdxs =>
    simp only [isSignQuery, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Reply] at reply hmem
    simp only [redHandler] at hmem
    exact hslot _ (slotPres_bind (slotPres_redOracleSign' C _ _ _ _ _ _ _) fun _ =>
      slotPres_pure _) _ hmem
  | sign'' sid =>
    simp only [isSignQuery, Bool.false_eq_true, ↓reduceIte]
    dsimp only [Reply] at reply hmem
    change _ ∈ support ((simulateQ (aomdlHandler C)
      (((do
          let res ← redOracleSign'' C qS (((xs.map C.mulG)[0]?).getD 0) sid
          pure (plainReply res)).run st))).run aomdlSt) at hmem
    rw [bind_pure_comp, StateT.run_map, simulateQ_map, StateT.run_map, support_map] at hmem
    obtain ⟨⟨⟨res, stMid⟩, aomdlMid⟩, hm, hEq⟩ := hmem
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨⟨_, rfl⟩, rfl⟩
    exact bridgeInv_redOracleSign'' C hinv hm

end Inv

end Taproot.NestedEUF.Bridge
