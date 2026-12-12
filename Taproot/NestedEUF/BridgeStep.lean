import Taproot.NestedEUF.BridgeInv

open OracleComp OracleSpec GroupModel.Interaction

/-!
# Stepwise erasure from the nested `agmReduction` to pre-sampled `NState`

For any fixed challenge vector `xs : List (ZMod n)` of length `2 * qS + 1`, erasing the
algebraic metadata (`reps`, `taggs`, `tnonInts`, `tnons`, `tsigs`, `slots`) from `RedState`
via `toNState xs` yields exact syntactic `ProbComp` equality with the pre-sampled game
handler `presampledNestedHandler C qS xs`.
-/

set_option linter.style.setOption false
set_option linter.flexible false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace Taproot.NestedEUF.Bridge

open Curve BIP340 DLC MuSig2 MuSig2Security
open AOMDL (AlgRep InteractiveState AomdlFullSpec queryCh queryDLog aomdlHandler)
open Taproot.MuSig2EUF (HaggDom HnonDom HsigDom OpenSession plainReply aggCoefOf)
open Taproot.MuSig2EUF.Extraction (embedPartialSignRep signCoeff)
open Reduction

section Presampled

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

/-- Lift a `StateT NState ProbComp` computation to `StateT (NState × ℕ) ProbComp`
leaving the pre-sampled slot counter unchanged. -/
def liftSlot {α : Type} (m : StateT (NState n E X M) ProbComp α) :
    StateT (NState n E X M × ℕ) ProbComp α :=
  fun p => (fun r => (r.1, (r.2, p.2))) <$> m.run p.1

@[simp] theorem run_liftSlot {α : Type}
    (m : StateT (NState n E X M) ProbComp α) (st : NState n E X M) (j : ℕ) :
    (liftSlot m).run (st, j) = (fun r => (r.1, (r.2, j))) <$> m.run st := rfl

/-- Pre-sampled Round 1 `Sign(sid)` step consuming `(xs[1 + 2*j], xs[2 + 2*j])`. -/
def presampledSign (qS : ℕ) (xs : List (ZMod n)) (sid : ℕ) :
    StateT (NState n E X M × ℕ) ProbComp (Message Bool (AGM.Group n E)) :=
  fun p =>
    let st := p.1
    let j := p.2
    if sid ∈ st.usedSids then
      pure (⟨false, fun _ => []⟩, (st, j))
    else if j < qS then
      let k1 := (xs[1 + 2 * j]?).getD 0
      let k2 := (xs[2 + 2 * j]?).getD 0
      pure (⟨true, fun _ => [⟨C.mulG k1⟩, ⟨C.mulG k2⟩]⟩,
        ({ st with
            S := (sid, ⟨k1, k2⟩) :: st.S
            usedSids := sid :: st.usedSids }, j + 1))
    else
      pure (⟨false, fun _ => []⟩, (st, j))

/-- Plain `QueryImpl` identical to `nestedHandler C` except Round 1 `Sign` reads
pre-sampled nonces from `xs`. -/
noncomputable def presampledNestedHandler (qS : ℕ) (xs : List (ZMod n)) :
    QueryImpl (plainSpec (AGM.Group n E) (Request M) (Reply n M))
      (StateT (NState n E X M × ℕ) ProbComp) where
  toFun msg :=
    show StateT (NState n E X M × ℕ) ProbComp
        (Message (Reply n M msg.data) (AGM.Group n E)) from
      match msg.data with
      | .sign sid => presampledSign C qS xs sid
      | .random k => liftSlot (nestedHandler C ⟨.random k, msg.groups⟩)
      | .hagg arity => liftSlot (nestedHandler C ⟨.hagg arity, msg.groups⟩)
      | .hnonInt => liftSlot (nestedHandler C ⟨.hnonInt, msg.groups⟩)
      | .hnon m => liftSlot (nestedHandler C ⟨.hnon m, msg.groups⟩)
      | .hsig m => liftSlot (nestedHandler C ⟨.hsig m, msg.groups⟩)
      | .sign' sid m sizes honestIdxs =>
        liftSlot (nestedHandler C ⟨.sign' sid m sizes honestIdxs, msg.groups⟩)
      | .sign'' sid => liftSlot (nestedHandler C ⟨.sign'' sid, msg.groups⟩)

/-- Joint `(NState, nextSlot)` projection of `RedState`. -/
def stateProj (xs : List (ZMod n)) (st : RedState n E X M) :
    NState n E X M × ℕ :=
  (toNState xs st, st.nextSlot)

theorem proj_bind {α β : Type} (xs : List (ZMod n))
    (mR : StateT (RedState n E X M) ProbComp α)
    (mE : StateT (NState n E X M) ProbComp α)
    (fR : α → StateT (RedState n E X M) ProbComp β)
    (fE : α → StateT (NState n E X M) ProbComp β)
    (st : RedState n E X M)
    (hm : (fun p => (p.1, stateProj xs p.2)) <$> mR.run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$> mE.run (toNState xs st))
    (hf : ∀ a s, (a, s) ∈ support (mR.run st) →
      (fun p => (p.1, stateProj xs p.2)) <$> (fR a).run s =
        (fun p => (p.1, (p.2, s.nextSlot))) <$> (fE a).run (toNState xs s)) :
    (fun p => (p.1, stateProj xs p.2)) <$> (mR >>= fR).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$> (mE >>= fE).run (toNState xs st) := by
  rw [StateT.run_bind, map_bind]
  have hlhs :
      (mR.run st >>= fun p => (fun q => (q.1, stateProj xs q.2)) <$> (fR p.1).run p.2) =
        ((fun p => (p.1, stateProj xs p.2)) <$> mR.run st) >>=
          fun q => (fun r => (r.1, (r.2, q.2.2))) <$> (fE q.1).run q.2.1 := by
    rw [bind_map_left]
    apply bind_congr_of_forall_mem_support
    rintro ⟨a, s⟩ has
    exact hf a s has
  rw [hlhs, hm, bind_map_left, StateT.run_bind, map_bind]

/-- Regroups `x >>= fun a => pure (s a) >>= g` as `(x >>= fun a => pure (s a)) >>= g`,
the shape `proj_bind` consumes. -/
theorem bind_pure_bind_assoc {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β γ : Type} (x : m α) (s : α → β) (g : β → m γ) :
    (x >>= fun a => (pure (s a) : m β) >>= g) = (x >>= fun a => pure (s a)) >>= g := by
  simp [bind_assoc]

theorem find?_map_snd {α β γ : Type} (f : β → γ) (p : α → Bool) :
    ∀ (l : List (α × β)),
      (l.map fun x => (x.1, f x.2)).find? (fun x => p x.1) =
        (l.find? (fun x => p x.1)).map (fun x => (x.1, f x.2))
  | [] => rfl
  | hd :: tl => by
    simp only [List.map_cons, List.find?_cons]
    cases p hd.1 <;> simp [find?_map_snd f p tl]

theorem filter_map_snd {α β γ : Type} (f : β → γ) (p : α → Bool) :
    ∀ (l : List (α × β)),
      (l.filter (fun x => p x.1)).map (fun x => (x.1, f x.2)) =
        (l.map (fun x => (x.1, f x.2))).filter (fun x => p x.1)
  | [] => rfl
  | hd :: tl => by
    simp only [List.filter_cons, List.map_cons]
    cases p hd.1 <;> simp [filter_map_snd f p tl]

theorem proj_redQueryHagg (xs : List (ZMod n)) (dom : HaggDom E)
    (st : RedState n E X M) :
    (fun p => (p.1, stateProj xs p.2)) <$> (redQueryHagg dom).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (queryHagg dom).run (toNState xs st) := by
  unfold redQueryHagg queryHagg
  rw [StateT.run_bind, StateT.run_get, pure_bind,
    StateT.run_bind, StateT.run_get, pure_bind]
  have hh : (toNState xs st).hagg = st.hagg := rfl
  dsimp only
  rw [hh]
  cases st.hagg.find? (fun p => decide (p.1 = dom)) with
  | some pv =>
    simp [stateProj]
  | none =>
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      bind_pure_comp, StateT.run_map, StateT.run_set, map_pure, bind_map_left,
      Functor.map_map, stateProj]
    rfl

theorem proj_mapM_redQueryHagg (xs : List (ZMod n)) (L : List E) :
    ∀ (Ps : List E) (st : RedState n E X M),
      (fun p => (p.1, stateProj xs p.2)) <$>
          (Ps.mapM fun P' => redQueryHagg (L, P')).run st =
        (fun p => (p.1, (p.2, st.nextSlot))) <$>
          (Ps.mapM fun P' => queryHagg (L, P')).run (toNState xs st)
  | [], st => by simp [stateProj]
  | P :: Ps, st => by
    simp only [List.mapM_cons]
    refine proj_bind xs _ _ _ _ st (proj_redQueryHagg xs (L, P) st) ?_
    intro v s1 _
    refine proj_bind xs _ _ _ _ s1 (proj_mapM_redQueryHagg xs L Ps s1) ?_
    intro vs s2 _
    simp [stateProj]

theorem proj_ensureKeyList (xs : List (ZMod n)) (qS : ℕ) (pk1 : E)
    (L : List E) (rL : List (AlgRep (ZMod n))) (st : RedState n E X M) :
    (fun p => (p.1, stateProj xs p.2)) <$>
        (ensureKeyList (C := C) qS pk1 L rL).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (do
          let coefs ← L.mapM fun P' => queryHagg (X := X) (M := M) (L, P')
          pure (aggPoint L coefs)).run
          (toNState xs st) := by
  unfold ensureKeyList
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  refine proj_bind xs _ _ _ _ st (proj_mapM_redQueryHagg xs L L st) ?_
  intro coefs s1 _
  dsimp only [aggPoint]
  split_ifs <;>
    simp [stateProj, toNState, StateT.run_bind, StateT.run_get, pure_bind,
      StateT.run_set, StateT.run_pure, map_pure, Prod.mk.injEq]

theorem proj_redOracleHagg (xs : List (ZMod n)) (qS : ℕ) (pk1 : E)
    (L : List E) (rL : List (AlgRep (ZMod n))) (P : E) (st : RedState n E X M) :
    (fun p => (p.1, stateProj xs p.2)) <$>
        (redOracleHagg (C := C) qS pk1 L rL P).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (oracleHagg (n := n) (X := X) (M := M) L P).run (toNState xs st) := by
  unfold redOracleHagg oracleHagg
  by_cases hlt : L.length < n
  · simp only [hlt, ↓reduceIte]
    have hrhs :
        (do
          let _ ← L.mapM fun P' => queryHagg (n := n) (X := X) (M := M) (L, P')
          queryHagg (n := n) (X := X) (M := M) (L, P)) =
        (do
          let _ ← do
            let coefs ← L.mapM fun P' => queryHagg (n := n) (X := X) (M := M) (L, P')
            pure (aggPoint L coefs)
          queryHagg (n := n) (X := X) (M := M) (L, P)) := by
      symm
      simp only [pure_bind, bind_assoc]
    have hpb := proj_bind xs (ensureKeyList (C := C) qS pk1 L rL)
      (do
        let coefs ← L.mapM fun P' => queryHagg (n := n) (X := X) (M := M) (L, P')
        pure (aggPoint L coefs))
      (fun _ => redQueryHagg (n := n) (X := X) (M := M) (L, P))
      (fun _ => queryHagg (n := n) (X := X) (M := M) (L, P)) st
      (proj_ensureKeyList C xs qS pk1 L rL st)
      (fun _ s1 _ => proj_redQueryHagg xs (L, P) s1)
    simpa [bind_assoc] using hpb
  · simp only [hlt, ↓reduceIte]
    exact proj_redQueryHagg xs (L, P) st

theorem proj_redQueryHnonInt (xs : List (ZMod n)) (qS : ℕ)
    (R1 R2 Q : E) (st : RedState n E X M) :
    (fun p => (p.1, stateProj xs p.2)) <$>
        (redQueryHnonInt C qS R1 R2 Q).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (queryHnonInt (E := E) (X := X) (M := M) (R1, R2, C.x Q)).run
          (toNState xs st) := by
  unfold redQueryHnonInt queryHnonInt
  rw [StateT.run_bind, StateT.run_get, pure_bind,
    StateT.run_bind, StateT.run_get, pure_bind]
  have hh : (toNState xs st).hnonInt = st.hnonInt := rfl
  dsimp only
  rw [hh]
  cases st.hnonInt.find? (fun p => decide (p.1 = (R1, R2, C.x Q))) with
  | some pb =>
    simp [stateProj]
  | none =>
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      bind_pure_comp, StateT.run_map, StateT.run_set, map_pure,
      Functor.map_map, stateProj, toNState]

theorem proj_redOracleHnonInt (xs : List (ZMod n)) (qS : ℕ)
    (R1 R2 Q : E) (st : RedState n E X M) :
    (fun p => (p.1, stateProj xs p.2)) <$>
        (redOracleHnonInt C qS R1 R2 Q).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (oracleHnonInt (M := M) C R1 R2 Q).run (toNState xs st) := by
  unfold redOracleHnonInt oracleHnonInt
  by_cases hQ : Q = 0
  · simp [hQ, stateProj]
  · simp only [hQ, ↓reduceIte]
    exact proj_redQueryHnonInt C xs qS R1 R2 Q st

theorem proj_redQueryHnon (xs : List (ZMod n)) (qS : ℕ)
    (R1 R2 Q : E) (m : M) (st : RedState n E X M) :
    (fun p => (p.1, stateProj xs p.2)) <$>
        (redQueryHnon C qS R1 R2 Q m).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (queryHnon (E := E) (X := X) (M := M) (R1, R2, C.x Q, m)).run
          (toNState xs st) := by
  unfold redQueryHnon queryHnon
  rw [StateT.run_bind, StateT.run_get, pure_bind,
    StateT.run_bind, StateT.run_get, pure_bind]
  have hh : (toNState xs st).hnon = st.hnon := rfl
  dsimp only
  rw [hh]
  cases st.hnon.find? (fun p => decide (p.1 = (R1, R2, C.x Q, m))) with
  | some pb =>
    simp [stateProj]
  | none =>
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      bind_pure_comp, StateT.run_map, StateT.run_set, map_pure,
      Functor.map_map, stateProj, toNState]

theorem proj_redOracleHnon (xs : List (ZMod n)) (qS : ℕ)
    (R1 R2 Q : E) (m : M) (st : RedState n E X M) :
    (fun p => (p.1, stateProj xs p.2)) <$>
        (redOracleHnon C qS R1 R2 Q m).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (oracleHnon C R1 R2 Q m).run (toNState xs st) := by
  unfold redOracleHnon oracleHnon
  by_cases hQ : Q = 0
  · simp [hQ, stateProj]
  · simp only [hQ, ↓reduceIte]
    exact proj_redQueryHnon C xs qS R1 R2 Q m st

theorem proj_redQueryHsig (xs : List (ZMod n)) (qS : ℕ) (pk1 : E)
    (R : E) (repR : AlgRep (ZMod n)) (Q : E) (m : M)
    (st : RedState n E X M) :
    (fun p => (p.1, stateProj xs p.2)) <$>
        (redQueryHsig C qS pk1 R repR Q m).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (queryHsig (E := E) (X := X) (M := M) (C.x R, C.x Q, m)).run
          (toNState xs st) := by
  unfold redQueryHsig queryHsig
  rw [StateT.run_bind, StateT.run_get, pure_bind,
    StateT.run_bind, StateT.run_get, pure_bind]
  have hh : (toNState xs st).hsig = st.hsig := rfl
  dsimp only
  rw [hh]
  cases st.hsig.find? (fun p => decide (p.1 = (C.x R, C.x Q, m))) with
  | some pe =>
    simp [stateProj]
  | none =>
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      bind_pure_comp, StateT.run_map, StateT.run_set, map_pure,
      Functor.map_map, stateProj, toNState]

theorem proj_redOracleHsig (xs : List (ZMod n)) (qS : ℕ) (pk1 : E)
    (R : E) (repR : AlgRep (ZMod n)) (Q : E) (m : M)
    (st : RedState n E X M) :
    (fun p => (p.1, stateProj xs p.2)) <$>
        (redOracleHsig C qS pk1 R repR Q m).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (oracleHsig C R Q m).run (toNState xs st) := by
  unfold redOracleHsig oracleHsig
  by_cases hRQ : (R = 0 || Q = 0) = true
  · simp [hRQ, stateProj]
  · simp only [hRQ, Bool.false_eq_true, ↓reduceIte]
    exact proj_redQueryHsig C xs qS pk1 R repR Q m st

theorem proj_redOracleSign {qS budget : ℕ} {xs : List (ZMod n)}
    {st : RedState n E X M} {aomdlSt : InteractiveState n} (sid : ℕ)
    (hinv : BridgeInv C qS xs budget st aomdlSt) (_hbud : 0 < budget) :
    (fun p => (p.1, stateProj xs p.2)) <$>
        (redOracleSign qS (xs.map C.mulG) sid).run st =
      (presampledSign C qS xs sid).run (stateProj xs st) := by
  unfold redOracleSign presampledSign stateProj
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  have hus : (toNState xs st).usedSids = st.usedSids := rfl
  dsimp only [StateT.run]
  rw [hus]
  by_cases hused : sid ∈ st.usedSids
  · simp only [hused, ↓reduceIte]
    exact map_pure _ _
  · simp only [hused, ↓reduceIte]
    by_cases hj : st.nextSlot < qS
    · have h1 : 1 + 2 * st.nextSlot < xs.length := by have := hinv.xs_len; omega
      have h2 : 2 + 2 * st.nextSlot < xs.length := by have := hinv.xs_len; omega
      have hR1 : ((xs.map C.mulG)[1 + 2 * st.nextSlot]?).getD 0 =
          C.mulG ((xs[1 + 2 * st.nextSlot]?).getD 0) := by simp [h1]
      have hR2 : ((xs.map C.mulG)[2 + 2 * st.nextSlot]?).getD 0 =
          C.mulG ((xs[2 + 2 * st.nextSlot]?).getD 0) := by simp [h2]
      have hO1 : (Option.map (⇑C.mulG) xs[1 + 2 * st.nextSlot]?).getD 0 =
          C.mulG ((xs[1 + 2 * st.nextSlot]?).getD 0) := by
        simp [List.getElem?_eq_getElem h1]
      have hO2 : (Option.map (⇑C.mulG) xs[2 + 2 * st.nextSlot]?).getD 0 =
          C.mulG ((xs[2 + 2 * st.nextSlot]?).getD 0) := by
        simp [List.getElem?_eq_getElem h2]
      simp [hj, bind_pure_comp, StateT.run_map, StateT.run_set,
        hO1, hO2, hR1, hR2, toNState, toOpenSession, StateT.run_pure, map_pure]
      rfl
    · simp only [hj, ↓reduceIte]
      exact map_pure _ _

/-- On a challenge vector of length `2 * qS + 1`, the embedded representation of the nested
honest partial signature evaluates to the exact `NestedMuSig2.partialSign` scalar. -/
theorem embed_dlog_eq_partialSign (qS j : ℕ) (b c aProd : ZMod n) (ctx : KeyAggCtx n E)
    (R : E) (xs : List (ZMod n)) (hxs : xs.length = 2 * qS + 1) :
    (embedPartialSignRep qS j b c aProd (gOf C ctx) ctx.gacc (C.hasEvenY R)).dlog xs =
      NestedMuSig2.partialSign C ⟨ctx, b, R, c, c * aProd, aProd⟩
        ((xs[0]?).getD 0) ((xs[1 + 2 * j]?).getD 0) ((xs[2 + 2 * j]?).getD 0) := by
  rw [Taproot.MuSig2EUF.Extraction.embedPartialSignRep_dlog _ _ _ _ _ _ _ _ xs hxs]
  unfold NestedMuSig2.partialSign signCoeff
  dsimp only
  by_cases h : C.hasEvenY R <;> simp [h] <;> ring

theorem proj_redOracleSign'' {qS budget : ℕ} {xs : List (ZMod n)}
    {st : RedState n E X M} {aomdlSt : InteractiveState n} (sid : ℕ)
    (hinv : BridgeInv C qS xs budget st aomdlSt) :
    (fun p => (p.1.1, stateProj xs p.1.2)) <$>
        (simulateQ (aomdlHandler C)
          ((redOracleSign'' C qS (((xs.map C.mulG)[0]?).getD 0) sid).run st)).run aomdlSt =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (oracleSign'' C sid).run (toNState xs st) := by
  unfold redOracleSign'' oracleSign''
  rw [StateT.run_bind, StateT.run_get, pure_bind,
    StateT.run_bind, StateT.run_get, pure_bind]
  have hS'find : ((toNState xs st).S').find? (fun p => decide (p.1 = sid)) =
      (st.S'.find? (fun p => decide (p.1 = sid))).map
        (fun p => (p.1, toPrimedSession xs p.2)) :=
    find?_map_snd (toPrimedSession xs) (fun a => decide (a = sid)) st.S'
  rw [hS'find]
  cases hfind : st.S'.find? (fun p => decide (p.1 = sid)) with
  | none =>
    simp [stateProj]
  | some pairS' =>
    rcases pairS' with ⟨sidFound, primed⟩
    simp only [Option.map_some]
    have hpos : 0 < xs.length := by have := hinv.xs_len; omega
    have hx0 : ((xs.map C.mulG)[0]?).getD 0 = C.mulG ((xs[0]?).getD 0) := by simp [hpos]
    rw [hx0]
    set aProd := ((List.range primed.tree.length).map fun d =>
      aggCoefOf st.hagg ((primed.tree[d]?).getD [])
        (honestKeyAt st.hagg (C.mulG ((xs[0]?).getD 0)) primed.tree d)).prod with haProd
    set r := embedPartialSignRep qS primed.slot primed.bCheck primed.c
      aProd (gOf C primed.ctx) primed.ctx.gacc (C.hasEvenY primed.R) with hr
    have hrLen : r.betas.length = aomdlSt.xs.length := by
      simp [r, hinv.aomdl_xs, hinv.xs_len]
    have hdlogSim :
        (simulateQ (aomdlHandler C) (queryDLog (E := E) r)).run aomdlSt =
          pure (some (r.dlog aomdlSt.xs), { aomdlSt with reps := aomdlSt.reps ++ [r] }) := by
      simp [queryDLog, aomdlHandler, AOMDL.oracleDLog, hrLen, StateT.run_bind,
        StateT.run_get, StateT.run_set, StateT.run_map]
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc,
      pure_bind, simulateQ_bind]
    rw [hdlogSim, pure_bind]
    simp only [StateT.run_set, pure_bind, StateT.run_pure, simulateQ_pure,
      map_pure, stateProj]
    have hpsig : r.dlog aomdlSt.xs =
        NestedMuSig2.partialSign C ⟨primed.ctx, primed.bCheck, primed.R, primed.c,
          primed.c * aProd, aProd⟩ ((xs[0]?).getD 0) ((xs[1 + 2 * primed.slot]?).getD 0)
          ((xs[2 + 2 * primed.slot]?).getD 0) := by
      rw [hinv.aomdl_xs]
      exact embed_dlog_eq_partialSign C qS primed.slot primed.bCheck primed.c aProd
        primed.ctx primed.R xs hinv.xs_len
    rw [hpsig]
    simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure,
      StateT.run_map, map_pure]
    congr 1
    congr 1
    unfold toNState
    dsimp only
    rw [filter_map_snd (toPrimedSession xs) (fun b => decide (b ≠ sid)) st.S']

theorem proj_mapM_ensureKeyList (xs : List (ZMod n)) (qS : ℕ) (pk1 : E)
    (Lf : ℕ → List E) (rLf : ℕ → List (AlgRep (ZMod n))) :
    ∀ (ds : List ℕ) (st : RedState n E X M),
      (fun p => (p.1, stateProj xs p.2)) <$>
          (ds.mapM fun d => ensureKeyList (C := C) qS pk1 (Lf d) (rLf d)).run st =
        (fun p => (p.1, (p.2, st.nextSlot))) <$>
          (do
            let coefss ← (ds.map Lf).mapM fun L =>
              L.mapM fun P' => queryHagg (n := n) (X := X) (M := M) (L, P')
            pure (List.zipWith aggPoint (ds.map Lf) coefss) :
              StateT (NState n E X M) ProbComp (List E)).run (toNState xs st)
  | [], st => by simp [stateProj]
  | d :: ds, st => by
    simp only [List.map_cons]
    conv_lhs => rw [List.mapM_cons]
    have hR :
        (do
          let coefss ← (Lf d :: ds.map Lf).mapM fun L =>
            L.mapM fun P' => queryHagg (n := n) (X := X) (M := M) (L, P')
          pure (List.zipWith aggPoint (Lf d :: ds.map Lf) coefss) :
            StateT (NState n E X M) ProbComp (List E)) =
        (do
          let Q ← (do
            let coefs ← (Lf d).mapM fun P' => queryHagg (n := n) (X := X) (M := M) (Lf d, P')
            pure (aggPoint (Lf d) coefs) : StateT (NState n E X M) ProbComp E)
          let Qs ← (do
            let coefss ← (ds.map Lf).mapM fun L =>
              L.mapM fun P' => queryHagg (n := n) (X := X) (M := M) (L, P')
            pure (List.zipWith aggPoint (ds.map Lf) coefss) :
              StateT (NState n E X M) ProbComp (List E))
          pure (Q :: Qs)) := by
      simp [List.mapM_cons, bind_assoc]
    rw [hR]
    refine proj_bind xs _ _ _ _ st
      (proj_ensureKeyList C xs qS pk1 (Lf d) (rLf d) st) ?_
    intro Q s1 _
    refine proj_bind xs _ _ _ _ s1
      (proj_mapM_ensureKeyList xs qS pk1 Lf rLf ds s1) ?_
    intro Qs s2 _
    simp [stateProj]

theorem proj_mapM_ensureKeyList' (xs : List (ZMod n)) (qS : ℕ) (pk1 : E)
    (Lf : ℕ → List E) (rLf : ℕ → List (AlgRep (ZMod n))) (ds : List ℕ)
    (Ls : List (List E)) (hLs : ds.map Lf = Ls) (st : RedState n E X M) :
    (fun p => (p.1, stateProj xs p.2)) <$>
        (ds.mapM fun d => ensureKeyList (C := C) qS pk1 (Lf d) (rLf d)).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (do
          let coefss ← Ls.mapM fun L =>
            L.mapM fun P' => queryHagg (n := n) (X := X) (M := M) (L, P')
          pure (List.zipWith aggPoint Ls coefss) :
            StateT (NState n E X M) ProbComp (List E)).run (toNState xs st) := by
  subst hLs
  exact @proj_mapM_ensureKeyList n _ E X M _ _ _ _ C xs qS pk1 Lf rLf ds st

theorem proj_mapM_redQueryHnonInt (xs : List (ZMod n)) (qS : ℕ) (f : ℕ → E × E × E) :
    ∀ (ds : List ℕ) (st : RedState n E X M),
      (fun p => (p.1, stateProj xs p.2)) <$>
          (ds.mapM fun j => redQueryHnonInt C qS (f j).1 (f j).2.1 (f j).2.2).run st =
        (fun p => (p.1, (p.2, st.nextSlot))) <$>
          (ds.mapM fun j => queryHnonInt (E := E) (X := X) (M := M)
            ((f j).1, (f j).2.1, C.x (f j).2.2)).run (toNState xs st)
  | [], st => by simp [stateProj]
  | j :: ds, st => by
    simp only [List.mapM_cons]
    refine proj_bind xs _ _ _ _ st (proj_redQueryHnonInt C xs qS _ _ _ st) ?_
    intro v s1 _
    refine proj_bind xs _ _ _ _ s1 (proj_mapM_redQueryHnonInt xs qS f ds s1) ?_
    intro vs s2 _
    simp [stateProj]

/-- Tail of the game's `Sign'` after the level aggregates `Qs` are known. -/
noncomputable def signTailG (sid : ℕ) (m : M) (sizes honestIdxs : List ℕ)
    (Ls : List (List E)) (outs : List (NestedMuSig2.AggNonce E)) (openS : OpenSession n)
    (Qs : List E) :
    StateT (NState n E X M) ProbComp (Option (ZMod n × ZMod n)) :=
  if !(decide (∀ Q ∈ Qs, Q ≠ 0) && signPrimeChainOK honestIdxs Ls Qs) then
    pure none
  else do
    let bInts ← (List.range (sizes.length - 1)).mapM fun j =>
      let outj := (outs[j + 1]?).getD ⟨0, 0⟩
      queryHnonInt (X := X) (M := M) (outj.R1, outj.R2, C.x ((Qs[j + 1]?).getD 0))
    let Q₀ := (Qs[0]?).getD 0
    let out₀ := (outs[0]?).getD ⟨0, 0⟩
    let b₀ ← queryHnon (out₀.R1, out₀.R2, C.x Q₀, m)
    let R' := out₀.R1 + b₀.val • out₀.R2
    let R := if R' = 0 then C.G else R'
    let c ← queryHsig (C.x R, C.x Q₀, m)
    let bCheck := b₀ * bInts.prod
    let st ← get
    set { st with
      S := st.S.filter (fun p => p.1 ≠ sid)
      S' := (sid, ⟨Ls, m, outs, ⟨Q₀, 1, 0⟩, bCheck, R, c, openS.k₁, openS.k₂⟩) :: st.S'
      Q := (Ls, m) :: st.Q }
    pure (some (bCheck, c))

/-- `oracleSign'` with the aggregates `Qs` bound by an explicit monadic step. -/
theorem oracleSign'_eq (sid : ℕ) (m : M) (sizes honestIdxs : List ℕ)
    (gs : List (AGM.GroupElem n E)) :
    oracleSign' (X := X) (M := M) C sid m sizes honestIdxs gs = (do
      let st ← get
      match st.S.find? (fun p => decide (p.1 = sid)) with
      | none => pure none
      | some (_, openS) => do
        let Ls := (List.range sizes.length).map (levelKeysOf sizes gs)
        let outs := (List.range sizes.length).map (levelOutOf sizes gs)
        let pk1 := C.mulG st.sk1
        if !signPrimeShapeOK (n := n) pk1 sizes honestIdxs Ls then
          pure none
        else do
          let Qs ← (do
            let coefss ← Ls.mapM fun L =>
              L.mapM fun P' => queryHagg (n := n) (X := X) (M := M) (L, P')
            pure (List.zipWith aggPoint Ls coefss) :
              StateT (NState n E X M) ProbComp (List E))
          signTailG C sid m sizes honestIdxs Ls outs openS Qs) := by
  unfold oracleSign' signTailG
  simp only [pure_bind, bind_assoc]
  rfl

end Presampled

end Taproot.NestedEUF.Bridge
