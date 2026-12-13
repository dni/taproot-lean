import Taproot.MuSig2EUF.Reduction

open OracleComp OracleSpec GroupModel.Interaction

/-!
# Stepwise erasure from `agmReduction` to pre-sampled `EufState`

Half 1 of Slice 3a: for any fixed challenge vector `xs : List (ZMod n)` of
length `2 * qS + 1`, erasing the algebraic metadata (`reps`, `taggs`, `tnons`,
`tsigs`, `linForms`, `slots`, `bad`) from `RedState` via `toEufState xs` yields
exact syntactic `ProbComp` equality with `presampledEufHandler C qS xs`.
-/

namespace Taproot.MuSig2EUF.Bridge

open Curve BIP340 DLC MuSig2 MuSig2Security
open AOMDL (AlgRep InteractiveState AomdlFullSpec queryCh queryDLog aomdlHandler)
open Extraction (embedPartialSignRep embedPartialSignRep_eq_partialSign)
open Reduction

section Presampled

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

/-- Lift a `StateT EufState ProbComp` computation to `StateT (EufState × ℕ) ProbComp`
leaving the pre-sampled slot counter unchanged. -/
def liftSlot {α : Type} (m : StateT (EufState n E X M) ProbComp α) :
    StateT (EufState n E X M × ℕ) ProbComp α :=
  fun p => (fun r => (r.1, (r.2, p.2))) <$> m.run p.1

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
@[simp] theorem run_liftSlot {α : Type}
    (m : StateT (EufState n E X M) ProbComp α) (st : EufState n E X M) (j : ℕ) :
    (liftSlot m).run (st, j) = (fun r => (r.1, (r.2, j))) <$> m.run st := rfl

/-- Pre-sampled Round-1 `Sign(sid)` step consuming `(xs[1 + 2*j], xs[2 + 2*j])`. -/
def presampledSign (qS : ℕ) (xs : List (ZMod n)) (sid : ℕ) :
    StateT (EufState n E X M × ℕ) ProbComp (Message Bool (AGM.Group n E)) :=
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

/-- Plain `QueryImpl` identical to `eufHandler C` except Round-1 `Sign` reads
pre-sampled nonces from `xs`. -/
noncomputable def presampledEufHandler (qS : ℕ) (xs : List (ZMod n)) :
    QueryImpl (plainSpec (AGM.Group n E) (Request M) (Reply n M))
      (StateT (EufState n E X M × ℕ) ProbComp) where
  toFun msg :=
    show StateT (EufState n E X M × ℕ) ProbComp
        (Message (Reply n M msg.data) (AGM.Group n E)) from
      match msg.data with
      | .sign sid => presampledSign C qS xs sid
      | .random k => liftSlot (eufHandler C ⟨.random k, msg.groups⟩)
      | .hagg arity => liftSlot (eufHandler C ⟨.hagg arity, msg.groups⟩)
      | .hnon m => liftSlot (eufHandler C ⟨.hnon m, msg.groups⟩)
      | .hsig m => liftSlot (eufHandler C ⟨.hsig m, msg.groups⟩)
      | .sign' sid m numKeys honestIdx =>
        liftSlot (eufHandler C ⟨.sign' sid m numKeys honestIdx, msg.groups⟩)
      | .sign'' sid => liftSlot (eufHandler C ⟨.sign'' sid, msg.groups⟩)

/-- Joint `(EufState, nextSlot)` projection of `RedState`. -/
def stateProj (xs : List (ZMod n)) (st : RedState n E X M) :
    EufState n E X M × ℕ :=
  (toEufState xs st, st.nextSlot)

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem proj_bind {α β : Type} (xs : List (ZMod n))
    (mR : StateT (RedState n E X M) ProbComp α)
    (mE : StateT (EufState n E X M) ProbComp α)
    (fR : α → StateT (RedState n E X M) ProbComp β)
    (fE : α → StateT (EufState n E X M) ProbComp β)
    (st : RedState n E X M)
    (hm : (fun p => (p.1, stateProj xs p.2)) <$> mR.run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$> mE.run (toEufState xs st))
    (hf : ∀ a s, (a, s) ∈ support (mR.run st) →
      (fun p => (p.1, stateProj xs p.2)) <$> (fR a).run s =
        (fun p => (p.1, (p.2, s.nextSlot))) <$> (fE a).run (toEufState xs s)) :
    (fun p => (p.1, stateProj xs p.2)) <$> (mR >>= fR).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$> (mE >>= fE).run (toEufState xs st) := by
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

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
/-- Regroups `x >>= fun a => pure (s a) >>= g` as `(x >>= fun a => pure (s a)) >>= g`,
the shape `proj_bind` consumes. -/
private theorem bind_pure_bind_assoc {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β γ : Type} (x : m α) (s : α → β) (g : β → m γ) :
    (x >>= fun a => (pure (s a) : m β) >>= g) = (x >>= fun a => pure (s a)) >>= g := by
  simp [bind_assoc]

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem find?_map_snd {α β γ : Type} (f : β → γ) (p : α → Bool) :
    ∀ (l : List (α × β)),
      (l.map fun x => (x.1, f x.2)).find? (fun x => p x.1) =
        (l.find? (fun x => p x.1)).map (fun x => (x.1, f x.2))
  | [] => rfl
  | hd :: tl => by
    simp only [List.map_cons, List.find?_cons]
    cases p hd.1 <;> simp [find?_map_snd f p tl]

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
private theorem filter_map_snd {α β γ : Type} (f : β → γ) (p : α → Bool) :
    ∀ (l : List (α × β)),
      (l.filter (fun x => p x.1)).map (fun x => (x.1, f x.2)) =
        (l.map (fun x => (x.1, f x.2))).filter (fun x => p x.1)
  | [] => rfl
  | hd :: tl => by
    simp only [List.filter_cons, List.map_cons]
    cases p hd.1 <;> simp [filter_map_snd f p tl]

omit [AddCommGroup E] [DecidableEq X] [DecidableEq M] in
theorem proj_redQueryHaggProb (xs : List (ZMod n)) (dom : HaggDom E)
    (st : RedState n E X M) :
    (fun p => (p.1, stateProj xs p.2)) <$> (redQueryHaggProb (n := n) dom).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (queryHagg dom).run (toEufState xs st) := by
  unfold redQueryHaggProb queryHagg
  rw [StateT.run_bind, StateT.run_get, pure_bind,
    StateT.run_bind, StateT.run_get, pure_bind]
  have hh : (toEufState xs st).hagg = st.hagg := rfl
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

omit [AddCommGroup E] [DecidableEq X] [DecidableEq M] in
theorem proj_mapM_redQueryHaggProb (xs : List (ZMod n)) (L : List E) :
    ∀ (Ps : List E) (st : RedState n E X M),
      (fun p => (p.1, stateProj xs p.2)) <$>
          (Ps.mapM fun P' => redQueryHaggProb (n := n) (L, P')).run st =
        (fun p => (p.1, (p.2, st.nextSlot))) <$>
          (Ps.mapM fun P' => queryHagg (L, P')).run (toEufState xs st)
  | [], st => by simp [stateProj]
  | P :: Ps, st => by
    simp only [List.mapM_cons]
    refine proj_bind xs _ _ _ _ st (proj_redQueryHaggProb xs (L, P) st) ?_
    intro v s1 _
    refine proj_bind xs _ _ _ _ s1 (proj_mapM_redQueryHaggProb xs L Ps s1) ?_
    intro vs s2 _
    simp [stateProj]

theorem proj_ensureKeyListProb (xs : List (ZMod n)) (qS : ℕ) (pk1 : E)
    (L : List E) (rL : List (AlgRep (ZMod n))) (st : RedState n E X M) :
    (fun p => (p.1, stateProj xs p.2)) <$>
        (ensureKeyListProb C qS pk1 L rL).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (do
          let coefs ← L.mapM fun P' => queryHagg (X := X) (M := M) (L, P')
          pure (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L coefs).sum).run
          (toEufState xs st) := by
  unfold ensureKeyListProb
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  refine proj_bind xs _ _ _ _ st (proj_mapM_redQueryHaggProb xs L L st) ?_
  intro coefs s1 _
  dsimp only
  split_ifs
  · simp [stateProj, toEufState, StateT.run_bind, StateT.run_get,
      bind_pure_comp, StateT.run_map, StateT.run_set]
  · simp [stateProj, toEufState]
  · simp [stateProj, toEufState]

theorem proj_redOracleHaggProb (xs : List (ZMod n)) (qS : ℕ) (pk1 : E)
    (L : List E) (rL : List (AlgRep (ZMod n))) (P : E) (st : RedState n E X M) :
    (fun p => (p.1, stateProj xs p.2)) <$>
        (redOracleHaggProb C qS pk1 L rL P).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (oracleHagg (n := n) (X := X) (M := M) L P).run (toEufState xs st) := by
  unfold redOracleHaggProb oracleHagg
  by_cases hlt : L.length < n
  · simp only [hlt, ↓reduceIte]
    have hrhs :
        (do
          let _ ← L.mapM fun P' => queryHagg (X := X) (M := M) (L, P')
          queryHagg (X := X) (M := M) (L, P)) =
        (do
          let _ ← do
            let coefs ← L.mapM fun P' => queryHagg (X := X) (M := M) (L, P')
            pure (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L coefs).sum
          queryHagg (X := X) (M := M) (L, P)) := by
      symm
      simp only [pure_bind]
    have hpb := proj_bind xs (ensureKeyListProb C qS pk1 L rL)
      (do
        let coefs ← L.mapM fun P' => queryHagg (X := X) (M := M) (L, P')
        pure (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L coefs).sum)
      (fun _ => redQueryHaggProb (n := n) (X := X) (M := M) (L, P))
      (fun _ => queryHagg (X := X) (M := M) (L, P)) st
      (proj_ensureKeyListProb C xs qS pk1 L rL st)
      (fun _ s1 _ => proj_redQueryHaggProb xs (L, P) s1)
    simpa [bind_assoc] using hpb
  · simp only [hlt, ↓reduceIte]
    exact proj_redQueryHaggProb xs (L, P) st

theorem proj_redQueryHnonProb (xs : List (ZMod n)) (qS : ℕ)
    (R1 R2 Q : E) (m : M) (st : RedState n E X M) :
    (fun p => (p.1, stateProj xs p.2)) <$>
        (redQueryHnonProb C qS R1 R2 Q m).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (queryHnon (E := E) (X := X) (M := M) (R1, R2, C.x Q, m)).run
          (toEufState xs st) := by
  set dom : HnonDom E X M := (R1, R2, C.x Q, m)
  unfold redQueryHnonProb queryHnon
  rw [StateT.run_bind, StateT.run_get, pure_bind,
    StateT.run_bind, StateT.run_get, pure_bind]
  have hh : (toEufState xs st).hnon = st.hnon := rfl
  dsimp only
  rw [hh]
  cases st.hnon.find? (fun p => decide (p.1 = dom)) with
  | some pb =>
    simp [stateProj]
  | none =>
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      bind_pure_comp, StateT.run_map, StateT.run_set, map_pure, bind_map_left,
      Functor.map_map, stateProj]
    rfl

theorem proj_redOracleHnonProb (xs : List (ZMod n)) (qS : ℕ)
    (R1 R2 Q : E) (m : M) (st : RedState n E X M) :
    (fun p => (p.1, stateProj xs p.2)) <$>
        (redOracleHnonProb C qS R1 R2 Q m).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (oracleHnon C R1 R2 Q m).run (toEufState xs st) := by
  unfold redOracleHnonProb oracleHnon
  by_cases hQ : Q = 0
  · simp [hQ, stateProj]
  · simp only [hQ, ↓reduceIte]
    exact proj_redQueryHnonProb C xs qS R1 R2 Q m st

theorem proj_redQueryHsigProb (xs : List (ZMod n)) (qS : ℕ)
    (pk1 R : E) (repR : AlgRep (ZMod n)) (Q : E) (m : M)
    (st : RedState n E X M) :
    (fun p => (p.1, stateProj xs p.2)) <$>
        (redQueryHsigProb C qS pk1 R repR Q m).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (queryHsig (E := E) (X := X) (M := M) (C.x R, C.x Q, m)).run
          (toEufState xs st) := by
  set dom : HsigDom X M := (C.x R, C.x Q, m)
  unfold redQueryHsigProb queryHsig
  rw [StateT.run_bind, StateT.run_get, pure_bind,
    StateT.run_bind, StateT.run_get, pure_bind]
  have hh : (toEufState xs st).hsig = st.hsig := rfl
  dsimp only
  rw [hh]
  cases st.hsig.find? (fun p => decide (p.1 = dom)) with
  | some pe =>
    simp [stateProj]
  | none =>
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self,
      bind_pure_comp, StateT.run_map, StateT.run_set, map_pure, bind_map_left,
      Functor.map_map, stateProj]
    rfl

theorem proj_redOracleHsigProb (xs : List (ZMod n)) (qS : ℕ)
    (pk1 R : E) (repR : AlgRep (ZMod n)) (Q : E) (m : M)
    (st : RedState n E X M) :
    (fun p => (p.1, stateProj xs p.2)) <$>
        (redOracleHsigProb C qS pk1 R repR Q m).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (oracleHsig C R Q m).run (toEufState xs st) := by
  unfold redOracleHsigProb oracleHsig
  by_cases hRQ : (R = 0 || Q = 0) = true
  · simp [hRQ, stateProj]
  · simp only [hRQ, Bool.false_eq_true, ↓reduceIte]
    exact proj_redQueryHsigProb C xs qS pk1 R repR Q m st

theorem proj_redOracleSignProb {qS budget : ℕ} {xs : List (ZMod n)}
    {st : RedState n E X M} {aomdlSt : InteractiveState n} (sid : ℕ)
    (hinv : RedInv C qS xs budget st aomdlSt) (_hbud : 0 < budget) :
    (fun p => (p.1, stateProj xs p.2)) <$>
        (redOracleSignProb qS (xs.map C.mulG) sid).run st =
      (presampledSign C qS xs sid).run (stateProj xs st) := by
  unfold redOracleSignProb presampledSign stateProj
  rw [StateT.run_bind, StateT.run_get, pure_bind]
  have hus : (toEufState xs st).usedSids = st.usedSids := rfl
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
        hO1, hO2, hR1, hR2, toEufState, toOpenSession, StateT.run_pure, map_pure]
      rfl
    · simp only [hj, ↓reduceIte]
      exact map_pure _ _

theorem proj_redOracleSign'Prob {qS budget : ℕ} {xs : List (ZMod n)}
    {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (sid : ℕ) (m : M) (numKeys honestIdx : ℕ)
    (q : Explained (ZMod n) (Request M) (AGM.Group n E))
    (hinv : RedInv C qS xs budget st aomdlSt) :
    (fun p => (p.1, stateProj xs p.2)) <$>
        (redOracleSign'Prob C qS (xs.map C.mulG) sid m numKeys honestIdx q).run st =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (oracleSign' C sid m numKeys honestIdx (q.value.groups ())).run
          (toEufState xs st) := by
  unfold redOracleSign'Prob oracleSign'
  rw [StateT.run_bind, StateT.run_get, pure_bind,
    StateT.run_bind, StateT.run_get, pure_bind]
  have hSfind : ((toEufState xs st).S).find? (fun p => decide (p.1 = sid)) =
      (st.S.find? (fun p => decide (p.1 = sid))).map
        (fun p => (p.1, toOpenSession xs p.2)) :=
    find?_map_snd (toOpenSession xs) (fun a => decide (a = sid)) st.S
  rw [hSfind]
  cases hfind : st.S.find? (fun p => decide (p.1 = sid)) with
  | none =>
    simp [stateProj]
  | some pairS =>
    rcases pairS with ⟨sidFound, openS⟩
    simp only [Option.map_some]
    have hpos : 0 < xs.length := by have := hinv.xs_len; omega
    have hpk1 : ((xs.map C.mulG)[0]?).getD 0 = C.mulG (toEufState xs st).sk1 := by
      simp [toEufState, hpos]
    have hmemS := List.mem_of_find?_eq_some hfind
    have hsInv := hinv.s_inv (sidFound, openS) hmemS
    dsimp only at hsInv
    have h1 : 1 + 2 * openS.slot < xs.length := by
      have := hsInv.2.2.1; have := hinv.budget_le; have := hinv.xs_len; omega
    have h2 : 2 + 2 * openS.slot < xs.length := by
      have := hsInv.2.2.1; have := hinv.budget_le; have := hinv.xs_len; omega
    have hR1 : openS.R1 = C.mulG (toOpenSession xs openS).k₁ := by
      rw [hsInv.2.2.2.2.1]; simp [toOpenSession, h1]
    have hR2 : openS.R2 = C.mulG (toOpenSession xs openS).k₂ := by
      rw [hsInv.2.2.2.2.2]; simp [toOpenSession, h2]
    set gs := q.value.groups ()
    set L := (List.range numKeys).map fun k => ((gs[k]?).getD 0).val
    rw [hpk1]
    set pk1 := C.mulG (toEufState xs st).sk1
    by_cases hcond : (!(decide (numKeys < n) && decide (honestIdx < numKeys) &&
        decide (L[honestIdx]? = some pk1))) = true
    · change (fun p => (p.1, stateProj xs p.2)) <$>
          StateT.run (if (!(decide (numKeys < n) && decide (honestIdx < numKeys) &&
            decide (L[honestIdx]? = some pk1))) = true then _ else _) st =
        (fun p => (p.1, (p.2, st.nextSlot))) <$>
          StateT.run (if (!(decide (numKeys < n) && decide (honestIdx < numKeys) &&
            decide (L[honestIdx]? = some pk1))) = true then _ else _) (toEufState xs st)
      rw [hcond]
      simp [stateProj]
    · change (fun p => (p.1, stateProj xs p.2)) <$>
          StateT.run (if (!(decide (numKeys < n) && decide (honestIdx < numKeys) &&
            decide (L[honestIdx]? = some pk1))) = true then _ else _) st =
        (fun p => (p.1, (p.2, st.nextSlot))) <$>
          StateT.run (if (!(decide (numKeys < n) && decide (honestIdx < numKeys) &&
            decide (L[honestIdx]? = some pk1))) = true then _ else _) (toEufState xs st)
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rw [hR1, hR2]
      have hrhsAssoc :
          (do
            let coefs ← L.mapM fun P' => queryHagg (X := X) (M := M) (L, P')
            let Qpt := (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L coefs).sum
            if Qpt = 0 then pure none else do
              let ctx : KeyAggCtx n E := ⟨Qpt, 1, 0⟩
              let honest : PubSigner E :=
                ⟨pk1, C.mulG (toOpenSession xs openS).k₁, C.mulG (toOpenSession xs openS).k₂⟩
              let pubs := decodeSignPrimePubs numKeys honestIdx L honest gs
              let sumR1 := (pubs.map PubSigner.R₁).sum
              let sumR2 := (pubs.map PubSigner.R₂).sum
              let b ← queryHnon (sumR1, sumR2, C.x ctx.Q, m)
              let R' := aggNonce pubs b (0 : E)
              let R := if R' = 0 then C.G else R'
              let e ← queryHsig (C.x R, C.x ctx.Q, m)
              let sess : Session n E := ⟨b, R, e⟩
              let stNow ← get
              set { stNow with
                S := stNow.S.filter (fun p => p.1 ≠ sid)
                S' := (sid, ⟨L, m, sess, pubs,
                  (toOpenSession xs openS).k₁, (toOpenSession xs openS).k₂, ctx⟩) :: stNow.S'
                Q := (L, m) :: stNow.Q }
              pure (some (b, e))) =
          (do
            let coefs ← L.mapM fun P' => queryHagg (X := X) (M := M) (L, P')
            let Qpt ← pure (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L coefs).sum
            if Qpt = 0 then pure none else do
              let ctx : KeyAggCtx n E := ⟨Qpt, 1, 0⟩
              let honest : PubSigner E :=
                ⟨pk1, C.mulG (toOpenSession xs openS).k₁, C.mulG (toOpenSession xs openS).k₂⟩
              let pubs := decodeSignPrimePubs numKeys honestIdx L honest gs
              let sumR1 := (pubs.map PubSigner.R₁).sum
              let sumR2 := (pubs.map PubSigner.R₂).sum
              let b ← queryHnon (sumR1, sumR2, C.x ctx.Q, m)
              let R' := aggNonce pubs b (0 : E)
              let R := if R' = 0 then C.G else R'
              let e ← queryHsig (C.x R, C.x ctx.Q, m)
              let sess : Session n E := ⟨b, R, e⟩
              let stNow ← get
              set { stNow with
                S := stNow.S.filter (fun p => p.1 ≠ sid)
                S' := (sid, ⟨L, m, sess, pubs,
                  (toOpenSession xs openS).k₁, (toOpenSession xs openS).k₂, ctx⟩) :: stNow.S'
                Q := (L, m) :: stNow.Q }
              pure (some (b, e))) := by
        simp only [pure_bind]
      rw [hrhsAssoc]
      conv_rhs => rw [bind_pure_bind_assoc]
      refine proj_bind xs _ _ _ _ st (proj_ensureKeyListProb C xs qS pk1 L
        (List.map (fun k => AGM.flattenAt (2 * qS + 1) st.reps q k) (List.range numKeys)) st) ?_
      intro Qpt s1 _
      by_cases hQ0 : Qpt = 0
      · simp [hQ0, stateProj]
      · simp only [hQ0, ↓reduceIte]
        refine proj_bind xs _ _ _ _ s1 (proj_redQueryHnonProb C xs qS _ _ _ m s1) ?_
        intro b s2 _
        refine proj_bind xs _ _ _ _ s2 (proj_redQueryHsigProb C xs qS pk1 _ _ _ m s2) ?_
        intro e s3 _
        simp only [StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind,
          StateT.run_pure, map_pure, stateProj]
        congr 2
        unfold toEufState toPrimedSession
        dsimp only
        rw [filter_map_snd (toOpenSession xs) (fun a => decide (a ≠ sid)) s3.S]
        rfl

theorem proj_redOracleSign'' {qS budget : ℕ} {xs : List (ZMod n)}
    {st : RedState n E X M} {aomdlSt : InteractiveState n} (sid : ℕ)
    (hinv : RedInv C qS xs budget st aomdlSt) :
    (fun p => (p.1.1, stateProj xs p.1.2)) <$>
        (simulateQ (aomdlHandler C)
          ((redOracleSign'' C qS (((xs.map C.mulG)[0]?).getD 0) sid).run st)).run aomdlSt =
      (fun p => (p.1, (p.2, st.nextSlot))) <$>
        (oracleSign'' C sid).run (toEufState xs st) := by
  unfold redOracleSign'' oracleSign''
  rw [StateT.run_bind, StateT.run_get, pure_bind,
    StateT.run_bind, StateT.run_get, pure_bind]
  have hS'find : ((toEufState xs st).S').find? (fun p => decide (p.1 = sid)) =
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
    set pk1 := ((xs.map C.mulG)[0]?).getD 0
    have hpos : 0 < xs.length := by have := hinv.xs_len; omega
    have hx0 : C.mulG ((xs[0]?).getD 0) = pk1 := by simp [pk1, hpos]
    set a := aggCoefOf st.hagg primed.L pk1
    set g := gOf C primed.ctx
    set evenR := C.hasEvenY primed.sess.R
    set r := embedPartialSignRep qS primed.slot primed.sess.b primed.sess.e
      a g primed.ctx.gacc evenR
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
        partialSign C (aggCoefOf st.hagg) primed.ctx primed.L primed.sess
          ⟨(xs[0]?).getD 0, (xs[1 + 2 * primed.slot]?).getD 0,
            (xs[2 + 2 * primed.slot]?).getD 0⟩ := by
      rw [hinv.aomdl_xs]
      exact embedPartialSignRep_eq_partialSign C qS primed.slot (aggCoefOf st.hagg)
        primed.ctx primed.L primed.sess pk1 xs hinv.xs_len hx0
    rw [hpsig]
    simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure,
      StateT.run_map, map_pure]
    congr 1
    congr 1
    unfold toEufState
    dsimp only
    rw [filter_map_snd (toPrimedSession xs) (fun b => decide (b ≠ sid)) st.S']

/-- Single-query erasure: one `redHandler` step under `aomdlHandler C` projects
to one `presampledEufHandler` step. -/
theorem erased_redHandler_step {qS budget : ℕ} {xs : List (ZMod n)}
    {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (q : Explained (ZMod n) (Request M) (AGM.Group n E))
    (hinv : RedInv C qS xs budget st aomdlSt)
    (hbud : ¬ (isSignQuery q = true) ∨ 0 < budget) :
    (fun p => (p.1.1, stateProj xs p.1.2)) <$>
        (simulateQ (aomdlHandler C)
          ((redHandler C qS (xs.map C.mulG) q).run st)).run aomdlSt =
      (presampledEufHandler C qS xs q.value).run (stateProj xs st) := by
  rcases q with ⟨⟨req, groups⟩, coeffs⟩
  cases req with
  | random k =>
    simp [redHandler, presampledEufHandler, eufHandler, liftSlot, stateProj,
      simulate_liftRedProb, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_pure, map_bind, Functor.map_map]
    rw [show (liftM (monadLift (OracleSpec.query k)) :
        OracleComp (AomdlFullSpec n E) _) =
        liftComp (monadLift (OracleSpec.query k)) (AomdlFullSpec n E) from rfl,
      simulate_liftComp_aomdl, Functor.map_map]
  | hagg arity =>
    simp only [redHandler, presampledEufHandler, eufHandler, run_liftSlot,
      simulate_liftRedProb, Functor.map_map, bind_pure_comp, StateT.run_bind,
      StateT.run_get, pure_bind, StateT.run_map]
    have h := congrArg (Functor.map (fun p : ZMod n × EufState n E X M × ℕ =>
        (plainReply (n := n) (E := E) p.1, p.2)))
      (proj_redOracleHaggProb C xs qS (((xs.map C.mulG)[0]?).getD 0)
        ((List.range arity).map fun k => (((groups ())[k + 1]?).getD 0).val)
        ((List.range arity).map fun k =>
          AGM.flattenAt (2 * qS + 1) st.reps
            (⟨⟨(Request.hagg arity : Request M), groups⟩, coeffs⟩ :
              Explained (ZMod n) (Request M) (AGM.Group n E)) (k + 1))
        ((((groups ())[0]?).getD 0).val) st)
    rw [run_liftSlot]
    simp only [StateT.run_bind, StateT.run_pure, bind_pure_comp, Functor.map_map]
    simp only [Functor.map_map] at h
    exact h
  | hnon m =>
    simp only [redHandler, presampledEufHandler, eufHandler, run_liftSlot,
      simulate_liftRedProb, Functor.map_map, bind_pure_comp, StateT.run_map]
    have h := congrArg (Functor.map (fun p : ZMod n × EufState n E X M × ℕ =>
        (plainReply (n := n) (E := E) p.1, p.2)))
      (proj_redOracleHnonProb C xs qS
        ((((groups ())[0]?).getD 0).val)
        ((((groups ())[1]?).getD 0).val)
        ((((groups ())[2]?).getD 0).val) m st)
    rw [run_liftSlot]
    simp only [StateT.run_bind, StateT.run_pure, bind_pure_comp, Functor.map_map]
    simp only [Functor.map_map] at h
    exact h
  | hsig m =>
    simp only [redHandler, presampledEufHandler, eufHandler, run_liftSlot,
      simulate_liftRedProb, Functor.map_map, bind_pure_comp, StateT.run_bind,
      StateT.run_get, pure_bind, StateT.run_map]
    have h := congrArg (Functor.map (fun p : ZMod n × EufState n E X M × ℕ =>
        (plainReply (n := n) (E := E) p.1, p.2)))
      (proj_redOracleHsigProb C xs qS (((xs.map C.mulG)[0]?).getD 0)
        ((((groups ())[0]?).getD 0).val)
        (AGM.flattenAt (2 * qS + 1) st.reps ⟨⟨Request.hsig m, groups⟩, coeffs⟩ 0)
        ((((groups ())[1]?).getD 0).val) m st)
    rw [run_liftSlot]
    simp only [StateT.run_bind, StateT.run_pure, bind_pure_comp, Functor.map_map]
    simp only [Functor.map_map] at h
    exact h
  | sign sid =>
    have hbPos : 0 < budget := hbud.resolve_left (by simp [isSignQuery])
    change (fun p => (p.1.1, stateProj xs p.1.2)) <$>
        (simulateQ (aomdlHandler C)
          ((liftRedProb (redOracleSignProb qS (xs.map C.mulG) sid)).run st)).run aomdlSt =
      (presampledSign C qS xs sid).run (stateProj xs st)
    rw [simulate_liftRedProb, Functor.map_map]
    exact proj_redOracleSignProb C sid hinv hbPos
  | sign' sid m numKeys honestIdx =>
    simp only [redHandler, presampledEufHandler, eufHandler, run_liftSlot,
      simulate_liftRedProb, Functor.map_map, bind_pure_comp, StateT.run_map]
    have h := congrArg (Functor.map (fun p : Option (ZMod n × ZMod n) × EufState n E X M × ℕ =>
        (plainReply (n := n) (E := E) p.1, p.2)))
      (proj_redOracleSign'Prob C sid m numKeys honestIdx
        ⟨⟨Request.sign' sid m numKeys honestIdx, groups⟩, coeffs⟩ hinv)
    rw [run_liftSlot]
    simp only [StateT.run_bind, StateT.run_pure, bind_pure_comp, Functor.map_map]
    simp only [Functor.map_map] at h
    exact h
  | sign'' sid =>
    simp only [redHandler, presampledEufHandler, eufHandler, run_liftSlot,
      bind_pure_comp, StateT.run_map, simulateQ_map, Functor.map_map]
    have h := congrArg (Functor.map (fun p : Option (ZMod n) × EufState n E X M × ℕ =>
        (plainReply (n := n) (E := E) p.1, p.2)))
      (proj_redOracleSign'' C sid hinv)
    rw [run_liftSlot]
    simp only [StateT.run_bind, StateT.run_pure, bind_pure_comp, Functor.map_map]
    simp only [simulateQ_map, StateT.run_map, Functor.map_map, stateProj] at h ⊢
    exact h

omit [AddCommGroup E] [DecidableEq E] in
private theorem challengeFinalRed_eq (xs : List (ZMod n)) (st : RedState n E X M) :
    challengeFinalRed st = challengeFinal (toEufState xs st) := by
  funext r q m
  unfold challengeFinalRed challengeFinal toEufState
  dsimp only
  cases st.hsig.find? (fun p => decide (p.1 = (r, q, m))) <;> rfl

/-- Final verification projection: `redFinishProb` projects to `finishEuf`. -/
theorem proj_redFinishProb (xs : List (ZMod n)) (qS : ℕ) (pk1 : E)
    (out : Explained (ZMod n) (M × ZMod n) (AGM.Group n E))
    (st : RedState n E X M) :
    (fun p => p.1.1) <$> (redFinishProb C qS pk1 out).run st =
      Prod.fst <$> (finishEuf C pk1 (decodeForge out.value)).run (toEufState xs st) := by
  unfold redFinishProb finishEuf decodeExplainedForge
  set f := decodeForge out.value
  by_cases hcond : (!(decide (f.L.length < n) && decide (f.R ≠ 0))) = true
  · have hc : (n ≤ f.L.length ∨ f.R = 0) := by simpa using hcond
    simp [hc]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [StateT.run_bind, StateT.run_get, pure_bind]
    have hrhsAssoc :
        (do
          let coefs ← f.L.mapM fun P' => queryHagg (X := X) (M := M) (f.L, P')
          let Qpt := (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) f.L coefs).sum
          if Qpt = 0 then pure false else do
            let _ ← queryHsig (C.x f.R, C.x Qpt, f.m)
            let stNow ← get
            pure (eufWinBool C (challengeFinal stNow) (aggCoefFinal stNow)
              pk1 stNow.Q f)) =
        (do
          let Qpt ← do
            let coefs ← f.L.mapM fun P' => queryHagg (X := X) (M := M) (f.L, P')
            pure (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) f.L coefs).sum
          if Qpt = 0 then pure false else do
            let _ ← queryHsig (C.x f.R, C.x Qpt, f.m)
            let stNow ← get
            pure (eufWinBool C (challengeFinal stNow) (aggCoefFinal stNow)
              pk1 stNow.Q f)) := by
      simp [bind_assoc]
    rw [hrhsAssoc]
    have hstep :
        (fun p => (p.1.1, stateProj xs p.2)) <$>
          (do
            let Qpt ← ensureKeyListProb C qS pk1 f.L
              ((List.range f.L.length).map fun k =>
                AGM.flattenAt (2 * qS + 1) st.reps out (k + 1))
            if Qpt = 0 then pure (false, f) else do
              let _ ← redQueryHsigProb C qS pk1 f.R
                (AGM.flattenAt (2 * qS + 1) st.reps out 0) Qpt f.m
              let stNow ← get
              pure (eufWinBool C (challengeFinalRed stNow) (aggCoefFinalRed stNow)
                pk1 stNow.Q f, f)).run st =
        (fun p => (p.1, (p.2, st.nextSlot))) <$>
          (do
            let Qpt ← do
              let coefs ← f.L.mapM fun P' => queryHagg (X := X) (M := M) (f.L, P')
              pure (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) f.L coefs).sum
            if Qpt = 0 then pure false else do
              let _ ← queryHsig (C.x f.R, C.x Qpt, f.m)
              let stNow ← get
              pure (eufWinBool C (challengeFinal stNow) (aggCoefFinal stNow)
                pk1 stNow.Q f)).run (toEufState xs st) := by
      have hlhsMap :
          (fun p : (Bool × EufForge n E M) × RedState n E X M =>
            (p.1.1, stateProj xs p.2)) <$>
            (do
              let Qpt ← ensureKeyListProb C qS pk1 f.L
                ((List.range f.L.length).map fun k =>
                  AGM.flattenAt (2 * qS + 1) st.reps out (k + 1))
              if Qpt = 0 then pure (false, f) else do
                let _ ← redQueryHsigProb C qS pk1 f.R
                  (AGM.flattenAt (2 * qS + 1) st.reps out 0) Qpt f.m
                let stNow ← get
                pure (eufWinBool C (challengeFinalRed stNow) (aggCoefFinalRed stNow)
                  pk1 stNow.Q f, f)).run st =
          (fun p : Bool × RedState n E X M => (p.1, stateProj xs p.2)) <$>
            (do
              let Qpt ← ensureKeyListProb C qS pk1 f.L
                ((List.range f.L.length).map fun k =>
                  AGM.flattenAt (2 * qS + 1) st.reps out (k + 1))
              if Qpt = 0 then pure false else do
                let _ ← redQueryHsigProb C qS pk1 f.R
                  (AGM.flattenAt (2 * qS + 1) st.reps out 0) Qpt f.m
                let stNow ← get
                pure (eufWinBool C (challengeFinalRed stNow) (aggCoefFinalRed stNow)
                  pk1 stNow.Q f)).run st := by
        simp only [StateT.run_bind, map_bind]
        apply bind_congr
        intro ⟨Qpt, s1⟩
        by_cases hQ0 : Qpt = 0
        · simp [hQ0]
        · simp [hQ0, StateT.run_bind, StateT.run_get, pure_bind, map_bind]
      rw [hlhsMap]
      conv_rhs => rw [bind_pure_bind_assoc]
      refine proj_bind xs _ _ _ _ st (proj_ensureKeyListProb C xs qS pk1 f.L _ st) ?_
      intro Qpt s1 _
      by_cases hQ0 : Qpt = 0
      · simp [hQ0, stateProj]
      · simp only [hQ0, ↓reduceIte]
        refine proj_bind xs _ _ _ _ s1 (proj_redQueryHsigProb C xs qS pk1 f.R _ Qpt f.m s1) ?_
        intro _ s2 _
        simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure, map_pure,
          stateProj]
        rw [challengeFinalRed_eq xs s2]
        rfl
    have hfst := congrArg (Functor.map Prod.fst) hstep
    simpa only [Functor.map_map] using hfst

end Presampled

end Taproot.MuSig2EUF.Bridge
