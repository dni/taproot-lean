import Taproot.MuSig2EUF.BridgeStep

open OracleComp OracleSpec GroupModel.Interaction

/-!
# Exact erasure equivalence (`eufAdvantage_eq_runCore`)

Slice 3a: combines the fixed-`xs` syntactic erasure (`BridgeStep`) with
equivalence between pre-sampling `2 * qS` Round-1 nonces and sampling `(k₁, k₂)`
on demand inside `oracleSign`, establishing exact equality between
`eufAdvantage C adv.toEufAdversary` and the acceptance probability of `runCore`
under `qS` Round-1 `Sign` queries.
-/

namespace Taproot.MuSig2EUF.Bridge

open Curve BIP340 DLC MuSig2 MuSig2Security
open AOMDL (AlgRep InteractiveState AomdlFullSpec aomdlHandler)
open Reduction

section ProbabilityHelpers

private theorem prEvent_unused_left {α β : Type}
    (mx : ProbComp α) (my : ProbComp β) (p : β → Prop) :
    prEvent (p <$> (mx >>= fun _ => my)) = prEvent (p <$> my) := by
  have h1 := prEvent_true_add_prFail mx
  rw [prFail_eq_zero_of_lossless, add_zero] at h1
  rw [map_bind, _root_.prEvent_bind_const, h1, one_mul]

private theorem prEvent_unused_left_pr {α β : Type}
    (mx : ProbComp α) (my : ProbComp β) (p : β → Prop) :
    Pr{let _ ← mx; let y ← my}[p y] = Pr{let y ← my}[p y] := by
  simpa only [map_bind] using prEvent_unused_left mx my p

private theorem prEvent_query_comm {β γ : Type} (k : ℕ) (my : ProbComp β)
    (g : Fin (k + 1) → β → ProbComp γ) (p : γ → Prop) :
    prEvent (p <$> ((unifSpec.query k : ProbComp (Fin (k + 1))) >>=
        fun u => my >>= fun y => g u y)) =
      prEvent (p <$> (my >>= fun y =>
        (unifSpec.query k : ProbComp (Fin (k + 1))) >>= fun u => g u y)) := by
  induction my using OracleComp.inductionOn generalizing g with
  | pure b => simp only [pure_bind]
  | query_bind l ky ihy =>
    change prEvent (p <$> ((unifSpec.query k : ProbComp (Fin (k + 1))) >>= fun u =>
        (unifSpec.query l : ProbComp (Fin (l + 1))) >>= fun v => ky v >>= fun y => g u y)) =
      prEvent (p <$> ((unifSpec.query l : ProbComp (Fin (l + 1))) >>= fun v =>
        ky v >>= fun y => (unifSpec.query k : ProbComp (Fin (k + 1))) >>= fun u => g u y))
    rw [prEvent_bind_eq_sum_fintype, prEvent_bind_eq_sum_fintype]
    conv_rhs =>
      arg 2; ext v; rw [← ihy v g]
    simp_rw [prEvent_bind_eq_sum_fintype, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    exact mul_left_comm _ _ _

private theorem prEvent_bind_comm {α β γ : Type}
    (mx : ProbComp α) (my : ProbComp β)
    (f : α → β → ProbComp γ) (p : γ → Prop) :
    prEvent (p <$> (mx >>= fun x => my >>= fun y => f x y)) =
      prEvent (p <$> (my >>= fun y => mx >>= fun x => f x y)) := by
  induction mx using OracleComp.inductionOn generalizing f with
  | pure a => simp only [pure_bind]
  | query_bind k kx ihx =>
    simp only [bind_assoc]
    trans prEvent (p <$> ((unifSpec.query k : ProbComp (Fin (k + 1))) >>= fun u =>
      my >>= fun y => kx u >>= fun x => f x y))
    · exact prEvent_bind_congr _ _ _ p p (fun u => ihx u f)
    · exact prEvent_query_comm k my (fun u y => kx u >>= fun x => f x y) p

private theorem prEvent_bind_comm_prop {α β : Type}
    (mx : ProbComp α) (my : ProbComp β) (g : α → β → ProbComp Prop) :
    prEvent (mx >>= fun x => my >>= fun y => g x y) =
      prEvent (my >>= fun y => mx >>= fun x => g x y) := by
  have h := prEvent_bind_comm mx my g id
  simpa only [id_map] using h

end ProbabilityHelpers

section Erasure

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

/-- Whether a plain `Message (Request M) G` is a Round-1 `Sign` query. -/
def isPlainSign {G : Unit → Type} (msg : Message (Request M) G) : Bool :=
  match msg.data with
  | .sign _ => true
  | _ => false

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
theorem isPlainSign_true {G : Unit → Type} {msg : Message (Request M) G}
    (h : isPlainSign msg = true) : ∃ sid, msg.data = Request.sign sid := by
  rcases msg with ⟨req, groups⟩
  cases req <;> simp_all [isPlainSign]

omit [Fact n.Prime] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
/-- Erasing AGM explanations preserves the Round-1 `Sign` query bound. -/
theorem toEufAdversary_signBound (adv : AlgebraicEufAdversary n E M)
    (pk1 : E) (qS : ℕ)
    (hS : IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => isSignQuery q = true) qS) :
    IsQueryBoundP (adv.toEufAdversary.main (AGM.initial C.G pk1))
      (fun msg => isPlainSign msg = true) qS := by
  apply (isQueryBoundP_map_iff _ _ _).mpr
  refine hS.simulateQ_of_step ?_ ?_
  · rintro ⟨⟨req, groups⟩, coeff⟩ hq
    cases req <;> simp_all [isSignQuery, isPlainSign, forgetExplanations_apply]
  · rintro ⟨⟨req, groups⟩, coeff⟩ hq
    cases req <;> simp_all [isSignQuery, isPlainSign, forgetExplanations_apply,
      monadLift_self, isQueryBoundP_query_bind_iff, isQueryBoundP_pure]

/-- Multi-step syntactic erasure from `redHandler` + `redFinishProb` to
`presampledEufHandler` + `finishEuf`. -/
theorem erased_program {qS : ℕ} {xs : List (ZMod n)}
    (program : OracleComp
      (explainedSpec (ZMod n) (AGM.Group n E) (Request M) (Reply n M))
      (Explained (ZMod n) (M × ZMod n) (AGM.Group n E)))
    {budget : ℕ} {st : RedState n E X M} {aomdlSt : InteractiveState n}
    (hinv : RedInv C qS xs budget st aomdlSt)
    (halg : IsAlgebraic (AGM.representedBasis C (xs.map C.mulG) st.reps) program)
    (hbud : IsQueryBoundP program (fun q => isSignQuery q = true) budget) :
    (fun p => p.1.1.1) <$>
        (simulateQ (aomdlHandler C)
          ((simulateQ (redHandler C qS (xs.map C.mulG)) program).run st >>= fun p1 =>
            (liftRedProb (redFinishProb C qS (((xs.map C.mulG)[0]?).getD 0) p1.1)).run p1.2)).run
          aomdlSt =
      Prod.fst <$>
        (do
          let out ← simulateQ (presampledEufHandler C qS xs)
            (Explained.value <$>
              simulateQ
                (forgetExplanations ⟨fun q =>
                  liftM ((plainSpec (AGM.Group n E) (Request M) (Reply n M)).query q)⟩)
                program)
          liftSlot (finishEuf C (((xs.map C.mulG)[0]?).getD 0) (decodeForge out))).run
          (stateProj xs st) := by
  induction program using OracleComp.inductionOn generalizing budget st aomdlSt with
  | pure out =>
    simp only [simulateQ_pure, StateT.run_pure, pure_bind, map_pure, run_liftSlot,
      simulate_liftRedProb, Functor.map_map, stateProj]
    exact proj_redFinishProb C xs qS (((xs.map C.mulG)[0]?).getD 0) out st
  | query_bind q next ih =>
    obtain ⟨hq, hn⟩ := (isAlgebraic_query _ _ _).mp halg
    rw [isQueryBoundP_query_bind_iff] at hbud
    simp only [simulateQ_map, simulateQ_bind, simulateQ_spec_query,
      forgetExplanations_apply, monadLift_self, StateT.run_bind, StateT.run_map,
      map_bind, bind_map_left, bind_assoc]
    rw [← erased_redHandler_step C q hinv hbud.1, bind_map_left]
    apply bind_congr_of_forall_mem_support
    rintro ⟨⟨reply, stMid⟩, aomdlMid⟩ hstep
    obtain ⟨hinvMid, hbasisEq⟩ := redHandler_spec C hinv hq hbud.1 hstep
    have hih := ih reply hinvMid (by rw [hbasisEq]; exact hn reply) (hbud.2 reply)
    simpa only [simulateQ_map, simulateQ_bind, StateT.run_map, StateT.run_bind,
      bind_map_left, map_bind, bind_assoc] using hih

/-- Fixed-`xs` erasure of `runCore`. -/
theorem erased_runCore_eq (qS : ℕ) (xs : List (ZMod n))
    (adv : AlgebraicEufAdversary n E M)
    (hxs : xs.length = 2 * qS + 1)
    (hbud : IsQueryBoundP (adv.main (AGM.initial C.G (C.mulG ((xs[0]?).getD 0))))
      (fun q => isSignQuery q = true) qS) :
    (fun p => p.1.1.1) <$>
        (simulateQ (aomdlHandler C)
          (runCore C qS (xs.map C.mulG) adv)).run ⟨xs, [], false⟩ =
      Prod.fst <$>
        (do
          let pk1 := C.mulG ((xs[0]?).getD 0)
          let out ← simulateQ (presampledEufHandler C qS xs)
            (adv.toEufAdversary.main (AGM.initial C.G pk1))
          liftSlot (finishEuf C pk1 (decodeForge out))).run
          (EufState.init ((xs[0]?).getD 0), 0) := by
  have hpos : 0 < xs.length := by omega
  have hpk1 : ((xs.map C.mulG)[0]?).getD 0 = C.mulG ((xs[0]?).getD 0) := by
    simp [hpos]
  have hinv0 : RedInv C qS xs qS
      (RedState.init (n := n) (E := E) (X := X) (M := M) qS) ⟨xs, [], false⟩ :=
    redInv_init C qS xs hxs
  have halg0 : IsAlgebraic
      (AGM.representedBasis C (xs.map C.mulG) (RedState.init (n := n) (E := E)
        (X := X) (M := M) qS).reps)
      (adv.main (AGM.initial C.G (((xs.map C.mulG)[0]?).getD 0))) := by
    change IsAlgebraic
      (AGM.representedBasis C (xs.map C.mulG)
        (AGM.initialRepresentations (2 * qS + 1))) _
    cases xs with
    | nil => simp at hpos
    | cons x0 xs' =>
      rw [← hxs, AGM.representedBasis_initial C x0 xs']
      exact adv.algebraic _
  have hbud0 : IsQueryBoundP
      (adv.main (AGM.initial C.G (((xs.map C.mulG)[0]?).getD 0)))
      (fun q => isSignQuery q = true) qS := by
    rw [hpk1]; exact hbud
  have he := erased_program C
    (adv.main (AGM.initial C.G (((xs.map C.mulG)[0]?).getD 0))) hinv0 halg0 hbud0
  have hrun :
      (runCore C qS (xs.map C.mulG) adv) =
        ((simulateQ (redHandler C qS (xs.map C.mulG))
            (adv.main (AGM.initial C.G (((xs.map C.mulG)[0]?).getD 0)))).run
          (RedState.init qS) >>= fun p1 =>
          (liftRedProb (redFinishProb C qS (((xs.map C.mulG)[0]?).getD 0) p1.1)).run p1.2) := by
    simp [runCore]
  have hst0 : stateProj xs (RedState.init (n := n) (E := E) (X := X) (M := M) qS) =
      (EufState.init ((xs[0]?).getD 0), 0) := rfl
  rw [hrun, he, hpk1, hst0]
  rfl

/-! ## Half 2: Pre-sampled nonce list vs on-the-fly `oracleSign` -/

/-- Sample `m` uniform pairs `(k₁, k₂) ∈ (ZMod n)²`. -/
noncomputable def samplePairs : ℕ → ProbComp (List (ZMod n × ZMod n))
  | 0 => pure []
  | m + 1 => do
    let k1 ← ($ᵗ (ZMod n) : ProbComp (ZMod n))
    let k2 ← ($ᵗ (ZMod n) : ProbComp (ZMod n))
    let ps ← samplePairs m
    pure ((k1, k2) :: ps)

/-- Flatten `(k₁, k₂)` pairs into a flat scalar list. -/
def flattenPairs : List (ZMod n × ZMod n) → List (ZMod n)
  | [] => []
  | (k1, k2) :: ps => k1 :: k2 :: flattenPairs ps

private theorem flattenPairs_length :
    ∀ (ps : List (ZMod n × ZMod n)), (flattenPairs ps).length = 2 * ps.length
  | [] => rfl
  | (_, _) :: ps => by
    simp only [flattenPairs, List.length_cons, flattenPairs_length ps]
    omega

private theorem mem_support_samplePairs_length :
    ∀ {m : ℕ} {ps : List (ZMod n × ZMod n)},
      ps ∈ support (samplePairs (n := n) m) → ps.length = m
  | 0, ps, h => by
    simp only [samplePairs, support_pure, Set.mem_singleton_iff] at h
    simp [h]
  | m + 1, ps, h => by
    simp only [samplePairs, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at h
    obtain ⟨k1, _, k2, _, ps', hps', rfl⟩ := h
    simp [mem_support_samplePairs_length hps']

private theorem map_const_mapM {α β γ : Type} (g : α → β) (mx : ProbComp γ) :
    ∀ (l : List α), (l.map g).mapM (fun _ => mx) = l.mapM (fun _ => mx)
  | [] => rfl
  | _ :: tl => by simp [List.mapM_cons, map_const_mapM g mx tl]

private theorem range_mapM_succ {γ : Type} (m : ℕ) (mx : ProbComp γ) :
    (List.range (m + 1)).mapM (fun _ => mx) =
      (mx >>= fun x => (List.range m).mapM (fun _ => mx) >>= fun xs => pure (x :: xs)) := by
  rw [List.range_succ_eq_map, List.mapM_cons, map_const_mapM]

private theorem flattenPairs_samplePairs_eq :
    ∀ (m : ℕ),
      flattenPairs <$> samplePairs (n := n) m =
        (List.range (2 * m)).mapM (fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n)))
  | 0 => by simp [samplePairs, flattenPairs]
  | m + 1 => by
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, range_mapM_succ, range_mapM_succ, ← flattenPairs_samplePairs_eq m]
    simp [samplePairs, flattenPairs, map_bind, bind_assoc]

private theorem range_sample_split (qS : ℕ) :
    (List.range (2 * qS + 1)).mapM (fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n))) =
      (($ᵗ (ZMod n) : ProbComp (ZMod n)) >>= fun sk1 =>
        samplePairs (n := n) qS >>= fun ps => pure (sk1 :: flattenPairs ps)) := by
  rw [range_mapM_succ, ← flattenPairs_samplePairs_eq qS]
  simp [bind_map_left]

private theorem flattenPairs_getElem1 :
    ∀ (ps : List (ZMod n × ZMod n)) (j : ℕ) (hj : j < ps.length),
      (flattenPairs ps)[2 * j]? = some (ps[j]'hj).1 ∧
        (flattenPairs ps)[2 * j + 1]? = some (ps[j]'hj).2
  | [], _, hj => by simp at hj
  | (k1, k2) :: ps, 0, _ => by simp [flattenPairs]
  | (k1, k2) :: ps, j + 1, hj => by
    simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
    obtain ⟨h1, h2⟩ := flattenPairs_getElem1 ps j hj
    have e1 : 2 * (j + 1) = (2 * j) + 1 + 1 := by omega
    have e2 : 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 := by omega
    simp only [flattenPairs, e1, e2, List.getElem?_cons_succ, List.getElem_cons_succ]
    exact ⟨h1, h2⟩

/-- Lift a `StateT EufState ProbComp` action to carry an untouched list of remaining
nonce pairs. -/
def liftRem {α : Type} (m : StateT (EufState n E X M) ProbComp α) :
    StateT (EufState n E X M × List (ZMod n × ZMod n)) ProbComp α :=
  fun p => (fun r => (r.1, (r.2, p.2))) <$> m.run p.1

omit [Fact n.Prime] [AddCommGroup E] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
@[simp] theorem run_liftRem {α : Type}
    (m : StateT (EufState n E X M) ProbComp α)
    (st : EufState n E X M) (rem : List (ZMod n × ZMod n)) :
    (liftRem m).run (st, rem) = (fun r => (r.1, (r.2, rem))) <$> m.run st := rfl

/-- Stack-popping Round-1 `Sign` handler: checks `sid ∈ st.usedSids` first, then
pops the head pair `(k₁, k₂)` from `rem`. -/
def popSign (sid : ℕ) :
    StateT (EufState n E X M × List (ZMod n × ZMod n)) ProbComp
      (Message Bool (AGM.Group n E)) :=
  fun p =>
    let st := p.1
    if sid ∈ st.usedSids then
      pure (⟨false, fun _ => []⟩, (st, p.2))
    else
      match p.2 with
      | [] => pure (⟨false, fun _ => []⟩, (st, []))
      | (k1, k2) :: rem =>
        pure (⟨true, fun _ => [⟨C.mulG k1⟩, ⟨C.mulG k2⟩]⟩,
          ({ st with
              S := (sid, ⟨k1, k2⟩) :: st.S
              usedSids := sid :: st.usedSids }, rem))

/-- Plain `QueryImpl` popping `(k₁, k₂)` from the remaining-pair list on `.sign`. -/
noncomputable def popEufHandler :
    QueryImpl (plainSpec (AGM.Group n E) (Request M) (Reply n M))
      (StateT (EufState n E X M × List (ZMod n × ZMod n)) ProbComp) where
  toFun msg :=
    show StateT (EufState n E X M × List (ZMod n × ZMod n)) ProbComp
        (Message (Reply n M msg.data) (AGM.Group n E)) from
      match msg.data with
      | .sign sid => popSign C sid
      | .random k => liftRem (eufHandler C ⟨.random k, msg.groups⟩)
      | .hagg arity => liftRem (eufHandler C ⟨.hagg arity, msg.groups⟩)
      | .hnon m => liftRem (eufHandler C ⟨.hnon m, msg.groups⟩)
      | .hsig m => liftRem (eufHandler C ⟨.hsig m, msg.groups⟩)
      | .sign' sid m numKeys honestIdx =>
        liftRem (eufHandler C ⟨.sign' sid m numKeys honestIdx, msg.groups⟩)
      | .sign'' sid => liftRem (eufHandler C ⟨.sign'' sid, msg.groups⟩)

private theorem lift_step_eq_rem {α : Type} {qS j : ℕ} (ps : List (ZMod n × ZMod n))
    (hj : j ≤ qS) (st : EufState n E X M) (mm : StateT (EufState n E X M) ProbComp α) :
    (fun r => (r.1, (r.2.1, ps.drop r.2.2))) <$> (liftSlot mm).run (st, j) =
        (liftRem mm).run (st, ps.drop j) ∧
      ∀ r ∈ support ((liftSlot mm).run (st, j)), r.2.2 ≤ qS := by
  refine ⟨?_, ?_⟩
  · rw [run_liftSlot, run_liftRem, Functor.map_map]
  · intro r hr
    rw [run_liftSlot, support_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    exact hj

private theorem presampled_step_eq_pop {qS j : ℕ} {sk1 : ZMod n}
    {ps : List (ZMod n × ZMod n)} (hps : ps.length = qS) (hj : j ≤ qS)
    (st : EufState n E X M)
    (msg : Message (Request M) (AGM.Group n E)) :
    (fun r => (r.1, (r.2.1, ps.drop r.2.2))) <$>
        (presampledEufHandler C qS (sk1 :: flattenPairs ps) msg).run (st, j) =
      (popEufHandler C msg).run (st, ps.drop j) ∧
      ∀ r ∈ support ((presampledEufHandler C qS (sk1 :: flattenPairs ps) msg).run (st, j)),
        r.2.2 ≤ qS := by
  rcases msg with ⟨req, groups⟩
  cases req with
  | sign sid =>
    change (fun r => (r.1, (r.2.1, ps.drop r.2.2))) <$>
        (presampledSign C qS (sk1 :: flattenPairs ps) sid).run (st, j) =
      (popSign C sid).run (st, ps.drop j) ∧
      ∀ r ∈ support ((presampledSign C qS (sk1 :: flattenPairs ps) sid).run (st, j)),
        r.2.2 ≤ qS
    unfold presampledSign popSign
    dsimp only [StateT.run]
    by_cases hused : sid ∈ st.usedSids
    · simp [hused, hj]
    · simp only [hused, ↓reduceIte]
      by_cases hjlt : j < qS
      · have hjps : j < ps.length := hps ▸ hjlt
        have hdrop : ps.drop j = ps[j] :: ps.drop (j + 1) := List.drop_eq_getElem_cons hjps
        obtain ⟨hg1, hg2⟩ := flattenPairs_getElem1 ps j hjps
        have hx1 : ((sk1 :: flattenPairs ps)[1 + 2 * j]?).getD 0 = ps[j].1 := by
          have e1 : 1 + 2 * j = 2 * j + 1 := by omega
          rw [e1, List.getElem?_cons_succ, hg1]; rfl
        have hx2 : ((sk1 :: flattenPairs ps)[2 + 2 * j]?).getD 0 = ps[j].2 := by
          have e2 : 2 + 2 * j = (2 * j + 1) + 1 := by omega
          rw [e2, List.getElem?_cons_succ, hg2]; rfl
        rw [hdrop]
        rcases hpsj : ps[j] with ⟨k1, k2⟩
        have hx1' : ((sk1 :: flattenPairs ps)[1 + 2 * j]?).getD 0 = k1 := by
          rw [hx1, hpsj]
        have hx2' : ((sk1 :: flattenPairs ps)[2 + 2 * j]?).getD 0 = k2 := by
          rw [hx2, hpsj]
        simp only [hjlt, ↓reduceIte, map_pure, hx1', hx2', support_pure,
          Set.mem_singleton_iff, forall_eq]
        exact ⟨by simp, by omega⟩
      · have hjEq : j = qS := by omega
        subst hjEq
        have hdrop : ps.drop ps.length = [] := List.drop_length
        rw [← hps, hdrop]
        simp [hps]
  | random k => exact lift_step_eq_rem ps hj st (eufHandler C ⟨.random k, groups⟩)
  | hagg arity => exact lift_step_eq_rem ps hj st (eufHandler C ⟨.hagg arity, groups⟩)
  | hnon m => exact lift_step_eq_rem ps hj st (eufHandler C ⟨.hnon m, groups⟩)
  | hsig m => exact lift_step_eq_rem ps hj st (eufHandler C ⟨.hsig m, groups⟩)
  | sign' sid m numKeys honestIdx =>
    exact lift_step_eq_rem ps hj st (eufHandler C ⟨.sign' sid m numKeys honestIdx, groups⟩)
  | sign'' sid => exact lift_step_eq_rem ps hj st (eufHandler C ⟨.sign'' sid, groups⟩)

private theorem presampled_sim_eq_pop {α : Type} {qS : ℕ} {sk1 : ZMod n}
    {ps : List (ZMod n × ZMod n)} (hps : ps.length = qS)
    (plainProg : OracleComp (plainSpec (AGM.Group n E) (Request M) (Reply n M)) α)
    (tail : α → EufState n E X M → ProbComp Bool) :
    ∀ {j : ℕ} (hj : j ≤ qS) (st : EufState n E X M),
      ((simulateQ (presampledEufHandler C qS (sk1 :: flattenPairs ps)) plainProg).run (st, j) >>=
          fun r => tail r.1 r.2.1) =
        ((simulateQ (popEufHandler C) plainProg).run (st, ps.drop j) >>=
          fun r => tail r.1 r.2.1) := by
  induction plainProg using OracleComp.inductionOn with
  | pure a =>
    intro j _ st
    simp
  | query_bind msg next ih =>
    intro j hj st
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
    obtain ⟨hstepEq, hstepLe⟩ := presampled_step_eq_pop C hps hj st msg
    rw [← hstepEq, bind_map_left]
    apply bind_congr_of_forall_mem_support
    rintro ⟨reply, st', j'⟩ hr
    exact ih reply (hstepLe _ hr) st'

private theorem pop_prEvent_eq_euf {α : Type}
    (plainProg : OracleComp (plainSpec (AGM.Group n E) (Request M) (Reply n M)) α)
    (tail : α → EufState n E X M → ProbComp Bool) :
    ∀ {budget m : ℕ} (hbm : budget ≤ m) (st : EufState n E X M),
      IsQueryBoundP plainProg (fun msg => isPlainSign msg = true) budget →
      Pr{let rem ← samplePairs (n := n) m
         let r ← (simulateQ (popEufHandler C) plainProg).run (st, rem)
         let b ← tail r.1 r.2.1}[b = true] =
      Pr{let r ← (simulateQ (eufHandler C) plainProg).run st
         let b ← tail r.1 r.2}[b = true] := by
  induction plainProg using OracleComp.inductionOn with
  | pure a =>
    intro budget m _ st _
    simp only [simulateQ_pure, StateT.run_pure, pure_bind]
    exact prEvent_unused_left_pr (samplePairs (n := n) m) (tail a st) (· = true)
  | query_bind msg next ih =>
    intro budget m hbm st hbud
    rw [isQueryBoundP_query_bind_iff] at hbud
    obtain ⟨hstepBud, hnextBud⟩ := hbud
    by_cases hns : isPlainSign msg = true
    · obtain ⟨sid, hsid⟩ := isPlainSign_true hns
      rcases msg with ⟨req, groups⟩
      simp only at hsid
      subst hsid
      have hbPos : 0 < budget := hstepBud.resolve_left (by simpa using hns)
      have hmPos : 0 < m := lt_of_lt_of_le hbPos hbm
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
      change Pr{let rem ← samplePairs (n := n) m
                let x ← (popSign C sid).run (st, rem)
                let r ← (simulateQ (popEufHandler C) (next x.1)).run x.2
                let b ← tail r.1 r.2.1}[b = true] =
        Pr{let x ← (oracleSign C sid).run st
           let r ← (simulateQ (eufHandler C) (next x.1)).run x.2
           let b ← tail r.1 r.2}[b = true]
      by_cases hused : sid ∈ st.usedSids
      · have hpopUsed : ∀ rem, (popSign C sid).run (st, rem) =
            pure (⟨false, fun _ => []⟩, (st, rem)) := by
          intro rem; simp [popSign, StateT.run, hused]
        have horacleUsed : (oracleSign C sid).run st =
            pure (⟨false, fun _ => []⟩, st) := by
          simp [oracleSign, hused, StateT.run_bind, StateT.run_get, pure_bind]
        simp only [hpopUsed, horacleUsed, pure_bind]
        have hnb := hnextBud ⟨false, fun _ => []⟩
        simp only [isPlainSign, ↓reduceIte] at hnb
        exact ih ⟨false, fun _ => []⟩ (by omega) st hnb
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have horacleFresh : (oracleSign C sid).run st =
            (($ᵗ (ZMod n) : ProbComp (ZMod n)) >>= fun k1 =>
              ($ᵗ (ZMod n) : ProbComp (ZMod n)) >>= fun k2 =>
              pure (⟨true, fun _ => [⟨C.mulG k1⟩, ⟨C.mulG k2⟩]⟩,
                { st with
                    S := (sid, ⟨k1, k2⟩) :: st.S
                    usedSids := sid :: st.usedSids })) := by
          simp [oracleSign, hused, StateT.run_bind, StateT.run_get,
            StateT.run_monadLift, monadLift_self, StateT.run_set, pure_bind,
            StateT.run_pure]
        have hpopFresh : ∀ (k1 k2 : ZMod n) (rem' : List (ZMod n × ZMod n)),
            (popSign C sid).run (st, (k1, k2) :: rem') =
              pure (⟨true, fun _ => [⟨C.mulG k1⟩, ⟨C.mulG k2⟩]⟩,
                ({ st with
                    S := (sid, ⟨k1, k2⟩) :: st.S
                    usedSids := sid :: st.usedSids }, rem')) := by
          intro k1 k2 rem'; simp [popSign, StateT.run, hused]
        rw [horacleFresh]
        simp only [samplePairs, bind_assoc, pure_bind]
        simp_rw [hpopFresh, pure_bind]
        refine prEvent_bind_congr_of_support _ _ _ fun k1 _ => ?_
        refine prEvent_bind_congr_of_support _ _ _ fun k2 _ => ?_
        have hnb := hnextBud ⟨true, fun _ => [⟨C.mulG k1⟩, ⟨C.mulG k2⟩]⟩
        simp only [isPlainSign, ↓reduceIte] at hnb
        exact ih _ (by omega) _ hnb
    · have hpopEq : ∀ rem, (popEufHandler C msg).run (st, rem) =
          (fun r => (r.1, (r.2, rem))) <$> (eufHandler C msg).run st := by
        intro rem
        rcases msg with ⟨req, groups⟩
        cases req <;> first | rfl | (exfalso; simp [isPlainSign] at hns)
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, bind_assoc]
      simp only [hpopEq, bind_map_left]
      rw [prEvent_bind_comm_prop]
      refine prEvent_bind_congr_of_support _ _ _ ?_
      rintro ⟨reply, st'⟩ _
      have hnb := hnextBud reply
      simp only [hns, Bool.false_eq_true, ↓reduceIte] at hnb
      exact ih reply hbm st' hnb

/-- **Exact erasure equivalence (Theorem 2, Slice 3a)**:
under `qS` Round-1 `Sign` queries, `eufAdvantage C adv.toEufAdversary` equals
the acceptance probability of `Reduction.runCore C qS` on `2 * qS + 1` uniform
discrete-log challenges. -/
theorem eufAdvantage_eq_runCore (qS : ℕ) (adv : AlgebraicEufAdversary n E M)
    (hS : ∀ pk1, IsQueryBoundP (adv.main (AGM.initial C.G pk1))
      (fun q => isSignQuery q = true) qS) :
    eufAdvantage C adv.toEufAdversary =
      Pr{let xs ← (List.range (2 * qS + 1)).mapM
           fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n))
         let p ← (simulateQ (aomdlHandler C)
           (runCore C qS (xs.map C.mulG) adv)).run ⟨xs, [], false⟩}[p.1.1.1 = true] := by
  have hrhsSplit :
      (do
        let xs ← (List.range (2 * qS + 1)).mapM
          fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n))
        let p ← (simulateQ (aomdlHandler C)
          (runCore C qS (xs.map C.mulG) adv)).run ⟨xs, [], false⟩
        pure p.1.1.1) =
      (do
        let sk1 ← ($ᵗ (ZMod n) : ProbComp (ZMod n))
        let pk1 := C.mulG sk1
        let ps ← samplePairs (n := n) qS
        let r ← (simulateQ (popEufHandler C)
          (adv.toEufAdversary.main (AGM.initial C.G pk1))).run (EufState.init sk1, ps)
        Prod.fst <$> (finishEuf C pk1 (decodeForge r.1)).run r.2.1) := by
    rw [range_sample_split]
    simp only [bind_assoc, pure_bind]
    apply bind_congr
    intro sk1
    apply bind_congr_of_forall_mem_support
    intro ps hpsMem
    have hpsLen : ps.length = qS := mem_support_samplePairs_length hpsMem
    set xs := sk1 :: flattenPairs ps
    have hxsLen : xs.length = 2 * qS + 1 := by
      simp [xs, flattenPairs_length, hpsLen]
    have herase := erased_runCore_eq C qS xs adv hxsLen (hS (C.mulG sk1))
    rw [bind_pure_comp, herase]
    have hsimPop := presampled_sim_eq_pop C (sk1 := sk1) hpsLen
      (adv.toEufAdversary.main (AGM.initial C.G (C.mulG sk1)))
      (fun out stFin => Prod.fst <$>
        (finishEuf C (C.mulG sk1) (decodeForge out)).run stFin)
      (Nat.zero_le qS) (EufState.init sk1)
    have hls : ∀ {α : Type} (mm : StateT (EufState n E X M) ProbComp α)
        (q : EufState n E X M × ℕ), (liftSlot mm).run q =
          (fun r => (r.1, (r.2, q.2))) <$> mm.run q.1 := fun _ _ => rfl
    have hx0 : (xs[0]?).getD 0 = sk1 := rfl
    simp only [StateT.run_bind, hls, hx0, map_bind, bind_map_left,
      Functor.map_map] at hsimPop ⊢
    simpa [List.drop] using hsimPop
  have hLHS : eufCmaExperiment C adv.toEufAdversary =
      (do
        let sk1 ← ($ᵗ (ZMod n) : ProbComp (ZMod n))
        let r ← (simulateQ (eufHandler C)
          (adv.toEufAdversary.main (AGM.initial C.G (C.mulG sk1)))).run (EufState.init sk1)
        Prod.fst <$> (finishEuf C (C.mulG sk1) (decodeForge r.1)).run r.2) := by
    unfold eufCmaExperiment
    simp only [StateT.run_bind, bind_assoc]
    refine bind_congr fun sk1 => ?_
    refine bind_congr fun r => ?_
    rw [← bind_pure_comp]
  have hRHS :
      Pr{let xs ← (List.range (2 * qS + 1)).mapM
           fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n))
         let p ← (simulateQ (aomdlHandler C)
           (runCore C qS (xs.map C.mulG) adv)).run ⟨xs, [], false⟩}[p.1.1.1 = true] =
      prEvent ((· = true) <$>
        (do
          let xs ← (List.range (2 * qS + 1)).mapM
            fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n))
          let p ← (simulateQ (aomdlHandler C)
            (runCore C qS (xs.map C.mulG) adv)).run ⟨xs, [], false⟩
          pure p.1.1.1)) := by
    simp [map_bind, Functor.map_map]
  unfold eufAdvantage
  rw [hLHS, hRHS, hrhsSplit]
  simp only [map_bind]
  refine prEvent_bind_congr_of_support _ _ _ fun sk1 _ => ?_
  have hpop := pop_prEvent_eq_euf C
    (adv.toEufAdversary.main (AGM.initial C.G (C.mulG sk1)))
    (fun out stFin => Prod.fst <$>
      (finishEuf C (C.mulG sk1) (decodeForge out)).run stFin)
    (le_refl qS) (EufState.init sk1)
    (toEufAdversary_signBound C adv (C.mulG sk1) qS (hS (C.mulG sk1)))
  simpa [StateT.run_bind, map_bind, bind_assoc, Functor.map_map] using hpop.symm

end Erasure

end Taproot.MuSig2EUF.Bridge
