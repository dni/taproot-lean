import Taproot.NestedEUF.Flat

open OracleComp OracleSpec GroupModel.Interaction

/-!
# Depth-one collapse of the nested EUF-CMA experiment onto the flat experiment

For every flat sealed adversary `adv` there is a nested sealed adversary
`collapseAdv adv` (one-level trees only) with
`nestedAdvantage (collapseAdv adv) = eufAdvantage adv`.

The nested adversary runs `adv` under a translating handler. It forwards every request,
turns each flat `Sign'` (individual cosigner nonces) into a nested `Sign'` (the aggregate
`out_0` including the honest nonce, which it remembers from the `Sign` reply), and
forwards the final forgery as a one-level tree.

The proof is a lockstep simulation: the nested challenger state is a function
`convState` of the flat state, and the translator's table is a function `tsOf` of the
flat state, so one induction over the adversary program identifies both runs.
-/

namespace Taproot.NestedEUF

open Curve BIP340 DLC MuSig2 MuSig2Security

section Collapse

variable {n : ℕ} [Fact n.Prime] {E X M : Type} [AddCommGroup E]
  [DecidableEq E] [DecidableEq X] [DecidableEq M]
  (C : Curve n E X)

/-- Nested spec. -/
abbrev NSpec (n : ℕ) (E M : Type) :=
  plainSpec (AGM.Group n E) (Request M) (Reply n M)

/-- Flat spec. -/
abbrev FSpec (n : ℕ) (E M : Type) :=
  plainSpec (AGM.Group n E) (MuSig2EUF.Request M) (MuSig2EUF.Reply n M)

/-- Translator state: honest nonces `(R₁, R₂)` of sessions that completed `Sign`. -/
abbrev TS (n : ℕ) (E : Type) := List (ℕ × E × E)

/-- The honest nonce the translator remembers for session `sid` (`(0, 0)` if unknown). -/
def honestNonceOf (ts : TS n E) (sid : ℕ) : E × E :=
  match ts.find? (fun p => decide (p.1 = sid)) with
  | some (_, r) => r
  | none => (0, 0)

/-- The nested `Sign'` group list built from a flat `Sign'` group list: the aggregate nonce
`out_0` (all individual nonces summed, honest one taken from `honestR`), then the keys. -/
def signPrimeGroups (honestR : E × E) (numKeys honestIdx : ℕ)
    (gs : List (AGM.GroupElem n E)) : List (AGM.GroupElem n E) :=
  let L := (List.range numKeys).map fun k => ((gs[k]?).getD 0).val
  let pubs := MuSig2EUF.decodeSignPrimePubs numKeys honestIdx L
    (⟨0, honestR.1, honestR.2⟩ : PubSigner E) gs
  [⟨(pubs.map (·.R₁)).sum⟩, ⟨(pubs.map (·.R₂)).sum⟩] ++ gs.take numKeys

/-- Forward one nested request and update the translator table from the reply. -/
noncomputable def nqU (req : Request M) (groups : Groups (AGM.Group n E))
    (upd : Message (Reply n M req) (AGM.Group n E) → TS n E → TS n E) :
    StateT (TS n E) (OracleComp (NSpec n E M))
      (Message (Reply n M req) (AGM.Group n E)) :=
  fun ts => (fun a => (a, upd a ts)) <$>
    (liftM ((NSpec n E M).query ⟨req, groups⟩) : OracleComp (NSpec n E M) _)

/-- Translating handler from flat requests to nested requests. -/
noncomputable def transHandler :
    QueryImpl (FSpec n E M) (StateT (TS n E) (OracleComp (NSpec n E M))) where
  toFun msg :=
    show StateT (TS n E) (OracleComp (NSpec n E M))
        (Message (MuSig2EUF.Reply n M msg.data) (AGM.Group n E)) from
      match msg.data with
      | .random k => nqU (.random k) msg.groups (fun _ ts => ts)
      | .hagg arity => nqU (.hagg arity) msg.groups (fun _ ts => ts)
      | .hnon m => nqU (.hnon m) msg.groups (fun _ ts => ts)
      | .hsig m => nqU (.hsig m) msg.groups (fun _ ts => ts)
      | .sign sid =>
        nqU (.sign sid) msg.groups
          (fun (r : Message Bool (AGM.Group n E)) ts =>
            if r.data = true then
              (sid, (((r.groups ())[0]?).getD 0).val, (((r.groups ())[1]?).getD 0).val) :: ts
            else ts)
      | .sign' sid m numKeys honestIdx => fun ts =>
        (nqU (.sign' sid m [numKeys] [honestIdx])
          (fun _ => signPrimeGroups (honestNonceOf ts sid) numKeys honestIdx (msg.groups ()))
          (fun (r : Message (Option (ZMod n × ZMod n)) (AGM.Group n E)) ts =>
            if r.data.isSome then ts.filter (fun p => p.1 ≠ sid) else ts)).run ts
      | .sign'' sid => nqU (.sign'' sid) msg.groups (fun _ ts => ts)

theorem sim_nqU (req : Request M) (groups : Groups (AGM.Group n E))
    (upd : Message (Reply n M req) (AGM.Group n E) → TS n E → TS n E) (ts : TS n E)
    (ns : NState n E X M) :
    (simulateQ (nestedHandler C) ((nqU (n := n) (E := E) req groups upd).run ts)).run ns =
      (fun r => ((r.1, upd r.1 ts), r.2)) <$> (nestedHandler C ⟨req, groups⟩).run ns := by
  show (simulateQ (nestedHandler C) ((fun a => (a, upd a ts)) <$>
      (liftM ((NSpec n E M).query ⟨req, groups⟩) : OracleComp (NSpec n E M) _))).run ns = _
  rw [simulateQ_map, simulateQ_spec_query, StateT.run_map]

/-- Nested session from a flat primed session: one level, honest key `pk1`, the aggregate
nonce is the sum of all individual nonces. -/
def convPrimed (p : MuSig2EUF.PrimedSession n E M) : PrimedSession n E M :=
  ⟨[p.L], p.m, [⟨(p.pubs.map (·.R₁)).sum, (p.pubs.map (·.R₂)).sum⟩], p.ctx,
    p.sess.b, p.sess.R, p.sess.e, p.k₁, p.k₂⟩

/-- Nested challenger state corresponding to a flat challenger state. -/
def convState (st : MuSig2EUF.EufState n E X M) : NState n E X M :=
  ⟨st.sk1, st.S, st.S'.map (fun q => (q.1, convPrimed q.2)), st.usedSids,
    st.Q.map (fun p => ([p.1], p.2)), st.hagg, [], st.hnon, st.hsig⟩

/-- Translator table corresponding to a flat challenger state. -/
def tsOf (st : MuSig2EUF.EufState n E X M) : TS n E :=
  st.S.map fun p => (p.1, C.mulG p.2.k₁, C.mulG p.2.k₂)

/-- A nested stateful program that agrees with a flat one through `convState`. -/
def SimRel {α : Type} (m : StateT (NState n E X M) ProbComp α)
    (m' : StateT (MuSig2EUF.EufState n E X M) ProbComp α) : Prop :=
  ∀ es, m.run (convState es) = (fun r => (r.1, convState r.2)) <$> m'.run es

theorem SimRel.pure {α : Type} (a : α) :
    SimRel (X := X) (M := M) (pure a : StateT (NState n E X M) ProbComp α) (pure a) := by
  intro es
  simp

theorem SimRel.bind {α β : Type} {m : StateT (NState n E X M) ProbComp α}
    {m' : StateT (MuSig2EUF.EufState n E X M) ProbComp α}
    {f : α → StateT (NState n E X M) ProbComp β}
    {f' : α → StateT (MuSig2EUF.EufState n E X M) ProbComp β}
    (hm : SimRel m m') (hf : ∀ a, SimRel (f a) (f' a)) :
    SimRel (m >>= f) (m' >>= f') := by
  intro es
  simp only [StateT.run_bind]
  rw [hm es, bind_map_left, map_bind]
  congr 1
  funext r
  exact hf r.1 r.2

theorem SimRel.mapM {α β : Type} {g : α → StateT (NState n E X M) ProbComp β}
    {g' : α → StateT (MuSig2EUF.EufState n E X M) ProbComp β}
    (hg : ∀ a, SimRel (g a) (g' a)) (l : List α) :
    SimRel (l.mapM g) (l.mapM g') := by
  induction l with
  | nil => simpa using SimRel.pure ([] : List β)
  | cons a l ih =>
    simp only [List.mapM_cons]
    refine SimRel.bind (hg a) fun b => SimRel.bind ih fun bs => ?_
    exact SimRel.pure _

theorem queryHagg_sim (dom : MuSig2EUF.HaggDom E) :
    SimRel (queryHagg (n := n) (X := X) (M := M) dom) (MuSig2EUF.queryHagg dom) := by
  intro es
  unfold queryHagg MuSig2EUF.queryHagg
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only [convState]
  cases hf : List.find? (fun p => decide (p.1 = dom)) es.hagg with
  | none =>
    simp [hf, StateT.run_bind, StateT.run_set, StateT.run_monadLift, monadLift_self,
      convState]
  | some r =>
    rcases r with ⟨_, v⟩
    simp [hf]

theorem queryHnon_sim (dom : MuSig2EUF.HnonDom E X M) :
    SimRel (queryHnon (n := n) (X := X) (M := M) dom) (MuSig2EUF.queryHnon dom) := by
  intro es
  unfold queryHnon MuSig2EUF.queryHnon
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only [convState]
  cases hf : List.find? (fun p => decide (p.1 = dom)) es.hnon with
  | none =>
    simp [hf, StateT.run_bind, StateT.run_set, StateT.run_monadLift, monadLift_self,
      convState]
  | some r =>
    rcases r with ⟨_, v⟩
    simp [hf]

theorem queryHsig_sim (dom : MuSig2EUF.HsigDom X M) :
    SimRel (queryHsig (n := n) (E := E) (X := X) (M := M) dom) (MuSig2EUF.queryHsig dom) := by
  intro es
  unfold queryHsig MuSig2EUF.queryHsig
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only [convState]
  cases hf : List.find? (fun p => decide (p.1 = dom)) es.hsig with
  | none =>
    simp [hf, StateT.run_bind, StateT.run_set, StateT.run_monadLift, monadLift_self,
      convState]
  | some r =>
    rcases r with ⟨_, v⟩
    simp [hf]

theorem oracleHagg_sim (L : List E) (P : E) :
    SimRel (oracleHagg (n := n) (X := X) (M := M) L P) (MuSig2EUF.oracleHagg L P) := by
  unfold oracleHagg MuSig2EUF.oracleHagg
  split_ifs
  · refine SimRel.bind (SimRel.mapM (fun P' => queryHagg_sim (L, P')) L) fun _ => ?_
    exact queryHagg_sim (L, P)
  · exact queryHagg_sim (L, P)

theorem oracleHnon_sim (R₁ R₂ Q : E) (m : M) :
    SimRel (oracleHnon C R₁ R₂ Q m) (MuSig2EUF.oracleHnon C R₁ R₂ Q m) := by
  unfold oracleHnon MuSig2EUF.oracleHnon
  split_ifs
  · exact SimRel.pure _
  · exact queryHnon_sim _

theorem oracleHsig_sim (R Q : E) (m : M) :
    SimRel (oracleHsig C R Q m) (MuSig2EUF.oracleHsig C R Q m) := by
  unfold oracleHsig MuSig2EUF.oracleHsig
  split_ifs
  · exact SimRel.pure _
  · exact queryHsig_sim _

theorem find_map_fst {α β : Type} (l : List (ℕ × α)) (g : α → β) (sid : ℕ) :
    (l.map (fun q => (q.1, g q.2))).find? (fun p => decide (p.1 = sid)) =
      (l.find? (fun p => decide (p.1 = sid))).map (fun q => (q.1, g q.2)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.find?_cons]
    by_cases h : a.1 = sid <;> simp [h, ih]

theorem filter_map_fst {α β : Type} (l : List (ℕ × α)) (g : α → β) (sid : ℕ) :
    (l.map (fun q => (q.1, g q.2))).filter (fun p => p.1 ≠ sid) =
      (l.filter (fun p => p.1 ≠ sid)).map (fun q => (q.1, g q.2)) := by
  rw [List.filter_map]
  rfl

theorem oracleSign''_sim (sid : ℕ) :
    SimRel (oracleSign'' (X := X) (M := M) C sid) (MuSig2EUF.oracleSign'' C sid) := by
  intro es
  unfold oracleSign'' MuSig2EUF.oracleSign''
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only [convState]
  rw [find_map_fst]
  cases hf : List.find? (fun p => decide (p.1 = sid)) es.S' with
  | none => simp
  | some r =>
    rcases r with ⟨_, primed⟩
    simp only [Option.map_some, StateT.run_bind, StateT.run_set, pure_bind, StateT.run_pure,
      map_pure]
    rw [filter_map_fst]
    have hs := partialSign_nested_eq_flat C (MuSig2EUF.aggCoefOf es.hagg) primed.ctx primed.L
      primed.sess.b primed.sess.e primed.sess.R es.sk1 primed.k₁ primed.k₂
    simp only [convPrimed, List.range_one, List.map_cons, List.map_nil, honestKeyAt,
      List.length_singleton, ↓reduceIte, List.getElem?_cons_zero, Option.getD_some,
      List.prod_cons, List.prod_nil, mul_one, zero_add]
    exact congrArg (fun s => pure (some s, _)) hs

theorem oracleSign_sim (sid : ℕ) :
    SimRel (oracleSign (X := X) (M := M) C sid) (MuSig2EUF.oracleSign C sid) := by
  intro es
  unfold oracleSign MuSig2EUF.oracleSign
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only [convState]
  by_cases h : sid ∈ es.usedSids
  · simp [h]
  · simp [h, StateT.run_bind, StateT.run_set, StateT.run_monadLift, monadLift_self,
      convState]

omit [Fact n.Prime] [DecidableEq E] in
theorem decodePubs_R_eq (numKeys honestIdx : ℕ) (L : List E) (h h' : PubSigner E)
    (hR₁ : h.R₁ = h'.R₁) (hR₂ : h.R₂ = h'.R₂) (gs : List (AGM.GroupElem n E)) :
    ((MuSig2EUF.decodeSignPrimePubs numKeys honestIdx L h gs).map (·.R₁) =
        (MuSig2EUF.decodeSignPrimePubs numKeys honestIdx L h' gs).map (·.R₁)) ∧
      ((MuSig2EUF.decodeSignPrimePubs numKeys honestIdx L h gs).map (·.R₂) =
        (MuSig2EUF.decodeSignPrimePubs numKeys honestIdx L h' gs).map (·.R₂)) := by
  unfold MuSig2EUF.decodeSignPrimePubs
  refine ⟨?_, ?_⟩ <;>
  · simp only [List.map_map]
    refine List.map_congr_left fun k _ => ?_
    by_cases hk : k = honestIdx <;> simp [hk, hR₁, hR₂]

omit [Fact n.Prime] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
theorem levelKeysOf_signPrimeGroups (hr : E × E) (numKeys honestIdx : ℕ)
    (gs : List (AGM.GroupElem n E)) :
    (List.range 1).map (levelKeysOf [numKeys] (signPrimeGroups hr numKeys honestIdx gs)) =
      [(List.range numKeys).map fun k => ((gs[k]?).getD 0).val] := by
  simp only [List.range_one, List.map_cons, List.map_nil, levelKeysOf, levelOffset,
    signPrimeGroups, List.getElem?_cons_zero, Option.getD_some, List.take_zero, List.map_nil,
    List.sum_nil, zero_add]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  have hk' : k < numKeys := List.mem_range.mp hk
  rw [show 2 + k = k + 1 + 1 by omega]
  simp [hk']
  rfl

omit [Fact n.Prime] [DecidableEq E] [DecidableEq X] [DecidableEq M] in
theorem levelOutOf_signPrimeGroups (hr : E × E) (numKeys honestIdx : ℕ)
    (gs : List (AGM.GroupElem n E)) :
    (List.range 1).map (levelOutOf [numKeys] (signPrimeGroups hr numKeys honestIdx gs)) =
      [⟨((MuSig2EUF.decodeSignPrimePubs numKeys honestIdx
            ((List.range numKeys).map fun k => ((gs[k]?).getD 0).val)
            (⟨0, hr.1, hr.2⟩ : PubSigner E) gs).map (·.R₁)).sum,
        ((MuSig2EUF.decodeSignPrimePubs numKeys honestIdx
            ((List.range numKeys).map fun k => ((gs[k]?).getD 0).val)
            (⟨0, hr.1, hr.2⟩ : PubSigner E) gs).map (·.R₂)).sum⟩] := by
  simp [levelOutOf, levelOffset, signPrimeGroups]

omit [Fact n.Prime] [DecidableEq X] [DecidableEq M] in
theorem signPrimeShapeOK_single (pk1 : E) (k h : ℕ) (L : List E) :
    signPrimeShapeOK (n := n) pk1 [k] [h] [L] =
      (decide (k < n) && decide (h < k) && decide (L[h]? = some pk1)) := by
  rw [Bool.eq_iff_iff]
  simp [signPrimeShapeOK, and_assoc]
  intro _ _
  exact decide_eq_true_iff

theorem oracleSign'_sim (sid : ℕ) (m : M) (numKeys honestIdx : ℕ)
    (gs : List (AGM.GroupElem n E)) (es : MuSig2EUF.EufState n E X M) :
    (oracleSign' C sid m [numKeys] [honestIdx]
        (signPrimeGroups (honestNonceOf (tsOf C es) sid) numKeys honestIdx gs)).run
        (convState es) =
      (fun r => (r.1, convState r.2)) <$>
        (MuSig2EUF.oracleSign' C sid m numKeys honestIdx gs).run es := by
  unfold oracleSign' MuSig2EUF.oracleSign'
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  dsimp only [convState]
  cases hS : es.S.find? (fun p => decide (p.1 = sid)) with
  | none => simp
  | some r =>
    rcases r with ⟨_, openS⟩
    have hts : honestNonceOf (tsOf C es) sid = (C.mulG openS.k₁, C.mulG openS.k₂) := by
      simp [honestNonceOf, tsOf, find_map_fst, hS]
    simp only [hts]
    have e1 := (decodePubs_R_eq numKeys honestIdx
      ((List.range numKeys).map fun k => ((gs[k]?).getD 0).val)
      (⟨0, C.mulG openS.k₁, C.mulG openS.k₂⟩ : PubSigner E)
      (⟨C.mulG es.sk1, C.mulG openS.k₁, C.mulG openS.k₂⟩ : PubSigner E) rfl rfl gs).1
    have e2 := (decodePubs_R_eq numKeys honestIdx
      ((List.range numKeys).map fun k => ((gs[k]?).getD 0).val)
      (⟨0, C.mulG openS.k₁, C.mulG openS.k₂⟩ : PubSigner E)
      (⟨C.mulG es.sk1, C.mulG openS.k₁, C.mulG openS.k₂⟩ : PubSigner E) rfl rfl gs).2
    simp only [List.length_singleton, levelKeysOf_signPrimeGroups, levelOutOf_signPrimeGroups,
      signPrimeShapeOK_single, signPrimeChainOK_single, e1, e2]
    generalize hL : (List.map (fun k => (gs[k]?.getD 0).val) (List.range numKeys)) = L
    by_cases hc : (decide (numKeys < n) && decide (honestIdx < numKeys) &&
        decide (L[honestIdx]? = some (C.mulG es.sk1))) = true
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mapM_cons,
        List.mapM_nil, bind_pure_comp, List.range_zero, List.zipWith_cons_cons,
        List.zipWith_nil_right, List.mem_singleton, forall_eq, Bool.and_true,
        List.getElem?_cons_zero, Option.getD_some, map_pure, pure_bind, bind_assoc,
        List.map_cons, List.map_nil, bind_pure_comp, bind_map_left]
      refine SimRel.bind (SimRel.mapM (fun P' => queryHagg_sim (L, P')) L)
        (fun coefs => ?_) es
      by_cases hq : aggPoint L coefs = 0
      · have hq' : (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L coefs).sum = 0 := hq
        simp [aggPoint, hq']
        exact SimRel.pure _
      · have hq' : ¬ (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L coefs).sum = 0 := hq
        rw [if_neg (by simp [hq]), if_neg hq']
        simp only [Nat.sub_self, List.range_zero, List.mapM_nil, pure_bind, List.prod_nil,
          mul_one, aggNonce, add_zero]
        refine SimRel.bind (queryHnon_sim _) (fun b₀ => SimRel.bind (queryHsig_sim _)
          (fun c => ?_))
        intro es'
        simp [StateT.run_bind, StateT.run_get, StateT.run_map, StateT.run_set, convState,
          convPrimed, aggPoint]
    · simp only [Bool.not_eq_true] at hc
      simp [hc]

theorem oracleHagg_run (L : List E) (P : E) (es : MuSig2EUF.EufState n E X M) :
    (oracleHagg (n := n) (X := X) (M := M) L P).run (convState es) =
      (fun r => (r.1, convState r.2)) <$> (MuSig2EUF.oracleHagg L P).run es :=
  oracleHagg_sim L P es

theorem oracleHnon_run (R₁ R₂ Q : E) (m : M) (es : MuSig2EUF.EufState n E X M) :
    (oracleHnon C R₁ R₂ Q m).run (convState es) =
      (fun r => (r.1, convState r.2)) <$> (MuSig2EUF.oracleHnon C R₁ R₂ Q m).run es :=
  oracleHnon_sim C R₁ R₂ Q m es

theorem oracleHsig_run (R Q : E) (m : M) (es : MuSig2EUF.EufState n E X M) :
    (oracleHsig C R Q m).run (convState es) =
      (fun r => (r.1, convState r.2)) <$> (MuSig2EUF.oracleHsig C R Q m).run es :=
  oracleHsig_sim C R Q m es

theorem oracleSign''_run (sid : ℕ) (es : MuSig2EUF.EufState n E X M) :
    (oracleSign'' C sid).run (convState es) =
      (fun r => (r.1, convState r.2)) <$> (MuSig2EUF.oracleSign'' C sid).run es :=
  oracleSign''_sim C sid es

theorem oracleSign_run (sid : ℕ) (es : MuSig2EUF.EufState n E X M) :
    (oracleSign C sid).run (convState es) =
      (fun r => (r.1, convState r.2)) <$> (MuSig2EUF.oracleSign C sid).run es :=
  oracleSign_sim C sid es

theorem mapPure {α β : Type} (f : α → β) (a : α) :
    (f <$> (pure a : ProbComp α)) = pure (f a) := by simp

theorem flatSign_run (sid : ℕ) (es : MuSig2EUF.EufState n E X M) :
    (MuSig2EUF.oracleSign C sid).run es =
      if sid ∈ es.usedSids then pure (⟨false, fun _ => []⟩, es) else
        (do
          let k₁ ← ($ᵗ (ZMod n) : ProbComp (ZMod n))
          let k₂ ← ($ᵗ (ZMod n) : ProbComp (ZMod n))
          pure (⟨true, fun _ => [⟨C.mulG k₁⟩, ⟨C.mulG k₂⟩]⟩,
            { es with S := (sid, ⟨k₁, k₂⟩) :: es.S, usedSids := sid :: es.usedSids })) := by
  unfold MuSig2EUF.oracleSign
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  by_cases h : sid ∈ es.usedSids
  · simp [h]
  · simp [h, StateT.run_bind, StateT.run_set, StateT.run_monadLift, monadLift_self]

theorem map_congr_supp {α β : Type} (x : ProbComp α) :
    ∀ (f g : α → β), (∀ a ∈ support x, f a = g a) → f <$> x = g <$> x := by
  induction x using OracleComp.inductionOn with
  | pure a =>
    intro f g h
    simp [h a (by simp)]
  | query_bind t oa ih =>
    intro f g h
    simp only [map_bind]
    refine congrArg (bind (m := ProbComp) _) (funext fun u => ih u f g fun a ha => h a ?_)
    simp only [mem_support_bind_iff]
    exact ⟨u, by simp, ha⟩

/-- A stateful program that never changes the open-session table `S`. -/
def PresS {α : Type} (m : StateT (MuSig2EUF.EufState n E X M) ProbComp α) : Prop :=
  ∀ es, ∀ r ∈ support (m.run es), r.2.S = es.S

theorem presS_queryHagg (dom : MuSig2EUF.HaggDom E) :
    PresS (MuSig2EUF.queryHagg (n := n) (X := X) (M := M) dom) := by
  intro es r hr
  unfold MuSig2EUF.queryHagg at hr
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hr
  cases hf : es.hagg.find? (fun p => decide (p.1 = dom)) with
  | some pr =>
    rw [hf] at hr
    simp at hr
    subst hr
    rfl
  | none =>
    rw [hf] at hr
    simp [StateT.run_bind, StateT.run_set, StateT.run_monadLift, monadLift_self] at hr
    obtain ⟨_, rfl⟩ := hr
    rfl

theorem presS_queryHnon (dom : MuSig2EUF.HnonDom E X M) :
    PresS (MuSig2EUF.queryHnon (n := n) dom) := by
  intro es r hr
  unfold MuSig2EUF.queryHnon at hr
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hr
  cases hf : es.hnon.find? (fun p => decide (p.1 = dom)) with
  | some pr =>
    rw [hf] at hr
    simp at hr
    subst hr
    rfl
  | none =>
    rw [hf] at hr
    simp [StateT.run_bind, StateT.run_set, StateT.run_monadLift, monadLift_self] at hr
    obtain ⟨_, rfl⟩ := hr
    rfl

theorem presS_queryHsig (dom : MuSig2EUF.HsigDom X M) :
    PresS (MuSig2EUF.queryHsig (n := n) (E := E) dom) := by
  intro es r hr
  unfold MuSig2EUF.queryHsig at hr
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hr
  cases hf : es.hsig.find? (fun p => decide (p.1 = dom)) with
  | some pr =>
    rw [hf] at hr
    simp at hr
    subst hr
    rfl
  | none =>
    rw [hf] at hr
    simp [StateT.run_bind, StateT.run_set, StateT.run_monadLift, monadLift_self] at hr
    obtain ⟨_, rfl⟩ := hr
    rfl

theorem presS_pure {α : Type} (a : α) :
    PresS (pure a : StateT (MuSig2EUF.EufState n E X M) ProbComp α) := by
  intro es r hr
  simp at hr
  subst hr
  rfl

theorem presS_bind {α β : Type} {m : StateT (MuSig2EUF.EufState n E X M) ProbComp α}
    {f : α → StateT (MuSig2EUF.EufState n E X M) ProbComp β}
    (hm : PresS m) (hf : ∀ a, PresS (f a)) : PresS (m >>= f) := by
  intro es r hr
  rw [StateT.run_bind, mem_support_bind_iff] at hr
  obtain ⟨⟨a, s⟩, h1, h2⟩ := hr
  exact (hf a s r h2).trans (hm es _ h1)

theorem presS_mapM {α β : Type}
    (f : α → StateT (MuSig2EUF.EufState n E X M) ProbComp β) (hf : ∀ a, PresS (f a)) :
    ∀ l : List α, PresS (l.mapM f)
  | [] => by
    simp only [List.mapM_nil]
    exact presS_pure _
  | a :: l => by
    simp only [List.mapM_cons]
    exact presS_bind (hf a) fun b => presS_bind (presS_mapM f hf l) fun _ => presS_pure _

theorem presS_oracleHagg (L : List E) (P : E) :
    PresS (MuSig2EUF.oracleHagg (n := n) (X := X) (M := M) L P) := by
  unfold MuSig2EUF.oracleHagg
  split_ifs
  · exact presS_bind (presS_mapM _ (fun _ => presS_queryHagg _) _) fun _ => presS_queryHagg _
  · exact presS_queryHagg _

theorem presS_oracleHnon (R₁ R₂ Q : E) (m : M) :
    PresS (MuSig2EUF.oracleHnon C R₁ R₂ Q m) := by
  unfold MuSig2EUF.oracleHnon
  split_ifs
  · exact presS_pure _
  · exact presS_queryHnon _

theorem presS_oracleHsig (R Q : E) (m : M) :
    PresS (MuSig2EUF.oracleHsig C R Q m) := by
  unfold MuSig2EUF.oracleHsig
  split_ifs
  · exact presS_pure _
  · exact presS_queryHsig _

theorem presS_oracleSign'' (sid : ℕ) :
    PresS (MuSig2EUF.oracleSign'' (X := X) (M := M) C sid) := by
  intro es r hr
  unfold MuSig2EUF.oracleSign'' at hr
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hr
  cases hf : es.S'.find? (fun p => decide (p.1 = sid)) with
  | none =>
    rw [hf] at hr
    simp at hr
    subst hr
    rfl
  | some pr =>
    rw [hf] at hr
    simp at hr
    subst hr
    rfl

theorem oracleSign'_S (sid : ℕ) (m : M) (numKeys honestIdx : ℕ)
    (gs : List (AGM.GroupElem n E)) (es : MuSig2EUF.EufState n E X M) :
    ∀ r ∈ support ((MuSig2EUF.oracleSign' C sid m numKeys honestIdx gs).run es),
      r.2.S = if r.1.isSome then es.S.filter (fun p => p.1 ≠ sid) else es.S := by
  intro r hr
  unfold MuSig2EUF.oracleSign' at hr
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hr
  cases hf : es.S.find? (fun p => decide (p.1 = sid)) with
  | none =>
    rw [hf] at hr
    simp at hr
    subst hr
    simp
  | some pr =>
    rw [hf] at hr
    simp only at hr
    by_cases hc : (!(decide (numKeys < n) && decide (honestIdx < numKeys) &&
        decide ((((List.range numKeys).map fun k => ((gs[k]?).getD 0).val)[honestIdx]?) =
          some (C.mulG es.sk1)))) = true
    · rw [if_pos hc] at hr
      simp at hr
      subst hr
      simp
    · rw [if_neg hc] at hr
      rw [StateT.run_bind, mem_support_bind_iff] at hr
      obtain ⟨⟨coefs, s1⟩, h1, hr⟩ := hr
      have e1 : s1.S = es.S := presS_mapM _ (fun _ => presS_queryHagg _) _ es _ h1
      by_cases hq : (List.zipWith (fun P a => a.val • P)
          (List.map (fun k => (gs[k]?.getD 0).val) (List.range numKeys)) coefs).sum = 0
      · rw [if_pos hq] at hr
        simp at hr
        subst hr
        simp [e1]
      · rw [if_neg hq] at hr
        rw [StateT.run_bind, mem_support_bind_iff] at hr
        obtain ⟨⟨b, s2⟩, h2, hr⟩ := hr
        have e2 : s2.S = s1.S := presS_queryHnon _ s1 _ h2
        rw [StateT.run_bind, mem_support_bind_iff] at hr
        obtain ⟨⟨e, s3⟩, h3, hr⟩ := hr
        have e3 : s3.S = s2.S := presS_queryHsig _ s2 _ h3
        simp at hr
        subst hr
        simp [e3, e2, e1]

theorem tsOf_congr {es es' : MuSig2EUF.EufState n E X M} (h : es'.S = es.S) :
    tsOf C es' = tsOf C es := by
  simp [tsOf, h]

theorem tsOf_filter {es es' : MuSig2EUF.EufState n E X M} (sid : ℕ)
    (h : es'.S = es.S.filter (fun p => p.1 ≠ sid)) :
    tsOf C es' = (tsOf C es).filter (fun p => p.1 ≠ sid) := by
  simp only [tsOf, h]
  exact (filter_map_fst es.S (fun o => (C.mulG o.k₁, C.mulG o.k₂)) sid).symm

theorem finish_last (pk1 : E) (L : List E) (R : E) (m : M) (s : ZMod n) :
    SimRel
      (do
        let st ← (get : StateT (NState n E X M) ProbComp (NState n E X M))
        pure (nestedWinBool C (challengeFinal st) (aggCoefFinal st) pk1 st.Q ⟨[L], R, m, s⟩))
      (do
        let st ← (get : StateT (MuSig2EUF.EufState n E X M) ProbComp (MuSig2EUF.EufState n E X M))
        pure (MuSig2EUF.eufWinBool C (MuSig2EUF.challengeFinal st) (MuSig2EUF.aggCoefFinal st)
          pk1 st.Q ⟨L, R, m, s⟩)) := by
  intro es
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_pure, map_pure]
  have := nestedWinBool_single C (MuSig2EUF.challengeFinal es) (MuSig2EUF.aggCoefFinal es)
    pk1 es.Q L R m s
  simp only [convState]
  exact congrArg (fun b => pure (b, convState es) : Bool → ProbComp (Bool × NState n E X M))
    this |>.symm.symm ▸ rfl

theorem finish_sim (pk1 : E) (L : List E) (R : E) (m : M) (s : ZMod n) :
    SimRel (finishNested (X := X) C pk1 ⟨[L], R, m, s⟩)
      (MuSig2EUF.finishEuf C pk1 ⟨L, R, m, s⟩) := by
  unfold finishNested MuSig2EUF.finishEuf
  by_cases hL : L.length < n
  · by_cases hR : R = 0
    · simp [hL, hR]
      exact SimRel.pure _
    · simp only [List.length_singleton, Nat.zero_lt_one, decide_true, List.mem_singleton,
        forall_eq, hL, decide_true, hR, decide_false, ne_eq, not_false_eq_true, decide_not,
        Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      have hm : ∀ {γ : Type} (g : List E → StateT (NState n E X M) ProbComp γ),
          List.mapM g [L] = (do let c ← g L; pure [c]) := by
        intro γ g
        simp
      rw [hm, bind_assoc]
      refine SimRel.bind (SimRel.mapM (fun P' => queryHagg_sim (L, P')) L) fun coefs => ?_
      simp only [pure_bind, List.zipWith_cons_cons, List.zipWith_nil_right, List.mem_singleton,
        forall_eq, List.getElem?_cons_zero, Option.getD_some]
      by_cases hq : (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) L coefs).sum = 0
      · have hq' : aggPoint L coefs = 0 := hq
        simp [hq, hq']
        exact SimRel.pure _
      · have hq' : ¬ aggPoint L coefs = 0 := hq
        simp only [hq, hq', decide_false, Bool.not_false, ↓reduceIte, decide_true,
          Bool.not_true, Bool.false_eq_true]
        refine SimRel.bind (queryHsig_sim _) fun _ => ?_
        exact finish_last C pk1 L R m s
  · simp [hL]
    exact SimRel.pure _

/-- One request: nested handler under the translator equals the flat handler. -/
theorem step_eq (msg : Message (MuSig2EUF.Request M) (AGM.Group n E))
    (es : MuSig2EUF.EufState n E X M) :
    (simulateQ (nestedHandler C) ((transHandler (n := n) (E := E) (M := M) msg).run
        (tsOf C es))).run (convState es) =
      (fun r => ((r.1, tsOf C r.2), convState r.2)) <$>
        (MuSig2EUF.eufHandler C msg).run es := by
  rcases msg with ⟨req, groups⟩
  cases req with
  | random k =>
    simp only [transHandler]
    refine (sim_nqU C (.random k) groups _ _ _).trans ?_
    simp [nestedHandler, MuSig2EUF.eufHandler, MuSig2EUF.plainReply]
    rfl
  | sign sid =>
    simp only [transHandler]
    refine (sim_nqU C (.sign sid) groups _ _ _).trans ?_
    simp only [nestedHandler, MuSig2EUF.eufHandler]
    refine (congrArg (Functor.map _) (oracleSign_run C sid es)).trans ?_
    refine (Functor.map_map _ _ _).trans ?_
    simp only [flatSign_run]
    erw [flatSign_run]
    by_cases hused : sid ∈ es.usedSids
    · simp only [hused, if_true]
      exact (mapPure _ _).symm
    · simp only [hused, if_false]
      refine Eq.trans (map_bind (m := ProbComp) _ _ _)
        (Eq.trans ?_ (map_bind (m := ProbComp) _ _ _).symm)
      refine congrArg (bind (m := ProbComp) _) (funext fun a => ?_)
      refine Eq.trans (map_bind (m := ProbComp) _ _ _)
        (Eq.trans ?_ (map_bind (m := ProbComp) _ _ _).symm)
      refine congrArg (bind (m := ProbComp) _) (funext fun b => ?_)
      exact (mapPure _ _).trans (mapPure _ _).symm
  | hagg arity =>
    simp only [transHandler]
    refine (sim_nqU C (.hagg arity) groups _ _ _).trans ?_
    simp [nestedHandler, MuSig2EUF.eufHandler, MuSig2EUF.plainReply, oracleHagg_run, StateT.run_map]
    refine map_congr_supp _ _ _ fun a ha => ?_
    rw [tsOf_congr C (presS_oracleHagg _ _ es a ha)]
    rfl
  | hnon m =>
    simp only [transHandler]
    refine (sim_nqU C (.hnon m) groups _ _ _).trans ?_
    simp [nestedHandler, MuSig2EUF.eufHandler, MuSig2EUF.plainReply, oracleHnon_run, StateT.run_map]
    refine map_congr_supp _ _ _ fun a ha => ?_
    rw [tsOf_congr C (presS_oracleHnon C _ _ _ _ es a ha)]
    rfl
  | hsig m =>
    simp only [transHandler]
    refine (sim_nqU C (.hsig m) groups _ _ _).trans ?_
    simp [nestedHandler, MuSig2EUF.eufHandler, MuSig2EUF.plainReply, oracleHsig_run, StateT.run_map]
    refine map_congr_supp _ _ _ fun a ha => ?_
    rw [tsOf_congr C (presS_oracleHsig C _ _ _ es a ha)]
    rfl
  | sign'' sid =>
    simp only [transHandler]
    refine (sim_nqU C (.sign'' sid) groups _ _ _).trans ?_
    simp [nestedHandler, MuSig2EUF.eufHandler, MuSig2EUF.plainReply, oracleSign''_run, StateT.run_map]
    refine map_congr_supp _ _ _ fun a ha => ?_
    rw [tsOf_congr C (presS_oracleSign'' C _ es a ha)]
    rfl
  | sign' sid m numKeys honestIdx =>
    simp only [transHandler]
    refine (sim_nqU C _ _ _ _ _).trans ?_
    simp [nestedHandler, MuSig2EUF.eufHandler, MuSig2EUF.plainReply, oracleSign'_sim]
    refine map_congr_supp _ _ _ fun a ha => ?_
    have hS := oracleSign'_S C sid m numKeys honestIdx (groups ()) es a ha
    by_cases hs : a.1.isSome = true
    · rw [if_pos hs] at hS
      rw [tsOf_filter C sid hS]
      simp [hs]
      rfl
    · rw [if_neg hs] at hS
      rw [tsOf_congr C hS]
      simp [hs]
      rfl

/-- Lockstep simulation. -/
theorem sim_eq {α : Type}
    (oa : OracleComp (FSpec n E M) α) :
    ∀ es : MuSig2EUF.EufState n E X M,
      (simulateQ (nestedHandler C) ((simulateQ (transHandler (n := n) (E := E) (M := M)) oa).run
          (tsOf C es))).run (convState es) =
        (fun r => ((r.1, tsOf C r.2), convState r.2)) <$>
          (simulateQ (MuSig2EUF.eufHandler C) oa).run es := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro es
    simp
  | query_bind msg next ih =>
    intro es
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [step_eq C msg es, bind_map_left, map_bind]
    congr 1
    funext r
    exact ih r.1 r.2

/-- Nested final message from a flat one: a one-level tree whose level is the flat key list. -/
def collapseOut (out : Message (M × ZMod n) (AGM.Group n E)) :
    Message (M × ZMod n × List ℕ) (AGM.Group n E) :=
  ⟨(out.data.1, out.data.2, [(out.groups ()).length - 1]), out.groups⟩

/-- The nested adversary obtained from a flat one by running it under the translator. -/
noncomputable def collapseAdv (adv : MuSig2EUF.EufAdversary n E M) : NestedAdversary n E M where
  main input :=
    (fun p => collapseOut p.1) <$>
      (simulateQ (transHandler (n := n) (E := E) (M := M)) (adv.main input)).run []

theorem drop_one_eq (gs : List (AGM.GroupElem n E)) :
    (gs.drop 1).map AGM.GroupElem.val =
      (List.range (gs.length - 1)).map fun k => ((gs[1 + k]?).getD ⟨0⟩ : AGM.GroupElem n E).val := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.length_map, List.length_drop] at h1
    simp only [List.getElem_map, List.getElem_drop, List.getElem_range]
    have h3 : gs[1 + i]? = some gs[1 + i] := List.getElem?_eq_getElem (by omega)
    rw [h3]
    rfl

theorem decodeForge_collapse (out : Message (M × ZMod n) (AGM.Group n E)) :
    decodeForge (collapseOut out) =
      ⟨[(MuSig2EUF.decodeForge out).L], (MuSig2EUF.decodeForge out).R,
        (MuSig2EUF.decodeForge out).m, (MuSig2EUF.decodeForge out).s⟩ := by
  simp only [decodeForge, collapseOut, MuSig2EUF.decodeForge]
  rw [NForge.mk.injEq]
  refine ⟨?_, rfl, rfl, rfl⟩
  simp [← drop_one_eq]

theorem finish_sim' (pk1 : E) (f : MuSig2EUF.EufForge n E M) :
    SimRel (finishNested (X := X) C pk1 ⟨[f.L], f.R, f.m, f.s⟩) (MuSig2EUF.finishEuf C pk1 f) := by
  cases f
  exact finish_sim C _ _ _ _ _

theorem collapse_run (adv : MuSig2EUF.EufAdversary n E M) (pk1 : E) (sk1 : ZMod n)
    (input : Message Unit (AGM.Group n E)) :
    (do
      let out ← simulateQ (nestedHandler C) ((collapseAdv adv).main input)
      finishNested C pk1 (decodeForge out)).run (NState.init (E := E) (X := X) (M := M) sk1) =
    (fun r => (r.1, convState r.2)) <$>
      (do
        let out ← simulateQ (MuSig2EUF.eufHandler C) (adv.main input)
        MuSig2EUF.finishEuf C pk1 (MuSig2EUF.decodeForge out)).run
          (MuSig2EUF.EufState.init (E := E) (X := X) (M := M) sk1) := by
  have hinit : convState (MuSig2EUF.EufState.init (E := E) (X := X) (M := M) sk1) =
      NState.init sk1 := rfl
  have hts : tsOf C (MuSig2EUF.EufState.init (E := E) (X := X) (M := M) sk1) = [] := rfl
  have hsim := sim_eq C (adv.main input) (MuSig2EUF.EufState.init (E := E) (X := X) (M := M) sk1)
  rw [hinit, hts] at hsim
  simp only [collapseAdv, simulateQ_map, StateT.run_bind, StateT.run_map, bind_map_left,
    map_bind]
  rw [hsim, bind_map_left]
  refine congrArg (bind (m := ProbComp) _) (funext fun a => ?_)
  rw [decodeForge_collapse]
  exact finish_sim' C pk1 _ a.2

theorem collapse_experiment (adv : MuSig2EUF.EufAdversary n E M) :
    nestedCmaExperiment C (collapseAdv adv) = MuSig2EUF.eufCmaExperiment C adv := by
  unfold nestedCmaExperiment MuSig2EUF.eufCmaExperiment
  refine congrArg (bind (m := ProbComp) _) (funext fun sk1 => ?_)
  dsimp only
  rw [collapse_run C adv (C.mulG sk1) sk1 (AGM.initial C.G (C.mulG sk1))]
  simp

/-- Depth-one collapse: the nested EUF-CMA advantage of the translated adversary equals the
flat EUF-CMA advantage. -/
theorem nestedAdvantage_collapse (adv : MuSig2EUF.EufAdversary n E M) :
    nestedAdvantage C (collapseAdv adv) = MuSig2EUF.eufAdvantage C adv := by
  unfold nestedAdvantage MuSig2EUF.eufAdvantage
  rw [collapse_experiment]

end Collapse

end Taproot.NestedEUF
