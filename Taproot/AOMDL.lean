import Taproot.Curve
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.SimSemantics.SimulateQ
import VCVio.OracleComp.Coercions.SubSpec

/-!
# Algebraic one-more discrete log (AOMDL)

Batch and interactive forms of the AOMDL game from MuSig2 (eprint 2020/1261,
Fig. 1 / Def. 1).

* **Batch form** (`aomdlBatchExperiment`): samples `c` challenge scalars up
  front and gives `[X₁, …, X_c]` to the adversary, which returns a list of
  algebraic representations and a discrete-log guess vector.
* **Interactive form** (`aomdlInteractiveExperiment`): seals the challenger
  state behind `AomdlSpec` (`Ch` and `DLog` oracle queries) interpreted via
  `simulateQ`. The adversary runs in `OracleComp (unifSpec + AomdlSpec n E)`
  and has zero direct access to `InteractiveState`.
-/

open OracleSpec OracleComp

namespace Taproot.AOMDL

open Curve

/-- Algebraic representation of a group element relative to challenges `X₁…X_c`:

`Y = α₀·G + Σᵢ βᵢ·Xᵢ`. -/
structure AlgRep (F : Type*) where
  alpha0 : F
  betas : List F
  deriving DecidableEq, Repr

namespace AlgRep

section Ops

variable {n : ℕ}

/-- Coefficient at challenge index `i` (`0` out of bounds). -/
def coeff (r : AlgRep (ZMod n)) (i : ℕ) : ZMod n :=
  (r.betas[i]?).getD 0

/-- Representation of `0 · G` over `len` challenges. -/
def zero (len : ℕ) : AlgRep (ZMod n) :=
  ⟨0, List.replicate len 0⟩

/-- Representation of `1 · G` over `len` challenges. -/
def gen (len : ℕ) : AlgRep (ZMod n) :=
  ⟨1, List.replicate len 0⟩

/-- Representation of the `idx`-th challenge `X_idx` over `len` challenges. -/
def unit (len idx : ℕ) : AlgRep (ZMod n) :=
  ⟨0, (List.range len).map fun i => if i = idx then 1 else 0⟩

/-- Pointwise sum of two representations of equal width. -/
def add (r₁ r₂ : AlgRep (ZMod n)) : AlgRep (ZMod n) :=
  ⟨r₁.alpha0 + r₂.alpha0, List.zipWith (· + ·) r₁.betas r₂.betas⟩

/-- Negation of a representation. -/
def neg (r : AlgRep (ZMod n)) : AlgRep (ZMod n) :=
  ⟨-r.alpha0, r.betas.map (- ·)⟩

/-- Difference of two representations. -/
def sub (r₁ r₂ : AlgRep (ZMod n)) : AlgRep (ZMod n) :=
  r₁.add r₂.neg

/-- Scalar multiple `c · r`. -/
def smul (c : ZMod n) (r : AlgRep (ZMod n)) : AlgRep (ZMod n) :=
  ⟨c * r.alpha0, r.betas.map (c * ·)⟩

/-- Discrete log implied by the representation: `α₀ + Σ βᵢ xᵢ`. -/
def dlog (r : AlgRep (ZMod n)) (xs : List (ZMod n)) : ZMod n :=
  r.alpha0 + (List.zipWith (· * ·) r.betas xs).sum

@[simp] theorem betas_length_zero (len : ℕ) : (zero (n := n) len).betas.length = len := by
  simp [zero]

@[simp] theorem betas_length_gen (len : ℕ) : (gen (n := n) len).betas.length = len := by
  simp [gen]

@[simp] theorem betas_length_unit (len idx : ℕ) :
    (unit (n := n) len idx).betas.length = len := by
  simp [unit]

@[simp] theorem betas_length_neg (r : AlgRep (ZMod n)) :
    r.neg.betas.length = r.betas.length := by
  simp [neg]

@[simp] theorem betas_length_smul (c : ZMod n) (r : AlgRep (ZMod n)) :
    (r.smul c).betas.length = r.betas.length := by
  simp [smul]

@[simp] theorem betas_length_add (r₁ r₂ : AlgRep (ZMod n)) :
    (r₁.add r₂).betas.length = min r₁.betas.length r₂.betas.length := by
  simp [add]

@[simp] theorem betas_length_sub (r₁ r₂ : AlgRep (ZMod n)) :
    (r₁.sub r₂).betas.length = min r₁.betas.length r₂.betas.length := by
  simp [sub]

private theorem zipWith_replicate_zero_mul (len : ℕ) (xs : List (ZMod n)) :
    (List.zipWith (· * ·) (List.replicate len (0 : ZMod n)) xs).sum = 0 := by
  induction len generalizing xs with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil => simp
    | cons x xs => simp [List.replicate_succ, ih]

@[simp] theorem dlog_zero (len : ℕ) (xs : List (ZMod n)) :
    (zero (n := n) len).dlog xs = 0 := by
  simp [dlog, zero, zipWith_replicate_zero_mul]

@[simp] theorem dlog_gen (len : ℕ) (xs : List (ZMod n)) :
    (gen (n := n) len).dlog xs = 1 := by
  simp [dlog, gen, zipWith_replicate_zero_mul]

private theorem zipWith_smul_mul (c : ZMod n) (bs xs : List (ZMod n)) :
    (List.zipWith (· * ·) (bs.map (c * ·)) xs).sum =
      c * (List.zipWith (· * ·) bs xs).sum := by
  induction bs generalizing xs with
  | nil => simp
  | cons b bs ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih]
      ring

@[simp] theorem dlog_smul (c : ZMod n) (r : AlgRep (ZMod n)) (xs : List (ZMod n)) :
    (r.smul c).dlog xs = c * r.dlog xs := by
  simp only [dlog, smul, zipWith_smul_mul]
  ring

@[simp] theorem dlog_neg (r : AlgRep (ZMod n)) (xs : List (ZMod n)) :
    r.neg.dlog xs = -r.dlog xs := by
  have h : r.neg = r.smul (-1) := by
    cases r
    simp [neg, smul]
  rw [h, dlog_smul]
  ring

private theorem zipWith_add_mul (bs₁ bs₂ xs : List (ZMod n))
    (h : bs₁.length = bs₂.length) :
    (List.zipWith (· * ·) (List.zipWith (· + ·) bs₁ bs₂) xs).sum =
      (List.zipWith (· * ·) bs₁ xs).sum + (List.zipWith (· * ·) bs₂ xs).sum := by
  induction bs₁ generalizing bs₂ xs with
  | nil =>
    cases bs₂ with
    | nil => simp
    | cons _ _ => simp at h
  | cons b₁ bs₁ ih =>
    cases bs₂ with
    | nil => simp at h
    | cons b₂ bs₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      cases xs with
      | nil => simp
      | cons x xs =>
        simp only [List.zipWith_cons_cons, List.sum_cons, ih bs₂ xs h]
        ring

theorem dlog_add {r₁ r₂ : AlgRep (ZMod n)} (xs : List (ZMod n))
    (h : r₁.betas.length = r₂.betas.length) :
    (r₁.add r₂).dlog xs = r₁.dlog xs + r₂.dlog xs := by
  simp only [dlog, add, zipWith_add_mul r₁.betas r₂.betas xs h]
  ring

theorem dlog_sub {r₁ r₂ : AlgRep (ZMod n)} (xs : List (ZMod n))
    (h : r₁.betas.length = r₂.betas.length) :
    (r₁.sub r₂).dlog xs = r₁.dlog xs - r₂.dlog xs := by
  unfold sub
  rw [dlog_add xs (by simp [h]), dlog_neg]
  ring

private theorem zipWith_range_ite_mul :
    ∀ (xs : List (ZMod n)) (off idx : ℕ),
      (List.zipWith (· * ·)
        ((List.range xs.length).map fun i => if off + i = idx then (1 : ZMod n) else 0)
        xs).sum =
      if off ≤ idx then (xs[idx - off]?).getD 0 else 0
  | [], _, _ => by simp
  | x :: xs, off, idx => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, Nat.add_zero,
      List.zipWith_cons_cons, List.sum_cons]
    have hmap :
        List.map (fun i => if off + i = idx then (1 : ZMod n) else 0)
          (List.map Nat.succ (List.range xs.length)) =
        List.map (fun i => if (off + 1) + i = idx then (1 : ZMod n) else 0)
          (List.range xs.length) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp [Nat.add_right_comm, Nat.add_assoc]
    rw [hmap, zipWith_range_ite_mul xs (off + 1) idx]
    by_cases heq : off = idx
    · subst heq
      simp
    · have h1 : ¬(off = idx) := heq
      by_cases hle : off ≤ idx
      · have hlt : off + 1 ≤ idx := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hle heq)
        obtain ⟨k, hk⟩ : ∃ k, idx - off = k + 1 :=
          Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt (Nat.lt_of_le_of_ne hle heq))
        have hk' : idx - (off + 1) = k := by omega
        simp [h1, hle, hlt, hk, hk']
      · have hlt : ¬(off + 1 ≤ idx) := by omega
        simp [h1, hle, hlt]

theorem dlog_unit (xs : List (ZMod n)) (idx : ℕ) :
    (unit xs.length idx).dlog xs = (xs[idx]?).getD 0 := by
  unfold dlog unit
  have h := zipWith_range_ite_mul xs 0 idx
  simpa using h

end Ops

section CurveEval

variable {n : ℕ} [Fact n.Prime] {E X : Type} [AddCommGroup E] (C : Curve n E X)

/-- Evaluate `α₀·G + Σ βᵢ·Xᵢ`. -/
def eval (r : AlgRep (ZMod n)) (Xs : List E) : E :=
  C.mulG r.alpha0 +
    (List.zipWith (fun b X => b.val • X) r.betas Xs).sum

private theorem zipWith_smul_mulG (bs xs : List (ZMod n)) :
    List.zipWith (fun b X => b.val • X) bs (xs.map C.mulG) =
      (List.zipWith (· * ·) bs xs).map C.mulG := by
  induction bs generalizing xs with
  | nil => simp
  | cons b bs ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      simp [ih, C.val_smul_mulG]

/-- Evaluating a representation recovers `dlog · G` (zipWith truncates on
mismatch; callers that care about well-typedness check `betas.length`). -/
theorem eval_eq_mulG_dlog (r : AlgRep (ZMod n)) (xs : List (ZMod n)) :
    r.eval C (xs.map C.mulG) = C.mulG (r.dlog xs) := by
  simp only [eval, dlog, zipWith_smul_mulG]
  have hsum : ((List.zipWith (· * ·) r.betas xs).map C.mulG).sum =
      C.mulG (List.zipWith (· * ·) r.betas xs).sum :=
    (map_list_sum (f := C.mulG) (l := List.zipWith (· * ·) r.betas xs)).symm
  rw [hsum, ← map_add]

end CurveEval

end AlgRep

/-! ## Win predicate (no curve / sampling) -/

section WinPred

variable {n : ℕ}

/-- Win predicate: `q = reps.length < c`, every representation is well-typed
against the challenge count, and the guessed logs equal the challenge scalars. -/
def Wins (xs : List (ZMod n)) (reps : List (AlgRep (ZMod n))) (ys : List (ZMod n)) : Prop :=
  reps.length < xs.length ∧
    (∀ r ∈ reps, r.betas.length = xs.length) ∧
    ys = xs

/-- Zero challenges: `q < 0` is impossible. -/
theorem wins_zero_challenges {reps : List (AlgRep (ZMod n))} {ys : List (ZMod n)} :
    ¬ Wins ([] : List (ZMod n)) reps ys := by
  intro h
  exact Nat.not_lt_zero _ h.1

/-- Win requires strictly fewer algebraic queries than challenges (one-more). -/
theorem wins_needs_one_more {xs : List (ZMod n)} {reps : List (AlgRep (ZMod n))}
    {ys : List (ZMod n)} (h : Wins xs reps ys) : reps.length + 1 ≤ xs.length :=
  Nat.succ_le_of_lt h.1

/-- Correct guesses are exactly the challenge scalars. -/
theorem wins_guesses_eq {xs : List (ZMod n)} {reps : List (AlgRep (ZMod n))}
    {ys : List (ZMod n)} (h : Wins xs reps ys) : ys = xs :=
  h.2.2

/-- Executable win check for the batch and interactive experiments. -/
def winsBool (xs : List (ZMod n)) (reps : List (AlgRep (ZMod n))) (ys : List (ZMod n)) : Bool :=
  decide (reps.length < xs.length) &&
    reps.all (fun r => decide (r.betas.length = xs.length)) &&
    decide (ys = xs)

theorem winsBool_eq_true_iff (xs : List (ZMod n)) (reps : List (AlgRep (ZMod n)))
    (ys : List (ZMod n)) : winsBool xs reps ys = true ↔ Wins xs reps ys := by
  simp only [winsBool, Wins, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · intro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun r hr => h2 r hr, h3⟩
  · intro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, fun r hr => h2 r hr⟩, h3⟩

end WinPred

/-! ## Batch AOMDL experiment -/

section Experiments

variable {n : ℕ} [Fact n.Prime] {E X : Type} [AddCommGroup E] (C : Curve n E X)

instance : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩

/-- Batch AOMDL experiment (flattened Fig. 1). -/
noncomputable def aomdlBatchExperiment (c : ℕ)
    (adversary : List E → ProbComp (List (AlgRep (ZMod n)) × List (ZMod n))) :
    ProbComp Bool := do
  let xs ← (List.range c).mapM fun _ => ($ᵗ (ZMod n) : ProbComp (ZMod n))
  let Xs := xs.map C.mulG
  let out ← adversary Xs
  return winsBool xs out.1 out.2

/-- AOMDL advantage: success probability of the batch experiment. -/
noncomputable def advantage (c : ℕ)
    (adversary : List E → ProbComp (List (AlgRep (ZMod n)) × List (ZMod n))) : ENNReal :=
  Pr{let b ← aomdlBatchExperiment C c adversary}[b = true]

/-- Well-typed representations in a win evaluate to the challenge points' DLs. -/
theorem wins_eval_challenge (xs : List (ZMod n)) (reps : List (AlgRep (ZMod n)))
    (ys : List (ZMod n)) (_h : Wins xs reps ys) (r : AlgRep (ZMod n)) (_hr : r ∈ reps) :
    r.eval C (xs.map C.mulG) = C.mulG (r.dlog xs) :=
  AlgRep.eval_eq_mulG_dlog C r xs

/-! ## Sealed Interactive AOMDL (Fig. 1, `OracleSpec` + `simulateQ`) -/

/-- Oracle queries available to an interactive AOMDL adversary. -/
inductive AomdlRequest (n : ℕ) where
  | ch : AomdlRequest n
  | dlog (r : AlgRep (ZMod n)) : AomdlRequest n

/-- Reply types for `AomdlRequest`: `ch` returns a curve point `E`; `dlog`
returns `Option (ZMod n)`. -/
abbrev AomdlSpec (n : ℕ) (E : Type) : OracleSpec (AomdlRequest n) :=
  OracleSpec.ofFn fun req => match req with
    | .ch => E
    | .dlog _ => Option (ZMod n)

/-- Full oracle signature for an interactive AOMDL adversary: private uniform
coins (`unifSpec`) plus the `Ch` / `DLog` challenger interface. -/
abbrev AomdlFullSpec (n : ℕ) (E : Type) := unifSpec + AomdlSpec n E

/-- Request a fresh challenge point `X = x · G` from the AOMDL challenger. -/
def queryCh : OracleComp (AomdlFullSpec n E) E :=
  (AomdlFullSpec n E).query (.inr .ch)

/-- Query the algebraic `DLog` oracle on representation `r`. -/
def queryDLog (r : AlgRep (ZMod n)) : OracleComp (AomdlFullSpec n E) (Option (ZMod n)) :=
  (AomdlFullSpec n E).query (.inr (.dlog r))

/-- Private challenger state: challenge scalars, algebraic `DLog` queries,
and an abort flag for ill-typed representations. -/
structure InteractiveState (n : ℕ) where
  xs : List (ZMod n)
  reps : List (AlgRep (ZMod n))
  aborted : Bool

/-- Empty interactive state. -/
def InteractiveState.empty : InteractiveState n := ⟨[], [], false⟩

/-- `Ch` handler step: sample a fresh challenge scalar, publish `X = x·G`. -/
noncomputable def oracleCh :
    StateT (InteractiveState n) ProbComp E := do
  let st ← get
  let x ← monadLift ($ᵗ (ZMod n) : ProbComp (ZMod n))
  set { st with xs := st.xs ++ [x] }
  pure (C.mulG x)

/-- Algebraic `DLog` handler step: on a well-typed representation relative to
current challenges, return the implied discrete log and record the query.
Ill-typed queries abort the interactive game. -/
def oracleDLog (r : AlgRep (ZMod n)) :
    StateT (InteractiveState n) ProbComp (Option (ZMod n)) := do
  let st ← get
  if r.betas.length = st.xs.length then
    set { st with reps := st.reps ++ [r] }
    pure (some (r.dlog st.xs))
  else do
    set { st with aborted := true }
    pure none

/-- Stateful `QueryImpl` interpreting `AomdlFullSpec` against private
`InteractiveState`. -/
noncomputable def aomdlHandler :
    QueryImpl (AomdlFullSpec n E) (StateT (InteractiveState n) ProbComp) where
  toFun
  | .inl k => (monadLift (unifSpec.query k) : StateT (InteractiveState n) ProbComp (Fin (k + 1)))
  | .inr .ch => (oracleCh C : StateT (InteractiveState n) ProbComp E)
  | .inr (.dlog r) => (oracleDLog r : StateT (InteractiveState n) ProbComp (Option (ZMod n)))

/-- Interactive AOMDL adversary: runs in `OracleComp (AomdlFullSpec n E)` with
no access to `InteractiveState`, returning a guessed discrete-log vector. -/
structure InteractiveAdversary (n : ℕ) (E : Type) where
  main : OracleComp (AomdlFullSpec n E) (List (ZMod n))

/-- Interactive win bit: not aborted, and the batch win predicate holds. -/
def interactiveWinsBool (st : InteractiveState n) (ys : List (ZMod n)) : Bool :=
  !st.aborted && winsBool st.xs st.reps ys

/-- Interactive AOMDL experiment (Fig. 1) via `simulateQ`. -/
noncomputable def aomdlInteractiveExperiment (adv : InteractiveAdversary n E) :
    ProbComp Bool := do
  let (ys, st) ← (simulateQ (aomdlHandler C) adv.main).run InteractiveState.empty
  return interactiveWinsBool st ys

/-- Interactive AOMDL advantage. -/
noncomputable def interactiveAdvantage (adv : InteractiveAdversary n E) : ENNReal :=
  Pr{let b ← aomdlInteractiveExperiment C adv}[b = true]

/-- Lift a batch adversary to an interactive one: issue `c` `Ch` queries, run
the batch adversary on the returned challenge points, then submit each returned
representation to `DLog`. -/
noncomputable def batchAsInteractive (c : ℕ)
    (adv : List E → ProbComp (List (AlgRep (ZMod n)) × List (ZMod n))) :
    InteractiveAdversary n E where
  main := do
    let Xs ← (List.range c).mapM fun _ => queryCh (n := n) (E := E)
    let out ← liftComp (adv Xs) (AomdlFullSpec n E)
    let _ ← out.1.mapM fun r => queryDLog (E := E) r
    pure out.2

omit [Fact n.Prime] in
/-- Interactive win with the same `(xs, reps, ys)` and no abort is `Wins`. -/
theorem interactiveWinsBool_iff (st : InteractiveState n) (ys : List (ZMod n))
    (habort : st.aborted = false) :
    interactiveWinsBool st ys = true ↔ Wins st.xs st.reps ys := by
  simp only [interactiveWinsBool, habort, Bool.not_false, Bool.true_and,
    winsBool_eq_true_iff]

/-- `DLog` answers are consistent with `eval_eq_mulG_dlog` whenever the
representation is well-typed against the challenge list. -/
theorem dlog_oracle_consistent (r : AlgRep (ZMod n)) (xs : List (ZMod n))
    (_hle : r.betas.length = xs.length) :
    r.eval C (xs.map C.mulG) = C.mulG (r.dlog xs) :=
  AlgRep.eval_eq_mulG_dlog C r xs

omit [Fact n.Prime] in
/-- Recording well-typed batch representations into interactive state preserves
the win predicate. -/
theorem wins_of_batch_recorded (xs : List (ZMod n)) (reps : List (AlgRep (ZMod n)))
    (ys : List (ZMod n)) (h : Wins xs reps ys) :
    interactiveWinsBool ⟨xs, reps, false⟩ ys = true := by
  simp only [interactiveWinsBool, Bool.not_false, Bool.true_and,
    winsBool_eq_true_iff, h]

omit [Fact n.Prime] in
/-- Batch win implies the interactive wrapper's final state shape wins. -/
theorem batch_win_implies_interactive_shape (xs : List (ZMod n))
    (reps : List (AlgRep (ZMod n))) (ys : List (ZMod n))
    (h : Wins xs reps ys) :
    Wins xs reps ys ∧ interactiveWinsBool ⟨xs, reps, false⟩ ys = true :=
  ⟨h, wins_of_batch_recorded xs reps ys h⟩

end Experiments

end Taproot.AOMDL
