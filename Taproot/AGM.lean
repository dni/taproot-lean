import Taproot.AOMDL
import VCVio.CryptoFoundations.GroupModel.Interaction

/-!
# Algebraic group model bridge for MuSig2 (ν = 2)

BIP327 / MuSig2 with **two** nonce points (ν = 2) is proved EUF-CMA in the
**algebraic group model (AGM) + ROM** under AOMDL (eprint 2020/1261).

This module bridges VCVio's certified `GroupModel.Interaction` (`Groups`,
`Message`, `Explained`, `IsAlgebraic`, `Adversary`, `forgetExplanations`) to
`Curve n E X` and `AOMDL.AlgRep (ZMod n)` without assuming `PrimeOrder n E` or
a global `[Module (ZMod n) E]` instance on `E`:

1. `GroupElem n E` wraps `E` with `SMul (ZMod n)` defined by `a.val • P`,
   giving a single group sort `Group n E` for `GroupModel.Interaction`;
2. `representedBasis`, `combine`, `flatten`, and `flattenAt` compose outgoing
   adversarial explanation vectors against a chronological basis of `AlgRep`s
   and prove agreement with `GroupModel.Interaction.evaluate` over challenge
   points `xs.map C.mulG`.
-/

namespace Taproot.AGM

open GroupModel.Interaction

/-- Modeling lock: first flat MuSig2 EUF target uses two nonces. -/
def nonceCount : ℕ := 2

/-- ν = 2 EUF is stated in the algebraic group model (plus ROM). -/
inductive Model where
  | algebraicGroup
  deriving DecidableEq, Repr

/-- Active model for the ν = 2 arc. -/
def model : Model := .algebraicGroup

/-- Algebraic coefficients a reduction may hand to AOMDL (alias). -/
abbrev AlgRep (F : Type*) := AOMDL.AlgRep F

theorem nonceCount_eq_two : nonceCount = 2 := rfl

theorem model_is_agm : model = .algebraicGroup := rfl

/-! ## Curve helper lemmas (`mulG 1 = G` and x-coordinate sign characterization) -/

section CurveHelpers

variable {n : ℕ} [Fact n.Prime] {E X : Type} [AddCommGroup E]

@[simp] theorem mulG_one (C : Curve n E X) : C.mulG 1 = C.G := by
  rw [← Int.cast_one, Curve.mulG, ZMod.lift_coe, zmultiplesHom_apply, one_zsmul]

omit [Fact n.Prime] in
/-- Two nonzero curve points share an x-coordinate iff they are equal up to sign. -/
theorem x_eq_iff (C : Curve n E X) {P Q : E} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    C.x P = C.x Q ↔ P = Q ∨ P = -Q := by
  constructor
  · intro hx
    by_cases hy : C.hasEvenY P = C.hasEvenY Q
    · exact Or.inl (C.eq_of_x_eq hP hQ hx hy)
    · right
      apply C.eq_of_x_eq hP (neg_ne_zero.mpr hQ) (hx.trans (C.x_neg Q).symm)
      rw [C.hasEvenY_neg Q hQ]
      cases h1 : C.hasEvenY P <;> cases h2 : C.hasEvenY Q <;> simp_all
  · rintro (rfl | rfl)
    · rfl
    · exact C.x_neg Q

end CurveHelpers

/-! ## Curve wrapper for `GroupModel.Interaction` -/

/-- Single-field wrapper around `E` carrying `SMul (ZMod n)` via `a.val • P`,
avoiding typeclass diamonds on arbitrary curve carriers `E` and avoiding any
`Module (ZMod n) E` hypothesis beyond `Curve n E X`. -/
@[ext]
structure GroupElem (n : ℕ) (E : Type) where
  val : E
  deriving DecidableEq

section GroupElemInstances

variable {n : ℕ} {E : Type} [AddCommGroup E]

instance : Zero (GroupElem n E) := ⟨⟨0⟩⟩
instance : Add (GroupElem n E) := ⟨fun a b => ⟨a.val + b.val⟩⟩
instance : Neg (GroupElem n E) := ⟨fun a => ⟨-a.val⟩⟩
instance : Sub (GroupElem n E) := ⟨fun a b => ⟨a.val - b.val⟩⟩

@[simp] theorem zero_val : (0 : GroupElem n E).val = 0 := rfl
@[simp] theorem add_val (a b : GroupElem n E) : (a + b).val = a.val + b.val := rfl
@[simp] theorem neg_val (a : GroupElem n E) : (-a).val = -a.val := rfl
@[simp] theorem sub_val (a b : GroupElem n E) : (a - b).val = a.val - b.val := rfl

instance : AddCommGroup (GroupElem n E) where
  add := (· + ·)
  add_assoc _ _ _ := by ext; exact add_assoc _ _ _
  zero := 0
  zero_add _ := by ext; exact zero_add _
  add_zero _ := by ext; exact add_zero _
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg _ _ := by ext; exact sub_eq_add_neg _ _
  zsmul := zsmulRec
  neg_add_cancel _ := by ext; exact neg_add_cancel _
  add_comm _ _ := by ext; exact add_comm _ _

instance : SMul (ZMod n) (GroupElem n E) := ⟨fun a P => ⟨a.val • P.val⟩⟩

@[simp] theorem smul_val (a : ZMod n) (P : GroupElem n E) :
    (a • P).val = a.val • P.val := rfl

@[simp] theorem zero_zmod_smul (P : GroupElem n E) :
    (0 : ZMod n) • P = 0 := by
  ext
  simp

@[simp] theorem list_sum_val (gs : List (GroupElem n E)) :
    gs.sum.val = (gs.map GroupElem.val).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [ih]

end GroupElemInstances

/-- Single group sort for MuSig2 AGM interactions. -/
abbrev Group (n : ℕ) (E : Type) := fun _ : Unit => GroupElem n E

/-! ## Coordinate lemmas on `AOMDL.AlgRep` -/

section AlgRepCoords

variable {n : ℕ}

@[simp] theorem alpha0_zero (len : ℕ) : (AOMDL.AlgRep.zero (n := n) len).alpha0 = 0 := rfl
@[simp] theorem alpha0_gen (len : ℕ) : (AOMDL.AlgRep.gen (n := n) len).alpha0 = 1 := rfl
@[simp] theorem alpha0_unit (len idx : ℕ) : (AOMDL.AlgRep.unit (n := n) len idx).alpha0 = 0 := rfl
@[simp] theorem alpha0_smul (c : ZMod n) (r : AOMDL.AlgRep (ZMod n)) :
    (r.smul c).alpha0 = c * r.alpha0 := rfl
@[simp] theorem alpha0_neg (r : AOMDL.AlgRep (ZMod n)) :
    r.neg.alpha0 = -r.alpha0 := rfl
@[simp] theorem alpha0_add (r₁ r₂ : AOMDL.AlgRep (ZMod n)) :
    (r₁.add r₂).alpha0 = r₁.alpha0 + r₂.alpha0 := rfl
@[simp] theorem alpha0_sub (r₁ r₂ : AOMDL.AlgRep (ZMod n)) :
    (r₁.sub r₂).alpha0 = r₁.alpha0 - r₂.alpha0 := by
  simp [AOMDL.AlgRep.sub, sub_eq_add_neg]

@[simp] theorem coeff_zero (len i : ℕ) :
    (AOMDL.AlgRep.zero (n := n) len).coeff i = 0 := by
  by_cases hi : i < len <;> simp [AOMDL.AlgRep.coeff, AOMDL.AlgRep.zero, hi]

@[simp] theorem coeff_gen (len i : ℕ) :
    (AOMDL.AlgRep.gen (n := n) len).coeff i = 0 := by
  by_cases hi : i < len <;> simp [AOMDL.AlgRep.coeff, AOMDL.AlgRep.gen, hi]

@[simp] theorem coeff_unit (len idx i : ℕ) :
    (AOMDL.AlgRep.unit (n := n) len idx).coeff i = if i < len ∧ i = idx then 1 else 0 := by
  by_cases hi : i < len <;> simp [AOMDL.AlgRep.coeff, AOMDL.AlgRep.unit, hi]

@[simp] theorem coeff_smul (c : ZMod n) (r : AOMDL.AlgRep (ZMod n)) (i : ℕ) :
    (r.smul c).coeff i = c * r.coeff i := by
  cases h : r.betas[i]? <;> simp [AOMDL.AlgRep.coeff, AOMDL.AlgRep.smul, h]

@[simp] theorem coeff_neg (r : AOMDL.AlgRep (ZMod n)) (i : ℕ) :
    r.neg.coeff i = -r.coeff i := by
  cases h : r.betas[i]? <;> simp [AOMDL.AlgRep.coeff, AOMDL.AlgRep.neg, h]

theorem coeff_add {r₁ r₂ : AOMDL.AlgRep (ZMod n)}
    (h : r₁.betas.length = r₂.betas.length) (i : ℕ) :
    (r₁.add r₂).coeff i = r₁.coeff i + r₂.coeff i := by
  by_cases hi : i < r₁.betas.length
  · have hi₂ : i < r₂.betas.length := h ▸ hi
    simp [AOMDL.AlgRep.coeff, AOMDL.AlgRep.add, hi, hi₂]
  · have hi₂ : ¬ i < r₂.betas.length := h ▸ hi
    simp [AOMDL.AlgRep.coeff, AOMDL.AlgRep.add, hi, hi₂]

theorem coeff_sub {r₁ r₂ : AOMDL.AlgRep (ZMod n)}
    (h : r₁.betas.length = r₂.betas.length) (i : ℕ) :
    (r₁.sub r₂).coeff i = r₁.coeff i - r₂.coeff i := by
  unfold AOMDL.AlgRep.sub
  rw [coeff_add (by simp [h]) i, coeff_neg, sub_eq_add_neg]

/-- Normalize an `AlgRep` to exact challenge width `len`. -/
def trimRep (len : ℕ) (r : AOMDL.AlgRep (ZMod n)) : AOMDL.AlgRep (ZMod n) :=
  ⟨r.alpha0, (List.range len).map r.coeff⟩

@[simp] theorem trimRep_betas_length (len : ℕ) (r : AOMDL.AlgRep (ZMod n)) :
    (trimRep len r).betas.length = len := by
  simp [trimRep]

@[simp] theorem trimRep_alpha0 (len : ℕ) (r : AOMDL.AlgRep (ZMod n)) :
    (trimRep len r).alpha0 = r.alpha0 := rfl

@[simp] theorem trimRep_coeff (len : ℕ) (r : AOMDL.AlgRep (ZMod n)) (i : ℕ) :
    (trimRep len r).coeff i = if i < len then r.coeff i else 0 := by
  by_cases hi : i < len <;> simp [trimRep, AOMDL.AlgRep.coeff, hi]

theorem trimRep_eq_self {len : ℕ} {r : AOMDL.AlgRep (ZMod n)}
    (hr : r.betas.length = len) :
    trimRep len r = r := by
  cases r with
  | mk a bs =>
    simp only [trimRep, AOMDL.AlgRep.mk.injEq, true_and]
    apply List.ext_getElem (by simp [hr])
    intro i _ hi2
    simp [AOMDL.AlgRep.coeff, hi2]

/-- Linear combination of `AlgRep`s normalized to width `len`. -/
def combine (len : ℕ) : List (ZMod n × AOMDL.AlgRep (ZMod n)) → AOMDL.AlgRep (ZMod n)
  | [] => AOMDL.AlgRep.zero len
  | (c, r) :: ts =>
    AOMDL.AlgRep.add (AOMDL.AlgRep.smul c (trimRep len r)) (combine len ts)

@[simp] theorem combine_betas_length (len : ℕ)
    (terms : List (ZMod n × AOMDL.AlgRep (ZMod n))) :
    (combine len terms).betas.length = len := by
  induction terms with
  | nil => simp [combine]
  | cons p ts ih => simp [combine, ih]

@[simp] theorem combine_alpha0 (len : ℕ)
    (terms : List (ZMod n × AOMDL.AlgRep (ZMod n))) :
    (combine len terms).alpha0 = (terms.map fun p => p.1 * p.2.alpha0).sum := by
  induction terms with
  | nil => simp [combine]
  | cons p ts ih => simp [combine, ih]

@[simp] theorem combine_coeff (len : ℕ)
    (terms : List (ZMod n × AOMDL.AlgRep (ZMod n))) (i : ℕ) (hi : i < len) :
    (combine len terms).coeff i = (terms.map fun p => p.1 * p.2.coeff i).sum := by
  induction terms with
  | nil => simp [combine]
  | cons p ts ih =>
    rcases p with ⟨c, r⟩
    simp only [combine, List.map_cons, List.sum_cons]
    rw [coeff_add (by simp) i]
    simp [hi, ih]

theorem combine_dlog (xs : List (ZMod n))
    (terms : List (ZMod n × AOMDL.AlgRep (ZMod n)))
    (ht : ∀ p ∈ terms, p.2.betas.length = xs.length) :
    (combine xs.length terms).dlog xs =
      (terms.map fun p => p.1 * p.2.dlog xs).sum := by
  induction terms with
  | nil => simp [combine]
  | cons p ts ih =>
    rcases p with ⟨c, r⟩
    have hr : r.betas.length = xs.length := ht (c, r) (.head _)
    have hts : ∀ q ∈ ts, q.2.betas.length = xs.length :=
      fun q hq => ht q (.tail _ hq)
    simp only [combine, trimRep_eq_self hr, List.map_cons, List.sum_cons]
    rw [AOMDL.AlgRep.dlog_add xs (by simp [hr]), AOMDL.AlgRep.dlog_smul, ih hts]

/-- Initial `AlgRep` basis of challenge width `len`: `G = 1·G` and `pk1 = X_0`. -/
def initialRepresentations (len : ℕ) : List (AOMDL.AlgRep (ZMod n)) :=
  [AOMDL.AlgRep.gen len, AOMDL.AlgRep.unit len 0]

@[simp] theorem initialRepresentations_length (len : ℕ) :
    (initialRepresentations (n := n) len).length = 2 := rfl

theorem mem_initialRepresentations_betas_length {len : ℕ} {r : AOMDL.AlgRep (ZMod n)}
    (hr : r ∈ initialRepresentations (n := n) len) :
    r.betas.length = len := by
  simp only [initialRepresentations, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp

/-- Flatten an outgoing AGM coefficient vector against `reps`, using
`GroupModel.Interaction.evaluate`'s zero-padding convention. -/
def flatten (len : ℕ) (coeff : List (ZMod n))
    (reps : List (AOMDL.AlgRep (ZMod n))) : AOMDL.AlgRep (ZMod n) :=
  combine len (reps.mapIdx fun k r => ((coeff[k]?).getD 0, r))

@[simp] theorem flatten_betas_length (len : ℕ) (coeff : List (ZMod n))
    (reps : List (AOMDL.AlgRep (ZMod n))) :
    (flatten len coeff reps).betas.length = len :=
  combine_betas_length _ _

/-- Flatten the `idx`-th outgoing group element of an `Explained` message
(defaulting to `0` if `idx` is out of bounds). -/
def flattenAt {E D : Type} (len : ℕ) (reps : List (AOMDL.AlgRep (ZMod n)))
    (out : Explained (ZMod n) D (Group n E)) (idx : ℕ) : AOMDL.AlgRep (ZMod n) :=
  flatten len (((out.coefficients ())[idx]?).getD []) reps

@[simp] theorem flattenAt_betas_length {E D : Type} (len : ℕ)
    (reps : List (AOMDL.AlgRep (ZMod n)))
    (out : Explained (ZMod n) D (Group n E)) (idx : ℕ) :
    (flattenAt len reps out idx).betas.length = len :=
  flatten_betas_length _ _ _

/-- Sum of a list of `AlgRep`s normalized to width `len`. -/
def sumReps (len : ℕ) (rs : List (AOMDL.AlgRep (ZMod n))) : AOMDL.AlgRep (ZMod n) :=
  combine len (rs.map fun r => (1, r))

@[simp] theorem sumReps_betas_length (len : ℕ) (rs : List (AOMDL.AlgRep (ZMod n))) :
    (sumReps len rs).betas.length = len :=
  combine_betas_length _ _

theorem sumReps_coeff (len : ℕ) (rs : List (AOMDL.AlgRep (ZMod n)))
    (i : ℕ) (hi : i < len) :
    (sumReps len rs).coeff i = (rs.map fun r => r.coeff i).sum := by
  simp [sumReps, combine_coeff len _ i hi, List.map_map, Function.comp_def]

/-- Key-aggregation linear combination `∑ a_k • P_k` at the `AlgRep` level. -/
def linComb (len : ℕ) (coefs : List (ZMod n))
    (rs : List (AOMDL.AlgRep (ZMod n))) : AOMDL.AlgRep (ZMod n) :=
  combine len (List.zip coefs rs)

@[simp] theorem linComb_betas_length (len : ℕ) (coefs : List (ZMod n))
    (rs : List (AOMDL.AlgRep (ZMod n))) :
    (linComb len coefs rs).betas.length = len :=
  combine_betas_length _ _

theorem linComb_coeff (len : ℕ) (coefs : List (ZMod n))
    (rs : List (AOMDL.AlgRep (ZMod n))) (i : ℕ) (hi : i < len) :
    (linComb len coefs rs).coeff i =
      (List.zipWith (fun a (r : AOMDL.AlgRep (ZMod n)) => a * r.coeff i) coefs rs).sum := by
  rw [linComb, combine_coeff len _ i hi]
  induction coefs generalizing rs with
  | nil => simp
  | cons a as ih =>
    cases rs with
    | nil => simp
    | cons r rs' => simp [ih rs']

end AlgRepCoords

/-! ## Flattening AGM explanations over `Curve n E X` -/

section Flatten

variable {n : ℕ} [Fact n.Prime] {E X : Type} [AddCommGroup E]

/-- Evaluate an `AlgRep` in `GroupElem n E` over challenge points `Xs`. -/
def evalElem (C : Curve n E X) (Xs : List E) (r : AOMDL.AlgRep (ZMod n)) :
    GroupElem n E :=
  ⟨r.eval C Xs⟩

@[simp] theorem evalElem_val (C : Curve n E X) (Xs : List E)
    (r : AOMDL.AlgRep (ZMod n)) :
    (evalElem C Xs r).val = r.eval C Xs := rfl

/-- Initial AGM message: generator `G` followed by honest public key `pk1`. -/
def initial (G pk1 : E) : Message Unit (Group n E) :=
  ⟨(), fun _ => [⟨G⟩, ⟨pk1⟩]⟩

/-- Interpret a chronological list of `AlgRep`s as the AGM received basis. -/
def representedBasis (C : Curve n E X) (Xs : List E)
    (reps : List (AOMDL.AlgRep (ZMod n))) : Groups (Group n E) :=
  fun _ => reps.map (evalElem C Xs)

/-- On challenge vector `x0 :: xs'`, `initialRepresentations` evaluates to
`[G, x0 · G]`. -/
theorem representedBasis_initial (C : Curve n E X) (x0 : ZMod n) (xs' : List (ZMod n)) :
    representedBasis C ((x0 :: xs').map C.mulG)
        (initialRepresentations (x0 :: xs').length) =
      (initial C.G (C.mulG x0)).groups := by
  funext u
  cases u
  change [evalElem C ((x0 :: xs').map C.mulG) (AOMDL.AlgRep.gen (x0 :: xs').length),
      evalElem C ((x0 :: xs').map C.mulG) (AOMDL.AlgRep.unit (x0 :: xs').length 0)] =
    [⟨C.G⟩, ⟨C.mulG x0⟩]
  congr 1
  · ext
    rw [evalElem_val, AOMDL.AlgRep.eval_eq_mulG_dlog, AOMDL.AlgRep.dlog_gen, mulG_one]
  · congr 1
    ext
    rw [evalElem_val, AOMDL.AlgRep.eval_eq_mulG_dlog, AOMDL.AlgRep.dlog_unit]
    simp

theorem evalElem_combine (C : Curve n E X) (xs : List (ZMod n))
    (terms : List (ZMod n × AOMDL.AlgRep (ZMod n)))
    (ht : ∀ p ∈ terms, p.2.betas.length = xs.length) :
    evalElem C (xs.map C.mulG) (combine xs.length terms) =
      (terms.map fun p => p.1 • evalElem C (xs.map C.mulG) p.2).sum := by
  ext
  rw [evalElem_val, AOMDL.AlgRep.eval_eq_mulG_dlog, combine_dlog xs terms ht,
    list_sum_val, List.map_map]
  induction terms with
  | nil => simp
  | cons p ts ih =>
    rcases p with ⟨c, r⟩
    have hts : ∀ q ∈ ts, q.2.betas.length = xs.length :=
      fun q hq => ht q (.tail _ hq)
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, smul_val, evalElem_val,
      AOMDL.AlgRep.eval_eq_mulG_dlog, map_add, C.val_smul_mulG]
    rw [ih hts]

theorem evalElem_flatten (C : Curve n E X) (xs : List (ZMod n))
    (coeff : List (ZMod n)) (reps : List (AOMDL.AlgRep (ZMod n)))
    (hreps : ∀ r ∈ reps, r.betas.length = xs.length) :
    evalElem C (xs.map C.mulG) (flatten xs.length coeff reps) =
      evaluate coeff (representedBasis C (xs.map C.mulG) reps ()) := by
  have ht : ∀ p ∈ (reps.mapIdx fun k r => ((coeff[k]?).getD 0, r)),
      p.2.betas.length = xs.length := by
    intro p hp
    rw [List.mem_mapIdx] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    exact hreps _ (List.getElem_mem hk)
  rw [flatten, evalElem_combine C xs _ ht]
  simp [representedBasis, evaluate, List.mapIdx_eq_ofFn, List.map_ofFn, Function.comp_def]

private theorem forall2_evaluate_getD {gs : List (GroupElem n E)}
    {cs : List (List (ZMod n))} {basis : List (GroupElem n E)}
    (h : List.Forall₂ (fun g coeff => coeff.length = basis.length ∧ evaluate coeff basis = g)
      gs cs) (idx : ℕ) :
    evaluate ((cs[idx]?).getD []) basis = (gs[idx]?).getD 0 := by
  induction h generalizing idx with
  | nil =>
    simp [evaluate, List.mapIdx_eq_ofFn]
  | cons hhead _ ih =>
    cases idx with
    | zero => simpa using hhead.2
    | succ k => simpa using ih k

/-- Every index of a valid `Explained` message evaluates to the corresponding
group element (or `0` when out of bounds). -/
theorem eval_flattenAt {D : Type} (C : Curve n E X) (xs : List (ZMod n))
    (reps : List (AOMDL.AlgRep (ZMod n)))
    (hreps : ∀ r ∈ reps, r.betas.length = xs.length)
    (out : Explained (ZMod n) D (Group n E))
    (hv : out.Valid (representedBasis C (xs.map C.mulG) reps)) (idx : ℕ) :
    (flattenAt xs.length reps out idx).eval C (xs.map C.mulG) =
      (((out.value.groups ())[idx]?).getD 0).val := by
  have h : evaluate (((out.coefficients ())[idx]?).getD [])
      (representedBasis C (xs.map C.mulG) reps ()) =
      ((out.value.groups ())[idx]?).getD 0 :=
    forall2_evaluate_getD (hv ()) idx
  have hf := congrArg GroupElem.val (evalElem_flatten C xs (((out.coefficients ())[idx]?).getD [])
    reps hreps)
  exact hf.trans (congrArg GroupElem.val h)

theorem eval_sumReps (C : Curve n E X) (xs : List (ZMod n))
    (rs : List (AOMDL.AlgRep (ZMod n)))
    (hrs : ∀ r ∈ rs, r.betas.length = xs.length) :
    (sumReps xs.length rs).eval C (xs.map C.mulG) =
      (rs.map fun r => r.eval C (xs.map C.mulG)).sum := by
  have ht : ∀ p ∈ (rs.map fun r => ((1 : ZMod n), r)), p.2.betas.length = xs.length := by
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    exact hrs r hr
  have h := congrArg GroupElem.val (evalElem_combine C xs (rs.map fun r => (1, r)) ht)
  simp only [evalElem_val, list_sum_val, List.map_map, Function.comp_def, smul_val] at h
  change (sumReps xs.length rs).eval C (xs.map C.mulG) = _
  rw [sumReps, h]
  congr 1
  apply List.map_congr_left
  intro r _
  rw [AOMDL.AlgRep.eval_eq_mulG_dlog, C.val_smul_mulG, one_mul]

theorem eval_linComb (C : Curve n E X) (xs : List (ZMod n))
    (coefs : List (ZMod n)) (rs : List (AOMDL.AlgRep (ZMod n)))
    (Ps : List E)
    (hrs : ∀ r ∈ rs, r.betas.length = xs.length)
    (hlen : rs.length = Ps.length)
    (heval : ∀ k (hk : k < Ps.length),
      (rs[k]'(hlen ▸ hk)).eval C (xs.map C.mulG) = Ps[k]) :
    (linComb xs.length coefs rs).eval C (xs.map C.mulG) =
      (List.zipWith (fun (P : E) (a : ZMod n) => a.val • P) Ps coefs).sum := by
  have hPs : Ps = rs.map (fun r => r.eval C (xs.map C.mulG)) := by
    apply List.ext_getElem (by simp [hlen])
    intro k hk1 hk2
    rw [List.getElem_map]
    exact (heval k hk1).symm
  subst hPs
  clear hlen heval
  have ht : ∀ p ∈ List.zip coefs rs, p.2.betas.length = xs.length := by
    intro p hp
    exact hrs p.2 (List.of_mem_zip hp).2
  have h := congrArg GroupElem.val (evalElem_combine C xs (List.zip coefs rs) ht)
  simp only [evalElem_val, list_sum_val, List.map_map, Function.comp_def, smul_val] at h
  change (linComb xs.length coefs rs).eval C (xs.map C.mulG) = _
  rw [linComb, h]
  clear h ht hrs
  induction coefs generalizing rs with
  | nil => simp
  | cons a as ih =>
    cases rs with
    | nil => simp
    | cons r rs' =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.zipWith_cons_cons]
      rw [ih rs']

end Flatten

end Taproot.AGM
