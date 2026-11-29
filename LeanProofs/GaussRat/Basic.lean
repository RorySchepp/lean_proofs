import Mathlib

/-!
# The Gaussian rationals `ℚ(i)`

`GaussRat` is an explicit model of `ℚ(i)`: a pair of rationals `re + im·i`.  We build its
`Field`, `CharZero` and `StarRing` (complex conjugation) instances by hand, and the rational
norm `norm z = re² + im²`, with its basic multiplicativity and positivity lemmas.
-/

@[ext]
structure GaussRat where
  re : ℚ
  im : ℚ
deriving DecidableEq

namespace GaussRat

instance : Zero GaussRat := ⟨⟨0, 0⟩⟩
instance : One GaussRat := ⟨⟨1, 0⟩⟩
instance : Add GaussRat := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg GaussRat := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub GaussRat := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul GaussRat := ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩⟩
instance : NatCast GaussRat := ⟨fun k => ⟨k, 0⟩⟩
instance : IntCast GaussRat := ⟨fun k => ⟨k, 0⟩⟩
instance : NNRatCast GaussRat := ⟨fun q => ⟨q, 0⟩⟩
instance : RatCast GaussRat := ⟨fun q => ⟨q, 0⟩⟩
instance : SMul ℕ GaussRat := ⟨fun k z => ⟨k * z.re, k * z.im⟩⟩
instance : SMul ℤ GaussRat := ⟨fun k z => ⟨k * z.re, k * z.im⟩⟩
instance : SMul ℚ≥0 GaussRat := ⟨fun k z => ⟨k * z.re, k * z.im⟩⟩
instance : SMul ℚ GaussRat := ⟨fun k z => ⟨k * z.re, k * z.im⟩⟩
instance : Inv GaussRat :=
  ⟨fun z => ⟨z.re / (z.re * z.re + z.im * z.im), -z.im / (z.re * z.re + z.im * z.im)⟩⟩
instance : Div GaussRat := ⟨fun z w => z * w⁻¹⟩
instance : Star GaussRat := ⟨fun z => ⟨z.re, -z.im⟩⟩

@[simp] theorem re_zero : (0 : GaussRat).re = 0 := rfl
@[simp] theorem im_zero : (0 : GaussRat).im = 0 := rfl
@[simp] theorem re_one : (1 : GaussRat).re = 1 := rfl
@[simp] theorem im_one : (1 : GaussRat).im = 0 := rfl
@[simp] theorem re_add (z w : GaussRat) : (z + w).re = z.re + w.re := rfl
@[simp] theorem im_add (z w : GaussRat) : (z + w).im = z.im + w.im := rfl
@[simp] theorem re_neg (z : GaussRat) : (-z).re = -z.re := rfl
@[simp] theorem im_neg (z : GaussRat) : (-z).im = -z.im := rfl
@[simp] theorem re_sub (z w : GaussRat) : (z - w).re = z.re - w.re := rfl
@[simp] theorem im_sub (z w : GaussRat) : (z - w).im = z.im - w.im := rfl
@[simp] theorem re_mul (z w : GaussRat) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem im_mul (z w : GaussRat) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] theorem re_natCast (k : ℕ) : (k : GaussRat).re = k := rfl
@[simp] theorem im_natCast (k : ℕ) : (k : GaussRat).im = 0 := rfl
@[simp] theorem re_intCast (k : ℤ) : (k : GaussRat).re = k := rfl
@[simp] theorem im_intCast (k : ℤ) : (k : GaussRat).im = 0 := rfl
@[simp] theorem re_ratCast (q : ℚ) : (q : GaussRat).re = q := rfl
@[simp] theorem im_ratCast (q : ℚ) : (q : GaussRat).im = 0 := rfl
@[simp] theorem re_star (z : GaussRat) : (star z).re = z.re := rfl
@[simp] theorem im_star (z : GaussRat) : (star z).im = -z.im := rfl
@[simp] theorem re_qsmul (q : ℚ) (z : GaussRat) : (q • z).re = q * z.re := rfl
@[simp] theorem im_qsmul (q : ℚ) (z : GaussRat) : (q • z).im = q * z.im := rfl

theorem re_inv (z : GaussRat) : z⁻¹.re = z.re / (z.re * z.re + z.im * z.im) := rfl
theorem im_inv (z : GaussRat) : z⁻¹.im = -z.im / (z.re * z.re + z.im * z.im) := rfl

instance : CommRing GaussRat where
  add_assoc _ _ _ := by ext <;> simp <;> ring
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp <;> ring
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp <;> ring
  nsmul := (· • ·)
  nsmul_zero _ := by ext <;> simp [HSMul.hSMul, SMul.smul]
  nsmul_succ _ _ := by ext <;> simp [HSMul.hSMul, SMul.smul] <;> ring
  zsmul := (· • ·)
  zsmul_zero' _ := by ext <;> simp [HSMul.hSMul, SMul.smul]
  zsmul_succ' _ _ := by ext <;> simp [HSMul.hSMul, SMul.smul] <;> ring
  zsmul_neg' _ _ := by
    ext <;> simp [HSMul.hSMul, SMul.smul, Int.negSucc_eq] <;> ring
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  mul_comm _ _ := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ _ := by ext <;> simp
  intCast_ofNat _ := by ext <;> simp
  intCast_negSucc _ := by ext <;> simp [Int.negSucc_eq]

theorem normSq_eq_zero {z : GaussRat} (h : z.re * z.re + z.im * z.im = 0) : z = 0 := by
  have h1 : z.re = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
  have h2 : z.im = 0 := by nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]
  ext <;> simp [h1, h2]

instance : Field GaussRat where
  exists_pair_ne := ⟨0, 1, fun h => by simpa using congrArg re h⟩
  mul_inv_cancel z hz := by
    have hn : z.re * z.re + z.im * z.im ≠ 0 := fun h => hz (normSq_eq_zero h)
    ext
    · simp only [re_mul, re_inv, im_inv, re_one]
      rw [← div_self hn]; ring
    · simp only [im_mul, re_inv, im_inv, im_one]
      ring
  inv_zero := by ext <;> simp [re_inv, im_inv]
  nnqsmul := (· • ·)
  qsmul := (· • ·)
  nnratCast_def q := by
    ext
    · show (q : ℚ) = (((q.num : ℕ) : GaussRat) * ((q.den : ℕ) : GaussRat)⁻¹).re
      simp [re_inv, im_inv, NNRat.cast_def]
      field_simp
    · show (0 : ℚ) = (((q.num : ℕ) : GaussRat) * ((q.den : ℕ) : GaussRat)⁻¹).im
      simp [re_inv, im_inv]
  ratCast_def q := by
    ext
    · show (q : ℚ) = (((q.num : ℤ) : GaussRat) * ((q.den : ℕ) : GaussRat)⁻¹).re
      simp [re_inv, im_inv]
      field_simp
      exact Rat.mul_den_eq_num q
    · show (0 : ℚ) = (((q.num : ℤ) : GaussRat) * ((q.den : ℕ) : GaussRat)⁻¹).im
      simp [re_inv, im_inv]
  nnqsmul_def q z := by
    ext
    · show (q : ℚ) * z.re = (((q : ℚ) : GaussRat) * z).re
      simp
    · show (q : ℚ) * z.im = (((q : ℚ) : GaussRat) * z).im
      simp
  qsmul_def q z := by ext <;> simp

instance : CharZero GaussRat := ⟨fun a b h => by simpa using congrArg re h⟩

instance : StarRing GaussRat where
  star_involutive _ := by ext <;> simp
  star_mul _ _ := by ext <;> simp <;> ring
  star_add _ _ := by ext <;> simp; ring

def I : GaussRat := ⟨0, 1⟩

def norm (z : GaussRat) : ℚ := z.re * z.re + z.im * z.im

@[simp] theorem re_I : I.re = 0 := rfl
@[simp] theorem im_I : I.im = 1 := rfl

theorem norm_apply (z : GaussRat) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [norm]; ring

@[simp] theorem norm_zero : (0 : GaussRat).norm = 0 := by simp [norm]

@[simp] theorem norm_one : (1 : GaussRat).norm = 1 := by simp [norm]

theorem norm_mul (z w : GaussRat) : (z * w).norm = z.norm * w.norm := by
  simp [norm]; ring

theorem norm_pow (z : GaussRat) (k : ℕ) : (z ^ k).norm = z.norm ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, norm_mul, ih, pow_succ]

@[simp] theorem re_two : (2 : GaussRat).re = 2 := by
  rw [← one_add_one_eq_two, re_add, re_one]; norm_num

@[simp] theorem im_two : (2 : GaussRat).im = 0 := by
  rw [← one_add_one_eq_two, im_add, im_one]; norm_num

theorem norm_nonneg (z : GaussRat) : 0 ≤ z.norm := by
  rw [norm_apply]; positivity

theorem norm_eq_zero {z : GaussRat} : z.norm = 0 ↔ z = 0 :=
  ⟨normSq_eq_zero, fun h => by simp [h]⟩

theorem norm_ne_zero {z : GaussRat} : z.norm ≠ 0 ↔ z ≠ 0 :=
  norm_eq_zero.not

theorem norm_pos {z : GaussRat} : 0 < z.norm ↔ z ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, norm_ne_zero]
  exact and_iff_right (norm_nonneg z)

theorem mul_star_eq (z : GaussRat) : z * star z = (z.norm : GaussRat) := by
  ext <;> simp [norm]; ring

theorem star_mul_eq (z : GaussRat) : star z * z = (z.norm : GaussRat) := by
  rw [mul_comm, mul_star_eq]

theorem ratCast_inj {p q : ℚ} : (p : GaussRat) = q ↔ p = q := by
  constructor
  · intro h; simpa using congrArg re h
  · rintro rfl; rfl

@[simp] theorem norm_I : I.norm = 1 := by
  simp [norm]

@[simp] theorem norm_star (z : GaussRat) : (star z).norm = z.norm := by
  simp [norm]

theorem norm_ratCast (q : ℚ) : (q : GaussRat).norm = q ^ 2 := by
  simp [norm_apply]

theorem norm_neg (z : GaussRat) : (-z).norm = z.norm := by
  simp [norm]

theorem norm_inv (z : GaussRat) : z⁻¹.norm = z.norm⁻¹ := by
  by_cases h : z = 0
  · simp [h]
  · have hm := norm_mul z z⁻¹
    rw [mul_inv_cancel₀ h, norm_one] at hm
    exact eq_inv_of_mul_eq_one_right hm.symm

theorem norm_div (z w : GaussRat) : (z / w).norm = z.norm / w.norm := by
  rw [div_eq_mul_inv, norm_mul, norm_inv, div_eq_mul_inv]

theorem norm_add_add_norm_sub (z w : GaussRat) :
    (z + w).norm + (z - w).norm = 2 * (z.norm + w.norm) := by
  simp only [norm, re_add, im_add, re_sub, im_sub]; ring

end GaussRat
