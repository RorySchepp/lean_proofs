import LeanProofs.Key.Statement

/-!
# KEY, arithmetic part: norms and the quaternary form

Norms from `ℚ(i)` (sums of two rational squares), the reduction of a positive rational to an odd
integer in the same class modulo norms, and the coefficients of the quaternary form
`s² + c h² - m u² - m v²`.  `Key/Global` finds a rational zero of this form and builds the
certificate `R`.
-/

namespace GaussRat

namespace Key

/-! ## Norms -/

theorem IsNorm.mul {x y : ℚ} (hx : IsNorm x) (hy : IsNorm y) : IsNorm (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, norm_mul a b⟩

theorem IsNorm.div {x y : ℚ} (hx : IsNorm x) (hy : IsNorm y) : IsNorm (x / y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a / b, norm_div a b⟩

theorem isNorm_sq (x : ℚ) : IsNorm (x ^ 2) := ⟨(x : GaussRat), by rw [norm_ratCast]⟩

theorem isNorm_two_pow (k : ℕ) : IsNorm (2 ^ k) :=
  ⟨(1 + I) ^ k, by rw [norm_pow, norm_one_add_I]⟩

theorem isNorm_sum_sq (x y : ℚ) : IsNorm (x ^ 2 + y ^ 2) := ⟨⟨x, y⟩, norm_apply _⟩

/-- Every positive rational is in the class of an odd positive integer. -/
theorem exists_odd_class {N : ℚ} (hN : 0 < N) : ∃ m : ℕ, Odd m ∧ IsNorm (N * m) := by
  have hnum : 0 < N.num := Rat.num_pos.mpr hN
  have hn0 : N.num.natAbs * N.den ≠ 0 := by
    have := N.den_pos; positivity
  obtain ⟨k, m, hm, hk⟩ := Nat.exists_eq_two_pow_mul_odd hn0
  refine ⟨m, hm, ?_⟩
  have habs : ((N.num.natAbs : ℕ) : ℚ) = (N.num : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hnum)]
  have hmq : (m : ℚ) = N.num * N.den / 2 ^ k := by
    have := congrArg (fun n : ℕ => (n : ℚ)) hk
    push_cast at this
    rw [habs] at this
    field_simp
    linarith
  have hNm : N * m = (N.num : ℚ) ^ 2 / 2 ^ k := by
    rw [hmq, show N * ((N.num : ℚ) * N.den / 2 ^ k) = (N * N.den) * N.num / 2 ^ k by ring,
      Rat.mul_den_eq_num]
    ring
  rw [hNm]
  exact (isNorm_sq _).div (isNorm_two_pow k)

/-! ## The quaternary form -/

/-- The coefficients of `s² + c h² - m u² - m v²`. -/
def coef (c : ℤ) (m : ℕ) : Fin 4 → ℚ := ![1, (c : ℚ), -(m : ℚ), -(m : ℚ)]

theorem coef_sum {K : Type*} [Field K] [CharZero K] (c : ℤ) (m : ℕ) (x : Fin 4 → K) :
    ∑ i, ((coef c m i : ℚ) : K) * x i ^ 2 =
      x 0 ^ 2 + (c : K) * x 1 ^ 2 - (m : K) * x 2 ^ 2 - (m : K) * x 3 ^ 2 := by
  simp [coef, Fin.sum_univ_four]; ring

end Key

end GaussRat
