import LeanProofs.Generation.Valuation
import LeanProofs.GaussRat.InnerProduct

/-!
# Dyadic coordinates and the halving potential

`DyadicEntry D z`: `D · z` has dyadic real and imaginary parts.  Every unit vector has
dyadic coordinates after scaling by `denProd u`.  `halvePot` is a potential that takes
natural-number values on dyadic vectors (`halvePot_nat`) and at least halves whenever
`halveT` goes up while the total norm of the three coordinates stays the same
(`halvePot_le_half`); so halving steps cannot go on forever.
-/

namespace GaussRat

open Function

variable {n : ℕ}

def IsDyadic (x : ℚ) : Prop := ∃ (m : ℤ) (j : ℕ), x = m / 2 ^ j

def DyadicEntry (D : ℚ) (z : GaussRat) : Prop := IsDyadic (D * z.re) ∧ IsDyadic (D * z.im)

def DyadicVec (D : ℚ) (u : Fin n → GaussRat) : Prop := ∀ k, DyadicEntry D (u k)

noncomputable def halveT (u : Fin n → GaussRat) (α β γ : Fin n) : ℤ :=
  min (padicValRat 2 (u α).norm) (min (padicValRat 2 (u β).norm) (padicValRat 2 (u γ).norm))

noncomputable def halvePot (D : ℕ) (u : Fin n → GaussRat) (α β γ : Fin n) : ℚ :=
  (D : ℚ) ^ 2 * ((u α).norm + (u β).norm + (u γ).norm) / (2 : ℚ) ^ halveT u α β γ

def halveMove (u : Fin n → GaussRat) (p q : Fin n) (s : GaussRat) : Fin n → GaussRat :=
  update (update u p ((u p + s * u q) / (1 + I))) q ((s * u q - u p) / (1 + I))

def denProd (u : Fin n → GaussRat) : ℕ := ∏ k, ((u k).re.den * (u k).im.den)

theorem IsDyadic.add {x y : ℚ} (hx : IsDyadic x) (hy : IsDyadic y) : IsDyadic (x + y) := by
  obtain ⟨m, j, rfl⟩ := hx
  obtain ⟨m', j', rfl⟩ := hy
  refine ⟨m * 2 ^ j' + m' * 2 ^ j, j + j', ?_⟩
  push_cast
  field_simp
  ring

theorem IsDyadic.neg {x : ℚ} (hx : IsDyadic x) : IsDyadic (-x) := by
  obtain ⟨m, j, rfl⟩ := hx
  exact ⟨-m, j, by push_cast; ring⟩

theorem IsDyadic.sub {x y : ℚ} (hx : IsDyadic x) (hy : IsDyadic y) : IsDyadic (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem IsDyadic.half {x : ℚ} (hx : IsDyadic x) : IsDyadic (x / 2) := by
  obtain ⟨m, j, rfl⟩ := hx
  exact ⟨m, j + 1, by rw [pow_succ]; field_simp⟩

theorem IsDyadic.mul {x y : ℚ} (hx : IsDyadic x) (hy : IsDyadic y) : IsDyadic (x * y) := by
  obtain ⟨m, j, rfl⟩ := hx
  obtain ⟨m', j', rfl⟩ := hy
  exact ⟨m * m', j + j', by push_cast; rw [pow_add]; field_simp⟩

theorem re_div_one_add_I (z : GaussRat) : (z / (1 + I)).re = (z.re + z.im) / 2 := by
  rw [div_eq_mul_inv, re_mul, re_inv, im_inv]
  simp [I]
  ring

theorem im_div_one_add_I (z : GaussRat) : (z / (1 + I)).im = (z.im - z.re) / 2 := by
  rw [div_eq_mul_inv, im_mul, re_inv, im_inv]
  simp [I]
  ring

theorem DyadicEntry.add {D : ℚ} {z w : GaussRat} (hz : DyadicEntry D z) (hw : DyadicEntry D w) :
    DyadicEntry D (z + w) := by
  refine ⟨?_, ?_⟩
  · rw [re_add, mul_add]; exact hz.1.add hw.1
  · rw [im_add, mul_add]; exact hz.2.add hw.2

theorem DyadicEntry.sub {D : ℚ} {z w : GaussRat} (hz : DyadicEntry D z) (hw : DyadicEntry D w) :
    DyadicEntry D (z - w) := by
  refine ⟨?_, ?_⟩
  · rw [re_sub, mul_sub]; exact hz.1.sub hw.1
  · rw [im_sub, mul_sub]; exact hz.2.sub hw.2

theorem DyadicEntry.s_mul {D : ℚ} {z s : GaussRat} (hs : s = 1 ∨ s = I) (hz : DyadicEntry D z) :
    DyadicEntry D (s * z) := by
  rcases hs with rfl | rfl
  · rwa [one_mul]
  · refine ⟨?_, ?_⟩
    · have : D * (I * z).re = -(D * z.im) := by simp [I]
      rw [this]; exact hz.2.neg
    · have : D * (I * z).im = D * z.re := by simp [I]
      rw [this]; exact hz.1

theorem DyadicEntry.div_one_add_I {D : ℚ} {z : GaussRat} (hz : DyadicEntry D z) :
    DyadicEntry D (z / (1 + I)) := by
  refine ⟨?_, ?_⟩
  · rw [re_div_one_add_I, show D * ((z.re + z.im) / 2) = (D * z.re + D * z.im) / 2 by ring]
    exact (hz.1.add hz.2).half
  · rw [im_div_one_add_I, show D * ((z.im - z.re) / 2) = (D * z.im - D * z.re) / 2 by ring]
    exact (hz.2.sub hz.1).half

theorem dyadicVec_halveMove {D : ℚ} {u : Fin n → GaussRat} {p q : Fin n} {s : GaussRat}
    (hs : s = 1 ∨ s = I) (h : DyadicVec D u) : DyadicVec D (halveMove u p q s) := by
  intro k
  unfold halveMove
  by_cases hkq : k = q
  · subst hkq; rw [update_self]
    exact ((h k |>.s_mul hs).sub (h p)).div_one_add_I
  rw [update_of_ne hkq]
  by_cases hkp : k = p
  · subst hkp; rw [update_self]
    exact ((h k).add (h q |>.s_mul hs)).div_one_add_I
  rw [update_of_ne hkp]
  exact h k

theorem natCast_mul_eq_gi {z : GaussRat} {M : ℕ} (hre : z.re.den ∣ M) (him : z.im.den ∣ M) :
    ∃ A B : ℤ, (M : GaussRat) * z = gi A B := by
  obtain ⟨e, he⟩ := hre
  obtain ⟨f, hf⟩ := him
  refine ⟨z.re.num * e, z.im.num * f, ?_⟩
  ext
  · simp only [re_mul, re_natCast, im_natCast, zero_mul, sub_zero, re_gi]
    push_cast
    rw [← Rat.mul_den_eq_num, he]; push_cast; ring
  · simp only [im_mul, re_natCast, im_natCast, zero_mul, add_zero, im_gi]
    push_cast
    rw [← Rat.mul_den_eq_num, hf]; push_cast; ring

theorem dyadicVec_denProd (u : Fin n → GaussRat) : DyadicVec (denProd u : ℚ) u := by
  intro k
  have hd : (u k).re.den * (u k).im.den ∣ denProd u :=
    Finset.dvd_prod_of_mem (fun k => (u k).re.den * (u k).im.den) (Finset.mem_univ k)
  obtain ⟨A, B, hAB⟩ := natCast_mul_eq_gi (z := u k) (M := denProd u)
    ((Dvd.intro _ rfl).trans hd) ((Dvd.intro_left _ rfl).trans hd)
  have h1 := congrArg re hAB
  have h2 := congrArg im hAB
  simp only [re_mul, im_mul, re_natCast, im_natCast, zero_mul, sub_zero, add_zero, re_gi,
    im_gi] at h1 h2
  exact ⟨⟨A, 0, by simp [h1]⟩, ⟨B, 0, by simp [h2]⟩⟩

theorem denProd_ne_zero (u : Fin n → GaussRat) : denProd u ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ =>
    Nat.mul_ne_zero (u k).re.den_ne_zero (u k).im.den_ne_zero

theorem eq_intCast_of_zpow {M : ℤ} {K : ℤ} (hq : (M : ℚ) * 2 ^ K ≠ 0)
    (h : 0 ≤ padicValRat 2 ((M : ℚ) * 2 ^ K)) : ∃ z : ℤ, (M : ℚ) * 2 ^ K = z := by
  have hM : (M : ℚ) ≠ 0 := left_ne_zero_of_mul hq
  have hM' : M ≠ 0 := by exact_mod_cast hM
  rcases le_or_gt 0 K with hK | hK
  · refine ⟨M * 2 ^ K.toNat, ?_⟩
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg hK]
  · rw [mul_comm, padicValRat.mul (zpow_ne_zero _ two_ne_zero) hM, padicValRat.zpow,
      padicValRat_two, mul_one] at h
    have hk : ((-K).toNat : ℤ) ≤ padicValRat 2 (M : ℚ) := by rw [Int.toNat_of_nonneg (by omega)]; omega
    obtain ⟨z, hz⟩ := (le_padicValRat_iff hM' _).mp hk
    refine ⟨z, ?_⟩
    rw [hz]
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), mul_comm ((2 : ℚ) ^ (-K)), mul_assoc,
      ← zpow_add₀ two_ne_zero]
    simp

theorem eq_intCast_of_dyadic {x : ℚ} (hx : IsDyadic x) (hx0 : x ≠ 0) (t : ℤ)
    (h : t ≤ padicValRat 2 x) : ∃ z : ℤ, x / 2 ^ t = z := by
  obtain ⟨M, J, rfl⟩ := hx
  have e : (M : ℚ) / 2 ^ J / 2 ^ t = (M : ℚ) * 2 ^ (-(J : ℤ) - t) := by
    rw [zpow_sub₀ two_ne_zero, _root_.zpow_neg, zpow_natCast]
    field_simp
  rw [e]
  have h2 : (2 : ℚ) ^ t ≠ 0 := zpow_ne_zero _ two_ne_zero
  refine eq_intCast_of_zpow (by rw [← e]; exact div_ne_zero hx0 h2) ?_
  rw [← e, padicValRat.div hx0 h2, padicValRat.zpow, padicValRat_two, mul_one]
  omega

theorem term_int {D : ℕ} (hD : D ≠ 0) {z : GaussRat} (hz : z ≠ 0) (hd : DyadicEntry (D : ℚ) z)
    {t : ℤ} (ht : t ≤ padicValRat 2 z.norm) : ∃ m : ℕ, 1 ≤ m ∧ (D : ℚ) ^ 2 * z.norm / 2 ^ t = m := by
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hdy : IsDyadic ((D : ℚ) ^ 2 * z.norm) := by
    have : (D : ℚ) ^ 2 * z.norm = (D * z.re) * (D * z.re) + (D * z.im) * (D * z.im) := by
      rw [norm_apply]; ring
    rw [this]
    exact (hd.1.mul hd.1).add (hd.2.mul hd.2)
  have hx0 : (D : ℚ) ^ 2 * z.norm ≠ 0 := mul_ne_zero (pow_ne_zero 2 hD') (norm_ne_zero.mpr hz)
  have hv : t ≤ padicValRat 2 ((D : ℚ) ^ 2 * z.norm) := by
    rw [padicValRat.mul (pow_ne_zero 2 hD') (norm_ne_zero.mpr hz), padicValRat.pow]
    have : (0 : ℤ) ≤ padicValRat 2 (D : ℚ) := by rw [padicValRat.of_nat]; positivity
    push_cast
    linarith
  obtain ⟨w, hw⟩ := eq_intCast_of_dyadic hdy hx0 t hv
  have hpos : (0 : ℚ) < (D : ℚ) ^ 2 * z.norm / 2 ^ t :=
    div_pos (mul_pos (by positivity) (norm_pos.mpr hz)) (zpow_pos (by norm_num) _)
  rw [hw] at hpos
  have hw1 : 1 ≤ w := by exact_mod_cast hpos
  refine ⟨w.toNat, by omega, ?_⟩
  rw [hw]
  have : ((w.toNat : ℕ) : ℤ) = w := Int.toNat_of_nonneg (by omega)
  exact_mod_cast this.symm

theorem halvePot_nat {D : ℕ} (hD : D ≠ 0) {u : Fin n → GaussRat} {α β γ : Fin n}
    (hα : u α ≠ 0) (hβ : u β ≠ 0) (hγ : u γ ≠ 0) (hd : DyadicVec (D : ℚ) u) :
    ∃ m : ℕ, 1 ≤ m ∧ halvePot D u α β γ = m := by
  have t1 : halveT u α β γ ≤ padicValRat 2 (u α).norm := min_le_left _ _
  have t2 : halveT u α β γ ≤ padicValRat 2 (u β).norm := (min_le_right _ _).trans (min_le_left _ _)
  have t3 : halveT u α β γ ≤ padicValRat 2 (u γ).norm := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨m₁, h₁, e₁⟩ := term_int hD hα (hd α) t1
  obtain ⟨m₂, h₂, e₂⟩ := term_int hD hβ (hd β) t2
  obtain ⟨m₃, h₃, e₃⟩ := term_int hD hγ (hd γ) t3
  refine ⟨m₁ + m₂ + m₃, by omega, ?_⟩
  unfold halvePot
  push_cast
  rw [← e₁, ← e₂, ← e₃]
  ring

theorem halvePot_le_half {D : ℕ} {u u' : Fin n → GaussRat} {α β γ : Fin n}
    (ht : halveT u α β γ + 1 ≤ halveT u' α β γ)
    (hs : (u' α).norm + (u' β).norm + (u' γ).norm = (u α).norm + (u β).norm + (u γ).norm) :
    halvePot D u' α β γ ≤ halvePot D u α β γ / 2 := by
  unfold halvePot
  rw [hs]
  have hT : 0 ≤ (D : ℚ) ^ 2 * ((u α).norm + (u β).norm + (u γ).norm) := by
    have := norm_nonneg (u α); have := norm_nonneg (u β); have := norm_nonneg (u γ)
    positivity
  have h2 : (2 : ℚ) ^ halveT u α β γ * 2 ≤ (2 : ℚ) ^ halveT u' α β γ := by
    rw [← zpow_add_one₀ two_ne_zero]
    exact zpow_le_zpow_right₀ (by norm_num) ht
  rw [div_div]
  exact div_le_div_of_nonneg_left hT (by positivity) h2

end GaussRat
