import LeanProofs.Generation.Valuation

/-!
# Parity lemmas for the halving step

Facts about sums of two squares modulo 4 and 8, used to show that among three nonzero
coordinates of a unit vector, two can always be combined so that the 2-adic denominator
drops (`parity_two_odd`, `four_dvd_halve_choice`).
-/

namespace GaussRat

theorem isSumTwoSq_mod_four {m : ℕ} (hs : IsSumTwoSq m) (ho : Odd m) : m % 4 = 1 := by
  obtain ⟨a, b, rfl⟩ := hs
  have h := (odd_class (a := (a : ℤ)) (b := (b : ℤ)) (by exact_mod_cast ho)).1
  have h' : ((a ^ 2 + b ^ 2 : ℕ) : ℤ) % 4 = 1 := by push_cast; exact h
  omega

theorem isSumTwoSq_odd_part {m k o : ℕ} (hs : IsSumTwoSq m) (ho : Odd o) (hm : m = 2 ^ k * o) :
    o % 4 = 1 := by
  obtain ⟨a, b, rfl⟩ := hs
  have h := odd_part_mod_four k (a := (a : ℤ)) (b := (b : ℤ)) (o := (o : ℤ))
    (by exact_mod_cast ho) (by exact_mod_cast hm)
  omega

theorem not_obstructed_of_odd {x y z : ℕ} (hx : Odd x) (hy : IsSumTwoSq y) (hy' : Odd y)
    (hz : IsSumTwoSq z) (hz' : Odd z) : ¬ Obstructed (x * (y + z)) := by
  have h1 := isSumTwoSq_mod_four hy hy'
  have h2 := isSumTwoSq_mod_four hz hz'
  have hs : y + z = 2 * ((y + z) / 2) := by omega
  have hodd : Odd ((y + z) / 2) := by
    rw [Nat.odd_iff]; omega
  have heq : x * (y + z) = 2 ^ 1 * (x * ((y + z) / 2)) := by
    conv_lhs => rw [hs]
    ring
  rw [obstructed_iff_two_pow (hx.mul hodd) heq]
  rintro ⟨he, -⟩
  exact (Nat.not_even_one) he

theorem not_obstructed_pair {x y z : ℕ} (hx : IsSumTwoSq x) (hx' : Odd x)
    (hy : IsSumTwoSq y) (hy0 : y ≠ 0) (hy' : Even y) (hz0 : z ≠ 0) (hz' : Even z)
    (hY : Obstructed (y * (x + z))) (hZ : Obstructed (z * (x + y))) : False := by
  obtain ⟨e, oy, hoy, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hy0
  obtain ⟨f, oz, hoz, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hz0
  have hx4 := isSumTwoSq_mod_four hx hx'
  have hoy4 := isSumTwoSq_odd_part hy hoy rfl
  have hf1 : 1 ≤ f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · subst h
      simp only [pow_zero, one_mul] at hz'
      exact absurd hz' (Nat.not_even_iff_odd.mpr hoz)
    · exact h
  have hxz : Odd (x + 2 ^ f * oz) := by
    obtain ⟨g, hg⟩ := hx'
    refine ⟨g + 2 ^ (f - 1) * oz, ?_⟩
    have : 2 ^ f = 2 * 2 ^ (f - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hg, this]; ring
  have hxy : Odd (x + 2 ^ e * oy) := by
    have he1 : 1 ≤ e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · subst h
        simp only [pow_zero, one_mul] at hy'
        exact absurd hy' (Nat.not_even_iff_odd.mpr hoy)
      · exact h
    obtain ⟨g, hg⟩ := hx'
    refine ⟨g + 2 ^ (e - 1) * oy, ?_⟩
    have : 2 ^ e = 2 * 2 ^ (e - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hg, this]; ring
  rw [obstructed_iff_two_pow (hoy.mul hxz) (by ring)] at hY
  rw [obstructed_iff_two_pow (hoz.mul hxy) (by ring)] at hZ
  obtain ⟨-, h7⟩ := hY
  obtain ⟨⟨r, hr⟩, -⟩ := hZ
  have hr1 : 1 ≤ r := by omega
  have hz4 : 2 ^ f * oz % 4 = 0 := by
    have : 2 ^ f = 4 * 2 ^ (f - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
    rw [this, mul_assoc]; simp
  have hsum : (x + 2 ^ f * oz) % 4 = 1 := by omega
  have hprod : oy * (x + 2 ^ f * oz) % 4 = 1 := by
    rw [Nat.mul_mod, hoy4, hsum]
  omega

theorem parity_two_odd {m₁ m₂ m₃ : ℕ} (h₁ : IsSumTwoSq m₁) (h₂ : IsSumTwoSq m₂)
    (h₃ : IsSumTwoSq m₃) (p₁ : m₁ ≠ 0) (p₂ : m₂ ≠ 0) (p₃ : m₃ ≠ 0)
    (hodd : Odd m₁ ∨ Odd m₂ ∨ Odd m₃) (o₁ : Obstructed (m₁ * (m₂ + m₃)))
    (o₂ : Obstructed (m₂ * (m₁ + m₃))) (o₃ : Obstructed (m₃ * (m₁ + m₂))) :
    (Odd m₁ ∧ Odd m₂ ∧ Even m₃) ∨ (Odd m₁ ∧ Even m₂ ∧ Odd m₃) ∨
      (Even m₁ ∧ Odd m₂ ∧ Odd m₃) := by
  rcases Nat.even_or_odd m₁ with e₁ | e₁ <;> rcases Nat.even_or_odd m₂ with e₂ | e₂ <;>
    rcases Nat.even_or_odd m₃ with e₃ | e₃
  · exfalso
    rcases hodd with h | h | h
    · exact (Nat.not_even_iff_odd.mpr h) e₁
    · exact (Nat.not_even_iff_odd.mpr h) e₂
    · exact (Nat.not_even_iff_odd.mpr h) e₃
  · exfalso
    exact not_obstructed_pair h₃ e₃ h₁ p₁ e₁ p₂ e₂ (by rwa [add_comm]) (by rwa [add_comm])
  · exfalso
    exact not_obstructed_pair h₂ e₂ h₁ p₁ e₁ p₃ e₃ o₁ (by rwa [add_comm])
  · exact Or.inr (Or.inr ⟨e₁, e₂, e₃⟩)
  · exfalso
    exact not_obstructed_pair h₁ e₁ h₂ p₂ e₂ p₃ e₃ o₂ o₃
  · exact Or.inr (Or.inl ⟨e₁, e₂, e₃⟩)
  · exact Or.inl ⟨e₁, e₂, e₃⟩
  · exfalso
    exact not_obstructed_of_odd e₁ h₂ e₂ h₃ e₃ o₁

theorem four_dvd_halve_choice {a b c d : ℤ} (h₁ : Odd (a ^ 2 + b ^ 2)) (h₂ : Odd (c ^ 2 + d ^ 2)) :
    (4 : ℤ) ∣ (a + c) ^ 2 + (b + d) ^ 2 ∨ (4 : ℤ) ∣ (a - d) ^ 2 + (b + c) ^ 2 := by
  have k₁ := (odd_class h₁).2
  have k₂ := (odd_class h₂).2
  have hev : ∀ x y : ℤ, Even x → Even y → (4 : ℤ) ∣ x ^ 2 + y ^ 2 := by
    rintro x y ⟨x', rfl⟩ ⟨y', rfl⟩
    exact ⟨x' ^ 2 + y' ^ 2, by ring⟩
  rcases k₁ with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases k₂ with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · exact Or.inl (hev _ _ (Odd.add_odd ha hc) (Even.add hb hd))
  · exact Or.inr (hev _ _ (Odd.sub_odd ha hd) (Even.add hb hc))
  · exact Or.inr (hev _ _ (Even.sub ha hd) (Odd.add_odd hb hc))
  · exact Or.inl (hev _ _ (Even.add ha hc) (Odd.add_odd hb hd))

end GaussRat
