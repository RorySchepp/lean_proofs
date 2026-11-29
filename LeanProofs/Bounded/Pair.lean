import LeanProofs.Generation.RatKey

/-!
# The pair lemma for four sums of two squares

Write four positive integers as `nₖ = 2^(eₖ) uₖ` with `uₖ ≡ 1 (mod 4)` (as for sums of two
squares), and suppose their sum is odd.  Then some "integral mix" `(a; b, c)` is
unobstructed: `2^(eₐ)` divides `n_b + n_c` and `nₐ (n_b + n_c)` is not of the form
`4^j (8t + 7)` (`exists_good`).  The proof is a short 2-adic case analysis.
-/

namespace TwoLevel.Bounded

open GaussRat

/-- The mix `(a; b, c)` is integral and unobstructed. -/
def Good (e u : Fin 4 → ℕ) (a b c : Fin 4) : Prop :=
  2 ^ e a ∣ 2 ^ e b * u b + 2 ^ e c * u c ∧
    ¬ Obstructed (2 ^ e a * u a * (2 ^ e b * u b + 2 ^ e c * u c))

theorem Good.comm {e u : Fin 4 → ℕ} {a b c : Fin 4} (h : Good e u a b c) : Good e u a c b := by
  unfold Good at *; rwa [add_comm]

theorem obs_two_pow {f w : ℕ} (hw : Odd w) (h : Obstructed (2 ^ f * w)) : Even f ∧ w % 8 = 7 := by
  obtain ⟨j, t, h⟩ := h
  have h7 : Odd (8 * t + 7) := ⟨4 * t + 3, by ring⟩
  have := two_pow_mul_odd_inj hw h7 f (2 * j) (by rw [h, pow_mul]; norm_num)
  exact ⟨⟨j, by omega⟩, by omega⟩

theorem not_obs {f w : ℕ} (hw : Odd w) (h : Odd f ∨ w % 8 ≠ 7) : ¬ Obstructed (2 ^ f * w) := by
  intro ho
  obtain ⟨h1, h2⟩ := obs_two_pow hw ho
  rcases h with h | h
  · exact (Nat.not_even_iff_odd.mpr h) h1
  · exact h h2

theorem odd_of_mod4 {u : ℕ} (h : u % 4 = 1) : Odd u := ⟨u / 4 * 2, by omega⟩

theorem mul_mod4 {u v : ℕ} (hu : u % 4 = 1) (hv : v % 4 = 1) : u * v % 4 = 1 := by
  rw [Nat.mul_mod, hu, hv]

theorem sq_mod8 {u : ℕ} (hu : Odd u) : u ^ 2 % 8 = 1 := by
  obtain ⟨k, rfl⟩ := hu
  have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  rw [this]
  obtain ⟨m, hm⟩ := Nat.even_mul_succ_self k
  rw [hm]; omega

/-- Sum of two numbers with the same exponent. -/
theorem sum_same {e x y : ℕ} (hx : x % 4 = 1) (hy : y % 4 = 1) :
    ∃ w, Odd w ∧ 2 ^ e * x + 2 ^ e * y = 2 ^ (e + 1) * w ∧ x + y = 2 * w := by
  obtain ⟨w, hw⟩ : ∃ w, x + y = 2 * w := ⟨(x + y) / 2, by omega⟩
  refine ⟨w, ⟨w / 2, by omega⟩, ?_, hw⟩
  rw [← mul_add, hw, pow_succ]; ring

/-- Sum of two numbers with exponents `e < e + d`. -/
theorem sum_lt {e d x y : ℕ} :
    2 ^ e * x + 2 ^ (e + d) * y = 2 ^ e * (x + 2 ^ d * y) := by
  rw [pow_add]; ring

theorem pow_dvd_pow_mul {a b w : ℕ} (h : a ≤ b) : 2 ^ a ∣ 2 ^ b * w :=
  Dvd.dvd.mul_right (pow_dvd_pow 2 h) w

section Core

variable (e u : Fin 4 → ℕ) (hu : ∀ k, u k % 4 = 1)
include hu

/-- Three odd numbers: the pivot and the pair are all odd. -/
theorem good_three {i j k : Fin 4} (hi : e i = 0) (hj : e j = 0) (hk : e k = 0) :
    Good e u i j k := by
  unfold Good
  rw [hi, hj, hk]
  simp only [pow_zero, one_mul, one_dvd, true_and]
  obtain ⟨w, hw, -, hs⟩ := sum_same (e := 0) (hu j) (hu k)
  rw [hs, show u i * (2 * w) = 2 ^ 1 * (u i * w) by ring]
  exact not_obs ((odd_of_mod4 (hu i)).mul hw) (Or.inl odd_one)

/-- An odd number `nᵢ` and three others with `e j ≤ e k ≤ e l`. -/
theorem good_one {i j k l : Fin 4} (hi : e i = 0) (hjk : e j ≤ e k)
    (hkl : e k ≤ e l) :
    Good e u i j k ∨ Good e u i j l ∨ Good e u i k l ∨ Good e u j k l := by
  have oi := odd_of_mod4 (hu i)
  have oj := odd_of_mod4 (hu j)
  -- the pivot `i` against a pair of different exponents `e b < e b + d`
  have lt_case : ∀ {b c : Fin 4} (d : ℕ), e c = e b + d → 1 ≤ d →
      (Odd (e b) ∨ (u i * (u b + 2 ^ d * u c)) % 8 ≠ 7) → Good e u i b c := by
    intro b c d hc hd h
    unfold Good
    rw [hi, hc, sum_lt]
    simp only [pow_zero, one_mul, one_dvd, true_and]
    rw [show u i * (2 ^ e b * (u b + 2 ^ d * u c)) = 2 ^ e b * (u i * (u b + 2 ^ d * u c)) by ring]
    have : Odd (u b + 2 ^ d * u c) := by
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd
      rw [show 2 ^ (1 + d') * u c = 2 * (2 ^ d' * u c) by ring]
      exact (odd_of_mod4 (hu b)).add_even (even_two_mul _)
    exact not_obs (oi.mul this) h
  -- the pivot `i` against a pair of equal exponents
  have eq_case : ∀ {b c : Fin 4} (w : ℕ), Odd w → e c = e b → u b + u c = 2 * w →
      (Even (e b) ∨ (u i * w) % 8 ≠ 7) → Good e u i b c := by
    intro b c w hw hc hs h
    unfold Good
    rw [hi, hc, ← mul_add, hs]
    simp only [pow_zero, one_mul, one_dvd, true_and]
    rw [show u i * (2 ^ e b * (2 * w)) = 2 ^ (e b + 1) * (u i * w) by ring]
    refine not_obs (oi.mul hw) ?_
    rcases h with h | h
    · exact Or.inl h.add_one
    · exact Or.inr h
  rcases Nat.lt_or_ge (e j) (e k) with hlt | hge
  · -- `e j < e k`
    obtain ⟨d, hd⟩ : ∃ d, e k = e j + d := ⟨e k - e j, by omega⟩
    rcases Nat.even_or_odd (e j) with hje | hjo
    swap
    · exact Or.inl (lt_case d hd (by omega) (Or.inl hjo))
    by_cases hd2 : 2 ≤ d
    · refine Or.inl (lt_case d hd (by omega) (Or.inr ?_))
      have h4 : 2 ^ d * u k % 4 = 0 := by
        obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd2
        rw [pow_add]; norm_num [Nat.mul_assoc, Nat.mul_mod_right]
      have : (u j + 2 ^ d * u k) % 4 = 1 := by have := hu j; omega
      have := mul_mod4 (hu i) this
      omega
    have hd1 : d = 1 := by omega
    subst hd1
    obtain ⟨d', hd'⟩ : ∃ d', e l = e j + d' := ⟨e l - e j, by omega⟩
    by_cases hd'2 : 2 ≤ d'
    · refine Or.inr (Or.inl (lt_case d' hd' (by omega) (Or.inr ?_)))
      have h4 : 2 ^ d' * u l % 4 = 0 := by
        obtain ⟨d'', rfl⟩ := Nat.exists_eq_add_of_le hd'2
        rw [pow_add]; norm_num [Nat.mul_assoc, Nat.mul_mod_right]
      have : (u j + 2 ^ d' * u l) % 4 = 1 := by have := hu j; omega
      have := mul_mod4 (hu i) this
      omega
    have hl : e l = e k := by omega
    have hik := mul_mod4 (hu i) (hu k)
    have hij := mul_mod4 (hu i) (hu j)
    by_cases h1 : u i * u j % 8 = 1
    · refine Or.inl (lt_case 1 hd le_rfl (Or.inr ?_))
      rw [pow_one, mul_add, ← mul_assoc, mul_comm (u i) 2, mul_assoc]
      omega
    have h5 : u i * u j % 8 = 5 := by omega
    obtain ⟨w, hw, -, hs⟩ := sum_same (e := 0) (hu k) (hu l)
    by_cases h7 : u i * w % 8 ≠ 7
    · exact Or.inr (Or.inr (Or.inl (eq_case w hw hl hs (Or.inr h7))))
    push Not at h7
    -- pivot `j` against `k, l`
    refine Or.inr (Or.inr (Or.inr ?_))
    unfold Good
    rw [hl, ← mul_add, hs]
    refine ⟨pow_dvd_pow_mul (by omega), ?_⟩
    rw [show 2 ^ e j * u j * (2 ^ e k * (2 * w)) = 2 ^ (e j + e k + 1) * (u j * w) by ring]
    refine not_obs (oj.mul hw) (Or.inr ?_)
    have e1 : u i ^ 2 * (u j * w) = (u i * u j) * (u i * w) := by ring
    have e2 := congrArg (· % 8) e1
    rw [Nat.mul_mod, sq_mod8 oi, Nat.mul_mod (u i * u j), h5, h7, one_mul, Nat.mod_mod] at e2
    omega
  · -- `e j = e k`
    have hjk' : e k = e j := by omega
    obtain ⟨w, hw, -, hs⟩ := sum_same (e := 0) (hu j) (hu k)
    rcases Nat.even_or_odd (e j) with hje | hjo
    · exact Or.inl (eq_case w hw hjk' hs (Or.inl hje))
    rcases Nat.lt_or_ge (e k) (e l) with hkl' | hkl'
    · obtain ⟨d, hd⟩ : ∃ d, e l = e j + d := ⟨e l - e j, by omega⟩
      exact Or.inr (Or.inl (lt_case d hd (by omega) (Or.inl hjo)))
    -- all three exponents equal and odd: pivot `j` against `k, l`
    have hl : e l = e k := by omega
    obtain ⟨w', hw', -, hs'⟩ := sum_same (e := 0) (hu k) (hu l)
    refine Or.inr (Or.inr (Or.inr ?_))
    unfold Good
    rw [hl, ← mul_add, hs']
    refine ⟨pow_dvd_pow_mul (by omega), ?_⟩
    rw [show 2 ^ e j * u j * (2 ^ e k * (2 * w')) = 2 ^ (e j + e k + 1) * (u j * w') by ring]
    refine not_obs (oj.mul hw') (Or.inl ?_)
    rw [hjk']
    exact (hjo.add_odd hjo).add_one

/-- Some integral mix is unobstructed, given distinct `i, j, k, l` with `e i = 0`. -/
theorem good_of_distinct {i j k l : Fin 4} (hi : e i = 0) (h1 : i ≠ j) (h2 : i ≠ k)
    (h3 : i ≠ l) (h4 : j ≠ k) (h5 : j ≠ l) (h6 : k ≠ l) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Good e u a b c := by
  have fin : ∀ {j k l : Fin 4}, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      e j ≤ e k → e k ≤ e l → ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Good e u a b c := by
    intro j k l h1 h2 h3 h4 h5 h6 hjk hkl
    rcases good_one e u hu hi hjk hkl with h | h | h | h
    · exact ⟨i, j, k, h1, h2, h4, h⟩
    · exact ⟨i, j, l, h1, h3, h5, h⟩
    · exact ⟨i, k, l, h2, h3, h6, h⟩
    · exact ⟨j, k, l, h4, h5, h6, h⟩
  rcases le_total (e j) (e k) with a | a <;> rcases le_total (e k) (e l) with b | b <;>
    rcases le_total (e j) (e l) with c | c
  all_goals first
    | exact fin h1 h2 h3 h4 h5 h6 a b
    | exact fin h1 h3 h2 h5 h4 h6.symm c (by omega)
    | exact fin h2 h1 h3 h4.symm h6 h5 (by omega) (by omega)
    | exact fin h2 h3 h1 h6 h4.symm h5.symm (by omega) (by omega)
    | exact fin h3 h1 h2 h5.symm h6.symm h4 (by omega) (by omega)
    | exact fin h3 h2 h1 h6.symm h5.symm h4.symm (by omega) (by omega)

/-- **The pair lemma.**  If the sum is odd, some integral mix is unobstructed. -/
theorem exists_good (hodd : Odd (∑ k, 2 ^ e k * u k)) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Good e u a b c := by
  obtain ⟨i, hi⟩ : ∃ i, e i = 0 := by
    by_contra h
    push Not at h
    apply Nat.not_even_iff_odd.mpr hodd
    refine Finset.even_sum _ fun k _ => ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.mpr (h k))
    rw [hm, pow_add, pow_one, mul_assoc]
    exact even_two_mul _
  fin_cases i
  · exact good_of_distinct e u hu (j := 1) (k := 2) (l := 3) hi
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact good_of_distinct e u hu (j := 0) (k := 2) (l := 3) hi
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact good_of_distinct e u hu (j := 0) (k := 1) (l := 3) hi
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact good_of_distinct e u hu (j := 0) (k := 1) (l := 2) hi
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end Core

end TwoLevel.Bounded
