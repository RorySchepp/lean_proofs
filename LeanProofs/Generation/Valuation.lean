import LeanProofs.Generation.RatKey

/-!
# 2-adic valuations and Gaussian integers

The 2-adic valuation on `ℚ`, Gaussian integers `gi a b = a + b·i` inside `GaussRat`, the
norms of `1 ± i`, and the arithmetic of `a² + b²` modulo powers of 2 (when it is divisible by
2 or 4, and the residue classes of the odd case).
-/

namespace GaussRat

theorem padicValRat_two : padicValRat 2 (2 : ℚ) = 1 := by
  simpa using padicValRat.self (p := 2) one_lt_two

theorem le_padicValRat_iff {n : ℤ} (hn : n ≠ 0) (k : ℕ) :
    (k : ℤ) ≤ padicValRat 2 n ↔ (2 : ℤ) ^ k ∣ n := by
  have := padicValInt_dvd_iff (p := 2) k n
  push_cast at this
  rw [padicValRat.of_int, this]
  simp [hn]

def gi (a b : ℤ) : GaussRat := ⟨a, b⟩

@[simp] theorem re_gi (a b : ℤ) : (gi a b).re = a := rfl
@[simp] theorem im_gi (a b : ℤ) : (gi a b).im = b := rfl

theorem norm_gi (a b : ℤ) : (gi a b).norm = ((a ^ 2 + b ^ 2 : ℤ) : ℚ) := by
  simp [norm_apply]

theorem one_sub_I_mul_gi (c d : ℤ) : (1 - I) * gi c d = gi (c + d) (d - c) := by
  ext <;> simp [I, gi]; ring

theorem norm_one_sub_I : (1 - I).norm = 2 := by
  simp [norm_apply, I]; norm_num

theorem norm_one_add_I : (1 + I).norm = 2 := by
  simp [norm_apply, I]; norm_num

theorem one_add_I_ne_zero : (1 + I) ≠ 0 := by
  intro h; have := congrArg norm h; rw [norm_one_add_I] at this; simp at this

theorem one_sub_I_ne_zero : (1 - I) ≠ 0 := by
  intro h; have := congrArg norm h; rw [norm_one_sub_I] at this; simp at this

theorem sq_add_sq_eq_two_mul_of_dvd {a b : ℤ} (h : (2 : ℤ) ∣ a ^ 2 + b ^ 2) :
    gi a b = (1 - I) * gi ((a - b) / 2) ((a + b) / 2) ∧
      a ^ 2 + b ^ 2 = 2 * (((a - b) / 2) ^ 2 + ((a + b) / 2) ^ 2) := by
  have hpar : (2 : ℤ) ∣ a - b := by
    rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
      rcases Int.even_or_odd b with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨k - l, by ring⟩
    · exfalso; obtain ⟨m, hm⟩ := h
      have : (k + k) ^ 2 + (2 * l + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * l ^ 2 + 2 * l) + 1 := by ring
      omega
    · exfalso; obtain ⟨m, hm⟩ := h
      have : (2 * k + 1) ^ 2 + (l + l) ^ 2 = 2 * (2 * k ^ 2 + 2 * l ^ 2 + 2 * k) + 1 := by ring
      omega
    · exact ⟨k - l, by ring⟩
  obtain ⟨c, hc⟩ := hpar
  have h1 : (a - b) / 2 = c := by omega
  have h2 : (a + b) / 2 = c + b := by omega
  rw [h1, h2, one_sub_I_mul_gi]
  refine ⟨?_, ?_⟩
  · congr 1 <;> omega
  · have : a = 2 * c + b := by omega
    subst this; ring

theorem two_pow_dvd_iff_exists (a b : ℤ) (k : ℕ) :
    (2 : ℤ) ^ k ∣ a ^ 2 + b ^ 2 ↔ ∃ c d : ℤ, gi a b = (1 - I) ^ k * gi c d := by
  constructor
  · induction k generalizing a b with
    | zero => intro _; exact ⟨a, b, by simp⟩
    | succ k ih =>
      intro h
      have h2 : (2 : ℤ) ∣ a ^ 2 + b ^ 2 := (dvd_pow_self 2 (Nat.succ_ne_zero k)).trans h
      obtain ⟨he, hn⟩ := sq_add_sq_eq_two_mul_of_dvd h2
      rw [hn, pow_succ'] at h
      obtain ⟨c, d, hcd⟩ := ih _ _ (Int.dvd_of_mul_dvd_mul_left two_ne_zero h)
      exact ⟨c, d, by rw [he, hcd, pow_succ']; ring⟩
  · rintro ⟨c, d, h⟩
    have hn := congrArg norm h
    rw [norm_mul, norm_gi, norm_gi, norm_pow, norm_one_sub_I] at hn
    exact ⟨c ^ 2 + d ^ 2, by exact_mod_cast hn⟩

theorem odd_class {a b : ℤ} (h : Odd (a ^ 2 + b ^ 2)) :
    (a ^ 2 + b ^ 2) % 4 = 1 ∧ ((Odd a ∧ Even b) ∨ (Even a ∧ Odd b)) := by
  rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
    rcases Int.even_or_odd b with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · exfalso
    obtain ⟨m, hm⟩ := h
    have : (k + k) ^ 2 + (l + l) ^ 2 = 2 * (2 * k ^ 2 + 2 * l ^ 2) := by ring
    omega
  · refine ⟨?_, Or.inr ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩⟩
    have : (k + k) ^ 2 + (2 * l + 1) ^ 2 = 4 * (k ^ 2 + l ^ 2 + l) + 1 := by ring
    omega
  · refine ⟨?_, Or.inl ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩⟩
    have : (2 * k + 1) ^ 2 + (l + l) ^ 2 = 4 * (k ^ 2 + l ^ 2 + k) + 1 := by ring
    omega
  · exfalso
    obtain ⟨m, hm⟩ := h
    have : (2 * k + 1) ^ 2 + (2 * l + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k + 2 * l ^ 2 + 2 * l + 1) := by
      ring
    omega

theorem even_of_four_dvd {a b : ℤ} (h : (4 : ℤ) ∣ a ^ 2 + b ^ 2) : Even a ∧ Even b := by
  rcases Int.even_or_odd a with ha | ⟨k, rfl⟩ <;> rcases Int.even_or_odd b with hb | ⟨l, rfl⟩
  · exact ⟨ha, hb⟩
  · exfalso
    obtain ⟨k, rfl⟩ := ha
    obtain ⟨m, hm⟩ := h
    have : (k + k) ^ 2 + (2 * l + 1) ^ 2 = 4 * (k ^ 2 + l ^ 2 + l) + 1 := by ring
    omega
  · exfalso
    obtain ⟨l, rfl⟩ := hb
    obtain ⟨m, hm⟩ := h
    have : (2 * k + 1) ^ 2 + (l + l) ^ 2 = 4 * (k ^ 2 + l ^ 2 + k) + 1 := by ring
    omega
  · exfalso
    obtain ⟨m, hm⟩ := h
    have : (2 * k + 1) ^ 2 + (2 * l + 1) ^ 2 = 4 * (k ^ 2 + k + l ^ 2 + l) + 2 := by ring
    omega

theorem odd_part_mod_four :
    ∀ (k : ℕ) {a b o : ℤ}, Odd o → a ^ 2 + b ^ 2 = 2 ^ k * o → o % 4 = 1
  | 0, a, b, o, ho, h => by
    rw [pow_zero, one_mul] at h
    rw [← h] at ho ⊢
    exact (odd_class ho).1
  | k + 1, a, b, o, ho, h => by
    have h2 : (2 : ℤ) ∣ a ^ 2 + b ^ 2 := ⟨2 ^ k * o, by rw [h]; ring⟩
    obtain ⟨-, hn⟩ := sq_add_sq_eq_two_mul_of_dvd h2
    have h' : (2 : ℤ) * (((a - b) / 2) ^ 2 + ((a + b) / 2) ^ 2) = 2 * (2 ^ k * o) := by
      rw [← hn, h, pow_succ']; ring
    exact odd_part_mod_four k ho (mul_left_cancel₀ two_ne_zero h')
end GaussRat
