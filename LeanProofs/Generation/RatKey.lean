import LeanProofs.Generation.Squares
import LeanProofs.GaussRat.Basic

/-!
# Sums of squares of rationals

`key r = |num r| · den r` reduces questions about rational sums of squares to natural
numbers.  The main facts: the obstruction is invariant under multiplying by nonzero squares
(`obstructed_key_mul_sq`), norms of Gaussian rationals are rational sums of two squares, and
`2 r` is a sum of two squares iff `r` is.
-/

namespace GaussRat

def key (r : ℚ) : ℕ := r.num.natAbs * r.den

def IsRatSumTwoSq (r : ℚ) : Prop := ∃ a b : ℚ, r = a ^ 2 + b ^ 2

theorem key_cast {r : ℚ} (hr : 0 ≤ r) : (key r : ℚ) = r * (r.den : ℚ) ^ 2 := by
  have hn : (0 : ℚ) ≤ (r.num : ℚ) := Int.cast_nonneg (Rat.num_nonneg.mpr hr)
  simp only [key, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg hn]
  rw [← Rat.mul_den_eq_num]
  ring

theorem key_pos {r : ℚ} (hr : 0 < r) : 0 < key r :=
  Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hr.ne')) r.den_pos

theorem key_ne_zero {r : ℚ} (hr : 0 < r) : key r ≠ 0 := (key_pos hr).ne'

theorem key_natCast (n : ℕ) : key n = n := by
  simp [key]

theorem key_mul_sq_rel {r c : ℚ} (hr : 0 ≤ r) :
    key (c ^ 2 * r) * (r.den * c.den) ^ 2 = key r * (c.num.natAbs * (c ^ 2 * r).den) ^ 2 := by
  have h1 := key_cast (r := c ^ 2 * r) (by positivity)
  have h2 := key_cast hr
  have hc : ((c.num.natAbs : ℕ) : ℚ) ^ 2 = c ^ 2 * (c.den : ℚ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, ← Rat.mul_den_eq_num]; ring
  have : ((key (c ^ 2 * r) * (r.den * c.den) ^ 2 : ℕ) : ℚ) =
      ((key r * (c.num.natAbs * (c ^ 2 * r).den) ^ 2 : ℕ) : ℚ) := by
    push_cast
    rw [h1, h2, mul_pow _ ((c ^ 2 * r).den : ℚ), hc]
    ring
  exact_mod_cast this

theorem two_pow_mul_odd_inj {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    ∀ k l : ℕ, 2 ^ k * a = 2 ^ l * b → k = l ∧ a = b
  | 0, 0, h => ⟨rfl, by simpa using h⟩
  | 0, l + 1, h => by
    exfalso
    rw [pow_succ', pow_zero, one_mul, mul_assoc] at h
    exact (Nat.not_even_iff_odd.mpr ha) ⟨2 ^ l * b, by omega⟩
  | k + 1, 0, h => by
    exfalso
    rw [pow_succ', pow_zero, one_mul, mul_assoc] at h
    exact (Nat.not_even_iff_odd.mpr hb) ⟨2 ^ k * a, by omega⟩
  | k + 1, l + 1, h => by
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at h
    obtain ⟨h1, h2⟩ := two_pow_mul_odd_inj ha hb k l (by omega)
    exact ⟨by rw [h1], h2⟩

theorem obstructed_iff_two_pow {n k o : ℕ} (ho : Odd o) (hn : n = 2 ^ k * o) :
    Obstructed n ↔ Even k ∧ o % 8 = 7 := by
  constructor
  · rintro ⟨e, t, he⟩
    have h4 : (4 : ℕ) ^ e = 2 ^ (2 * e) := by rw [pow_mul]; norm_num
    rw [hn, h4] at he
    obtain ⟨h1, h2⟩ := two_pow_mul_odd_inj ho ⟨4 * t + 3, by ring⟩ k (2 * e) he
    exact ⟨⟨e, by omega⟩, by omega⟩
  · rintro ⟨⟨r, hr⟩, h7⟩
    refine ⟨r, o / 8, ?_⟩
    rw [hn, hr, ← two_mul, pow_mul]
    norm_num
    omega

theorem odd_sq_mod_eight {u : ℕ} (hu : Odd u) : u ^ 2 % 8 = 1 := by
  obtain ⟨w, rfl⟩ := hu
  obtain ⟨v, hv⟩ := Nat.even_mul_succ_self w
  have : (2 * w + 1) ^ 2 = 4 * (w * (w + 1)) + 1 := by ring
  rw [this, hv]
  omega

theorem obstructed_mul_sq_iff {a b s t : ℕ} (ha : a ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (h : a * s ^ 2 = b * t ^ 2) : Obstructed a ↔ Obstructed b := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp only [zero_mul, mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at h
    tauto
  obtain ⟨k, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd ha
  obtain ⟨l, p, hp, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hb
  obtain ⟨i, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hs
  obtain ⟨j, w, hw, rfl⟩ := Nat.exists_eq_two_pow_mul_odd ht
  have e1 : 2 ^ k * o * (2 ^ i * u) ^ 2 = 2 ^ (k + 2 * i) * (o * u ^ 2) := by ring
  have e2 : 2 ^ l * p * (2 ^ j * w) ^ 2 = 2 ^ (l + 2 * j) * (p * w ^ 2) := by ring
  rw [e1, e2] at h
  obtain ⟨h1, h2⟩ := two_pow_mul_odd_inj (ho.mul (hu.pow)) (hp.mul (hw.pow)) _ _ h
  rw [obstructed_iff_two_pow ho rfl, obstructed_iff_two_pow hp rfl]
  have hu8 := odd_sq_mod_eight hu
  have hw8 := odd_sq_mod_eight hw
  have m1 : o * u ^ 2 % 8 = o % 8 := by rw [Nat.mul_mod, hu8]; simp
  have m2 : p * w ^ 2 % 8 = p % 8 := by rw [Nat.mul_mod, hw8]; simp
  rw [h2] at m1
  rw [Nat.even_iff, Nat.even_iff]
  omega

theorem isRatSumTwoSq_norm (w : GaussRat) : IsRatSumTwoSq w.norm :=
  ⟨w.re, w.im, norm_apply w⟩

theorem isRatSumTwoSq_two_mul {r : ℚ} : IsRatSumTwoSq (2 * r) ↔ IsRatSumTwoSq r := by
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨(a + b) / 2, (a - b) / 2, by linear_combination h / 2⟩
  · rintro ⟨a, b, h⟩
    exact ⟨a + b, a - b, by rw [h]; ring⟩

theorem obstructed_key_mul_sq {r c : ℚ} (hr : 0 < r) (hc : c ≠ 0) :
    Obstructed (key (c ^ 2 * r)) ↔ Obstructed (key r) :=
  obstructed_mul_sq_iff (key_ne_zero (by positivity))
    (Nat.mul_ne_zero r.den_ne_zero c.den_ne_zero)
    (Nat.mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hc)) (c ^ 2 * r).den_ne_zero)
    (key_mul_sq_rel hr.le)

end GaussRat
