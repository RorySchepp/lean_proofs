import Mathlib

/-!
# Legendre's theorem on ternary quadratic forms

`legendre_ternary`: let `a, b, c` be squarefree, pairwise coprime positive integers such that
`bc` is a square modulo every prime factor of `a`, `ac` is a square modulo every prime factor of
`b` and `-ab` is a square modulo every prime factor of `c`.  Then `a x² + b y² = c z²` has a
nontrivial integer solution.  (We also assume that `ab`, `bc`, `ac` are not squares, which only
excludes some cases with a coefficient pair equal to `1, 1`; it keeps the bounds strict.)

Proof (pigeonhole, after Holzer and Mordell).  For each prime `ℓ ∣ abc` the hypothesis gives a
linear form `L_ℓ` over `ℤ/ℓ` whose vanishing forces `ℓ ∣ a x² + b y² - c z²`.  The box
`0 ≤ x ≤ √(bc)`, `0 ≤ y ≤ √(ac)`, `0 ≤ z ≤ √(ab)` has more than `abc = ∏ ℓ` points, so two
of them have the same values of all `L_ℓ`; their difference `(x, y, z) ≠ 0` has
`abc ∣ v = a x² + b y² - c z²` and `-abc < v < 2abc`.  If `v = 0` we are done; if `v = abc`
then `(xz + by, yz - ax, z² + ab)` is a solution.
-/

namespace Ternary

/-- A squarefree square is `1`. -/
theorem eq_one_of_squarefree_of_isSquare {n : ℕ} (hn : Squarefree n) (hs : IsSquare n) :
    n = 1 := by
  obtain ⟨r, rfl⟩ := hs
  have := hn r dvd_rfl
  rw [Nat.isUnit_iff] at this
  subst this
  rfl

/-- Bounds from a non-square: if `|x| ≤ √n` and `n` is not a square, then `x² < n`. -/
theorem sq_lt_of_le_sqrt {n : ℕ} (hn : ¬ IsSquare n) {x : ℤ} (hx : x.natAbs ≤ Nat.sqrt n) :
    x ^ 2 < n := by
  have h1 : x.natAbs * x.natAbs ≤ n := (Nat.le_sqrt.mp hx)
  have h2 : x.natAbs * x.natAbs ≠ n := fun h => hn ⟨x.natAbs, h.symm⟩
  have h3 : x.natAbs * x.natAbs < n := lt_of_le_of_ne h1 h2
  have : (x.natAbs : ℤ) ^ 2 = x ^ 2 := Int.natAbs_sq x
  rw [← this]
  exact_mod_cast (by nlinarith : x.natAbs ^ 2 < n)

/-- If every prime factor of a squarefree `n` divides `v`, then `n ∣ v`. -/
theorem dvd_of_primes {n : ℕ} (hn : Squarefree n) {v : ℤ}
    (h : ∀ ℓ ∈ n.primeFactors, (ℓ : ℤ) ∣ v) : (n : ℤ) ∣ v := by
  rw [← Nat.prod_primeFactors_of_squarefree hn, Int.natCast_dvd]
  exact Finset.prod_primes_dvd _ (fun ℓ hℓ => (Nat.prime_of_mem_primeFactors hℓ).prime)
    fun ℓ hℓ => Int.natCast_dvd.mp (h ℓ hℓ)

section

variable {a b c : ℕ}

open Classical in
/-- The linear form at the prime `ℓ`. -/
noncomputable def lin (a b c ℓ : ℕ) (x y z : ℤ) : ZMod ℓ :=
  if hc : ℓ ∣ c ∧ IsSquare (-((a * b : ℕ) : ZMod ℓ)) then
    (a : ZMod ℓ) * x - hc.2.choose * y
  else if hb : ℓ ∣ b ∧ IsSquare ((a * c : ℕ) : ZMod ℓ) then
    (a : ZMod ℓ) * x - hb.2.choose * z
  else if ha : IsSquare ((b * c : ℕ) : ZMod ℓ) then
    (b : ZMod ℓ) * y - ha.choose * z
  else 0

theorem lin_sub (ℓ : ℕ) (x y z x' y' z' : ℤ) :
    lin a b c ℓ (x - x') (y - y') (z - z') = lin a b c ℓ x y z - lin a b c ℓ x' y' z' := by
  unfold lin
  split_ifs <;> push_cast <;> ring

theorem dvd_of_lin (hab : a.Coprime b) (_hbc : b.Coprime c) (hac : a.Coprime c)
    (hA : ∀ ℓ, ℓ.Prime → ℓ ∣ a → IsSquare ((b * c : ℕ) : ZMod ℓ))
    (hB : ∀ ℓ, ℓ.Prime → ℓ ∣ b → IsSquare ((a * c : ℕ) : ZMod ℓ))
    (hC : ∀ ℓ, ℓ.Prime → ℓ ∣ c → IsSquare (-((a * b : ℕ) : ZMod ℓ)))
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hdvd : ℓ ∣ a * b * c) {x y z : ℤ} (h0 : lin a b c ℓ x y z = 0) :
    (ℓ : ℤ) ∣ a * x ^ 2 + b * y ^ 2 - c * z ^ 2 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have nz : ∀ {d e : ℕ}, d.Coprime e → ℓ ∣ e → (d : ZMod ℓ) ≠ 0 := fun hde he hd => by
    rw [ZMod.natCast_eq_zero_iff] at hd
    exact hℓ.one_lt.ne' (Nat.dvd_one.mp (Nat.Coprime.gcd_eq_one hde ▸ Nat.dvd_gcd hd he))
  unfold lin at h0
  by_cases hc : ℓ ∣ c
  · have hsq := hC ℓ hℓ hc
    rw [dite_eq_left_of_eq_true (eq_true ⟨hc, hsq⟩)] at h0
    set r := (⟨hc, hsq⟩ : ℓ ∣ c ∧ _).2.choose
    have hr : -((a * b : ℕ) : ZMod ℓ) = r * r := (⟨hc, hsq⟩ : ℓ ∣ c ∧ _).2.choose_spec
    have hc0 : (c : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hc
    have ha0 := nz hac hc
    have hax : (a : ZMod ℓ) * x = r * y := sub_eq_zero.mp h0
    push_cast at hr
    have : (a : ZMod ℓ) * (a * x ^ 2 + b * y ^ 2) = 0 := by
      linear_combination (a * x + r * y) * hax - y ^ 2 * hr
    rw [hc0]
    simpa [ha0] using this
  rw [dite_eq_right_of_eq_false (eq_false (fun h => hc h.1))] at h0
  by_cases hb : ℓ ∣ b
  · have hsq := hB ℓ hℓ hb
    rw [dite_eq_left_of_eq_true (eq_true ⟨hb, hsq⟩)] at h0
    set s := (⟨hb, hsq⟩ : ℓ ∣ b ∧ _).2.choose
    have hs : ((a * c : ℕ) : ZMod ℓ) = s * s := (⟨hb, hsq⟩ : ℓ ∣ b ∧ _).2.choose_spec
    have hb0 : (b : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hb
    have ha0 := nz hab hb
    have hax : (a : ZMod ℓ) * x = s * z := sub_eq_zero.mp h0
    push_cast at hs
    have : (a : ZMod ℓ) * (a * x ^ 2 - c * z ^ 2) = 0 := by
      linear_combination (a * x + s * z) * hax - z ^ 2 * hs
    rw [hb0]
    simpa [ha0] using this
  rw [dite_eq_right_of_eq_false (eq_false (fun h => hb h.1))] at h0
  have ha : ℓ ∣ a := by
    rcases (Nat.Prime.dvd_mul hℓ).mp hdvd with h | h
    · rcases (Nat.Prime.dvd_mul hℓ).mp h with h | h
      · exact h
      · exact absurd h hb
    · exact absurd h hc
  have hsq := hA ℓ hℓ ha
  rw [dite_eq_left_of_eq_true (eq_true hsq)] at h0
  set t := hsq.choose
  have ht : ((b * c : ℕ) : ZMod ℓ) = t * t := hsq.choose_spec
  have ha0 : (a : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr ha
  have hb0 := nz hab.symm ha
  have hby : (b : ZMod ℓ) * y = t * z := sub_eq_zero.mp h0
  push_cast at ht
  have : (b : ZMod ℓ) * (b * y ^ 2 - c * z ^ 2) = 0 := by
    linear_combination (b * y + t * z) * hby - z ^ 2 * ht
  rw [ha0]
  simpa [hb0] using this

/-- **Legendre's theorem** on `a x² + b y² = c z²`. -/
theorem legendre_ternary (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c)
    (hab : a.Coprime b) (hbc : b.Coprime c) (hac : a.Coprime c)
    (hA : ∀ ℓ, ℓ.Prime → ℓ ∣ a → IsSquare ((b * c : ℕ) : ZMod ℓ))
    (hB : ∀ ℓ, ℓ.Prime → ℓ ∣ b → IsSquare ((a * c : ℕ) : ZMod ℓ))
    (hC : ∀ ℓ, ℓ.Prime → ℓ ∣ c → IsSquare (-((a * b : ℕ) : ZMod ℓ)))
    (hnab : ¬ IsSquare (a * b)) (hnbc : ¬ IsSquare (b * c)) (hnac : ¬ IsSquare (a * c)) :
    ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = c * z ^ 2 := by
  classical
  set n := a * b * c with hn
  have hsq : Squarefree n :=
    Nat.squarefree_mul_iff.mpr ⟨Nat.Coprime.mul_left hac hbc,
      Nat.squarefree_mul_iff.mpr ⟨hab, ha, hb⟩, hc⟩
  set X := Nat.sqrt (b * c)
  set Y := Nat.sqrt (a * c)
  set Z := Nat.sqrt (a * b)
  set P := n.primeFactors
  have : ∀ ℓ : P, NeZero (ℓ : ℕ) := fun ℓ => ⟨(Nat.prime_of_mem_primeFactors ℓ.2).ne_zero⟩
  let f : ℕ × ℕ × ℕ → ((ℓ : P) → ZMod ℓ) := fun d ℓ => lin a b c ℓ d.1 d.2.1 d.2.2
  set s := Finset.range (X + 1) ×ˢ Finset.range (Y + 1) ×ˢ Finset.range (Z + 1)
  have hcard : (Finset.univ : Finset ((ℓ : P) → ZMod ℓ)).card < s.card := by
    rw [Finset.card_univ, Fintype.card_pi]
    simp only [ZMod.card]
    rw [Finset.prod_coe_sort P (fun ℓ => ℓ), Nat.prod_primeFactors_of_squarefree hsq]
    simp only [s, Finset.card_product, Finset.card_range]
    have hX : b * c < (X + 1) * (X + 1) := Nat.lt_succ_sqrt _
    have hY : a * c < (Y + 1) * (Y + 1) := Nat.lt_succ_sqrt _
    have hZ : a * b < (Z + 1) * (Z + 1) := Nat.lt_succ_sqrt _
    have : n * n < ((X + 1) * ((Y + 1) * (Z + 1))) * ((X + 1) * ((Y + 1) * (Z + 1))) := by
      calc n * n = (b * c) * ((a * c) * (a * b)) := by rw [hn]; ring
        _ < ((X + 1) * (X + 1)) * (((Y + 1) * (Y + 1)) * ((Z + 1) * (Z + 1))) :=
          Nat.mul_lt_mul'' hX (Nat.mul_lt_mul'' hY hZ)
        _ = _ := by ring
    exact Nat.mul_self_lt_mul_self_iff.mp this
  obtain ⟨d₁, hd₁, d₂, hd₂, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := f) (fun _ _ => Finset.mem_univ _)
  simp only [s, Finset.mem_product, Finset.mem_range] at hd₁ hd₂
  set x : ℤ := (d₁.1 : ℤ) - d₂.1
  set y : ℤ := (d₁.2.1 : ℤ) - d₂.2.1
  set z : ℤ := (d₁.2.2 : ℤ) - d₂.2.2
  have hx : x.natAbs ≤ X := by omega
  have hy : y.natAbs ≤ Y := by omega
  have hz : z.natAbs ≤ Z := by omega
  have hxyz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    obtain ⟨h1, h2, h3⟩ := h
    ext <;> omega
  set v : ℤ := a * x ^ 2 + b * y ^ 2 - c * z ^ 2 with hv
  have hdv : (n : ℤ) ∣ v := by
    refine dvd_of_primes hsq fun ℓ hℓ => ?_
    have h := congrFun hfeq ⟨ℓ, hℓ⟩
    simp only [f] at h
    refine dvd_of_lin hab hbc hac hA hB hC (Nat.prime_of_mem_primeFactors hℓ)
      (Nat.dvd_of_mem_primeFactors hℓ) ?_
    rw [lin_sub, h, sub_self]
  have ha0 : (0 : ℤ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha.ne_zero
  have hb0 : (0 : ℤ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb.ne_zero
  have hc0 : (0 : ℤ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc.ne_zero
  have bx : x ^ 2 < ((b * c : ℕ) : ℤ) := sq_lt_of_le_sqrt hnbc hx
  have byy : y ^ 2 < ((a * c : ℕ) : ℤ) := sq_lt_of_le_sqrt hnac hy
  have bz : z ^ 2 < ((a * b : ℕ) : ℤ) := sq_lt_of_le_sqrt hnab hz
  push_cast at bx byy bz
  have hnZ : (n : ℤ) = a * b * c := by rw [hn]; push_cast; ring
  obtain ⟨k, hk⟩ := hdv
  have e1 := mul_lt_mul_of_pos_left bz hc0
  have e2 := mul_lt_mul_of_pos_left bx ha0
  have e3 := mul_lt_mul_of_pos_left byy hb0
  have e4 := mul_nonneg ha0.le (sq_nonneg x)
  have e5 := mul_nonneg hb0.le (sq_nonneg y)
  have e6 := mul_nonneg hc0.le (sq_nonneg z)
  have hlo : -(n : ℤ) < v := by
    rw [hv, hnZ]; linear_combination e1 + e4 + e5
  have hhi : v < 2 * (n : ℤ) := by
    rw [hv, hnZ]; linear_combination e2 + e3 + e6
  have hn0 : (0 : ℤ) < n := by rw [hnZ]; positivity
  have hk01 : k = 0 ∨ k = 1 := by
    rw [hk] at hlo hhi
    have h1 : -1 < k := by
      by_contra h
      have : (n : ℤ) * k ≤ n * (-1) := mul_le_mul_of_nonneg_left (by omega) hn0.le
      linarith
    have h2 : k < 2 := by
      by_contra h
      have : (n : ℤ) * 2 ≤ n * k := mul_le_mul_of_nonneg_left (by omega) hn0.le
      linarith
    omega
  rcases hk01 with rfl | rfl
  · exact ⟨x, y, z, hxyz, by linarith [show v = 0 by simpa using hk]⟩
  · refine ⟨x * z + b * y, y * z - a * x, z ^ 2 + a * b, Or.inr (Or.inr ?_), ?_⟩
    · positivity
    · have hv1 : a * x ^ 2 + b * y ^ 2 - c * z ^ 2 = a * b * c := by rw [← hv, hk, hnZ, mul_one]
      linear_combination (z ^ 2 + a * b) * hv1

end

end Ternary
