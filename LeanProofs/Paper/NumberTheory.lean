import LeanProofs.Paper.Tools
import LeanProofs.Relations.Pack
import LeanProofs.Generation.Reduce
import LeanProofs.ThreeSquares.Legendre
import LeanProofs.Key.Global

/-!
# Appendix A: number theory (the interface)

The paper quotes these results from its companion note; here each is proved (from the
repository's number theory: Lagrange's four-square theorem, Legendre's three-square theorem
`GaussRat.legendre`, and the certificate `GaussRat.Key.exists_cert`).

* Definition 4.1 (exceptional numbers): `ExceptionalNat`, `Exceptional`.
* Theorem A.1 (Lagrange) `lagrange`.
* Lemma A.2 `owd_iff`, `owd_mul_sq`, `exceptional_iff_key`, `exceptional_mul_sq`.
* Corollary A.3 (three rational squares) `threesq`.
* Lemma A.4 `twosq_odd`, `twosq_even`, `twosq_odd_part`.
* Lemma A.5 (parity) `parity`.
* Proposition A.6 (a vector for a `v`-bridge) `bridgevec`.
-/

namespace Paper

open GaussRat

/-- **Definition 4.1.**  A positive integer is *exceptional* if it is `4^e (8t + 7)`. -/
def ExceptionalNat (m : ℕ) : Prop := ∃ e t : ℕ, m = 4 ^ e * (8 * t + 7)

theorem exceptionalNat_iff (m : ℕ) : ExceptionalNat m ↔ Obstructed m := Iff.rfl

theorem ExceptionalNat.ne_zero {m : ℕ} (h : ExceptionalNat m) : m ≠ 0 := by
  obtain ⟨e, t, rfl⟩ := h; positivity

/-- **Definition 4.1.**  A rational `r > 0` is *exceptional* if `r d²` is an exceptional integer
for an integer `d ≥ 1` with `r d² ∈ ℤ`. -/
def Exceptional (r : ℚ) : Prop := ∃ d : ℕ, 1 ≤ d ∧ ∃ m : ℕ, r * (d : ℚ) ^ 2 = m ∧ ExceptionalNat m

/-- **Theorem A.1 (Lagrange).**  Every rational `m ≥ 0` is `‖α‖² + ‖β‖²` with `α, β ∈ K`. -/
theorem lagrange {m : ℚ} (hm : 0 ≤ m) : ∃ α β : K, α.norm + β.norm = m := exists_two_norms hm

/-- **Lemma A.2**, first part: `n ≥ 1` is exceptional iff `ord₂ n` is even and its odd part is
`≡ 7 (mod 8)`. -/
theorem owd_iff {n k o : ℕ} (ho : Odd o) (hn : n = 2 ^ k * o) :
    ExceptionalNat n ↔ Even k ∧ o % 8 = 7 :=
  obstructed_iff_two_pow ho hn

/-- **Lemma A.2**, second part: if `a s² = b t²` (`a, s, t ≥ 1`) then `a` is exceptional iff `b`
is. -/
theorem owd_mul_sq {a b s t : ℕ} (ha : a ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0)
    (h : a * s ^ 2 = b * t ^ 2) : ExceptionalNat a ↔ ExceptionalNat b :=
  obstructed_mul_sq_iff ha hs ht h

/-- **Lemma A.2**, consequence: whether `r > 0` is exceptional does not depend on `d`; it is
decided by the integer `key r = r · den(r)²`. -/
theorem exceptional_iff_key {r : ℚ} (hr : 0 < r) : Exceptional r ↔ ExceptionalNat (key r) := by
  have hden : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  constructor
  · rintro ⟨d, hd, m, hm, hO⟩
    refine (owd_mul_sq hO.ne_zero r.den_ne_zero (by omega : d ≠ 0) ?_).mp hO
    have : ((m * r.den ^ 2 : ℕ) : ℚ) = ((key r * d ^ 2 : ℕ) : ℚ) := by
      push_cast; rw [← hm, key_cast hr.le]; ring
    exact_mod_cast this
  · intro h
    exact ⟨r.den, Nat.one_le_iff_ne_zero.mpr r.den_ne_zero, key r, (key_cast hr.le).symm, h⟩

/-- **Lemma A.2**, consequence: multiplying `r` by a rational square does not change whether it
is exceptional. -/
theorem exceptional_mul_sq {r c : ℚ} (hr : 0 < r) (hc : c ≠ 0) :
    Exceptional (c ^ 2 * r) ↔ Exceptional r := by
  rw [exceptional_iff_key (by positivity), exceptional_iff_key hr]
  exact obstructed_key_mul_sq hr hc

/-- **Corollary A.3 (three rational squares).**  A rational `r > 0` that is not exceptional is
`X² + Y² + Z²` with `X, Y, Z ∈ ℚ`. -/
theorem threesq {r : ℚ} (hr : 0 < r) (h : ¬ Exceptional r) :
    ∃ X Y Z : ℚ, r = X ^ 2 + Y ^ 2 + Z ^ 2 :=
  exists_rat_three_sq legendre hr (by rwa [exceptional_iff_key hr] at h)

/-- **Lemma A.4 (i).**  If `a² + b²` is odd, exactly one of `a, b` is odd and
`a² + b² ≡ 1 (mod 4)`. -/
theorem twosq_odd {a b : ℤ} (h : Odd (a ^ 2 + b ^ 2)) :
    ((Odd a ∧ Even b) ∨ (Even a ∧ Odd b)) ∧ (a ^ 2 + b ^ 2) % 4 = 1 :=
  ⟨(odd_class h).2, (odd_class h).1⟩

/-- **Lemma A.4 (ii).**  If `2 ∣ a² + b²` then `a ≡ b (mod 2)` and
`a + b i = (1 - i)((a - b)/2 + i (a + b)/2)`, the second factor having norm `(a² + b²)/2`. -/
theorem twosq_even {a b : ℤ} (h : 2 ∣ a ^ 2 + b ^ 2) :
    ∃ c d : ℤ, a - b = 2 * c ∧ a + b = 2 * d ∧
      (⟨a, b⟩ : K) = (1 - I) * ⟨c, d⟩ ∧ a ^ 2 + b ^ 2 = 2 * (c ^ 2 + d ^ 2) := by
  have hab : Even (a - b) := by
    rcases Int.even_or_odd a with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;>
      rcases Int.even_or_odd b with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨k - l, by ring⟩
    · exfalso; obtain ⟨m, hm⟩ := h
      have : (k + k) ^ 2 + (2 * l + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * l ^ 2 + 2 * l) + 1 := by ring
      omega
    · exfalso; obtain ⟨m, hm⟩ := h
      have : (2 * k + 1) ^ 2 + (l + l) ^ 2 = 2 * (2 * k ^ 2 + 2 * k + 2 * l ^ 2) + 1 := by ring
      omega
    · exact ⟨k - l, by ring⟩
  obtain ⟨c, hc⟩ := hab
  refine ⟨c, c + b, by omega, by omega, ?_, ?_⟩
  · have ha : (a : ℚ) = c + (c + b) := by
      have : (a : ℚ) - b = c + c := by exact_mod_cast hc
      linarith
    ext <;> simp [ha] <;> ring
  · have ha : a = 2 * c + b := by omega
    subst ha; ring

/-- **Lemma A.4 (iii).**  The odd part of a nonzero `a² + b²` is `≡ 1 (mod 4)`. -/
theorem twosq_odd_part {a b o : ℤ} (k : ℕ) (ho : Odd o) (h : a ^ 2 + b ^ 2 = 2 ^ k * o) :
    o % 4 = 1 :=
  odd_part_mod_four k ho h

/-- **Lemma A.5 (parity).**  Let `m₁, m₂, m₃ ≥ 1` be sums of two integer squares, not all even,
with `m₁(m₂ + m₃)`, `m₂(m₁ + m₃)`, `m₃(m₁ + m₂)` all exceptional.  Then exactly two of them are
odd. -/
theorem parity {m₁ m₂ m₃ : ℕ} (h₁ : IsSumTwoSq m₁) (h₂ : IsSumTwoSq m₂) (h₃ : IsSumTwoSq m₃)
    (p₁ : m₁ ≠ 0) (p₂ : m₂ ≠ 0) (p₃ : m₃ ≠ 0) (hodd : Odd m₁ ∨ Odd m₂ ∨ Odd m₃)
    (o₁ : ExceptionalNat (m₁ * (m₂ + m₃))) (o₂ : ExceptionalNat (m₂ * (m₁ + m₃)))
    (o₃ : ExceptionalNat (m₃ * (m₁ + m₂))) :
    (Odd m₁ ∧ Odd m₂ ∧ Even m₃) ∨ (Odd m₁ ∧ Even m₂ ∧ Odd m₃) ∨
      (Even m₁ ∧ Odd m₂ ∧ Odd m₃) :=
  parity_two_odd h₁ h₂ h₃ p₁ p₂ p₃ hodd o₁ o₂ o₃

theorem mem_NN_iff_isNorm (q : ℚ) : q ∈ NN ↔ Key.IsNorm q := Iff.rfl

/-- **Proposition A.6 (a vector for a `v`-bridge).**  If `ν > 0` is rational and not in `NN`,
there are `y₀, y₁, y₂ ∈ K` with `‖y₀‖² + ‖y₁‖² + ‖y₂‖² = 1`, `ν(1 - ‖y₀‖²) ∈ NN` and
`ν(1 - ‖y₁‖²) ∈ NN`. -/
theorem bridgevec {ν : ℚ} (hν : 0 < ν) (hNN : ν ∉ NN) :
    ∃ y₀ y₁ y₂ : K, y₀.norm + y₁.norm + y₂.norm = 1 ∧ ν * (1 - y₀.norm) ∈ NN ∧
      ν * (1 - y₁.norm) ∈ NN := by
  rcases Key.exists_cert hν with h | ⟨R, ⟨ρ, hρ⟩, ⟨ζ, hζ⟩, ⟨σ, hσ⟩⟩
  · exact absurd h hNN
  -- `R ≥ 1`, so `ρ ≠ 0`
  have hR : 1 ≤ R := by have := norm_nonneg ζ; linarith
  have hρ0 : ρ ≠ 0 := by
    rintro rfl; rw [norm_zero] at hρ; linarith
  have hρn : ρ.norm ≠ 0 := norm_ne_zero.mpr hρ0
  set y : K := ζ / ((1 + I) * ρ)
  have hy : y.norm = (R - 1) / (2 * R) := by
    simp only [y, norm_div, norm_mul, norm_one_add_I, hρ, hζ]
  refine ⟨y, y, 1 / ρ, ?_, ?_, ?_⟩
  · rw [hy, norm_div, norm_one, hρ]
    field_simp
    ring
  all_goals
    refine ⟨σ / ((1 + I) * ρ), ?_⟩
    rw [norm_div, norm_mul, norm_one_add_I, hσ, hρ, hy]
    field_simp
    ring

end Paper
