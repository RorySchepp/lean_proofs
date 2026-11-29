import LeanProofs.Key.Statement

/-!
# KEY, arithmetic part: the certificate `R` exists

We prove that for every positive rational `N`, either `N` is a norm from `ℚ(i)` or there is a
rational `R` with `R`, `R - 1` and `N (R + 1)` all norms (`exists_cert`).  The only input that is
not proved here is the **Hasse–Minkowski theorem** for diagonal quaternary forms over `ℚ`,
passed as the explicit hypothesis `HasseMinkowski4` (a published theorem, Hasse 1923; it is not
in Mathlib).  Dirichlet's theorem on primes in progressions and the two-square theorem come from
Mathlib.

Outline (Steps 4–6 of the proof sketch):

* replace `N` by an odd positive integer `m` in the same class modulo norms;
* Dirichlet gives a prime `q ≡ 2m² - 1 (mod 8m)`; then `q ≡ 1 (mod 8)`, `m ∣ q + 1`, and
  `q = |ε|²` is a norm;
* with `c = (q + 3)² - 8`, the form `s² + c h² - m u² - m v²` has a nontrivial zero over `ℝ`
  and over every `ℚ_p` (Hensel's lemma), hence over `ℚ` by Hasse–Minkowski;
* `h ≠ 0` because `m` is not a norm, and the line `σ = (λ + t i) ε`, `λ = (1 - q)/(2q)`,
  `t = s/(2qh)` gives `R = |σ|² + 1`.
-/

namespace GaussRat

namespace Key

open Polynomial

/-- **Hasse–Minkowski theorem** for diagonal quaternary quadratic forms over `ℚ` (assumed): a form
`∑ aᵢ xᵢ²` with nonzero rational coefficients that has a nontrivial zero over `ℝ` and over every
`ℚ_p` has a nontrivial zero over `ℚ`. -/
def HasseMinkowski4 : Prop :=
  ∀ a : Fin 4 → ℚ, (∀ i, a i ≠ 0) →
    (∃ x : Fin 4 → ℝ, x ≠ 0 ∧ ∑ i, (a i : ℝ) * x i ^ 2 = 0) →
    (∀ (p : ℕ) [Fact p.Prime], ∃ x : Fin 4 → ℚ_[p], x ≠ 0 ∧ ∑ i, (a i : ℚ_[p]) * x i ^ 2 = 0) →
    ∃ x : Fin 4 → ℚ, x ≠ 0 ∧ ∑ i, a i * x i ^ 2 = 0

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

/-! ## Hensel's lemma for square roots -/

theorem exists_sq_eq (p : ℕ) [Fact p.Prime] (a b : ℤ)
    (h : ‖((a ^ 2 - b : ℤ) : ℤ_[p])‖ < ‖((2 * a : ℤ) : ℤ_[p])‖ ^ 2) :
    ∃ s : ℤ_[p], s ^ 2 = (b : ℤ_[p]) := by
  set F : Polynomial ℤ_[p] := X ^ 2 - C (b : ℤ_[p]) with hF_def
  have hF : F.aeval (a : ℤ_[p]) = ((a ^ 2 - b : ℤ) : ℤ_[p]) := by simp [hF_def]
  have hF' : (derivative F).aeval (a : ℤ_[p]) = ((2 * a : ℤ) : ℤ_[p]) := by
    simp [hF_def]; norm_num
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := F) (a := (a : ℤ_[p])) (by rw [hF, hF']; exact h)
  refine ⟨z, ?_⟩
  simp [hF_def] at hz
  linear_combination hz

theorem norm_int_eq_one {p : ℕ} [Fact p.Prime] {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    ‖(a : ℤ_[p])‖ = 1 :=
  le_antisymm (PadicInt.norm_le_one _)
    (not_lt.mp fun h => ha ((PadicInt.norm_int_lt_one_iff_dvd a).mp h))

theorem exists_sq_eq_odd (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (a b : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (hab : (p : ℤ) ∣ a ^ 2 - b) : ∃ s : ℤ_[p], s ^ 2 = (b : ℤ_[p]) := by
  refine exists_sq_eq p a b ?_
  have h2a : ¬ (p : ℤ) ∣ 2 * a := by
    intro h
    rcases (Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out)).dvd_or_dvd h with h | h
    · have : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h
      have := hp.out.two_le
      omega
    · exact ha h
  rw [norm_int_eq_one h2a, one_pow]
  exact (PadicInt.norm_int_lt_one_iff_dvd _).mpr hab

theorem exists_sq_eq_two (a b : ℤ) (ha : Odd a) (h8 : (8 : ℤ) ∣ a ^ 2 - b) :
    ∃ s : ℤ_[2], s ^ 2 = (b : ℤ_[2]) := by
  refine exists_sq_eq 2 a b ?_
  have ha' : ¬ ((2 : ℕ) : ℤ) ∣ a := by
    rw [Nat.cast_ofNat]; exact Int.not_even_iff_odd.mpr ha ∘ (even_iff_two_dvd.mpr)
  have h1 : ‖((2 * a : ℤ) : ℤ_[2])‖ = 1 / 2 := by
    rw [Int.cast_mul, _root_.norm_mul, norm_int_eq_one ha', mul_one]
    have := PadicInt.norm_p (p := 2)
    simpa using this
  have h2 : ‖((a ^ 2 - b : ℤ) : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-(3 : ℕ) : ℤ) :=
    PadicInt.norm_int_le_pow_iff_dvd.mpr (by norm_num; exact h8)
  rw [h1]
  calc _ ≤ (2 : ℝ) ^ (-(3 : ℕ) : ℤ) := by exact_mod_cast h2
    _ < (1 / 2) ^ 2 := by norm_num

/-! ## The quaternary form and its local zeros -/

/-- The coefficients of `s² + c h² - m u² - m v²`. -/
def coef (c : ℤ) (m : ℕ) : Fin 4 → ℚ := ![1, (c : ℚ), -(m : ℚ), -(m : ℚ)]

theorem coef_sum {K : Type*} [Field K] [CharZero K] (c : ℤ) (m : ℕ) (x : Fin 4 → K) :
    ∑ i, ((coef c m i : ℚ) : K) * x i ^ 2 =
      x 0 ^ 2 + (c : K) * x 1 ^ 2 - (m : K) * x 2 ^ 2 - (m : K) * x 3 ^ 2 := by
  simp [coef, Fin.sum_univ_four]; ring

/-- From a `p`-adic integer square root, a `p`-adic zero `(s, h, u, v)` with integer `h, u, v`. -/
theorem padic_zero {p : ℕ} [Fact p.Prime] (c : ℤ) (m : ℕ) (h u v : ℤ)
    (s : ℤ_[p]) (hs : s ^ 2 = (m * (u ^ 2 + v ^ 2) - c * h ^ 2 : ℤ))
    (hne : s ≠ 0 ∨ h ≠ 0 ∨ u ≠ 0) :
    ∃ x : Fin 4 → ℚ_[p], x ≠ 0 ∧ ∑ i, ((coef c m i : ℚ) : ℚ_[p]) * x i ^ 2 = 0 := by
  refine ⟨![(s : ℚ_[p]), h, u, v], ?_, ?_⟩
  · intro hx
    have h0 := congrFun hx 0
    have h1 := congrFun hx 1
    have h2 := congrFun hx 2
    simp at h0 h1 h2
    rcases hne with hne | hne | hne
    · exact hne (by exact_mod_cast h0)
    · exact hne h1
    · exact hne h2
  · rw [coef_sum]
    have : ((s ^ 2 : ℤ_[p]) : ℚ_[p]) = ((m * (u ^ 2 + v ^ 2) - c * h ^ 2 : ℤ) : ℚ_[p]) := by
      rw [hs]; simp
    simp only [PadicInt.coe_pow] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [this]
    push_cast
    ring

section Local

variable {m : ℕ} (hm : Odd m) {j : ℤ} (hmq : (m : ℤ) ∣ 8 * j + 2)
include hm hmq

/-- `c = (q + 3)² - 8` for `q = 8 j + 1`. -/
theorem local_zero (p : ℕ) [hp : Fact p.Prime] :
    ∃ x : Fin 4 → ℚ_[p], x ≠ 0 ∧
      ∑ i, ((coef (64 * j ^ 2 + 64 * j + 8) m i : ℚ) : ℚ_[p]) * x i ^ 2 = 0 := by
  set c : ℤ := 64 * j ^ 2 + 64 * j + 8 with hc
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨t, ht⟩ : ∃ t : ℕ, m = 8 * t + m % 8 := ⟨m / 8, (Nat.div_add_mod m 8).symm⟩
    have hodd : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by
      obtain ⟨r, rfl⟩ := hm; omega
    have hmt : (m : ℤ) = 8 * t + (m % 8 : ℕ) := by exact_mod_cast ht
    rcases hodd with h | h | h | h <;> rw [h] at hmt <;> push_cast at hmt
    · -- `m ≡ 1`: `s² = m`
      obtain ⟨s, hs⟩ := exists_sq_eq_two 1 m odd_one ⟨-t, by rw [hmt]; ring⟩
      exact padic_zero c m 0 1 0 s (by rw [hs]; push_cast; ring) (by norm_num)
    · -- `m ≡ 3`: `(2s)² = 4m - c`
      obtain ⟨s, hs⟩ := exists_sq_eq_two 1 (m + 2 - 4 * (2 * j + 1) ^ 2) odd_one
        ⟨2 * j ^ 2 + 2 * j - t, by rw [hmt]; ring⟩
      refine padic_zero c m 1 2 0 (2 * s) ?_ (by norm_num)
      rw [mul_pow, hs, hc]; push_cast; ring
    · -- `m ≡ 5`: `s² = 5m`
      obtain ⟨s, hs⟩ := exists_sq_eq_two 1 (5 * m) odd_one ⟨-5 * t - 3, by rw [hmt]; ring⟩
      exact padic_zero c m 0 1 2 s (by rw [hs]; push_cast; ring) (by norm_num)
    · -- `m ≡ 7`: `(2s)² = 20m - c`
      obtain ⟨s, hs⟩ := exists_sq_eq_two 1 (5 * m + 2 - 4 * (2 * j + 1) ^ 2) odd_one
        ⟨2 * j ^ 2 + 2 * j - 5 * t - 4, by rw [hmt]; ring⟩
      refine padic_zero c m 1 2 4 (2 * s) ?_ (by norm_num)
      rw [mul_pow, hs, hc]; push_cast; ring
  by_cases hpm : (p : ℤ) ∣ m
  · -- `p ∣ m`: `s² = -c`, lifting the root `2` of `s² + c ≡ s² - 4`
    obtain ⟨s, hs⟩ := exists_sq_eq_odd p hp2 2 (-c) (by
      intro h
      have : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h
      have := hp.out.two_le
      omega) (by
      have : (2 : ℤ) ^ 2 - -c = (8 * j + 2) * (8 * j + 6) := by rw [hc]; ring
      rw [this]
      exact (hpm.trans hmq).mul_right _)
    exact padic_zero c m 1 0 0 s (by rw [hs]; push_cast; ring) (by norm_num)
  · -- `p ∤ m`: choose `u² + v² ≡ 1/m (mod p)` and lift `s² = m (u² + v²)`
    have hmp : ((m : ℤ) : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    obtain ⟨u, v, huv⟩ := ZMod.sq_add_sq p ((m : ZMod p)⁻¹)
    have hdiv : (p : ℤ) ∣ 1 ^ 2 - m * ((u.val : ℤ) ^ 2 + (v.val : ℤ) ^ 2) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id', id, huv]
      have : (m : ZMod p) ≠ 0 := by simpa using hmp
      rw [mul_inv_cancel₀ this]; ring
    obtain ⟨s, hs⟩ := exists_sq_eq_odd p hp2 1 (m * ((u.val : ℤ) ^ 2 + (v.val : ℤ) ^ 2)) (by
      intro h
      have := Int.le_of_dvd (by norm_num) h
      have := hp.out.two_le
      omega) hdiv
    refine padic_zero c m 0 u.val v.val s (by rw [hs]; push_cast; ring) (Or.inl ?_)
    rintro rfl
    rw [zero_pow two_ne_zero, eq_comm, Int.cast_eq_zero] at hs
    rw [hs] at hdiv
    exact hp.out.one_lt.ne' (by simpa using Int.eq_one_of_dvd_one (by positivity) hdiv)

end Local

/-! ## The certificate -/

theorem exists_cert (hHM : HasseMinkowski4) {N : ℚ} (hN : 0 < N) :
    IsNorm N ∨ ∃ R : ℚ, IsNorm R ∧ IsNorm (R - 1) ∧ IsNorm (N * (R + 1)) := by
  by_cases hNn : IsNorm N
  · exact Or.inl hNn
  right
  obtain ⟨m, hm, hNm⟩ := exists_odd_class hN
  have hm0 : 0 < m := hm.pos
  have hmQ : (0 : ℚ) < m := by exact_mod_cast hm0
  have hmn : ¬ IsNorm (m : ℚ) := fun h => hNn (by
    have := hNm.div h; rwa [mul_div_cancel_right₀ _ hmQ.ne'] at this)
  -- Dirichlet: a prime `q ≡ 2m² - 1 (mod 8m)`
  obtain ⟨r, hr⟩ := hm
  have hcop : IsCoprime (2 * (m : ℤ) ^ 2 - 1) ((8 * m : ℕ) : ℤ) := by
    push_cast
    apply IsCoprime.mul_right
    · exact ⟨1, -(r ^ 2 + r), by rw [hr]; push_cast; ring⟩
    · exact ⟨-1, 2 * m, by ring⟩
  obtain ⟨q, -, hq, hqmod⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by positivity) hcop
  obtain ⟨k, hk⟩ := hqmod.dvd
  push_cast at hk
  set j : ℤ := r ^ 2 + r - m * k with hj
  have hrZ : (m : ℤ) = 2 * r + 1 := by exact_mod_cast hr
  have hq8 : (q : ℤ) = 8 * j + 1 := by
    rw [hj]; linear_combination -hk + 2 * ((m : ℤ) + 2 * r + 1) * hrZ
  have hmq : (m : ℤ) ∣ 8 * j + 2 := ⟨2 * m - 8 * k, by linear_combination -hq8 - hk⟩
  have hq4 : q % 4 ≠ 3 := by omega
  have := Fact.mk hq
  obtain ⟨x₀, y₀, hxy⟩ := Nat.Prime.sq_add_sq hq4
  set ε : GaussRat := ⟨x₀, y₀⟩
  have hε : ε.norm = q := by
    rw [norm_apply]; show (x₀ : ℚ) ^ 2 + (y₀ : ℚ) ^ 2 = q; exact_mod_cast hxy
  have hqQ : (q : ℚ) = 8 * j + 1 := by exact_mod_cast hq8
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  -- the quaternary form `s² + c h² - m u² - m v²`
  set c : ℤ := 64 * j ^ 2 + 64 * j + 8 with hc
  have hcpos : 0 < c := by rw [hc]; nlinarith [sq_nonneg (2 * j + 1)]
  obtain ⟨x, hx0, hx⟩ := hHM (coef c m)
    (by
      intro i; fin_cases i <;> simp [coef] <;> first | exact hcpos.ne' | exact hm0.ne')
    ⟨![Real.sqrt m, 0, 1, 0], fun h => by simpa using congrFun h 2, by
      rw [coef_sum]; simp [Real.sq_sqrt (Nat.cast_nonneg m)]⟩
    (fun p _ => local_zero ⟨r, hr⟩ hmq p)
  simp only [coef, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hx
  have hx1 : x 1 ≠ 0 := by
    intro h1
    rw [h1] at hx
    by_cases h23 : x 2 ^ 2 + x 3 ^ 2 = 0
    · have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
      have h3 : x 3 = 0 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
      have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
      exact hx0 (funext fun i => by fin_cases i <;> simp [h0, h1, h2, h3])
    · apply hmn
      have : (m : ℚ) = x 0 ^ 2 / (x 2 ^ 2 + x 3 ^ 2) := by
        field_simp; linarith
      rw [this]
      exact (isNorm_sq _).div (isNorm_sum_sq _ _)
  -- the line of solutions
  set lam : ℚ := (1 - q) / (2 * q)
  set t : ℚ := x 0 / (2 * q * x 1)
  set σ : GaussRat := ⟨lam, t⟩ * ε
  have hσ : σ.norm = (lam ^ 2 + t ^ 2) * q := by
    show (⟨lam, t⟩ * ε : GaussRat).norm = _
    rw [GaussRat.norm_mul, hε, norm_apply]
  refine ⟨σ.norm + 1, ⟨σ + ε, ?_⟩, ⟨σ, by ring⟩, ?_⟩
  · have : σ + ε = ⟨lam + 1, t⟩ * ε := by
      simp only [σ]; ext <;> simp <;> ring
    rw [this, norm_mul, hε, norm_apply, hσ]
    simp only [lam]
    field_simp
    ring
  · have hmR : IsNorm (m * (σ.norm + 1 + 1)) := by
      have hc' : (c : ℚ) = q ^ 2 + 6 * q + 1 := by rw [hqQ, hc]; push_cast; ring
      have e1 : (lam ^ 2 + t ^ 2) * q + 1 + 1 = (x 0 ^ 2 + c * x 1 ^ 2) / (4 * q * x 1 ^ 2) := by
        simp only [lam, t]; rw [hc']; field_simp; ring
      have e2 : x 0 ^ 2 + c * x 1 ^ 2 = m * (x 2 ^ 2 + x 3 ^ 2) := by linear_combination hx
      refine ⟨⟨m * x 2, m * x 3⟩ / (⟨2 * x 1, 0⟩ * ε), ?_⟩
      rw [norm_div, GaussRat.norm_mul, hε, norm_apply, norm_apply, hσ, e1, e2]
      field_simp
      ring
    have : N * (σ.norm + 1 + 1) = (N * m) * (m * (σ.norm + 1 + 1)) / (m : ℚ) ^ 2 := by
      field_simp
    rw [this]
    exact (hNm.mul hmR).div (isNorm_sq _)

/-- **KEY**, assuming Legendre's three-square theorem (for two-level generation of `U₃`) and the
Hasse–Minkowski theorem for quaternary forms. -/
theorem key (hL : Legendre) (hHM : HasseMinkowski4) {N : ℚ} (hN : 0 < N) : KeyStatement N :=
  key_of_cert hL hN (exists_cert hHM hN)


end Key

end GaussRat
