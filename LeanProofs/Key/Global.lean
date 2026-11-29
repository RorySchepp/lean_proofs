import LeanProofs.Key.Arithmetic
import LeanProofs.Key.Ternary

/-!
# A rational zero of `s² + c h² - m u² - m v²` without Hasse–Minkowski

For `m` odd with `m ∣ 8j + 2` and `c = 64 j² + 64 j + 8 = (8j + 4)² - 8`, we find a nontrivial
rational zero of `s² + c h² - m u² - m v²` (`global_zero`).  This replaces the appeal to the
Hasse–Minkowski theorem.

Write `c = f² c₀` and `m = g² m₀` with `c₀, m₀` squarefree; then `c₀ = 2 c₁` with `c₁` odd
(since `c = 8 · odd`), and `m₀`, `c₀` are coprime (since `c ≡ -4 (mod m)`).  By Dirichlet choose a
prime `p` with `p ≡ m₀ (mod c₁)` and `p ≡ 1` or `5 (mod 8)`, according to the Jacobi symbol
`(m₀ / c₁)`, so that `-c₀` is a square mod `p` (quadratic reciprocity).  Then Legendre's theorem
(`Ternary.legendre_ternary`) solves `x² + c₀ y² = m₀ p z²`, and with `p = α² + β²` the vector
`(x, y/f, α z/g, β z/g)` is a zero of the quaternary form.
-/

namespace GaussRat

namespace Key

/-- `f² c₀ = 8 D` with `D` odd forces `c₀` to be even. -/
theorem even_of_sq_mul {f c₀ : ℕ} {D : ℤ} (hD : Odd D) (h : ((f ^ 2 * c₀ : ℕ) : ℤ) = 8 * D) :
    Even c₀ := by
  by_contra hc
  rw [Nat.not_even_iff_odd] at hc
  have hK : Odd (c₀ : ℤ) := by exact_mod_cast hc
  push_cast at h
  generalize (f : ℤ) = F at h
  generalize (c₀ : ℤ) = K at h hK
  have evF : ∀ {F : ℤ} {E : ℤ}, F ^ 2 * K = 2 * E → Even F := fun {F E} h' => by
    rcases Int.even_mul.mp (show Even (F ^ 2 * K) from ⟨E, by linarith⟩) with h'' | h''
    · exact (Int.even_pow.mp h'').1
    · exact absurd h'' (Int.not_even_iff_odd.mpr hK)
  obtain ⟨F₁, rfl⟩ := evF (F := F) (E := 4 * D) (by linarith)
  have h1 : F₁ ^ 2 * K = 2 * D :=
    Int.eq_of_mul_eq_mul_left (by norm_num : (4 : ℤ) ≠ 0) (by linear_combination h)
  obtain ⟨F₂, rfl⟩ := evF h1
  have h2 : D = 2 * (F₂ ^ 2 * K) :=
    Int.eq_of_mul_eq_mul_left (by norm_num : (2 : ℤ) ≠ 0) (by linear_combination -h1)
  exact Int.not_even_iff_odd.mpr hD ⟨F₂ ^ 2 * K, by rw [h2]; ring⟩

theorem isSquare_zmod_two (x : ZMod 2) : IsSquare x := by
  fin_cases x
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

section Global

variable {m : ℕ} (hm : Odd m) {j : ℤ} (hmq : (m : ℤ) ∣ 8 * j + 2)
include hm hmq

/-- **A global zero**, from Dirichlet, quadratic reciprocity and Legendre's theorem. -/
theorem global_zero :
    ∃ x : Fin 4 → ℚ, x ≠ 0 ∧ ∑ i, coef (64 * j ^ 2 + 64 * j + 8) m i * x i ^ 2 = 0 := by
  set cZ : ℤ := 64 * j ^ 2 + 64 * j + 8 with hcZ
  have hcZpos : 0 < cZ := by rw [hcZ]; rcases le_or_gt 0 j with h | h <;> nlinarith
  set C : ℕ := cZ.toNat with hC
  have hCZ : (C : ℤ) = cZ := Int.toNat_of_nonneg hcZpos.le
  have hCpos : 0 < C := by omega
  have hm0 : 0 < m := hm.pos
  -- squarefree parts
  obtain ⟨c₀, f, hc₀pos, hfpos, hCf, hc₀sq⟩ := Nat.sq_mul_squarefree_of_pos hCpos
  obtain ⟨m₀, g, hm₀pos, hgpos, hmg, hm₀sq⟩ := Nat.sq_mul_squarefree_of_pos hm0
  have hc₀ev : Even c₀ := even_of_sq_mul (D := 8 * j ^ 2 + 8 * j + 1) ⟨4 * j ^ 2 + 4 * j, by ring⟩
    (by rw [hCf, hCZ, hcZ]; ring)
  obtain ⟨c₁, hc₁⟩ := hc₀ev
  have hc₀2 : c₀ = 2 * c₁ := by omega
  have hc₁odd : Odd c₁ := by
    rcases Nat.even_or_odd c₁ with ⟨d, hd⟩ | h
    · exfalso
      have := hc₀sq 2 ⟨d, by omega⟩
      simp at this
    · exact h
  -- `m` and `c` are coprime: `c ≡ -4 (mod m)`
  have hcm4 : (m : ℤ) ∣ cZ + 4 := by
    obtain ⟨e, he⟩ := hmq
    exact ⟨e * (8 * j + 6), by rw [hcZ]; linear_combination (8 * j + 6) * he⟩
  have hmodd : Odd m := hm
  have hcop : Nat.Coprime m C := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨ℓ, hℓ, hℓd⟩ := Nat.exists_prime_and_dvd hne
    have hℓm : ℓ ∣ m := hℓd.trans (Nat.gcd_dvd_left _ _)
    have hℓC : ℓ ∣ C := hℓd.trans (Nat.gcd_dvd_right _ _)
    have h4 : (ℓ : ℤ) ∣ 4 := by
      have h1 : (ℓ : ℤ) ∣ cZ + 4 := (Int.natCast_dvd_natCast.mpr hℓm).trans hcm4
      have h2 : (ℓ : ℤ) ∣ cZ := hCZ ▸ Int.natCast_dvd_natCast.mpr hℓC
      have := dvd_sub h1 h2
      simpa using this
    have hℓ4 : ℓ ∣ 4 := by exact_mod_cast h4
    have hℓ2 : ℓ = 2 := by
      have := (Nat.Prime.dvd_mul hℓ).mp (show ℓ ∣ 2 * 2 by simpa using hℓ4)
      rcases this with h | h <;> exact (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h
    rw [hℓ2] at hℓm
    exact (Nat.not_even_iff_odd.mpr hmodd) (even_iff_two_dvd.mpr hℓm)
  have hm₀m : m₀ ∣ m := ⟨g ^ 2, by rw [← hmg]; ring⟩
  have hc₀C : c₀ ∣ C := ⟨f ^ 2, by rw [← hCf]; ring⟩
  have hcop₀ : Nat.Coprime m₀ c₀ := (hcop.coprime_dvd_left hm₀m).coprime_dvd_right hc₀C
  have hcop₁ : Nat.Coprime m₀ c₁ := hcop₀.coprime_dvd_right ⟨2, by omega⟩
  have hm₀odd : Odd m₀ := Odd.of_dvd_nat hmodd hm₀m
  -- the Jacobi symbol `(m₀ / c₁)` and the residue class of `p`
  have hJ : jacobiSym m₀ c₁ = 1 ∨ jacobiSym m₀ c₁ = -1 :=
    jacobiSym.eq_one_or_neg_one (by simpa [Int.gcd_natCast_natCast] using hcop₁)
  set ρ : ℕ := if jacobiSym m₀ c₁ = 1 then 1 else 5 with hρ
  have hρ8 : ρ % 8 = 1 ∨ ρ % 8 = 5 := by rw [hρ]; split_ifs <;> simp
  have h8c : Nat.Coprime 8 c₁ := by
    have : Nat.Coprime 2 c₁ := (Nat.coprime_two_left).mpr hc₁odd
    simpa using Nat.Coprime.pow_left 3 this
  obtain ⟨a, ha8, hac⟩ := Nat.chineseRemainder h8c ρ m₀
  have hacop : IsCoprime (a : ℤ) ((8 * c₁ : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    refine Nat.Coprime.mul_right ?_ ?_
    · rw [Nat.Coprime, ha8.gcd_eq, hρ]; split_ifs <;> norm_num
    · rw [Nat.Coprime, hac.gcd_eq]; exact hcop₁
  -- Dirichlet
  obtain ⟨p, hpgt, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_zmodEq (m * C)
    (by have : 0 < c₁ := hc₁odd.pos; positivity) hacop
  have := Fact.mk hp
  have hpa' : p ≡ a [MOD 8 * c₁] := Int.natCast_modEq_iff.mp (by exact_mod_cast hpa)
  have hp8 : p ≡ ρ [MOD 8] := (hpa'.of_mul_right c₁).trans ha8
  have hpc : p ≡ m₀ [MOD c₁] := (hpa'.of_mul_left 8).trans hac
  have hmC : m₀ * c₀ ≤ m * C := Nat.mul_le_mul (Nat.le_of_dvd hm0 hm₀m) (Nat.le_of_dvd hCpos hc₀C)
  have hpm₀ : ¬ p ∣ m₀ := fun h => by
    have := Nat.le_of_dvd hm₀pos h
    nlinarith [Nat.mul_le_mul_left m₀ (show 1 ≤ c₀ from hc₀pos)]
  have hpc₀ : ¬ p ∣ c₀ := fun h => by
    have := Nat.le_of_dvd hc₀pos h
    nlinarith [Nat.mul_le_mul_right c₀ (show 1 ≤ m₀ from hm₀pos)]
  have hp4 : p % 4 = 1 := by
    have := hp8; unfold Nat.ModEq at this; omega
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  -- `-c₀` is a square mod `p`
  have hsqp : IsSquare ((-(c₀ : ℤ) : ℤ) : ZMod p) := by
    have hne : ((-(c₀ : ℤ) : ℤ) : ZMod p) ≠ 0 := by
      push_cast
      rw [neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
      exact hpc₀
    rw [← legendreSym.eq_one_iff p hne, jacobiSym.legendreSym.to_jacobiSym,
      show (-(c₀ : ℤ)) = -1 * (2 * c₁) by rw [hc₀2]; push_cast; ring, jacobiSym.mul_left,
      jacobiSym.mul_left, jacobiSym.at_neg_one hpodd, jacobiSym.at_two hpodd,
      ZMod.χ₄_nat_one_mod_four hp4,
      show ((c₁ : ℕ) : ℤ) = (c₁ : ℤ) from rfl,
      jacobiSym.quadratic_reciprocity_one_mod_four' hc₁odd hp4, jacobiSym.mod_left,
      show ((p : ℤ) % (c₁ : ℕ)) = ((m₀ : ℤ) % (c₁ : ℕ)) by exact_mod_cast hpc, ← jacobiSym.mod_left,
      ZMod.χ₈_nat_eq_if_mod_eight]
    have hp2 : p % 2 = 1 := by omega
    unfold Nat.ModEq at hp8
    rw [hρ] at hp8
    rcases hJ with h | h <;> simp only [h, ↓reduceIte] at hp8 ⊢ <;> simp [hp2, hp8]
  -- Legendre's theorem for `x² + c₀ y² = m₀ p z²`
  have hcopm₀p : Nat.Coprime m₀ p :=
    Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm₀)
  have hsqm₀p : Squarefree (m₀ * p) :=
    Nat.squarefree_mul_iff.mpr ⟨hcopm₀p, hm₀sq, hp.prime.squarefree⟩
  have hcopc₀p : Nat.Coprime c₀ (m₀ * p) :=
    Nat.Coprime.mul_right hcop₀.symm
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpc₀))
  have hc₁pos : 0 < c₁ := hc₁odd.pos
  have hc₀1 : c₀ ≠ 1 := by omega
  have hp1 : 1 < p := hp.one_lt
  have two_of_dvd_four : ∀ {ℓ : ℕ}, ℓ.Prime → ℓ ∣ 4 → ℓ = 2 := fun hℓ h4 => by
    have := (Nat.Prime.dvd_mul hℓ).mp (show _ ∣ 2 * 2 by simpa using h4)
    rcases this with h | h <;> exact (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h
  have hB : ∀ ℓ, ℓ.Prime → ℓ ∣ c₀ → IsSquare (((1 * (m₀ * p) : ℕ)) : ZMod ℓ) := by
    intro ℓ hℓ hℓc
    by_cases hℓ2 : ℓ = 2
    · subst hℓ2; exact isSquare_zmod_two _
    · have hℓc₁ : ℓ ∣ c₁ := by
        rw [hc₀2] at hℓc
        exact ((Nat.Prime.dvd_mul hℓ).mp hℓc).resolve_left
          (fun h => hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp h))
      have hpm : (p : ZMod ℓ) = m₀ :=
        (ZMod.natCast_eq_natCast_iff p m₀ ℓ).mpr (Nat.ModEq.of_dvd hℓc₁ hpc)
      exact ⟨(m₀ : ZMod ℓ), by push_cast; rw [hpm]; ring⟩
  have hC : ∀ ℓ, ℓ.Prime → ℓ ∣ m₀ * p → IsSquare (-((1 * c₀ : ℕ) : ZMod ℓ)) := by
    intro ℓ hℓ hℓd
    have := Fact.mk hℓ
    rcases (Nat.Prime.dvd_mul hℓ).mp hℓd with hℓm₀ | hℓp
    · have hℓm : ℓ ∣ m := hℓm₀.trans hm₀m
      have hC4 : (C : ZMod ℓ) = -4 := by
        have h1 : ((cZ + 4 : ℤ) : ZMod ℓ) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
            ((Int.natCast_dvd_natCast.mpr hℓm).trans hcm4)
        rw [← hCZ] at h1
        push_cast at h1
        linear_combination h1
      have hf0 : (f : ZMod ℓ) ≠ 0 := by
        intro h0
        have h1 : (C : ZMod ℓ) = 0 := by rw [← hCf]; push_cast; rw [h0]; ring
        rw [h1] at hC4
        have h4 : ((4 : ℕ) : ZMod ℓ) = 0 := by push_cast; linear_combination hC4
        rw [ZMod.natCast_eq_zero_iff] at h4
        have := two_of_dvd_four hℓ h4
        subst this
        exact (Nat.not_even_iff_odd.mpr hmodd) (even_iff_two_dvd.mpr hℓm)
      have hCf' : (f : ZMod ℓ) ^ 2 * c₀ = -4 := by rw [← hC4, ← hCf]; push_cast; ring
      refine ⟨2 * (f : ZMod ℓ)⁻¹, ?_⟩
      push_cast
      field_simp
      linear_combination -hCf'
    · have hℓp' : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓ hp).mp hℓp
      subst hℓp'
      simpa using hsqp
  obtain ⟨x, y, z, hne, hxyz⟩ := Ternary.legendre_ternary (a := 1) (b := c₀) (c := m₀ * p)
    squarefree_one hc₀sq hsqm₀p (Nat.coprime_one_left _) hcopc₀p (Nat.coprime_one_left _)
    (fun ℓ hℓ h => absurd (Nat.le_of_dvd one_pos h) (by have := hℓ.two_le; omega)) hB hC
    (by rw [one_mul]; intro h; exact hc₀1 (Ternary.eq_one_of_squarefree_of_isSquare hc₀sq h))
    (fun h => hc₀1 (Nat.eq_one_of_mul_eq_one_right (Ternary.eq_one_of_squarefree_of_isSquare
      (Nat.squarefree_mul_iff.mpr ⟨hcopc₀p, hc₀sq, hsqm₀p⟩) h)))
    (fun h => by
      rw [one_mul] at h
      have := Nat.eq_one_of_mul_eq_one_left (Ternary.eq_one_of_squarefree_of_isSquare hsqm₀p h)
      omega)
  -- the rational zero
  obtain ⟨α, β, hαβ⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  push_cast at hxyz
  rw [one_mul] at hxyz
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨rfl, rfl⟩ := h
    have hz : z ≠ 0 := by tauto
    have : (m₀ : ℤ) * p * z ^ 2 = 0 := by linarith
    have hm₀p : (0 : ℤ) < m₀ * p := by positivity
    have : z ^ 2 = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hm₀p.ne'
      · exact h
    exact hz (pow_eq_zero_iff two_ne_zero |>.mp this)
  have hf : (f : ℚ) ≠ 0 := by exact_mod_cast hfpos.ne'
  have hg : (g : ℚ) ≠ 0 := by exact_mod_cast hgpos.ne'
  refine ⟨![(x : ℚ), (y : ℚ) / f, (α : ℚ) * z / g, (β : ℚ) * z / g], ?_, ?_⟩
  · intro h
    rcases hxy with h' | h'
    · have := congrFun h 0
      simp at this
      exact h' this
    · have := congrFun h 1
      simp [hf] at this
      exact h' this
  · have hsum := coef_sum (K := ℚ) cZ m ![(x : ℚ), (y : ℚ) / f, (α : ℚ) * z / g, (β : ℚ) * z / g]
    simp only [Rat.cast_id] at hsum
    rw [hsum]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hcQ : (cZ : ℚ) = f ^ 2 * c₀ := by
      rw [← hCZ]; push_cast; exact_mod_cast hCf.symm
    have hmQ : (m : ℚ) = g ^ 2 * m₀ := by exact_mod_cast hmg.symm
    have hpQ : (α : ℚ) ^ 2 + β ^ 2 = p := by exact_mod_cast hαβ
    have hxyzQ : (x : ℚ) ^ 2 + c₀ * y ^ 2 = m₀ * p * z ^ 2 := by exact_mod_cast hxyz
    rw [hcQ, hmQ, ← hpQ] at *
    field_simp
    linear_combination hxyzQ

end Global

/-! ## The certificate -/

theorem exists_cert {N : ℚ} (hN : 0 < N) :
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
  obtain ⟨x, hx0, hx⟩ := global_zero ⟨r, hr⟩ hmq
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

/-- **KEY**, assuming Legendre's three-square theorem (for two-level generation of `U₃`). -/
theorem key (hL : Legendre) {N : ℚ} (hN : 0 < N) : KeyStatement N :=
  key_of_cert hL hN (exists_cert hN)


end Key

end GaussRat
