import LeanProofs.Key.Geometry

/-!
# KEY: statement, and its proof from an arithmetic certificate

`KeyStatement N`: for the hermitian form `⟨N, 1, 1⟩` on `ℚ(i)³` (Gram matrix `gram N`), every
unitary is a product of unitaries supported on two of the three coordinates, i.e. of elements of
`U(span{e₁,e₂})`, `U(span{ω',e₁})`, `U(span{ω',e₂})` with `ω' = e 0`.

`key_of_cert` proves it when `N` is a norm (a sum of two rational squares) or when there is a
rational `R` with `R`, `R - 1` and `N (R + 1)` all norms (Lemma 3 of the proof sketch).  The
proof conjugates by an explicit isometry `T` from `⟨1, 1/N, 1/N⟩` to the standard form and
applies `closure_eq_of_path`.
-/

namespace GaussRat

namespace Key

open Matrix

local notation "U3" => unitaryGroup (Fin 3) GaussRat

/-- `q` is a norm from `ℚ(i)`, i.e. a sum of two rational squares. -/
def IsNorm (q : ℚ) : Prop := ∃ z : GaussRat, z.norm = q

/-- The Gram matrix of `⟨N, 1, 1⟩`. -/
def gram (N : ℚ) : Mat 3 := diagonal ![(N : GaussRat), 1, 1]

/-- `M` is unitary for the hermitian form `⟨N, 1, 1⟩`. -/
def IsGUnitary (N : ℚ) (M : Mat 3) : Prop := Mᴴ * gram N * M = gram N

/-- The generators in KEY: `⟨N,1,1⟩`-unitaries supported on two of the three coordinates. -/
def keyGens (N : ℚ) : Set (Mat 3) :=
  {M | IsGUnitary N M ∧ (SupportedOn M {1, 2} ∨ SupportedOn M {0, 2} ∨ SupportedOn M {0, 1})}

/-- **KEY** for `N`: the generators generate the unitary group of `⟨N, 1, 1⟩`. -/
def KeyStatement (N : ℚ) : Prop :=
  ∀ M : Mat 3, IsGUnitary N M → M ∈ Submonoid.closure (keyGens N)

/-! ## Generators are the `⟨N,1,1⟩`-unitaries fixing a basis vector -/

theorem gram_apply (N : ℚ) (i j : Fin 3) :
    gram N i j = if i = j then ![(N : GaussRat), 1, 1] i else 0 := by
  simp [gram, diagonal_apply]

theorem supportedOn_of_fixes {N : ℚ} (hN : N ≠ 0) {M : Mat 3} (hM : IsGUnitary N M) {j : Fin 3}
    (hj : M *ᵥ e j = e j) : SupportedOn M (Finset.univ.erase j) := by
  have hcol : ∀ i, M i j = if i = j then 1 else 0 := by
    intro i
    have := congrFun hj i
    rw [mulVec_single_one] at this
    simpa [Pi.single_apply] using this
  have hrow : ∀ k, M j k = if j = k then 1 else 0 := by
    intro k
    have h := congrFun (congrFun hM j) k
    simp only [Matrix.mul_apply, conjTranspose_apply, gram_apply, Fin.sum_univ_three] at h
    have hN' : (N : GaussRat) ≠ 0 := by exact_mod_cast hN
    fin_cases j <;> fin_cases k <;> simp_all
  intro a b hab
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hab
  rcases hab with rfl | rfl
  · rw [hrow, Matrix.one_apply]
  · rw [hcol, Matrix.one_apply]

theorem mem_keyGens_iff {N : ℚ} (hN : N ≠ 0) {M : Mat 3} :
    M ∈ keyGens N ↔ IsGUnitary N M ∧ ∃ j, M *ᵥ e j = e j := by
  constructor
  · rintro ⟨hM, h | h | h⟩
    · exact ⟨hM, 0, h.mulVec_single (by decide) 1⟩
    · exact ⟨hM, 1, h.mulVec_single (by decide) 1⟩
    · exact ⟨hM, 2, h.mulVec_single (by decide) 1⟩
  · rintro ⟨hM, j, hj⟩
    refine ⟨hM, ?_⟩
    have := supportedOn_of_fixes hN hM hj
    fin_cases j
    · exact Or.inl this
    · exact Or.inr (Or.inl this)
    · exact Or.inr (Or.inr this)

/-! ## The isometry `T` -/

section Transport

variable (N : ℚ) (a b : GaussRat)

/-- `T e₀ = e₀`, `T e₁ = (0, a, b)`, `T e₂ = (0, -b̄, ā)`. -/
def tMat : Mat 3 := !![1, 0, 0; 0, a, -star b; 0, b, star a]

/-- The inverse of `tMat` when `|a|² + |b|² = 1/N`. -/
def tInv : Mat 3 := !![1, 0, 0; 0, (N : GaussRat) * star a, (N : GaussRat) * star b;
  0, -(N : GaussRat) * b, (N : GaussRat) * a]

variable {N a b}

section
variable (hab : star a * a + star b * b = (N : GaussRat)⁻¹) (hN : N ≠ 0)
include hab hN

omit hab in
theorem hN' : (N : GaussRat) * (N : GaussRat)⁻¹ = 1 :=
  mul_inv_cancel₀ (by exact_mod_cast hN)

theorem tInv_mul_t : tInv N a b * tMat a b = 1 := by
  have h := hN' hN
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [tInv, tMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination (N : GaussRat) * hab + h

theorem t_mul_tInv : tMat a b * tInv N a b = 1 := by
  have h := hN' hN
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [tInv, tMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | ring1 | linear_combination (N : GaussRat) * hab + h

theorem tct_mul_t : (tMat a b)ᴴ * tMat a b = (N : GaussRat)⁻¹ • gram N := by
  have h := hN' hN
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [tMat, gram, Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply] <;>
    first | ring1 | linear_combination hab | linear_combination -h

theorem gram_eq : gram N = (N : GaussRat) • ((tMat a b)ᴴ * tMat a b) := by
  rw [tct_mul_t hab hN, smul_smul, hN' hN, one_smul]

theorem tInv_ct_gram_tInv : (tInv N a b)ᴴ * gram N * tInv N a b = (N : GaussRat) • 1 := by
  calc (tInv N a b)ᴴ * gram N * tInv N a b
      = (N : GaussRat) • ((tMat a b * tInv N a b)ᴴ * (tMat a b * tInv N a b)) := by
        rw [gram_eq hab hN]
        simp only [conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
    _ = (N : GaussRat) • 1 := by rw [t_mul_tInv hab hN, conjTranspose_one, one_mul]

/-- Pulling a standard unitary back gives a `⟨N,1,1⟩`-unitary. -/
theorem isGUnitary_pull {X : Mat 3} (hX : X ∈ U3) :
    IsGUnitary N (tInv N a b * X * tMat a b) := by
  unfold IsGUnitary
  have h1 := tInv_ct_gram_tInv hab hN
  have h2 := unitary_ct_mul hX
  calc (tInv N a b * X * tMat a b)ᴴ * gram N * (tInv N a b * X * tMat a b)
      = (tMat a b)ᴴ * Xᴴ * ((tInv N a b)ᴴ * gram N * tInv N a b) * X * tMat a b := by
        simp only [conjTranspose_mul, mul_assoc]
    _ = (N : GaussRat) • ((tMat a b)ᴴ * tMat a b) := by
        rw [h1, Matrix.mul_smul, mul_one, Matrix.smul_mul, Matrix.smul_mul, mul_assoc _ Xᴴ X, h2,
          mul_one]
    _ = gram N := (gram_eq hab hN).symm

/-- Pushing a `⟨N,1,1⟩`-unitary forward gives a standard unitary. -/
theorem push_mem {M : Mat 3} (hM : IsGUnitary N M) : tMat a b * M * tInv N a b ∈ U3 := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  have h := tct_mul_t hab hN
  have h1 := tInv_ct_gram_tInv hab hN
  calc (tMat a b * M * tInv N a b)ᴴ * (tMat a b * M * tInv N a b)
      = (tInv N a b)ᴴ * (Mᴴ * ((tMat a b)ᴴ * tMat a b) * M) * tInv N a b := by
        simp only [conjTranspose_mul, mul_assoc]
    _ = (N : GaussRat)⁻¹ • ((tInv N a b)ᴴ * gram N * tInv N a b) := by
        rw [h, Matrix.mul_smul, Matrix.smul_mul, hM, Matrix.mul_smul, Matrix.smul_mul]
    _ = 1 := by
        rw [h1, smul_smul, mul_comm, hN' hN, one_smul]

end

theorem t_e0 : tMat a b *ᵥ e 0 = e 0 := by
  ext i : 1; fin_cases i <;> simp [tMat, mulVec, dotProduct, Fin.sum_univ_three]

theorem t_e1 : tMat a b *ᵥ e 1 = ![0, a, b] := by
  ext i : 1; fin_cases i <;> simp [tMat, mulVec, dotProduct, Fin.sum_univ_three]

end Transport

/-! ## KEY from a certificate -/

theorem exists_ab {N : ℚ} (hN : 0 < N) :
    ∃ a b : GaussRat, star a * a + star b * b = (N : GaussRat)⁻¹ := by
  obtain ⟨w, x, y, z, h⟩ := Nat.sum_four_squares (N.den * N.num.natAbs)
  have hnum : (0 : ℚ) < N.num := by exact_mod_cast Rat.num_pos.mpr hN
  have habs : ((N.num.natAbs : ℕ) : ℚ) = (N.num : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos hnum]
  refine ⟨⟨w / N.num, x / N.num⟩, ⟨y / N.num, z / N.num⟩, ?_⟩
  rw [star_mul_eq, star_mul_eq, ← Rat.cast_add, ← Rat.cast_inv]
  congr 1
  simp only [norm_apply]
  have hq : (N.den : ℚ) * N.num = (w : ℚ) ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 := by
    have := congrArg (fun k : ℕ => (k : ℚ)) h
    push_cast at this
    rw [this, habs]
  have hNi : N⁻¹ = (N.den : ℚ) / N.num := by
    conv_lhs => rw [← Rat.num_div_den N]
    rw [inv_div]
  rw [hNi]
  field_simp
  linear_combination -hq

theorem norm_one_add_I : (1 + I).norm = 2 := by
  simp [norm_apply]; norm_num

theorem key_of_cert (hL : Legendre) {N : ℚ} (hN : 0 < N)
    (hcert : IsNorm N ∨ ∃ R : ℚ, IsNorm R ∧ IsNorm (R - 1) ∧ IsNorm (N * (R + 1))) :
    KeyStatement N := by
  obtain ⟨a, b, hab⟩ := exists_ab hN
  have hN0 : N ≠ 0 := hN.ne'
  set S : Set (Mat 3) := (fun M => tMat a b * M * tInv N a b) '' keyGens N with hS_def
  have hiT := tInv_mul_t hab hN0
  have hTi := t_mul_tInv hab hN0
  -- pulling back and pushing forward are inverse
  have hpp : ∀ X : Mat 3, tMat a b * (tInv N a b * X * tMat a b) * tInv N a b = X := by
    intro X
    simp only [← mul_assoc, hTi, one_mul]
    rw [mul_assoc, hTi, mul_one]
  have hpp' : ∀ M : Mat 3, tInv N a b * (tMat a b * M * tInv N a b) * tMat a b = M := by
    intro M
    simp only [← mul_assoc, hiT, one_mul]
    rw [mul_assoc, hiT, mul_one]
  -- a unitary fixing `T e_j` comes from a generator
  have hgood : ∀ j : Fin 3, Good S (tMat a b *ᵥ e j) := by
    intro j g hgU hg
    refine Submonoid.subset_closure ⟨tInv N a b * g * tMat a b, ?_, hpp g⟩
    refine (mem_keyGens_iff hN0).mpr ⟨isGUnitary_pull hab hN0 hgU, j, ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec, hg, mulVec_mulVec, hiT, one_mulVec]
  have hsym : Sym S := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨M, hM, rfl⟩
      exact push_mem hab hN0 ((mem_keyGens_iff hN0).mp hM).1
    · rintro _ ⟨M, hM, rfl⟩
      obtain ⟨hMG, j, hj⟩ := (mem_keyGens_iff hN0).mp hM
      have hU := push_mem hab hN0 hMG
      refine ⟨tInv N a b * (tMat a b * M * tInv N a b)ᴴ * tMat a b, ?_, hpp _⟩
      refine (mem_keyGens_iff hN0).mpr ⟨isGUnitary_pull hab hN0 (unitary_ct_mem hU), j, ?_⟩
      have hfix : (tMat a b * M * tInv N a b) *ᵥ (tMat a b *ᵥ e j) = tMat a b *ᵥ e j := by
        rw [mulVec_mulVec, mul_assoc, mul_assoc, hiT, mul_one, ← mulVec_mulVec, hj]
      rw [← mulVec_mulVec, ← mulVec_mulVec, ct_mulVec_of_mulVec hU hfix, mulVec_mulVec, hiT,
        one_mulVec]
  have h0 : Good S (e 0) := by have := hgood 0; rwa [t_e0] at this
  have hf : Good S ![0, a, b] := by have := hgood 1; rwa [t_e1] at this
  have hnf : nrmSq ![(0 : GaussRat), a, b] = N⁻¹ := by
    rw [nrmSq_three]
    have := congrArg re hab
    simp only [star_mul_eq, ← Rat.cast_inv, re_add, re_ratCast] at this
    simpa using this
  have hpath : (∃ c : GaussRat, c.norm * nrmSq ![(0 : GaussRat), a, b] = 1) ∨
      ∃ y : Fin 3 → GaussRat, IsUnitVec y ∧
        (∃ c : GaussRat, c.norm * nrmSq ![(0 : GaussRat), a, b] = 1 - (y 0).norm ∧
          1 - (y 0).norm ≠ 0) ∧
        (∃ c : GaussRat, c.norm * nrmSq ![(0 : GaussRat), a, b] = 1 - (y 1).norm ∧
          1 - (y 1).norm ≠ 0) := by
    rw [hnf]
    rcases hcert with ⟨c, hc⟩ | ⟨R, ⟨d, hd⟩, ⟨σ, hσ⟩, ⟨w, hw⟩⟩
    · exact Or.inl ⟨c, by rw [hc, mul_inv_cancel₀ hN0]⟩
    · right
      have hR1 : 1 ≤ R := by linarith [norm_nonneg σ]
      have hR0 : R ≠ 0 := by linarith
      have hd0 : d ≠ 0 := by rintro rfl; simp at hd; exact hR0 hd.symm
      set ζ := σ / (1 + I)
      have hζ : ζ.norm = (R - 1) / 2 := by rw [norm_div, hσ, norm_one_add_I]
      have hy0 : (ζ / d).norm = (R - 1) / (2 * R) := by
        rw [norm_div, hζ, hd]; field_simp
      have hc : (w / ((1 + I) * d)).norm * N⁻¹ = 1 - (R - 1) / (2 * R) := by
        rw [norm_div, norm_mul, hw, hd, norm_one_add_I]; field_simp; ring
      have hne : 1 - (R - 1) / (2 * R) ≠ 0 := by
        have : (R - 1) / (2 * R) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      refine ⟨![ζ / d, ζ / d, 1 / d], ?_, ⟨_, by simpa [hy0] using hc, by simpa [hy0] using hne⟩,
        ⟨_, by simpa [hy0] using hc, by simpa [hy0] using hne⟩⟩
      unfold IsUnitVec
      rw [nrmSq_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [hy0, norm_div, norm_one, hd]
      field_simp
      ring
  intro M hM
  have hX := push_mem hab hN0 hM
  have hcl := closure_eq_of_path hL hsym h0 hf rfl hpath hX
  -- pull the word back
  have key : ∀ X ∈ Submonoid.closure S,
      tInv N a b * X * tMat a b ∈ Submonoid.closure (keyGens N) := by
    intro X hX
    induction hX using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨M', hM', rfl⟩ := hx
      rw [hpp']; exact Submonoid.subset_closure hM'
    | one => rw [mul_one, hiT]; exact one_mem _
    | mul x y _ _ hx hy =>
      have : tInv N a b * (x * y) * tMat a b =
          (tInv N a b * x * tMat a b) * (tInv N a b * y * tMat a b) := by
        simp only [mul_assoc]; rw [← mul_assoc (tMat a b) (tInv N a b), hTi, one_mul]
      rw [this]; exact mul_mem hx hy
  simpa [hpp'] using key _ hcl

end Key

end GaussRat
