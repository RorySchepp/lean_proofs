import LeanProofs.ThreeWire.Integral

/-!
# Coset decomposition of `B`

On three wires (indices `0, 1, 2` for the paper's wires `1, 2, 3`):

* `A`: unitaries with all entries in `R` (`IsIntMat`);
* `V = {x ∈ R³ : x₀ + x₁ ∈ πR}` (`InV`);
* `B`: unitaries `b` with `bV ⊆ V` and `b⁻¹V = bᴴV ⊆ V` (`InB`);
* `H`: the Hadamard `(a, b) ↦ ((a + b)/π, (a − b)/π)` on wires `0, 1`; `D = diag(i, 1, 1)`.

Main result (`B = C ⊔ HC ⊔ DHC`, existence part): every `b ∈ B` satisfies
`b ∈ A`, `H⁻¹ b ∈ A` or `(DH)⁻¹ b ∈ A`.

Instead of the paper's classification of self-dual lattices we argue with the columns
`y` of `b`: the numbers `t = π y₀` and `s = y₀ + y₁` are integral, and orthogonality of
two columns forces `red sⱼ · red tₖ + red tⱼ · red sₖ = 0`; a finite check in `𝔽₂`
then leaves exactly the three cases.
-/

namespace TwoLevel.ThreeWire

open GaussRat Matrix

/-- `g ∈ A` (for unitary `g`): all entries are 2-integral. -/
def IsIntMat (g : Mat 3) : Prop := ∀ i j, IsInt (g i j)

/-- `x ∈ V`. -/
def InV (x : Fin 3 → GaussRat) : Prop :=
  IsInt (x 0) ∧ IsInt (x 1) ∧ IsInt (x 2) ∧ red (x 0 + x 1) = 0

/-- `b` preserves `V` (for unitary `b`, `bᴴ = b⁻¹`). -/
def InB (b : Mat 3) : Prop := ∀ x, InV x → InV (b *ᵥ x) ∧ InV (bᴴ *ᵥ x)

/-- The Hadamard on wires `0, 1`. -/
def Hd : Mat 3 := !![piInv, piInv, 0; piInv, -piInv, 0; 0, 0, 1]

/-- `D = diag(i, 1, 1)`. -/
def Dd : Mat 3 := !![I, 0, 0; 0, 1, 0; 0, 0, 1]

/-! ## The finite check in `𝔽₂` -/

theorem f2_lines : ∀ α β : Fin 3 → ZMod 2,
    (∀ j k, j ≠ k → β j * α k + α j * β k = 0) →
      (∀ j, α j = 0) ∨ (∀ j, β j = 0) ∨ (∀ j, α j = β j) := by
  decide

/-! ## Column facts for `b ∈ B` -/

section Columns

variable {b : Mat 3}

theorem ct_mulVec_apply (x : Fin 3 → GaussRat) (j : Fin 3) :
    (bᴴ *ᵥ x) j = star (b 0 j) * x 0 + star (b 1 j) * x 1 + star (b 2 j) * x 2 := by
  simp [mulVec, dotProduct, Fin.sum_univ_three, conjTranspose_apply]

theorem inV_e2 : InV ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [isInt_zero, isInt_one]

theorem inV_11 : InV ![1, 1, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using isInt_one
  · simpa using isInt_one
  · simpa using isInt_zero
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [red_add isInt_one isInt_one, red_one]; rfl

theorem inV_pi : InV ![piG, 0, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using isInt_piG
  · simpa using isInt_zero
  · simpa using isInt_zero
  · simp

theorem col_int2 (hb : InB b) (j : Fin 3) : IsInt (b 2 j) := by
  have h := ((hb _ inV_e2).2).1
  have h' : IsInt ((bᴴ *ᵥ ![0, 0, 1]) j) := by
    fin_cases j
    · exact h
    · exact ((hb _ inV_e2).2).2.1
    · exact ((hb _ inV_e2).2).2.2.1
  rw [ct_mulVec_apply] at h'
  simpa [isInt_star_iff] using h'

/-- Helper: from `InV y`, every entry of `y` is integral. -/
theorem InV.entry {y : Fin 3 → GaussRat} (h : InV y) (j : Fin 3) : IsInt (y j) := by
  fin_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1

theorem col_s (hb : InB b) (j : Fin 3) : IsInt (b 0 j + b 1 j) := by
  have h := ((hb _ inV_11).2).entry j
  rw [ct_mulVec_apply] at h
  have : star (b 0 j) * ![(1 : GaussRat), 1, 0] 0 + star (b 1 j) * ![(1 : GaussRat), 1, 0] 1 +
      star (b 2 j) * ![(1 : GaussRat), 1, 0] 2 = star (b 0 j + b 1 j) := by simp
  rw [this, isInt_star_iff] at h
  exact h

theorem col_t (hb : InB b) (j : Fin 3) : IsInt (b 0 j * piG) := by
  have h := ((hb _ inV_pi).2).entry j
  rw [ct_mulVec_apply] at h
  have e : star (b 0 j * piG) =
      (star (b 0 j) * ![piG, 0, 0] 0 + star (b 1 j) * ![piG, (0 : GaussRat), 0] 1 +
        star (b 2 j) * ![piG, 0, (0 : GaussRat)] 2) * (-I) := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, mul_zero,
      add_zero, star_mul]
    ext <;> simp [piG] <;> ring
  rw [← isInt_star_iff, e]
  exact h.mul isInt_I.neg

/-- The algebraic identity behind the orthogonality relation. -/
theorem orth_identity (y0 y1 z0 z1 : GaussRat) :
    star y0 * z0 + star y1 * z1 =
      star (y0 * piG) * (z0 * piG) + star (y0 + y1) * (z0 + z1) -
        (star (y0 + y1) * (z0 * piG) + I * star (y0 * piG) * (z0 + z1)) * piInv := by
  ext <;> simp [piG, piInv] <;> ring

theorem col_orth (hU : b ∈ unitaryGroup (Fin 3) GaussRat) (hb : InB b) {j k : Fin 3}
    (hjk : j ≠ k) :
    red (b 0 j + b 1 j) * red (b 0 k * piG) + red (b 0 j * piG) * red (b 0 k + b 1 k) = 0 := by
  have hu := congrFun (congrFun (unitary_ct_mul hU) j) k
  simp only [Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply, Matrix.one_apply,
    if_neg hjk] at hu
  have hs j := col_s hb j
  have ht j := col_t hb j
  have hinner : IsInt (star (b 0 j + b 1 j) * (b 0 k * piG) +
      I * star (b 0 j * piG) * (b 0 k + b 1 k)) :=
    ((hs j).star.mul (ht k)).add ((isInt_I.mul (ht j).star).mul (hs k))
  have hE : IsInt ((star (b 0 j + b 1 j) * (b 0 k * piG) +
      I * star (b 0 j * piG) * (b 0 k + b 1 k)) * piInv) := by
    have e := orth_identity (b 0 j) (b 1 j) (b 0 k) (b 1 k)
    have e2 : (star (b 0 j + b 1 j) * (b 0 k * piG) +
        I * star (b 0 j * piG) * (b 0 k + b 1 k)) * piInv =
        star (b 0 j * piG) * (b 0 k * piG) + star (b 0 j + b 1 j) * (b 0 k + b 1 k) +
          star (b 2 j) * b 2 k := by
      rw [← sub_eq_zero]
      linear_combination e - hu
    rw [e2]
    exact (((ht j).star.mul (ht k)).add ((hs j).star.mul (hs k))).add
      ((col_int2 hb j).star.mul (col_int2 hb k))
  have hr := (isInt_mul_piInv_iff hinner).mp hE
  rw [red_add ((hs j).star.mul (ht k)) ((isInt_I.mul (ht j).star).mul (hs k)),
    red_mul (hs j).star (ht k), red_mul (isInt_I.mul (ht j).star) (hs k),
    red_mul isInt_I (ht j).star, red_star, red_star, red_I, one_mul] at hr
  exact hr

end Columns

/-! ## The three cases -/

/-- If every column has `y₀ π ∈ R`, `(y₀ + y₁)/π ∈ R` and `y₂ ∈ R`, then `Hᴴ c ∈ A`. -/
theorem isIntMat_Hd_mul {c : Mat 3}
    (h : ∀ j, IsInt (c 0 j * piG) ∧ IsInt ((c 0 j + c 1 j) * piInv) ∧ IsInt (c 2 j)) :
    IsIntMat (Hdᴴ * c) := by
  intro i j
  obtain ⟨ht, hs, h2⟩ := h j
  have e0 : (Hdᴴ * c) 0 j = I * ((c 0 j + c 1 j) * piInv) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply, Hd]
    simp
    ext <;> simp [piInv] <;> ring
  have e1 : (Hdᴴ * c) 1 j = c 0 j * piG - I * ((c 0 j + c 1 j) * piInv) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply, Hd]
    simp
    ext <;> simp [piInv, piG] <;> ring
  have e2 : (Hdᴴ * c) 2 j = c 2 j := by
    simp only [Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply, Hd]
    simp
  fin_cases i
  · show IsInt ((Hdᴴ * c) 0 j); rw [e0]; exact isInt_I.mul hs
  · show IsInt ((Hdᴴ * c) 1 j); rw [e1]; exact ht.sub (isInt_I.mul hs)
  · show IsInt ((Hdᴴ * c) 2 j); rw [e2]; exact h2

/-- **Coset decomposition of `B`** (existence): every `b ∈ B` lies in `A`, `HA` or `DHA`;
equivalently `b`, `H⁻¹ b` or `(DH)⁻¹ b` is integral. -/
theorem B_cosets {b : Mat 3} (hU : b ∈ unitaryGroup (Fin 3) GaussRat) (hb : InB b) :
    IsIntMat b ∨ IsIntMat (Hdᴴ * b) ∨ IsIntMat ((Dd * Hd)ᴴ * b) := by
  have hs j := col_s hb j
  have ht j := col_t hb j
  rcases f2_lines (fun j => red (b 0 j * piG)) (fun j => red (b 0 j + b 1 j))
    (fun j k hjk => col_orth hU hb hjk) with hα | hβ | hαβ
  · -- all `t ∈ πR`: `b` is integral
    left
    intro i j
    have h0 : IsInt (b 0 j) := by
      have := (isInt_mul_piInv_iff (ht j)).mpr (hα j)
      rwa [mul_assoc, piG_mul_piInv, mul_one] at this
    fin_cases i
    · exact h0
    · have := (hs j).sub h0
      simpa using this
    · exact col_int2 hb j
  · -- all `s ∈ πR`: `H⁻¹ b` is integral
    right; left
    exact isIntMat_Hd_mul fun j =>
      ⟨ht j, (isInt_mul_piInv_iff (hs j)).mpr (hβ j), col_int2 hb j⟩
  · -- `s ≡ t`: `(DH)⁻¹ b = H⁻¹ (D⁻¹ b)` is integral
    right; right
    rw [conjTranspose_mul, Matrix.mul_assoc]
    apply isIntMat_Hd_mul
    intro j
    have e0 : (Ddᴴ * b) 0 j = -I * b 0 j := by
      simp [Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply, Dd]
      ext <;> simp
    have e1 : (Ddᴴ * b) 1 j = b 1 j := by
      simp [Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply, Dd]
    have e2 : (Ddᴴ * b) 2 j = b 2 j := by
      simp [Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply, Dd]
    rw [e0, e1, e2]
    have hs' : -I * b 0 j + b 1 j = (b 0 j + b 1 j) - b 0 j * piG := by
      ext <;> simp [piG] <;> ring
    have hsint := (hs j).sub (ht j)
    refine ⟨?_, ?_, col_int2 hb j⟩
    · rw [mul_comm (-I), mul_assoc, mul_comm (-I), ← mul_assoc]
      exact (ht j).mul isInt_I.neg
    · rw [hs', isInt_mul_piInv_iff hsint, red_sub (hs j) (ht j), hαβ j]
      exact ZModModule.add_self _

end TwoLevel.ThreeWire
