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

/-! ## Coset decomposition of `A` -/

/-- The swap of wires `0` and `2` (the paper's `(13)`). -/
def P13 : Mat 3 := !![0, 0, 1; 0, 1, 0; 1, 0, 0]

/-- The swap of wires `1` and `2` (the paper's `(23)`). -/
def P23 : Mat 3 := !![1, 0, 0; 0, 0, 1; 0, 1, 0]

/-- Reduction of an integral matrix mod `π`. -/
def redMat (c : Mat 3) : Matrix (Fin 3) (Fin 3) (ZMod 2) := fun i j => red (c i j)

/-- `ℓ₁₂ = (1, 1, 0)` (our wires `0, 1`). -/
def l12 : Fin 3 → ZMod 2 := ![1, 1, 0]

theorem red_add3 {x y z : GaussRat} (hx : IsInt x) (hy : IsInt y) (hz : IsInt z) :
    red (x + y + z) = red x + red y + red z := by
  rw [red_add (hx.add hy) hz, red_add hx hy]

theorem red_one_apply (i k : Fin 3) : red ((1 : Mat 3) i k) = (1 : Matrix (Fin 3) (Fin 3) (ZMod 2)) i k := by
  by_cases h : i = k
  · subst h; simp
  · simp [Matrix.one_apply, h]

theorem redMat_mul_transpose {c : Mat 3} (hU : c ∈ unitaryGroup (Fin 3) GaussRat)
    (hc : IsIntMat c) : redMat c * (redMat c)ᵀ = 1 := by
  ext i k
  have hu := congrArg red (congrFun (congrFun (unitary_mul_ct hU) i) k)
  simp only [Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply] at hu
  rw [red_add3 ((hc i 0).mul (hc k 0).star) ((hc i 1).mul (hc k 1).star)
    ((hc i 2).mul (hc k 2).star), red_mul (hc i 0) (hc k 0).star, red_mul (hc i 1) (hc k 1).star,
    red_mul (hc i 2) (hc k 2).star, red_star, red_star, red_star, red_one_apply] at hu
  simpa [Matrix.mul_apply, Fin.sum_univ_three, redMat] using hu

theorem redMat_transpose_mul {c : Mat 3} (hU : c ∈ unitaryGroup (Fin 3) GaussRat)
    (hc : IsIntMat c) : (redMat c)ᵀ * redMat c = 1 := by
  ext i k
  have hu := congrArg red (congrFun (congrFun (unitary_ct_mul hU) i) k)
  simp only [Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply] at hu
  rw [red_add3 ((hc 0 i).star.mul (hc 0 k)) ((hc 1 i).star.mul (hc 1 k))
    ((hc 2 i).star.mul (hc 2 k)), red_mul (hc 0 i).star (hc 0 k), red_mul (hc 1 i).star (hc 1 k),
    red_mul (hc 2 i).star (hc 2 k), red_star, red_star, red_star, red_one_apply] at hu
  simpa [Matrix.mul_apply, Fin.sum_univ_three, redMat] using hu

/-- An integral unitary whose reduction satisfies `c̄ᵀ ℓ₁₂ = ℓ₁₂` preserves `V`. -/
theorem inB_of_red {c : Mat 3} (hU : c ∈ unitaryGroup (Fin 3) GaussRat) (hc : IsIntMat c)
    (hℓ : (redMat c)ᵀ *ᵥ l12 = l12) : InB c := by
  have hℓ' : redMat c *ᵥ l12 = l12 := by
    conv_lhs => rw [← hℓ, mulVec_mulVec, redMat_mul_transpose hU hc, one_mulVec]
  have row : ∀ k, red (c 0 k) + red (c 1 k) = l12 k := fun k => by
    have := congrFun hℓ k
    simpa [mulVec, dotProduct, Fin.sum_univ_three, l12, redMat] using this
  have col : ∀ i, red (c i 0) + red (c i 1) = l12 i := fun i => by
    have := congrFun hℓ' i
    simpa [mulVec, dotProduct, Fin.sum_univ_three, l12, redMat] using this
  intro x hx
  have hxi := hx.entry
  have hred : red (x 0) + red (x 1) = 0 := by rw [← red_add (hxi 0) (hxi 1)]; exact hx.2.2.2
  constructor
  · have e : ∀ i, (c *ᵥ x) i = c i 0 * x 0 + c i 1 * x 1 + c i 2 * x 2 := fun i => by
      simp [mulVec, dotProduct, Fin.sum_univ_three]
    have hi : ∀ i, IsInt ((c *ᵥ x) i) := fun i => by
      rw [e]; exact (((hc i 0).mul (hxi 0)).add ((hc i 1).mul (hxi 1))).add ((hc i 2).mul (hxi 2))
    refine ⟨hi 0, hi 1, hi 2, ?_⟩
    rw [red_add (hi 0) (hi 1), e, e,
      red_add3 ((hc 0 0).mul (hxi 0)) ((hc 0 1).mul (hxi 1)) ((hc 0 2).mul (hxi 2)),
      red_add3 ((hc 1 0).mul (hxi 0)) ((hc 1 1).mul (hxi 1)) ((hc 1 2).mul (hxi 2)),
      red_mul (hc 0 0) (hxi 0), red_mul (hc 0 1) (hxi 1), red_mul (hc 0 2) (hxi 2),
      red_mul (hc 1 0) (hxi 0), red_mul (hc 1 1) (hxi 1), red_mul (hc 1 2) (hxi 2)]
    have r0 := row 0; have r1 := row 1; have r2 := row 2
    simp only [l12, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at r0 r1 r2
    linear_combination red (x 0) * r0 + red (x 1) * r1 + red (x 2) * r2 + hred
  · have e : ∀ j, (cᴴ *ᵥ x) j = star (c 0 j) * x 0 + star (c 1 j) * x 1 + star (c 2 j) * x 2 :=
      fun j => ct_mulVec_apply x j
    have hi : ∀ j, IsInt ((cᴴ *ᵥ x) j) := fun j => by
      rw [e]
      exact (((hc 0 j).star.mul (hxi 0)).add ((hc 1 j).star.mul (hxi 1))).add
        ((hc 2 j).star.mul (hxi 2))
    refine ⟨hi 0, hi 1, hi 2, ?_⟩
    rw [red_add (hi 0) (hi 1), e, e,
      red_add3 ((hc 0 0).star.mul (hxi 0)) ((hc 1 0).star.mul (hxi 1)) ((hc 2 0).star.mul (hxi 2)),
      red_add3 ((hc 0 1).star.mul (hxi 0)) ((hc 1 1).star.mul (hxi 1)) ((hc 2 1).star.mul (hxi 2)),
      red_mul (hc 0 0).star (hxi 0), red_mul (hc 1 0).star (hxi 1), red_mul (hc 2 0).star (hxi 2),
      red_mul (hc 0 1).star (hxi 0), red_mul (hc 1 1).star (hxi 1), red_mul (hc 2 1).star (hxi 2)]
    simp only [red_star]
    have r0 := col 0; have r1 := col 1; have r2 := col 2
    simp only [l12, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at r0 r1 r2
    linear_combination red (x 0) * r0 + red (x 1) * r1 + red (x 2) * r2 + hred

/-- The nonzero isotropic vectors of `(𝔽₂³, ·)` are `ℓ₁₂`, `ℓ₂₃`, `ℓ₁₃`. -/
theorem f2_isotropic : ∀ v : Fin 3 → ZMod 2, v ⬝ᵥ v = 0 → v ≠ 0 →
    v = ![1, 1, 0] ∨ v = ![0, 1, 1] ∨ v = ![1, 0, 1] := by
  decide

theorem P13_mem : P13 ∈ unitaryGroup (Fin 3) GaussRat := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [P13, Matrix.mul_apply, Fin.sum_univ_three]

theorem P23_mem : P23 ∈ unitaryGroup (Fin 3) GaussRat := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [P23, Matrix.mul_apply, Fin.sum_univ_three]

theorem P13_mul_apply (a : Mat 3) (j : Fin 3) :
    (P13 * a) 0 j = a 2 j ∧ (P13 * a) 1 j = a 1 j ∧ (P13 * a) 2 j = a 0 j := by
  simp [P13, Matrix.mul_apply, Fin.sum_univ_three]

theorem P23_mul_apply (a : Mat 3) (j : Fin 3) :
    (P23 * a) 0 j = a 0 j ∧ (P23 * a) 1 j = a 2 j ∧ (P23 * a) 2 j = a 1 j := by
  simp [P23, Matrix.mul_apply, Fin.sum_univ_three]

theorem isIntMat_P13_mul {a : Mat 3} (ha : IsIntMat a) : IsIntMat (P13 * a) := by
  intro i j
  obtain ⟨h0, h1, h2⟩ := P13_mul_apply a j
  fin_cases i
  · show IsInt ((P13 * a) 0 j); rw [h0]; exact ha 2 j
  · show IsInt ((P13 * a) 1 j); rw [h1]; exact ha 1 j
  · show IsInt ((P13 * a) 2 j); rw [h2]; exact ha 0 j

theorem isIntMat_P23_mul {a : Mat 3} (ha : IsIntMat a) : IsIntMat (P23 * a) := by
  intro i j
  obtain ⟨h0, h1, h2⟩ := P23_mul_apply a j
  fin_cases i
  · show IsInt ((P23 * a) 0 j); rw [h0]; exact ha 0 j
  · show IsInt ((P23 * a) 1 j); rw [h1]; exact ha 2 j
  · show IsInt ((P23 * a) 2 j); rw [h2]; exact ha 1 j

/-- **Coset decomposition of `A`** (existence): every `a ∈ A` lies in `C`, `(13)C` or
`(23)C`; equivalently `a`, `(13)a` or `(23)a` preserves `V`. -/
theorem A_cosets {a : Mat 3} (hU : a ∈ unitaryGroup (Fin 3) GaussRat) (ha : IsIntMat a) :
    InB a ∨ InB (P13 * a) ∨ InB (P23 * a) := by
  set M := redMat a
  have hMtM := redMat_transpose_mul hU ha
  have hback : Mᵀ *ᵥ (M *ᵥ l12) = l12 := by rw [mulVec_mulVec, hMtM, one_mulVec]
  have hiso : (M *ᵥ l12) ⬝ᵥ (M *ᵥ l12) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hback]; decide
  have hne : M *ᵥ l12 ≠ 0 := by
    intro h; rw [h, mulVec_zero] at hback
    exact absurd (congrFun hback 0) (by decide)
  rcases f2_isotropic _ hiso hne with h | h | h
  · left
    refine inB_of_red hU ha ?_
    rw [h] at hback; exact hback
  · right; left
    refine inB_of_red (Submonoid.mul_mem _ P13_mem hU) (isIntMat_P13_mul ha) ?_
    rw [h] at hback
    funext k
    have := congrFun hback k
    obtain ⟨h0, h1, -⟩ := P13_mul_apply a k
    simp [mulVec, dotProduct, Fin.sum_univ_three, redMat, M, h0, h1] at this ⊢
    rw [← this]
    simp only [l12, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_one, mul_zero, add_zero]
    try ring
  · right; right
    refine inB_of_red (Submonoid.mul_mem _ P23_mem hU) (isIntMat_P23_mul ha) ?_
    rw [h] at hback
    funext k
    have := congrFun hback k
    obtain ⟨h0, h1, -⟩ := P23_mul_apply a k
    simp [mulVec, dotProduct, Fin.sum_univ_three, redMat, M, h0, h1] at this ⊢
    rw [← this]
    simp only [l12, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_one, mul_zero, add_zero]
    try ring

end TwoLevel.ThreeWire
