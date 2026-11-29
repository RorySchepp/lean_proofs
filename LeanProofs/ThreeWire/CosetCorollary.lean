import LeanProofs.ThreeWire.WiresOneTwo

/-!
# The coset decompositions (the paper's Corollary "coset decompositions")

* `B = C ⊔ HC ⊔ DHC`: for `b ∈ B` there is exactly one `x ∈ {1, H, DH}` with
  `x⁻¹ b ∈ C = A ∩ B`.
* `A = C ⊔ (13)C ⊔ (23)C`: for `a ∈ A` there is exactly one `p ∈ {1, (13), (23)}` with
  `p⁻¹ a ∈ C`.
-/

namespace TwoLevel.ThreeWire

open GaussRat Matrix

/-! ## `A`, `B` are closed under products and inverses -/

theorem IsIntMat.mul {g h : Mat 3} (hg : IsIntMat g) (hh : IsIntMat h) : IsIntMat (g * h) := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  exact (((hg i 0).mul (hh 0 j)).add ((hg i 1).mul (hh 1 j))).add ((hg i 2).mul (hh 2 j))

theorem IsIntMat.conjTranspose {g : Mat 3} (hg : IsIntMat g) : IsIntMat gᴴ := fun i j => by
  rw [conjTranspose_apply]; exact (hg j i).star

theorem isIntMat_one : IsIntMat (1 : Mat 3) := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  · exact isInt_one
  · exact isInt_zero

theorem InB.mul {g h : Mat 3} (hg : InB g) (hh : InB h) : InB (g * h) := fun x hx => by
  refine ⟨?_, ?_⟩
  · rw [← mulVec_mulVec]; exact (hg _ (hh x hx).1).1
  · rw [conjTranspose_mul, ← mulVec_mulVec]; exact (hh _ (hg x hx).2).2

theorem InB.conjTranspose {g : Mat 3} (hg : InB g) : InB gᴴ := fun x hx => by
  rw [conjTranspose_conjTranspose]; exact ⟨(hg x hx).2, (hg x hx).1⟩

theorem inB_one : InB (1 : Mat 3) := fun x hx => by simpa using hx

/-! ## Non-membership facts -/

theorem not_isInt_piInv : ¬ IsInt piInv := by
  rintro ⟨h, -⟩
  have : (1 / 2 : ℚ).den = 2 := by norm_num
  simp only [IsIntQ, piInv] at h
  rw [this] at h
  exact absurd h (by decide)

theorem not_isInt_half_one_add_I : ¬ IsInt (⟨1 / 2, 1 / 2⟩ : GaussRat) := by
  rintro ⟨h, -⟩
  have : (1 / 2 : ℚ).den = 2 := by norm_num
  simp only [IsIntQ] at h
  rw [this] at h
  exact absurd h (by decide)

theorem not_isIntMat_Hd : ¬ IsIntMat Hd := fun h => not_isInt_piInv (by simpa [Hd] using h 0 0)

theorem not_isIntMat_DdHd : ¬ IsIntMat (Dd * Hd) := fun h => by
  have := h 1 0
  simp [Dd, Hd, Matrix.mul_apply, Fin.sum_univ_three] at this
  exact not_isInt_piInv this

theorem not_isIntMat_HdDdHd : ¬ IsIntMat (Hdᴴ * (Dd * Hd)) := fun h => by
  have := h 0 0
  have e : (Hdᴴ * (Dd * Hd)) 0 0 = ⟨1 / 2, 1 / 2⟩ := by
    simp [Dd, Hd, Matrix.mul_apply, Fin.sum_univ_three, conjTranspose_apply]
    ext <;> simp [piInv] <;> norm_num
  rw [e] at this
  exact not_isInt_half_one_add_I this

/-- A swap-type matrix fails to preserve `V`: test it on `(1, 1, 0)`. -/
theorem not_inB_of_test {p : Mat 3} (h : ¬ InV (p *ᵥ ![1, 1, 0])) : ¬ InB p :=
  fun hp => h (hp _ inV_11).1

theorem not_inV_of_red {x : Fin 3 → GaussRat} (h : red (x 0 + x 1) = 1) : ¬ InV x :=
  fun hx => by rw [hx.2.2.2] at h; exact absurd h (by decide)

theorem not_inB_P13 : ¬ InB P13 := not_inB_of_test (not_inV_of_red (by
  simp [P13, mulVec, dotProduct, Fin.sum_univ_three]))

theorem not_inB_P23 : ¬ InB P23 := not_inB_of_test (not_inV_of_red (by
  simp [P23, mulVec, dotProduct, Fin.sum_univ_three]))

theorem not_inB_P13P23 : ¬ InB (P13 * P23) := not_inB_of_test (not_inV_of_red (by
  simp [P13, P23, mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply]))

/-! ## The decompositions -/

/-- Coset representatives of `C` in `B`: `1, H, DH`. -/
def repB : Fin 3 → Mat 3 := ![1, Hd, Dd * Hd]

/-- Coset representatives of `C` in `A`: `1, (13), (23)`. -/
def repA : Fin 3 → Mat 3 := ![1, P13, P23]

theorem repB_mem (k : Fin 3) : repB k ∈ unitaryGroup (Fin 3) GaussRat := by
  fin_cases k
  · exact Submonoid.one_mem _
  · exact Hd_mem
  · exact Submonoid.mul_mem _ Dd_mem Hd_mem

theorem repB_inB (k : Fin 3) : InB (repB k) := by
  fin_cases k
  · exact inB_one
  · exact inB_Hd
  · exact inB_DdHd

theorem repA_mem (k : Fin 3) : repA k ∈ unitaryGroup (Fin 3) GaussRat := by
  fin_cases k
  · exact Submonoid.one_mem _
  · exact P13_mem
  · exact P23_mem

theorem repA_int (k : Fin 3) : IsIntMat (repA k) := by
  fin_cases k
  · exact isIntMat_one
  · intro i j; fin_cases i <;> fin_cases j <;> simp [repA, P13, isInt_zero, isInt_one]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [repA, P23, isInt_zero, isInt_one]

/-- **`B = C ⊔ HC ⊔ DHC`.** -/
theorem B_decomp {b : Mat 3} (hU : b ∈ unitaryGroup (Fin 3) GaussRat) (hb : InB b) :
    ∃! k : Fin 3, IsIntMat ((repB k)ᴴ * b) ∧ InB ((repB k)ᴴ * b) := by
  have inB_k : ∀ k, InB ((repB k)ᴴ * b) := fun k => (repB_inB k).conjTranspose.mul hb
  -- uniqueness: two representatives `x, y` with `x⁻¹b, y⁻¹b ∈ A` give `x⁻¹ y ∈ A`
  have uniq : ∀ k l, IsIntMat ((repB k)ᴴ * b) → IsIntMat ((repB l)ᴴ * b) →
      IsIntMat ((repB k)ᴴ * repB l) := by
    intro k l hk hl
    have : (repB k)ᴴ * repB l = ((repB k)ᴴ * b) * ((repB l)ᴴ * b)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc b, unitary_mul_ct hU, Matrix.one_mul]
    rw [this]; exact hk.mul hl.conjTranspose
  have hHH : ∀ k, IsIntMat ((repB k)ᴴ * repB k) := fun k => by
    rw [unitary_ct_mul (repB_mem k)]; exact isIntMat_one
  have bad : ∀ k l, k ≠ l → ¬ IsIntMat ((repB k)ᴴ * repB l) := by
    intro k l hkl
    have sym : ∀ {g h : Mat 3}, IsIntMat (gᴴ * h) → IsIntMat (hᴴ * g) := fun h => by
      have := h.conjTranspose; rwa [conjTranspose_mul, conjTranspose_conjTranspose] at this
    fin_cases k <;> fin_cases l <;> simp only [repB] at hkl ⊢ <;>
      first
      | exact absurd rfl hkl
      | (intro h; simp at h; exact not_isIntMat_Hd h)
      | (intro h; simp at h; exact not_isIntMat_DdHd h)
      | (intro h; exact not_isIntMat_HdDdHd h)
      | (intro h; have := sym h; simp at this; exact not_isIntMat_Hd this)
      | (intro h; have := sym h; simp at this; exact not_isIntMat_DdHd this)
      | (intro h; exact not_isIntMat_HdDdHd (sym h))
  have hex : ∃ k, IsIntMat ((repB k)ᴴ * b) := by
    rcases B_cosets hU hb with h | h | h
    · exact ⟨0, by simpa [repB] using h⟩
    · exact ⟨1, by simpa [repB] using h⟩
    · exact ⟨2, by simpa [repB] using h⟩
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, ⟨hk, inB_k k⟩, fun l hl => ?_⟩
  by_contra hlk
  exact bad l k hlk (uniq l k hl.1 hk)

/-- **`A = C ⊔ (13)C ⊔ (23)C`.** -/
theorem A_decomp {a : Mat 3} (hU : a ∈ unitaryGroup (Fin 3) GaussRat) (ha : IsIntMat a) :
    ∃! k : Fin 3, IsIntMat ((repA k)ᴴ * a) ∧ InB ((repA k)ᴴ * a) := by
  have int_k : ∀ k, IsIntMat ((repA k)ᴴ * a) := fun k => (repA_int k).conjTranspose.mul ha
  have ct13 : P13ᴴ = P13 := by
    refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [P13]
  have ct23 : P23ᴴ = P23 := by
    refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [P23]
  have uniq : ∀ k l, InB ((repA k)ᴴ * a) → InB ((repA l)ᴴ * a) → InB ((repA k)ᴴ * repA l) := by
    intro k l hk hl
    have : (repA k)ᴴ * repA l = ((repA k)ᴴ * a) * ((repA l)ᴴ * a)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc a, unitary_mul_ct hU, Matrix.one_mul]
    rw [this]; exact hk.mul hl.conjTranspose
  have P23P13 : ¬ InB (P23 * P13) := fun h => by
    have := h.conjTranspose
    rw [conjTranspose_mul, ct13, ct23] at this
    exact not_inB_P13P23 this
  have bad : ∀ k l, k ≠ l → ¬ InB ((repA k)ᴴ * repA l) := by
    intro k l hkl
    fin_cases k <;> fin_cases l <;> simp only [repA] at hkl ⊢ <;>
      first
      | exact absurd rfl hkl
      | (intro h; simp at h; exact not_inB_P13 h)
      | (intro h; simp at h; exact not_inB_P23 h)
      | (intro h; simp [ct13] at h; exact not_inB_P13P23 h)
      | (intro h; simp [ct23] at h; exact P23P13 h)
      | (intro h; simp [ct13, ct23] at h)
  have hex : ∃ k, InB ((repA k)ᴴ * a) := by
    rcases A_cosets hU ha with h | h | h
    · exact ⟨0, by simpa [repA] using h⟩
    · exact ⟨1, by simpa [repA, ct13] using h⟩
    · exact ⟨2, by simpa [repA, ct23] using h⟩
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, ⟨int_k k, hk⟩, fun l hl => ?_⟩
  by_contra hlk
  exact bad l k hlk (uniq l k hl.2 hk)

end TwoLevel.ThreeWire
