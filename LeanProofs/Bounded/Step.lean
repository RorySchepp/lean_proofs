import LeanProofs.Bounded.E0

/-!
# The canonical step lattice

For a unitary `g`, the lattice `Zg g = π E0 + (π⁻¹ E0 ∩ g⁻¹ E0)` is the step from `E0` towards
`g⁻¹ E0`.  It is even and self-dual and lies between `π E0` and `π⁻¹ E0`.
-/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix

/-- The scalar matrix `c • 1`. -/
def sM (c : GaussRat) : Mat 4 := c • (1 : Mat 4)

theorem sM_mul (a b : GaussRat) : sM a * sM b = sM (a * b) := by
  simp [sM, smul_smul, mul_comm]

theorem sM_one : sM 1 = 1 := by simp [sM]

theorem sM_mulVec (c : GaussRat) (x : V4) : sM c *ᵥ x = c • x := by
  simp [sM, smul_mulVec]

theorem sM_conjTranspose (c : GaussRat) : (sM c)ᴴ = sM (star c) := by
  simp [sM, conjTranspose_smul]

theorem sM_comm (c : GaussRat) (g : Mat 4) : sM c * g = g * sM c := by
  simp [sM]

theorem mem_actM_sM {c : GaussRat} (hc : c ≠ 0) {L : Submodule O2 V4} {x : V4} :
    x ∈ actM (sM c) L ↔ c⁻¹ • x ∈ L := by
  rw [mem_actM_of_inv (g' := sM c⁻¹) (by rw [sM_mul, inv_mul_cancel₀ hc, sM_one])
    (by rw [sM_mul, mul_inv_cancel₀ hc, sM_one]), sM_mulVec]

theorem actM_sM_unit {u : GaussRat} (hu : IsInt u) (hu' : IsInt u⁻¹) (hu0 : u ≠ 0)
    (L : Submodule O2 V4) : actM (sM u) L = L := by
  ext x
  rw [mem_actM_sM hu0]
  constructor
  · intro h
    have := L.smul_mem (⟨u, hu⟩ : O2) h
    rwa [coe_smul_O2, smul_smul, mul_inv_cancel₀ hu0, one_smul] at this
  · intro h
    exact L.smul_mem (⟨u⁻¹, hu'⟩ : O2) h

/-- Multiplication by `π`. -/
def piM : Mat 4 := sM piG

/-- Multiplication by `π⁻¹`. -/
def piIM : Mat 4 := sM piInv

theorem piM_mul_piIM : piM * piIM = 1 := by rw [piM, piIM, sM_mul, piG_mul_piInv, sM_one]

theorem piIM_mul_piM : piIM * piM = 1 := by rw [piM, piIM, sM_mul, piInv_mul_piG, sM_one]

theorem I_ne_zero : I ≠ 0 := by intro h; have := congrArg GaussRat.im h; simp at this

theorem I_inv : I⁻¹ = -I := by
  apply inv_eq_of_mul_eq_one_right
  ext <;> simp [I]

theorem actM_sM_I (L : Submodule O2 V4) : actM (sM I) L = L :=
  actM_sM_unit isInt_I (by rw [I_inv]; exact isInt_I.neg) I_ne_zero L

theorem actM_sM_negI (L : Submodule O2 V4) : actM (sM (-I)) L = L :=
  actM_sM_unit isInt_I.neg (by rw [inv_neg, I_inv, neg_neg]; exact isInt_I)
    (neg_ne_zero.2 I_ne_zero) L

theorem hdual_piM (L : Submodule O2 V4) : hdual (actM piM L) = actM piIM (hdual L) := by
  rw [hdual_actM piIM_mul_piM piM_mul_piIM, piIM, sM_conjTranspose,
    show star piInv = piInv * I by ext <;> simp [piInv, I] <;> norm_num, ← sM_mul, actM_mul, actM_sM_I]

theorem hdual_piIM (L : Submodule O2 V4) : hdual (actM piIM L) = actM piM (hdual L) := by
  rw [hdual_actM piM_mul_piIM piIM_mul_piM, piM, sM_conjTranspose,
    show star piG = piG * -I by ext <;> simp [piG, I], ← sM_mul, actM_mul, actM_sM_negI]

theorem piM_le_piIM (L : Submodule O2 V4) : actM piM L ≤ actM piIM L := by
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_actM_of_inv piM_mul_piIM piIM_mul_piM]
  show piM *ᵥ (piM *ᵥ x) ∈ L
  rw [mulVec_mulVec, piM, sM_mul, sM_mulVec]
  have := L.smul_mem (⟨piG * piG, isInt_piG.mul isInt_piG⟩ : O2) hx
  exact this

/-! ### The step lattice -/

section Unitary

variable {g : Mat 4} (hg : g ∈ unitaryGroup (Fin 4) GaussRat)
include hg

theorem ct_unitary : gᴴ ∈ unitaryGroup (Fin 4) GaussRat := by
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem hg

theorem ct_mul_self : gᴴ * g = 1 := Matrix.mem_unitaryGroup_iff'.1 hg

theorem self_mul_ct : g * gᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hg

theorem hdual_actM_E0 : hdual (actM g E0) = actM g E0 := by
  rw [hdual_actM_unitary hg, hdual_E0]

theorem isLat_actM_E0 : IsLat (actM g E0) := isLat_E0.actM (self_mul_ct hg)

theorem isEvenL_actM_E0 : IsEvenL (actM g E0) := isEvenL_E0.actM_unitary hg

end Unitary

/-- The step lattice from `E0` towards `gᴴ E0`: `π E0 + (π⁻¹ E0 ∩ gᴴ E0)`. -/
def Zg (g : Mat 4) : Submodule O2 V4 := actM piM E0 ⊔ (actM piIM E0 ⊓ actM gᴴ E0)

theorem piE0_le_Zg (g : Mat 4) : actM piM E0 ≤ Zg g := le_sup_left

theorem Zg_le_piIE0 (g : Mat 4) : Zg g ≤ actM piIM E0 :=
  sup_le (piM_le_piIM E0) inf_le_left

theorem isLat_piM_E0 : IsLat (actM piM E0) := isLat_E0.actM piM_mul_piIM

theorem isLat_piIM_E0 : IsLat (actM piIM E0) := isLat_E0.actM piIM_mul_piM

theorem hdual_Zg {g : Mat 4} (hg : g ∈ unitaryGroup (Fin 4) GaussRat) : hdual (Zg g) = Zg g := by
  have hg' := ct_unitary hg
  have hL := isLat_actM_E0 hg'
  rw [Zg, hdual_sup, hdual_piM, hdual_E0,
    hdual_inf isLat_piIM_E0 hL (by rw [hdual_piIM, hdual_E0]; exact isLat_piM_E0)
      (by rw [hdual_actM_E0 hg']; exact hL),
    hdual_piIM, hdual_E0, hdual_actM_E0 hg', inf_comm,
    sup_inf_assoc_of_le _ (piM_le_piIM E0), inf_comm]

theorem isInt_dot_of_mem {L : Submodule O2 V4} (hL : L ≤ hdual L) {x y : V4} (hx : x ∈ L)
    (hy : y ∈ L) : IsInt (star x ⬝ᵥ y) := hL hx y hy

theorem isEvenL_Zg {g : Mat 4} (hg : g ∈ unitaryGroup (Fin 4) GaussRat) : IsEvenL (Zg g) := by
  have hE := isEvenL_E0
  have hint : E0 ≤ hdual E0 := hdual_E0.ge
  refine IsEvenL.sup ?_ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    show IsIntQ ((star (piM *ᵥ x) ⬝ᵥ piM *ᵥ x).re / 2)
    rw [piM, sM_mulVec, even_smul_eq, norm_piG]
    exact (show IsIntQ 2 by exact_mod_cast isIntQ_intCast 2).mul (hE x hx)
  · intro x hx
    exact isEvenL_actM_E0 (ct_unitary hg) x hx.2
  · rintro _ ⟨x, hx, rfl⟩ y hy
    have hy' := (mem_actM_of_inv piM_mul_piIM piIM_mul_piM).1 hy.1
    have key : star (piM *ᵥ x) ⬝ᵥ y = -I * (star x ⬝ᵥ piM *ᵥ y) := by
      rw [piM, sM_mulVec, sM_mulVec, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, ← mul_assoc]
      congr 1
      ext <;> simp [piG, I]
    show IsIntQ (star (piM *ᵥ x) ⬝ᵥ y).re
    rw [key]
    exact (isInt_I.neg.mul (hint hx _ hy')).1

end TwoLevel.Bounded
