import LeanProofs.Bounded.NbrCerts1
import LeanProofs.Bounded.NbrCerts2
import LeanProofs.Bounded.NbrCerts3
import LeanProofs.Bounded.NbrCerts4

/-!
# The step lattice is reached by a unitary

Every even self-dual lattice `Z` with `π E0 ≤ Z ≤ π⁻¹ E0` is `y E0` for one of 46 explicit
unitaries `y`; in particular so is the step lattice `Zg g`.
-/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix Codes

theorem nbrData_certs : ∀ p ∈ nbrData, NbrCert p.2 := by
  simp only [nbrData, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact ⟨cert0, cert1, cert2, cert3, cert4, cert5, cert6, cert7, cert8, cert9, cert10, cert11, cert12, cert13, cert14, cert15, cert16, cert17, cert18, cert19, cert20, cert21, cert22, cert23, cert24, cert25, cert26, cert27, cert28, cert29, cert30, cert31, cert32, cert33, cert34, cert35, cert36, cert37, cert38, cert39, cert40, cert41, cert42, cert43, cert44, cert45⟩

theorem nbrData_length : ∀ p ∈ nbrData, p.2.length = 4 := by
  have : (nbrData.all fun p => p.2.length == 4) = true := by decide +kernel
  simpa only [List.all_eq_true, beq_iff_eq] using this

theorem realize_of_cert {Z : Submodule O2 V4} (hZ : NbrHyp Z) {gens : List ℕ} (hc : NbrCert gens)
    (hg : ∀ g ∈ gens, SZ Z g) (hlen : gens.length = 4) :
    ∃ y ∈ unitaryGroup (Fin 4) GaussRat, Z = actM y E0 := by
  obtain ⟨Y, CG, W, h1, h2, h3, h4⟩ := hc.ex
  have hY : Y ∈ unitaryGroup (Fin 4) GaussRat := Matrix.mem_unitaryGroup_iff.2 h1
  have hle : actM Y E0 ≤ Z := by
    rw [E0_eq_span, actM, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    show Y *ᵥ (eB *ᵥ Pi.single k 1) ∈ Z
    have hk : gens.getD k 0 ∈ gens := by
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact k.2)]
      exact List.getElem_mem _
    have hSg := hg _ hk
    have hpi : piM *ᵥ (Y *ᵥ (eB *ᵥ Pi.single k 1)) =
        eB *ᵥ (cvec (gens.getD k 0) + (2 : GaussRat) • (W *ᵥ Pi.single k 1)) := by
      rw [← h4 k, ← smul_mulVec, ← add_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
        piM, h2]
    have hx : Y *ᵥ (eB *ᵥ Pi.single k 1) =
        piIM *ᵥ (eB *ᵥ (cvec (gens.getD k 0) + (2 : GaussRat) • (W *ᵥ Pi.single k 1))) := by
      rw [← hpi, mulVec_mulVec _ piIM piM, piIM_mul_piM, one_mulVec]
    rw [hx, mem_iff_of_cong hZ ⟨_, isInt_mulVec h3 (single_mem_Lstd k), rfl⟩]
    exact hSg.2
  refine ⟨Y, hY, le_antisymm ?_ hle⟩
  rw [← hZ.sd, ← hdual_actM_E0 hY]
  exact hdual_anti hle

/-- **Realizability.** Every even self-dual neighbour of `E0` is `y E0` for a unitary `y`. -/
theorem nbr_realized {Z : Submodule O2 V4} (hZ : NbrHyp Z) :
    ∃ y ∈ unitaryGroup (Fin 4) GaussRat, Z = actM y E0 := by
  obtain ⟨p, hp, hg⟩ := exists_nbrData hZ
  exact realize_of_cert hZ (nbrData_certs p hp) hg (nbrData_length p hp)

/-- The step lattice `Zg g` is `y E0` for a unitary `y`. -/
theorem Zg_realized {g : Mat 4} (hg : g ∈ unitaryGroup (Fin 4) GaussRat) :
    ∃ y ∈ unitaryGroup (Fin 4) GaussRat, Zg g = actM y E0 :=
  nbr_realized ⟨piE0_le_Zg g, Zg_le_piIE0 g, hdual_Zg hg, isEvenL_Zg hg⟩

end TwoLevel.Bounded
