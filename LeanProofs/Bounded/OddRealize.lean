import LeanProofs.Bounded.OddCerts1
import LeanProofs.Bounded.OddCerts2
import LeanProofs.Bounded.OddCerts3
import LeanProofs.Bounded.OddCerts4
import LeanProofs.Bounded.CodesAll
import LeanProofs.Bounded.Local

/-!
# Letters of height `0`: a short word times an integral unitary

A unitary `z` with `z E0 = E0` maps `Lstd` to an odd self-dual lattice `Z` with
`π E0 ≤ Z ≤ π⁻¹ E0`.  By the classification (`CodesAll.classifyAll`) and the certificates
(`OddCerts*`), `Z = w Lstd` for a word `w` of at most four gates (`odd_realized`), so
`z = w k` with `k` integral (`K_split`).
-/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix Codes

theorem piG_eB_int : IsIntMat4 (piG • eB) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [eB, piG, IsInt, IsIntQ] <;> norm_num

theorem piG_eBinv_int : IsIntMat4 (piG • eBinv) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [eBinv, piG, IsInt, IsIntQ] <;> norm_num

theorem sc_one_E0_le : sc 1 E0 ≤ Lstd := by
  rintro _ ⟨y, hy, rfl⟩
  have hy' := mem_E0.1 hy
  have := isInt_mulVec piG_eB_int hy'
  convert this using 1
  show sM (piG ^ 1) *ᵥ y = _
  rw [sM_mulVec, smul_mulVec, mulVec_mulVec, eB_mul_eBinv, one_mulVec, pow_one]

theorem sc_one_Lstd_le : sc 1 Lstd ≤ E0 := by
  rintro _ ⟨y, hy, rfl⟩
  refine mem_E0.2 ?_
  have := isInt_mulVec piG_eBinv_int hy
  convert this using 1
  show eBinv *ᵥ (sM (piG ^ 1) *ᵥ y) = _
  rw [sM_mulVec, mulVec_smul, smul_mulVec, pow_one]

theorem levLe_of_sc {ℓ : ℕ} {g : Mat 4} (h : sc ℓ (actM g Lstd) ≤ Lstd) : LevLe ℓ g := by
  intro i j
  have hm : sM (piG ^ ℓ) *ᵥ (g *ᵥ Pi.single j 1) ∈ sc ℓ (actM g Lstd) :=
    ⟨_, ⟨_, single_mem_Lstd j, rfl⟩, rfl⟩
  have := h hm i
  simpa [sM_mulVec, Matrix.mulVec_single_one] using this

theorem oddData_certs : ∀ p ∈ oddData, OddCert p.2 := by
  simp only [oddData, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact ⟨⟨_, ocert0⟩, ⟨_, ocert1⟩, ⟨_, ocert2⟩, ⟨_, ocert3⟩, ⟨_, ocert4⟩, ⟨_, ocert5⟩, ⟨_, ocert6⟩, ⟨_, ocert7⟩, ⟨_, ocert8⟩, ⟨_, ocert9⟩, ⟨_, ocert10⟩, ⟨_, ocert11⟩, ⟨_, ocert12⟩, ⟨_, ocert13⟩, ⟨_, ocert14⟩, ⟨_, ocert15⟩, ⟨_, ocert16⟩, ⟨_, ocert17⟩, ⟨_, ocert18⟩, ⟨_, ocert19⟩, ⟨_, ocert20⟩, ⟨_, ocert21⟩, ⟨_, ocert22⟩, ⟨_, ocert23⟩, ⟨_, ocert24⟩, ⟨_, ocert25⟩, ⟨_, ocert26⟩, ⟨_, ocert27⟩, ⟨_, ocert28⟩, ⟨_, ocert29⟩, ⟨_, ocert30⟩, ⟨_, ocert31⟩, ⟨_, ocert32⟩, ⟨_, ocert33⟩, ⟨_, ocert34⟩, ⟨_, ocert35⟩, ⟨_, ocert36⟩, ⟨_, ocert37⟩, ⟨_, ocert38⟩, ⟨_, ocert39⟩, ⟨_, ocert40⟩, ⟨_, ocert41⟩, ⟨_, ocert42⟩, ⟨_, ocert43⟩, ⟨_, ocert44⟩, ⟨_, ocert45⟩, ⟨_, ocert46⟩, ⟨_, ocert47⟩, ⟨_, ocert48⟩, ⟨_, ocert49⟩, ⟨_, ocert50⟩, ⟨_, ocert51⟩, ⟨_, ocert52⟩, ⟨_, ocert53⟩, ⟨_, ocert54⟩, ⟨_, ocert55⟩, ⟨_, ocert56⟩, ⟨_, ocert57⟩, ⟨_, ocert58⟩, ⟨_, ocert59⟩, ⟨_, ocert60⟩, ⟨_, ocert61⟩, ⟨_, ocert62⟩, ⟨_, ocert63⟩, ⟨_, ocert64⟩, ⟨_, ocert65⟩, ⟨_, ocert66⟩, ⟨_, ocert67⟩, ⟨_, ocert68⟩, ⟨_, ocert69⟩, ⟨_, ocert70⟩, ⟨_, ocert71⟩, ⟨_, ocert72⟩, ⟨_, ocert73⟩, ⟨_, ocert74⟩, ⟨_, ocert75⟩, ⟨_, ocert76⟩, ⟨_, ocert77⟩, ⟨_, ocert78⟩, ⟨_, ocert79⟩, ⟨_, ocert80⟩, ⟨_, ocert81⟩, ⟨_, ocert82⟩, ⟨_, ocert83⟩, ⟨_, ocert84⟩, ⟨_, ocert85⟩, ⟨_, ocert86⟩, ⟨_, ocert87⟩, ⟨_, ocert88⟩, ⟨_, ocert89⟩, ⟨_, ocert90⟩, ⟨_, ocert91⟩, ⟨_, ocert92⟩, ⟨_, ocert93⟩, ⟨_, ocert94⟩, ⟨_, ocert95⟩, ⟨_, ocert96⟩, ⟨_, ocert97⟩, ⟨_, ocert98⟩, ⟨_, ocert99⟩, ⟨_, ocert100⟩, ⟨_, ocert101⟩, ⟨_, ocert102⟩, ⟨_, ocert103⟩, ⟨_, ocert104⟩⟩


theorem oddData_length : ∀ p ∈ oddData, p.2.length = 4 := by
  have : (oddData.all fun p => p.2.length == 4) = true := by decide +kernel
  simpa only [List.all_eq_true, beq_iff_eq] using this

theorem hdual_actM_Lstd {g : Mat 4} (hg : g ∈ unitaryGroup (Fin 4) GaussRat) :
    hdual (actM g Lstd) = actM g Lstd := by
  rw [hdual_actM_unitary hg, hdual_Lstd]

/-- A certificate gives `Z = w Lstd` for a word `w` of at most four gates. -/
theorem realize_of_oddCertL {Z : Submodule O2 V4} (hZ : NbrHyp0 Z) {gens : List ℕ}
    {l : List (Mat 4)} (hc : OddCertL gens l) (hg : ∀ g ∈ gens, SZ Z g) (hlen : gens.length = 4) :
    (∀ G ∈ l, IsGt G) ∧ l.length ≤ 4 ∧ Z = actM l.prod Lstd := by
  obtain ⟨CG, W, hl, hl4, h2, h3, h4⟩ := hc
  have hP := isGt_prod_mem_unitary hl
  have hM : piM * l.prod = eB * (CG + (2 : GaussRat) • W) := by
    rw [← h2, ← Matrix.mul_assoc, Matrix.mul_smul, eB_mul_eBinv, piM, sM]
  have hle : actM l.prod Lstd ≤ Z := by
    rw [Lstd_eq_span, actM, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    show l.prod *ᵥ Pi.single k 1 ∈ Z
    have hk : gens.getD k 0 ∈ gens := by
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact k.2)]
      exact List.getElem_mem _
    have hSg := hg _ hk
    have hpi : piM *ᵥ (l.prod *ᵥ Pi.single k 1) =
        eB *ᵥ (cvec (gens.getD k 0) + (2 : GaussRat) • (W *ᵥ Pi.single k 1)) := by
      rw [mulVec_mulVec, hM, ← mulVec_mulVec, add_mulVec, smul_mulVec, h4 k]
    have hx : l.prod *ᵥ Pi.single k 1 =
        piIM *ᵥ (eB *ᵥ (cvec (gens.getD k 0) + (2 : GaussRat) • (W *ᵥ Pi.single k 1))) := by
      rw [← hpi, mulVec_mulVec _ piIM piM, piIM_mul_piM, one_mulVec]
    rw [hx, mem_iff_of_cong hZ ⟨_, isInt_mulVec h3 (single_mem_Lstd k), rfl⟩]
    exact hSg.2
  refine ⟨hl, hl4, le_antisymm ?_ hle⟩
  rw [← hZ.sd, ← hdual_actM_Lstd hP]
  exact hdual_anti hle

theorem realize_of_oddCert {Z : Submodule O2 V4} (hZ : NbrHyp0 Z) {gens : List ℕ}
    (hc : OddCert gens) (hg : ∀ g ∈ gens, SZ Z g) (hlen : gens.length = 4) :
    ∃ l : List (Mat 4), (∀ G ∈ l, IsGt G) ∧ l.length ≤ 4 ∧ Z = actM l.prod Lstd := by
  obtain ⟨l, hc⟩ := hc
  exact ⟨l, realize_of_oddCertL hZ hc hg hlen⟩

/-- **Odd self-dual neighbours of `E0` are reached from `Lstd` by at most four gates.** -/
theorem odd_realized {Z : Submodule O2 V4} (hZ : NbrHyp0 Z) (hodd : ¬ IsEvenL Z) :
    ∃ l : List (Mat 4), (∀ G ∈ l, IsGt G) ∧ l.length ≤ 4 ∧ Z = actM l.prod Lstd := by
  obtain ⟨p, hp, hg⟩ := classifyAll (SZ Z) (fun _ h => h.1) (fun _ _ => SZ_xor hZ)
    (fun _ => SZ_ti hZ) (fun _ _ => SZ_iso hZ) (fun _ hc h => SZ_max hZ hc h)
  rcases List.mem_append.1 hp with hp | hp
  · exfalso
    obtain ⟨y, hy, hZy, -⟩ := realize_of_cert hZ (nbrData_certs p hp) hg (nbrData_length p hp)
    exact hodd (hZy ▸ isEvenL_E0.actM_unitary hy)
  · exact realize_of_oddCert hZ (oddData_certs p hp) hg (oddData_length p hp)

theorem actM_comm_piM (g : Mat 4) (L : Submodule O2 V4) :
    actM g (actM piM L) = actM piM (actM g L) := by
  rw [← actM_mul, ← actM_mul, piM, sM_comm]

theorem actM_comm_piIM (g : Mat 4) (L : Submodule O2 V4) :
    actM g (actM piIM L) = actM piIM (actM g L) := by
  rw [← actM_mul, ← actM_mul, piIM, sM_comm]

theorem Lstd_le_piIE0 : Lstd ≤ actM piIM E0 := by
  intro x hx
  rw [mem_actM_of_inv piM_mul_piIM piIM_mul_piM]
  have : sM (piG ^ 1) *ᵥ x ∈ E0 := sc_one_Lstd_le ⟨x, hx, rfl⟩
  rwa [pow_one] at this

theorem not_even_actM_Lstd {g : Mat 4} (hg : g ∈ unitaryGroup (Fin 4) GaussRat) :
    ¬ IsEvenL (actM g Lstd) := by
  intro h
  have hx : g *ᵥ Pi.single 3 1 ∈ actM g Lstd := ⟨_, single_mem_Lstd 3, rfl⟩
  have h1 := h _ hx
  have hu := isUnitVec_unitary hg (isUnitVec_single 3)
  have e : (star (g *ᵥ Pi.single 3 1) ⬝ᵥ (g *ᵥ Pi.single 3 1)).re = 1 := by
    have := inner_self (g *ᵥ GaussRat.e 3)
    unfold IsUnitVec at hu
    rw [hu, inner_eq_dotProduct] at this
    simpa [GaussRat.e] using congrArg GaussRat.re this
  rw [e] at h1
  revert h1
  simp [IsIntQ]

/-- **A letter of height `0` is a word of at most four gates times an integral unitary.** -/
theorem K_split {z : Mat 4} (hz : z ∈ unitaryGroup (Fin 4) GaussRat) (hE : actM z E0 = E0) :
    ∃ l : List (Mat 4), (∀ G ∈ l, IsGt G) ∧ l.length ≤ 4 ∧ LevLe 0 ((l.prod)ᴴ * z) := by
  have hZ : NbrHyp0 (actM z Lstd) := by
    refine ⟨?_, ?_, hdual_actM_Lstd hz⟩
    · calc actM piM E0 = actM z (actM piM E0) := by rw [actM_comm_piM, hE]
        _ ≤ actM z Lstd := actM_mono (by rw [← sc_one]; exact sc_one_E0_le)
    · calc actM z Lstd ≤ actM z (actM piIM E0) := actM_mono Lstd_le_piIE0
        _ = actM piIM E0 := by rw [actM_comm_piIM, hE]
  obtain ⟨l, hl, hl4, he⟩ := odd_realized hZ (not_even_actM_Lstd hz)
  refine ⟨l, hl, hl4, levLe_of_sc ?_⟩
  have hP := isGt_prod_mem_unitary hl
  rw [sc_zero, actM_mul, he, ← actM_mul, unitary_ct_mul hP, actM_one]

end TwoLevel.Bounded
