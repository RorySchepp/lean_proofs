import LeanProofs.Bounded.PairCerts1
import LeanProofs.Bounded.PairCerts2
import LeanProofs.Bounded.PairCerts3
import LeanProofs.Bounded.PairCerts4
import LeanProofs.Bounded.PairCerts5
import LeanProofs.Bounded.PairCerts6
import LeanProofs.Bounded.Local

/-!
# Letters close to `E0`: six gates times an integral unitary

If `y` is a letter with `Near 1 y`, then `yᴴ E0` is an even self-dual neighbour `Y E0` of
`E0` (`Realize.lean`), so `m = Yᴴ yᴴ` fixes `E0` and `m Lstd = w Lstd` for an odd
certificate word `w` (`OddRealize.lean`).  The near-one certificates (`PairCerts*`) give a
word `V` of at most six gates with `Vᴴ Y w` integral, so `Vᴴ yᴴ = (Vᴴ Y w)(wᴴ m)` is
integral (`near1_split`).
-/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix Codes

theorem pairData_all : ∀ p ∈ nbrData, PairData p.2 := by
  simp only [nbrData, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  exact ⟨pairs0, pairs1, pairs2, pairs3, pairs4, pairs5, pairs6, pairs7, pairs8, pairs9, pairs10, pairs11, pairs12, pairs13, pairs14, pairs15, pairs16, pairs17, pairs18, pairs19, pairs20, pairs21, pairs22, pairs23, pairs24, pairs25, pairs26, pairs27, pairs28, pairs29, pairs30, pairs31, pairs32, pairs33, pairs34, pairs35, pairs36, pairs37, pairs38, pairs39, pairs40, pairs41, pairs42, pairs43, pairs44, pairs45⟩

/-- A unitary fixing `E0` is an odd certificate word times an integral unitary. -/
theorem K_splitL {z : Mat 4} (hz : z ∈ unitaryGroup (Fin 4) GaussRat) (hE : actM z E0 = E0) :
    ∃ q ∈ oddData, ∀ l, OddCertL q.2 l → (∀ G ∈ l, IsGt G) ∧ LevLe 0 ((l.prod)ᴴ * z) := by
  have hZ : NbrHyp0 (actM z Lstd) := by
    refine ⟨?_, ?_, hdual_actM_Lstd hz⟩
    · calc actM piM E0 = actM z (actM piM E0) := by rw [actM_comm_piM, hE]
        _ ≤ actM z Lstd := actM_mono (by rw [← sc_one]; exact sc_one_E0_le)
    · calc actM z Lstd ≤ actM z (actM piIM E0) := actM_mono Lstd_le_piIE0
        _ = actM piIM E0 := by rw [actM_comm_piIM, hE]
  obtain ⟨p, hp, hg⟩ := classifyAll (SZ (actM z Lstd)) (fun _ h => h.1) (fun _ _ => SZ_xor hZ)
    (fun _ => SZ_ti hZ) (fun _ _ => SZ_iso hZ) (fun _ hc h => SZ_max hZ hc h)
  rcases List.mem_append.1 hp with hp | hp
  · exfalso
    obtain ⟨y, hy, hZy, -⟩ := realize_of_cert hZ (nbrData_certs p hp) hg (nbrData_length p hp)
    exact not_even_actM_Lstd hz (hZy ▸ isEvenL_E0.actM_unitary hy)
  · refine ⟨p, hp, fun l hl => ?_⟩
    obtain ⟨hl, -, he⟩ := realize_of_oddCertL hZ hl hg (oddData_length p hp)
    refine ⟨hl, levLe_of_sc ?_⟩
    have hP := isGt_prod_mem_unitary hl
    rw [sc_zero, actM_mul, he, ← actM_mul, unitary_ct_mul hP, actM_one]

theorem levLe_zero_of_isIntMat4 {A : Mat 4} (h : IsIntMat4 A) : LevLe 0 A := by
  intro i j; simpa using h i j

/-- **A `Near 1` letter is at most six gates times an integral unitary.** -/
theorem near1_split {y : U4} (h : Near 1 y) :
    ∃ V : List (Mat 4), (∀ G ∈ V, IsGt G) ∧ V.length ≤ 6 ∧
      LevLe 0 ((V.prod)ᴴ * (y : Mat 4)ᴴ) := by
  have h' : Close 1 (actM (y : Mat 4)ᴴ E0) E0 := near_inv h
  have hyU : (y : Mat 4)ᴴ ∈ unitaryGroup (Fin 4) GaussRat := (y⁻¹ : U4).2
  have hZ : NbrHyp (actM (y : Mat 4)ᴴ E0) :=
    ⟨⟨by rw [← sc_one]; exact h'.2,
      (sc_le_iff (k := 1)).1 (by rw [sc_one_piIM]; exact h'.1), hdual_actM_E0 hyU⟩,
      isEvenL_E0.actM_unitary hyU⟩
  obtain ⟨p, hp, hg⟩ := exists_nbrData hZ
  obtain ⟨Y, hcY, hall⟩ := pairData_all p hp
  obtain ⟨hY, hZY⟩ := realize_of_certY hZ.1 hcY hg (nbrData_length p hp)
  have hm : Yᴴ * (y : Mat 4)ᴴ ∈ unitaryGroup (Fin 4) GaussRat :=
    Submonoid.mul_mem _ (unitary_ct_mem hY) hyU
  have hmE : actM (Yᴴ * (y : Mat 4)ᴴ) E0 = E0 := by
    rw [actM_mul, hZY, ← actM_mul, unitary_ct_mul hY, actM_one]
  obtain ⟨q, hq, hk⟩ := K_splitL hm hmE
  obtain ⟨l, hl, V, hV, hV6, hint⟩ := hall q hq
  obtain ⟨hlG, hk0⟩ := hk l hl
  have hP := isGt_prod_mem_unitary hlG
  refine ⟨V, hV, hV6, ?_⟩
  have e : (V.prod)ᴴ * (y : Mat 4)ᴴ =
      ((V.prod)ᴴ * Y * l.prod) * ((l.prod)ᴴ * (Yᴴ * (y : Mat 4)ᴴ)) := by
    have h1 : l.prod * (l.prod)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hP
    have h2 : Y * Yᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 hY
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (l.prod), h1, Matrix.one_mul, ← Matrix.mul_assoc Y, h2,
      Matrix.one_mul]
  rw [e]
  exact (levLe_zero_of_isIntMat4 hint).mul hk0

end TwoLevel.Bounded
