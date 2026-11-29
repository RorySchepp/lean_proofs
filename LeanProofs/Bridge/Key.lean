import LeanProofs.Bridge.GateSys
import LeanProofs.Key.Main

/-!
# KEY for complex matrices

Transfers KEY (`GaussRat.Key.keyStatement`) from matrices over `GaussRat` to complex matrices with
Gaussian-rational entries, in the shape of `TwoLevel.key` in `MainTheorems`.
-/

open Matrix

namespace TwoLevel.Bridge

open GaussRat (Mat toComplex)

local notation "toC" => GaussRat.toComplex

/-- Same as `TwoLevel.keyGram`: the Gram matrix `diag(N, 1, 1)`. -/
noncomputable def kg (N : ℚ) : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![(N : ℂ), 1, 1]

/-- Same as `TwoLevel.IsKeyUnitary`. -/
def IsKU (N : ℚ) (M : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  Mᴴ * kg N * M = kg N ∧ ∀ i j, IsGR (M i j)

/-- Same as `TwoLevel.SupportedOn`. -/
def SuppC {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (S : Finset (Fin n)) : Prop :=
  ∀ a b, (a ∉ S ∨ b ∉ S) → M a b = (1 : Matrix (Fin n) (Fin n) ℂ) a b

theorem map_gram (N : ℚ) : (GaussRat.Key.gram N).map toC = kg N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [GaussRat.Key.gram, kg]

theorem map_form (N : ℚ) (A : Mat 3) :
    (Aᴴ * GaussRat.Key.gram N * A).map toC = (A.map toC)ᴴ * kg N * A.map toC := by
  rw [Matrix.map_mul, Matrix.map_mul, map_gram,
    conjTranspose_map _ GaussRat.toComplex_semiconj]

theorem isKU_map_iff (N : ℚ) (A : Mat 3) :
    IsKU N (A.map toC) ↔ GaussRat.Key.IsGUnitary N A := by
  unfold IsKU GaussRat.Key.IsGUnitary
  rw [← map_form, ← map_gram]
  exact ⟨fun h => Matrix.map_injective GaussRat.toComplex_injective h.1,
    fun h => ⟨by rw [h], fun i j => isGR_toC (A i j)⟩⟩

theorem suppC_map {A : Mat 3} {S : Finset (Fin 3)} (h : GaussRat.SupportedOn A S) :
    SuppC (A.map toC) S := by
  intro a b hab
  have e : ((1 : Mat 3).map toC) a b = (1 : Matrix (Fin 3) (Fin 3) ℂ) a b := by
    rw [Matrix.map_one toC (map_zero _) (map_one _)]
  rw [Matrix.map_apply, h a b hab, ← e, Matrix.map_apply]

/-- **KEY** for complex matrices. -/
theorem key {N : ℚ} (hN : 0 < N) (M : Matrix (Fin 3) (Fin 3) ℂ) (hM : IsKU N M) :
    M ∈ Submonoid.closure
      {A | IsKU N A ∧ (SuppC A {1, 2} ∨ SuppC A {0, 2} ∨ SuppC A {0, 1})} := by
  choose M' hM' using fun i j => exists_of_isGR (hM.2 i j)
  have hmap : (Matrix.of M').map toC = M := by ext i j; exact hM' i j
  have hU : GaussRat.Key.IsGUnitary N (Matrix.of M') :=
    (isKU_map_iff N _).mp (by rw [hmap]; exact hM)
  let f : Mat 3 →* Matrix (Fin 3) (Fin 3) ℂ := (toComplex.mapMatrix).toMonoidHom
  have hcl : f (Matrix.of M') ∈ Submonoid.closure (f '' GaussRat.Key.keyGens N) := by
    rw [← MonoidHom.map_mclosure]
    exact Submonoid.mem_map_of_mem f (GaussRat.Key.keyStatement hN _ hU)
  rw [← hmap]
  refine Submonoid.closure_mono ?_ hcl
  rintro _ ⟨A, ⟨hA, hS⟩, rfl⟩
  refine ⟨(isKU_map_iff N A).mpr hA, ?_⟩
  rcases hS with h | h | h
  · exact Or.inl (suppC_map h)
  · exact Or.inr (Or.inl (suppC_map h))
  · exact Or.inr (Or.inr (suppC_map h))

end TwoLevel.Bridge
