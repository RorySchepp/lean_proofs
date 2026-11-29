import LeanProofs.QuasiReflection.Data

/-!
# Quasi-reflections generate

`exists_qr_word`: every unitary over `GaussRat` is a product of quasi-reflections, one
Householder-type quasi-reflection per column.  (No Legendre hypothesis is needed.)
-/

namespace GaussRat

open Matrix

variable {n : ℕ}

theorem exists_qr_word {M : Mat n} (hM : M ∈ unitaryGroup (Fin n) GaussRat) :
    ∃ w : List (Mat n), (∀ G ∈ w, IsQuasiReflection G) ∧ w.prod = M := by
  refine exists_word_of_step (Q := IsQuasiReflection) (fun _ h => h.mem_unitaryGroup)
    (fun _ h => h.conjTranspose) (P₀ := ∅) ?_ hM (by simp)
  intro P _ C hC hfix j hj
  set x := C *ᵥ e j with hx
  by_cases hxj : x = e j
  · refine ⟨[], by simp, fun i hi => ?_⟩
    rw [List.prod_nil, one_mul]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hxj
    · exact hfix i hi
  obtain ⟨hd, hH⟩ := householder hxj (inner_unitary hC _ _)
  refine ⟨[quasiRefl (e j - x) (gateMu x (e j))], by simpa using hd.isQuasiReflection,
    fun i hi => ?_⟩
  rw [List.prod_singleton, ← mulVec_mulVec]
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact hH
  · have hij : i ≠ j := fun h => hj (h ▸ hi)
    rw [hfix i hi]
    refine quasiRefl_fixes _ ?_
    have h1 : inner (e j) (e i) = 0 := by rw [inner_single_one_left]; simp [hij]
    have h2 : inner x (e i) = 0 := by rw [hx, ← hfix i hi, inner_unitary hC, h1]
    rw [inner_sub_left, h1, h2, sub_zero]

end GaussRat
