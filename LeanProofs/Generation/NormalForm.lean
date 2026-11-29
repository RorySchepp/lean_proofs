import LeanProofs.Generation.Reduce
import LeanProofs.Words.Basic

/-!
# Theorem A over `GaussRat`: two-level unitaries generate

`exists_twoLevel_word_on`: a unitary supported on `T` is a product of two-level unitaries
supported on `T`.  `main_list` / `main`: every unitary over `GaussRat` is a product of
two-level unitaries (assuming `Legendre`).
-/

namespace GaussRat

open Matrix

variable {n : ℕ}

theorem exists_twoLevel_word_on (hL : Legendre) {T : Finset (Fin n)} {M : Mat n}
    (hM : M ∈ unitaryGroup (Fin n) GaussRat) (hT : SupportedOn M T) :
    ∃ w : List (Mat n), (∀ G ∈ w, TwoLevelUnitary G ∧ SupportedOn G T) ∧ w.prod = M := by
  refine exists_word_of_step (Q := fun G => TwoLevelUnitary G ∧ SupportedOn G T)
    (fun G hG => hG.1.1) (fun G hG => ⟨hG.1.conjTranspose, hG.2.conjTranspose⟩)
    (P₀ := Tᶜ) ?_ hM fun i hi => hT.mulVec_single (Finset.mem_compl.mp hi) 1
  intro P hP C hC hfix j hj
  set v := C *ᵥ e j
  have hvP : ∀ i ∈ P, v i = 0 := fun i hi =>
    unitary_mulVec_single_apply hC (fun h => hj (h ▸ hi)) (hfix i hi)
  have hsub : supp v ∪ {j} ⊆ T := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi | hi
    · by_contra hiT
      exact mem_supp.mp hi (hvP i (hP (Finset.mem_compl.mpr hiT)))
    · rw [Finset.mem_singleton.mp hi]
      by_contra hjT
      exact hj (hP (Finset.mem_compl.mpr hjT))
  obtain ⟨l, hl, hw⟩ :=
    (reach_single hL j v (isUnitVec_unitary hC (isUnitVec_single j))).exists_word
  have hS := supportedOn_list_prod l fun G hG => (hl G hG).2
  refine ⟨l, fun G hG => ⟨(hl G hG).1, (hl G hG).2.mono hsub⟩, fun i hi => ?_⟩
  rw [← mulVec_mulVec]
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact hw
  · rw [hfix i hi]
    refine hS.mulVec_single ?_ 1
    rw [Finset.mem_union, not_or, not_mem_supp, Finset.mem_singleton]
    exact ⟨hvP i hi, fun h => hj (h ▸ hi)⟩

theorem main_list (hL : Legendre) {M : Mat n} (hM : M ∈ unitaryGroup (Fin n) GaussRat) :
    ∃ l : List (Mat n), (∀ G ∈ l, TwoLevelUnitary G) ∧ l.prod = M := by
  obtain ⟨l, hl, hp⟩ := exists_twoLevel_word_on hL hM (supportedOn_univ M)
  exact ⟨l, fun G hG => (hl G hG).1, hp⟩

theorem main (hL : Legendre) :
    unitaryGroup (Fin n) GaussRat ≤ Submonoid.closure {G | TwoLevelUnitary G} := by
  intro M hM
  obtain ⟨l, hl, rfl⟩ := main_list hL hM
  exact Submonoid.list_prod_mem _ fun G hG => Submonoid.subset_closure (hl G hG)

end GaussRat
