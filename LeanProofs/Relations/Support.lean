import LeanProofs.Relations.Words

/-!
# Supports, fixed vectors and words on a set of wires

A unitary that fixes a basis vector `e s` is supported away from `s`
(`SupportedOn.erase_of_fixes`).  With Theorem A this gives `exists_word_on`: a unitary
supported on `A` is a word of two-level unitaries on `A`.
-/

namespace GaussRat

open Matrix

variable {n : ℕ} {A B T : Finset (Fin n)}

theorem SupportedOn.mulVec_apply_of_not_mem {G : Mat n} (h : SupportedOn G A) {a : Fin n}
    (ha : a ∉ A) (v : Fin n → GaussRat) : (G *ᵥ v) a = v a := by
  simp [mulVec, dotProduct, h.apply_of_left ha]

theorem SupportedOn.mulVec_of_vanish {G : Mat n} (h : SupportedOn G A) {v : Fin n → GaussRat}
    (hv : ∀ k ∈ A, v k = 0) : G *ᵥ v = v := by
  funext a
  by_cases ha : a ∈ A
  · rw [hv a ha]
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ∈ A
    · simp [hv k hk]
    · have hak : a ≠ k := fun h' => hk (h' ▸ ha)
      rw [h.apply_of_right a hk]
      simp [hak]
  · exact h.mulVec_apply_of_not_mem ha v

theorem supp_mulVec_subset {G : Mat n} (h : SupportedOn G A) {v : Fin n → GaussRat}
    (hv : supp v ⊆ A) : supp (G *ᵥ v) ⊆ A := by
  intro k hk
  by_contra hkA
  rw [mem_supp, h.mulVec_apply_of_not_mem hkA] at hk
  exact hkA (hv (mem_supp.mpr hk))

theorem apply_of_mulVec_single {X : Mat n} {s : Fin n} (h : X *ᵥ e s = e s) (a : Fin n) :
    X a s = (1 : Mat n) a s := by
  have := congrFun h a
  rw [mulVec_single_one] at this
  rw [Matrix.one_apply]
  simpa [Pi.single_apply] using this

theorem SupportedOn.erase_of_fixes {M : Mat n} (hM : M ∈ unitaryGroup (Fin n) GaussRat)
    (h : SupportedOn M T) {s : Fin n} (hs : M *ᵥ e s = e s) : SupportedOn M (T.erase s) := by
  have hs' : Mᴴ *ᵥ e s = e s := by
    conv_lhs => rw [← hs, mulVec_mulVec, unitary_ct_mul hM, one_mulVec]
  intro a b hab
  by_cases haT : a ∈ T
  · by_cases hbT : b ∈ T
    · have : a = s ∨ b = s := by
        rcases hab with ha | hb
        · exact Or.inl (by by_contra h'; exact ha (Finset.mem_erase.mpr ⟨h', haT⟩))
        · exact Or.inr (by by_contra h'; exact hb (Finset.mem_erase.mpr ⟨h', hbT⟩))
      rcases this with rfl | rfl
      · have := apply_of_mulVec_single hs' b
        rw [conjTranspose_apply] at this
        rw [← star_star (M a b), this, Matrix.one_apply, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp
        · simp [hab, Ne.symm hab]
      · exact apply_of_mulVec_single hs a
    · exact h a b (Or.inr hbT)
  · exact h a b (Or.inl haT)

theorem SupportedOn.sdiff_of_fixes {M : Mat n} (hM : M ∈ unitaryGroup (Fin n) GaussRat)
    (h : SupportedOn M T) {R : Finset (Fin n)} (hR : ∀ s ∈ R, M *ᵥ e s = e s) :
    SupportedOn M (T \ R) := by
  induction R using Finset.induction_on with
  | empty => simpa using h
  | insert s R _ ih =>
    rw [Finset.sdiff_insert]
    exact (ih fun k hk => hR k (Finset.mem_insert_of_mem hk)).erase_of_fixes hM
      (hR s (Finset.mem_insert_self s R))

theorem gate_self (x : Fin n → GaussRat) : gate x x = 1 := by
  simp [gate, quasiRefl]

theorem gate_mem' {x y : Fin n → GaussRat} (h : nrmSq x = nrmSq y) :
    gate x y ∈ unitaryGroup (Fin n) GaussRat := by
  by_cases hxy : x = y
  · subst hxy; rw [gate_self]; exact one_mem _
  · exact gate_mem_unitaryGroup hxy (by rw [inner_self, inner_self, h])

theorem gate_mulVec' {x y : Fin n → GaussRat} (h : nrmSq x = nrmSq y) : gate x y *ᵥ x = y := by
  by_cases hxy : x = y
  · subst hxy; rw [gate_self, one_mulVec]
  · exact gate_mulVec hxy (by rw [inner_self, inner_self, h])

theorem diffSet_subset {x y : Fin n → GaussRat} (hx : supp x ⊆ A) (hy : supp y ⊆ A)
    (hag : ∀ k ∈ B, x k = y k) : diffSet x y ⊆ A \ B := by
  intro k hk
  simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  refine Finset.mem_sdiff.mpr ⟨?_, fun hB => hk (hag k hB)⟩
  by_contra hkA
  have h1 : x k = 0 := not_mem_supp.mp fun h => hkA (hx h)
  have h2 : y k = 0 := not_mem_supp.mp fun h => hkA (hy h)
  exact hk (h1.trans h2.symm)

theorem diffSet_subset_of_agree {x y : Fin n → GaussRat} {R : Finset (Fin n)}
    (h : ∀ k ∉ R, x k = y k) : diffSet x y ⊆ R := by
  intro k hk
  simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk
  by_contra hkR
  exact hk (h k hkR)

theorem diffSet_subset' {x y : Fin n → GaussRat} (hx : supp x ⊆ A) (hy : supp y ⊆ A) :
    diffSet x y ⊆ A := by
  simpa using diffSet_subset (B := ∅) hx hy (by simp)

theorem exists_word_on (hL : Legendre) {M : Mat n} (hM : M ∈ unitaryGroup (Fin n) GaussRat)
    (hT : SupportedOn M T) : ∃ w, OnW T w ∧ w.prod = M :=
  exists_twoLevel_word_on hL hM hT

theorem exists_word_of_gate (hL : Legendre) {x y : Fin n → GaussRat} (h : nrmSq x = nrmSq y)
    (hA : diffSet x y ⊆ A) : ∃ w, OnW A w ∧ w.prod = gate x y :=
  exists_word_on hL (gate_mem' h) ((gate_supportedOn x y).mono hA)

end GaussRat
