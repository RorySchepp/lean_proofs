import LeanProofs.Archive.Level

namespace GaussRat

open Matrix

variable {n : ℕ}

def inv (w : List (Mat n)) : List (Mat n) := (w.map conjTranspose).reverse

@[simp] theorem inv_nil : inv ([] : List (Mat n)) = [] := rfl

theorem inv_cons (G : Mat n) (w : List (Mat n)) : inv (G :: w) = inv w ++ [Gᴴ] := by
  simp [inv]

theorem inv_append (w w' : List (Mat n)) : inv (w ++ w') = inv w' ++ inv w := by
  simp [inv]

theorem inv_inv (w : List (Mat n)) : inv (inv w) = w := by
  simp [inv, List.map_reverse, Function.comp_def]

theorem prod_inv (w : List (Mat n)) : (inv w).prod = (w.prod)ᴴ := by
  rw [inv, conjTranspose_list_prod]

theorem mem_inv {w : List (Mat n)} {G : Mat n} : G ∈ inv w ↔ ∃ H ∈ w, Hᴴ = G := by
  simp [inv]

theorem forall_mem_inv {P : Mat n → Prop} (hP : ∀ G, P G → P Gᴴ) {w : List (Mat n)}
    (hw : ∀ G ∈ w, P G) : ∀ G ∈ inv w, P G := by
  intro G hG
  obtain ⟨H, hH, rfl⟩ := mem_inv.mp hG
  exact hP H (hw H hH)

inductive WordEquiv (R : List (Mat n) → List (Mat n) → Prop) :
    List (Mat n) → List (Mat n) → Prop
  | rel {v w : List (Mat n)} : R v w → WordEquiv R v w
  | refl {w : List (Mat n)} : WordEquiv R w w
  | symm {v w : List (Mat n)} : WordEquiv R v w → WordEquiv R w v
  | trans {u v w : List (Mat n)} : WordEquiv R u v → WordEquiv R v w → WordEquiv R u w
  | append {v v' w w' : List (Mat n)} :
      WordEquiv R v v' → WordEquiv R w w' → WordEquiv R (v ++ w) (v' ++ w')

namespace WordEquiv

variable {R : List (Mat n) → List (Mat n) → Prop} {u v w v' w' : List (Mat n)}

instance : Trans (WordEquiv R) (WordEquiv R) (WordEquiv R) := ⟨WordEquiv.trans⟩

theorem prod_eq (hR : ∀ v w, R v w → v.prod = w.prod) (h : WordEquiv R v w) :
    v.prod = w.prod := by
  induction h with
  | rel h => exact hR _ _ h
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | append _ _ ih₁ ih₂ => rw [List.prod_append, List.prod_append, ih₁, ih₂]

theorem of_eq (h : v = w) : WordEquiv R v w := h ▸ .refl

theorem append_left (h : WordEquiv R v w) (a : List (Mat n)) : WordEquiv R (a ++ v) (a ++ w) :=
  .append .refl h

theorem append_right (h : WordEquiv R v w) (b : List (Mat n)) : WordEquiv R (v ++ b) (w ++ b) :=
  .append h .refl

theorem cons (h : WordEquiv R v w) (G : Mat n) : WordEquiv R (G :: v) (G :: w) :=
  h.append_left [G]

theorem congr (h : WordEquiv R v w) (a b : List (Mat n)) :
    WordEquiv R (a ++ v ++ b) (a ++ w ++ b) :=
  (h.append_left a).append_right b

theorem inv_mul (hw : ∀ G ∈ w, WordEquiv R [Gᴴ, G] []) : WordEquiv R (inv w ++ w) [] := by
  induction w with
  | nil => exact .refl
  | cons G w ih =>
    have ih' := ih fun H hH => hw H (List.mem_cons_of_mem _ hH)
    have h1 : WordEquiv R (inv (G :: w) ++ G :: w) (inv w ++ [Gᴴ, G] ++ w) :=
      .of_eq (by simp [inv_cons])
    have h2 : WordEquiv R (inv w ++ [Gᴴ, G] ++ w) (inv w ++ [] ++ w) :=
      (hw G List.mem_cons_self).congr _ _
    exact h1.trans (h2.trans (by simpa using ih'))

theorem mul_inv (hw : ∀ G ∈ w, WordEquiv R [G, Gᴴ] []) : WordEquiv R (w ++ inv w) [] := by
  have := inv_mul (R := R) (w := inv w) fun G hG => by
    obtain ⟨H, hH, rfl⟩ := mem_inv.mp hG
    simpa using hw H hH
  rwa [inv_inv] at this

theorem of_inv_cancel_and_trivial {P : Mat n → Prop}
    (hU : ∀ G, P G → G ∈ unitaryGroup (Fin n) GaussRat) (hP : ∀ G, P G → P Gᴴ)
    (hc : ∀ G, P G → WordEquiv R [Gᴴ, G] [])
    (htriv : ∀ w, (∀ G ∈ w, P G) → w.prod = 1 → WordEquiv R w [])
    (hv : ∀ G ∈ v, P G) (hw : ∀ G ∈ w, P G) (h : v.prod = w.prod) : WordEquiv R v w := by
  have hwU : w.prod ∈ unitaryGroup (Fin n) GaussRat :=
    Submonoid.list_prod_mem _ fun G hG => hU G (hw G hG)
  have h1 : WordEquiv R v (v ++ inv w ++ w) := by
    have := (inv_mul (R := R) (w := w) fun G hG => hc G (hw G hG)).symm.append_left v
    simpa [List.append_assoc] using this
  have h2 : WordEquiv R (v ++ inv w) [] := by
    refine htriv _ (fun G hG => ?_) ?_
    · rcases List.mem_append.mp hG with hG | hG
      · exact hv G hG
      · exact forall_mem_inv hP hw G hG
    · rw [List.prod_append, prod_inv, h, unitary_mul_ct hwU]
  exact h1.trans (by simpa using h2.append_right w)

end WordEquiv

theorem exists_word_of_step {Q : Mat n → Prop}
    (hU : ∀ G, Q G → G ∈ unitaryGroup (Fin n) GaussRat) (hQ : ∀ G, Q G → Q Gᴴ)
    {P₀ : Finset (Fin n)}
    (step : ∀ P : Finset (Fin n), P₀ ⊆ P → ∀ C ∈ unitaryGroup (Fin n) GaussRat,
      (∀ i ∈ P, C *ᵥ e i = e i) → ∀ j ∉ P,
      ∃ l : List (Mat n), (∀ G ∈ l, Q G) ∧ ∀ i ∈ insert j P, (l.prod * C) *ᵥ e i = e i)
    {C : Mat n} (hC : C ∈ unitaryGroup (Fin n) GaussRat) (hfix : ∀ i ∈ P₀, C *ᵥ e i = e i) :
    ∃ w : List (Mat n), (∀ G ∈ w, Q G) ∧ w.prod = C := by
  suffices H : ∀ k (P : Finset (Fin n)), P₀ ⊆ P → Pᶜ.card = k →
      ∀ C ∈ unitaryGroup (Fin n) GaussRat, (∀ i ∈ P, C *ᵥ e i = e i) →
      ∃ w : List (Mat n), (∀ G ∈ w, Q G) ∧ w.prod = C from H _ P₀ subset_rfl rfl C hC hfix
  intro k
  induction k with
  | zero =>
    intro P _ hP C _ hfix
    rw [Finset.card_eq_zero, Finset.compl_eq_empty_iff] at hP
    exact ⟨[], by simp, (eq_one_of_mulVec_single fun i => hfix i (hP ▸ Finset.mem_univ i)).symm⟩
  | succ k ih =>
    intro P hP₀ hP C hC hfix
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < Pᶜ.card by omega)
    rw [Finset.mem_compl] at hj
    obtain ⟨l, hl, hl'⟩ := step P hP₀ C hC hfix j hj
    have hW : l.prod ∈ unitaryGroup (Fin n) GaussRat :=
      Submonoid.list_prod_mem _ fun G hG => hU G (hl G hG)
    obtain ⟨w, hw, hwp⟩ := ih (insert j P) (hP₀.trans (Finset.subset_insert _ _))
      (by rw [Finset.compl_insert, Finset.card_erase_of_mem (Finset.mem_compl.mpr hj)]; omega)
      (l.prod * C) (Submonoid.mul_mem _ hW hC) hl'
    refine ⟨inv l ++ w, fun G hG => ?_, ?_⟩
    · rcases List.mem_append.mp hG with hG | hG
      · exact forall_mem_inv hQ hl G hG
      · exact hw G hG
    · rw [List.prod_append, hwp, prod_inv, ← mul_assoc, unitary_ct_mul hW, one_mul]

end GaussRat
