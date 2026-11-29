import LeanProofs.Generation.NormalForm

/-!
# Words on a set of wires and the relations `EquivK k`

* `OnW S w`: every letter of `w` is a two-level unitary supported on `S`.
* `FewStepK k x y`: `x` and `y` lie on a common set of at most `k` wires and have the same
  product; `EquivK k` is the congruence it generates, and `Equiv5 = EquivK 5`.
* Letters on disjoint wires commute up to `EquivK k` for `k ≥ 4` (`EquivK.swap`).
-/

namespace GaussRat

open Matrix

variable {n : ℕ}

def OnW (S : Finset (Fin n)) (w : List (Mat n)) : Prop :=
  ∀ G ∈ w, TwoLevelUnitary G ∧ SupportedOn G S

def FewStepK (k : ℕ) (x y : List (Mat n)) : Prop :=
  ∃ W : Finset (Fin n), W.card ≤ k ∧ OnW W x ∧ OnW W y ∧ x.prod = y.prod

abbrev EquivK (k : ℕ) : List (Mat n) → List (Mat n) → Prop := WordEquiv (FewStepK k)

abbrev FewStep : List (Mat n) → List (Mat n) → Prop := FewStepK 5

abbrev Equiv5 : List (Mat n) → List (Mat n) → Prop := EquivK 5

variable {k : ℕ} {S T A B : Finset (Fin n)} {w w' : List (Mat n)}

theorem OnW.mono (h : OnW S w) (hST : S ⊆ T) : OnW T w :=
  fun G hG => ⟨(h G hG).1, (h G hG).2.mono hST⟩

theorem OnW.append (h : OnW S w) (h' : OnW S w') : OnW S (w ++ w') := by
  intro G hG
  rcases List.mem_append.mp hG with hG | hG
  · exact h G hG
  · exact h' G hG

theorem OnW.nil : OnW S ([] : List (Mat n)) := fun _ h => absurd h List.not_mem_nil

theorem onW_cons {G : Mat n} : OnW S (G :: w) ↔ (TwoLevelUnitary G ∧ SupportedOn G S) ∧ OnW S w := by
  simp [OnW]

theorem onW_append : OnW S (w ++ w') ↔ OnW S w ∧ OnW S w' := by
  simp only [OnW, List.mem_append]
  exact ⟨fun h => ⟨fun G hG => h G (Or.inl hG), fun G hG => h G (Or.inr hG)⟩,
    fun h G hG => hG.elim (h.1 G) (h.2 G)⟩

theorem onW_singleton {G : Mat n} : OnW S [G] ↔ TwoLevelUnitary G ∧ SupportedOn G S := by
  simp [OnW]

theorem OnW.prod_mem (h : OnW S w) : w.prod ∈ unitaryGroup (Fin n) GaussRat :=
  Submonoid.list_prod_mem _ fun G hG => (h G hG).1.1

theorem OnW.prod_supportedOn (h : OnW S w) : SupportedOn w.prod S :=
  supportedOn_list_prod w fun G hG => (h G hG).2

theorem FewStepK.prod_eq {x y : List (Mat n)} (h : FewStepK k x y) : x.prod = y.prod := by
  obtain ⟨_, _, _, _, h⟩ := h; exact h

theorem EquivK.prod_eq (h : EquivK k w w') : w.prod = w'.prod :=
  WordEquiv.prod_eq (fun _ _ h => FewStepK.prod_eq h) h

theorem EquivK.of_few {W : Finset (Fin n)} (hW : W.card ≤ k) {l l' : List (Mat n)} (hl : OnW W l)
    (hl' : OnW W l') (h : l.prod = l'.prod) : EquivK k l l' :=
  .rel ⟨W, hW, hl, hl', h⟩

theorem OnW.inv (h : OnW S w) : OnW S (inv w) := by
  intro G hG
  obtain ⟨H, hH, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hG)
  exact ⟨(h H hH).1.conjTranspose, (h H hH).2.conjTranspose⟩

theorem fewStep_cancel (hk : 2 ≤ k) {G : Mat n} (hG : TwoLevelUnitary G) :
    FewStepK k [Gᴴ, G] [] := by
  obtain ⟨S₀, hc, hS₀⟩ := hG.2
  refine ⟨S₀, by omega, ?_, OnW.nil, ?_⟩
  · rw [onW_cons, onW_singleton]
    exact ⟨⟨hG.conjTranspose, hS₀.conjTranspose⟩, hG, hS₀⟩
  · simp [unitary_ct_mul hG.1]

theorem EquivK.inv_mul (hk : 2 ≤ k) (hw : ∀ G ∈ w, TwoLevelUnitary G) :
    EquivK k (inv w ++ w) [] :=
  WordEquiv.inv_mul fun G hG => .rel (fewStep_cancel hk (hw G hG))

theorem EquivK.mul_inv (hk : 2 ≤ k) (hw : ∀ G ∈ w, TwoLevelUnitary G) :
    EquivK k (w ++ inv w) [] :=
  WordEquiv.mul_inv fun G hG => by
    simpa using WordEquiv.rel (fewStep_cancel hk (hw G hG).conjTranspose)

theorem SupportedOn.inter {G : Mat n} (h₁ : SupportedOn G A) (h₂ : SupportedOn G B) :
    SupportedOn G (A ∩ B) := by
  intro a b hab
  simp only [Finset.mem_inter, not_and_or] at hab
  rcases hab with (ha | ha) | (hb | hb)
  · exact h₁ a b (Or.inl ha)
  · exact h₂ a b (Or.inl ha)
  · exact h₁ a b (Or.inr hb)
  · exact h₂ a b (Or.inr hb)

theorem sub_one_mul_sub_one {G H : Mat n} (hG : SupportedOn G A) (hH : SupportedOn H B)
    (hAB : Disjoint A B) : (G - 1) * (H - 1) = 0 := by
  ext a b : 1
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k ∈ A
  · rw [Matrix.sub_apply (A := H), hH k b (Or.inl (Finset.disjoint_left.mp hAB hk)), sub_self,
      mul_zero]
  · rw [Matrix.sub_apply (A := G), hG a k (Or.inr hk), sub_self, zero_mul]

theorem SupportedOn.commute {G H : Mat n} (hG : SupportedOn G A) (hH : SupportedOn H B)
    (hAB : Disjoint A B) : G * H = H * G := by
  rw [← sub_eq_zero, show G * H - H * G = (G - 1) * (H - 1) - (H - 1) * (G - 1) by noncomm_ring,
    sub_one_mul_sub_one hG hH hAB, sub_one_mul_sub_one hH hG hAB.symm, sub_zero]

theorem EquivK.swap_one (hk : 4 ≤ k) {G H : Mat n} (hG : OnW A [G]) (hH : OnW B [H])
    (hAB : Disjoint A B) : EquivK k [G, H] [H, G] := by
  rw [onW_singleton] at hG hH
  obtain ⟨S₀, hc₀, h₀⟩ := hG.1.2
  obtain ⟨S₁, hc₁, h₁⟩ := hH.1.2
  have hG' := h₀.inter hG.2
  have hH' := h₁.inter hH.2
  have hW : (S₀ ∩ A ∪ S₁ ∩ B).card ≤ k := by
    have := Finset.card_union_le (S₀ ∩ A) (S₁ ∩ B)
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := S₀) (s₂ := A))
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := S₁) (s₂ := B))
    omega
  have hGW := hG'.mono (Finset.subset_union_left (s₂ := S₁ ∩ B))
  have hHW := hH'.mono (Finset.subset_union_right (s₁ := S₀ ∩ A))
  refine EquivK.of_few hW ?_ ?_ ?_
  · rw [onW_cons, onW_singleton]; exact ⟨⟨hG.1, hGW⟩, hH.1, hHW⟩
  · rw [onW_cons, onW_singleton]; exact ⟨⟨hH.1, hHW⟩, hG.1, hGW⟩
  · simp [(hG'.commute hH' (Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right hAB)))]

theorem EquivK.swap (hk : 4 ≤ k) {x y : List (Mat n)} (hx : OnW A x) (hy : OnW B y)
    (hAB : Disjoint A B) : EquivK k (x ++ y) (y ++ x) := by
  have one : ∀ G, OnW A [G] → ∀ y : List (Mat n), OnW B y → EquivK k (G :: y) (y ++ [G]) := by
    intro G hG y hy
    induction y with
    | nil => exact .refl
    | cons H y ih =>
      rw [onW_cons] at hy
      have h1 : EquivK k (G :: H :: y) (H :: G :: y) := by
        simpa using (EquivK.swap_one hk hG (onW_singleton.mpr hy.1) hAB).append_right y
      exact h1.trans ((ih hy.2).cons H)
  induction x with
  | nil => simpa using (WordEquiv.refl : EquivK k y y)
  | cons G x ih =>
    rw [onW_cons] at hx
    have h1 := (ih hx.2).cons G
    have h2 := (one G (onW_singleton.mpr hx.1) y hy).append_right x
    simp only [List.cons_append, List.append_assoc] at h1 h2 ⊢
    exact h1.trans h2

end GaussRat
