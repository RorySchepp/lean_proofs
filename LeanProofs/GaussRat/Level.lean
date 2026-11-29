import LeanProofs.GaussRat.InnerProduct

/-!
# Matrices supported on a set of wires; two-level unitaries

`SupportedOn G S`: `G` agrees with the identity outside the rows and columns in `S`.
`IsLevel k G`: `G` is supported on at most `k` wires; `IsGate k G` adds that `G` is unitary,
and `TwoLevelUnitary G := IsGate 2 G`.  Supports are closed under products and conjugate
transposes.
-/

namespace GaussRat

open Matrix

variable {n : ℕ}

def SupportedOn (G : Mat n) (S : Finset (Fin n)) : Prop :=
  ∀ a b, (a ∉ S ∨ b ∉ S) → G a b = (1 : Mat n) a b

def IsLevel (k : ℕ) (G : Mat n) : Prop :=
  ∃ S : Finset (Fin n), S.card ≤ k ∧ SupportedOn G S

def IsGate (k : ℕ) (G : Mat n) : Prop := G ∈ unitaryGroup (Fin n) GaussRat ∧ IsLevel k G

def TwoLevelUnitary (G : Mat n) : Prop := IsGate 2 G

theorem SupportedOn.mono {G : Mat n} {S T : Finset (Fin n)}
    (h : SupportedOn G S) (hST : S ⊆ T) : SupportedOn G T := by
  intro a b hab
  apply h
  rcases hab with ha | hb
  · exact Or.inl fun h' => ha (hST h')
  · exact Or.inr fun h' => hb (hST h')

theorem SupportedOn.isLevel {G : Mat n} {S : Finset (Fin n)}
    (h : SupportedOn G S) : IsLevel S.card G :=
  ⟨S, le_rfl, h⟩

theorem IsLevel.mono {G : Mat n} {k l : ℕ} (h : IsLevel k G)
    (hkl : k ≤ l) : IsLevel l G := by
  obtain ⟨S, hS, hG⟩ := h
  exact ⟨S, hS.trans hkl, hG⟩

theorem supportedOn_one (S : Finset (Fin n)) :
    SupportedOn (1 : Mat n) S :=
  fun _ _ _ => rfl

theorem SupportedOn.apply_of_left {G : Mat n} {S : Finset (Fin n)}
    (h : SupportedOn G S) {a : Fin n} (ha : a ∉ S) (b : Fin n) :
    G a b = if a = b then 1 else 0 := by
  rw [h a b (Or.inl ha), Matrix.one_apply]

theorem SupportedOn.apply_of_right {G : Mat n} {S : Finset (Fin n)}
    (h : SupportedOn G S) (a : Fin n) {b : Fin n} (hb : b ∉ S) :
    G a b = if a = b then 1 else 0 := by
  rw [h a b (Or.inr hb), Matrix.one_apply]

theorem SupportedOn.mulVec_single {G : Mat n} {S : Finset (Fin n)}
    (h : SupportedOn G S) {i : Fin n} (hi : i ∉ S) (c : GaussRat) :
    G *ᵥ Pi.single i c = Pi.single i c := by
  funext a
  simp only [mulVec, dotProduct]
  rw [Finset.sum_eq_single i]
  · rw [h.apply_of_right a hi]
    by_cases hai : a = i
    · subst hai; simp
    · simp [hai]
  · intro b _ hb; simp [hb]
  · simp

theorem SupportedOn.mul {G H : Mat n} {S : Finset (Fin n)}
    (hG : SupportedOn G S) (hH : SupportedOn H S) : SupportedOn (G * H) S := by
  intro a b hab
  rcases hab with ha | hb
  · simp only [Matrix.mul_apply, hG.apply_of_left ha, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact hH a b (Or.inl ha)
  · simp only [Matrix.mul_apply, hH.apply_of_right _ hb, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ]
    exact hG a b (Or.inr hb)

theorem SupportedOn.conjTranspose {G : Mat n} {S : Finset (Fin n)}
    (h : SupportedOn G S) : SupportedOn Gᴴ S := by
  intro a b hab
  rw [conjTranspose_apply, h b a hab.symm, Matrix.one_apply, Matrix.one_apply]
  by_cases hab' : b = a
  · subst hab'; simp
  · simp [hab', Ne.symm hab']

theorem supportedOn_list_prod {S : Finset (Fin n)} :
    ∀ l : List (Mat n), (∀ G ∈ l, SupportedOn G S) →
      SupportedOn l.prod S
  | [], _ => supportedOn_one S
  | G :: l, h => by
    rw [List.prod_cons]
    exact (h G List.mem_cons_self).mul
      (supportedOn_list_prod l fun H hH => h H (List.mem_cons_of_mem _ hH))

theorem supportedOn_univ (G : Mat n) : SupportedOn G Finset.univ := by
  intro a b h
  simp at h

theorem TwoLevelUnitary.conjTranspose {G : Mat n} (h : TwoLevelUnitary G) : TwoLevelUnitary Gᴴ := by
  obtain ⟨hU, S, hS, hG⟩ := h
  exact ⟨unitary_ct_mem hU, S, hS, hG.conjTranspose⟩

end GaussRat
