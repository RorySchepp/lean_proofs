import LeanProofs.Relations.Induction

/-!
# Theorem B over `GaussRat`: relations on five (or four) wires suffice

`eqOn_all`: by strong induction on the set of wires, starting from sets of size at most
`k`, any two words of two-level unitaries with the same product are `EquivK k`-related,
assuming `Legendre`, for `k ≥ 5` (`equiv5_of_prod_eq`), and for `k = 4` assuming also KEY
(`equivK4_of_prod_eq`).
-/

namespace GaussRat

open Matrix

variable {n : ℕ}

theorem eqOn_small {k : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ k) : EqOn k S :=
  fun _ _ hw hw' h => EquivK.of_few hS hw hw' h

theorem eqOn_all (hL : Legendre) {k : ℕ} (hk : 4 ≤ k) (hK : 5 ≤ k ∨ KeyAll)
    (S : Finset (Fin n)) : EqOn k S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : S.card ≤ k
    · exact eqOn_small hS
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have hc : (S.erase t).card = S.card - 1 := Finset.card_erase_of_mem ht
    obtain ⟨q, hq, r, hr, hqr⟩ := Finset.one_lt_card.mp (show 1 < (S.erase t).card by omega)
    exact Setup.eqOn ⟨hL, k, hk, hK, S, t, q, r, ht, hq, hr, hqr, by omega,
      ih _ (Finset.erase_ssubset ht)⟩

theorem equivK_of_prod_eq (hL : Legendre) {k : ℕ} (hk : 4 ≤ k) (hK : 5 ≤ k ∨ KeyAll)
    {w w' : List (Mat n)} (hw : ∀ G ∈ w, TwoLevelUnitary G) (hw' : ∀ G ∈ w', TwoLevelUnitary G)
    (h : w.prod = w'.prod) : EquivK k w w' :=
  eqOn_all hL hk hK Finset.univ w w' (fun G hG => ⟨hw G hG, supportedOn_univ G⟩)
    (fun G hG => ⟨hw' G hG, supportedOn_univ G⟩) h

theorem equiv5_of_prod_eq (hL : Legendre) {w w' : List (Mat n)}
    (hw : ∀ G ∈ w, TwoLevelUnitary G) (hw' : ∀ G ∈ w', TwoLevelUnitary G)
    (h : w.prod = w'.prod) : Equiv5 w w' :=
  equivK_of_prod_eq hL (by norm_num) (Or.inl le_rfl) hw hw' h

/-- **Theorem B with four wires** over `GaussRat`, assuming KEY. -/
theorem equivK4_of_prod_eq (hL : Legendre) (hK : KeyAll) {w w' : List (Mat n)}
    (hw : ∀ G ∈ w, TwoLevelUnitary G) (hw' : ∀ G ∈ w', TwoLevelUnitary G)
    (h : w.prod = w'.prod) : EquivK 4 w w' :=
  equivK_of_prod_eq hL le_rfl (Or.inr hK) hw hw' h

end GaussRat
