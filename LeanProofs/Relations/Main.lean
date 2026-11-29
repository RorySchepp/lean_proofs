import LeanProofs.Relations.Induction

/-!
# Theorem B over `GaussRat`: relations on five wires suffice

`eqOn_all`: by strong induction on the set of wires, starting from sets of size at most
five, any two words of two-level unitaries with the same product are `Equiv5`-related
(`equiv5_of_prod_eq`), assuming `Legendre`.
-/

namespace GaussRat

open Matrix

variable {n : ℕ}

theorem eqOn_small {S : Finset (Fin n)} (hS : S.card ≤ 5) : EqOn S :=
  fun _ _ hw hw' h => Equiv5.of_few hS hw hw' h

theorem eqOn_all (hL : Legendre) (S : Finset (Fin n)) : EqOn S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hS : S.card ≤ 5
    · exact eqOn_small hS
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have hc : (S.erase t).card = S.card - 1 := Finset.card_erase_of_mem ht
    obtain ⟨q, hq, r, hr, hqr⟩ := Finset.one_lt_card.mp (show 1 < (S.erase t).card by omega)
    exact Setup.eqOn ⟨hL, S, t, q, r, ht, hq, hr, hqr, by omega,
      ih _ (Finset.erase_ssubset ht)⟩

theorem equiv5_of_prod_eq (hL : Legendre) {w w' : List (Mat n)}
    (hw : ∀ G ∈ w, TwoLevelUnitary G) (hw' : ∀ G ∈ w', TwoLevelUnitary G)
    (h : w.prod = w'.prod) : Equiv5 w w' :=
  eqOn_all hL Finset.univ w w' (fun G hG => ⟨hw G hG, supportedOn_univ G⟩)
    (fun G hG => ⟨hw' G hG, supportedOn_univ G⟩) h

end GaussRat
