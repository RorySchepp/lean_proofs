import LeanProofs.Generation.Squares
import LeanProofs.ThreeSquares.Main

/-!
# Legendre's three-square theorem, in the repository's forms

`GeometryOfNumbers.sum_three_squares_iff` (ported from arclabs561/geometry-of-numbers, see
`LeanProofs/ThreeSquares/PORT.md`) proves Legendre's three-square theorem.  This file restates
it as `GaussRat.Legendre`, the hypothesis used by Theorem A and KEY internally, and as
`legendreThreeSquares_nat`, which `MainTheorems.lean` restates as
`TwoLevel.legendreThreeSquares`.
-/

namespace GaussRat

/-- **Legendre's three-square theorem**: a natural number not of the form `4^a (8b + 7)` is a
sum of three squares. -/
theorem legendreThreeSquares_nat :
    ∀ m : ℕ, (¬ ∃ a b : ℕ, m = 4 ^ a * (8 * b + 7)) →
      ∃ x y z : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2 := by
  intro m hm
  obtain ⟨x, y, z, h⟩ := (GeometryOfNumbers.sum_three_squares_iff m).2 hm
  exact ⟨x, y, z, h.symm⟩

/-- `Legendre` (the internal form of the hypothesis) holds. -/
theorem legendre : Legendre := fun m _ h => legendreThreeSquares_nat m h

end GaussRat
