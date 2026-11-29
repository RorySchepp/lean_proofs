import LeanProofs.MainTheorems
import LeanProofs.Key.Main
import LeanProofs.FourWires
import LeanProofs.ThreeSquares.Legendre

/-!
# The main theorems without the Legendre hypothesis

`MainTheorems.lean` is frozen and states Theorems A and B with Legendre's three-square theorem as
an explicit hypothesis `TwoLevel.LegendreThreeSquares`.  That hypothesis is now proved
(`TwoLevel.legendreThreeSquares`, from the port in `LeanProofs/ThreeSquares/`), so here are the
same theorems with it discharged, together with KEY and the four-wire theorem, which need no
other hypothesis.
-/

namespace TwoLevel

/-- **Legendre's three-square theorem** holds. -/
theorem legendreThreeSquares : LegendreThreeSquares := GaussRat.legendreThreeSquares_nat

namespace Unconditional

/-- **Theorem A (Generation)**, unconditionally. -/
theorem generation {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsGaussianUnitary M) :
    ∃ w : Word n, ⟦w⟧ₘ = M :=
  TwoLevel.generation legendreThreeSquares M hM

/-- **Theorem B (Relations)**, unconditionally. -/
theorem relations {n : ℕ} (w w' : Word n) (h : ⟦w⟧ₘ = ⟦w'⟧ₘ) : w ≡₅ w' :=
  TwoLevel.relations legendreThreeSquares w w' h

/-- **Theorem (three wires, length 15)**, unconditionally. -/
theorem relations_three_wires (w w' : Word 3) (h : ⟦w⟧ₘ = ⟦w'⟧ₘ) : EquivLen 15 w w' :=
  TwoLevel.relations_three_wires legendreThreeSquares w w' h

/-- **Theorem B with four wires**, unconditionally. -/
theorem relations_four {n : ℕ} (w w' : Word n) (h : ⟦w⟧ₘ = ⟦w'⟧ₘ) : EquivK 4 w w' :=
  TwoLevel.relations_four legendreThreeSquares w w' h

/-- **KEY**, unconditionally. -/
theorem key {N : ℚ} (hN : 0 < N) : GaussRat.Key.KeyStatement N :=
  TwoLevel.key legendreThreeSquares hN

end Unconditional

end TwoLevel
