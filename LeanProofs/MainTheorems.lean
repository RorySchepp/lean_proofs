import LeanProofs.Defs
import LeanProofs.MainProofs

/-!
# Two-level unitaries generate `U_n(ℚ(i))` — main theorems

**This file is frozen.**  Do not change anything in it unless the user asks.
The definitions used here are in `LeanProofs/Defs.lean` (also frozen); the proofs
are in `LeanProofs/MainProofs.lean` and the files it imports.

The main theorems of "Two-level unitaries generate U_n(Q(i)): a diagrammatic
account":

* `TwoLevel.generation`  (Theorem A): every unitary matrix over the Gaussian
  rationals is the matrix of a word in two-wire quasi-reflections ("maps") and
  one-wire phases.
* `TwoLevel.relations`   (Theorem B): any two words with the same matrix are
  related by rewrites, each of which replaces a stretch of gates on at most five
  wires by another stretch on the same wires with the same matrix.

The "maps and phases" version of the main theorem of "Relations among 3-wire gates
over ℚ(i) have length at most 12" (see that paper's Remarks):

* `TwoLevel.relations_three_wires`: on three wires, any two words with the same
  matrix are related by relations of length at most 15 (`EquivLen 15`).

The quasi-reflections over `ℚ(i)` on any number of wires present `U_n(ℚ(i))` with
relations of length at most 2 (no Legendre hypothesis):

* `TwoLevel.quasiRefl_generation`: every unitary is a word in quasi-reflections;
* `TwoLevel.quasiRefl_relations`: any two such words with the same matrix are
  related by `QEquiv` (merge, cancel, exchange).
-/

namespace TwoLevel

/-- **Theorem A (Generation).** Every `M ∈ U_n(ℚ(i))` has a representative: a word
in maps and phases whose matrix is `M`. -/
theorem generation (hL : LegendreThreeSquares) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsGaussianUnitary M) :
    ∃ w : Word n, ⟦w⟧ₘ = M :=
  Proofs.generation hL M hM

/-- **Theorem B (Relations).** Two words that are equal as matrices are related by
`≡₅`.  So the gates, together with all relations among gates on at most five
wires, present `U_n(ℚ(i))`. -/
theorem relations (hL : LegendreThreeSquares) {n : ℕ} (w w' : Word n)
    (h : ⟦w⟧ₘ = ⟦w'⟧ₘ) : w ≡₅ w' :=
  Proofs.relations hL w w' h

/-- **Theorem (three wires, length 15).**  On three wires, any two words in maps and
phases with the same matrix are related by relations of length at most 15. -/
theorem relations_three_wires (hL : LegendreThreeSquares) (w w' : Word 3)
    (h : ⟦w⟧ₘ = ⟦w'⟧ₘ) : EquivLen 15 w w' :=
  Proofs.relations_three_wires hL w w' h

/-- **Generation by quasi-reflections.**  Every `M ∈ U_n(ℚ(i))` is a word in
quasi-reflections. -/
theorem quasiRefl_generation {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : IsGaussianUnitary M) : ∃ w : QWord n, QWord.mat w = M :=
  Proofs.quasiRefl_generation M hM

/-- **Presentation by quasi-reflections.**  Two words in quasi-reflections with the same
matrix are related by the length-2 relations `mul`, `inv`, `exchange`. -/
theorem quasiRefl_relations {n : ℕ} (w w' : QWord n) (h : QWord.mat w = QWord.mat w') :
    QEquiv w w' :=
  Proofs.quasiRefl_relations w w' h

end TwoLevel
