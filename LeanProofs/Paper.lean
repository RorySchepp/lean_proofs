import LeanProofs.Paper.Circuits
import LeanProofs.Paper.Tools
import LeanProofs.Paper.Synthesis
import LeanProofs.Paper.FourWire
import LeanProofs.Paper.Moves
import LeanProofs.Paper.Push
import LeanProofs.Paper.Pass
import LeanProofs.Paper.Main
import LeanProofs.Paper.NumberTheory

/-!
# The paper, section by section

The files under `LeanProofs/Paper/` follow "Synthesis, and relations on four wires suffice"
(`doc2.tex`) section by section, in its language: circuits of gates read left to right,
`⟦w⟧` for the matrix of a circuit, `h_{x→y}` for the map gate, `≡` for congruence by moves on at
most four wires.  `Paper.main` is Theorem 1.8.
-/
