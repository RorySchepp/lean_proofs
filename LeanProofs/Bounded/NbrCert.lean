import LeanProofs.Bounded.Neighbours
import LeanProofs.Bounded.StepWords

/-!
# Certificates for the 46 even self-dual neighbours of `E0`

`NbrCert gens` says that some unitary `Y` maps the basis of `E0` to vectors whose `π`-multiples
have `E0`-coordinates congruent mod 2 to `cvec` of the four codes `gens`, and `Y E0` is reached by a
word of at most four gates (`GoodY Y`, `StepWords.lean`).  The files
`NbrCerts1`–`NbrCerts4` prove it for each entry of `Codes.nbrData`.
-/

namespace TwoLevel.Bounded

open GaussRat TwoLevel.ThreeWire Matrix Codes

/-- The unitary `Y` realizes the four codes `gens`. -/
def NbrCertY (gens : List ℕ) (Y : Mat 4) : Prop :=
  ∃ CG W : Mat 4, Y * Yᴴ = 1 ∧ sM piG * Y * eB = eB * (CG + (2 : GaussRat) • W) ∧
    IsIntMat4 W ∧ (∀ k : Fin 4, CG *ᵥ Pi.single k 1 = cvec (gens.getD k 0)) ∧ GoodY Y

/-- A unitary realizing the four codes `gens`. -/
structure NbrCert (gens : List ℕ) : Prop where
  ex : ∃ Y, NbrCertY gens Y

theorem NbrCertY.mk' {gens : List ℕ} (Y CG W : Mat 4) (h0 : GoodY Y) (h1 : Y * Yᴴ = 1)
    (h2 : sM piG * Y * eB = eB * (CG + (2 : GaussRat) • W)) (h3 : IsIntMat4 W)
    (h4 : ∀ k : Fin 4, CG *ᵥ Pi.single k 1 = cvec (gens.getD k 0)) : NbrCertY gens Y :=
  ⟨CG, W, h1, h2, h3, h4, h0⟩

end TwoLevel.Bounded
