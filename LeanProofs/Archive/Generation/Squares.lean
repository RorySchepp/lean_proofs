import Mathlib

namespace GaussRat

def IsSumTwoSq (m : ℕ) : Prop := ∃ a b : ℕ, m = a ^ 2 + b ^ 2

def Obstructed (m : ℕ) : Prop := ∃ e t : ℕ, m = 4 ^ e * (8 * t + 7)

def Legendre : Prop := ∀ m : ℕ, 0 < m → ¬ Obstructed m → ∃ x y z : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2

end GaussRat
