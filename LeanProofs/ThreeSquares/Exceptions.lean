/-
Ported from https://github.com/arclabs561/geometry-of-numbers (commit f94b3ab2),
file `GeometryOfNumbers/Legendre/Exceptions.lean`.
Copyright (c) 2026 arclabs561. Released under the MIT license (the upstream project is dual
MIT/Apache-2.0); see `LeanProofs/ThreeSquares/LICENSE-MIT`.
Changes for this repository and Mathlib v4.36.0 are listed in `LeanProofs/ThreeSquares/PORT.md`.
-/
import Mathlib.Data.Nat.Basic

namespace GeometryOfNumbers
/-!
# Three-Square Exceptions

This file defines the set of integers that cannot be represented as a sum of three squares.

## Mathematical Definition
A positive integer \(n\) is a three-square exception if and only if it is of the form \(4^a(8k + 7)\) for some integers \(a, k \ge 0\).
-/

def is_three_square_exception (n : ℕ) : Prop :=
  ∃ a k : ℕ, n = 4 ^ a * (8 * k + 7)

end GeometryOfNumbers