# Port of Legendre's three-square theorem

The files in this folder, except `Legendre.lean` and this note, are a **port** of the proof of
Legendre's three-square theorem from
[arclabs561/geometry-of-numbers](https://github.com/arclabs561/geometry-of-numbers),
commit `f94b3ab2ddfb806b4a8cd14c4820491e8dcd259f` (2026-11-22). Upstream is dual-licensed
MIT / Apache-2.0. These files are used under the MIT license, which is copied in `LICENSE-MIT`.
Every ported file starts with a header that names its upstream path.

The upstream proof follows Ankeny (1957). Dirichlet's theorem
(`Nat.forall_exists_prime_gt_and_eq_mod`, from Mathlib) picks an auxiliary prime `q`.
Minkowski's convex body theorem (also from Mathlib) is then applied to an ellipsoid and a
congruence lattice of covolume `2nq` (or `nq`). This gives a solution of
`x² + y² + n z² = 2qK` with `K` a sum of two squares, which is turned into three squares of `n`.
Mathlib's two-square theorem finishes the argument.

## What was copied

| Here | Upstream |
| --- | --- |
| `Main.lean` | `GeometryOfNumbers/Legendre/Main.lean` (`sum_three_squares_iff`) |
| `Ankeny.lean` | `GeometryOfNumbers/Legendre/Ankeny.lean` |
| `AnkenyLemmas.lean` | `GeometryOfNumbers/Legendre/AnkenyLemmas.lean` |
| `Exceptions.lean` | `GeometryOfNumbers/Legendre/Exceptions.lean` |
| `MinkowskiEngine.lean` | `GeometryOfNumbers/Core/MinkowskiEngine.lean` |
| `MinkowskiHelpers.lean` | `GeometryOfNumbers/Core/MinkowskiHelpers.lean` |
| `Utils.lean` | `GeometryOfNumbers/NumberTheory/Utils.lean` |

These seven files are the full import closure of `sum_three_squares_iff`. Upstream's other
material (Cauchy/polygonal numbers, LLL, experiments) was not copied. The declarations keep
their upstream names and the upstream namespace `GeometryOfNumbers`, so the files are easy to
compare with upstream.

## Changes made in the port

Upstream targets Lean `v4.30.0-rc1`. This repository uses Lean and Mathlib `v4.36.0`.

* **All files:** the module paths `GeometryOfNumbers.{Legendre,Core,NumberTheory}.*` were
  renamed to `LeanProofs.ThreeSquares.*`, and each file got a provenance header.
* **`Ankeny.lean`:**
  * `l2Ball` and `ankenyEllipsoidL2` are marked `noncomputable`, because the `PiLp` metric
    instances are now noncomputable.
  * In `ankeny_span_isAddFundamentalDomain` and its `_q1` variant, `simpa` was replaced by
    `exact`. Simp now unfolds the lattice's `Zero` instance differently.
  * The three `ZMod.val` steps (`q % 4 = 1`, `q % 8 = 1 ∨ 5`) now use `rw [ZMod.val_natCast]`
    and `exact` instead of `simpa`.
  * The two "`exact this` from `toIntSubmodule` membership" closures were changed from `simpa`
    to `exact`.
  * In the `hmn` coprimality step, `Int.natAbs_mul` was added to the simp set.
  * In the convexity step of the `q1` route, the proof is now `rw [hs]; exact
    Convex.affine_preimage …`.
  * Mathlib replaced the `padicValNat` API on `ℕ` with `multiplicity` (deprecations of
    2026-10-28). The proof now states its valuation facts with `multiplicity p K` and the new
    lemma names (`multiplicity_dvd_iff_le`, `multiplicity_primes`,
    `dvd_iff_multiplicity_ne_zero`, `pow_succ_multiplicity_not_dvd`). It converts back with
    `Nat.padicValNat_def` where `Nat.eq_sq_add_sq_iff` still expects `padicValNat`.
* **`Main.lean`:** simp no longer reduces the literal `4 : ZMod 4` (or `8 : ZMod 8`) to `0`.
  The four mod-4 and mod-8 steps now pass `show (4 : ZMod 4) = 0 from rfl` (or `8`).

No statement was weakened and no `sorry` or axiom was added. The only mathematical change is
the equivalent rephrasing of valuations from `padicValNat` to `multiplicity`, and it is
internal to `Ankeny.lean`.

## How it is used

`Legendre.lean` (not ported, written for this repository) restates
`GeometryOfNumbers.sum_three_squares_iff` as `GaussRat.legendre : GaussRat.Legendre` and as
`GaussRat.legendreThreeSquares_nat`. `LeanProofs/Unconditional.lean` proves the frozen
hypothesis `TwoLevel.LegendreThreeSquares`. It also gives Theorems A and B, the three- and
four-wire theorems and KEY without that hypothesis, in the namespace `TwoLevel.Unconditional`.
`MainTheorems.lean` is unchanged.
