# lean_proofs

Lean 4 + Mathlib formalisation of "Two-level unitaries generate U_n(Q(i))".

## Rules

- `LeanProofs/MainTheorems.lean` is the statement file and is **locked**. It states and proves
  every main result with no hypothesis (`TwoLevel.generation`, `TwoLevel.relations`,
  `TwoLevel.relations_four`, `TwoLevel.relations_four_bounded`, `TwoLevel.key`,
  `TwoLevel.relations_three_wires`,
  `TwoLevel.quasiRefl_generation`, `TwoLevel.quasiRefl_relations`,
  `TwoLevel.legendreThreeSquares`); `#print axioms` on each shows only `propext`,
  `Classical.choice` and `Quot.sound`. Do not change it (definitions, statements, docstrings,
  notation, imports or proofs) unless the user asks, e.g. to add a newly proved main result.
  Keep its proofs short: each instantiates a generic theorem from `Bridge/`.
- Put all supporting definitions and lemmas in other files under `LeanProofs/`.

## Build

```bash
lake exe cache get   # download prebuilt Mathlib
lake build
```

## Layout

- `LeanProofs/MainTheorems.lean` — the definitions and statements of all main theorems; each
  proof instantiates a generic theorem from `Bridge/`.
- `LeanProofs/Bridge/` — transfers the `GaussRat` results to abstract gate systems shaped
  like the definitions in `MainTheorems` (this avoids a circular import):
  - `Bridge` — the single file `MainTheorems.lean` imports; it re-exports the others and
    `ThreeWire.Circuits`.
  - `GateSys` — Theorems A and B (with `k` wires) for `GateSys`.
  - `Key` — KEY for complex matrices with Gaussian-rational entries.
  - `Bounded` — relations on at most four wires of length at most `2 L`, from
    `GaussRat.Four L` (`L ≥ 8`).
  - `QuasiReflection` — generation and the length-2 presentation by quasi-reflections, for
    the abstract system `QSys` (from `QuasiReflection/`).
- The `GaussRat` development, over an explicit model of `ℚ(i)` (words are `List (Mat n)`
  with `List.prod`, so the last letter acts first):
  - `LeanProofs/GaussRat/` — the field `GaussRat` (`Basic`), vectors and inner products
    (`InnerProduct`), supports and two-level unitaries (`Level`), the embedding into `ℂ`
    (`Complex`).
  - `LeanProofs/Words/` — words, `WordEquiv`, and presentations of the unitary group.
  - `LeanProofs/Generation/` — Theorem A over `GaussRat`: two-level unitaries generate
    (`NormalForm.main_list`), via 2-adic halving and Legendre's theorem.
  - `LeanProofs/Relations/` — Theorem B over `GaussRat`: the relations `EquivK k` on `k` wires
    are complete for `k ≥ 5` (`Main.equiv5_of_prod_eq`), and for `k = 4` given KEY
    (`Main.equivK4_of_prod_eq`), by induction on the number of wires.  `KeyPush` holds the one
    step that needs KEY with four wires.
  - `LeanProofs/QuasiReflection/` — quasi-reflections generate and are presented by the
    length-2 relations `Table1` (`Main.tequiv_of_prod_eq`).
- `LeanProofs/Bounded/` — four-wire relations of bounded length (`Bounded.four :
  GaussRat.FourW 42`, counted in gates): `Reduce`/`Weight` (from four wires to `n`; `Weight`
  counts a two-level unitary as 1 or 2 gates, `Generation/Weight` has `IsGt`, `wt`, `wlen`),
  `Peak` (abstract peak reduction), `PeakSq` (peak reduction with squares and letter costs),
  `Level`/`Short`/`ShortW`/`RoundW` (unitaries of 2-adic level `ℓ` are `≤ 5ℓ+16` two-level
  unitaries, `≤ 4ℓ+10` gates: each integralizing round has level one, a low-level row is steered from the right, and three-wire steering works at level 3, `Steer3`), `Lattice`
  (`O2`, hermitian duals), `E0`/`Step` (the base lattice and the step lattice), `Codes`,
  `Neighbours`, `NbrCert*`, `Near1` (two-level unitaries are 1-close to `E0`),
  `CodesData`/`CodesAll`/`OddCert*`/`OddRealize` (the 105 odd self-dual neighbours of `E0` are
  `w Lstd` for words `w` of at most 4 gates, so a height-0 letter is `≤ 4` gates times an
  integral unitary), `Realize` (every step lattice is `y E0`, by a kernel-checked
  classification of 46 cases), `StepWords` (each of the 46 is reached by at most 4 gates), `Local` (heights, the step `X`),
  `PairModel`/`PairGates`/`PairDefs`/`PairCerts*`/`PairRealize` (a `Near 1` letter is at most 6
  gates times an integral unitary: 4830 certificates, one per even neighbour `Y E0` and odd
  neighbour `w Lstd`, checked by the kernel in a computable model of dyadic Gaussian matrices),
  `Gates` (costs, squares, assembly).
- `LeanProofs/Key/` — the lemma KEY (the `G`-unitary group for `G = diag(N,1,1)` is generated
  by its two-level elements), with no hypothesis:
  `Geometry` (good vectors, the path criterion), `Statement` (definitions, transport to
  standard `U₃`, `key_of_cert`), `Arithmetic` (norms, the quaternary form), `Ternary`
  (Legendre's theorem on ternary forms, by pigeonhole), `Global` (a rational zero of the
  quaternary form via Dirichlet and quadratic reciprocity, and the certificate), `Main`
  (`GaussRat.Key.keyStatement`).
- `LeanProofs/ThreeSquares/` — Legendre's three-square theorem, ported from
  arclabs561/geometry-of-numbers (Ankeny's proof: Dirichlet + Minkowski); see `PORT.md` there for
  provenance, license and the changes made. `Legendre` restates it as `GaussRat.legendre`
  and `GaussRat.legendreThreeSquares_nat`.
- `LeanProofs/ThreeWire/` — the three-wire, length-15 theorem, as a circuit argument:
  `Integral` (2-integral arithmetic, reduction mod π), `Cosets`/`CosetCorollary` (coset
  decompositions of `A`, `B`), `WiresOneTwo` (unitaries on wires 1,2 preserve `V`),
  `PingPong`, `ShortWords` (integral unitaries are ≤ 5 gates), `NormalForm` (layered normal
  form and its uniqueness), `Circuits` (push/closure rewriting and the final theorem).
