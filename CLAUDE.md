# lean_proofs

Lean 4 + Mathlib formalisation of "Two-level unitaries generate U_n(Q(i))".

## Rules

- `LeanProofs/Defs.lean` and `LeanProofs/MainTheorems.lean` are **frozen**: they hold the
  definitions and the statements of the main theorems (`TwoLevel.generation`,
  `TwoLevel.relations`, `TwoLevel.relations_three_wires`, `TwoLevel.quasiRefl_generation`,
  `TwoLevel.quasiRefl_relations`), all proved.  Do not change anything in them
  (definitions, statements, docstrings, notation, imports or proofs) unless the user asks.
- `Defs.lean` imports only Mathlib.  Each theorem in `MainTheorems.lean` is a one-line
  call to its proof in `LeanProofs/MainProofs.lean`.
- Put all supporting definitions and lemmas in other files under `LeanProofs/`.

## Build

```bash
lake exe cache get   # download prebuilt Mathlib
lake build
```

## Layout

- `LeanProofs/Defs.lean` — frozen definitions (gates, words, `RewriteClosure`, `≡₅`,
  `EquivLen`, quasi-reflections, `QEquiv`, `LegendreThreeSquares`).
- `LeanProofs/MainTheorems.lean` — frozen statements of the main theorems.
- `LeanProofs/MainProofs.lean` — proves them by instantiating the generic theorems for the
  abstract systems `Bridge.GateSys` and `Bridge.QSys` at the gates of `Defs`.
- `LeanProofs/Bridge.lean` — Theorems A and B for the abstract gate system `GateSys`.
- `LeanProofs/QuasiReflectionBridge.lean` — generation and the length-2 presentation by
  quasi-reflections, for the abstract system `QSys` (from the archive's `QuasiReflection/`).
- `LeanProofs/Archive/` — prior `GaussRat` development (generation by two-level unitaries and
  the five-wire presentation), imported essentially unchanged.
- `LeanProofs/ThreeWire/` — the three-wire, length-15 theorem, as a circuit argument:
  `Integral` (2-integral arithmetic, reduction mod π), `Cosets`/`CosetCorollary` (coset
  decompositions of `A`, `B`), `WiresOneTwo` (unitaries on wires 1,2 preserve `V`),
  `PingPong`, `ShortWords` (integral unitaries are ≤ 5 gates), `NormalForm` (layered normal
  form and its uniqueness), `Circuits` (push/closure rewriting and the final theorem).
