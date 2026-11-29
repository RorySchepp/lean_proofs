# lean_proofs

Lean 4 + Mathlib formalisation of "Two-level unitaries generate U_n(Q(i))".

## Rules

- `LeanProofs/MainTheorems.lean` is **frozen**. All of its theorems
  (`TwoLevel.generation`, `TwoLevel.relations`, `TwoLevel.relations_three_wires`,
  `TwoLevel.quasiRefl_generation`, `TwoLevel.quasiRefl_relations`) are proved; do not change anything in it (definitions, statements, docstrings, notation,
  imports or proofs) unless the user asks.
- Put all supporting definitions and lemmas in other files under `LeanProofs/`.

## Build

```bash
lake exe cache get   # download prebuilt Mathlib
lake build
```

## Layout

- `LeanProofs/MainTheorems.lean` — frozen definitions and statements; each proof instantiates
  a generic theorem for the abstract gate system `Bridge.GateSys`.
- `LeanProofs/Bridge.lean` — Theorems A and B for `GateSys` (avoids a circular import).
- `LeanProofs/QuasiReflectionBridge.lean` — generation and the length-2 presentation by
  quasi-reflections, for the abstract system `QSys` (from the archive's `QuasiReflection/`).
- `LeanProofs/Archive/` — prior `GaussRat` development (generation by two-level unitaries and
  the five-wire presentation), imported essentially unchanged.
- `LeanProofs/ThreeWire/` — the three-wire, length-15 theorem, as a circuit argument:
  `Integral` (2-integral arithmetic, reduction mod π), `Cosets`/`CosetCorollary` (coset
  decompositions of `A`, `B`), `WiresOneTwo` (unitaries on wires 1,2 preserve `V`),
  `PingPong`, `ShortWords` (integral unitaries are ≤ 5 gates), `NormalForm` (layered normal
  form and its uniqueness), `Circuits` (push/closure rewriting and the final theorem).
- `LeanProofs/Targets/` — open targets, stated with `sorry` and not imported by
  `LeanProofs.lean`. `FourWires.lean`: Theorem B with four wires (status notes inside).
