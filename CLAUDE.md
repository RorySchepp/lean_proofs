# lean_proofs

Lean 4 + Mathlib formalisation of "Two-level unitaries generate U_n(Q(i))".

## Rules

- `LeanProofs/MainTheorems.lean` is **frozen**. Do not change anything in it except
  replacing the two `sorry`s (in `TwoLevel.generation` and `TwoLevel.relations`)
  with proofs. That includes definitions, statements, docstrings, notation and
  imports — the one allowed import change is adding imports of this project's own
  files that hold supporting lemmas.
- Put all supporting definitions and lemmas in other files under `LeanProofs/`.

## Build

```bash
lake exe cache get   # download prebuilt Mathlib
lake build
```

## Layout

- `LeanProofs/MainTheorems.lean` — frozen definitions and the statements of Theorems A and B.
- `LeanProofs/Bridge.lean` — proves both theorems for an abstract gate system (`GateSys`), so
  that `MainTheorems.lean` can use it without a circular import.
- `LeanProofs/Archive/` — prior `GaussRat` development (generation by two-level unitaries and
  the five-wire presentation), imported essentially unchanged.
