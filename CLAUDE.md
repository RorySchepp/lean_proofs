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
