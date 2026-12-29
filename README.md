# SpectralTheory-Lean

An open Lean 4 + Mathlib library for **spectral theory**: spectrum and
resolvent, Fredholm and semi-Fredholm operators, essential spectra
(Fredholm, Weyl, B-Weyl), and their applications.

Une bibliothèque Lean 4 + Mathlib **ouverte** pour la théorie spectrale :
spectre et résolvante, opérateurs de Fredholm et semi-Fredholm, spectres
essentiels (Fredholm, Weyl, B-Weyl) et leurs applications.

## Status / État

Le premier domaine est écrit : **Drazin** (9 modules, aucun `sorry`).
First domain is written: **Drazin** (9 modules, no `sorry`).

## Build / Compiler

```bash
lake exe cache get   # Mathlib olean cache (first time / la première fois)
lake build
```

## Layout / Structure

- `SpectralTheory.lean` — root module / module racine (imports).
- `SpectralTheory/Basic.lean` — first module / premier module.
- `SpectralTheory/Drazin/` — Drazin inverses, Fitting decomposition, idempotents.

## Theorems proved / Théorèmes prouvés

### Drazin (`SpectralTheory/Drazin/`)

| Module | Statement / Énoncé |
|---|---|
| `DrazinFitting.lean` | Fitting decomposition criterion for Drazin invertibility in a ring |
| `DrazinMulCommutative.lean` | commutativity of the Drazin inverse |
| `DrazinPowersForward.lean` | powers of the Drazin inverse |
| `FittingDecomposition.lean` | Fitting decomposition |
| `DrazinSumZeroProduct.lean` | Drazin inverse of a zero product |
| `UnitAddNilpotent.lean` | `1 + nilpotent` is invertible |
| `PowerRangeStabilisation.lean` | stabilisation of the ranges of powers |
| `RangeKernelShift.lean` | range / kernel shift |
| `NilpotentQuasinilpotent.lean` | nilpotent / quasinilpotent |

## Contributing / Contribuer

- No `sorry`: a proof is a proof only if it compiles.
- Small, focused modules; Mathlib style and naming.
- Open an issue before large changes.

## License / Licence

Apache-2.0 — see `LICENSE`.
