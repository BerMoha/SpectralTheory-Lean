# SpectralTheory-Lean

An open Lean 4 + Mathlib library for **spectral theory**: spectrum and
resolvent, Fredholm and semi-Fredholm operators, essential spectra
(Fredholm, Weyl, B-Weyl), and their applications.

Une bibliothèque Lean 4 + Mathlib **ouverte** pour la théorie spectrale :
spectre et résolvante, opérateurs de Fredholm et semi-Fredholm, spectres
essentiels (Fredholm, Weyl, B-Weyl) et leurs applications.

## Status / État

Scaffold — the build is green, the theorems are being written.
*Échafaudage — le build est vert, les théorèmes restent à écrire.*

## Build / Compiler

```bash
lake exe cache get   # Mathlib olean cache (first time / la première fois)
lake build
```

## Layout / Structure

- `SpectralTheory.lean` — root module / module racine.
- `SpectralTheory/Basic.lean` — first module / premier module.

## Contributing / Contribuer

- No `sorry`: a proof is a proof only if it compiles.
- Small, focused modules; Mathlib style and naming.
- Open an issue before large changes.

## License / Licence

Apache-2.0 — see `LICENSE`.
