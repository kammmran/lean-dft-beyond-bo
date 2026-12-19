# DftBeyondBO: density-functional theory beyond Born–Oppenheimer in Lean 4

A Lean 4 + Mathlib formalization of the algebraic and variational steps of the lecture notes
*"Beyond Born–Oppenheimer"* (E. Fromager), from the molecular Schrödinger equation to a Kohn–Sham
equation beyond Born–Oppenheimer. Companion code of the essay *"Can Lean prove quantum chemistry?"*.

**Status:** 40 theorems, no `sorry`. Everything is in [`DftBeyondBO.lean`](DftBeyondBO.lean).
Electronic degrees of freedom are abstract Hilbert spaces; functions of coordinates are on finite grids,
except where measure theory is used explicitly (Fubini normalization, Hartree scaling).

## What is proved (by section of the notes)

| Topic | Examples |
|---|---|
| Kinematics | centre of mass, reduced mass |
| Born–Huang | projections, `‖Σ χ_ν Φ_ν‖² = Σ |χ_ν|²`, `⟨Φ_μ|H_e Σ χ_ν Φ_ν⟩ = E_μ χ_μ` |
| Non-adiabatic couplings | antisymmetry, vanishing diagonal term |
| Exact factorization | existence, gauge freedom, `⟨Φ|∂²Φ⟩ = −⟨∂Φ|∂Φ⟩`, product rule, conditional equation |
| DFT | Hohenberg–Kohn (unique ground state), variational principle, Levy search, KS potentials beyond BO |
| Harmonic oscillator | full spectrum `E_n = (n+½)ω` via Hermite polynomials |
| Slater determinants | `det[φ_k(x_i)]` is an eigenfunction of `Σ_i h_i` |
| Exact constraints | Hartree scaling, one-electron self-interaction freedom, `δE_H/δn = v_H` |

**Not done:** `L²` completeness of oscillator eigenfunctions, continuum functional derivatives of `E_xc`,
Lieb–Oxford-type bounds, Coulomb Hamiltonians as self-adjoint operators, existence of ground states.
A formal statement proves that conclusions follow from assumptions; it does not prove that the assumptions
describe real molecules.

## Install and try

1. Install [elan](https://github.com/leanprover/elan) (the Lean version manager).
2. Clone and build:

```bash
git clone https://github.com/kammmran/lean-dft-beyond-bo.git
cd lean-dft-beyond-bo
lake exe cache get   # download the pre-built Mathlib (saves hours)
lake build
```

The first load of Mathlib takes about two minutes. Lean version: see [`lean-toolchain`](lean-toolchain)
(`v4.36.0`), Mathlib pinned in `lake-manifest.json`.

To check a single file: `lake env lean DftBeyondBO.lean`.

## Licence

MIT.
