# DftBeyondBO: density-functional theory beyond Born–Oppenheimer in Lean 4

A Lean 4 + Mathlib formalization of the algebraic and variational steps of the lecture notes
*"Beyond Born–Oppenheimer"* (E. Fromager), from the molecular Schrödinger equation to a Kohn–Sham
equation beyond Born–Oppenheimer. Companion code of the essay *"Can Lean prove quantum chemistry?"*.

**Status:** 57 theorems, no `sorry`, only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

| File | Needs | Content |
|---|---|---|
| [`DftBeyondBO.lean`](DftBeyondBO.lean) | Mathlib | the notes, section by section (42 theorems) |
| [`DftBeyondBOGaps.lean`](DftBeyondBOGaps.lean) | Mathlib | gaps closed later (11 theorems, below) |
| [`DftBeyondBOPhyslib.lean`](DftBeyondBOPhyslib.lean) | Physlib | oscillator completeness, Hardy bound, Kato–Rellich (4 theorems) |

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

## Gaps closed in `DftBeyondBOGaps` / `DftBeyondBOPhyslib`

| Gap | Result |
|---|---|
| Plancherel for `L¹∩L²` (missing in Mathlib/Physlib) | `plancherel_of_integrable`, via `fourier_toLp_ae_eq` |
| `L²` completeness of oscillator eigenfunctions | `harmonicOscillator_completeness`: Physlib's theorem with its Plancherel hypothesis discharged |
| BO limit with `M`-dependent `χ` | `bo_coupling_gaussian`: `(1/M)χ'/χ = -√(k/M) R → 0`, i.e. `O(M^{-1/2})` |
| Ground-state existence (finite dimension) | `ground_state_exists`: eigenvalue = min of the Rayleigh quotient |
| Continuum Hartree derivative | `hartree_hasFDerivAt`: Fréchet derivative of `½B(n,n)` is `B(n,·)` for any bounded symmetric `B` |
| Exact factorization at nodes of `χ` | `exact_factorization_global`, `exact_factorization_node` |
| Coulomb self-adjointness | `spaceD_essentiallySelfAdjoint_of_relBound` (Kato–Rellich, conditional) |

**Still not done** (and why):
* Self-adjointness of Coulomb Hamiltonians: needs essential self-adjointness of `-Δ` on Schwartz functions
  (not in Physlib) and the relative bound of `1/|x|` (open Physlib PR #2387). Many-body Kato: nothing yet.
* Existence of ground states for real molecules (Zhislin/HVZ): no min-max or essential-spectrum theory in Lean.
* Lieb–Oxford bound: needs Onsager's lemma and Newton's theorem for radial charges (not in Mathlib).
* Functional derivative of `E_xc`: the exact Lieb functional is nowhere Gâteaux differentiable
  (Lammert 2007), so the statement is false as usually written; only subgradients or Moreau–Yosida
  regularized versions (Kvaal et al. 2014) can be proved.
* Hohenberg–Kohn in the continuum: needs unique continuation (Garrigue 2018).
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
(`v4.36.0`), Mathlib and Physlib pinned in `lake-manifest.json`. Only `DftBeyondBOPhyslib` needs Physlib.

To check a single file: `lake env lean DftBeyondBO.lean`. To build the Physlib part: `lake build DftBeyondBOPhyslib`.

## Licence

MIT.
