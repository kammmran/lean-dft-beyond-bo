# DftBeyondBO

**Density-functional theory beyond Born–Oppenheimer, formalized in Lean 4.**

From the molecular Schrödinger equation to a Kohn–Sham equation in which the electrons feel the nuclear
motion: the algebraic and variational steps of E. Fromager's lecture notes *"Beyond Born–Oppenheimer"*,
checked by computer and compared equation by equation with the published papers.
Companion code of the essay *"Can Lean prove quantum chemistry?"*.

| | |
|---|---|
| **Theorems** | 71, in 5 files (about 1190 lines) |
| **Unfinished proofs** | none (no `sorry`) |
| **Axioms** | only Lean's standard three: `propext`, `Classical.choice`, `Quot.sound` |
| **Lean / libraries** | Lean `v4.36.0`, Mathlib; Physlib for one file |
| **Licence** | MIT |

---

## Contents

1. [Quick start](#quick-start)
2. [Repository layout](#repository-layout)
3. [What is proved](#what-is-proved)
4. [Checks against the literature](#checks-against-the-literature)
5. [A concrete model system](#a-concrete-model-system)
6. [Scope and limitations](#scope-and-limitations)
7. [Related work](#related-work)
8. [References](#references)

---

## Quick start

1. Install [elan](https://github.com/leanprover/elan), the Lean version manager.
2. Clone and build:

```bash
git clone https://github.com/kammmran/lean-dft-beyond-bo.git
cd lean-dft-beyond-bo
lake exe cache get      # download pre-built Mathlib (saves hours)
lake build              # DftBeyondBO, DftBeyondBOGaps, DftBeyondBOPaper, DftBeyondBOModel
lake build DftBeyondBOPhyslib   # optional: the part that needs Physlib
```

To check one file: `lake env lean DftBeyondBO.lean`.
To see which axioms a theorem uses: `#print axioms DftBeyondBOGaps.plancherel_of_integrable`.

---

## Repository layout

| File | Needs | Theorems | Content |
|---|---|---|---|
| [`DftBeyondBO.lean`](DftBeyondBO.lean) | Mathlib | 42 | The lecture notes, section by section |
| [`DftBeyondBOGaps.lean`](DftBeyondBOGaps.lean) | Mathlib | 11 | Gaps of the first version, closed later |
| [`DftBeyondBOPaper.lean`](DftBeyondBOPaper.lean) | Mathlib | 8 | Equations of published papers, checked one by one |
| [`DftBeyondBOModel.lean`](DftBeyondBOModel.lean) | Mathlib | 6 | The paper's model diatomic (Hubbard dimer), solved exactly at the symmetric point |
| [`DftBeyondBOPhyslib.lean`](DftBeyondBOPhyslib.lean) | Physlib | 4 | Oscillator completeness, Hardy bound, Kato–Rellich |

**Modelling choices.** Electronic degrees of freedom live in an abstract complex Hilbert space `H`; the nuclear
coordinate `R` is one-dimensional (a diatomic bond length), as in the notes. Functions of coordinates are on
finite grids, except where measure theory is used explicitly (Fubini normalization, Hartree scaling, Plancherel).

---

## What is proved

### 1. The lecture notes — `DftBeyondBO.lean`

| Section of the notes | Main theorems |
|---|---|
| §2 Kinematics | `reduced_mass_inv`, `kinetic_com` (centre of mass and reduced mass) |
| §3 Resolution of the identity | `parseval` |
| §3 Harmonic oscillator | `omega_sq`, `gaussian_ground_state`, `oscillator_eigen` (full spectrum `E_n = (n+½)ω` via Hermite polynomials) |
| §4–5 Born–Huang expansion | `project_born_huang`, `norm_sq_born_huang`, `project_energy`, `norm_sq_two_states` |
| §6 Non-adiabatic couplings | `nac_antisymm`, `nac_diag` |
| §7 Exact factorization | `exact_factorization_exists`, `gauge_norm`, `inner_deriv_re_eq_zero`, `gauge_condition`, `gauge_inner_deriv`, `inner_second_deriv`, `exact_pes_term`, `product_rule_second`, `conditional_equation`, `marginal_normalization` |
| §8 Slater determinants | `slater_eigen` (`det[φ_k(x_i)]` is an eigenfunction of `Σ_i h_i`), `ks_density_norm` |
| §9 Molecular DFT | `levy_two_stage` (Levy constrained search), `ks_potentials` (KS potentials beyond BO), `bo_limit` |
| Hohenberg–Kohn | `hohenberg_kohn` (abstract core argument), `hk_variational` |
| Exact constraints | `hartree_functional_derivative`, `hartree_scaling`, `one_electron_self_interaction` |
| Shared definitions | `BOSystem`, `BOSystem.expectation_real`, `BOSystem.project_energy` |

### 2. Gaps closed — `DftBeyondBOGaps.lean`, `DftBeyondBOPhyslib.lean`

| Gap | Theorem | Statement |
|---|---|---|
| Plancherel on `L¹ ∩ L²` (not in Mathlib) | `plancherel_of_integrable`, `fourier_toLp_ae_eq` | `‖𝓕f‖₂ = ‖f‖₂` for the Fourier *integral* |
| Completeness of oscillator eigenfunctions | `harmonicOscillator_completeness` | Physlib's theorem with its Plancherel hypothesis removed |
| BO limit with `M`-dependent `χ` | `bo_coupling_gaussian` | `(1/M) χ'/χ = −√(k/M) R → 0`, i.e. `O(M^(−1/2))` |
| Ground-state existence (finite dimension) | `ground_state_exists` | an eigenvalue equal to the minimum of the Rayleigh quotient |
| Hartree potential in the continuum | `hartree_hasFDerivAt` | Fréchet derivative of `½B(n,n)` is `B(n,·)` |
| Exact factorization at nodes | `exact_factorization_global`, `exact_factorization_node` | factorization exists for every `R`; at nodes `Φ_R` is arbitrary |
| Coulomb self-adjointness | `spaceD_essentiallySelfAdjoint_of_relBound`, `coulomb_sq_le_gradient` | Kato–Rellich, conditional on its two analytic inputs |

---

## Checks against the literature

`DftBeyondBOPaper.lean` formalizes individual equations of published papers. Equation numbers are those of
the cited versions.

| Theorem | Paper, equation | What it confirms |
|---|---|---|
| `coupling_eq17_eq_notes` | DLF (17) | the paper's coupling `−(1/M) χ̄∂χ/|χ|² ∂_R` is the notes' `−(1/M)(χ'/χ)∂_R` |
| `vector_potential_real` | DLF (5), (11) | the vector potential `A(R) = ⟨Φ_R|−i∂Φ_R⟩` is real |
| `coupling_expectation_zero` | DLF (59), (62) | the energy is real although the KS equation (56) is not Hermitian |
| `slater_eq58` | DLF (55)–(58) | a Slater determinant of orbitals solves the `N`-electron equation with `E = Σε_i + V_nn^KS` |
| `factorization_unique_off_nodes` | AMG Thm I(b) | uniqueness up to a phase holds only where `χ ≠ 0` |
| `gauge_product_invariant`, `vector_potential_gauge` | AMG (11)–(12) | `χΦ` is gauge invariant and `A → A + θ'` |
| `density_normalization` | FL (41)–(42) | the conditional density integrates to `N_e` |

Theorems of the notes that agree with the papers: `conditional_equation` (JSW (22)–(25), AMG (8)),
`ks_potentials` (FL (34)–(36), DLF (30)–(31)), `levy_two_stage` (FL, before (6)), `gauge_inner_deriv`
(AMG (11)–(12), opposite sign convention for `θ`).

---

## A concrete model system

`DftBeyondBOModel.lean` formalizes the model diatomic of DLF, Sec. IV, Eq. (64): a Hubbard dimer in the
two-electron singlet basis, with parameters `U(R)`, `t(R)`, `Δv(R)` depending on the bond length. All results
hold for every parameter value, hence for every `R` and every parametrization.

| Theorem | Statement |
|---|---|
| `hubbardDimer_symm` | the Hamiltonian is symmetric, so BO surfaces exist |
| `energy_eq` | `⟨x|H|x⟩ = (U−Δv)a² + (U+Δv)c² − 2√2 t b(a+c)` |
| `hubbardDimer_eigen_sym` | at `Δv = 0`, `(2√2 t, U+s, 2√2 t)` is an eigenvector with `E₀ = (U−s)/2`, `s = √(U²+16t²)` |
| `hubbardDimer_ground_sym` | `E₀` is the ground-state energy: `⟨x|H|x⟩ ≥ E₀‖x‖²` for every `x` |
| `siteDensity_sum`, `siteDensity_diff_sym` | site occupations sum to 2 electrons; no charge transfer (`Δn = 0`) at `Δv = 0` |

---

## Scope and limitations

A formal proof shows that a conclusion follows from its assumptions, not that the assumptions describe real
molecules. In particular:

* **Hohenberg–Kohn.** `hohenberg_kohn` is the abstract core: it *assumes* the two ground states differ, which is
  exactly the step that needs unique continuation (Garrigue 2018). On lattices the theorem fails
  (Penz–van Leeuwen); see `DFT.Lattice.HK.hk_fails_square` in hyllios/lean_dft.
* **Exact factorization.** Proved pointwise in `R`, without the Sobolev regularity and centre-of-mass removal that
  a rigorous treatment needs (Jecko–Sutcliffe–Woolley 2015). The Born–Huang expansion assumes a discrete spectrum.
* **Non-Hermitian KS equation.** `ground_state_exists` is for symmetric operators, so it does not apply to the
  first-order KS equation of DLF (56).
* **`E_xc`.** Its functional derivative cannot be proved: the exact functional is not differentiable
  (Lammert 2007); only subgradients or the Moreau–Yosida regularization (Kvaal et al. 2014) are.
* **3D Coulomb problems.** Essential self-adjointness of `−Δ` and the many-body Kato theorem are not proved here.
* **Combining libraries.** hyllios/lean_dft pins a different Physlib commit, so both cannot yet be imported together.

---

## Related work

[**hyllios/lean_dft**](https://github.com/hyllios/lean_dft) (M. A. L. Marques, I. D'Amico, S. Pittalis,
arXiv:2611.32370) is a much larger Lean formalization of DFT. It proves the self-adjointness of the molecular
Coulomb Hamiltonian (`isSelfAdjoint_molecule`), the HVZ and Zhislin theorems and the existence of molecular
ground states (`hvz`, `zhislin`, `molecule_ground_state`), a Lieb–Oxford bound, Born–Oppenheimer dynamics on a
finite nuclear lattice (`born_oppenheimer`, `heavy_mass_limit`), and the same `L¹ ∩ L²` Fourier lemma
(`MeasureTheory.Lp.fourier_ae_eq_integral`). It does not cover the harmonic oscillator, the exact factorization,
the nuclear density `Γ(R)` or Kohn–Sham theory beyond Born–Oppenheimer, which are the subject of this repository.

---

## References

* **Notes:** E. Fromager, *Beyond Born–Oppenheimer*, lecture notes.
* **DLF:** L. Dupuy, B. Lasorne, E. Fromager, *Exactly factorized molecular Kohn–Sham density functional theory*, arXiv:2601.03972 (2026).
* **FL:** E. Fromager, B. Lasorne, Electron. Struct. 6, 025002 (2024), arXiv:2312.15080.
* **AMG:** A. Abedi, N. T. Maitra, E. K. U. Gross, Phys. Rev. Lett. 105, 123002 (2010), arXiv:1006.2638.
* **JSW:** T. Jecko, B. T. Sutcliffe, R. G. Woolley, J. Phys. A 48, 445201 (2015), arXiv:1506.00103.
* L. Garrigue, Math. Phys. Anal. Geom. 21, 27 (2018), arXiv:1804.07564.
* M. Penz, R. van Leeuwen, *Density-functional theory on graphs*, arXiv:2106.15370.
* S. Kvaal, U. Ekström, A. M. Teale, T. Helgaker, J. Chem. Phys. 140, 18A518 (2014), arXiv:1312.3734.
* M. Lewin, E. H. Lieb, R. Seiringer, *Improved Lieb–Oxford bound*, arXiv:2203.12473.
* M. A. L. Marques, I. D'Amico, S. Pittalis, arXiv:2611.32370 (2026).
* [Mathlib](https://github.com/leanprover-community/mathlib4), [Physlib](https://github.com/leanprover-community/physlib).

## Licence

MIT, see [`LICENSE`](LICENSE).
