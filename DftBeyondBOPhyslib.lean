import Mathlib
import Physlib.QuantumMechanics.Hydrogen.Basic
import Physlib.QuantumMechanics.Operators.SpectralTheory.KatoRellich
import Physlib.SpaceAndTime.Space.Integrals.Hardy
import Physlib.QuantumMechanics.HarmonicOscillator.OneDimension.Completeness
import DftBeyondBOGaps

/-!
# Towards a self-adjoint Coulomb Hamiltonian: Mathlib + Physlib

Building blocks for the electronic Hamiltonian `H = -Δ/2m + V`, `V = -k/|x|`,
on top of **Physlib** (Kato–Rellich theorem, Hardy inequality, hydrogen Hamiltonian).

* `coulomb_sq_le_gradient`: the `L²`-norm of `V ψ` is controlled by the gradient (Hardy).
* `harmonicOscillator_completeness`: the eigenfunctions of the 1D harmonic oscillator span a
  dense subspace of `L²(ℝ)`, **unconditionally** (Physlib's `eigenfunction_completeness` assumes
  Plancherel; we discharge it with `DftBeyondBOGaps.plancherel_of_integrable`).
* `hydrogen_essentiallySelfAdjoint_of_relBound`: Kato–Rellich for the hydrogen atom,
  conditional on the two analytic inputs that are still missing in Physlib
  (essential self-adjointness of `-Δ` on Schwartz functions and the relative bound
  `‖Vψ‖ ≤ a‖Tψ‖ + b‖ψ‖`, `a < 1`, which follows from `coulomb_sq_le_gradient`
  plus an integration by parts).
-/

open MeasureTheory SchwartzMap
open scoped InnerProductSpace

namespace DftBeyondBOPhyslib

/-- Coulomb potential and Hardy: for Schwartz `ψ` in dimension `d ≥ 3`,
`∫ k² |ψ|²/|x|² ≤ k² · 4/(d-2)² · Σᵢ ∫ |∂ᵢψ|²`, i.e. `‖Vψ‖² ≤ (2k/(d-2))² ‖∇ψ‖²`. -/
theorem coulomb_sq_le_gradient {d : ℕ} (hd : 3 ≤ d) (k : ℝ) (ψ : 𝓢(Space d, ℂ)) :
    ∫ x, k ^ 2 * ((‖x‖ ^ 2)⁻¹ * ‖ψ x‖ ^ 2)
      ≤ k ^ 2 * (4 / ((d : ℝ) - 2) ^ 2 * ∑ i, ∫ x, ‖∂[i] ψ x‖ ^ 2) := by
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (Space.hardy_inequality hd ψ) (sq_nonneg k)

open QuantumMechanics in
/-- Kato–Rellich for any `d`-dimensional one-particle system `-Δ/2m + V` with measurable `V`,
conditional on essential self-adjointness of the kinetic part and a relative bound `a < 1`. -/
theorem spaceD_essentiallySelfAdjoint_of_relBound {d : ℕ} (Q : SpaceDQuantumSystem d)
    (hV : AEStronglyMeasurable Q.potential)
    (hA : Q.kineticOperator.IsEssentiallySelfAdjoint)
    (hdom : Q.kineticOperator.domain ≤ Q.potentialOperator.domain)
    {a b : ℝ} (ha : a < 1)
    (hbound : ∀ (x : Q.HS) (hx : x ∈ Q.kineticOperator.domain),
      ‖Q.potentialOperator ⟨x, hdom hx⟩‖ ≤ a * ‖Q.kineticOperator ⟨x, hx⟩‖ + b * ‖x‖) :
    Q.hamiltonianOperator.IsEssentiallySelfAdjoint :=
  LinearPMap.IsEssentiallySelfAdjoint.add_of_relBound hA
    (LinearPMap.IsSelfAdjoint.isSymmetric (Q.potentialOperator_isSelfAdjoint hV)) hdom ha hbound

open QuantumMechanics in
/-- Kato–Rellich for the hydrogen atom (any dimension), conditional on the two analytic inputs
named in the module docstring. -/
theorem hydrogen_essentiallySelfAdjoint_of_relBound {d : ℕ} (H : HydrogenAtom d)
    (hA : H.toSpaceDQuantumSystem.kineticOperator.IsEssentiallySelfAdjoint)
    (hdom : H.toSpaceDQuantumSystem.kineticOperator.domain
      ≤ H.toSpaceDQuantumSystem.potentialOperator.domain)
    {a b : ℝ} (ha : a < 1)
    (hbound : ∀ (x : H.toSpaceDQuantumSystem.HS)
      (hx : x ∈ H.toSpaceDQuantumSystem.kineticOperator.domain),
      ‖H.toSpaceDQuantumSystem.potentialOperator ⟨x, hdom hx⟩‖
        ≤ a * ‖H.toSpaceDQuantumSystem.kineticOperator ⟨x, hx⟩‖ + b * ‖x‖) :
    H.toSpaceDQuantumSystem.hamiltonianOperator.IsEssentiallySelfAdjoint :=
  spaceD_essentiallySelfAdjoint_of_relBound H.toSpaceDQuantumSystem H.potential_AESM
    hA hdom ha hbound

/-- **Completeness of the harmonic-oscillator eigenfunctions in `L²(ℝ)`**, with no hypothesis. -/
theorem harmonicOscillator_completeness (Q : QuantumMechanics.OneDimension.HarmonicOscillator) :
    (Submodule.span ℂ (Set.range (fun n =>
      QuantumMechanics.OneDimension.HilbertSpace.mk (Q.eigenfunction_memHS n)))
      ).topologicalClosure = ⊤ :=
  Q.eigenfunction_completeness fun hf hf2 => DftBeyondBOGaps.plancherel_of_integrable hf hf2

end DftBeyondBOPhyslib
