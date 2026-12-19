import Mathlib

/-!
# Closing gaps of `DftBeyondBO`

Results that were listed as "not done" (or stated too weakly) in the essay, proved here with
Mathlib only.

1. `plancherel_of_integrable`: Plancherel for `L¹ ∩ L²` functions, `‖𝓕 f‖₂ = ‖f‖₂`.
   Mathlib has the `L²` Fourier isometry (`Lp.fourierTransformₗᵢ`) but not the link to the
   Fourier *integral* of an integrable function; `fourier_toLp_ae_eq` supplies it. This is the
   hypothesis Physlib's `eigenfunction_completeness` (harmonic oscillator) still assumes; see
   `DftBeyondBOPhyslib.harmonicOscillator_completeness`.
2. `bo_coupling_gaussian`: the beyond-BO coupling `(1/M) χ'/χ` with a nuclear wavefunction that
   *depends on `M`* (harmonic ground state `χ_M = exp(-√(kM) R²/2)`) equals `-√(k/M) R` and
   tends to `0` like `M^{-1/2}` (the old `bo_limit` kept `χ'/χ` fixed).
3. `ground_state_exists`: a symmetric electronic Hamiltonian on a finite-dimensional
   (e.g. lattice / finite-basis) space has a ground state whose energy is the minimum of the
   Rayleigh quotient (existence + variational principle).
4. `hartree_hasFDerivAt`: the Hartree energy `½ B(n,n)` of any bounded symmetric bilinear form on
   a normed space is Fréchet differentiable with derivative `B(n,·) = v_H`. (The analogous
   statement for `E_xc` is *false* in general: Lammert 2007.)
5. `exact_factorization_global`, `exact_factorization_node`: global exact factorization
   `Ψ_R = χ(R) Φ_R` with `‖Φ_R‖ = 1` and `|χ(R)|² = ‖Ψ_R‖²` for every `R`, including nodes of
   `χ`, where `Φ_R` is not determined (so `χ'/χ` and the conditional equation are only
   meaningful where `χ ≠ 0`).
-/

open MeasureTheory SchwartzMap FourierTransform Filter Topology
open scoped ENNReal InnerProductSpace

namespace DftBeyondBOGaps

/-! ## 1. Plancherel on `L¹ ∩ L²` -/

section Plancherel
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
lemma innerₗ_flip : (innerₗ V).flip = innerₗ V :=
  LinearMap.ext₂ fun x y => real_inner_comm x y

/-- Self-adjointness of the Fourier integral on integrable functions:
`∫ 𝓕f · g = ∫ f · 𝓕g`. -/
theorem integral_fourier_smul_eq_flip {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ∫ ξ, 𝓕 f ξ • g ξ = ∫ x, f x • 𝓕 g x := by
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ V)
    Real.continuous_fourierChar continuous_inner hf hg
  rw [innerₗ_flip] at this
  exact this

/-- The `L²` Fourier transform of an `L¹ ∩ L²` function is, almost everywhere,
its Fourier integral. -/
theorem fourier_toLp_ae_eq {f : V → ℂ} (hf : Integrable f) (hf2 : MemLp f 2) :
    ((𝓕 (hf2.toLp f : Lp ℂ 2 (volume : Measure V)) : Lp ℂ 2 (volume : Measure V)) : V → ℂ) =ᵐ[volume] 𝓕 f := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (hf2.toLp f : Lp ℂ 2 (volume : Measure V)) : Lp ℂ 2 (volume : Measure V))).locallyIntegrable (by norm_num)) hcont.locallyIntegrable ?_
  intro g hg hgc
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Complex.ofRealCLM ∘ g) := by fun_prop
  set φ : 𝓢(V, ℂ) := hg₁.toSchwartzMap hg₂ with hφdef
  have hφ : ∀ x, φ x = (g x : ℂ) := fun x => rfl
  have hsmul : ∀ (x : V) (z : ℂ), g x • z = φ x • z := fun x z => by
    rw [hφ, smul_eq_mul, Complex.real_smul]
  calc ∫ x, g x • ((𝓕 (hf2.toLp f : Lp ℂ 2 (volume : Measure V)) : Lp ℂ 2 (volume : Measure V)) : V → ℂ) x
      = Lp.toTemperedDistribution (𝓕 (hf2.toLp f : Lp ℂ 2 (volume : Measure V)) : Lp ℂ 2 (volume : Measure V)) φ := by
        rw [Lp.toTemperedDistribution_apply]; simp_rw [hsmul]
    _ = 𝓕 (Lp.toTemperedDistribution (hf2.toLp f : Lp ℂ 2 (volume : Measure V))) φ := by
        rw [Lp.fourier_toTemperedDistribution_eq]
    _ = Lp.toTemperedDistribution (hf2.toLp f : Lp ℂ 2 (volume : Measure V)) (𝓕 φ) := rfl
    _ = ∫ x, (𝓕 φ) x • f x := by
        rw [Lp.toTemperedDistribution_apply]
        exact integral_congr_ae (by filter_upwards [hf2.coeFn_toLp] with x hx; rw [hx])
    _ = ∫ x, f x • 𝓕 (φ : V → ℂ) x := by
        rw [fourier_coe]; simp_rw [smul_eq_mul, mul_comm]
    _ = ∫ ξ, 𝓕 f ξ • φ ξ := (integral_fourier_smul_eq_flip hf φ.integrable).symm
    _ = ∫ ξ, g ξ • 𝓕 f ξ := by
        congr 1; ext ξ; rw [hsmul, smul_eq_mul, smul_eq_mul, mul_comm]

/-- **Plancherel's theorem** for `L¹ ∩ L²` functions: `‖𝓕 f‖₂ = ‖f‖₂`. -/
theorem plancherel_of_integrable {f : V → ℂ} (hf : Integrable f) (hf2 : MemLp f 2) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  have hG : eLpNorm (𝓕 f) 2 volume = eLpNorm ((𝓕 (hf2.toLp f : Lp ℂ 2 (volume : Measure V)) : Lp ℂ 2 (volume : Measure V)) : V → ℂ) 2 volume :=
    eLpNorm_congr_ae (fourier_toLp_ae_eq hf hf2).symm
  have hF : eLpNorm f 2 volume = eLpNorm (hf2.toLp f : V → ℂ) 2 volume :=
    eLpNorm_congr_ae hf2.coeFn_toLp.symm
  rw [hG, hF, ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (𝓕 (hf2.toLp f : Lp ℂ 2 (volume : Measure V)) : Lp ℂ 2 (volume : Measure V))),
    ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (hf2.toLp f)), ← Lp.norm_def, ← Lp.norm_def,
    Lp.norm_fourier_eq]

end Plancherel

/-! ## 2. The beyond-BO coupling for an `M`-dependent nuclear wavefunction -/

/-- Harmonic nuclear ground state `χ_M(R) = exp(-√(kM) R²/2)`: `χ_M' = -√(kM) R χ_M`. -/
theorem gaussian_hasDerivAt (k M R : ℝ) :
    HasDerivAt (fun R => Real.exp (-Real.sqrt (k * M) * R ^ 2 / 2))
      (-Real.sqrt (k * M) * R * Real.exp (-Real.sqrt (k * M) * R ^ 2 / 2)) R := by
  have h := ((hasDerivAt_pow 2 R).const_mul (-Real.sqrt (k * M))).div_const 2 |>.exp
  convert h using 1
  push_cast
  ring

/-- `(1/M) χ_M'/χ_M = -√(k/M) R`: the coupling is `O(M^{-1/2})`, not `O(1/M)`. -/
theorem bo_coupling_gaussian_eq (k M R : ℝ) (hk : 0 ≤ k) :
    (1 / M) * ((-Real.sqrt (k * M) * R * Real.exp (-Real.sqrt (k * M) * R ^ 2 / 2))
      / Real.exp (-Real.sqrt (k * M) * R ^ 2 / 2)) = -(Real.sqrt k / Real.sqrt M) * R := by
  rw [mul_div_assoc, div_self (Real.exp_pos _).ne', mul_one, Real.sqrt_mul hk,
    show 1 / M * (-(Real.sqrt k * Real.sqrt M) * R) = -(Real.sqrt k * R) * (Real.sqrt M / M) by ring,
    Real.sqrt_div_self']
  ring

/-- BO limit with the `M`-dependence of `χ` kept: `(1/M) χ_M'/χ_M → 0` as `M → ∞`
(at every fixed `R`). -/
theorem bo_coupling_gaussian (k R : ℝ) (hk : 0 ≤ k) :
    Tendsto (fun M : ℝ => (1 / M) * ((-Real.sqrt (k * M) * R
        * Real.exp (-Real.sqrt (k * M) * R ^ 2 / 2)) / Real.exp (-Real.sqrt (k * M) * R ^ 2 / 2)))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun M : ℝ => -(Real.sqrt k / Real.sqrt M) * R) atTop (𝓝 0) := by
    have h : Tendsto (fun M : ℝ => (Real.sqrt M)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    have := (h.const_mul (-(Real.sqrt k) * R))
    simp only [mul_zero] at this
    refine this.congr fun M => ?_
    simp only [div_eq_mul_inv]
    ring
  exact hlim.congr fun M => (bo_coupling_gaussian_eq k M R hk).symm

/-! ## 3. Ground-state existence and variational principle (finite dimension) -/

/-- A symmetric Hamiltonian on a nontrivial finite-dimensional complex Hilbert space has an
eigenvalue `E₀` (the ground-state energy) bounding every Rayleigh quotient from below. -/
theorem ground_state_exists {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) :
    ∃ E₀ : ℝ, Module.End.HasEigenvalue T (E₀ : ℂ) ∧
      ∀ x : E, x ≠ 0 → E₀ ≤ RCLike.re ⟪T x, x⟫_ℂ / ‖x‖ ^ 2 := by
  refine ⟨_, hT.hasEigenvalue_iInf_of_finiteDimensional, fun x hx => ?_⟩
  let T' : E →L[ℂ] E := LinearMap.toContinuousLinearMap T
  have hb : BddBelow (Set.range fun y : {y : E // y ≠ 0} =>
      RCLike.re ⟪T y, y⟫_ℂ / ‖(y : E)‖ ^ 2) := by
    refine ⟨-‖T'‖, ?_⟩
    rintro _ ⟨y, rfl⟩
    have := (abs_le.mp (T'.rayleighQuotient_le_norm (y : E))).1
    simpa [T', ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf]
      using this
  exact ciInf_le hb ⟨x, hx⟩

/-! ## 4. Fréchet derivative of the Hartree functional -/

/-- For a bounded symmetric bilinear form `B` (e.g. the Coulomb form on the Coulomb space),
`E_H[n] = ½ B(n,n)` is Fréchet differentiable with `DE_H[n] = B(n,·)`, i.e. `δE_H/δn = v_H`. -/
theorem hartree_hasFDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hsym : ∀ a b, B a b = B b a) (n : V) :
    HasFDerivAt (fun m => (1 / 2 : ℝ) * B m m) (B n) n := by
  have h := (B.hasFDerivAt_of_bilinear (hasFDerivAt_id n) (hasFDerivAt_id n)).const_mul
    (1 / 2 : ℝ)
  refine h.congr_fderiv ?_
  ext h'
  simp [hsym h' n]
  ring

/-! ## 5. Exact factorization: global existence and the node ambiguity -/

section Factorization
variable {𝒞 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Global exact factorization: for any family `Ψ_R` there are `χ(R) ≥ 0` and unit `Φ_R` with
`Ψ_R = χ(R) Φ_R` and `χ(R)² = ‖Ψ_R‖²` (`= Γ(R)`), for every `R`, including nodes. -/
theorem exact_factorization_global [Nontrivial H] (Ψ : 𝒞 → H) :
    ∃ (χ : 𝒞 → ℝ) (Φ : 𝒞 → H), (∀ R, 0 ≤ χ R) ∧ (∀ R, ‖Φ R‖ = 1) ∧
      (∀ R, Ψ R = (χ R : ℂ) • Φ R) ∧ ∀ R, χ R ^ 2 = ‖Ψ R‖ ^ 2 := by
  classical
  obtain ⟨e, he⟩ : ∃ e : H, e ≠ 0 := exists_ne 0
  set u : H := ((‖e‖ : ℂ)⁻¹) • e
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)
  refine ⟨fun R => ‖Ψ R‖, fun R => if Ψ R = 0 then u else ((‖Ψ R‖ : ℂ)⁻¹) • Ψ R,
    fun R => norm_nonneg _, fun R => ?_, fun R => ?_, fun R => rfl⟩
  · dsimp only
    split_ifs with h
    · exact hu
    · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)
  · dsimp only
    split_ifs with h
    · simp [h]
    · have hn : (‖Ψ R‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- At a node (`Ψ_R = 0`, i.e. `Γ(R) = 0`) *every* unit `Φ` gives a valid factorization:
the conditional wavefunction is not determined there. -/
theorem exact_factorization_node (Ψ : 𝒞 → H) (R : 𝒞) (h : Ψ R = 0) (Φ : H) :
    Ψ R = ((‖Ψ R‖ : ℝ) : ℂ) • Φ := by
  simp [h]

end Factorization

end DftBeyondBOGaps
