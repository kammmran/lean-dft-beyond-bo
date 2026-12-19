import Mathlib

/-!
# Formal check of the equations of the "Beyond Born–Oppenheimer" course notes (E. Fromager)

Each theorem is tagged with the section of the notes it formalizes.
Hilbert spaces are abstract (`H`), the electrons' coordinates are hidden inside `H`.
-/

open scoped InnerProductSpace ComplexConjugate

namespace DftBeyondBO

/-! ## §2 Diatomic: centre of mass / reduced mass -/

theorem reduced_mass_inv (M₁ M₂ : ℝ) (h₁ : M₁ ≠ 0) (h₂ : M₂ ≠ 0) (h : M₁ + M₂ ≠ 0) :
    1 / (M₁ * M₂ / (M₁ + M₂)) = 1 / M₁ + 1 / M₂ := by
  field_simp
  ring

/-- `P²/2M + p²/2μ = p₁²/2M₁ + p₂²/2M₂`, with `P = p₁ + p₂`, `p = (M₂p₁ − M₁p₂)/M`. -/
theorem kinetic_com (M₁ M₂ p₁ p₂ : ℝ) (h₁ : 0 < M₁) (h₂ : 0 < M₂) :
    (p₁ + p₂) ^ 2 / (2 * (M₁ + M₂))
      + ((M₂ * p₁ - M₁ * p₂) / (M₁ + M₂)) ^ 2 / (2 * (M₁ * M₂ / (M₁ + M₂)))
    = p₁ ^ 2 / (2 * M₁) + p₂ ^ 2 / (2 * M₂) := by
  have : M₁ + M₂ ≠ 0 := by positivity
  field_simp
  ring

/-! ## §3 Resolution of the identity -/

/-- Parseval: `‖x‖² = Σᵢ |⟨eᵢ|x⟩|²` in a finite orthonormal basis. -/
theorem parseval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H) (x : H) :
    ‖x‖ ^ 2 = ∑ i, ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
  simpa using (b.sum_sq_norm_inner_right x).symm

/-! ## §4 Born–Huang → exact factorization (LiF normalization) -/

section Factorization
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Two orthonormal BO states: `‖χ₀Φ₀ + χ₁Φ₁‖² = |χ₀|² + |χ₁|²`
(cross terms vanish, §6 of the notes). -/
theorem norm_sq_two_states (Φ₀ Φ₁ : H) (h₀ : ‖Φ₀‖ = 1) (h₁ : ‖Φ₁‖ = 1)
    (h : ⟪Φ₀, Φ₁⟫_ℂ = 0) (c₀ c₁ : ℂ) :
    ‖c₀ • Φ₀ + c₁ • Φ₁‖ ^ 2 = ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 := by
  have h' : ⟪Φ₁, Φ₀⟫_ℂ = 0 := by rw [← inner_conj_symm]; simp [h]
  have e₀ : ⟪Φ₀, Φ₀⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h₀]; simp
  have e₁ : ⟪Φ₁, Φ₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h₁]; simp
  have a0 : conj c₀ * c₀ = (‖c₀‖ : ℂ) ^ 2 := Complex.conj_mul' c₀
  have a1 : conj c₁ * c₁ = (‖c₁‖ : ℂ) ^ 2 := Complex.conj_mul' c₁
  have key : ⟪c₀ • Φ₀ + c₁ • Φ₁, c₀ • Φ₀ + c₁ • Φ₁⟫_ℂ
      = (‖c₀‖ : ℂ) ^ 2 + (‖c₁‖ : ℂ) ^ 2 := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      h, h', e₀, e₁]
    linear_combination a0 + a1
  rw [inner_self_eq_norm_sq_to_K] at key
  exact Complex.ofReal_injective (by push_cast; exact key)

/-- The "post-BO" conditional function `Φ_R = Σ χ_ν Φ_ν / √Σ|χ_ν|²` is normalized
for every `R` (two-state case). -/
theorem conditional_normalized (Φ₀ Φ₁ : H) (h₀ : ‖Φ₀‖ = 1) (h₁ : ‖Φ₁‖ = 1)
    (h : ⟪Φ₀, Φ₁⟫_ℂ = 0) (c₀ c₁ : ℂ) (hc : ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 ≠ 0) :
    ‖(((Real.sqrt (‖c₀‖ ^ 2 + ‖c₁‖ ^ 2) : ℝ) : ℂ)⁻¹) • (c₀ • Φ₀ + c₁ • Φ₁)‖ = 1 := by
  have hpos : 0 < ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm hc)
  have hs : 0 < Real.sqrt (‖c₀‖ ^ 2 + ‖c₁‖ ^ 2) := Real.sqrt_pos.mpr hpos
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have := norm_sq_two_states Φ₀ Φ₁ h₀ h₁ h c₀ c₁
  have hn : ‖c₀ • Φ₀ + c₁ • Φ₁‖ = Real.sqrt (‖c₀‖ ^ 2 + ‖c₁‖ ^ 2) := by
    rw [← this, Real.sqrt_sq (norm_nonneg _)]
  rw [hn]
  field_simp

end Factorization

/-! ## §7 Gauge freedom and the exact marginal equation -/

section Gauge
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Normalization is preserved by the gauge transformation `Φ → e^{-iθ}Φ`. -/
theorem gauge_norm (θ : ℝ) (Φ : H) :
    ‖Complex.exp (-(θ : ℂ) * Complex.I) • Φ‖ = ‖Φ‖ := by
  rw [norm_smul]
  have : ‖Complex.exp (-(θ : ℂ) * Complex.I)‖ = 1 := by
    rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [this, one_mul]

/-- If `⟨Φ_R|Φ_R⟩ = 1` for all `R`, then `⟨Φ|∂Φ⟩` is purely imaginary. -/
theorem inner_deriv_re_eq_zero (Φ : ℝ → H) (Φ' : ℝ → H)
    (hd : ∀ R, HasDerivAt Φ (Φ' R) R) (hn : ∀ R, ‖Φ R‖ = 1) (R : ℝ) :
    (⟪Φ R, Φ' R⟫_ℂ).re = 0 := by
  have h1 : HasDerivAt (fun t => ⟪Φ t, Φ t⟫_ℂ) (⟪Φ R, Φ' R⟫_ℂ + ⟪Φ' R, Φ R⟫_ℂ) R :=
    (hd R).inner ℂ (hd R)
  have h2 : (fun t => ⟪Φ t, Φ t⟫_ℂ) = fun _ => (1 : ℂ) := by
    funext t
    rw [inner_self_eq_norm_sq_to_K, hn t]; simp
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const R (1 : ℂ))
  have h4 : ⟪Φ' R, Φ R⟫_ℂ = conj ⟪Φ R, Φ' R⟫_ℂ := (inner_conj_symm _ _).symm
  have h5 : (⟪Φ' R, Φ R⟫_ℂ).re = (⟪Φ R, Φ' R⟫_ℂ).re := by rw [h4, Complex.conj_re]
  have := congrArg Complex.re h3
  simp only [Complex.add_re, Complex.zero_re] at this
  linarith

/-- The gauge phase of the notes: `∂θ/∂R = (1/i)⟨Φ|∂Φ⟩` cancels `⟨Φ|∂Φ⟩`
(the right-hand side is real because `⟨Φ|∂Φ⟩` is purely imaginary). -/
theorem gauge_condition (a : ℂ) (ha : a.re = 0) :
    -(((a / Complex.I).re : ℝ) : ℂ) * Complex.I + a = 0 := by
  apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, ha]

/-- Transformed overlap: `⟨e^{-iθ}Φ | ∂(e^{-iθ}Φ)⟩ = -iθ' + ⟨Φ|∂Φ⟩`. -/
theorem gauge_inner_deriv (Φ Φ' : ℝ → H) (θ θ' : ℝ → ℝ)
    (hΦ : ∀ R, HasDerivAt Φ (Φ' R) R) (hθ : ∀ R, HasDerivAt θ (θ' R) R)
    (hn : ∀ R, ‖Φ R‖ = 1) (R : ℝ) :
    ∃ D : H, HasDerivAt (fun t => Complex.exp (-(θ t : ℂ) * Complex.I) • Φ t) D R ∧
      ⟪Complex.exp (-(θ R : ℂ) * Complex.I) • Φ R, D⟫_ℂ
        = -(θ' R : ℂ) * Complex.I + ⟪Φ R, Φ' R⟫_ℂ := by
  have hc : HasDerivAt (fun t : ℝ => Complex.exp (-(θ t : ℂ) * Complex.I))
      (Complex.exp (-(θ R : ℂ) * Complex.I) * (-(θ' R : ℂ) * Complex.I)) R := by
    have h1 : HasDerivAt (fun t : ℝ => (θ t : ℂ)) (θ' R : ℂ) R :=
      (hθ R).ofReal_comp
    have h2 : HasDerivAt (fun t : ℝ => -(θ t : ℂ) * Complex.I) (-(θ' R : ℂ) * Complex.I) R :=
      (h1.neg).mul_const Complex.I
    simpa [mul_comm] using h2.cexp
  have hs := hc.smul (hΦ R)
  refine ⟨_, hs, ?_⟩
  have hn1 : ‖Complex.exp (-(θ R : ℂ) * Complex.I)‖ = 1 := by
    rw [show -(θ R : ℂ) * Complex.I = ((-θ R : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  set e := Complex.exp (-(θ R : ℂ) * Complex.I) with he
  have hne : conj e * e = 1 := by
    rw [Complex.conj_mul', he, hn1]; simp
  simp only [inner_smul_left, inner_smul_right, inner_add_right]
  have hΦΦ : ⟪Φ R, Φ R⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hn]; simp
  rw [hΦΦ]
  linear_combination (⟪Φ R, Φ' R⟫_ℂ + (-(θ' R : ℂ) * Complex.I)) * hne

/-- In the gauge `⟨Φ|∂Φ⟩ = 0`: `⟨Φ|∂²Φ⟩ = -⟨∂Φ|∂Φ⟩` (§7). -/
theorem inner_second_deriv (Φ Φ' Φ'' : ℝ → H)
    (hΦ : ∀ R, HasDerivAt Φ (Φ' R) R) (hΦ' : ∀ R, HasDerivAt Φ' (Φ'' R) R)
    (hg : ∀ R, ⟪Φ R, Φ' R⟫_ℂ = 0) (R : ℝ) :
    ⟪Φ R, Φ'' R⟫_ℂ = -⟪Φ' R, Φ' R⟫_ℂ := by
  have h1 : HasDerivAt (fun t => ⟪Φ t, Φ' t⟫_ℂ) (⟪Φ R, Φ'' R⟫_ℂ + ⟪Φ' R, Φ' R⟫_ℂ) R :=
    (hΦ R).inner ℂ (hΦ' R)
  have h2 : (fun t => ⟪Φ t, Φ' t⟫_ℂ) = fun _ => (0 : ℂ) := funext hg
  rw [h2] at h1
  have := h1.unique (hasDerivAt_const R (0 : ℂ))
  linear_combination this

/-- The exact PES term: `-(1/2M)⟨Φ|∂²Φ⟩ = +(1/2M)⟨∂Φ|∂Φ⟩`. -/
theorem exact_pes_term (Φ Φ' Φ'' : ℝ → H) (M : ℝ)
    (hΦ : ∀ R, HasDerivAt Φ (Φ' R) R) (hΦ' : ∀ R, HasDerivAt Φ' (Φ'' R) R)
    (hg : ∀ R, ⟪Φ R, Φ' R⟫_ℂ = 0) (R : ℝ) :
    -(1 / (2 * (M : ℂ))) * ⟪Φ R, Φ'' R⟫_ℂ = (1 / (2 * (M : ℂ))) * ⟪Φ' R, Φ' R⟫_ℂ := by
  rw [inner_second_deriv Φ Φ' Φ'' hΦ hΦ' hg R]; ring

end Gauge

/-! ## §6 Non-adiabatic couplings (real BO states) -/

section NAC
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Orthonormal family `⟨Φ_μ|Φ_ν⟩ = c` ⇒ `⟨Φ_μ|∂Φ_ν⟩ = -⟨∂Φ_μ|Φ_ν⟩`. -/
theorem nac_antisymm (f g f' g' : ℝ → E) (c : ℝ)
    (hf : ∀ R, HasDerivAt f (f' R) R) (hg : ∀ R, HasDerivAt g (g' R) R)
    (h : ∀ R, ⟪f R, g R⟫_ℝ = c) (R : ℝ) :
    ⟪f R, g' R⟫_ℝ = -⟪f' R, g R⟫_ℝ := by
  have h1 : HasDerivAt (fun t => ⟪f t, g t⟫_ℝ) (⟪f R, g' R⟫_ℝ + ⟪f' R, g R⟫_ℝ) R :=
    (hf R).inner ℝ (hg R)
  have h2 : (fun t => ⟪f t, g t⟫_ℝ) = fun _ => c := funext h
  rw [h2] at h1
  have := h1.unique (hasDerivAt_const R c)
  linarith

/-- Diagonal NAC vanishes for normalized real states. -/
theorem nac_diag (f f' : ℝ → E) (hf : ∀ R, HasDerivAt f (f' R) R)
    (h : ∀ R, ⟪f R, f R⟫_ℝ = 1) (R : ℝ) : ⟪f R, f' R⟫_ℝ = 0 := by
  have := nac_antisymm f f f' f' 1 hf hf h R
  linarith [real_inner_comm (f R) (f' R)]

end NAC

/-! ## §9 Molecular DFT: Levy constrained search, KS potentials -/

/-- `min_Ψ = min_{Γ,n} min_{Ψ→Γ,n}` (any complete lattice, e.g. `EReal`). -/
theorem levy_two_stage {α X D : Type*} [CompleteLattice α] (E : X → α) (d : X → D) :
    ⨅ x, E x = ⨅ δ, ⨅ x, ⨅ (_ : d x = δ), E x := by
  apply le_antisymm
  · exact le_iInf fun δ => le_iInf fun x => le_iInf fun _ => iInf_le _ _
  · exact le_iInf fun x => iInf_le_of_le (d x) (iInf_le_of_le x (iInf_le _ rfl))

/-- Effective potentials of the fictitious KS molecule (table of Step 5), discretized:
the first-order variation of the external terms of the KS molecule equals that of the
real molecule plus `δE_Hxc = Σ (δE/δΓ) δΓ + Σ (δE/δn) δn`. -/
theorem ks_potentials {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Γ₀ : ι → ℝ) (hΓ : ∀ i, Γ₀ i ≠ 0) (n₀ v gn dn : ι → κ → ℝ) (V gΓ dΓ : ι → ℝ) :
    let ext := fun (V : ι → ℝ) (v : ι → κ → ℝ) =>
      ∑ i, V i * dΓ i + ∑ i, ∑ k, v i k * n₀ i k * dΓ i + ∑ i, ∑ k, v i k * Γ₀ i * dn i k
    ext (fun i => V i + gΓ i - ∑ k, n₀ i k / Γ₀ i * gn i k) (fun i k => v i k + gn i k / Γ₀ i)
      = ext V v + (∑ i, gΓ i * dΓ i + ∑ i, ∑ k, gn i k * dn i k) := by
  intro ext
  have e1 : ∑ i, (∑ k, n₀ i k / Γ₀ i * gn i k) * dΓ i
      = ∑ i, ∑ k, gn i k / Γ₀ i * n₀ i k * dΓ i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∑ i, ∑ k, gn i k / Γ₀ i * Γ₀ i * dn i k = ∑ i, ∑ k, gn i k * dn i k := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    field_simp [hΓ i]
  simp only [ext, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  linarith [e1, e2]

/-- KS density normalization: `n = 2Σ_k φ_k²`, `Σ_r φ_k² = 1` ⇒ `Σ_r n = 2·(N/2)` (§8). -/
theorem ks_density_norm {κ : Type*} [Fintype κ] (m : ℕ) (φ : Fin m → κ → ℝ)
    (h : ∀ k, ∑ r, φ k r ^ 2 = 1) :
    ∑ r, 2 * ∑ k, φ k r ^ 2 = 2 * m := by
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp [h]

/-- The coupling `−(1/M)(χ'/χ)∂_R` vanishes as `M → ∞`: standard KS is recovered. -/
theorem bo_limit (c : ℝ) :
    Filter.Tendsto (fun M : ℝ => (1 / M) * c) Filter.atTop (nhds 0) := by
  simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const c

/-! ## Complements: projections, exact factorization, product rule, HK, harmonic oscillator -/

section Projections
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Projecting the Born–Huang sum on `Φ_μ` (orthonormal BO states) picks `χ_μ` (§5). -/
theorem project_born_huang (Φ : ι → H) (hΦ : Orthonormal ℂ Φ) (χ : ι → ℂ) (μ : ι) :
    ⟪Φ μ, ∑ ν, χ ν • Φ ν⟫_ℂ = χ μ := hΦ.inner_right_fintype χ μ

/-- `N`-state version of the normalization: `‖Σ χ_νΦ_ν‖² = Σ|χ_ν|²`. -/
theorem norm_sq_born_huang (Φ : ι → H) (hΦ : Orthonormal ℂ Φ) (χ : ι → ℂ) :
    ‖∑ ν, χ ν • Φ ν‖ ^ 2 = ∑ ν, ‖χ ν‖ ^ 2 := by
  have h := hΦ.inner_sum χ χ Finset.univ
  rw [inner_self_eq_norm_sq_to_K] at h
  apply Complex.ofReal_injective
  push_cast
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  exact Complex.conj_mul' (χ i)

/-- Electronic energies: `⟨Φ_μ|H_e Σχ_νΦ_ν⟩ = E_μ χ_μ`
(diagonal part of the coupled equations, §6). -/
theorem project_energy (He : H →ₗ[ℂ] H) (Φ : ι → H) (hΦ : Orthonormal ℂ Φ) (E : ι → ℂ)
    (hE : ∀ ν, He (Φ ν) = E ν • Φ ν) (χ : ι → ℂ) (μ : ι) :
    ⟪Φ μ, He (∑ ν, χ ν • Φ ν)⟫_ℂ = E μ * χ μ := by
  have : He (∑ ν, χ ν • Φ ν) = ∑ ν, (χ ν * E ν) • Φ ν := by
    simp [map_sum, hE, smul_smul]
  rw [this, hΦ.inner_right_fintype]; ring

/-- Existence of the exact factorization at fixed `R` (§7): any nonzero `Ψ_R`
is `χ · Φ_R` with `χ = ‖Ψ_R‖` and `‖Φ_R‖ = 1`. -/
theorem exact_factorization_exists (ψ : H) (h : ψ ≠ 0) :
    ∃ Φ : H, ‖Φ‖ = 1 ∧ ψ = (‖ψ‖ : ℂ) • Φ := by
  have hn : (‖ψ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h)
  refine ⟨((‖ψ‖ : ℂ)⁻¹) • ψ, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)
  · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- Marginal normalization: `‖χ Φ‖² = |χ|²` when `‖Φ‖ = 1`. -/
theorem norm_sq_factorized (c : ℂ) (Φ : H) (h : ‖Φ‖ = 1) : ‖c • Φ‖ ^ 2 = ‖c‖ ^ 2 := by
  rw [norm_smul, h]; simp

end Projections

section ProductRule
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `(χΦ)'' = χ''Φ + 2χ'Φ' + χΦ''` (used to derive the conditional equation, §7). -/
theorem product_rule_second (χ χ₁ χ₂ : ℝ → ℝ) (Φ Φ₁ Φ₂ : ℝ → E)
    (hχ : ∀ t, HasDerivAt χ (χ₁ t) t) (hχ₁ : ∀ t, HasDerivAt χ₁ (χ₂ t) t)
    (hΦ : ∀ t, HasDerivAt Φ (Φ₁ t) t) (hΦ₁ : ∀ t, HasDerivAt Φ₁ (Φ₂ t) t) (t : ℝ) :
    HasDerivAt (fun s => χ₁ s • Φ s + χ s • Φ₁ s)
      (χ₂ t • Φ t + (2 : ℝ) • χ₁ t • Φ₁ t + χ t • Φ₂ t) t := by
  have h1 := (hχ₁ t).smul (hΦ t)
  have h2 := (hχ t).smul (hΦ₁ t)
  convert h1.add h2 using 1
  module

/-- Dividing the molecular equation by `χ ≠ 0` gives the conditional electronic equation. -/
theorem conditional_equation (Φ Φ₁ Φ₂ HΦ : E) (χ χ₁ χ₂ M Emol : ℝ) (hχ : χ ≠ 0) (hM : M ≠ 0) :
    (-(1 / (2 * M))) • (χ₂ • Φ + (2 : ℝ) • χ₁ • Φ₁ + χ • Φ₂) + χ • HΦ = (Emol * χ) • Φ ↔
    HΦ - ((1 / M) * (χ₁ / χ)) • Φ₁ - (1 / (2 * M)) • Φ₂
      - ((1 / (2 * M)) * (χ₂ / χ)) • Φ = Emol • Φ := by
  have key : χ • (HΦ - ((1 / M) * (χ₁ / χ)) • Φ₁ - (1 / (2 * M)) • Φ₂
      - ((1 / (2 * M)) * (χ₂ / χ)) • Φ - Emol • Φ)
      = (-(1 / (2 * M))) • (χ₂ • Φ + (2 : ℝ) • χ₁ • Φ₁ + χ • Φ₂) + χ • HΦ - (Emol * χ) • Φ := by
    match_scalars <;> field_simp
  constructor
  · intro h
    have h0 : χ • (HΦ - ((1 / M) * (χ₁ / χ)) • Φ₁ - (1 / (2 * M)) • Φ₂
        - ((1 / (2 * M)) * (χ₂ / χ)) • Φ - Emol • Φ) = 0 := by rw [key, h, sub_self]
    rcases smul_eq_zero.mp h0 with h0 | h0
    · exact absurd h0 hχ
    · exact sub_eq_zero.mp h0
  · intro h
    have : χ • (HΦ - ((1 / M) * (χ₁ / χ)) • Φ₁ - (1 / (2 * M)) • Φ₂
        - ((1 / (2 * M)) * (χ₂ / χ)) • Φ - Emol • Φ) = 0 := by rw [h, sub_self, smul_zero]
    rw [key] at this
    exact sub_eq_zero.mp this

end ProductRule

/-! ## Hohenberg–Kohn (abstract form) -/

/-- First HK theorem (core): two *distinct* non-degenerate ground states cannot share a
density. `f` is the universal part `⟨T+W⟩`, `P v (ρ Ψ) = ⟨Ψ|V_v|Ψ⟩`. -/
theorem hohenberg_kohn {X D V : Type*} (f : X → ℝ) (ρ : X → D) (P : V → D → ℝ)
    (v₁ v₂ : V) (Ψ₁ Ψ₂ : X)
    (h₁ : ∀ x, x ≠ Ψ₁ → f Ψ₁ + P v₁ (ρ Ψ₁) < f x + P v₁ (ρ x))
    (h₂ : ∀ x, x ≠ Ψ₂ → f Ψ₂ + P v₂ (ρ Ψ₂) < f x + P v₂ (ρ x))
    (hne : Ψ₁ ≠ Ψ₂) : ρ Ψ₁ ≠ ρ Ψ₂ := by
  intro h
  have a := h₁ Ψ₂ hne.symm
  have b := h₂ Ψ₁ hne
  rw [h] at a b
  linarith

/-- Second HK theorem (variational principle). -/
theorem hk_variational {X : Type*} (E : X → ℝ) (Ψ₀ : X) (h : ∀ x, E Ψ₀ ≤ E x) (x : X) :
    E Ψ₀ ≤ E x := h x

/-! ## §3 Harmonic oscillator: ground state and `ω² = k/μ` -/

theorem omega_sq (k μ : ℝ) (h : 0 ≤ k / μ) : Real.sqrt (k / μ) ^ 2 = k / μ :=
  Real.sq_sqrt h

/-- `ψ(x) = e^{-μωx²/2}` solves `-ψ''/(2μ) + ½μω²x²ψ = ½ωψ`: `E₀ = ω/2`. -/
theorem gaussian_ground_state (μ ω : ℝ) (hμ : μ ≠ 0) (x : ℝ) :
    -(1 / (2 * μ)) * deriv (deriv (fun y : ℝ => Real.exp (-(μ * ω / 2) * y ^ 2))) x
      + (1 / 2) * μ * ω ^ 2 * x ^ 2 * Real.exp (-(μ * ω / 2) * x ^ 2)
    = (1 / 2) * ω * Real.exp (-(μ * ω / 2) * x ^ 2) := by
  set ψ : ℝ → ℝ := fun y => Real.exp (-(μ * ω / 2) * y ^ 2) with hψ
  have hd : ∀ y, HasDerivAt ψ ((-(μ * ω) * y) * ψ y) y := by
    intro y
    have := (((hasDerivAt_pow 2 y).const_mul (-(μ * ω / 2))).exp)
    convert this using 1
    simp only [hψ]; push_cast; ring
  have hdd : deriv ψ = fun y => (-(μ * ω) * y) * ψ y := funext fun y => (hd y).deriv
  have h2 : HasDerivAt (fun y => (-(μ * ω) * y) * ψ y)
      ((-(μ * ω)) * ψ x + (-(μ * ω) * x) * ((-(μ * ω) * x) * ψ x)) x := by
    refine (((hasDerivAt_id x).const_mul (-(μ * ω))).mul (hd x)).congr_deriv ?_
    simp only [id]; ring
  rw [hdd, h2.deriv]
  simp only [hψ]
  field_simp
  ring

/-! ## §3 Full harmonic spectrum `E_n = (n + ½)ω` via Hermite polynomials -/

open Polynomial in
/-- Probabilists' Hermite polynomial over `ℝ` (Mathlib's `hermite`, mapped from `ℤ`). -/
noncomputable def He (n : ℕ) : ℝ[X] := (hermite n).map (Int.castRingHom ℝ)

open Polynomial in
theorem He_zero : He 0 = 1 := by simp [He, hermite_zero]

open Polynomial in
theorem He_succ (n : ℕ) : He (n + 1) = X * He n - derivative (He n) := by
  simp [He, hermite_succ, Polynomial.derivative_map]

open Polynomial in
/-- `He_{n+1}' = (n+1) He_n`. -/
theorem He_deriv (n : ℕ) : derivative (He (n + 1)) = C ((n : ℝ) + 1) * He n := by
  induction n with
  | zero => rw [He_succ 0, He_zero]; simp
  | succ n ih =>
    rw [He_succ (n + 1), derivative_sub, derivative_mul, derivative_X, ih,
      derivative_C_mul, He_succ n]
    simp only [Nat.cast_succ, C_add, C_1]
    ring

open Polynomial in
/-- Hermite ODE: `He'' = X He' − n He`. -/
theorem He_ode (n : ℕ) :
    derivative (derivative (He n)) = X * derivative (He n) - C (n : ℝ) * He n := by
  cases n with
  | zero => simp [He_zero]
  | succ k =>
    rw [He_deriv k, derivative_C_mul, He_succ k]
    simp only [Nat.cast_succ, C_add, C_1]
    ring

open Polynomial in
/-- `ψ_n(x) = He_n(√(2μω) x) e^{-μωx²/2}` solves
`-ψ''/(2μ) + ½μω²x²ψ = (n+½)ω ψ`: the whole harmonic spectrum. -/
theorem oscillator_eigen (n : ℕ) (μ ω : ℝ) (hμ : 0 < μ) (hω : 0 < ω) (x : ℝ) :
    let c := Real.sqrt (2 * μ * ω)
    let ψ : ℝ → ℝ := fun y => (He n).eval (c * y) * Real.exp (-(μ * ω / 2) * y ^ 2);
    -(1 / (2 * μ)) * deriv (deriv ψ) x + (1 / 2) * μ * ω ^ 2 * x ^ 2 * ψ x
      = ((n : ℝ) + 1 / 2) * ω * ψ x := by
  intro c ψ
  have hc2 : c * c = 2 * μ * ω := Real.mul_self_sqrt (by positivity)
  have hP : ∀ (P : ℝ[X]) (y : ℝ),
      HasDerivAt (fun y => P.eval (c * y)) (c * (derivative P).eval (c * y)) y := by
    intro P y
    have h1 : HasDerivAt (fun y : ℝ => c * y) c y := by
      simpa using (hasDerivAt_id y).const_mul c
    refine ((Polynomial.hasDerivAt P (c * y)).comp y h1).congr_deriv ?_
    ring
  have hg : ∀ y : ℝ, HasDerivAt (fun y : ℝ => Real.exp (-(μ * ω / 2) * y ^ 2))
      (-(μ * ω * y) * Real.exp (-(μ * ω / 2) * y ^ 2)) y := by
    intro y
    have := (((hasDerivAt_pow 2 y).const_mul (-(μ * ω / 2))).exp)
    convert this using 1
    push_cast; ring
  set q := He n with hq
  have hψ1 : ∀ y, HasDerivAt ψ
      (c * (derivative q).eval (c * y) * Real.exp (-(μ * ω / 2) * y ^ 2)
        + q.eval (c * y) * (-(μ * ω * y) * Real.exp (-(μ * ω / 2) * y ^ 2))) y :=
    fun y => (hP q y).mul (hg y)
  have hd1 : deriv ψ = fun y => c * (derivative q).eval (c * y) * Real.exp (-(μ * ω / 2) * y ^ 2)
        + q.eval (c * y) * (-(μ * ω * y) * Real.exp (-(μ * ω / 2) * y ^ 2)) :=
    funext fun y => (hψ1 y).deriv
  have hA : HasDerivAt (fun y => c * (derivative q).eval (c * y) * Real.exp (-(μ * ω / 2) * y ^ 2))
      (c * (c * (derivative (derivative q)).eval (c * x)) * Real.exp (-(μ * ω / 2) * x ^ 2)
        + c * (derivative q).eval (c * x) * (-(μ * ω * x) * Real.exp (-(μ * ω / 2) * x ^ 2))) x :=
    ((hP (derivative q) x).const_mul c).mul (hg x)
  have hlin : HasDerivAt (fun y : ℝ => -(μ * ω * y)) (-(μ * ω)) x := by
    have h := ((hasDerivAt_id' x).const_mul (μ * ω)).neg
    exact h.congr_deriv (by ring)
  have hB : HasDerivAt (fun y => q.eval (c * y) * (-(μ * ω * y) * Real.exp (-(μ * ω / 2) * y ^ 2)))
      (c * (derivative q).eval (c * x) * (-(μ * ω * x) * Real.exp (-(μ * ω / 2) * x ^ 2))
        + q.eval (c * x) * (-(μ * ω) * Real.exp (-(μ * ω / 2) * x ^ 2)
          + (-(μ * ω * x)) * (-(μ * ω * x) * Real.exp (-(μ * ω / 2) * x ^ 2)))) x :=
    (hP q x).mul (hlin.mul (hg x))
  have hsum : HasDerivAt
      (fun y => c * (derivative q).eval (c * y) * Real.exp (-(μ * ω / 2) * y ^ 2)
        + q.eval (c * y) * (-(μ * ω * y) * Real.exp (-(μ * ω / 2) * y ^ 2))) _ x := hA.add hB
  rw [hd1, hsum.deriv]
  have hq2 : (derivative (derivative q)).eval (c * x)
      = (c * x) * (derivative q).eval (c * x) - (n : ℝ) * q.eval (c * x) := by
    have := congrArg (Polynomial.eval (c * x)) (He_ode n)
    simpa using this
  rw [hq2]
  have hs : 1 / (2 * μ) * (2 * μ) = 1 := by field_simp
  simp only [ψ]
  linear_combination
    (Real.exp (-(μ * ω / 2) * x ^ 2) * q.eval (c * x) * (ω * n + ω / 2 - μ * ω ^ 2 * x ^ 2 / 2)) * hs
    + (-(1 / (2 * μ)) * Real.exp (-(μ * ω / 2) * x ^ 2)
        * (c * x * (derivative q).eval (c * x) - n * q.eval (c * x))) * hc2

/-! ## §7 Measure-theoretic marginal normalization (Fubini) -/

open MeasureTheory in
/-- `∫∫ |χ(R)Φ_R(r)|² = ∫ |χ(R)|²` when `∫|Φ_R|² = 1` for every `R`
(continuum version of the normalization of the exact factorization). -/
theorem marginal_normalization {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (χ : α → ℂ) (Φ : α → β → ℂ) (hΦm : Measurable (Function.uncurry Φ)) (hχ : Measurable χ)
    (hΦ : ∀ R, ∫⁻ r, ‖Φ R r‖ₑ ^ 2 ∂ν = 1) :
    ∫⁻ z, ‖χ z.1 * Φ z.1 z.2‖ₑ ^ 2 ∂(μ.prod ν) = ∫⁻ R, ‖χ R‖ₑ ^ 2 ∂μ := by
  have hm : Measurable fun z : α × β => ‖χ z.1 * Φ z.1 z.2‖ₑ ^ 2 := by
    have : Measurable fun z : α × β => χ z.1 * Φ z.1 z.2 := (hχ.comp measurable_fst).mul hΦm
    exact this.eNorm.pow_const 2
  rw [lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun R => ?_
  simp only [eNorm_mul, mul_pow]
  have hmeas : Measurable fun y => ‖Φ R y‖ₑ ^ 2 :=
    (hΦm.comp measurable_prodMk_left).eNorm.pow_const 2
  rw [lintegral_const_mul _ hmeas, hΦ R, mul_one]

/-! ## §8 Slater determinants: non-interacting `N`-electron equation → one-electron equations -/

section Slater
variable {X : Type*} {N : ℕ} (h : (X → ℂ) →ₗ[ℂ] (X → ℂ))

/-- The one-electron operator `h` acting on the `i`-th electron coordinate only. -/
noncomputable def applyAt (i : Fin N) (Ψ : (Fin N → X) → ℂ) : (Fin N → X) → ℂ :=
  fun x => h (fun y => Ψ (Function.update x i y)) (x i)

/-- `h_i` acting on a product of one-electron functions. -/
theorem applyAt_prod (f : Fin N → X → ℂ) (e : Fin N → ℂ) (hf : ∀ j, h (f j) = e j • f j)
    (i : Fin N) (x : Fin N → X) :
    applyAt h i (fun x => ∏ j, f j (x j)) x = e i * ∏ j, f j (x j) := by
  unfold applyAt
  have key : (fun y => ∏ j, f j (Function.update x i y j))
      = (∏ j ∈ Finset.univ.erase i, f j (x j)) • f i := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
      mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only []
  rw [key, map_smul, hf i, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- `h_i` is linear (finite sums of functions). -/
theorem applyAt_sum {ι : Type*} [Fintype ι] (c : ι → ℂ) (F : ι → (Fin N → X) → ℂ)
    (i : Fin N) (x : Fin N → X) :
    applyAt h i (fun x => ∑ a, c a * F a x) x = ∑ a, c a * applyAt h i (F a) x := by
  unfold applyAt
  have : (fun y => ∑ a, c a * F a (Function.update x i y))
      = ∑ a, c a • (fun y => F a (Function.update x i y)) := by
    funext y; simp [Finset.sum_apply]
  simp only []
  rw [this, map_sum]
  simp [map_smul, Finset.sum_apply]

/-- A Slater determinant of eigenfunctions of `h` is an eigenfunction of `Σ_i h_i`
with eigenvalue `Σ_k ε_k`: the non-interacting `N`-electron problem reduces to the
one-electron (KS) equations. -/
theorem slater_eigen (φ : Fin N → X → ℂ) (ε : Fin N → ℂ) (hφ : ∀ k, h (φ k) = ε k • φ k)
    (x : Fin N → X) :
    ∑ i, applyAt h i (fun x => Matrix.det (fun k i => φ k (x i))) x
      = (∑ k, ε k) * Matrix.det (fun k i => φ k (x i)) := by
  have hdet : (fun x : Fin N → X => Matrix.det (fun k i => φ k (x i)))
      = fun x => ∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, φ (σ i) (x i) := by
    funext x; exact Matrix.det_apply' _
  rw [hdet]
  have hx : Matrix.det (fun k i => φ k (x i))
      = ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, φ (σ i) (x i) :=
    Matrix.det_apply' _
  rw [hx]
  have step : ∀ i, applyAt h i (fun x => ∑ σ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ j, φ (σ j) (x j)) x
      = ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : ℂ) * (ε (σ i) * ∏ j, φ (σ j) (x j)) := by
    intro i
    rw [applyAt_sum h (fun σ : Equiv.Perm (Fin N) => ((Equiv.Perm.sign σ : ℤ) : ℂ))
      (fun σ x => ∏ j, φ (σ j) (x j)) i x]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [applyAt_prod h (fun j => φ (σ j)) (fun j => ε (σ j)) (fun j => hφ (σ j)) i x]
  simp only [step]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have : ∑ i, ε (σ i) = ∑ k, ε k := Equiv.sum_comp σ ε
  rw [← this, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

end Slater

/-! ## Exact constraints and functional derivatives -/

/-- Functional derivative of the Hartree-type energy `E[n] = ½ B(n,n)` (`B` symmetric
bilinear): `d/dε E[n + εδ]|₀ = B(n, δ)`, i.e. `δE_H/δn = v_H = B(n,·)`. -/
theorem hartree_functional_derivative {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsym : ∀ a b, B a b = B b a) (n δ : V) :
    HasDerivAt (fun ε : ℝ => (1 / 2) * B (n + ε • δ) (n + ε • δ)) (B n δ) 0 := by
  have hf : (fun ε : ℝ => (1 / 2) * B (n + ε • δ) (n + ε • δ))
      = fun ε => (1 / 2) * B n n + B n δ * ε + (1 / 2 * B δ δ) * ε ^ 2 := by
    funext ε
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hsym δ n]
    ring
  rw [hf]
  have h1 := (((hasDerivAt_id' (0 : ℝ)).const_mul (B n δ)).const_add ((1 / 2) * B n n))
  have h2 := (hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2) * B δ δ)
  exact (h1.add h2).congr_deriv (by simp)

section SelfInteraction
open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- One-electron self-interaction freedom: for a single orbital `φ`, the exact exchange
energy `E_x = -½∬|γ(x,y)|²/|x-y|`, with `γ(x,y) = φ(x) φ(y)*`, equals `-E_H[|φ|²]`. -/
theorem one_electron_self_interaction (μ : Measure E) (φ : E → ℂ) :
    -(1 / 2) * ∫ x, ∫ y, ‖φ x * (starRingEnd ℂ) (φ y)‖ ^ 2 / ‖x - y‖ ∂μ ∂μ
      = -((1 / 2) * ∫ x, ∫ y, ‖φ x‖ ^ 2 * ‖φ y‖ ^ 2 / ‖x - y‖ ∂μ ∂μ) := by
  have : ∀ x y, ‖φ x * (starRingEnd ℂ) (φ y)‖ ^ 2 = ‖φ x‖ ^ 2 * ‖φ y‖ ^ 2 := by
    intro x y; rw [norm_mul, Complex.norm_conj]; ring
  simp only [this]
  ring

end SelfInteraction

section Scaling
open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Uniform coordinate scaling of the Hartree energy: with `n_γ(x) = γ^d n(γx)`,
`E_H[n_γ] = γ E_H[n]` (`d = dim E`; `d = 3` physically). -/
theorem hartree_scaling (n : E → ℝ) (γ : ℝ) (hγ : 0 < γ) :
    (1 / 2) * ∫ x : E, γ ^ Module.finrank ℝ E * n (γ • x) *
        ∫ y : E, γ ^ Module.finrank ℝ E * n (γ • y) / ‖x - y‖
      = γ * ((1 / 2) * ∫ x : E, n x * ∫ y : E, n y / ‖x - y‖) := by
  set d := Module.finrank ℝ E with hd
  have hpd : 0 < γ ^ d := pow_pos hγ d
  have hinner : ∀ x : E, ∫ y : E, γ ^ d * n (γ • y) / ‖x - y‖
      = γ * ∫ z : E, n z / ‖γ • x - z‖ := by
    intro x
    have h1 : ∀ y : E, γ ^ d * n (γ • y) / ‖x - y‖
        = (γ ^ d * γ) * (fun z : E => n z / ‖γ • x - z‖) (γ • y) := by
      intro y
      simp only []
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hγ.le]
      rcases eq_or_ne ‖x - y‖ 0 with h | h
      · simp [h]
      · field_simp
    simp_rw [h1]
    have key : ∫ a : E, n (γ • a) / ‖γ • x - γ • a‖
        = (γ ^ d)⁻¹ * ∫ z : E, n z / ‖γ • x - z‖ := by
      have := Measure.integral_comp_smul (μ := (volume : Measure E))
        (fun z : E => n z / ‖γ • x - z‖) γ
      rw [abs_of_pos (inv_pos.mpr hpd), smul_eq_mul] at this
      exact this
    rw [integral_const_mul, key]
    field_simp
  simp_rw [hinner]
  have h2 : ∀ x : E, γ ^ d * n (γ • x) * (γ * ∫ z : E, n z / ‖γ • x - z‖)
      = (γ ^ d * γ) * (fun w : E => n w * ∫ z : E, n z / ‖w - z‖) (γ • x) := by
    intro x; simp only []; ring
  simp_rw [h2]
  have key : ∫ a : E, n (γ • a) * ∫ z : E, n z / ‖γ • a - z‖
      = (γ ^ d)⁻¹ * ∫ x : E, n x * ∫ y : E, n y / ‖x - y‖ := by
    have := Measure.integral_comp_smul (μ := (volume : Measure E))
      (fun w : E => n w * ∫ z : E, n z / ‖w - z‖) γ
    rw [abs_of_pos (inv_pos.mpr hpd), smul_eq_mul] at this
    exact this
  rw [integral_const_mul, key]
  field_simp

end Scaling

/-! ## Shared Born–Oppenheimer definitions -/

section BOSystem
variable {𝒞 H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A molecule in the Born–Oppenheimer framework: a configuration space `𝒞` of the nuclei,
an electronic Hilbert space `H`, a family of symmetric electronic Hamiltonians `H_e(R)`,
the nuclear repulsion `V_NN(R)` and a nuclear mass `M > 0` (1D reduction of the notes). -/
structure BOSystem (𝒞 H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  He : 𝒞 → (H →ₗ[ℂ] H)
  VNN : 𝒞 → ℝ
  M : ℝ
  M_pos : 0 < M
  symm : ∀ R x y, ⟪He R x, y⟫_ℂ = ⟪x, He R y⟫_ℂ

/-- The expectation value of `H_e(R)` is real (so BO energies make sense). -/
theorem BOSystem.expectation_real (S : BOSystem 𝒞 H) (R : 𝒞) (x : H) :
    (⟪x, S.He R x⟫_ℂ).im = 0 := by
  have h : ⟪x, S.He R x⟫_ℂ = (starRingEnd ℂ) ⟪x, S.He R x⟫_ℂ := by
    rw [inner_conj_symm, S.symm]
  have := congrArg Complex.im h
  simp only [Complex.conj_im] at this
  linarith

/-- Diagonal of the coupled equations for a `BOSystem`: if `Φ_ν` are orthonormal eigenstates of
`H_e(R)` with energies `E_ν`, projecting `H_e(R) Σ χ_ν Φ_ν` on `Φ_μ` gives `E_μ χ_μ`. -/
theorem BOSystem.project_energy {ι : Type*} [Fintype ι] [DecidableEq ι] (S : BOSystem 𝒞 H)
    (R : 𝒞) (Φ : ι → H) (hΦ : Orthonormal ℂ Φ) (E : ι → ℂ)
    (hE : ∀ ν, S.He R (Φ ν) = E ν • Φ ν) (χ : ι → ℂ) (μ : ι) :
    ⟪Φ μ, S.He R (∑ ν, χ ν • Φ ν)⟫_ℂ = E μ * χ μ :=
  DftBeyondBO.project_energy (S.He R) Φ hΦ E hE χ μ

end BOSystem

end DftBeyondBO
