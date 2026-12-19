import DftBeyondBO

/-!
# Checks against Dupuy, Lasorne, Fromager (2026)

L. Dupuy, B. Lasorne, E. Fromager, *Exactly factorized molecular Kohn–Sham density functional
theory*, arXiv:2601.03972v3 (2026). Each theorem below formalizes one equation (or one claim in the
text) of the paper, numbered as in v3. The Hxc potentials of the KS molecule, Eqs. (30)–(31), are
`DftBeyondBO.ks_potentials`.

* `coupling_eq17_eq_notes`: the paper's first-order coupling `(1/M) χ* ∂χ / |χ|²` (Eq. 17) is the
  notes' `(1/M) χ'/χ` wherever `χ ≠ 0` (complex `χ`).
* `vector_potential_real`: the vector potential `A(R) = ⟨Φ_R | -i ∂Φ_R⟩` (Eq. 11) is real when
  `Φ_R` is normalized for all `R` (Eq. 5).
* `coupling_expectation_zero`: `⟨φ | (-i∂ - A) φ⟩ = 0` for the orbital-specific `A` (Eqs. 59, 62),
  which is why the energy is real although the Hamiltonian of Eq. (56) is not Hermitian.
* `slater_eq58`: a Slater determinant of solutions of the one-electron KS-like Eq. (56) solves the
  `N`-electron Eq. (55) with `E = Σ ε_i + V_nn^KS` (Eq. 58). No Hermiticity is assumed, as required
  by the paper ("the above Hamiltonian is not Hermitian").
* `factorization_unique_off_nodes`: A. Abedi, N. T. Maitra, E. K. U. Gross, PRL 105, 123002 (2010),
  Theorem I(b): away from nodes (`χ̃ ≠ 0`) the factorization is unique up to a phase. At nodes it
  is not (`DftBeyondBOGaps.exact_factorization_node`); the published proof divides by `χ̃`.
* `gauge_product_invariant`, `vector_potential_gauge`: AMG Eqs. (11)–(12): under `Φ → e^{iθ}Φ`,
  `χ → e^{-iθ}χ` the product `χΦ` is unchanged and `A → A + θ'`.
* `density_normalization`: E. Fromager, B. Lasorne, Electron. Struct. 6, 025002 (2024),
  Eqs. (41)–(42) in discrete form: `n₀ = Γ₀⁻¹ Σ_{μν} χ̄_μ χ_ν n_{μν}` integrates to `N_e`.
-/

open scoped InnerProductSpace ComplexConjugate

namespace DftBeyondBOPaper

/-- Eq. (17) vs the notes: `χ̄ χ' / |χ|² = χ'/χ` for `χ ≠ 0`, so
`U^coup(1) = -(1/M) χ̄ ∂χ/|χ|² ∂_R` is the notes' `-(1/M)(χ'/χ) ∂_R`. -/
theorem coupling_eq17_eq_notes (M : ℝ) (χ χ' : ℂ) (hχ : χ ≠ 0) :
    -(1 / (M : ℂ)) * (conj χ * χ' / ((‖χ‖ : ℂ) ^ 2)) = -(1 / (M : ℂ)) * (χ' / χ) := by
  have hn : ((‖χ‖ : ℂ) ^ 2) = conj χ * χ := by
    rw [← Complex.conj_mul']
  have hc : conj χ ≠ 0 := (map_ne_zero _).mpr hχ
  rw [hn]
  field_simp

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Eqs. (5), (11): if `‖Φ_R‖ = 1` for all `R`, then `A(R) = ⟨Φ_R | -i ∂_R Φ_R⟩` is real. -/
theorem vector_potential_real (Φ Φ' : ℝ → H) (hd : ∀ R, HasDerivAt Φ (Φ' R) R)
    (hn : ∀ R, ‖Φ R‖ = 1) (R : ℝ) :
    (⟪Φ R, (-Complex.I) • Φ' R⟫_ℂ).im = 0 := by
  have h := DftBeyondBO.inner_deriv_re_eq_zero Φ Φ' hd hn R
  rw [inner_smul_right]
  simp [Complex.mul_im, h]

/-- Eqs. (59), (62): with `A = ⟨φ | -i ∂φ⟩` and `‖φ‖ = 1`,
`⟨φ | (-i ∂ - A) φ⟩ = 0`: the first-order coupling has zero expectation value. -/
theorem coupling_expectation_zero (φ φ' : H) (hn : ‖φ‖ = 1) :
    ⟪φ, (-Complex.I) • φ' - ⟪φ, (-Complex.I) • φ'⟫_ℂ • φ⟫_ℂ = 0 := by
  have h1 : ⟪φ, φ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hn]; simp
  rw [inner_sub_right, inner_smul_right (𝕜 := ℂ) (x := φ) (y := φ), h1, mul_one, sub_self]

/-- Abedi–Maitra–Gross Theorem I(b), at one geometry `R`: if `χΦ = χ̃Φ̃` with unit `Φ, Φ̃` and
`χ̃ ≠ 0`, then `|χ| = |χ̃|` and `Φ̃ = g Φ` with `|g| = 1` (a gauge phase). -/
theorem factorization_unique_off_nodes (c c' : ℂ) (Φ Φ' : H) (hΦ : ‖Φ‖ = 1) (hΦ' : ‖Φ'‖ = 1)
    (hc' : c' ≠ 0) (h : c • Φ = c' • Φ') :
    ‖c‖ = ‖c'‖ ∧ ∃ g : ℂ, ‖g‖ = 1 ∧ Φ' = g • Φ := by
  have hn : ‖c‖ = ‖c'‖ := by
    have := congrArg norm h
    rwa [norm_smul, norm_smul, hΦ, hΦ', mul_one, mul_one] at this
  refine ⟨hn, c / c', ?_, ?_⟩
  · rw [norm_div, hn, div_self (norm_ne_zero_iff.mpr hc')]
  · rw [div_eq_inv_mul, mul_smul, h, smul_smul, inv_mul_cancel₀ hc', one_smul]

/-- AMG (11): the gauge transformation leaves `Ψ = χΦ` unchanged. -/
theorem gauge_product_invariant (θ : ℝ) (χ : ℂ) (Φ : H) :
    (Complex.exp (-(θ : ℂ) * Complex.I) * χ) • (Complex.exp ((θ : ℂ) * Complex.I) • Φ) = χ • Φ := by
  rw [smul_smul, mul_comm, ← mul_assoc, ← Complex.exp_add]
  simp

/-- AMG (12): if `Φ̃ = e^{iθ}Φ`, so `Φ̃' = e^{iθ}(iθ'Φ + Φ')`, then
`⟨Φ̃|-iΦ̃'⟩ = θ'‖Φ‖² + ⟨Φ|-iΦ'⟩`, i.e. `Ã = A + θ'` for normalized `Φ`. -/
theorem vector_potential_gauge (θ θ' : ℝ) (Φ Φ' : H) (hn : ‖Φ‖ = 1) :
    ⟪Complex.exp ((θ : ℂ) * Complex.I) • Φ, (-Complex.I) • (Complex.exp ((θ : ℂ) * Complex.I) •
        ((Complex.I * θ') • Φ + Φ'))⟫_ℂ = θ' + ⟪Φ, (-Complex.I) • Φ'⟫_ℂ := by
  have hu : conj (Complex.exp ((θ : ℂ) * Complex.I)) * Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
    rw [Complex.conj_mul', show (θ : ℂ) * Complex.I = ((θ : ℝ) : ℂ) * Complex.I from rfl,
      Complex.norm_exp_ofReal_mul_I]; simp
  have h1 : ⟪Φ, Φ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hn]; simp
  simp only [inner_smul_left, inner_smul_right, inner_add_right, h1]
  linear_combination (-(Complex.I * (Complex.I * θ' + ⟪Φ, Φ'⟫_ℂ))) * hu
    - θ' * (Complex.I_mul_I)

end Hilbert

/-- FL (41)–(42), discrete: with `Γ₀ = Σ_ν |χ_ν|² ≠ 0` and `Σ_r n_{μν}(r) = N δ_{μν}`, the
conditional density `n₀ = Γ₀⁻¹ Σ_{μν} χ̄_μ χ_ν n_{μν}` is normalized to `N`. -/
theorem density_normalization {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (χ : ι → ℂ) (n : ι → ι → κ → ℂ) (N : ℂ)
    (hn : ∀ μ ν, ∑ r, n μ ν r = if μ = ν then N else 0)
    (hΓ : (∑ ν, (‖χ ν‖ : ℂ) ^ 2) ≠ 0) :
    ∑ r, (∑ ν, (‖χ ν‖ : ℂ) ^ 2)⁻¹ * ∑ μ, ∑ ν, conj (χ μ) * χ ν * n μ ν r = N := by
  rw [← Finset.mul_sum]
  have : ∑ r, ∑ μ, ∑ ν, conj (χ μ) * χ ν * n μ ν r = N * ∑ ν, (‖χ ν‖ : ℂ) ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (γ := κ), ← Finset.mul_sum, hn]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← Complex.conj_mul']; ring
  rw [this]
  field_simp

section Slater
variable {X : Type*} {N : ℕ} (h : (X → ℂ) →ₗ[ℂ] (X → ℂ))

/-- Eqs. (55)–(58): if each orbital solves the one-electron Eq. (56), `h φ_k = ε_k φ_k` (`h` any
linear operator, Hermitian or not), the Slater determinant solves the `N`-electron equation
`(Σ_i h_i + V_nn^KS) Φ = (Σ_k ε_k + V_nn^KS) Φ`. -/
theorem slater_eq58 (φ : Fin N → X → ℂ) (ε : Fin N → ℂ) (Vnn : ℂ)
    (hφ : ∀ k, h (φ k) = ε k • φ k) (x : Fin N → X) :
    ∑ i, DftBeyondBO.applyAt h i (fun x => Matrix.det (fun k i => φ k (x i))) x
        + Vnn * Matrix.det (fun k i => φ k (x i))
      = ((∑ k, ε k) + Vnn) * Matrix.det (fun k i => φ k (x i)) := by
  rw [DftBeyondBO.slater_eigen h φ ε hφ x]
  ring

end Slater

end DftBeyondBOPaper
