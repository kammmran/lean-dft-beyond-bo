import Mathlib

/-!
# The model diatomic of Dupuy, Lasorne, Fromager (2026), Sec. IV

L. Dupuy, B. Lasorne, E. Fromager, *Exactly factorized molecular Kohn–Sham density functional
theory*, arXiv:2601.03972v3, Eq. (64): a Hubbard dimer in the two-electron singlet basis
`Φ₁ = |1↑1↓⟩`, `Φ₂ = (|1↑2↓⟩ − |1↓2↑⟩)/√2`, `Φ₃ = |2↑2↓⟩`,

```
        ⎡ U − Δv   −√2 t     0     ⎤
  H  =  ⎢ −√2 t      0     −√2 t   ⎥ ,
        ⎣   0      −√2 t   U + Δv  ⎦
```

where `U`, `t`, `Δv` depend on the bond length `R` (the paper's parametrization is not published).
Everything below holds for *every* value of the parameters, hence for every `R` and every
parametrization.

* `hubbardDimer_symm`: `H` is real symmetric (so BO surfaces `E_ν(R)` exist).
* `hubbardDimer_eigen_sym`, `hubbardDimer_ground_sym`: at the symmetric point `Δv = 0` the BO
  ground state is `(2√2 t, U + s, 2√2 t)` with `E₀ = (U − s)/2`, `s = √(U² + 16t²)`, and `E₀` is the
  minimum of the energy (variational principle, proved directly).
* `siteDensity_sum`, `siteDensity_diff_sym`: site occupations `n₁ = 2c₁² + c₂²`, `n₂ = c₂² + 2c₃²`
  sum to `2` electrons, and the symmetric ground state has `Δn = n₁ − n₂ = 0` (no charge transfer),
  the quantity plotted in Fig. 1 of the paper.
-/

open Matrix

namespace DftBeyondBOModel

/-- The Hubbard-dimer Hamiltonian of Eq. (64). -/
noncomputable def hubbardDimer (U t Δv : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![U - Δv, -(√2 * t), 0; -(√2 * t), 0, -(√2 * t); 0, -(√2 * t), U + Δv]

/-- The Hamiltonian of Eq. (64) is symmetric. -/
theorem hubbardDimer_symm (U t Δv : ℝ) : (hubbardDimer U t Δv)ᵀ = hubbardDimer U t Δv := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hubbardDimer]

/-- Energy `⟨x|H|x⟩` of a real coefficient vector `x = (a, b, c)`. -/
theorem energy_eq (U t Δv : ℝ) (x : Fin 3 → ℝ) :
    x ⬝ᵥ (hubbardDimer U t Δv *ᵥ x)
      = (U - Δv) * x 0 ^ 2 + (U + Δv) * x 2 ^ 2 - 2 * √2 * t * x 1 * (x 0 + x 2) := by
  simp [hubbardDimer, mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Symmetric point `Δv = 0`: `(2√2 t, U + s, 2√2 t)` is an eigenvector with
`E₀ = (U − s)/2`, `s = √(U² + 16 t²)`. -/
theorem hubbardDimer_eigen_sym (U t : ℝ) :
    let s := √(U ^ 2 + 16 * t ^ 2)
    hubbardDimer U t 0 *ᵥ ![2 * √2 * t, U + s, 2 * √2 * t]
      = ((U - s) / 2) • ![2 * √2 * t, U + s, 2 * √2 * t] := by
  intro s
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : s ^ 2 = U ^ 2 + 16 * t ^ 2 := Real.sq_sqrt (by positivity)
  ext i; fin_cases i
  · simp [hubbardDimer, mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [hubbardDimer, mulVec, dotProduct, Fin.sum_univ_three]
    linear_combination (1 / 2 : ℝ) * hs - 4 * t ^ 2 * h2
  · simp [hubbardDimer, mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- Variational principle at `Δv = 0`: every state has energy at least `E₀ = (U − s)/2`. -/
theorem hubbardDimer_ground_sym (U t : ℝ) (x : Fin 3 → ℝ) :
    (U - √(U ^ 2 + 16 * t ^ 2)) / 2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ (hubbardDimer U t 0 *ᵥ x) := by
  set s := √(U ^ 2 + 16 * t ^ 2) with hsdef
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs : s ^ 2 = U ^ 2 + 16 * t ^ 2 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsU : |U| ≤ s := by
    rw [hsdef]; exact Real.abs_le_sqrt (by nlinarith [sq_nonneg t])
  have hα : 0 ≤ (U + s) / 2 := by linarith [neg_abs_le U]
  have hβ : 0 ≤ (s - U) / 2 := by linarith [le_abs_self U]
  rw [energy_eq]
  have hxx : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [hxx]
  set a := x 0; set b := x 1; set c := x 2
  set α := (U + s) / 2; set β := (s - U) / 2
  have hαβ : α * β = 4 * t ^ 2 := by simp only [α, β]; nlinarith [hs]
  -- key identity: 2α (E − E₀‖x‖²) = α²(a−c)² + (α(a+c) − 2√2 t b)²
  have key : 2 * α * ((U - 0) * a ^ 2 + (U + 0) * c ^ 2 - 2 * √2 * t * b * (a + c)
      - (U - s) / 2 * (a ^ 2 + b ^ 2 + c ^ 2))
      = α ^ 2 * (a - c) ^ 2 + (α * (a + c) - 2 * √2 * t * b) ^ 2 := by
    have hU : U = α - β := by simp only [α, β]; ring
    have hs' : s = α + β := by simp only [α, β]; ring
    rw [hU, hs']
    linear_combination (2 * b ^ 2) * hαβ + (-(4 : ℝ)) * t ^ 2 * b ^ 2 * h2
  rcases hα.lt_or_eq with hpos | hzero
  · have : 0 ≤ 2 * α * ((U - 0) * a ^ 2 + (U + 0) * c ^ 2 - 2 * √2 * t * b * (a + c)
        - (U - s) / 2 * (a ^ 2 + b ^ 2 + c ^ 2)) := by
      rw [key]; positivity
    have h := nonneg_of_mul_nonneg_right this (by linarith : (0:ℝ) < 2 * α)
    linarith
  · -- α = 0 forces t = 0 and U = -s ≤ 0
    have ht : t = 0 := by
      have : 4 * t ^ 2 = 0 := by rw [← hαβ, ← hzero, zero_mul]
      nlinarith [sq_nonneg t]
    subst ht
    have hU : U = -s := by simp only [α] at hzero; linarith
    simp only [mul_zero, zero_mul, sub_zero]
    nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c, hβ]

/-- Site occupations of a normalized two-electron state `c₁Φ₁ + c₂Φ₂ + c₃Φ₃`:
`n₁ = 2c₁² + c₂²`, `n₂ = c₂² + 2c₃²`, and `n₁ + n₂ = 2`. -/
theorem siteDensity_sum (c : Fin 3 → ℝ) (hn : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = 1) :
    (2 * c 0 ^ 2 + c 1 ^ 2) + (c 1 ^ 2 + 2 * c 2 ^ 2) = 2 := by
  linear_combination 2 * hn

/-- The symmetric ground state `(2√2 t, U + s, 2√2 t)` has `Δn = n₁ − n₂ = 0`:
no charge transfer at `Δv = 0` (cf. Fig. 1 of the paper). -/
theorem siteDensity_diff_sym (U t : ℝ) :
    let c := ![2 * √2 * t, U + √(U ^ 2 + 16 * t ^ 2), 2 * √2 * t]
    (2 * c 0 ^ 2 + c 1 ^ 2) - (c 1 ^ 2 + 2 * c 2 ^ 2) = 0 := by
  simp
  ring

end DftBeyondBOModel
