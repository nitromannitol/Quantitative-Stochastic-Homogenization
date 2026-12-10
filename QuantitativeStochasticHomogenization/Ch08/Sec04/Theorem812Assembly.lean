import QuantitativeStochasticHomogenization.Ch08.Sec04.Equation352Rescaling
import QuantitativeStochasticHomogenization.Ch08.Sec04.Theorem812Inputs
import QuantitativeStochasticHomogenization.Ch08.Sec04.Implication346
import QuantitativeStochasticHomogenization.Ch08.Sec03.InteriorParabolicMeyersForm

/-!
# Theorem 8.12 for every `k`, from the named inputs

Armstrong–Kuusi–Mourrat, Section 8.4, Theorem 8.12 (AKM.txt 19785-19815), whose proof is that of
Theorem 3.8 with balls replaced by parabolic cylinders. The per-`k` statements `(i)_k`, `(ii)_k`,
`(iii)_k` (`parabolicStatementI`–`III`) for every `k`, by the induction `theorem_8_12_per_k` with
every input discharged:

* the case `k = 0`: `parabolicBase_of_theorem_8_7` (Theorem 8.7, a hypothesis);
* the parabolic (3.50): `parabolicEquation350_of_caloric_approximation` with the caloric
  approximation `section_8_3_caloric_approximation_of` (Theorem 8.3 random, the interior parabolic
  Meyers estimate `interior_parabolic_meyers` and existence for the Cauchy–Dirichlet problem
  with a constant matrix, the last from the field version, `cauchy_dirichlet_existence_of_field`);
* the parabolic (3.52): `parabolicEquation352_of_theorem_8_3`;
* the deterministic (3.46): `caloricImplication346_holds`.

The inputs left as hypotheses are `theorem_8_7_statement`, `theorem_8_3_random_statement` and
`cauchy_dirichlet_zero_source_field_statement`. The third is discharged by
`cauchy_dirichlet_zero_source_field`, the first (given Theorem 8.3) by
`theorem_8_7_of_theorem_8_3_only` with `exists_domain_parH1_solution_source_holds`, all in
`Ch08/Sec04/CauchyDirichletFieldSource.lean`: there `theorem_8_12_per_k_of_8_7_8_3` is conditional
on Theorems 8.7 and 8.3 (random form), and `theorem_8_12_per_k_of_8_3` on Theorem 8.3 (random
form) only.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A symmetric matrix `A` with `1 ≤ A ≤ Λ` as a constant coefficient field. -/
def constCoefficientField {Λ : ℝ} (A : Mat d) (hA : A.transpose = A)
    (hb : HomogenizedMatrixBounds A Λ) : CoefficientField d Λ where
  field := fun _ => A
  locally_integrable := fun _ _ => locallyIntegrable_const _
  symmetric := fun _ => hA
  elliptic := fun _ ξ => hb ξ

/-- **Existence for the Cauchy–Dirichlet problem with a constant matrix**
(`cauchy_dirichlet_existence_statement`) is the case `a = A` constant, `R = 1`, of
`cauchy_dirichlet_existence_field_statement`. -/
theorem cauchy_dirichlet_existence_of_field (h : cauchy_dirichlet_existence_field_statement) :
    cauchy_dirichlet_existence_statement := by
  intro d Λ hΛ U hU hUb t₀ t₁ ht A hA hb f G hfG
  exact h d Λ hΛ U hU hUb t₀ t₁ ht (constCoefficientField A hA hb) 1 one_pos f G hfG

/-- **Theorem 8.12 for every `k`, per-`k` form** (AKM.txt 19785-19815; plan D1): `(i)_k`, `(ii)_k`
and `(iii)_k` for every `k`, from Theorem 8.7, Theorem 8.3 (random form) and the Cauchy–Dirichlet
problem with zero data and a source for a coefficient field (the last discharged by
`cauchy_dirichlet_zero_source_field`; see `theorem_8_12_per_k_of_8_7_8_3`). -/
theorem theorem_8_12_per_k_conditional (h87 : theorem_8_7_statement)
    (h83 : theorem_8_3_random_statement) (hZ : cauchy_dirichlet_zero_source_field_statement)
    {Λ s : ℝ} (k : ℕ) :
    parabolicStatementI d Λ s k ∧ parabolicStatementII d Λ s k ∧
      parabolicStatementIII d Λ s k := by
  have hCA : section_8_3_caloric_approximation_statement :=
    section_8_3_caloric_approximation_of h83 interior_parabolic_meyers
      (cauchy_dirichlet_existence_of_field (cauchy_dirichlet_existence_field_of_zero_source hZ))
  have key : 2 ≤ d → 1 < Λ → 0 < s → s < d → parabolicStatementI d Λ s k ∧
      parabolicStatementII d Λ s k ∧ parabolicStatementIII d Λ s k := fun hd hΛ hs hsd =>
    theorem_8_12_per_k (fun _ _ _ _ => parabolicBase_of_theorem_8_7 h87 hd hΛ hs hsd)
      (fun _ _ _ _ => parabolicEquation350_of_caloric_approximation hCA hd hΛ hs hsd)
      (fun _ _ _ _ => parabolicEquation352_of_theorem_8_3 h83 hZ hd hΛ hs hsd)
      (fun _ hk => caloricImplication346_holds (by omega) hΛ.le hk) k
  exact ⟨fun hd hΛ hs hsd => (key hd hΛ hs hsd).1 hd hΛ hs hsd,
    fun hd hΛ hs hsd => (key hd hΛ hs hsd).2.1 hd hΛ hs hsd,
    fun hd hΛ hs hsd => (key hd hΛ hs hsd).2.2 hd hΛ hs hsd⟩

end QSH
