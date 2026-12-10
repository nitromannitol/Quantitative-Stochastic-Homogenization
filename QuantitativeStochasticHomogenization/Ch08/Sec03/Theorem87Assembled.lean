import QuantitativeStochasticHomogenization.Ch08.Sec03.Theorem87
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricScaleReduction
import QuantitativeStochasticHomogenization.Ch08.Sec03.InteriorParabolicMeyersForm
import QuantitativeStochasticHomogenization.Ch08.Sec03.CauchyDirichletExistence

/-!
# Theorem 8.7 and Remark 8.8 from Theorem 8.3

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.3, Theorem 8.7 and Remark 8.8 (AKM.txt 19589). The assembly of

* `theorem_8_7_of_caloric` (Theorem 8.7 from the caloric approximation, the route of Theorem 3.3),
* `section_8_3_caloric_approximation_of` (the caloric approximation from Theorem 8.3, the interior
  parabolic Meyers estimate and the existence for the Cauchy–Dirichlet problem),
* `interior_parabolic_meyers` (the interior parabolic Meyers estimate, the form (3.14)),
* `cauchy_dirichlet_existence` (the Cauchy–Dirichlet problem with a constant matrix).

Two inputs remain, both as hypotheses:

* `theorem_8_3_random_statement`, Theorem 8.3 in its random form, discharged by the (8.17) work;
* `exists_domain_parH1_solution_source`, the source form of the Lions existence lemma on a domain
  (named hypothesis of `cauchy_dirichlet_existence`).

The second is discharged by `exists_domain_parH1_solution_source_holds`
(`Ch08/Sec04/CauchyDirichletFieldSource.lean`), where `theorem_8_7_of_theorem_8_3_only` and
`remark_8_8_of_theorem_8_3_only` are conditional on Theorem 8.3 (random form) only.
-/

namespace QSH

/-- **Theorem 8.7 from Theorem 8.3.** Inputs remaining: Theorem 8.3 (random form) and the Lions
existence lemma with a source on a domain (`exists_domain_parH1_solution_source`, discharged by
`exists_domain_parH1_solution_source_holds`; see `theorem_8_7_of_theorem_8_3_only`). -/
theorem theorem_8_7_of_theorem_8_3 (h83 : theorem_8_3_random_statement)
    (hsrc : ∀ d : ℕ, exists_domain_parH1_solution_source d) : theorem_8_7_statement :=
  theorem_8_7_of_caloric
    (section_8_3_caloric_approximation_of h83 interior_parabolic_meyers
      (cauchy_dirichlet_existence hsrc))

/-- **Remark 8.8 from Theorem 8.3.** Inputs remaining: Theorem 8.3 (random form) and the Lions
existence lemma with a source on a domain (`exists_domain_parH1_solution_source`, discharged by
`exists_domain_parH1_solution_source_holds`; see `remark_8_8_of_theorem_8_3_only`). -/
theorem remark_8_8_of_theorem_8_3 (h83 : theorem_8_3_random_statement)
    (hsrc : ∀ d : ℕ, exists_domain_parH1_solution_source d) : remark_8_8_statement :=
  remark_8_8_of_theorem_8_7 (theorem_8_7_of_theorem_8_3 h83 hsrc)

end QSH
