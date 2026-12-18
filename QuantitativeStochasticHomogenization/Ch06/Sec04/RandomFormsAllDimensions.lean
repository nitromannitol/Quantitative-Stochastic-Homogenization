import QuantitativeStochasticHomogenization.Ch06.Sec04.AlphaGtOneThreeLe
import QuantitativeStochasticHomogenization.Ch06.Sec04.Section64InputTwo
import QuantitativeStochasticHomogenization.Ch06.Sec04.Theorem41OscillationSqrtLogProof
import QuantitativeStochasticHomogenization.Ch06.Sec04.FluxCorrectorOscillationSharp

/-!
# Random forms in Sections 6.3 and 6.4 in every dimension

At dimension two, the sharp estimates (4.7) and (6.16) yield the stochastic
inputs with the printed logarithmic loss. The stationary corrector fields
already give the inputs in dimensions at least three.
-/

namespace QSH

/-- The stochastic input of Section 6.3 in every dimension `d ≥ 2`. -/
theorem section_6_3_stochastic_input : section_6_3_stochastic_input_statement := by
  intro d Λ hd hΛ
  by_cases h : d = 2
  · subst d
    exact section63StochasticInputAt_two_of theorem_4_1_oscillation_sqrtLog
      proposition_6_2_oscillation_sqrtLog hΛ
  · exact section63StochasticInputAt_of_three_le (by omega) hΛ

/-- The stochastic input of Section 6.4 in every dimension `d ≥ 2`. -/
theorem section_6_4_stochastic_input : section_6_4_stochastic_input_statement := by
  intro d Λ hd hΛ
  by_cases h : d = 2
  · subst d
    exact section64StochasticInputAt_two_of theorem_4_1_oscillation_sqrtLog
      proposition_6_2_oscillation_sqrtLog hΛ
  · exact section64StochasticInputAt_of_three_le (by omega) hΛ

/-- Theorem 6.11, random form for `0 < α ≤ 1`. -/
theorem theorem_6_11_random : theorem_6_11_random_statement :=
  theorem_6_11_random_of_stochastic_input section_6_3_stochastic_input

/-- Theorem 6.11, random form for `α > 1`. -/
theorem theorem_6_11_random_gt_one : theorem_6_11_random_gt_one_statement :=
  theorem_6_11_random_gt_one_of theorem_6_11_random

/-- Lemma 6.13, random form for `0 < α ≤ 1`. -/
theorem lemma_6_13_random : lemma_6_13_random_statement :=
  lemma_6_13_random_of_stochastic_input section_6_3_stochastic_input

/-- Lemma 6.13, random form for `α > 1`. -/
theorem lemma_6_13_random_gt_one : lemma_6_13_random_gt_one_statement :=
  lemma_6_13_random_gt_one_of lemma_6_13_random

/-- Theorem 6.15, random form. -/
theorem theorem_6_15_random : theorem_6_15_random_statement :=
  theorem_6_15_random_of_stochastic_input section_6_3_stochastic_input

/-- Theorem 6.17, random form. -/
theorem theorem_6_17_random : theorem_6_17_random_statement :=
  theorem_6_17_random_of_stochastic_input section_6_4_stochastic_input

/-- Proposition 6.18 in the random form with `dirichletLayerRate`, which
retains the logarithmic factor for the planar range `α ≤ 1/2`. -/
theorem proposition_6_18_random : proposition_6_18_random_statement :=
  proposition_6_18_random_of_stochastic_input section_6_4_stochastic_input

/-- Proposition 6.19, random form for `0 < α ≤ 1`. -/
theorem proposition_6_19_random : proposition_6_19_random_statement :=
  proposition_6_19_random_of_stochastic_input section_6_4_stochastic_input

/-- Proposition 6.19, random form for `α > 1`. -/
theorem proposition_6_19_random_gt_one : proposition_6_19_random_gt_one_statement :=
  proposition_6_19_random_gt_one_of proposition_6_19_random

end QSH
