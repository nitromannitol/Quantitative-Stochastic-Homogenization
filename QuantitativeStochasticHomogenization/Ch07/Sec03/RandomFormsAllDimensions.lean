import QuantitativeStochasticHomogenization.Ch07.Sec03.Lemma718AlphaGtOneByDimension
import QuantitativeStochasticHomogenization.Ch07.Sec02.BoundaryLipschitzScale
import QuantitativeStochasticHomogenization.Ch06.Sec04.Theorem41OscillationSqrtLogProof
import QuantitativeStochasticHomogenization.Ch06.Sec04.FluxCorrectorOscillationSharp

namespace QSH

/-- The input of Section 7.3 in every dimension `d ≥ 2`. -/
theorem section_7_3_stochastic_input : section_7_3_stochastic_input_statement := by
  intro d Λ hd hΛ
  by_cases h : d = 2
  · subst d
    exact section73StochasticInputAt_two_of theorem_4_1_oscillation_sqrtLog
      proposition_6_2_oscillation_sqrtLog hΛ
  · exact section73StochasticInputAt_of_three_le (by omega) hΛ

/-- Proposition 7.17, random form. -/
theorem proposition_7_17_random : proposition_7_17_random_statement :=
  proposition_7_17_random_of proposition_7_17 section_7_3_stochastic_input

/-- Lemma 7.18, random form for `0 < α ≤ 1`. -/
theorem lemma_7_18_random : lemma_7_18_random_statement :=
  lemma_7_18_random_of lemma_7_18 section_7_3_stochastic_input

/-- Lemma 7.18, random form for `α > 1`. -/
theorem lemma_7_18_random_gt_one : lemma_7_18_random_gt_one_statement :=
  lemma_7_18_random_gt_one_of lemma_7_18_random

end QSH
