import QuantitativeStochasticHomogenization.Ch07.Sec03.RandomFormsAllDimensions
import QuantitativeStochasticHomogenization.Ch07.Sec02.BoundaryLipschitzScaleEndpoint
import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem326UniformFinal

namespace QSH

/-- Theorem 7.16 in the random form including Λ=1, with the common boundary scale. -/
theorem theorem_7_16_random_of_one_le : theorem_7_16_random_statement_of_one_le :=
  theorem_7_16_random_of_inputs_of_one_le theorem_7_16 section_7_3_stochastic_input
    (boundaryLipschitzScale_exists_of_uniform_of_one_le theorem_3_26_uniform)

/-- Theorem 7.16 in its original random form. -/
theorem theorem_7_16_random : theorem_7_16_random_statement :=
  fun d Λ hd hΛ => theorem_7_16_random_of_one_le d Λ hd hΛ.le

end QSH
