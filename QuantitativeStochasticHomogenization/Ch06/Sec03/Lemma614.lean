import QuantitativeStochasticHomogenization.AppB.BoundaryCoarea
import QuantitativeStochasticHomogenization.AppB.PropositionB15
import QuantitativeStochasticHomogenization.Ch06.Sec03.Lemma614Reduction

/-!
# Lemma 6.14 and the case of Proposition B.15 that it uses

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.3, Lemma 6.14, and Appendix B, Proposition B.15 (the `L^p(∂U)` bound of the
trace in (B.10), for `p ∈ (1, ∞)`, `α ∈ (1/p, 1]` and continuous functions).

The book's route. Step 1 slices the layer `∂U + B_r` by the level sets `{dist(·, ∂U) = t}`, which
for small `t` are Lipschitz graphs with the chart constants of `U`
(`levelSet_isLipschitzChartCover`, the cone argument), uses the coarea step as an inequality
proved chart by chart (`coarea_inequality`) and the trace bound of Proposition B.15 on each level
set with constants that depend only on the chart data (`proposition_B_15_lp_uniform`); the
composition is `lemma_6_14_step_one_continuous_of_statements`. Step 2 and the passage to every
`f ∈ W^{α,p}` through the mollification are `lemma_6_14_of_step_one`.
-/

namespace QSH

/-- **Proposition B.15**, the `L^p(∂U)` bound of the trace for a bounded Lipschitz domain, in the
case `proposition_B_15_lp_statement`. -/
theorem proposition_B_15_lp : proposition_B_15_lp_statement :=
  proposition_B_15_lp_of_uniform exists_isLipschitzChartCover proposition_B_15_lp_uniform

/-- Step 1 of the proof of Lemma 6.14, for continuous functions. -/
theorem lemma_6_14_step_one_continuous : lemma_6_14_step_one_continuous_statement :=
  lemma_6_14_step_one_continuous_of_statements levelSet_isLipschitzChartCover coarea_inequality
    proposition_B_15_lp_uniform

/-- **Lemma 6.14**, in the form `lemma_6_14_statement`. -/
theorem lemma_6_14 : lemma_6_14_statement :=
  lemma_6_14_of_step_one lemma_6_14_step_one_continuous

end QSH
