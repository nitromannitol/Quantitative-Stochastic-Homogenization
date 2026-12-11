import QuantitativeStochasticHomogenization.Ch04.Sec03.ExpectedAveragesFromRate
import QuantitativeStochasticHomogenization.Ch04.Sec03.LinearEstimateOptimal
import QuantitativeStochasticHomogenization.Ch04.Sec03.FluxAverageMeasurability

/-!
# (5.58) without the expectations (1) as a hypothesis

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3 and (5.58).

The flux averages and the trial values are the averages of the jointly measurable flux and energy
densities (`fluxAverage_eq_integral_fluxDensity`, `trialValue_eq_integral_densities`); they are
jointly measurable (`measurable_fluxAverage_uncurry`, `measurable_trialValue_uncurry`), and by
`expectedAveragesEstimate_of_rate` the expectations (1) follow from Proposition 3.21 and the
assumptions on the law.

The per-law forms of (5.58) that this module proved were retired with the old route of
Lemma 4.13 (DEVIATIONS RW-4.13). (5.58) and Theorem 4.6 (ii) are `J1Heat_sub_homogenizedJ1`
and `uniformExpectationJ1_holds`, with constants chosen before the law.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

open BaseExponent

variable {d : ℕ} {Λ : ℝ}

section Measurability

variable {P : Measure (CoefficientField d Λ)}

theorem fluxAverage_eq_integral_fluxDensity (S : HomogenizationData P) (a : CoefficientField d Λ)
    (y : Vec d) (ρ : ℝ) (ξ : Vec d) :
    fluxAverage S a y ρ ξ = ∫ x, heatKernel y ρ x • fluxDensity S ξ a x :=
  (integral_heatKernel_smul_fluxDensity S ξ a y ρ).symm

theorem trialValue_eq_integral_densities (S : HomogenizationData P) (a : CoefficientField d Λ)
    (y : Vec d) (r : ℝ) (p q k : Vec d) :
    trialValue S a y r p q k = ∫ x, heatKernel y r x * (-(1 / 2 : ℝ) * energyDensity S k a x -
      dot p (fluxDensity S k a x) + dot q (correctedField S a k x)) := by
  unfold trialValue j1Functional
  refine integral_congr_ae ?_
  filter_upwards [ae_fluxDensity_eq S k a, ae_energyDensity_eq S k a] with x hx1 hx2
  rw [hx1, hx2]

end Measurability
end QSH
