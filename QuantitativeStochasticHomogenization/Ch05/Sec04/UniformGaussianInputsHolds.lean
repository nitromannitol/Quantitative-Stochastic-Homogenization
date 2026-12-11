import QuantitativeStochasticHomogenization.Ch04.Sec03.Proposition410Base
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizedEnergyJointMeasurability
import QuantitativeStochasticHomogenization.Ch04.Sec04.CoordinateMinimizerExistence
import QuantitativeStochasticHomogenization.Ch04.Sec04.SlopeLocalization
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizationEstimateReduction
import QuantitativeStochasticHomogenization.Ch04.Sec03.HeatPathwiseBoundProof
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorMeasurability
import QuantitativeStochasticHomogenization.Ch04.Sec04.LiouvilleCorollaries
import QuantitativeStochasticHomogenization.Ch04.Sec01.UniformGaussianRate

/-!
# The Gaussian inputs of the bootstrap

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Proposition 3.21 and the heat identity (H), with constants chosen before the law.

The heat identity (H) is `exists_heatPathwiseKernel`, with a kernel of mass `(d + 1)/u`
(`uniformHeatPathwiseKernel`). With Proposition 3.21 (`uniformGaussianCorrectorRate`), the
Gaussian inputs of the bootstrap hold for every `d ≥ 2` and `Λ > 1`
(`uniformGaussianInputs_holds`).

These two theorems depend on neither Proposition 4.10 nor Proposition 4.11. They are stated here,
below both, so that the printed proofs of Lemma 4.13 and Proposition 4.10 can use them.
`FrozenFromInputs` and `FrozenFromSlope` import this file.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **The heat identity (H) with a kernel of mass `C_k/u`, `C_k = d + 1` chosen before the law.** -/
theorem uniformHeatPathwiseKernel :
    ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → ∃ Ck : ℝ,
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
        ∃ k : ℝ → ℝ → Vec d → ℝ, (∀ r, Measurable (Function.uncurry (k r))) ∧
        (∀ r u x, 0 < k r u x) ∧ (∀ r u, 1 ≤ u → Integrable (k r u) ∧ ∫ x, k r u x ≤ Ck * u⁻¹) ∧
        HeatPathwiseBound P S k :=
  fun d hd Λ hΛ => ⟨(d : ℝ) + 1, exists_heatPathwiseKernel d hd Λ hΛ⟩

/-- **The Gaussian inputs of the bootstrap** hold: Proposition 3.21 and the heat identity (H),
with constants chosen before the law. -/
theorem uniformGaussianInputs_holds (hd : 2 ≤ d) (hΛ : 1 < Λ) : UniformGaussianInputs d Λ :=
  uniformGaussianInputs_of_rate_heat hd hΛ (uniformGaussianCorrectorRate d hd Λ hΛ)
    (uniformHeatPathwiseKernel d hd Λ hΛ)

end QSH
