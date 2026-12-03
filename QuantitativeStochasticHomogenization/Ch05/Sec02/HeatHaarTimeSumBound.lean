import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarTimeSum

/-!
# Weighted spatial essential suprema

The sum of the spatial essential suprema is controlled by the sum of the
measurable majorants at the corresponding dyadic times.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace QSH.WhiteNoise

/-- The continuum majorant is nonnegative. -/
theorem unitCubeHeatHaarMeshMajorant_nonneg (d n : ℕ) (t : ℝ)
    (ω : DyadicHaarGlobalIndex d → ℝ) : 0 ≤ unitCubeHeatHaarMeshMajorant d n t ω := by
  unfold unitCubeHeatHaarMeshMajorant
  have hM : 0 ≤ unitCubeHeatHaarMeshMaximumReal d n t ω := ENNReal.toReal_nonneg
  have hE : 0 ≤ unitCubeHeatHaarMeshError d n t (unitCubeHeatHaarMeshWidth d n) ω := by
    rw [unitCubeHeatHaarMeshError_eq]
    unfold heatHaarMeshDimensionFactor
    positivity
  exact add_nonneg hM hE

/-- The weighted sum of essential suprema is bounded by the finite majorant sum. -/
theorem sum_eLpNormEssSup_unitCubeHeatHaarIncrement_le_timeMajorant_ae
    {d : ℕ} (hd : 0 < d) (n : ℕ) (α : ℝ) :
    ∀ᵐ ω ∂gaussSeq (DyadicHaarGlobalIndex d),
      (∑ k ∈ Finset.range (2 * n), ENNReal.ofReal (heatHaarTimeWeight α k) *
        eLpNormEssSup (fun x : Vec d => unitCubeHeatHaarIncrement d n (heatHaarTime k) x ω)
          volume) ≤ ENNReal.ofReal (unitCubeHeatHaarTimeMajorantSum d n α ω) := by
  filter_upwards [eLpNormEssSup_unitCubeHeatHaarIncrement_le_timeMajorants_ae hd n] with ω hω
  unfold unitCubeHeatHaarTimeMajorantSum
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ =>
    mul_nonneg (by unfold heatHaarTimeWeight; positivity)
      (unitCubeHeatHaarMeshMajorant_nonneg d n (heatHaarTime k) ω))]
  apply Finset.sum_le_sum
  intro k hk
  rw [ENNReal.ofReal_mul (by unfold heatHaarTimeWeight; positivity)]
  gcongr
  exact hω k hk

end QSH.WhiteNoise
