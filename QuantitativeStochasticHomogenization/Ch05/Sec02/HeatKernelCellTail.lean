import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatKernelCellSum
import QuantitativeStochasticHomogenization.Ch04.Sec05.GaussianMasses
import QuantitativeStochasticHomogenization.Ch04.Sec03.AveragesFromEnergy

/-!
# Spatial tails for dyadic heat kernel samples

The Gaussian mass of a finite union of cells in the unit sup-norm ball, and
hence the corresponding sum of squared heat kernel samples, decays with the
distance of the center from the ball.
-/

open MeasureTheory Set
open scoped BigOperators

noncomputable section

namespace QSH.WhiteNoise

/-- The heat mass of cells in the unit sup-norm ball has a Gaussian spatial tail. -/
theorem integral_iUnion_dyadicCell_heatKernel_le {d : ℕ} (n : ℤ)
    (S : Finset (Fin d → ℤ)) {t : ℝ} (ht : 0 < t) (y : Vec d)
    (hS : ∀ z ∈ S, ∀ x ∈ dyadicCell n z, ‖x‖ ≤ 1) :
    ∫ x in ⋃ z ∈ S, dyadicCell n z, euclideanHeatKernel (8 * t) (x - y) ∂volume ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(max (‖y‖ - 1) 0) ^ 2 / (64 * t)) := by
  have hmeas : MeasurableSet (⋃ z ∈ S, dyadicCell n z) :=
    MeasurableSet.iUnion fun z => MeasurableSet.iUnion fun _ => measurableSet_dyadicCell n z
  have hfar : ∀ x ∈ (⋃ z ∈ S, dyadicCell n z),
      max (‖y‖ - 1) 0 ≤ euclideanNorm (x - y) := by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨z, hz, hx⟩ := hx
    have hnorm : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      have h := norm_add_le (y - x) x
      rw [sub_add_cancel, norm_sub_rev] at h
      exact h
    exact max_le (by linarith [norm_le_euclideanNorm (x - y), hS z hz x hx])
      (euclideanNorm_nonneg' _)
  have h := setIntegral_heatKernel_le_of_far y (r := Real.sqrt (8 * t))
    (t := max (‖y‖ - 1) 0) (Real.sqrt_pos.2 (by positivity)) (le_max_right _ _) hmeas hfar
  simpa only [heatKernel, Real.sq_sqrt (show 0 ≤ 8 * t by positivity),
    show 8 * (8 * t) = 64 * t by ring, neg_div] using h

/-- Squared lower-corner samples inherit the Gaussian spatial tail of their cells. -/
theorem sum_volume_mul_heatKernel_sq_le_of_norm_le_one {d : ℕ} (n : ℤ)
    (S : Finset (Fin d → ℤ)) {t : ℝ} (ht : 0 < t)
    (hs : (2 : ℝ) ^ (-n) ≤ Real.sqrt t) (y : Vec d)
    (hS : ∀ z ∈ S, ∀ x ∈ dyadicCell n z, ‖x‖ ≤ 1) :
    ∑ z ∈ S, volume.real (dyadicCell n z) *
        (euclideanHeatKernel (4 * t)
          ((fun i => (2 : ℝ) ^ (-n) * (z i : ℝ)) - y)) ^ 2 ≤
      heatKernelCellSumConst d * (4 * Real.pi * (8 * t)) ^ (-(d : ℝ) / 2) *
        ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(max (‖y‖ - 1) 0) ^ 2 / (64 * t))) := by
  refine (sum_volume_mul_heatKernel_sq_le_integral_iUnion_dyadicCell n S ht hs y).trans ?_
  exact mul_le_mul_of_nonneg_left (integral_iUnion_dyadicCell_heatKernel_le n S ht y hS)
    (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _))

end QSH.WhiteNoise
