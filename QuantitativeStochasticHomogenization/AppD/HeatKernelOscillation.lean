import QuantitativeStochasticHomogenization.AppD.HeatKernelComparison
import QuantitativeStochasticHomogenization.AppD.HeatSemigroupDerivatives
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatGradientWindow

/-!
# Local oscillation of the heat kernel

A Gaussian bound for the spatial oscillation at distances at most the square root of time.
-/

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A dimension-dependent constant for local heat-kernel oscillations. -/
noncomputable def heatKernelOscillationConst (d : ℕ) : ℝ :=
  (d : ℝ) * ((2 : ℝ) ^ ((d : ℝ) / 2) * 2 *
    ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp ((d : ℝ) / 8)))

theorem heatKernelOscillationConst_nonneg (d : ℕ) :
    0 ≤ heatKernelOscillationConst d := by
  unfold heatKernelOscillationConst
  positivity

/-- A local bound for the operator norm of the heat-kernel derivative. -/
theorem norm_fderiv_heatKernel_le_of_dist_le_sqrt {t : ℝ} (ht : 0 < t)
    (a y z : Vec d) (hz : ‖z - a‖ ≤ Real.sqrt t) :
    ‖fderiv ℝ (euclideanHeatKernel t) (z - y)‖ ≤
      heatKernelOscillationConst d / Real.sqrt t * euclideanHeatKernel (4 * t) (a - y) := by
  classical
  have hcmp := euclideanHeatKernel_two_mul_le_four_mul ht
    (u := z - y) (v := a - y) (by simpa only [sub_sub_sub_cancel_right] using hz)
  have hc : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt t) := by positivity
  have hi (i : Fin d) : |fderiv ℝ (euclideanHeatKernel t) (z - y) (unitVector i)| ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt t) *
        (((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp ((d : ℝ) / 8)) *
          euclideanHeatKernel (4 * t) (a - y)) := by
    exact (abs_heatGrad_le ht i (z - y)).trans (mul_le_mul_of_nonneg_left hcmp hc)
  calc
    ‖fderiv ℝ (euclideanHeatKernel t) (z - y)‖ ≤
        ∑ i : Fin d, |fderiv ℝ (euclideanHeatKernel t) (z - y) (unitVector i)| :=
      norm_clm_le_sum_coordinate _
    _ ≤ ∑ _i : Fin d, ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt t) *
        (((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp ((d : ℝ) / 8)) *
          euclideanHeatKernel (4 * t) (a - y))) := Finset.sum_le_sum fun i _ => hi i
    _ = heatKernelOscillationConst d / Real.sqrt t *
        euclideanHeatKernel (4 * t) (a - y) := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      unfold heatKernelOscillationConst
      ring

/-- The heat kernel has Gaussian local oscillation at the scale `sqrt t`. -/
theorem abs_heatKernel_sub_le_of_dist_le_sqrt {t : ℝ} (ht : 0 < t)
    (a x y : Vec d) (hx : ‖x - a‖ ≤ Real.sqrt t) :
    |euclideanHeatKernel t (x - y) - euclideanHeatKernel t (a - y)| ≤
      heatKernelOscillationConst d * ‖x - a‖ / Real.sqrt t *
        euclideanHeatKernel (4 * t) (a - y) := by
  let f : Vec d → ℝ := fun z => euclideanHeatKernel t (z - y)
  have hdiff : ∀ z ∈ Metric.closedBall a (Real.sqrt t), DifferentiableAt ℝ f z := by
    intro z _
    exact ((contDiff_euclideanHeatKernel_top t).differentiable (by simp) (z - y)).comp z
      (differentiableAt_id.sub differentiableAt_const)
  have hbound : ∀ z ∈ Metric.closedBall a (Real.sqrt t), ‖fderiv ℝ f z‖ ≤
      heatKernelOscillationConst d / Real.sqrt t * euclideanHeatKernel (4 * t) (a - y) := by
    intro z hz
    have hderiv := (hasFDerivAt_comp_sub y).mpr
      (((contDiff_euclideanHeatKernel_top t).differentiable (by simp) (z - y)).hasFDerivAt)
    rw [show fderiv ℝ f z = fderiv ℝ (euclideanHeatKernel t) (z - y) from hderiv.fderiv]
    apply norm_fderiv_heatKernel_le_of_dist_le_sqrt ht
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  have ha : a ∈ Metric.closedBall a (Real.sqrt t) :=
    Metric.mem_closedBall_self (Real.sqrt_nonneg t)
  have hx' : x ∈ Metric.closedBall a (Real.sqrt t) := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
  have hmv := (convex_closedBall a (Real.sqrt t)).norm_image_sub_le_of_norm_fderiv_le
    hdiff hbound ha hx'
  rw [Real.norm_eq_abs] at hmv
  change |euclideanHeatKernel t (x - y) - euclideanHeatKernel t (a - y)| ≤ _ at hmv
  calc
    _ ≤ (heatKernelOscillationConst d / Real.sqrt t * euclideanHeatKernel (4 * t) (a - y)) *
        ‖x - a‖ := hmv
    _ = _ := by ring

end QSH
