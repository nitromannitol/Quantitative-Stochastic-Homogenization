import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatFormulaLocal
import QuantitativeStochasticHomogenization.Ch04.Sec06.HeatAverageBounds
import QuantitativeStochasticHomogenization.AppD.HeatGradientKernel

/-!
# Hessian convolution of a heat average

The two derivatives can act on the outer Gaussian after splitting the heat time.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem heatDerivativeAverage_pair {t : ℝ} (ht : 0 < t)
    (i j : Fin d) (f : Vec d → ℝ) (x : Vec d) :
    heatDerivativeAverage (countIndex (![j, i] : Fin 2 → Fin d)) t f x =
      heatHessianConv t i j f x := by
  have hk : multiIndexDerivative (countIndex (![j, i] : Fin 2 → Fin d))
      (euclideanHeatKernel (d := d) t) =
      coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel t)) := by
    rw [← heatKernelDeriv_ofFn_eq]
    simp [heatKernelDeriv, List.ofFn_succ]
  unfold heatDerivativeAverage heatHessianConv
  rw [hk, heatHessian_eq ht]
  apply integral_congr_ae
  filter_upwards with y
  rw [show y - x = -(x - y) by abel]
  rw [euclideanHeatKernel_neg]
  simp only [Pi.neg_apply, neg_mul_neg, mul_comm]

private theorem heatAverage_eq_heatConv (t : ℝ) (f : Vec d → ℝ) :
    heatAverage t f = heatConv t f := by
  funext x
  unfold heatAverage heatConv
  apply integral_congr_ae
  filter_upwards with y
  rw [show y - x = -(x - y) by abel, euclideanHeatKernel_neg, mul_comm]

/-- The Hessian at the sum of the times is the outer Hessian of the inner heat average. -/
theorem heatHessianConv_add {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (i j : Fin d) {f : Vec d → ℝ} (hfm : AEStronglyMeasurable f volume)
    (hf : HasGaussianMoments f) (x : Vec d) :
    heatHessianConv (t + s) i j f x = heatHessianConv t i j (heatConv s f) x := by
  obtain ⟨B, hB⟩ := hf (s + 2 * t) (by positivity) (euclideanNorm x)
  have hint : Integrable (fun y => f y * euclideanHeatKernel (s + 2 * t) (y - x)) := by
    refine ((hB x le_rfl).1).mono'
      (hfm.mul (((continuous_euclideanHeatKernel (s + 2 * t)).comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable)) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, show y - x = -(x - y) by abel, euclideanHeatKernel_neg,
      abs_of_nonneg (euclideanHeatKernel_nonneg (by positivity) _), mul_comm]
  have h := heatDerivativeAverage_add ht hs (countIndex (![j, i] : Fin 2 → Fin d)) hfm x hint
  rwa [heatDerivativeAverage_pair (add_pos ht hs), heatDerivativeAverage_pair ht,
    heatAverage_eq_heatConv] at h

end QSH
