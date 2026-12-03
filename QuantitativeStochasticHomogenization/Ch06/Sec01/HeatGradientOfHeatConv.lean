import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatGradientWindow
import QuantitativeStochasticHomogenization.Ch04.Sec06.HeatAverageBounds
import QuantitativeStochasticHomogenization.AppD.HeatGradientKernel

/-!
# Gradient convolution of a heat average

Splitting the heat time lets the gradient act on the outer Gaussian.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem heatDerivativeAverage_single (t : ℝ) (i : Fin d) (f : Vec d → ℝ)
    (x : Vec d) :
    heatDerivativeAverage (countIndex (![i] : Fin 1 → Fin d)) t f x =
      -heatGradConv t i f x := by
  have hk : multiIndexDerivative (countIndex (![i] : Fin 1 → Fin d))
      (euclideanHeatKernel (d := d) t) = coordinateDerivative i (euclideanHeatKernel t) := by
    rw [← heatKernelDeriv_ofFn_eq]
    simp [heatKernelDeriv, List.ofFn_succ]
  unfold heatDerivativeAverage
  rw [hk, heatGradConv_eq_kernel, ← integral_neg]
  simp only [heatGrad_eq]
  apply integral_congr_ae
  filter_upwards with y
  rw [show y - x = -(x - y) by abel]
  simp only [heatGradKernel, euclideanHeatKernel_neg, Pi.neg_apply, neg_neg, neg_div, neg_mul,
    mul_comm]

private theorem heatAverage_eq_heatConv (t : ℝ) (f : Vec d → ℝ) :
    heatAverage t f = heatConv t f := by
  funext x
  unfold heatAverage heatConv
  apply integral_congr_ae
  filter_upwards with y
  rw [show y - x = -(x - y) by abel, euclideanHeatKernel_neg, mul_comm]

/-- The gradient convolution at the sum of two positive times is the
outer gradient convolution of the inner heat average. -/
theorem heatGradConv_add {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (i : Fin d) {f : Vec d → ℝ} (hfm : AEStronglyMeasurable f volume)
    (hf : HasGaussianMoments f) (x : Vec d) :
    heatGradConv (t + s) i f x = heatGradConv t i (heatConv s f) x := by
  obtain ⟨B, hB⟩ := hf (s + 2 * t) (by positivity) (euclideanNorm x)
  have hint : Integrable (fun y => f y * euclideanHeatKernel (s + 2 * t) (y - x)) := by
    refine ((hB x le_rfl).1).mono'
      (hfm.mul (((continuous_euclideanHeatKernel (s + 2 * t)).comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable)) ?_
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_mul, show y - x = -(x - y) by abel, euclideanHeatKernel_neg,
      abs_of_nonneg (euclideanHeatKernel_nonneg (by positivity) _), mul_comm]
  have h := heatDerivativeAverage_add ht hs (countIndex (![i] : Fin 1 → Fin d)) hfm x hint
  rwa [heatDerivativeAverage_single, heatDerivativeAverage_single, heatAverage_eq_heatConv,
    neg_inj] at h

end QSH
