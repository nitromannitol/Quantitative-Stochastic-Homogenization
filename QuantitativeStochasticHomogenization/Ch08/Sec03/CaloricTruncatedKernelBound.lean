import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricTimeCutoffDominatedLimit
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricBackwardKernelGradientTest
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianSmoothL2
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatGradientWindow

/-!
# Uniform bounds for the truncated backward heat kernel

A positive truncation width bounds the kernel and its spatial derivatives uniformly.
-/

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The truncated backward heat kernel is uniformly bounded at positive width. -/
theorem abs_truncatedBackwardHeatKernel_le (x y : Vec d) (τ ε s : ℝ) (hε : 0 < ε)
    (hs : s < τ) :
    |truncatedBackwardHeatKernel x τ ε (y, s)| ≤
      (4 * Real.pi * (ε / 2)) ^ (-(d : ℝ) / 2) := by
  by_cases h : τ - ε / 2 ≤ s
  · rw [truncatedBackwardHeatKernel_eq_zero x τ ε hε (y, s) h, abs_zero]
    positivity
  · have ht : ε / 2 ≤ τ - s := by linarith
    have ht0 : 0 < τ - s := by linarith
    calc
      |truncatedBackwardHeatKernel x τ ε (y, s)| ≤ |backwardHeatKernel x τ (y, s)| := by
        simpa only [truncatedBackwardHeatKernel, Real.norm_eq_abs] using
          norm_backwardKernelTimeCutoff_mul_le τ ε s (backwardHeatKernel x τ (y, s))
      _ = euclideanHeatKernel (τ - s) (y - x) := by
        rw [backwardHeatKernel, abs_of_nonneg (euclideanHeatKernel_nonneg ht0.le _)]
      _ ≤ (4 * Real.pi * (ε / 2)) ^ (-(d : ℝ) / 2) :=
        euclideanHeatKernel_le_of_le (by linarith) ht _

/-- Every spatial derivative of the truncated backward heat kernel is uniformly bounded. -/
theorem abs_parSpaceGrad_truncatedBackwardHeatKernel_le (x y : Vec d) (τ ε s : ℝ)
    (hε : 0 < ε) (hs : s < τ) (i : Fin d) :
    |PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) (y, s) i| ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt (ε / 2)) *
        (4 * Real.pi * (ε / 2)) ^ (-(d : ℝ) / 2) := by
  by_cases h : τ - ε / 2 ≤ s
  · rw [parSpaceGrad_truncatedBackwardHeatKernel x τ ε (y, s) hs i,
      backwardKernelTimeCutoff_eq_zero τ ε s hε h, zero_mul, abs_zero]
    positivity
  · have ht : ε / 2 ≤ τ - s := by linarith
    have ht0 : 0 < τ - s := by linarith
    have hsqrt : 2 / Real.sqrt (τ - s) ≤ 2 / Real.sqrt (ε / 2) :=
      div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith))
        (Real.sqrt_le_sqrt ht)
    have hk := euclideanHeatKernel_le_of_le (d := d) (by linarith : 0 < ε / 2)
      (by linarith : ε / 2 ≤ 2 * (τ - s)) (y - x)
    calc
      |PDE.parSpaceGrad (truncatedBackwardHeatKernel x τ ε) (y, s) i| ≤
          |PDE.parSpaceGrad (backwardHeatKernel x τ) (y, s) i| := by
        rw [parSpaceGrad_truncatedBackwardHeatKernel x τ ε (y, s) hs i]
        simpa only [Real.norm_eq_abs] using norm_backwardKernelTimeCutoff_mul_le τ ε s
          (PDE.parSpaceGrad (backwardHeatKernel x τ) (y, s) i)
      _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt (τ - s)) *
          euclideanHeatKernel (2 * (τ - s)) (y - x) := by
        rw [parSpaceGrad_backwardHeatKernel x y τ s hs i]
        exact abs_heatGrad_le ht0 i _
      _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt (ε / 2)) *
          (4 * Real.pi * (ε / 2)) ^ (-(d : ℝ) / 2) := by
        gcongr
        exact euclideanHeatKernel_nonneg (by positivity) _

end QSH
