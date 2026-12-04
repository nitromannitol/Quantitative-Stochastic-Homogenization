import QuantitativeStochasticHomogenization.Ch03.Sec03.EndpointTestNormBounds
import QuantitativeStochasticHomogenization.AppB.TheoremB9

/-!
# Endpoint interpolation estimates

Smoothing an endpoint test controls its second-order normalized norm.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Positive scalar multiplication is homogeneous for the second-order test norm. -/
theorem sobolevTwoTestNorm_const_mul {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (p : ℝ≥0∞) (U : Set (Vec d)) {c : ℝ} (hc : 0 ≤ c) :
    sobolevTwoTestNorm p U (fun x => c * ψ x) = c * sobolevTwoTestNorm p U ψ := by
  have hsecond (i j : Fin d) :
      coordinateDerivative j (fun x => c * coordinateDerivative i ψ x) =
        fun x => c * coordinateDerivative j (coordinateDerivative i ψ) x := by
    have hd : ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative i ψ) := by
      change ContDiff ℝ (⊤ : ℕ∞) (PDE.euclideanCoordDeriv i ψ)
      exact PDE.contDiff_euclideanCoordDeriv hψ i
    exact coordinateDerivative_const_mul hd c j
  simp only [sobolevTwoTestNorm, coordinateDerivative_const_mul hψ c, hsecond,
    eLpMeanNormOn_const_mul U p _ hc, ← Finset.mul_sum]
  ring

/-- The smoothed test has a normalized second-order bound with explicit volume weights. -/
theorem IsSpatialTest.sobolevTwoTestNorm_kernelSmooth_le {r ℓ : ℝ}
    (hr : 0 < r) (hℓ : 0 < ℓ) (hℓr : ℓ ≤ r / 2) {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest (ball 0 r) ψ) (hψ1 : sobolevOneTestNorm ⊤ (ball 0 r) ψ ≤ 1) :
    sobolevTwoTestNorm ⊤ (ball 0 (2 * r)) (QSH.kernelSmooth ℓ ψ) ≤
      (volume (ball (0 : Vec d) (2 * r))).toReal ^ (-(2 : ℝ) / d) *
          (volume (ball (0 : Vec d) r)).toReal ^ ((1 : ℝ) / d) +
      (volume (ball (0 : Vec d) (2 * r))).toReal ^ (-(1 : ℝ) / d) * d +
      d * (d * (PDE.harmonicKernelDerivConst d / ℓ)) := by
  have hUt : volume (ball (0 : Vec d) r) ≠ ⊤ := volume_ball_ne_top_of_pos 0 hr
  have hU0 : volume (ball (0 : Vec d) r) ≠ 0 := (volume_ball_pos_of_pos 0 hr).ne'
  have htest : IsSpatialTest (ball 0 (2 * r)) (QSH.kernelSmooth ℓ ψ) :=
    hψ.kernelSmooth hℓ hr (by linarith)
  have hv : ∀ x, |QSH.kernelSmooth ℓ ψ x| ≤
      (volume (ball (0 : Vec d) r)).toReal ^ ((1 : ℝ) / d) :=
    fun x => abs_kernelSmooth_le hℓ (hψ.abs_le_volume_rpow hU0 hUt hψ1) x
  have hg : ∀ i x, |coordinateDerivative i (QSH.kernelSmooth ℓ ψ) x| ≤ 1 :=
    fun i x => hψ.abs_coordinateDerivative_kernelSmooth_le_one hUt hψ1 hℓ i x
  have hh : ∀ i j x, |coordinateDerivative j (coordinateDerivative i (QSH.kernelSmooth ℓ ψ)) x| ≤
      PDE.harmonicKernelDerivConst d / ℓ :=
    fun i j x => hψ.abs_coordinateDerivative_coordinateDerivative_kernelSmooth_le hUt hψ1 hℓ i j x
  simpa only [mul_one] using htest.sobolevTwoTestNorm_top_le_of_abs_le
    (Real.rpow_nonneg ENNReal.toReal_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    (div_nonneg PDE.harmonicKernelDerivConst_nonneg hℓ.le) hv hg hh

end QSH
