import QuantitativeStochasticHomogenization.Ch03.Sec03.EndpointInterpolation
import QuantitativeStochasticHomogenization.AppB.DivergenceRepresentation

/-!
# Scaling of endpoint test bounds on balls

The volume weights in the second-order norm scale with the inverse radius.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The volume radius of a ball is proportional to its radius. -/
theorem volume_ball_toReal_rpow_one_div (hd : 0 < d) {r : ℝ} (hr : 0 < r) :
    (volume (ball (0 : Vec d) r)).toReal ^ ((1 : ℝ) / d) =
      r * (volume (ball (0 : Vec d) 1)).toReal ^ ((1 : ℝ) / d) := by
  have hvol : volume.real (ball (0 : Vec d) r) =
      r ^ d * volume.real (ball (0 : Vec d) 1) := by
    rw [ball_eq_euclideanBall 0 hr, ball_eq_euclideanBall 0 one_pos, measureReal_def,
      measureReal_def]
    exact PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos 0 hr
  rw [← measureReal_def, hvol, Real.mul_rpow (pow_nonneg hr.le _) measureReal_nonneg, one_div,
    Real.pow_rpow_inv_natCast hr.le hd.ne', measureReal_def]

/-- The dimension-dependent constant controlling the second-order norm of a smoothed test. -/
def endpointSmoothingConstant (d : ℕ) : ℝ :=
  let V := (volume (ball (0 : Vec d) 1)).toReal
  V ^ ((1 : ℝ) / d) * (V ^ (-(1 : ℝ) / d)) ^ 2 +
    d * V ^ (-(1 : ℝ) / d) + d * (d * PDE.harmonicKernelDerivConst d)

/-- The constant in the endpoint smoothing estimate is nonnegative. -/
theorem endpointSmoothingConstant_nonneg (d : ℕ) : 0 ≤ endpointSmoothingConstant d := by
  unfold endpointSmoothingConstant
  have hK : 0 ≤ PDE.harmonicKernelDerivConst d := PDE.harmonicKernelDerivConst_nonneg
  positivity

/-- An endpoint unit test smoothed at scale `ℓ` has second-order norm at most `C(d)/ℓ`. -/
theorem IsSpatialTest.sobolevTwoTestNorm_kernelSmooth_le_div {r ℓ : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hℓ : 0 < ℓ) (hℓr : ℓ ≤ r / 2)
    {ψ : Vec d → ℝ} (hψ : IsSpatialTest (ball 0 r) ψ)
    (hψ1 : sobolevOneTestNorm ⊤ (ball 0 r) ψ ≤ 1) :
    sobolevTwoTestNorm ⊤ (ball 0 (2 * r)) (QSH.kernelSmooth ℓ ψ) ≤
      endpointSmoothingConstant d / ℓ := by
  let V := (volume (ball (0 : Vec d) 1)).toReal
  let A := V ^ ((1 : ℝ) / d)
  let B := V ^ (-(1 : ℝ) / d)
  let W := (volume (ball (0 : Vec d) (2 * r))).toReal ^ (-(1 : ℝ) / d)
  have hA : 0 ≤ A := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hB : 0 ≤ B := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hW : 0 ≤ W := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hscale : W * (2 * r) = B := by
    have h := volume_ball_toReal_rpow_mul hd (0 : Vec d) (show 0 < 2 * r by positivity)
    rw [← ball_eq_euclideanBall (0 : Vec d) one_pos] at h
    exact h
  have hsmall : (volume (ball (0 : Vec d) r)).toReal ^ ((1 : ℝ) / d) = r * A :=
    volume_ball_toReal_rpow_one_div hd hr
  have hlarge : (volume (ball (0 : Vec d) (2 * r))).toReal ^ (-(2 : ℝ) / d) = W ^ 2 := by
    dsimp [W]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    congr 1
    ring
  have hWr : W * r ≤ B := by nlinarith
  have hWℓ : W * ℓ ≤ B := by
    calc
      W * ℓ ≤ W * r := mul_le_mul_of_nonneg_left (by linarith) hW
      _ ≤ B := hWr
  have hsquare : W ^ 2 * r * ℓ ≤ B ^ 2 := by
    have h := mul_le_mul hWr hWℓ (mul_nonneg hW hℓ.le) hB
    nlinarith
  have hfirst : (W ^ 2 * (r * A)) * ℓ ≤ A * B ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hsquare hA
    nlinarith
  have hsecond : (W * (d : ℝ)) * ℓ ≤ (d : ℝ) * B := by
    have h := mul_le_mul_of_nonneg_left hWℓ (Nat.cast_nonneg d)
    nlinarith
  have hthird : ((d : ℝ) * (d * (PDE.harmonicKernelDerivConst d / ℓ))) * ℓ =
      d * (d * PDE.harmonicKernelDerivConst d) := by
    field_simp
  apply (le_div_iff₀ hℓ).2
  calc
    _ ≤ ((W ^ 2 * (r * A) + W * d) +
        d * (d * (PDE.harmonicKernelDerivConst d / ℓ))) * ℓ := by
      apply mul_le_mul_of_nonneg_right _ hℓ.le
      simpa only [hsmall, hlarge] using hψ.sobolevTwoTestNorm_kernelSmooth_le hr hℓ hℓr hψ1
    _ ≤ endpointSmoothingConstant d := by
      change _ ≤ A * B ^ 2 + d * B + d * (d * PDE.harmonicKernelDerivConst d)
      nlinarith [hfirst, hsecond, hthird]

end QSH
