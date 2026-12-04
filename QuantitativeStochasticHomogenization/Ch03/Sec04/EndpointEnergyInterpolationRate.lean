import QuantitativeStochasticHomogenization.Ch03.Sec03.EndpointInterpolationEstimate

/-!
# Endpoint energy interpolation rate

A normalized integrable bound and an order-two negative Sobolev decay bound
imply an order-one endpoint decay bound.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

/-- Interpolation with the scale selected to balance the two rates. -/
theorem negativeSobolevOneEndpointNorm_le_rate {d : ℕ} (hd : 0 < d)
    {r a M B : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) (hM : 0 ≤ M) (hB : 0 ≤ B)
    {f : Vec d → ℝ} (hf : IntegrableOn f (ball 0 (2 * r)) volume)
    (hL : PDE.eLpMeanNormOn (ball 0 (2 * r)) 1 f ≤ ENNReal.ofReal M)
    (hN : negativeSobolevTwoNorm 1 (ball 0 (2 * r)) f ≤
      ENNReal.ofReal (B * r ^ (2 - a))) :
    negativeSobolevOneEndpointNorm (ball 0 r) f ≤
      ENNReal.ofReal (endpointInterpolationConstant d * (M / 2 + 2 * B) *
        r ^ (1 - a / 2)) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  let p : ℝ := r ^ (-a / 2)
  have hp : 0 < p := Real.rpow_pos_of_pos hr0 _
  have hp1 : p ≤ 1 := by
    calc
      p ≤ r ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
      _ = 1 := Real.rpow_zero _
  let ℓ : ℝ := r / 2 * p
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hℓr : ℓ ≤ r / 2 := by dsimp [ℓ]; nlinarith
  have hK : 0 ≤ endpointInterpolationConstant d := by
    unfold endpointInterpolationConstant
    have := endpointSmoothingConstant_nonneg d
    have := Real.sqrt_nonneg (d : ℝ)
    positivity
  have hpower : r ^ (1 - a / 2) = r * p := by
    dsimp [p]
    rw [show (1 : ℝ) - a / 2 = 1 + (-a / 2) by ring, Real.rpow_add hr0,
      Real.rpow_one]
  have hpower₂ : r ^ (2 - a) = (r * p) ^ 2 := by
    rw [← hpower, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    congr 1
    norm_num
    ring
  have hcalc : ℓ * M + ℓ⁻¹ * (B * r ^ (2 - a)) =
      (M / 2 + 2 * B) * r ^ (1 - a / 2) := by
    rw [hpower, hpower₂]
    dsimp [ℓ]
    field_simp [ne_of_gt hr0, ne_of_gt hp]
  have hmain := negativeSobolevOneEndpointNorm_le_interpolation hd hr0 hℓ hℓr hf
  calc
    _ ≤ ENNReal.ofReal (endpointInterpolationConstant d) *
        (ENNReal.ofReal ℓ * ENNReal.ofReal M +
          ENNReal.ofReal ℓ⁻¹ * ENNReal.ofReal (B * r ^ (2 - a))) :=
      hmain.trans (by gcongr)
    _ = _ := by
      rw [← ENNReal.ofReal_mul hℓ.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hℓ.le),
        ← ENNReal.ofReal_add (mul_nonneg hℓ.le hM)
          (mul_nonneg (inv_nonneg.mpr hℓ.le) (mul_nonneg hB (Real.rpow_nonneg hr0.le _))),
        ← ENNReal.ofReal_mul hK, hcalc]
      congr 1
      ring

end QSH
