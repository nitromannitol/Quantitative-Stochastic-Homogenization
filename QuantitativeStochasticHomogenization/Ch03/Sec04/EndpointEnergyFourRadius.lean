import QuantitativeStochasticHomogenization.Ch03.Sec04.EndpointEnergyInterpolationRate

/-!
# Four-radius endpoint energy rate

The half-ball order-two estimate at radius `4 * r` provides the order-two
input for endpoint interpolation at radius `r`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

/-- Absorb the fixed factor from an order-two estimate at radius `4 * r`. -/
theorem negativeSobolevOneEndpointNorm_le_four_radius_rate {d : ℕ} (hd : 0 < d)
    {r a M C : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) (hM : 0 ≤ M) (hC : 0 ≤ C)
    {f : Vec d → ℝ} (hf : IntegrableOn f (ball 0 (2 * r)) volume)
    (hL : PDE.eLpMeanNormOn (ball 0 (2 * r)) 1 f ≤ ENNReal.ofReal M)
    (hN : negativeSobolevTwoNorm 1 (ball 0 ((4 * r) / 2)) f ≤
      ENNReal.ofReal (C * (4 * r) ^ (2 - a))) :
    negativeSobolevOneEndpointNorm (ball 0 r) f ≤
      ENNReal.ofReal (endpointInterpolationConstant d * (M / 2 + 32 * C) *
        r ^ (1 - a / 2)) := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hfour : (4 : ℝ) ^ (2 - a) ≤ 16 := by
    calc
      (4 : ℝ) ^ (2 - a) ≤ (4 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 16 := by norm_num
  have hpow : (4 * r) ^ (2 - a) ≤ 16 * r ^ (2 - a) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hr0]
    exact mul_le_mul_of_nonneg_right hfour (Real.rpow_nonneg hr0 _)
  have hN' : negativeSobolevTwoNorm 1 (ball 0 (2 * r)) f ≤
      ENNReal.ofReal ((16 * C) * r ^ (2 - a)) := by
    have hh : (4 * r) / 2 = 2 * r := by ring
    rw [hh] at hN
    refine hN.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_nonneg hC (sub_nonneg.mpr hpow)]
  have h := negativeSobolevOneEndpointNorm_le_rate hd hr ha hM
    (show 0 ≤ 16 * C by positivity) hf hL hN'
  simpa only [show M / 2 + 2 * (16 * C) = M / 2 + 32 * C by ring] using h

end QSH
