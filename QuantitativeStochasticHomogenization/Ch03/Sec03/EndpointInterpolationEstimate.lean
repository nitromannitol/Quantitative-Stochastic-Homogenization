import QuantitativeStochasticHomogenization.Ch03.Sec03.EndpointPairingInterpolation
import QuantitativeStochasticHomogenization.Ch03.Sec04.NegativeTwoNormEnergyError

/-!
# Endpoint negative Sobolev interpolation

The order-one endpoint norm interpolates between the normalized integrable norm and
the order-two negative norm.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The dimension-dependent constant in the endpoint interpolation estimate. -/
def endpointInterpolationConstant (d : ℕ) : ℝ :=
  (2 : ℝ) ^ d * (Real.sqrt d + endpointSmoothingConstant d + 1)

/-- Endpoint negative Sobolev interpolation on concentric balls. -/
theorem negativeSobolevOneEndpointNorm_le_interpolation {r ℓ : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hℓ : 0 < ℓ) (hℓr : ℓ ≤ r / 2)
    {f : Vec d → ℝ} (hf : IntegrableOn f (ball 0 (2 * r)) volume) :
    negativeSobolevOneEndpointNorm (ball 0 r) f ≤
      ENNReal.ofReal (endpointInterpolationConstant d) *
        (ENNReal.ofReal ℓ * PDE.eLpMeanNormOn (ball 0 (2 * r)) 1 f +
          ENNReal.ofReal ℓ⁻¹ * negativeSobolevTwoNorm 1 (ball 0 (2 * r)) f) := by
  let U := ball (0 : Vec d) (2 * r)
  let L := PDE.eLpMeanNormOn U 1 f
  let N := negativeSobolevTwoNorm 1 U f
  let K := Real.sqrt d + endpointSmoothingConstant d + 1
  have hU0 : volume U ≠ 0 := (volume_ball_pos_of_pos 0 (by positivity : 0 < 2 * r)).ne'
  have hUt : volume U ≠ ⊤ := volume_ball_ne_top_of_pos 0 (by positivity : 0 < 2 * r)
  have hL : L ≠ ⊤ := eLpMeanNormOn_ne_top_of_memLp hU0 hUt (memLp_one_iff_integrable.mpr hf)
  have hN : N ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL)
    (negativeSobolevTwoNorm_one_le hU0 hUt hf)
  have hmain := negativeSobolevOneEndpointNorm_le_of_negativeSobolevTwoNorm_le
    hd hr hℓ hℓr hf ENNReal.toReal_nonneg (le_of_eq (ENNReal.ofReal_toReal hN).symm)
  have hK : 0 ≤ K := by
    dsimp [K]
    have := endpointSmoothingConstant_nonneg d
    have := Real.sqrt_nonneg (d : ℝ)
    linarith
  have hfirst : Real.sqrt d * (ℓ * L.toReal) ≤ K * (ℓ * L.toReal) :=
    mul_le_mul_of_nonneg_right (by dsimp [K]; have := endpointSmoothingConstant_nonneg d; linarith)
      (mul_nonneg hℓ.le ENNReal.toReal_nonneg)
  have hsecond : (endpointSmoothingConstant d + 1) * (ℓ⁻¹ * N.toReal) ≤
      K * (ℓ⁻¹ * N.toReal) :=
    mul_le_mul_of_nonneg_right (by dsimp [K]; have := Real.sqrt_nonneg (d : ℝ); linarith)
      (mul_nonneg (inv_nonneg.mpr hℓ.le) ENNReal.toReal_nonneg)
  have hreal : (2 : ℝ) ^ d *
      ((Real.sqrt d * ℓ) * L.toReal + N.toReal * ((endpointSmoothingConstant d + 1) / ℓ)) ≤
      endpointInterpolationConstant d * (ℓ * L.toReal + ℓ⁻¹ * N.toReal) := by
    unfold endpointInterpolationConstant
    change _ ≤ ((2 : ℝ) ^ d * K) * _
    have h := mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d)
    rw [div_eq_mul_inv] at *
    nlinarith
  have hconstant : 0 ≤ endpointInterpolationConstant d := by
    change 0 ≤ (2 : ℝ) ^ d * K
    exact mul_nonneg (pow_nonneg (by norm_num) d) hK
  refine hmain.trans ((ENNReal.ofReal_le_ofReal hreal).trans ?_)
  rw [ENNReal.ofReal_mul hconstant,
    ENNReal.ofReal_add (mul_nonneg hℓ.le ENNReal.toReal_nonneg)
      (mul_nonneg (inv_nonneg.mpr hℓ.le) ENNReal.toReal_nonneg),
    ENNReal.ofReal_mul hℓ.le, ENNReal.ofReal_mul (inv_nonneg.mpr hℓ.le),
    ENNReal.ofReal_toReal hL, ENNReal.ofReal_toReal hN]

end QSH
