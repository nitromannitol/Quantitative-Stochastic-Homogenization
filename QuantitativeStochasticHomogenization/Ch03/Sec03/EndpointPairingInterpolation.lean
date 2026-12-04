import QuantitativeStochasticHomogenization.Ch03.Sec03.EndpointBallScaling
import QuantitativeStochasticHomogenization.Ch03.Sec03.EndpointTwoPairing
import QuantitativeStochasticHomogenization.Ch03.Sec04.NegativeTwoNormRestriction
import QuantitativeStochasticHomogenization.Ch01.Sec04.DivCurlBounds

/-!
# Interpolation of endpoint negative Sobolev pairings

The test function is decomposed into its smoothing and the smoothing error.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Interpolation of endpoint pairings with an explicit bound for the negative two-norm. -/
theorem negativeSobolevOneEndpointNorm_le_of_negativeSobolevTwoNorm_le
    {r ℓ H : ℝ} (hd : 0 < d) (hr : 0 < r) (hℓ : 0 < ℓ) (hℓr : ℓ ≤ r / 2)
    {f : Vec d → ℝ} (hf : IntegrableOn f (ball 0 (2 * r)) volume)
    (hH : 0 ≤ H) (hneg : negativeSobolevTwoNorm 1 (ball 0 (2 * r)) f ≤ ENNReal.ofReal H) :
    negativeSobolevOneEndpointNorm (ball 0 r) f ≤
      ENNReal.ofReal ((2 : ℝ) ^ d *
        ((Real.sqrt d * ℓ) * (PDE.eLpMeanNormOn (ball 0 (2 * r)) 1 f).toReal +
          H * ((endpointSmoothingConstant d + 1) / ℓ))) := by
  let U := ball (0 : Vec d) (2 * r)
  have hU0 : volume U ≠ 0 := (volume_ball_pos_of_pos 0 (by positivity : 0 < 2 * r)).ne'
  have hUt : volume U ≠ ⊤ := volume_ball_ne_top_of_pos 0 (by positivity : 0 < 2 * r)
  have hsmallt : volume (ball (0 : Vec d) r) ≠ ⊤ := volume_ball_ne_top_of_pos 0 hr
  have hT : 0 < (endpointSmoothingConstant d + 1) / ℓ :=
    div_pos (by have := endpointSmoothingConstant_nonneg d; linarith) hℓ
  have hfn : MemLp f 1 (volume.restrict U) := memLp_one_iff_integrable.mpr hf
  refine negativeSobolevOneEndpointNorm_le fun ψ hψ hψ1 => ?_
  let φ := QSH.kernelSmooth ℓ ψ
  let e := fun x => ψ x - φ x
  have hφ : IsSpatialTest U φ := hψ.kernelSmooth hℓ hr (by linarith)
  have hec : Continuous e := hψ.1.continuous.sub hφ.1.continuous
  have hes : HasCompactSupport e := hψ.2.1.sub hφ.2.1
  have hem : MemLp e ⊤ (volume.restrict U) := (hec.memLp_of_hasCompactSupport hes).restrict U
  have hφm : MemLp φ ⊤ (volume.restrict U) :=
    (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).restrict U
  have hie : Integrable (fun x => f x * e x) (volume.restrict U) := hfn.integrable_mul hem
  have hiφ : Integrable (fun x => f x * φ x) (volume.restrict U) := hfn.integrable_mul hφm
  have hepoint : ∀ x, |e x| ≤ Real.sqrt d * ℓ :=
    fun x => hψ.abs_sub_kernelSmooth_le hsmallt hψ1 hℓ x
  have hemean : (PDE.eLpMeanNormOn U ⊤ e).toReal ≤ Real.sqrt d * ℓ :=
    toReal_eLpMeanNormOn_top_le_of_abs_le U hec (mul_nonneg (Real.sqrt_nonneg _) hℓ.le) hepoint
  have hepair : |⨍ x in U, f x * e x| ≤
      (PDE.eLpMeanNormOn U 1 f).toReal * (Real.sqrt d * ℓ) := by
    exact (abs_setAverage_mul_le hU0 hUt hfn hem).trans
      (mul_le_mul_of_nonneg_left hemean ENNReal.toReal_nonneg)
  have hφnorm : sobolevTwoTestNorm ⊤ U φ ≤ (endpointSmoothingConstant d + 1) / ℓ := by
    refine (hψ.sobolevTwoTestNorm_kernelSmooth_le_div hd hr hℓ hℓr hψ1).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) hℓ.le
  have hφpair : |⨍ x in U, f x * φ x| ≤ H * ((endpointSmoothingConstant d + 1) / ℓ) :=
    abs_setAverage_le_mul_of_negativeSobolevTwoNorm_le hH hT hneg hφ hφnorm
  have hsplit : (⨍ x in U, f x * ψ x) =
      (⨍ x in U, f x * e x) + (⨍ x in U, f x * φ x) := by
    rw [← setAverage_fun_add hie hiφ]
    congr 1
    funext x
    dsimp [e]
    ring
  have hratio : (⨍ x in ball (0 : Vec d) r, f x * ψ x) =
      (2 : ℝ) ^ d * (⨍ x in U, f x * ψ x) := by
    have hψ' : IsSpatialTest (ball 0 ((2 * r) / 2)) ψ := by
      simpa only [mul_div_cancel_left₀ r (by norm_num : (2 : ℝ) ≠ 0)] using hψ
    simpa only [mul_div_cancel_left₀ r (by norm_num : (2 : ℝ) ≠ 0)] using
      (setAverage_half_ball_mul_test (show 0 < 2 * r by positivity) f hf.locallyIntegrableOn hψ').2
  apply ENNReal.ofReal_le_ofReal
  rw [hratio, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d), hsplit]
  have hb := (abs_add_le (⨍ x in U, f x * e x) (⨍ x in U, f x * φ x)).trans
    (add_le_add hepair hφpair)
  have hb' := mul_le_mul_of_nonneg_left hb (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) d)
  nlinarith

end QSH
