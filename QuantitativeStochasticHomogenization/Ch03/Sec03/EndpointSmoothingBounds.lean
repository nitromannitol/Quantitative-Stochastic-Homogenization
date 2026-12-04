import QuantitativeStochasticHomogenization.Ch03.Sec03.EndpointNegativeSobolev

/-!
# Bounds for smoothing endpoint tests

The mass-one nonnegative kernel preserves uniform bounds on a function and its first
coordinate derivatives.
-/

open MeasureTheory Set Filter
open scoped ENNReal Convolution

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Convolution with the normalized nonnegative kernel preserves a uniform bound. -/
theorem abs_kernelSmooth_le {ℓ M : ℝ} (hℓ : 0 < ℓ) {ψ : Vec d → ℝ}
    (hM : ∀ x, |ψ x| ≤ M) (x : Vec d) :
    |kernelSmooth ℓ ψ x| ≤ M := by
  let ρ : Vec d → ℝ := PDE.harmonicKernelScaled ℓ
  have hρc : Continuous ρ := (PDE.harmonicKernelScaled_smooth ℓ).continuous
  have hρs : HasCompactSupport ρ := PDE.harmonicKernelScaled_hasCompactSupport hℓ
  have hρ0 : ∀ y, 0 ≤ ρ y := PDE.harmonicKernelScaled_nonneg hℓ
  have hρ1 : ∫ y, ρ y = 1 := PDE.harmonicKernelScaled_integral_eq_one hℓ
  have hρi : Integrable ρ := hρc.integrable_of_hasCompactSupport hρs
  have hpt : ∀ y, ‖ρ y * ψ (x - y)‖ ≤ M * ρ y := by
    intro y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 y)]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hM (x - y)) (hρ0 y)
  calc
    |kernelSmooth ℓ ψ x| = |∫ y, ρ y * ψ (x - y)| := by rw [kernelSmooth_apply]
    _ ≤ ∫ y, M * ρ y := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (hρi.const_mul _) (Eventually.of_forall hpt)
    _ = M := by rw [integral_const_mul, hρ1, mul_one]

/-- Smoothing an endpoint unit test preserves its coordinate-gradient bound. -/
theorem IsSpatialTest.abs_coordinateDerivative_kernelSmooth_le_one {U : Set (Vec d)}
    (hUt : volume U ≠ ⊤) {ψ : Vec d → ℝ} (hψ : IsSpatialTest U ψ)
    (hψ1 : sobolevOneTestNorm ⊤ U ψ ≤ 1) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (i : Fin d) (x : Vec d) :
    |coordinateDerivative i (QSH.kernelSmooth ℓ ψ) x| ≤ 1 := by
  change |PDE.euclideanCoordDeriv i (QSH.kernelSmooth ℓ ψ) x| ≤ 1
  rw [euclideanCoordDeriv_kernelSmooth hψ.1 hψ.2.1 i]
  exact abs_kernelSmooth_le hℓ
    (fun y => hψ.abs_coordinateDerivative_le_one hUt hψ1 i y) x

end QSH
