import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricBackwardKernel
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestDerivatives
import QuantitativeStochasticHomogenization.Ch06.Sec01.KernelConvolutionHessian

/-!
# Testing the backward heat kernel gradient

The spatial gradient of the backward heat kernel transfers to a compactly supported test function.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The spatial derivative of the backward heat kernel is the derivative of the Gaussian. -/
theorem parSpaceGrad_backwardHeatKernel (x y : Vec d) (τ s : ℝ) (hs : s < τ)
    (i : Fin d) :
    PDE.parSpaceGrad (backwardHeatKernel x τ) (y, s) i =
      coordinateDerivative i (euclideanHeatKernel (τ - s)) (y - x) := by
  have hpair : HasFDerivAt (fun v : Vec d => ((v, s) : Vec d × ℝ))
      ((ContinuousLinearMap.id ℝ (Vec d)).prod 0) y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
  have hf := (contDiffAt_backwardHeatKernel x τ (y, s) hs).differentiableAt (by simp)
  have h := (hf.hasFDerivAt.comp y hpair).fderiv
  change fderiv ℝ (backwardHeatKernel x τ ∘ fun v : Vec d => (v, s)) y = _ at h
  have he : (backwardHeatKernel x τ ∘ fun v : Vec d => (v, s)) =
      (fun v => euclideanHeatKernel (τ - s) (v - x)) := rfl
  rw [he, fderiv_comp_sub] at h
  change fderiv ℝ (backwardHeatKernel x τ) (y, s) (PDE.basisVec i, 0) = _
  unfold coordinateDerivative
  rw [h]
  simp [unitVector, PDE.basisVec]

/-- The gradient of the backward kernel times a compact test is integrable in the pole. -/
theorem integrable_parSpaceGrad_backwardHeatKernel_mul (y : Vec d) (τ s : ℝ)
    (hs : s < τ) (i : Fin d) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    Integrable (fun x => PDE.parSpaceGrad (backwardHeatKernel x τ) (y, s) i * ψ x) := by
  have hc : Continuous (fun x => coordinateDerivative i (euclideanHeatKernel (τ - s)) (y - x)) :=
    (contDiff_coordinateDerivative_top (contDiff_euclideanHeatKernel_top (τ - s)) i).continuous.comp
      (continuous_const.sub continuous_id)
  simpa only [parSpaceGrad_backwardHeatKernel _ _ _ _ hs] using
    integrable_mul_of_hasCompactSupport_right hc hψ.1.continuous hψ.2

/-- The convolution integrand against the derivative of a compact test is integrable. -/
theorem integrable_backwardHeatKernel_mul_coordinateDerivative (y : Vec d) (τ s : ℝ)
    (i : Fin d) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    Integrable (fun x => euclideanHeatKernel (τ - s) (y - x) * coordinateDerivative i ψ x) := by
  have hψi := hψ.coordinateDerivative i
  exact integrable_mul_of_hasCompactSupport_right
    ((contDiff_euclideanHeatKernel_top (τ - s)).continuous.comp
      (continuous_const.sub continuous_id)) hψi.1.continuous hψi.2

/-- Integration by parts transfers the backward kernel gradient to a compact test. -/
theorem integral_parSpaceGrad_backwardHeatKernel_mul (y : Vec d) (τ s : ℝ)
    (hs : s < τ) (i : Fin d) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    (∫ x, PDE.parSpaceGrad (backwardHeatKernel x τ) (y, s) i * ψ x) =
      heatConv (τ - s) (coordinateDerivative i ψ) y := by
  let F : Vec d → ℝ := fun x => euclideanHeatKernel (τ - s) (y - x)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    (contDiff_euclideanHeatKernel_top (τ - s)).comp (contDiff_const.sub contDiff_id)
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hψd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hψi := hψ.coordinateDerivative i
  have hder : ∀ x, fderiv ℝ F x (unitVector i) =
      -coordinateDerivative i (euclideanHeatKernel (τ - s)) (y - x) := by
    intro x
    exact congrFun (coordinateDerivative_comp_sub'
      ((contDiff_euclideanHeatKernel_top (τ - s)).differentiable (by simp)) y i) x
  have hc : Continuous (fun x => fderiv ℝ F x (unitVector i)) :=
    (contDiff_coordinateDerivative_top hF i).continuous
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := F) (g := ψ) (v := unitVector i)
    (integrable_mul_of_hasCompactSupport_right hc hψ.1.continuous hψ.2)
    (integrable_mul_of_hasCompactSupport_right hF.continuous hψi.1.continuous hψi.2)
    (integrable_mul_of_hasCompactSupport_right hF.continuous hψ.1.continuous hψ.2)
    (fun x _ => hFd x) (fun x _ => hψd x)
  simp only [hder, neg_mul, integral_neg, neg_neg] at h
  simpa only [heatConv, F, coordinateDerivative, parSpaceGrad_backwardHeatKernel _ _ _ _ hs] using h.symm

end QSH
