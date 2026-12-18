import QuantitativeStochasticHomogenization.Ch02.Sec02.PartitionMeanGradient

/-!
# The expectation of the maximizer's mean gradient

Equation (2.43) of AKM holds for every pair of vectors and every bounded
Lipschitz domain. The deterministic maximizer identity makes the mean
gradient integrable without imposing a measurable choice of maximizers.
-/

open MeasureTheory
open scoped ENNReal Matrix
noncomputable section
namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- Equation (2.43), with the integrability of each averaged gradient
component. -/
theorem integrable_and_integral_averagedDefectMaximizer_grad [NeZero d]
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P] (hΛ : 1 ≤ Λ)
    {U : Set (Vec d)} (hUL : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    (p q : Vec d) (v : CoefficientField d Λ → Vec d → ℝ)
    (g : CoefficientField d Λ → Vec d → Vec d)
    (hmax : ∀ a, IsDefectMaximizer a U p q (v a) (g a)) (i : Fin d) :
    Integrable (fun a => ⨍ x in U, g a x i) P ∧
      (∫ a, (⨍ x in U, g a x i) ∂P) = (((averagedDualMatrix P U)⁻¹).mulVec q-p) i := by
  have he : (fun a => ⨍ x in U, g a x i) = fun a => meanGradient a U p q i := by
    funext a
    exact congrFun ((hmax a).setAverage_grad_eq_of_isLipschitzDomain hUL hUb) i
  rw [he]
  refine ⟨?_,?_⟩
  · have hint := integrable_coarseDualInvMatrix_apply_of_isLipschitzDomain P hUL hUb hΛ
    unfold meanGradient
    simp only [Pi.sub_apply,Matrix.mulVec,dotProduct]
    exact (integrable_finsetSum _ fun j _ => (hint i j).mul_const _).sub (integrable_const _)
  · rw [integral_meanGradient_apply_of_isLipschitzDomain hΛ hUL hUb,
      inv_averagedDualMatrix_of_isLipschitzDomain hΛ hUL hUb]

end QSH
