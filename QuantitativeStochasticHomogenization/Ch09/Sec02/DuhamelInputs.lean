import QuantitativeStochasticHomogenization.Ch09.Sec02.DuhamelTerminal
import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationShift

/-!
# The Duhamel identity for the two-scale class: the inputs of the statement

Filled gap: the proof of the Duhamel identity for the two-scale class, named input
(`duhamelTwoScale_statement`), behind (9.74) (pp. 376–377) and (9.84), which the book states without proof.

* `corrector_ae_classPotentials`: almost surely the correctors `φ_{e_k}` satisfy `ClassPotentials`
  (weak gradients, measurability, Gaussian-weighted `L²` bounds from `corrector_ae_expWeight` and
  `corrector_ae_gaussWeight_grad`);
* `integrand_ae_eq_gradYVersion`: `∇_yP = DyG` enters the integrand of the statement only through
  its class in `z` at each time `τ > 0`, so it may be replaced by the jointly measurable version
  `gradYVersion` (`gradYVersion_data`). The joint measurability
  of the diagonal integrands is in `class_green_sub_eq_integral`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace Duhamel

open CorrectorRepresentation

variable {d : ℕ} {Λ : ℝ}

/-- **The correctors are admissible potentials**, almost surely. -/
theorem corrector_ae_classPotentials (hΛ : 1 ≤ Λ) {P : Measure (CoefficientField d Λ)}
    (φ : (k : Fin d) → Corrector P (unitVector k)) :
    ∀ᵐ a ∂P, ClassPotentials (fun k => (φ k).potential a) (fun k => (φ k).grad a) := by
  have hw : ∀ᵐ a ∂P, ∀ k, HasWeakGradient univ ((φ k).potential a) ((φ k).grad a) :=
    ae_all_iff.2 fun k => (φ k).weak_gradient
  have he : ∀ᵐ a ∂P, ∀ k, AEStronglyMeasurable ((φ k).potential a) volume ∧
      ∫⁻ y, ENNReal.ofReal (Real.exp (-euclideanNorm y) * (φ k).potential a y ^ 2) < ⊤ :=
    ae_all_iff.2 fun k => corrector_ae_expWeight hΛ (φ k)
  have hg : ∀ᵐ a ∂P, ∀ k, ∀ s : ℝ, 0 < s → Integrable (fun z => euclideanHeatKernel s z *
      euclideanSq (unitVector k + (φ k).grad a z)) :=
    ae_all_iff.2 fun k => corrector_ae_gaussWeight_grad hΛ (φ k)
  filter_upwards [hw, he, hg] with a hw he hg
  have hDm : ∀ k, AEStronglyMeasurable ((φ k).grad a) volume := fun k =>
    ((φ k).measurable_grad.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  exact
    { weak := hw
      meas := fun k => (he k).1
      measD := hDm
      gauss := fun k γ hγ => integrable_gauss_mul_sq_of_expWeight (he k).1 (he k).2 hγ
      gaussD := fun k γ hγ =>
        integrable_gauss_mul_grad_sq_of_heatWeight (unitVector k) (hDm k) (hg k) hγ }

/-- **Swapping `∇_yP` for its measurable version** in the integrand of the statement, at a time
`τ > 0`: the two integrands agree almost everywhere in `z`. -/
theorem integrand_ae_eq_gradYVersion (a : CoefficientField d Λ) {G : ℝ → Vec d → Vec d → ℝ}
    {DyG : ℝ → Vec d → Vec d → Vec d}
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x))
    (f : Vec d → ℝ) (g : Vec d → Vec d) {τ : ℝ} (hτ : 0 < τ) (x : Vec d) :
    (fun z => f z * G τ x z + dot ((a z).mulVec (g z)) (DyG τ x z)) =ᵐ[volume]
      fun z => f z * G τ x z +
        dot ((a z).mulVec (g z)) (GreenGradientVersion.gradYVersion G τ x z) := by
  filter_upwards [GreenGradientVersion.gradYVersion_ae_eq hY hτ x] with z hz
  rw [hz]

end Duhamel

end QSH
