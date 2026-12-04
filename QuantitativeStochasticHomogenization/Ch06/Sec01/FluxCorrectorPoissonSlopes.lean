import QuantitativeStochasticHomogenization.Ch06.Sec01.StochasticFluxCorrectorPoisson
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorHomogenizedDivergence
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatSelectedFluxLinear
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorLinearCombination

/-!
# The weak Poisson equation for nonzero slopes

The unit-slope identity extends to any fixed nonzero slope by scaling the corrector and its
heat-selected flux corrector together.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ} {P : Measure (CoefficientField d Λ)} {e : Vec d}

private def scaledCorrector (φ : Corrector P e) (c : ℝ) : Corrector P (c • e) :=
  (Corrector.linearCombination (ι := Unit) (fun _ => φ) (fun _ => c)).ofEq (by simp)

private theorem scaledCorrector_grad (φ : Corrector P e) (c : ℝ)
    (a : CoefficientField d Λ) (x : Vec d) :
    (scaledCorrector φ c).grad a x = c • φ.grad a x := by
  simp [scaledCorrector, Corrector.ofEq, Corrector.linearCombination]

private theorem scaledCorrector_flux (φ : Corrector P e) (c : ℝ)
    (a : CoefficientField d Λ) (x : Vec d) :
    (a x).mulVec (c • e + (scaledCorrector φ c).grad a x) =
      c • (a x).mulVec (e + φ.grad a x) := by
  rw [scaledCorrector_grad, ← smul_add, Matrix.mulVec_smul]

private theorem scaledCorrector_meanFlux (φ : Corrector P e) (c : ℝ) :
    meanFlux (scaledCorrector φ c) = c • meanFlux φ := by
  unfold meanFlux
  simp_rw [scaledCorrector_flux, integral_smul]

private theorem scaledCorrector_centeredFlux (φ : Corrector P e) (c : ℝ)
    (a : CoefficientField d Λ) (x : Vec d) :
    centeredFlux (scaledCorrector φ c) a x = c • centeredFlux φ a x := by
  unfold centeredFlux
  rw [scaledCorrector_flux, scaledCorrector_meanFlux, smul_sub]

private def scaledFluxCorrector {φ : Corrector P e} (S : FluxCorrector φ) (c : ℝ) :
    FluxCorrector (scaledCorrector φ c) where
  potential a x := c • S.potential a x
  grad a i j x := c • S.grad a i j x
  measurable_potential := by
    apply measurable_borel_mat
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    have hm : @Measurable (CoefficientField d Λ × Vec d) (Mat d) _
        (borel (Mat d)) (fun p => S.potential p.1 p.2) := S.measurable_potential
    have hm' : @Measurable (CoefficientField d Λ × Vec d) (Fin d → Fin d → ℝ) _
        MeasurableSpace.pi (fun p => S.potential p.1 p.2) := by
      rw [(Pi.borelSpace (X := fun _ : Fin d => Fin d → ℝ)).measurable_eq]
      exact hm
    simpa only [Matrix.smul_apply, smul_eq_mul] using
      ((measurable_pi_iff.mp (measurable_pi_iff.mp hm' i) j)).const_mul c
  measurable_grad i j := (S.measurable_grad i j).const_smul c
  weak_gradient := by
    filter_upwards [S.weak_gradient] with a ha
    intro i j
    have h := HasWeakGradient.finsetSum (Finset.univ : Finset Unit) (fun _ => c)
      (fun (_ : Unit) _ => ha i j)
    simpa only [Finset.univ_unique, Finset.sum_singleton, Matrix.smul_apply, smul_eq_mul] using h
  locally_square_integrable := by
    filter_upwards [S.locally_square_integrable] with a ha R hR i j
    constructor
    · simpa only [Matrix.smul_apply, smul_eq_mul] using ((ha R hR i j).1.const_mul c)
    · exact (ha R hR i j).2.const_smul c
  heat_selected := by
    filter_upwards [S.heat_selected] with a ha
    have h := ha.const_mul c
    have heq : (fun x => c • centeredFlux φ a x) = centeredFlux (scaledCorrector φ c) a := by
      funext x
      exact (scaledCorrector_centeredFlux φ c a x).symm
    rw [heq] at h
    exact h


private theorem euclideanNorm_pos_of_ne_zero' {v : Vec d} (hv : v ≠ 0) :
    0 < euclideanNorm v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have h1 : 0 < v i * v i := mul_self_pos.mpr hi
  have h2 : v i * v i ≤ euclideanSq v := by
    unfold euclideanSq dot
    exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  exact Real.sqrt_pos.mpr (lt_of_lt_of_le h1 h2)

/-- Every flux corrector of a fixed nonzero slope satisfies the weak Poisson identity. -/
theorem FluxCorrector.ae_weakPoisson_of_ne_zero (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hP : LawHypotheses P) (he : e ≠ 0) {φ : Corrector P e} (S : FluxCorrector φ) :
    ∀ᵐ a ∂P, ∀ (i j : Fin d) (ψ : Vec d → ℝ), IsSmoothCompact ψ →
      (∫ x, dot (S.grad a i j x) (gradient ψ x)) =
        (∫ x, centeredFlux φ a x i * coordinateDerivative j ψ x) -
          ∫ x, centeredFlux φ a x j * coordinateDerivative i ψ x := by
  set r := euclideanNorm e with hr
  have hr0 : 0 < r := euclideanNorm_pos_of_ne_zero' he
  have hunit : euclideanNorm (r⁻¹ • e) = 1 := by
    rw [euclideanNorm_smul_of_zero_le r⁻¹ (inv_nonneg.mpr hr0.le), ← hr]
    exact inv_mul_cancel₀ hr0.ne'
  have hs := (scaledFluxCorrector S r⁻¹).ae_weakPoisson hd hΛ hP hunit
  filter_upwards [hs] with a ha
  intro i j ψ hψ
  have h := ha i j ψ hψ
  change (∫ x, dot (r⁻¹ • S.grad a i j x) (gradient ψ x)) =
    (∫ x, centeredFlux (scaledCorrector φ r⁻¹) a x i * coordinateDerivative j ψ x) -
      ∫ x, centeredFlux (scaledCorrector φ r⁻¹) a x j * coordinateDerivative i ψ x at h
  have hdot (x : Vec d) : dot (r⁻¹ • S.grad a i j x) (gradient ψ x) =
      r⁻¹ * dot (S.grad a i j x) (gradient ψ x) := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    congr 1
    funext k
    ring
  simp_rw [hdot, scaledCorrector_centeredFlux, Pi.smul_apply, smul_eq_mul,
    mul_assoc, integral_const_mul] at h
  have hc : r⁻¹ ≠ 0 := inv_ne_zero hr0.ne'
  apply (mul_left_cancel₀ hc)
  rw [mul_sub]
  exact h

/-- For a fixed nonzero slope, the divergence is centered by the given homogenized matrix. -/
theorem FluxCorrector.ae_hasWeakDivergence_homogenized_of_ne_zero
    (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P) (H : HomogenizationData P)
    (he : e ≠ 0) {φ : Corrector P e} (S : FluxCorrector φ) :
    ∀ᵐ a ∂P, ∀ j : Fin d, HasWeakDivergence Set.univ (fun x k => S.potential a x j k)
      (fun x => ((a x).mulVec (e + φ.grad a x)) j - (H.homogenized.mulVec e) j) := by
  set r := euclideanNorm e with hr
  have hr0 : 0 < r := euclideanNorm_pos_of_ne_zero' he
  have hunit : euclideanNorm (r⁻¹ • e) = 1 := by
    rw [euclideanNorm_smul_of_zero_le r⁻¹ (inv_nonneg.mpr hr0.le), ← hr]
    exact inv_mul_cancel₀ hr0.ne'
  have hs := (scaledFluxCorrector S r⁻¹).ae_hasWeakDivergence_homogenized hd hΛ hP H hunit
  filter_upwards [hs] with a ha
  intro j
  have h := hasWeakDivergence_const_smul (ha j) r
  change HasWeakDivergence Set.univ
    (fun x k => r * (r⁻¹ * S.potential a x j k))
    (fun x => r * (((a x).mulVec (r⁻¹ • e + (scaledCorrector φ r⁻¹).grad a x)) j -
      (H.homogenized.mulVec (r⁻¹ • e)) j)) at h
  simp only [scaledCorrector_flux, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    ← mul_sub, ← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul] at h
  exact h

end QSH
