import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPoissonSlopes
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxPotentialIdentification
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectorTensorIdentity

/-!
# The weak Poisson equation at zero slope

A zero-slope corrector has zero gradient almost surely. Heat selection then makes its flux
corrector gradient vanish, completing the weak Poisson identity for every fixed slope.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ} {P : Measure (CoefficientField d Λ)}

private def zeroCorrector (φ : Corrector P (0 : Vec d)) : Corrector P (0 : Vec d) :=
  (Corrector.linearCombination (ι := Unit) (fun _ => φ) (fun _ => (0 : ℝ))).ofEq (by simp)

private theorem zeroCorrector_grad (φ : Corrector P (0 : Vec d))
    (a : CoefficientField d Λ) (x : Vec d) : (zeroCorrector φ).grad a x = 0 := by
  simp [zeroCorrector, Corrector.ofEq, Corrector.linearCombination]

private theorem ae_corrector_grad_zero (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (φ : Corrector P (0 : Vec d)) :
    ∀ᵐ a ∂P, ∀ᵐ x ∂(volume : Measure (Vec d)), φ.grad a x = 0 := by
  obtain ⟨κ, C, hκ, hC, hpk⟩ := exists_highContrastCorrectorPackage d hd
  obtain ⟨pk⟩ := hpk Λ hΛ.le P hP
  filter_upwards [ae_dilated_eq_highContrast hP hd hκ hC.le pk φ,
    ae_dilated_eq_highContrast hP hd hκ hC.le pk (zeroCorrector φ)] with a hφ hzero
  have hdil : dilatedGradient (φ.grad a) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [hφ.2.2, hzero.2.2] with x hx hz
    have h0 : dilatedGradient ((zeroCorrector φ).grad a) x = 0 := by
      simp only [dilatedGradient, zeroCorrector_grad]
    rw [← hz, h0] at hx
    exact hx
  have hq : Measure.QuasiMeasurePreserving (fun x : Vec d => (2 : ℝ)⁻¹ • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero two_ne_zero)
  filter_upwards [hq.ae hdil] with x hx
  simpa only [dilatedGradient, smul_inv_smul₀ (two_ne_zero' ℝ)] using hx

private theorem meanFlux_zero (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (φ : Corrector P (0 : Vec d)) : meanFlux φ = 0 := by
  have hgrad := ae_corrector_grad_zero hd hΛ hP φ
  unfold meanFlux
  calc
    (∫ a, ∫ x in unitCell d, (a x).mulVec (0 + φ.grad a x) ∂volume ∂P) =
        ∫ _a : CoefficientField d Λ, (0 : Vec d) ∂P := by
      apply integral_congr_ae
      filter_upwards [hgrad] with a ha
      have hzero : (fun x => (a x).mulVec (0 + φ.grad a x)) =ᵐ[volume] fun _ => 0 := by
        filter_upwards [ha] with x hx
        simp only [hx, add_zero, Matrix.mulVec_zero]
      rw [integral_congr_ae (ae_restrict_of_ae hzero), integral_zero]
    _ = 0 := integral_zero _ _

private theorem ae_centeredFlux_zero (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (φ : Corrector P (0 : Vec d)) :
    ∀ᵐ a ∂P, centeredFlux φ a =ᵐ[volume] fun _ => 0 := by
  have hm := meanFlux_zero hd hΛ hP φ
  filter_upwards [ae_corrector_grad_zero hd hΛ hP φ] with a ha
  filter_upwards [ha] with x hx
  simp only [centeredFlux, hx, add_zero, Matrix.mulVec_zero, hm, sub_zero]

/-- A flux corrector of a zero-slope corrector has zero gradient almost surely. -/
theorem FluxCorrector.ae_grad_zero_of_zero_slope (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hP : LawHypotheses P) {φ : Corrector P (0 : Vec d)} (S : FluxCorrector φ) :
    ∀ᵐ a ∂P, ∀ᵐ x ∂(volume : Measure (Vec d)), ∀ i j, S.grad a i j x = 0 := by
  filter_upwards [S.heat_selected, ae_centeredFlux_zero hd hΛ hP φ] with a hs hflux
  have hs0 := isHeatSelectedFluxGradient_congr_ae hflux hs
  have hz := isHeatSelectedFluxGradient_ae_unique hs0 (isHeatSelectedFluxGradient_const (0 : Vec d))
  filter_upwards [hz] with x hx
  intro i j
  funext k
  exact hx i j k

/-- A flux corrector of a zero-slope corrector satisfies the weak Poisson identity. -/
theorem FluxCorrector.ae_weakPoisson_zero (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hP : LawHypotheses P) {φ : Corrector P (0 : Vec d)} (S : FluxCorrector φ) :
    ∀ᵐ a ∂P, ∀ (i j : Fin d) (ψ : Vec d → ℝ), IsSmoothCompact ψ →
      (∫ x, dot (S.grad a i j x) (gradient ψ x)) =
        (∫ x, centeredFlux φ a x i * coordinateDerivative j ψ x) -
          ∫ x, centeredFlux φ a x j * coordinateDerivative i ψ x := by
  filter_upwards [S.ae_grad_zero_of_zero_slope hd hΛ hP, ae_centeredFlux_zero hd hΛ hP φ] with a hg hf
  intro i j ψ _
  have hleft : (∫ x, dot (S.grad a i j x) (gradient ψ x)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hg] with x hx
    simp [hx i j, dot]
  have hright (k l : Fin d) :
      (∫ x, centeredFlux φ a x k * coordinateDerivative l ψ x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hf] with x hx
    simp [hx]
  rw [hleft, hright i j, hright j i, sub_zero]

/-- The weak Poisson identity holds for every fixed slope and every flux corrector. -/
theorem FluxCorrector.ae_weakPoisson_all_slopes (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hP : LawHypotheses P) {e : Vec d} {φ : Corrector P e} (S : FluxCorrector φ) :
    ∀ᵐ a ∂P, ∀ (i j : Fin d) (ψ : Vec d → ℝ), IsSmoothCompact ψ →
      (∫ x, dot (S.grad a i j x) (gradient ψ x)) =
        (∫ x, centeredFlux φ a x i * coordinateDerivative j ψ x) -
          ∫ x, centeredFlux φ a x j * coordinateDerivative i ψ x := by
  by_cases he : e = 0
  · subst e
    exact S.ae_weakPoisson_zero hd hΛ hP
  · exact S.ae_weakPoisson_of_ne_zero hd hΛ hP he

/-- At zero slope, the rows of the given flux corrector have zero weak divergence. -/
theorem FluxCorrector.ae_hasWeakDivergence_homogenized_zero (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hP : LawHypotheses P) (H : HomogenizationData P)
    {φ : Corrector P (0 : Vec d)} (S : FluxCorrector φ) :
    ∀ᵐ a ∂P, ∀ j : Fin d, HasWeakDivergence Set.univ (fun x k => S.potential a x j k)
      (fun x => ((a x).mulVec (0 + φ.grad a x)) j -
        (H.homogenized.mulVec (0 : Vec d)) j) := by
  filter_upwards [S.weak_gradient, S.ae_grad_zero_of_zero_slope hd hΛ hP,
    ae_corrector_grad_zero hd hΛ hP φ] with a hw hg hφ
  intro j
  have h := hasWeakDivergence_of_hasWeakGradient (fun k => hw j k)
  refine h.congr_ae (Filter.Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [hg, hφ] with x hx hφx
  simp only [hx, Pi.zero_apply, Finset.sum_const_zero, hφx, add_zero,
    Matrix.mulVec_zero, sub_zero]

/-- For every fixed slope, the rows of the given flux corrector have the homogenized divergence. -/
theorem FluxCorrector.ae_hasWeakDivergence_homogenized_all_slopes
    (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P) (H : HomogenizationData P)
    {e : Vec d} {φ : Corrector P e} (S : FluxCorrector φ) :
    ∀ᵐ a ∂P, ∀ j : Fin d, HasWeakDivergence Set.univ (fun x k => S.potential a x j k)
      (fun x => ((a x).mulVec (e + φ.grad a x)) j - (H.homogenized.mulVec e) j) := by
  by_cases he : e = 0
  · subst e
    exact S.ae_hasWeakDivergence_homogenized_zero hd hΛ hP H
  · exact S.ae_hasWeakDivergence_homogenized_of_ne_zero hd hΛ hP H he

end QSH
