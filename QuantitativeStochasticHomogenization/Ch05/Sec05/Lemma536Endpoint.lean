import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317Endpoint
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientUnitEllipticity
import QuantitativeStochasticHomogenization.Ch05.Sec05.Lemma536

/-!
# Lemma 5.36 at unit ellipticity

The coefficient is the identity and its coarsened part is zero. The
corrector is constant almost everywhere, so its heat average has zero
gradient. The remaining integral of the gradient of the decaying test
against a constant slope is the flux cancellation (5.133), applied to an
affine solution.
-/

open MeasureTheory Set Filter
noncomputable section
namespace QSH
variable {d : ℕ}

/-- The heat average of an almost everywhere constant corrector is constant. -/
theorem Corrector.gradient_heatAverage_eq_zero_of_unit_ellipticity (hd : 2 ≤ d)
    {P : Measure (CoefficientField d 1)} [IsProbabilityMeasure P] {e : Vec d}
    (φ : Corrector P e) (a : CoefficientField d 1) {r : ℝ} (hr : 0 < r) (x : Vec d) :
    gradient (fun x' => ∫ y, heatKernel x' r y * φ.potential a y) x = 0 := by
  obtain ⟨-, c, hc⟩ := φ.const_and_zero_at_unit_ellipticity hd a
  have h : (fun x' => ∫ y, heatKernel x' r y * φ.potential a y) = fun _ => c := by
    funext z
    rw [integral_congr_ae (hc.mono fun y hy => by rw [hy]), integral_mul_const,
      integral_heatKernel z hr, one_mul]
  rw [h]
  funext i
  simp [gradient, coordinateDerivative]

/-- The pairing in (5.130) is exactly zero at unit ellipticity. -/
theorem lemma536Pairing_eq_zero_of_unit_ellipticity (hd : 2 ≤ d)
    {P : Measure (CoefficientField d 1)} (hP : LawHypotheses P) (S : HomogenizationData P)
    (a : CoefficientField d 1) (e : Vec d) {r : ℝ} (hr : 0 < r) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {K : ℝ} (hK : DecaysAtInfinity ψ K) :
    lemma536Pairing S e r ψ a = 0 := by
  have := hP.1
  have hhom := S.homogenized_eq_one_of_unit_ellipticity
  unfold lemma536Pairing
  simp only [hhom, coarsenedCoefficient_eq_zero_of_unit_ellipticity hd hP a _ hr, add_zero,
    Matrix.one_mulVec, (S.corrector e).gradient_heatAverage_eq_zero_of_unit_ellipticity hd a hr]
  let S₀ := unitHomogenizationData P hP
  obtain ⟨b, hb⟩ := (ae_exists_harmonicA1_correctedAffine S₀).exists
  have hab : b = a := b.eq_of_unit_ellipticity a
  rw [hab] at hb
  obtain ⟨w, -, hw⟩ := hb e
  have hwg : w.grad = fun _ => e := by
    rw [hw]
    funext y
    simp [correctedAffineGrad, S₀, unitHomogenizationData, zeroCorrectorOne]
  have hflux (z : Vec d) : ∫ y, heatKernel z r y • (a y).mulVec (w.grad y) = e := by
    simp only [a.eq_one_of_unit_ellipticity, Matrix.one_mulVec, hwg,
      integral_smul_const, integral_heatKernel z hr, one_smul]
  have hF : Integrable fun x => lemma536Weight x *
      euclideanNorm (∫ y, heatKernel x r y • (a y).mulVec (w.grad y)) := by
    simp only [hflux]
    exact integrable_lemma536Weight.mul_const _
  simpa only [hflux] using
    (w.integral_dot_gradient_heat_average_flux_eq_zero (le_refl 1) hr hψ hK hF).2

/-- Lemma 5.36, including unit ellipticity. -/
theorem lemma_5_36_of_one_le {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {s : ℝ}
    (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 → ∀ r : ℝ, 1 ≤ r →
      ∀ ψ : Vec d → ℝ, ContDiff ℝ 1 ψ → (∃ K : ℝ, DecaysAtInfinity ψ K) →
        0 < ∫ x, euclideanNorm (gradient ψ x) →
        AEOsBound P (fun a => |lemma536Pairing S e r ψ a|) s
          (C * (∫ x, euclideanNorm (gradient ψ x)) *
            r ^ (-(d : ℝ) / 2 - lemma536Kappa d s)) := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1, one_pos, fun P hP S e _ r hr ψ hψ ⟨K, hK⟩ hI => ?_⟩
    have := hP.1
    have hr0 : 0 < r := by linarith
    refine aeOsBound_zero_of_forall (fun a => ?_) hs0 (by positivity)
    simp [lemma536Pairing_eq_zero_of_unit_ellipticity hd hP S a e hr0 hψ hK]
  · exact lemma_5_36 hd hΛ hs0 hs2

end QSH
