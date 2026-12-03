import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitGradient
import QuantitativeStochasticHomogenization.Ch04.Sec06.HeatScaleSummation
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianCorrectorBounds
import QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelConvolution

/-!
# Flux-corrector gradient estimates at unit ellipticity

The selected flux-corrector gradient vanishes almost everywhere at unit ellipticity.
Consequently its normalized unit-ball norm and Gaussian convolutions vanish almost surely.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

/-- At unit ellipticity the zero random variable controls the normalized unit-ball
root mean square of every flux-corrector gradient. -/
theorem exists_fluxCorrector_gradient_unitBall_tail_of_unit_ellipticity (d : ℕ)
    (hd : 2 ≤ d) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d 1)), IsProbabilityMeasure P →
        ∃ W : CoefficientField d 1 → ℝ,
          (∀ a, 0 ≤ W a) ∧ OsBound P W (2 + δ) C ∧
          ∀ e : Vec d, euclideanNorm e = 1 → ∀ (φ : Corrector P e)
            (S : FluxCorrector φ), ∀ᵐ a ∂P, ∀ i j : Fin d,
              IntegrableOn (fun x => euclideanSq (S.grad a i j x)) (ball 0 1) ∧
                vectorRms volume (ball 0 1) (S.grad a i j) ≤ W a := by
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  intro P hP
  letI : IsProbabilityMeasure P := hP
  refine ⟨fun _ => 0, fun _ => le_rfl, osBound_zero (by norm_num) zero_lt_one, ?_⟩
  intro e _ φ S
  filter_upwards [S.ae_grad_eq_zero_of_unit_ellipticity hd] with a ha
  intro i j
  have hz : (fun x => euclideanSq (S.grad a i j x)) =ᵐ[volume.restrict (ball 0 1)]
      fun _ => (0 : ℝ) := by
    filter_upwards [ae_restrict_of_ae ha] with x hx
    simp [hx i j, euclideanSq, dot]
  refine ⟨(integrable_zero _ _ _).congr hz.symm, ?_⟩
  change vectorRms volume (ball 0 1) (S.grad a i j) ≤ 0
  rw [vectorRms, average_congr hz, average_zero, Real.sqrt_zero]

/-- At unit ellipticity the actual Gaussian pairing is spatially integrable almost surely
and obeys the Gaussian decay estimate with any positive exponent. -/
theorem exists_fluxCorrector_gradient_gaussian_decay_of_unit_ellipticity (d : ℕ)
    (hd : 2 ≤ d) (s : ℝ) (hs : 0 < s) :
    ∃ C > 0, ∀ (P : Measure (CoefficientField d 1)), IsProbabilityMeasure P →
      ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ)
        (i j : Fin d) (x : Vec d) (r : ℝ), 1 ≤ r →
          (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y • S.grad a i j y)) ∧
          OsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y • S.grad a i j y)) s
            (C * r ^ (-((d : ℝ) / 2))) := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro P hP e _ φ S i j x r hr
  letI : IsProbabilityMeasure P := hP
  have hkernel : Measurable (fun p : CoefficientField d 1 × Vec d => heatKernel x r p.2) := by
    change Measurable (fun p : CoefficientField d 1 × Vec d =>
      euclideanHeatKernel (r ^ 2) (p.2 - x))
    exact (continuous_euclideanHeatKernel _).measurable.comp (measurable_snd.sub measurable_const)
  have hnorm : Measurable (fun a =>
      euclideanNorm (∫ y, heatKernel x r y • S.grad a i j y)) :=
    continuous_euclideanNorm_vec.measurable.comp
      (((hkernel.smul (S.measurable_grad i j)).stronglyMeasurable.integral_prod_right'
        (ν := (volume : Measure (Vec d)))).measurable)
  have hzero : ∀ᵐ a ∂P,
      (fun y => heatKernel x r y • S.grad a i j y) =ᵐ[volume] fun _ => (0 : Vec d) := by
    filter_upwards [S.ae_grad_eq_zero_of_unit_ellipticity hd] with a ha
    filter_upwards [ha] with y hy
    simp only [hy i j, smul_zero]
  refine ⟨hzero.mono fun a ha => (integrable_zero _ _ _).congr ha.symm, ?_⟩
  have hscale : 0 < (1 : ℝ) * r ^ (-((d : ℝ) / 2)) := by
    exact mul_pos zero_lt_one (Real.rpow_pos_of_pos (by linarith) _)
  refine (osBound_zero hs hscale).of_le_ae hnorm ?_
  filter_upwards [hzero] with a ha
  rw [integral_congr_ae ha, integral_zero]
  simp [euclideanNorm, euclideanSq, dot]

end QSH
