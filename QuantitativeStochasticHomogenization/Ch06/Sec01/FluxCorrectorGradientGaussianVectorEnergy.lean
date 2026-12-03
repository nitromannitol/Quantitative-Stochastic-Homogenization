import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientGaussianEnergy
import QuantitativeStochasticHomogenization.Ch04.Sec03.AveragesFromEnergy
import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage

/-!
# Gaussian averages of flux-corrector gradient vectors

The Gaussian energy estimate controls the actual Bochner integral of each
flux-corrector gradient and gives a uniform above-quadratic stochastic bound.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

/-- The Gaussian convolution of the actual flux-corrector gradient is integrable
and its Euclidean norm has a uniform above-quadratic stochastic bound. -/
theorem exists_fluxCorrector_gradient_gaussian_vector_energy_tail (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∀ e : Vec d, euclideanNorm e = 1 → ∀ (φ : Corrector P e)
          (S : FluxCorrector φ) (i j : Fin d) (y : Vec d) (r : ℝ), 1 ≤ r →
            (∀ᵐ a ∂P, Integrable (fun x => heatKernel y r x • S.grad a i j x)) ∧
            OsBound P (fun a => euclideanNorm
              (∫ x, heatKernel y r x • S.grad a i j x)) (2 + δ) C := by
  obtain ⟨δ, C, hδ, hC, htail⟩ :=
    exists_fluxCorrector_gradient_gaussian_energy_tail d hd K hK
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  refine ⟨δ, d * C, hδ, mul_pos hdpos hC, ?_⟩
  intro P hP e he φ S i j y r hr
  obtain ⟨henergy, hbound⟩ := htail P hP e he φ S i j y r hr
  have hdom (a : CoefficientField d K) (x : Vec d) :
      ‖heatKernel y r x • S.grad a i j x‖ ≤
        heatKernel y r x * euclideanNorm (S.grad a i j x) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (heatKernel_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left (norm_le_euclideanNorm _) (heatKernel_nonneg _ _ _)
  have hi : ∀ᵐ a ∂P, Integrable (fun x => heatKernel y r x • S.grad a i j x) := by
    filter_upwards [henergy] with a ha
    have hm : Measurable (S.grad a i j) :=
      (S.measurable_grad i j).comp (measurable_const.prodMk measurable_id)
    exact ha.mono' ((measurable_heatKernel_fixed y r).smul hm).aestronglyMeasurable
      (Eventually.of_forall (hdom a))
  have hm : Measurable (fun a => euclideanNorm
      (∫ x, heatKernel y r x • S.grad a i j x)) := by
    have hk : Measurable (fun p : CoefficientField d K × Vec d => heatKernel y r p.2) :=
      (measurable_heatKernel_fixed y r).comp measurable_snd
    exact continuous_euclideanNorm.measurable.comp
      (((hk.smul (S.measurable_grad i j)).stronglyMeasurable.integral_prod_right'
        (ν := (volume : Measure (Vec d)))).measurable)
  refine ⟨hi, (hbound.const_mul hdpos).of_le_ae hm ?_⟩
  filter_upwards [henergy] with a ha
  have hnorm : ‖∫ x, heatKernel y r x • S.grad a i j x‖ ≤
      ∫ x, heatKernel y r x * euclideanNorm (S.grad a i j x) :=
    norm_integral_le_of_norm_le ha (Eventually.of_forall (hdom a))
  calc
    euclideanNorm (∫ x, heatKernel y r x • S.grad a i j x) ≤
        ∑ k, |(∫ x, heatKernel y r x • S.grad a i j x) k| :=
      euclideanNorm_le_sum_abs_apply _
    _ ≤ (d : ℝ) * ‖∫ x, heatKernel y r x • S.grad a i j x‖ := by
      simpa only [← Real.norm_eq_abs, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        (Pi.sum_norm_apply_le_norm (∫ x, heatKernel y r x • S.grad a i j x))
    _ ≤ (d : ℝ) * ∫ x, heatKernel y r x * euclideanNorm (S.grad a i j x) :=
      mul_le_mul_of_nonneg_left hnorm hdpos.le

end QSH
