import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGaussianDecay
import QuantitativeStochasticHomogenization.Ch04.Sec03.AverageMeasurability

/-!
# Large-time flux-corrector gradient bounds

Squared stochastic bounds for Gaussian smoothing of the actual flux-corrector
gradient, including the inverse-time scale in two dimensions.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {K : ℝ} {P : Measure (CoefficientField d K)} {e : Vec d}

private theorem measurable_gaussian_kernel_param {Ω : Type*} [MeasurableSpace Ω] :
    Measurable fun q : ((Vec d × ℝ) × Ω) × Vec d =>
      heatKernel q.1.1.1 q.1.1.2 q.2 := by
  unfold heatKernel euclideanHeatKernel euclideanSq dot
  fun_prop

private theorem measurable_gaussian_field_param {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → Vec d → Vec d} (hF : Measurable fun p : Ω × Vec d => F p.1 p.2) :
    Measurable fun q : ((Vec d × ℝ) × Ω) × Vec d => F q.1.2 q.2 := by
  have h : Measurable fun q : ((Vec d × ℝ) × Ω) × Vec d => (q.1.2, q.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  exact hF.comp h

private theorem measurable_gaussian_vector_average {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → Vec d → Vec d} (hF : Measurable fun p : Ω × Vec d => F p.1 p.2) :
    Measurable fun p : (Vec d × ℝ) × Ω =>
      ∫ y, heatKernel p.1.1 p.1.2 y • F p.2 y := by
  have h := (measurable_gaussian_kernel_param (d := d) (Ω := Ω)).smul
    (measurable_gaussian_field_param hF)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable

/-- Gaussian averages of the flux-corrector gradient are jointly measurable. -/
theorem measurable_fluxCorrector_gradient_gaussian (φ : Corrector P e)
    (S : FluxCorrector φ) (i j : Fin d) :
    Measurable fun p : (Vec d × ℝ) × CoefficientField d K =>
      euclideanNorm (∫ y, heatKernel p.1.1 p.1.2 y • S.grad p.2 i j y) := by
  have h := measurable_gaussian_vector_average
    (F := fun a y => S.grad a i j y) (S.measurable_grad i j)
  exact continuous_euclideanNorm.measurable.comp h

/-- Squared Gaussian gradient averages have half the stochastic exponent. -/
theorem exists_fluxCorrector_gradient_gaussian_square_decay (K s : ℝ)
    (hK : 1 < K) (hs : 0 < s) (hs₂ : s < 2) :
    ∃ C > 0, ∀ (P : Measure (CoefficientField 2 K)), LawHypotheses P →
      ∀ (e : Vec 2), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ)
        (i j : Fin 2) (x : Vec 2) (r : ℝ), 1 ≤ r →
          (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y • S.grad a i j y)) ∧
          OsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y • S.grad a i j y) ^ (2 : ℝ))
            (s / 2) ((C * r ^ (-((2 : ℝ) / 2))) ^ (2 : ℝ)) := by
  obtain ⟨C, hC, hCbound⟩ := exists_fluxCorrector_gradient_gaussian_decay 2 (by omega) K s hK hs hs₂
  refine ⟨C, hC, ?_⟩
  intro P hP e he φ S i j x r hr
  exact ⟨(hCbound P hP e he φ S i j x r hr).1,
    ((hCbound P hP e he φ S i j x r hr).2).rpow
      (fun a => euclideanNorm_nonneg _) (by norm_num)⟩

/-- In two dimensions the squared smoothed gradient has inverse-time scale. -/
theorem exists_fluxCorrector_gradient_gaussian_square_time_decay (K s : ℝ)
    (hK : 1 < K) (hs : 0 < s) (hs₂ : s < 2) :
    ∃ C > 0, ∀ (P : Measure (CoefficientField 2 K)), LawHypotheses P →
      ∀ (e : Vec 2), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ)
        (i j : Fin 2) (x : Vec 2) (t : ℝ), 1 ≤ t →
          (∀ᵐ a ∂P, Integrable (fun y => heatKernel x (Real.sqrt t) y • S.grad a i j y)) ∧
          OsBound P (fun a => euclideanNorm
            (∫ y, heatKernel x (Real.sqrt t) y • S.grad a i j y) ^ (2 : ℝ))
              (s / 2) (C * t⁻¹) := by
  obtain ⟨C, hC, hbound⟩ := exists_fluxCorrector_gradient_gaussian_square_decay K s hK hs hs₂
  refine ⟨C ^ 2, sq_pos_of_pos hC, ?_⟩
  intro P hP e he φ S i j x t ht
  have ht0 : 0 ≤ t := by linarith
  have hsqrt : 1 ≤ Real.sqrt t := by
    simpa using Real.sqrt_le_sqrt ht
  have h := hbound P hP e he φ S i j x (Real.sqrt t) hsqrt
  refine ⟨h.1, ?_⟩
  convert h.2 using 1; simp only [show -((2 : ℝ) / 2) = -1 by norm_num,
    Real.rpow_neg_one, Real.rpow_two, mul_pow, inv_pow, Real.sq_sqrt ht0]

/-- The inverse-time scale is integrable on the large-time window and has logarithmic mass. -/
theorem integrableOn_inv_and_integral_Ioo_one_sq {r : ℝ} (hr : 1 ≤ r) :
    IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioo 1 (r ^ 2)) ∧
      (∫ t in Set.Ioo 1 (r ^ 2), t⁻¹) = 2 * Real.log r := by
  have hab : (1 : ℝ) ≤ r ^ 2 := by nlinarith
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc 1 (r ^ 2)) := fun t ht =>
    (continuousAt_inv₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1))).continuousWithinAt
  refine ⟨hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos (by norm_num) (by positivity)]
  simp only [div_one, Real.log_pow, Nat.cast_ofNat]

end QSH
