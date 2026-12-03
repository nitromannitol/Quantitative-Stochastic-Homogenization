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

private theorem osBound_gaussian_average {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Vec d → Ω → ℝ} {θ s : ℝ}
    (hs : s < 1) (hXm : Measurable (Function.uncurry X)) (hX0 : ∀ x a, 0 ≤ X x a)
    (hθ : 0 < θ) (hX : ∀ x, OsBound P (X x) s θ)
    (z : Vec d) {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ᵐ a ∂P, Integrable fun x => heatKernel z ρ x * X x a) ∧
      OsBound P (fun a => ∫ x, heatKernel z ρ x * X x a) s
        ((1 + (1 - s) / (s * Real.log 2)) ^ s⁻¹ * θ) := by
  have hm : Measurable (Function.uncurry fun x a => heatKernel z ρ x * X x a) :=
    ((measurable_heatKernel z ρ).comp measurable_fst).mul hXm
  have h0 : ∀ x a, 0 ≤ heatKernel z ρ x * X x a := fun x a =>
    mul_nonneg (heatKernel_nonneg z ρ x) (hX0 x a)
  have hθm : Measurable (fun x : Vec d => heatKernel z ρ x * θ) :=
    (measurable_heatKernel z ρ).mul_const θ
  have hθi : Integrable (fun x : Vec d => heatKernel z ρ x * θ) :=
    (integrable_heatKernel z hρ).mul_const θ
  have hθint : ∫ x, heatKernel z ρ x * θ = θ := by
    rw [integral_mul_const, integral_heatKernel z hρ, one_mul]
  have hθpos : 0 < ∫ x, heatKernel z ρ x * θ := by rw [hθint]; exact hθ
  have hY : ∀ x, OsBound P (fun a => heatKernel z ρ x * X x a) s
      (heatKernel z ρ x * θ) := fun x => (hX x).const_mul (heatKernel_pos z hρ x)
  obtain ⟨hi, hb⟩ := osBound_integral_of_lt_one hs hm h0 hθm hθi hθpos hY
  exact ⟨hi, by simpa only [hθint] using hb⟩

/-- Gaussian spatial averages of the squared gradient have inverse-time scale. -/
theorem exists_fluxCorrector_gradient_gaussian_space_average (K s : ℝ)
    (hK : 1 < K) (hs : 0 < s) (hs₂ : s < 2) :
    ∃ C > 0, ∀ (P : Measure (CoefficientField 2 K)), LawHypotheses P →
      ∀ (e : Vec 2), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ)
        (i j : Fin 2) (t : ℝ), 1 ≤ t → ∀ (z : Vec 2) (ρ : ℝ), 0 < ρ →
          (∀ x, ∀ᵐ a ∂P, Integrable (fun y => heatKernel x (Real.sqrt t) y • S.grad a i j y)) ∧
          (∀ᵐ a ∂P, Integrable (fun x => heatKernel z ρ x *
            euclideanNorm (∫ y, heatKernel x (Real.sqrt t) y • S.grad a i j y) ^ (2 : ℝ))) ∧
          OsBound P (fun a => ∫ x, heatKernel z ρ x *
            euclideanNorm (∫ y, heatKernel x (Real.sqrt t) y • S.grad a i j y) ^ (2 : ℝ)) (s / 2)
            ((1 + (1 - s / 2) / (s / 2 * Real.log 2)) ^ (s / 2)⁻¹ * (C * t⁻¹)) := by
  obtain ⟨C, hC, hbound⟩ := exists_fluxCorrector_gradient_gaussian_square_time_decay K s hK hs hs₂
  refine ⟨C, hC, ?_⟩
  intro P hP e he φ S i j t ht z ρ hρ
  let : IsProbabilityMeasure P := hP.1
  let X : Vec 2 → CoefficientField 2 K → ℝ := fun x a =>
    euclideanNorm (∫ y, heatKernel x (Real.sqrt t) y • S.grad a i j y) ^ (2 : ℝ)
  have hparam : Measurable fun p : Vec 2 × CoefficientField 2 K =>
      ((p.1, Real.sqrt t), p.2) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have hXm : Measurable (Function.uncurry X) := by
    have h := (measurable_fluxCorrector_gradient_gaussian φ S i j).comp hparam
    exact h.pow_const _
  have hX0 : ∀ x a, 0 ≤ X x a := fun x a => Real.rpow_nonneg (euclideanNorm_nonneg _) _
  have hθ : 0 < C * t⁻¹ := mul_pos hC (inv_pos.mpr (by linarith))
  have hX : ∀ x, OsBound P (X x) (s / 2) (C * t⁻¹) := fun x =>
    (hbound P hP e he φ S i j x t ht).2
  have h := osBound_gaussian_average (by linarith : s / 2 < 1) hXm hX0 hθ hX z hρ
  exact ⟨fun x => (hbound P hP e he φ S i j x t ht).1, h.1, h.2⟩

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
