import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGaussianDecay
import QuantitativeStochasticHomogenization.Ch04.Sec03.AverageMeasurability

/-!
# Large-time flux-corrector gradient bounds

Gaussian smoothing of the actual flux-corrector gradient has inverse-time
squared stochastic scale and logarithmic large-time energy in two dimensions.
-/

open MeasureTheory Set Filter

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

section LargeTime

variable {K : ℝ} {P : Measure (CoefficientField 2 K)} {e : Vec 2}

private def timeRadius (r t : ℝ) : ℝ := if 0 < r ^ 2 - t then Real.sqrt (r ^ 2 - t) else 1
private theorem measurable_timeRadius (r : ℝ) : Measurable (timeRadius r) := by
  unfold timeRadius
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
    ((measurable_const.sub measurable_id).sqrt) measurable_const
private theorem measurable_time_integrand (φ : Corrector P e) (S : FluxCorrector φ)
    (i j : Fin 2) (r : ℝ) (z : Vec 2) :
    Measurable fun q : (ℝ × CoefficientField 2 K) × Vec 2 =>
      heatKernel z (timeRadius r q.1.1) q.2 *
        euclideanNorm (∫ y, heatKernel q.2 (Real.sqrt (max 1 q.1.1)) y • S.grad q.1.2 i j y) ^ (2 : ℝ) := by
  have ht : Measurable fun q : (ℝ × CoefficientField 2 K) × Vec 2 => q.1.1 :=
    measurable_fst.comp measurable_fst
  have ha : Measurable fun q : (ℝ × CoefficientField 2 K) × Vec 2 => q.1.2 :=
    measurable_snd.comp measurable_fst
  have hGparam : Measurable fun q : (ℝ × CoefficientField 2 K) × Vec 2 =>
      ((q.2, Real.sqrt (max 1 q.1.1)), q.1.2) :=
    (measurable_snd.prodMk ((measurable_const.max ht).sqrt)).prodMk ha
  have hG := (measurable_fluxCorrector_gradient_gaussian φ S i j).comp hGparam
  have hkparam : Measurable fun q : (ℝ × CoefficientField 2 K) × Vec 2 =>
      ((z, timeRadius r q.1.1), q.2) :=
    (measurable_const.prodMk ((measurable_timeRadius r).comp ht)).prodMk measurable_snd
  have hk := (measurable_heatKernel_center_radius (d := 2)).comp hkparam
  exact hk.mul (hG.pow_const (2 : ℝ))

private theorem measurable_time_average (φ : Corrector P e) (S : FluxCorrector φ)
    (i j : Fin 2) (r : ℝ) (z : Vec 2) :
    Measurable fun p : ℝ × CoefficientField 2 K =>
      ∫ x, heatKernel z (timeRadius r p.1) x *
        euclideanNorm (∫ y, heatKernel x (Real.sqrt (max 1 p.1)) y • S.grad p.2 i j y) ^ (2 : ℝ) :=
  ((measurable_time_integrand φ S i j r z).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec 2)))).measurable
private theorem time_average {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ} {s M r : ℝ}
    (hs : s < 1) (hXm : Measurable (Function.uncurry X)) (hX0 : ∀ t a, 0 ≤ X t a)
    (hM : 0 < M) (hr : 1 < r)
    (hX : ∀ t, OsBound P (X t) s (M * (max 1 t)⁻¹)) :
    (∀ᵐ a ∂P, IntegrableOn (fun t => X t a) (Ioo 1 (r ^ 2))) ∧
      OsBound P (fun a => ∫ t in Ioo 1 (r ^ 2), X t a) s
        ((1 + (1 - s) / (s * Real.log 2)) ^ s⁻¹ * (M * (2 * Real.log r))) := by
  have hmax : ∀ t : ℝ, max 1 t ≠ 0 := fun t => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hcont : Continuous fun t : ℝ => M * (max 1 t)⁻¹ :=
    continuous_const.mul ((continuous_const.max continuous_id).inv₀ hmax)
  have hθi : IntegrableOn (fun t : ℝ => M * (max 1 t)⁻¹) (Ioo 1 (r ^ 2)) :=
    hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have heq : (∫ t in Ioo 1 (r ^ 2), M * (max 1 t)⁻¹) = M * (2 * Real.log r) := by
    calc
      (∫ t in Ioo 1 (r ^ 2), M * (max 1 t)⁻¹) =
          ∫ t in Ioo 1 (r ^ 2), M * t⁻¹ := by
            apply setIntegral_congr_fun measurableSet_Ioo
            intro t ht
            dsimp only
            rw [max_eq_right ht.1.le]
      _ = M * (2 * Real.log r) := by
        rw [integral_const_mul, (integrableOn_inv_and_integral_Ioo_one_sq hr.le).2]
  have hpos : 0 < ∫ t in Ioo 1 (r ^ 2), M * (max 1 t)⁻¹ := by
    rw [heq]
    exact mul_pos hM (mul_pos (by norm_num) (Real.log_pos hr))
  obtain ⟨hi, hb⟩ := osBound_integral_of_lt_one (μ := volume.restrict (Ioo 1 (r ^ 2)))
    hs hXm hX0 hcont.measurable hθi hpos hX
  exact ⟨hi, by simpa only [heq] using hb⟩

private theorem measurable_integrable_sections {Ω : Type*} [MeasurableSpace Ω]
    {f : (ℝ × Ω) × Vec 2 → ℝ} (hf : Measurable f) :
    MeasurableSet {p : ℝ × Ω | Integrable (fun x => f (p, x))} :=
  measurableSet_integrable hf.stronglyMeasurable

private theorem ae_swap_sections {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {p : α → β → Prop}
    (hm : MeasurableSet {q : α × β | p q.1 q.2}) (hi : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, p x y) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p x y := (Measure.ae_ae_comm hm).mp hi

private theorem measurable_convolution_sections {Ω : Type*} [MeasurableSpace Ω]
    {f : ((ℝ × Vec 2) × Ω) × Vec 2 → Vec 2} (hf : Measurable f) :
    MeasurableSet {p : (ℝ × Vec 2) × Ω | Integrable (fun x => f (p, x))} :=
  measurableSet_integrable hf.stronglyMeasurable

private theorem ae_integrable_triple {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {μ : Measure ℝ} [SFinite μ] {f : ((ℝ × Vec 2) × Ω) × Vec 2 → Vec 2}
    (hm : MeasurableSet {p : (ℝ × Vec 2) × Ω | Integrable (fun x => f (p, x))})
    (hi : ∀ tx, ∀ᵐ a ∂P, Integrable (fun y => f ((tx, a), y))) :
    ∀ᵐ a ∂P, ∀ᵐ t ∂μ, ∀ᵐ x ∂(volume : Measure (Vec 2)), Integrable (fun y => f (((t, x), a), y)) := by
  have h : ∀ᵐ a ∂P, ∀ᵐ tx ∂(μ.prod (volume : Measure (Vec 2))),
      Integrable (fun y => f ((tx, a), y)) := ae_swap_sections hm (Eventually.of_forall hi)
  filter_upwards [h] with a ha
  exact Measure.ae_ae_of_ae_prod ha


private theorem measurable_time_convolution (φ : Corrector P e) (S : FluxCorrector φ)
    (i j : Fin 2) : Measurable fun q : ((ℝ × Vec 2) × CoefficientField 2 K) × Vec 2 =>
      heatKernel q.1.1.2 (Real.sqrt (max 1 q.1.1.1)) q.2 • S.grad q.1.2 i j q.2 := by
  have ht : Measurable fun q : ((ℝ × Vec 2) × CoefficientField 2 K) × Vec 2 => q.1.1.1 :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hx : Measurable fun q : ((ℝ × Vec 2) × CoefficientField 2 K) × Vec 2 => q.1.1.2 :=
    measurable_snd.comp (measurable_fst.comp measurable_fst)
  have ha : Measurable fun q : ((ℝ × Vec 2) × CoefficientField 2 K) × Vec 2 => q.1.2 :=
    measurable_snd.comp measurable_fst
  have hparam : Measurable fun q : ((ℝ × Vec 2) × CoefficientField 2 K) × Vec 2 =>
      ((q.1.1.2, Real.sqrt (max 1 q.1.1.1)), q.2) :=
    (hx.prodMk ((measurable_const.max ht).sqrt)).prodMk measurable_snd
  have hk := (measurable_heatKernel_center_radius (d := 2)).comp hparam
  have hg := (S.measurable_grad i j).comp (ha.prodMk measurable_snd)
  exact hk.smul hg


/-- The large-time Gaussian energy of the smoothed flux-corrector gradient has logarithmic scale. -/
theorem exists_fluxCorrector_gradient_gaussian_large_time_bound (K s : ℝ) (hK : 1 < K) (hs : 0 < s) (hs₂ : s < 2) :
    ∃ C > 0, ∀ (P : Measure (CoefficientField 2 K)), LawHypotheses P →
      ∀ (e : Vec 2), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ)
        (i j : Fin 2) (z : Vec 2) (r : ℝ), 1 < r →
          (∀ t ∈ Ioo 1 (r ^ 2), ∀ x, ∀ᵐ a ∂P,
            Integrable (fun y => heatKernel x (Real.sqrt t) y • S.grad a i j y)) ∧
          (∀ᵐ a ∂P, ∀ᵐ t ∂(volume.restrict (Ioo 1 (r ^ 2))),
            ∀ᵐ x ∂(volume : Measure (Vec 2)),
              Integrable (fun y => heatKernel x (Real.sqrt t) y • S.grad a i j y)) ∧
          (∀ᵐ a ∂P, ∀ᵐ t ∂(volume.restrict (Ioo 1 (r ^ 2))),
            Integrable (fun x => heatKernel z (Real.sqrt (r ^ 2 - t)) x *
              euclideanNorm (∫ y, heatKernel x (Real.sqrt t) y • S.grad a i j y) ^ (2 : ℝ))) ∧
          (∀ᵐ a ∂P, IntegrableOn (fun t => ∫ x, heatKernel z (Real.sqrt (r ^ 2 - t)) x *
            euclideanNorm (∫ y, heatKernel x (Real.sqrt t) y • S.grad a i j y) ^ (2 : ℝ))
            (Ioo 1 (r ^ 2))) ∧
          OsBound P (fun a => ∫ t in Ioo 1 (r ^ 2), ∫ x,
            heatKernel z (Real.sqrt (r ^ 2 - t)) x *
            euclideanNorm (∫ y, heatKernel x (Real.sqrt t) y • S.grad a i j y) ^ (2 : ℝ))
              (s / 2) (C * Real.log r) := by
  obtain ⟨C, hC, hspace⟩ := exists_fluxCorrector_gradient_gaussian_space_average K s hK hs hs₂
  let A : ℝ := (1 + (1 - s / 2) / (s / 2 * Real.log 2)) ^ (s / 2)⁻¹
  have hA : 0 < A := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hq : 0 < 1 - s / 2 := by linarith
    have hq' : 0 < s / 2 := by linarith
    exact Real.rpow_pos_of_pos (by positivity) _
  refine ⟨2 * A * A * C, by positivity, ?_⟩
  intro P hP e he φ S i j z r hr
  let : IsProbabilityMeasure P := hP.1
  let X : ℝ → CoefficientField 2 K → ℝ := fun t a =>
    ∫ x, heatKernel z (timeRadius r t) x *
      euclideanNorm (∫ y, heatKernel x (Real.sqrt (max 1 t)) y • S.grad a i j y) ^ (2 : ℝ)
  have hXm : Measurable (Function.uncurry X) := measurable_time_average φ S i j r z
  have hX0 : ∀ t a, 0 ≤ X t a := fun t a => integral_nonneg fun x =>
    mul_nonneg (heatKernel_nonneg z (timeRadius r t) x) (Real.rpow_nonneg (euclideanNorm_nonneg _) _)
  have hradius (t : ℝ) : 0 < timeRadius r t := by
    unfold timeRadius
    split_ifs with h
    · exact Real.sqrt_pos.2 h
    · norm_num
  have hX : ∀ t, OsBound P (X t) (s / 2) ((A * C) * (max 1 t)⁻¹) := by
    intro t
    have hb := (hspace P hP e he φ S i j (max 1 t) (le_max_left _ _) z (timeRadius r t) (hradius t)).2.2
    simpa only [X, A, mul_assoc] using hb
  have hh := time_average (by linarith : s / 2 < 1) hXm hX0 (mul_pos hA hC) hr hX
  have hXe (a : CoefficientField 2 K) : ∀ t ∈ Ioo 1 (r ^ 2), X t a =
      ∫ x, heatKernel z (Real.sqrt (r ^ 2 - t)) x *
        euclideanNorm (∫ y, heatKernel x (Real.sqrt t) y • S.grad a i j y) ^ (2 : ℝ) := by
    intro t ht
    simp only [X, timeRadius, sub_pos.mpr ht.2, ↓reduceIte, max_eq_right ht.1.le]
  have hInt (a : CoefficientField 2 K) : (∫ t in Ioo 1 (r ^ 2), X t a) =
      ∫ t in Ioo 1 (r ^ 2), ∫ x, heatKernel z (Real.sqrt (r ^ 2 - t)) x *
        euclideanNorm (∫ y, heatKernel x (Real.sqrt t) y • S.grad a i j y) ^ (2 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioo (hXe a)
  have hsections : ∀ t, ∀ᵐ a ∂P, Integrable (fun x =>
      heatKernel z (timeRadius r t) x *
        euclideanNorm (∫ y, heatKernel x (Real.sqrt (max 1 t)) y • S.grad a i j y) ^ (2 : ℝ)) :=
    fun t => (hspace P hP e he φ S i j (max 1 t) (le_max_left _ _) z (timeRadius r t) (hradius t)).2.1
  have hsections_ae : ∀ᵐ a ∂P, ∀ᵐ t ∂(volume.restrict (Ioo 1 (r ^ 2))), Integrable (fun x =>
      heatKernel z (timeRadius r t) x *
        euclideanNorm (∫ y, heatKernel x (Real.sqrt (max 1 t)) y • S.grad a i j y) ^ (2 : ℝ)) :=
    ae_swap_sections (measurable_integrable_sections (measurable_time_integrand φ S i j r z))
      (Eventually.of_forall hsections)
  have hconvolution : ∀ tx : ℝ × Vec 2, ∀ᵐ a ∂P,
      Integrable (fun y => heatKernel tx.2 (Real.sqrt (max 1 tx.1)) y • S.grad a i j y) :=
    fun tx => (hspace P hP e he φ S i j (max 1 tx.1) (le_max_left _ _) z 1 zero_lt_one).1 tx.2
  have hconvolution_ae := ae_integrable_triple (μ := volume.restrict (Ioo 1 (r ^ 2)))
    (measurable_convolution_sections (measurable_time_convolution φ S i j)) hconvolution
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    exact (hspace P hP e he φ S i j t ht.1.le z (Real.sqrt (r ^ 2 - t))
      (Real.sqrt_pos.2 (sub_pos.mpr ht.2))).1 x
  · filter_upwards [hconvolution_ae] with a ha
    filter_upwards [ha, ae_restrict_mem measurableSet_Ioo] with t ht htmem
    filter_upwards [ht] with x hx
    simpa only [max_eq_right htmem.1.le] using hx
  · filter_upwards [hsections_ae] with a ha
    filter_upwards [ha, ae_restrict_mem measurableSet_Ioo] with t ht htmem
    simpa only [timeRadius, sub_pos.mpr htmem.2, ↓reduceIte, max_eq_right htmem.1.le] using ht
  · filter_upwards [hh.1] with a ha
    exact ha.congr_fun (hXe a) measurableSet_Ioo
  · have h := hh.2
    simp_rw [hInt] at h
    convert h using 1; simp only [A]; ring


end LargeTime

end QSH
