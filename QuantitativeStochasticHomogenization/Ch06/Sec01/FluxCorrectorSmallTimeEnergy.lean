import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGradientGaussianSquareEnergy
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorLargeTime

/-!
# Small-time flux-corrector gradient energy

The small-time Gaussian energy is bounded by the Gaussian squared energy of the
original gradient, including at unit radius.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ} {K : ℝ} {P : Measure (CoefficientField d K)} {e : Vec d}

private theorem measurable_smallTime_integrand (φ : Corrector P e) (S : FluxCorrector φ)
    (i j : Fin d) (r : ℝ) (z : Vec d) :
    Measurable fun q : (ℝ × CoefficientField d K) × Vec d =>
      heatKernel z (Real.sqrt (r ^ 2 - q.1.1)) q.2 *
        euclideanSq (∫ y, heatKernel q.2 (Real.sqrt q.1.1) y • S.grad q.1.2 i j y) := by
  have ht : Measurable fun q : (ℝ × CoefficientField d K) × Vec d => q.1.1 :=
    measurable_fst.comp measurable_fst
  have ha : Measurable fun q : (ℝ × CoefficientField d K) × Vec d => q.1.2 :=
    measurable_snd.comp measurable_fst
  have hp : Measurable fun q : (ℝ × CoefficientField d K) × Vec d =>
      ((q.2, Real.sqrt q.1.1), q.1.2) := (measurable_snd.prodMk ht.sqrt).prodMk ha
  have hk : Measurable fun q : (ℝ × CoefficientField d K) × Vec d =>
      heatKernel z (Real.sqrt (r ^ 2 - q.1.1)) q.2 :=
    (measurable_heatKernel_center_radius (d := d)).comp
      ((measurable_const.prodMk ((measurable_const.sub ht).sqrt)).prodMk measurable_snd)
  have hg := (measurable_fluxCorrector_gradient_gaussian φ S i j).comp hp
  have hg' : Measurable fun q : (ℝ × CoefficientField d K) × Vec d =>
      euclideanSq (∫ y, heatKernel q.2 (Real.sqrt q.1.1) y • S.grad q.1.2 i j y) := by
    simpa only [euclideanSq_eq_euclideanNorm_sq, Real.rpow_two, Function.comp_apply] using
      hg.pow_const (2 : ℝ)
  exact hk.mul hg'

/-- The actual smoothed gradient has an integrable small-time energy controlled
by the Gaussian squared-gradient energy, with a uniform stochastic bound. -/
theorem exists_fluxCorrector_gradient_gaussian_small_time_energy (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∀ e : Vec d, euclideanNorm e = 1 → ∀ (φ : Corrector P e)
          (S : FluxCorrector φ) (i j : Fin d) (z : Vec d) (r : ℝ), 1 ≤ r →
            (∀ᵐ a ∂P, Integrable (fun x =>
              heatKernel z r x * euclideanSq (S.grad a i j x))) ∧
            (∀ᵐ a ∂P, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ᵐ x ∂(volume : Measure (Vec d)),
              Integrable (fun y => heatKernel x (Real.sqrt t) y • S.grad a i j y)) ∧
            (∀ᵐ a ∂P, ∀ t ∈ Ioo (0 : ℝ) 1,
              Integrable (fun x => heatKernel z (Real.sqrt (r ^ 2 - t)) x *
                euclideanSq (∫ y, heatKernel x (Real.sqrt t) y • S.grad a i j y))) ∧
            (∀ᵐ a ∂P, IntegrableOn (fun t => ∫ x,
              heatKernel z (Real.sqrt (r ^ 2 - t)) x *
                euclideanSq (∫ y, heatKernel x (Real.sqrt t) y • S.grad a i j y)) (Ioo 0 1)) ∧
            (∀ᵐ a ∂P, (∫ t in Ioo (0 : ℝ) 1, ∫ x,
              heatKernel z (Real.sqrt (r ^ 2 - t)) x *
                euclideanSq (∫ y, heatKernel x (Real.sqrt t) y • S.grad a i j y)) ≤
              ∫ x, heatKernel z r x * euclideanSq (S.grad a i j x)) ∧
            OsBound P (fun a => ∫ t in Ioo (0 : ℝ) 1, ∫ x,
              heatKernel z (Real.sqrt (r ^ 2 - t)) x *
                euclideanSq (∫ y, heatKernel x (Real.sqrt t) y • S.grad a i j y)) (1 + δ) C := by
  obtain ⟨δ, C, hδ, hC, htail⟩ :=
    exists_fluxCorrector_gradient_gaussian_square_energy_tail d hd K hK
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro P hP e he φ S i j z r hr
  let : IsProbabilityMeasure P := hP.1
  let Y : CoefficientField d K → ℝ := fun a =>
    ∫ x, heatKernel z r x * euclideanSq (S.grad a i j x)
  let X : ℝ → CoefficientField d K → ℝ := fun t a => ∫ x,
    heatKernel z (Real.sqrt (r ^ 2 - t)) x *
      euclideanSq (∫ y, heatKernel x (Real.sqrt t) y • S.grad a i j y)
  have hm : Measurable (Function.uncurry X) :=
    ((measurable_smallTime_integrand φ S i j r z).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Vec d)))).measurable
  have hs := htail P hP e he φ S i j z r hr
  have hpoint : ∀ᵐ a ∂P, ∀ t ∈ Ioo (0 : ℝ) 1,
      (∀ᵐ x ∂(volume : Measure (Vec d)),
        Integrable (fun y => heatKernel x (Real.sqrt t) y • S.grad a i j y)) ∧
      Integrable (fun x => heatKernel z (Real.sqrt (r ^ 2 - t)) x *
        euclideanSq (∫ y, heatKernel x (Real.sqrt t) y • S.grad a i j y)) ∧ X t a ≤ Y a := by
    filter_upwards [hs.1] with a ha t ht
    have htr : Real.sqrt t < r := by
      have h : Real.sqrt t < 1 := by simpa using Real.sqrt_lt_sqrt ht.1.le ht.2
      exact h.trans_le hr
    have hsemi := integral_heatKernel_mul_eq_integral_integral z (Real.sqrt_pos.mpr ht.1) htr ha.2
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.1.le
    rw [hsq] at hsemi
    have hgrad : AEMeasurable (S.grad a i j) volume :=
      ((S.measurable_grad i j).comp (measurable_const.prodMk measurable_id)).aemeasurable
    have hdom : ∀ᵐ x ∂(volume : Measure (Vec d)),
        heatKernel z (Real.sqrt (r ^ 2 - t)) x *
          euclideanSq (∫ y, heatKernel x (Real.sqrt t) y • S.grad a i j y) ≤
        heatKernel z (Real.sqrt (r ^ 2 - t)) x *
          ∫ y, heatKernel x (Real.sqrt t) y * euclideanSq (S.grad a i j y) := by
      filter_upwards [hsemi.1] with x hx
      apply mul_le_mul_of_nonneg_left _ (heatKernel_nonneg _ _ _)
      exact euclideanSq_maskIntegral_le (heatKernel_nonneg x _) (integrable_heatKernel x (Real.sqrt_pos.mpr ht.1))
        (by rw [integral_heatKernel x (Real.sqrt_pos.mpr ht.1)]) hgrad hx
    have hmeas : AEStronglyMeasurable (fun x => heatKernel z (Real.sqrt (r ^ 2 - t)) x *
        euclideanSq (∫ y, heatKernel x (Real.sqrt t) y • S.grad a i j y)) volume :=
      ((measurable_smallTime_integrand φ S i j r z).comp
        ((measurable_const.prodMk measurable_const).prodMk measurable_id)).aestronglyMeasurable
    have hi := hsemi.2.1.mono' hmeas (hdom.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg _ _ _) (euclideanSq_nonneg _))]
      exact hx)
    refine ⟨?_, hi, ?_⟩
    · filter_upwards [hsemi.1] with x hx
      exact integrable_mask_smul (heatKernel_nonneg x _)
        (integrable_heatKernel x (Real.sqrt_pos.mpr ht.1)) hgrad hx
    · simpa only [X, Y, hsemi.2.2] using integral_mono_ae hi hsemi.2.1 hdom
  have htime : ∀ᵐ a ∂P, IntegrableOn (fun t => X t a) (Ioo 0 1) ∧
      (∫ t in Ioo (0 : ℝ) 1, X t a) ≤ Y a := by
    filter_upwards [hpoint] with a ha
    have hc : IntegrableOn (fun _ : ℝ => Y a) (Ioo 0 1) :=
      integrableOn_const (by simp [Real.volume_Ioo])
    have hle : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), X t a ≤ Y a := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (ha t ht).2.2
    have hi : IntegrableOn (fun t => X t a) (Ioo 0 1) :=
      hc.mono' ((hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) (hle.mono fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x =>
          mul_nonneg (heatKernel_nonneg _ _ _) (euclideanSq_nonneg _))]
        exact ht)
    refine ⟨hi, ?_⟩
    have h := integral_mono_ae hi hc hle
    simpa only [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1),
      sub_zero, one_smul] using h
  refine ⟨hs.1.mono (fun a ha => ha.2), hpoint.mono (fun a ha t ht => (ha t ht).1),
    hpoint.mono (fun a ha t ht => (ha t ht).2.1), htime.mono (fun a ha => ha.1),
    htime.mono (fun a ha => ha.2), ?_⟩
  have hmeas : Measurable (fun a => ∫ t in Ioo (0 : ℝ) 1, X t a) :=
    ((hm.comp (measurable_snd.prodMk measurable_fst)).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioo (0 : ℝ) 1))).measurable
  exact hs.2.of_le_ae hmeas (htime.mono fun a ha => ha.2)

end QSH
