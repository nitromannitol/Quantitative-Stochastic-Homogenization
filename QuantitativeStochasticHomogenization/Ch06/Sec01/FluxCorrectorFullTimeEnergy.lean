import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorSmallTimeEnergy

/-!
# Full-time flux-corrector gradient energy

The small- and large-time Gaussian energy estimates combine into a
logarithmic bound in two dimensions.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

/-- Splitting an integrable function at one preserves its integral, including
when the upper interval is empty. -/
theorem integrableOn_Ioo_zero_sq_and_integral_split {f : ℝ → ℝ} {r : ℝ}
    (hr : 1 ≤ r) (hsmall : IntegrableOn f (Ioo 0 1))
    (hlarge : IntegrableOn f (Ioo 1 (r ^ 2))) :
    IntegrableOn f (Ioo 0 (r ^ 2)) ∧
      (∫ t in Ioo 0 (r ^ 2), f t) =
        (∫ t in Ioo 0 1, f t) + ∫ t in Ioo 1 (r ^ 2), f t := by
  have hs : (1 : ℝ) ≤ r ^ 2 := by nlinarith
  rcases hs.eq_or_lt with heq | hlt
  · have hsq : r ^ 2 = 1 := heq.symm
    simp only [hsq, Ioo_self, setIntegral_empty, add_zero]
    exact ⟨hsmall, trivial⟩
  · have hi : IntegrableOn f (Ioc 0 1) := (integrableOn_Ioc_iff_integrableOn_Ioo).2 hsmall
    have hu : Ioc (0 : ℝ) 1 ∪ Ioo 1 (r ^ 2) = Ioo 0 (r ^ 2) :=
      Ioc_union_Ioo_eq_Ioo (by norm_num) hlt
    constructor
    · rw [← hu, integrableOn_union]
      exact ⟨hi, hlarge⟩
    · rw [← hu, setIntegral_union (by
        rw [Set.disjoint_left]
        intro x hx hy
        exact not_lt_of_ge hx.2 hy.1) measurableSet_Ioo hi hlarge,
        integral_Ioc_eq_integral_Ioo]

/-- The spatial Gaussian average of the squared smoothed gradient entry. -/
def fluxCorrectorGaussianTimeEnergy {K : ℝ} {P : Measure (CoefficientField 2 K)}
    {e : Vec 2} {φ : Corrector P e} (S : FluxCorrector φ)
    (i j : Fin 2) (z : Vec 2) (r t : ℝ) (a : CoefficientField 2 K) : ℝ :=
  ∫ x, heatKernel z (Real.sqrt (r ^ 2 - t)) x *
    euclideanSq (∫ y, heatKernel x (Real.sqrt t) y • S.grad a i j y)

/-- The time-dependent Gaussian gradient energy is jointly measurable. -/
theorem measurable_fluxCorrectorGaussianTimeEnergy {K : ℝ}
    {P : Measure (CoefficientField 2 K)} {e : Vec 2} (φ : Corrector P e)
    (S : FluxCorrector φ) (i j : Fin 2) (z : Vec 2) (r : ℝ) :
    Measurable (Function.uncurry (fluxCorrectorGaussianTimeEnergy S i j z r)) := by
  have ht : Measurable fun q : (ℝ × CoefficientField 2 K) × Vec 2 => q.1.1 :=
    measurable_fst.comp measurable_fst
  have ha : Measurable fun q : (ℝ × CoefficientField 2 K) × Vec 2 => q.1.2 :=
    measurable_snd.comp measurable_fst
  have hp : Measurable fun q : (ℝ × CoefficientField 2 K) × Vec 2 =>
      ((q.2, Real.sqrt q.1.1), q.1.2) := (measurable_snd.prodMk ht.sqrt).prodMk ha
  have hk : Measurable fun q : (ℝ × CoefficientField 2 K) × Vec 2 =>
      heatKernel z (Real.sqrt (r ^ 2 - q.1.1)) q.2 :=
    (measurable_heatKernel_center_radius (d := 2)).comp
      ((measurable_const.prodMk ((measurable_const.sub ht).sqrt)).prodMk measurable_snd)
  have hg := (measurable_fluxCorrector_gradient_gaussian φ S i j).comp hp
  have hg' : Measurable fun q : (ℝ × CoefficientField 2 K) × Vec 2 =>
      euclideanSq (∫ y, heatKernel q.2 (Real.sqrt q.1.1) y • S.grad q.1.2 i j y) := by
    simpa only [euclideanSq_eq_euclideanNorm_sq, Real.rpow_two, Function.comp_apply] using
      hg.pow_const (2 : ℝ)
  exact ((hk.mul hg').stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec 2)))).measurable

/-- In two dimensions, the actual flux-corrector gradient has an integrable
full-time Gaussian energy. -/
theorem fluxCorrector_gradient_gaussian_full_time_integrable (K : ℝ) (hK : 1 < K)
    (P : Measure (CoefficientField 2 K)) (hP : LawHypotheses P)
    (e : Vec 2) (he : euclideanNorm e = 1) (φ : Corrector P e)
    (S : FluxCorrector φ) (i j : Fin 2) (z : Vec 2) (r : ℝ) (hr : 1 ≤ r) :
    ∀ᵐ a ∂P, IntegrableOn (fun t => fluxCorrectorGaussianTimeEnergy S i j z r t a)
      (Ioo 0 (r ^ 2)) := by
  obtain ⟨δ, C, hδ, hC, hsmall⟩ :=
    exists_fluxCorrector_gradient_gaussian_small_time_energy 2 (by omega) K hK
  have hsmall := (hsmall P hP e he φ S i j z r hr).2.2.2.1
  by_cases h : r = 1
  · subst r
    simpa only [one_pow, fluxCorrectorGaussianTimeEnergy] using hsmall
  · have hr' : 1 < r := lt_of_le_of_ne hr (Ne.symm h)
    obtain ⟨D, hD, hlarge⟩ :=
      exists_fluxCorrector_gradient_gaussian_large_time_bound K 1 hK (by norm_num) (by norm_num)
    have hlarge := (hlarge P hP e he φ S i j z r hr').2.2.2.1
    filter_upwards [hsmall, hlarge] with a hs hl
    apply (integrableOn_Ioo_zero_sq_and_integral_split hr hs ?_).1
    simpa only [fluxCorrectorGaussianTimeEnergy, euclideanSq_eq_euclideanNorm_sq,
      Real.rpow_two] using hl

/-- The square root of the full-time energy has logarithmic stochastic scale. -/
theorem exists_fluxCorrector_gradient_gaussian_full_time_bound (K s : ℝ)
    (hK : 1 < K) (hs : 0 < s) (hs₂ : s < 2) :
    ∃ C > 0, ∀ (P : Measure (CoefficientField 2 K)), LawHypotheses P →
      ∀ (e : Vec 2), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ)
        (i j : Fin 2) (z : Vec 2) (r : ℝ), 1 ≤ r →
          (∀ᵐ a ∂P, IntegrableOn (fun t => fluxCorrectorGaussianTimeEnergy S i j z r t a)
            (Ioo 0 (r ^ 2))) ∧
          OsBound P (fun a => Real.sqrt (∫ t in Ioo 0 (r ^ 2),
            fluxCorrectorGaussianTimeEnergy S i j z r t a)) s (C * Real.sqrt (Real.log (1 + r))) := by
  let q : ℝ := max s 1
  have hq1 : 1 ≤ q := le_max_right _ _
  have hq : 0 < q := zero_lt_one.trans_le hq1
  have hsq : s ≤ q := le_max_left _ _
  have hq2 : q < 2 := max_lt hs₂ (by norm_num)
  obtain ⟨δ, A, hδ, hA, hsmall⟩ :=
    exists_fluxCorrector_gradient_gaussian_small_time_energy 2 (by omega) K hK
  obtain ⟨B, hB, hlarge⟩ :=
    exists_fluxCorrector_gradient_gaussian_large_time_bound K q hK hq hq2
  let κ : ℝ := 2 * Real.exp 1 - 1
  have hκ : 0 < κ := by dsimp [κ]; linarith [Real.add_one_le_exp (1 : ℝ)]
  let D : ℝ := κ ^ q⁻¹ * Real.sqrt A
  let F : ℝ := D / Real.sqrt (Real.log 2) + Real.sqrt B
  have hD : 0 < D := mul_pos (Real.rpow_pos_of_pos hκ _) (Real.sqrt_pos.2 hA)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hF : 0 < F := add_pos (div_pos hD (Real.sqrt_pos.2 hlog2)) (Real.sqrt_pos.2 hB)
  refine ⟨κ ^ s⁻¹ * F, mul_pos (Real.rpow_pos_of_pos hκ _) hF, ?_⟩
  intro P hP e he φ S i j z r hr
  let : IsProbabilityMeasure P := hP.1
  let E : ℝ → CoefficientField 2 K → ℝ := fluxCorrectorGaussianTimeEnergy S i j z r
  let X : CoefficientField 2 K → ℝ := fun a => ∫ t in Ioo (0 : ℝ) 1, E t a
  let Y : CoefficientField 2 K → ℝ := fun a => ∫ t in Ioo (1 : ℝ) (r ^ 2), E t a
  let Z : CoefficientField 2 K → ℝ := fun a => ∫ t in Ioo (0 : ℝ) (r ^ 2), E t a
  have hE0 : ∀ t a, 0 ≤ E t a := fun t a => integral_nonneg fun x =>
    mul_nonneg (heatKernel_nonneg _ _ _) (euclideanSq_nonneg _)
  have hX0 : ∀ a, 0 ≤ X a := fun a => integral_nonneg fun t => hE0 t a
  have hY0 : ∀ a, 0 ≤ Y a := fun a => integral_nonneg fun t => hE0 t a
  have hEm : Measurable (Function.uncurry E) :=
    measurable_fluxCorrectorGaussianTimeEnergy φ S i j z r
  have hZm : Measurable Z :=
    ((hEm.comp (measurable_snd.prodMk measurable_fst)).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioo (0 : ℝ) (r ^ 2)))).measurable
  have hsi := hsmall P hP e he φ S i j z r hr
  have hXi : ∀ᵐ a ∂P, IntegrableOn (fun t => E t a) (Ioo 0 1) := hsi.2.2.2.1
  have hX : OsBound P X (1 + δ) A := hsi.2.2.2.2.2
  have hXs : OsBound P (fun a => Real.sqrt (X a)) (2 * (1 + δ)) (Real.sqrt A) := by
    convert hX.rpow hX0 (show (0 : ℝ) < 1 / 2 by norm_num) using 1 <;>
      norm_num [Real.sqrt_eq_rpow]
    all_goals ring
  have hXq : OsBound P (fun a => Real.sqrt (X a)) q D := by
    exact hXs.mono_exponent hq (by linarith)
  have hL : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log (1 + r)) :=
    Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by linarith))
  have hL0 : 0 ≤ Real.sqrt (Real.log (1 + r)) := Real.sqrt_nonneg _
  have hfull : OsBound P (fun a => Real.sqrt (Z a)) q
      (D + Real.sqrt B * Real.sqrt (Real.log (1 + r))) := by
    by_cases hr1 : r = 1
    · subst r
      have hz : Z = X := by funext a; simp only [Z, X, one_pow]
      rw [hz]
      exact hXq.mono_scale (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) hL0))
    · have hr' : 1 < r := lt_of_le_of_ne hr (Ne.symm hr1)
      have hli := hlarge P hP e he φ S i j z r hr'
      have hYi : ∀ᵐ a ∂P, IntegrableOn (fun t => E t a) (Ioo 1 (r ^ 2)) := by
        filter_upwards [hli.2.2.2.1] with a ha
        simpa only [E, fluxCorrectorGaussianTimeEnergy, euclideanSq_eq_euclideanNorm_sq,
          Real.rpow_two] using ha
      have hY : OsBound P Y (q / 2) (B * Real.log r) := by
        simpa only [Y, E, fluxCorrectorGaussianTimeEnergy, euclideanSq_eq_euclideanNorm_sq,
          Real.rpow_two] using hli.2.2.2.2
      have hYs : OsBound P (fun a => Real.sqrt (Y a)) q (Real.sqrt (B * Real.log r)) := by
        convert hY.rpow hY0 (show (0 : ℝ) < 1 / 2 by norm_num) using 1 <;>
          norm_num [Real.sqrt_eq_rpow]
        all_goals ring
      have hscale : Real.sqrt (B * Real.log r) ≤
          Real.sqrt B * Real.sqrt (Real.log (1 + r)) := by
        rw [← Real.sqrt_mul hB.le]
        apply Real.sqrt_le_sqrt
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) hB.le
      have hYq := hYs.mono_scale hscale
      refine (osBound_add hXq hYq hq1).of_le_ae hZm.sqrt ?_
      filter_upwards [hXi, hYi] with a ha hb
      have hz := (integrableOn_Ioo_zero_sq_and_integral_split hr ha hb).2
      change Real.sqrt (Z a) ≤ Real.sqrt (X a) + Real.sqrt (Y a)
      rw [show Z a = X a + Y a from hz]
      exact sqrt_add_le_add_sqrt (hX0 a) (hY0 a)
  have hFscale : D + Real.sqrt B * Real.sqrt (Real.log (1 + r)) ≤
      F * Real.sqrt (Real.log (1 + r)) := by
    have hsqrt : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.2 hlog2
    have h := mul_le_mul_of_nonneg_left hL (div_nonneg hD.le hsqrt.le)
    have heq : D / Real.sqrt (Real.log 2) * Real.sqrt (Real.log 2) = D :=
      div_mul_cancel₀ _ hsqrt.ne'
    rw [heq] at h
    dsimp [F]
    nlinarith
  refine ⟨fluxCorrector_gradient_gaussian_full_time_integrable K hK P hP e he φ S i j z r hr, ?_⟩
  have hfinal := (hfull.mono_scale hFscale).mono_exponent hs hsq
  simpa only [Z, E, κ, mul_assoc] using hfinal

end QSH
