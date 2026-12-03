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

end QSH
