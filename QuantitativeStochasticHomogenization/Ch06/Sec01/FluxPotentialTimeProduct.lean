import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxPotentialAbsoluteTimeTail

/-!
# Absolute space-time integrability of the flux potential tail

The uniform pointwise stochastic bound yields almost-sure absolute
integrability on products of finite spatial regions and large times.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

/-- The large-time heat gradient of the supplied flux is almost surely
integrable over any fixed spatial measure of positive finite mass. -/
theorem Corrector.ae_integrable_prod_largeTime_heatGradConv
    {d : ℕ} (hd : 3 ≤ d) {K : ℝ} (hK : 1 < K)
    {P : Measure (CoefficientField d K)} (hP : LawHypotheses P)
    {e : Vec d} (he : euclideanNorm e = 1) (φ : Corrector P e)
    (i k : Fin d) {T : ℝ} (hT : 2 ≤ T) (μ : Measure (Vec d)) [IsFiniteMeasure μ]
    (hμ : 0 < μ.real univ) :
    ∀ᵐ a ∂P, Integrable (fun p : Vec d × ℝ =>
      heatGradConv p.2 i (fun y => representativeFlux φ a y k) p.1)
      (μ.prod (volume.restrict (Ioi T))) := by
  let : IsProbabilityMeasure P := hP.1
  obtain ⟨s, C, hs, hC, hbound⟩ := exists_corrector_flux_integrated_abs_heatGrad_bound d hd K hK
  obtain ⟨s', C', _, _, hlarge⟩ := exists_corrector_flux_large_time_potential_l2_bound d hd K hK
  let w : ℝ := C * T ^ (1 / 2 - 3 * (d : ℝ) / 16)
  have hw : 0 < w := mul_pos hC (Real.rpow_pos_of_pos (by linarith) _)
  let ν : Measure ℝ := volume.restrict (Ioi T)
  let F := fun p : (Vec d × CoefficientField d K) × ℝ =>
    heatGradConv p.2 i (fun y => representativeFlux φ p.1.2 y k) p.1.1
  have hm : Measurable F := measurable_representativeFlux_heatGradConv φ i k
  let X (x : Vec d) (a : CoefficientField d K) := ∫ t, |F ((x, a), t)| ∂ν
  have hXm : Measurable (Function.uncurry X) :=
    (hm.abs.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hscale : 0 < ∫ _ : Vec d, w ∂μ := by
    rw [integral_const, smul_eq_mul]
    exact mul_pos hμ hw
  obtain ⟨hX, _⟩ := osBound_integral (P := P) (μ := μ)
    (X := X) (θ := fun _ => w) (show 1 ≤ s by linarith) hXm
    (fun x a => integral_nonneg fun _ => abs_nonneg _) measurable_const (integrable_const _)
    hscale (fun x => hbound P hP e he φ i k x T hT)
  filter_upwards [(hlarge P hP e he φ i k T hT μ hμ).1, hX] with a htime hx
  have hma : Measurable (fun p : Vec d × ℝ => F ((p.1, a), p.2)) :=
    hm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  exact (integrable_prod_iff hma.aestronglyMeasurable).mpr
    ⟨htime, by simpa only [X, Real.norm_eq_abs] using hx⟩

end QSH
