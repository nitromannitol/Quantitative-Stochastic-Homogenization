import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxHeatPotentialTail

/-!
# Local square-integrability of the large-time flux potential

A superquadratic pointwise tail gives the same tail for the local spatial
square norm of the actual large-time heat integral.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- For stochastic exponent at least two, taking a spatial square norm
preserves the exponent. -/
theorem osBound_sqrt_integral_sq {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure E} [IsFiniteMeasure μ]
    {X : E → Ω → ℝ} (hXm : Measurable (Function.uncurry X)) {s θ : ℝ}
    (hs : 2 ≤ s) (hθ : 0 < θ) (hμ : 0 < μ.real univ)
    (hX : ∀ x, OsBound P (fun a => |X x a|) s θ) :
    (∀ᵐ a ∂P, Integrable (fun x => (X x a) ^ 2) μ) ∧
      OsBound P (fun a => Real.sqrt (∫ x, (X x a) ^ 2 ∂μ)) s (Real.sqrt (μ.real univ) * θ) := by
  have hscale : (∫ _ : E, θ ^ (2 : ℝ) ∂μ) = μ.real univ * θ ^ (2 : ℝ) := by
    rw [integral_const, smul_eq_mul]
  have hscale_pos : 0 < μ.real univ * θ ^ (2 : ℝ) := by positivity
  have hY (x : E) : OsBound P (fun a => (X x a) ^ 2) (s / 2) (θ ^ (2 : ℝ)) := by
    simpa only [Real.rpow_two, sq_abs] using
      (hX x).rpow (fun a => abs_nonneg _) (by norm_num : (0 : ℝ) < 2)
  obtain ⟨hi, hb⟩ := osBound_integral (P := P) (μ := μ)
    (X := fun x a => (X x a) ^ 2) (θ := fun _ => θ ^ (2 : ℝ))
    (show 1 ≤ s / 2 by linarith) (hXm.pow_const 2) (fun _ _ => sq_nonneg _)
    measurable_const (integrable_const _) (by rwa [hscale]) hY
  rw [hscale] at hb
  have h := hb.rpow (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show s / 2 / (1 / 2) = s by ring, Real.mul_rpow hμ.le
    (Real.rpow_nonneg hθ.le _), ← Real.rpow_mul hθ.le,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one] at h
  exact ⟨hi, by simpa only [Real.sqrt_eq_rpow] using h⟩

variable {d : ℕ} {K : ℝ} {P : Measure (CoefficientField d K)} {e : Vec d}

/-- The heat gradient of the given flux is jointly measurable in center,
coefficient and time. -/
theorem measurable_representativeFlux_heatGradConv (φ : Corrector P e) (i k : Fin d) :
    Measurable (fun p : (Vec d × CoefficientField d K) × ℝ =>
      heatGradConv p.2 i (fun y => representativeFlux φ p.1.2 y k) p.1.1) := by
  simp only [heatGradConv_eq_kernel]
  let E := ((Vec d × CoefficientField d K) × ℝ) × Vec d
  have ht : Measurable (fun p : E => p.1.2) := measurable_snd.comp measurable_fst
  have hx : Measurable (fun p : E => p.1.1.1 - p.2) :=
    (measurable_fst.comp (measurable_fst.comp measurable_fst)).sub measurable_snd
  have ha : Measurable (fun p : E => p.1.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hk := (measurable_heatGradKernel i).comp (ht.prodMk hx)
  have hF := (measurable_representativeFlux φ k).comp (ha.prodMk measurable_snd)
  exact ((hk.mul hF).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)))).measurable

/-- The actual large-time scalar flux potential has a superquadratic tail in
the square norm on any fixed set of positive finite spatial measure. -/
theorem exists_corrector_flux_large_time_potential_l2_bound (d : ℕ) (hd : 3 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ s C : ℝ, 2 < s ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e)
          (i k : Fin d) (T : ℝ), 2 ≤ T → ∀ (μ : Measure (Vec d)) [IsFiniteMeasure μ],
            0 < μ.real univ →
            (∀ᵐ a ∂P, ∀ᵐ x ∂μ, IntegrableOn
              (fun t => heatGradConv t i (fun y => representativeFlux φ a y k) x) (Ioi T)) ∧
            (∀ᵐ a ∂P, Integrable (fun x => (∫ t in Ioi T,
              heatGradConv t i (fun y => representativeFlux φ a y k) x) ^ 2) μ) ∧
            OsBound P (fun a => Real.sqrt (∫ x, (∫ t in Ioi T,
              heatGradConv t i (fun y => representativeFlux φ a y k) x) ^ 2 ∂μ)) s
              (Real.sqrt (μ.real univ) * (C * T ^ (1 / 2 - 3 * (d : ℝ) / 16))) := by
  obtain ⟨s, C, hs, hC, hb⟩ := exists_corrector_flux_integrated_heatGrad_bound d hd K hK
  refine ⟨s, C, hs, hC, ?_⟩
  intro P hP e he φ i k T hT μ hμfinite hμ
  let : IsProbabilityMeasure P := hP.1
  let F := fun p : (Vec d × CoefficientField d K) × ℝ =>
    heatGradConv p.2 i (fun y => representativeFlux φ p.1.2 y k) p.1.1
  let ν : Measure ℝ := volume.restrict (Ioi T)
  have hm : Measurable F := measurable_representativeFlux_heatGradConv φ i k
  have htime : MeasurableSet {p : Vec d × CoefficientField d K |
      Integrable (fun t => F (p, t)) ν} := by
    have hi : Measurable (fun p : Vec d × CoefficientField d K => ∫⁻ t, ‖F (p, t)‖ₑ ∂ν) :=
      hm.enorm.lintegral_prod_right'
    have heq : {p : Vec d × CoefficientField d K | Integrable (fun t => F (p, t)) ν} =
        {p | (∫⁻ t, ‖F (p, t)‖ₑ ∂ν) < ∞} := by
      ext p
      have hmp : Measurable (fun t => F (p, t)) := hm.comp
        (measurable_const.prodMk measurable_id)
      exact ⟨fun h => hasFiniteIntegral_iff_enorm.mp h.2,
        fun hp => ⟨hmp.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr hp⟩⟩
    rw [heq]
    exact measurableSet_lt hi measurable_const
  have hti : ∀ᵐ a ∂P, ∀ᵐ x ∂μ, Integrable (fun t => F ((x, a), t)) ν :=
    (Measure.ae_ae_comm htime).mp (Eventually.of_forall fun x => (hb P hP e he φ i k x T hT).1)
  have hXm : Measurable (fun p : Vec d × CoefficientField d K => ∫ t, F (p, t) ∂ν) :=
    (hm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  exact ⟨hti, osBound_sqrt_integral_sq (μ := μ) hXm hs.le
    (mul_pos hC (Real.rpow_pos_of_pos (by linarith) _)) hμ
    (fun x => (hb P hP e he φ i k x T hT).2)⟩

end QSH
