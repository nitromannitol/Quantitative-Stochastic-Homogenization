import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxShortPotential

/-!
# Short-time corrector flux potential tails

The local quadratic energy estimate controls the signed short-time potential.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {K : ℝ} {P : Measure (CoefficientField d K)} {e : Vec d}

/-- The signed short-time potential is jointly measurable. -/
theorem measurable_corrector_flux_short_time (φ : Corrector P e) (i k : Fin d) :
    Measurable (fun p : CoefficientField d K × Vec d =>
      ∫ t in Ioc (0 : ℝ) 2, heatGradConv t i
        (fun y => representativeFlux φ p.1 y k) p.2) := by
  simpa only [heatGradWindow, integral_Icc_eq_integral_Ioc] using
    (measurable_heatGradWindow_param (f := fun a y => representativeFlux φ a y k)
      (measurable_representativeFlux φ k) 0 2 i)

/-- The square of the signed short-time potential is locally integrable and has a
superquadratic stochastic bound on its spatial quadratic norm. -/
theorem exists_corrector_flux_short_time_potential_bound (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (i k : Fin d),
        (∀ᵐ a ∂P, IntegrableOn (fun x =>
          (∫ t in Ioc (0 : ℝ) 2, heatGradConv t i
            (fun y => representativeFlux φ a y k) x) ^ 2)
          (ball (0 : Vec d) (2 + Real.sqrt d)) volume) ∧
        OsBound P (fun a => Real.sqrt (∫ x in ball (0 : Vec d) (2 + Real.sqrt d),
          (∫ t in Ioc (0 : ℝ) 2, heatGradConv t i
            (fun y => representativeFlux φ a y k) x) ^ 2)) (2 + ε) C := by
  obtain ⟨ε, C₀, hε, hC₀, henergy⟩ := exists_corrector_flux_short_time_energy d hd K hK
  let A : ℝ := smallTimeConst d * volume.real (ball (0 : Vec d) 1) * K ^ 2 *
    2 * (2 + Real.sqrt d) ^ d
  have hA : 0 ≤ A := by
    dsimp [A]
    have := smallTimeConst_nonneg d
    positivity
  let D := Real.sqrt (1 + A)
  have hD : 0 < D := by dsimp [D]; positivity
  have hDsq : D ^ 2 = 1 + A := Real.sq_sqrt (by positivity)
  let L := (Real.log 2) ^ (2 + ε)⁻¹
  have hL : 0 < L := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  have hs : 1 ≤ 2 + ε := by linarith
  have hs0 : 0 < 2 + ε := by linarith
  refine ⟨ε, D * (1 / L + C₀), hε, by positivity, ?_⟩
  intro P hP e he φ i k
  let : IsProbabilityMeasure P := hP.1
  obtain ⟨Y, hY, henergy⟩ := henergy P hP
  let F : CoefficientField d K → Vec d → ℝ := fun a x =>
    ∫ t in Ioc (0 : ℝ) 2, heatGradConv t i (fun y => representativeFlux φ a y k) x
  let B : Set (Vec d) := ball 0 (2 + Real.sqrt d)
  have hF : Measurable (fun p : CoefficientField d K × Vec d => F p.1 p.2) :=
    measurable_corrector_flux_short_time φ i k
  have hmeas : Measurable (fun a => Real.sqrt (∫ x in B, (F a x) ^ 2)) := by
    exact ((hF.pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict B)).measurable.sqrt
  have hgood : ∀ᵐ a ∂P, IntegrableOn (fun x => (F a x) ^ 2) B volume ∧
      Real.sqrt (∫ x in B, (F a x) ^ 2) ≤ D * (1 + Y a) := by
    filter_upwards [henergy e he φ] with a ha
    have hmass := (ha.2 i k).2
    have hlin : ∫⁻ x in B, ENNReal.ofReal ((F a x) ^ 2) ≤
        ENNReal.ofReal (A * (1 + Y a) ^ 2) := by
      calc
        _ ≤ ∫⁻ x in B, (∫⁻ t in Ioc (0 : ℝ) 2,
            ‖heatGradConv t i (fun y => representativeFlux φ a y k) x‖ₑ) ^ 2 := by
          apply lintegral_mono
          intro x
          dsimp only
          rw [← sq_abs (F a x), ENNReal.ofReal_pow (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]
          gcongr
          exact enorm_integral_le_lintegral_enorm _
        _ ≤ _ := by
          have hEq : A * (1 + Y a) ^ 2 =
              smallTimeConst d * (volume.real (ball (0 : Vec d) 1) *
                (K * (1 + Y a)) ^ 2) * 2 * (2 + Real.sqrt d) ^ d := by
            dsimp [A]
            ring
          simpa only [hEq] using hmass
    have hint : IntegrableOn (fun x => (F a x) ^ 2) B volume := by
      apply (lintegral_ofReal_ne_top_iff_integrable
        ((hF.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable.restrict
        (Eventually.of_forall fun x => sq_nonneg _)).mp
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin
    refine ⟨hint, ?_⟩
    have hreal : (∫ x in B, (F a x) ^ 2) ≤ A * (1 + Y a) ^ 2 := by
      apply ENNReal.ofReal_le_ofReal_iff (by positivity) |>.mp
      rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => sq_nonneg _)]
      exact hlin
    have hnonneg : 0 ≤ ∫ x in B, (F a x) ^ 2 := integral_nonneg fun x => sq_nonneg _
    have hroot := Real.sq_sqrt hnonneg
    have hy : 0 ≤ 1 + Y a := by linarith [ha.1]
    have hproduct : 0 ≤ D * (1 + Y a) := mul_nonneg hD.le hy
    have hcompare : A * (1 + Y a) ^ 2 ≤ (D * (1 + Y a)) ^ 2 := by
      rw [mul_pow, hDsq]
      nlinarith [sq_nonneg (1 + Y a)]
    nlinarith [Real.sqrt_nonneg (∫ x in B, (F a x) ^ 2)]
  constructor
  · exact hgood.mono fun a ha => ha.1
  · have hone : OsBound P (fun _ : CoefficientField d K => (1 : ℝ)) (2 + ε) (1 / L) :=
      osBound_of_le_const measurable_const hs0 one_pos (Eventually.of_forall fun _ => le_rfl)
    have hbound := (osBound_add hone hY hs).const_mul hD
    apply (show OsBound P (fun a => D * (1 + Y a)) (2 + ε) (D * (1 / L + C₀)) by
      simpa using hbound).of_le_ae hmeas
    exact hgood.mono fun a ha => ha.2

end QSH
