import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatPotentialUntruncated
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxWindowInputs
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorExistence
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPrinted

/-!
# Short-time potentials of corrector fluxes

Local flux energy controls the absolute short-time heat potential on a fixed ball.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace QSH

variable {d : ℕ}

/-- A quadratic-mean bound gives polynomial growth of the quadratic mass. -/
theorem lintegral_enorm_sq_ball_le_of_eLpNorm_le {f : Vec d → ℝ} (hf : Measurable f)
    {U R : ℝ} (hU : 0 ≤ U) (hR : 1 ≤ R)
    (hbound : eLpNorm f 2 (volume.restrict (ball 0 R)) ≤
      volume (ball (0 : Vec d) R) ^ (1 / 2 : ℝ) * ENNReal.ofReal U) :
    ∫⁻ y in ball 0 R, ‖f y‖ₑ ^ 2 ≤
      ENNReal.ofReal ((volume.real (ball (0 : Vec d) 1) * U ^ 2) * R ^ d) := by
  have hR0 : 0 < R := by linarith
  have heq : (eLpNorm f 2 (volume.restrict (ball 0 R))) ^ 2 =
      ∫⁻ y in ball 0 R, ‖f y‖ₑ ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable.restrict]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul]
    norm_num
  have hsquare : (volume (ball (0 : Vec d) R) ^ (1 / 2 : ℝ)) ^ 2 =
      volume (ball (0 : Vec d) R) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hvol : volume (ball (0 : Vec d) R) =
      ENNReal.ofReal (R ^ d) * volume (ball (0 : Vec d) 1) := by
    simpa using (volume_ball_zero_mul (d := d) hR0 1)
  calc ∫⁻ y in ball 0 R, ‖f y‖ₑ ^ 2
      = (eLpNorm f 2 (volume.restrict (ball 0 R))) ^ 2 := heq.symm
    _ ≤ (volume (ball (0 : Vec d) R) ^ (1 / 2 : ℝ) * ENNReal.ofReal U) ^ 2 := by
      gcongr
    _ = volume (ball (0 : Vec d) R) * ENNReal.ofReal (U ^ 2) := by
      rw [mul_pow, hsquare, ← ENNReal.ofReal_pow hU]
    _ = ENNReal.ofReal ((volume.real (ball (0 : Vec d) 1) * U ^ 2) * R ^ d) := by
      rw [hvol, ← ENNReal.ofReal_toReal (volume_ball_zero_lt_top (d := d) 1).ne,
        ← ENNReal.ofReal_mul (pow_nonneg hR0.le d), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [measureReal_def]
      ring

/-- Local corrector-flux energy supplies a common quadratic growth bound. -/
theorem exists_corrector_flux_quadratic_growth (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∃ Y : CoefficientField d K → ℝ, OsBound P Y (2 + ε) C ∧
        ∀ e : Vec d, euclideanNorm e = 1 → ∀ φ : Corrector P e,
          ∀ᵐ a ∂P, 0 ≤ Y a ∧ ∀ k : Fin d, ∀ R : ℝ, 1 ≤ R →
            ∫⁻ y in ball 0 R, ‖((coefficientRepresentative a y).mulVec
              (e + φ.grad a y)) k‖ₑ ^ 2 ≤
                ENNReal.ofReal ((volume.real (ball (0 : Vec d) 1) *
                  (K * (1 + Y a)) ^ 2) * R ^ d) := by
  obtain ⟨ε, C, Kg, hε, hC, hKg, hwin⟩ := exists_corrector_flux_window_bounds d hd K hK
  refine ⟨ε, C, hε, hC, ?_⟩
  intro P hP
  obtain ⟨Y, hY, hwin⟩ := hwin P hP
  refine ⟨Y, hY, ?_⟩
  intro e he φ
  filter_upwards [hwin e he φ] with a ha
  refine ⟨ha.1, ?_⟩
  intro k R hR
  have hf : Measurable (fun y => ((coefficientRepresentative a y).mulVec
      (e + φ.grad a y)) k) := by
    simpa only [Pi.zero_apply, sub_zero, Function.comp_apply, id_eq] using
      (measurable_flux a (φ.measurable_grad.comp (measurable_const.prodMk measurable_id))
        e (0 : Vec d) k)
  have hK0 : 0 ≤ K := by linarith
  have hY0 : 0 ≤ Y a := ha.1
  apply lintegral_enorm_sq_ball_le_of_eLpNorm_le hf (by positivity) hR
  simpa only [Pi.zero_apply, sub_zero, add_zero] using
    (ha.2 0 le_rfl 0 (fun k => by simp) k).1 R hR


/-- The absolute short-time potential of the centered flux has finite local
quadratic mass, with a common stochastic energy majorant. -/
theorem exists_corrector_flux_short_time_energy (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∃ Y : CoefficientField d K → ℝ, OsBound P Y (2 + ε) C ∧
        ∀ e : Vec d, euclideanNorm e = 1 → ∀ φ : Corrector P e,
          ∀ᵐ a ∂P, 0 ≤ Y a ∧ ∀ i k : Fin d,
            (∀ᵐ x ∂volume.restrict (ball (0 : Vec d) (2 + Real.sqrt d)),
              IntegrableOn (fun t => heatGradConv t i
                (fun y => representativeFlux φ a y k) x) (Ioc 0 2) volume) ∧
            (∫⁻ x in ball (0 : Vec d) (2 + Real.sqrt d),
              (∫⁻ t in Ioc 0 2, ‖heatGradConv t i
                (fun y => representativeFlux φ a y k) x‖ₑ) ^ 2) ≤
              ENNReal.ofReal (smallTimeConst d *
                (volume.real (ball (0 : Vec d) 1) * (K * (1 + Y a)) ^ 2) *
                  2 * (2 + Real.sqrt d) ^ d) := by
  obtain ⟨ε, C, hε, hC, hgrowth⟩ := exists_corrector_flux_quadratic_growth d hd K hK
  refine ⟨ε, C, hε, hC, ?_⟩
  intro P hP
  obtain ⟨Y, hY, hgrowth⟩ := hgrowth P hP
  refine ⟨Y, hY, ?_⟩
  intro e he φ
  filter_upwards [hgrowth e he φ, ae_heatFormulaHypotheses_representativeFlux_printed hd hK hP he φ]
    with a ha hm
  refine ⟨ha.1, ?_⟩
  intro i k
  let f : Vec d → ℝ := fun y => representativeFlux φ a y k + (meanFlux φ) k
  have hf : Measurable f := (hm.measurable k).add_const _
  have hM : 0 ≤ volume.real (ball (0 : Vec d) 1) * (K * (1 + Y a)) ^ 2 := by
    positivity
  have hball (R : ℝ) (hR : 1 ≤ R) :
      ∫⁻ y in ball 0 R, ‖f y‖ₑ ^ 2 ≤
        ENNReal.ofReal ((volume.real (ball (0 : Vec d) 1) *
          (K * (1 + Y a)) ^ 2) * R ^ d) := by
    simpa [f, representativeFlux] using ha.2 k R hR
  have hr : (1 : ℝ) ≤ 2 + Real.sqrt d := by
    have h := Real.sqrt_nonneg d
    linarith
  have htr : (2 : ℝ) ≤ (2 + Real.sqrt d) ^ 2 := by
    have h := Real.sqrt_nonneg d
    nlinarith
  have hcancel (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 2) (x : Vec d) :
      heatGradConv t i f x = heatGradConv t i (fun y => representativeFlux φ a y k) x :=
    heatGradConv_add_const ht.1 i x
      ((hm.moments k).integrable_heatGrad_mul ht.1 i (hm.measurable k) x) (meanFlux φ k)
  constructor
  · filter_upwards [ae_integrableOn_heatGradConv hf hM (by norm_num) hball i hr
      (by norm_num) htr] with x hx
    apply hx.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hcancel t ht x
  · have heq (x : Vec d) :
        (∫⁻ t in Ioc 0 2, ‖heatGradConv t i f x‖ₑ) =
          ∫⁻ t in Ioc 0 2, ‖heatGradConv t i
            (fun y => representativeFlux φ a y k) x‖ₑ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [hcancel t ht x]
    simpa only [heq] using lintegral_heatGradConv_time_sq_le hf hM (by norm_num)
      hball i hr (by norm_num) htr

end QSH
