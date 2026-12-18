import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41EnergyDensity
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Gradient
import QuantitativeStochasticHomogenization.Ch03.Sec04.HomogenizationDataUnitEllipticity
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitHarmonicGradient
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitHomogenized

/-!
# Theorem 4.1 at unit ellipticity

The corrected gradient is zero and the coefficient field and homogenized matrix are the
identity. This gives the estimates (4.2)–(4.4) for `1 ≤ Λ` using the existing proofs at
strict contrast and the constant-field calculation at `Λ = 1`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

private theorem unitEllipticity_aeOsBound_zero {P : Measure (CoefficientField d 1)}
    [IsProbabilityMeasure P] {X : CoefficientField d 1 → ℝ} {s θ : ℝ}
    (hX : X =ᵐ[P] fun _ => 0) (hs : 0 < s) (hθ : 0 < θ) : AEOsBound P X s θ := by
  have h0 : OsBound P (fun _ => 0) s θ := by
    refine ⟨measurable_const, hs, hθ, ?_⟩
    simp [Real.zero_rpow hs.ne']
  exact h0.aeOsBound_of_ae_eq hX

/-- **Theorem 4.1, (4.2)**, including `Λ = 1`: at unit ellipticity every corrector gradient
vanishes almost everywhere. -/
theorem theorem_4_1_gradient_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ (x : Vec d) (r : ℝ), 1 ≤ r →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y • (S.corrector e).grad a y) volume) ∧
        AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y • (S.corrector e).grad a y))
          s (C * r ^ (-(d : ℝ) / 2)) := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1, one_pos, fun P hP S e _ x r hr => ?_⟩
    have := hP.1
    have h0 : ∀ᵐ a ∂P, (fun y => heatKernel x r y • (S.corrector e).grad a y) =ᵐ[volume]
        (fun _ => (0 : Vec d)) :=
      ((S.corrector e).ae_grad_eq_zero_of_unit_ellipticity hd).mono fun a h =>
        h.mono fun y hy => by simp [hy]
    refine ⟨h0.mono fun _ ha => (integrable_zero _ _ _).congr ha.symm, ?_⟩
    refine unitEllipticity_aeOsBound_zero ?_ hs0
      (mul_pos one_pos (Real.rpow_pos_of_pos (by linarith) _))
    filter_upwards [h0] with a ha
    simp [integral_congr_ae ha, euclideanNorm, euclideanSq, dot]
  · exact theorem_4_1_gradient hd hΛ hs0 hs2

/-- **Theorem 4.1, (4.3)**, including `Λ = 1`: the flux equals the slope at unit
ellipticity. -/
theorem theorem_4_1_flux_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ (x : Vec d) (r : ℝ), 1 ≤ r →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y •
          ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e)) volume) ∧
        AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y •
            ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e)))
          s (C * r ^ (-(d : ℝ) / 2)) := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1, one_pos, fun P hP S e _ x r hr => ?_⟩
    have := hP.1
    have h0 : ∀ᵐ a ∂P, (fun y => heatKernel x r y •
        ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e))
        =ᵐ[volume] (fun _ => (0 : Vec d)) :=
      ((S.corrector e).ae_grad_eq_zero_of_unit_ellipticity hd).mono fun a h =>
        h.mono fun y hy => by
          simp [hy, a.eq_one_of_unit_ellipticity, S.homogenized_eq_one_of_unit_ellipticity]
    refine ⟨h0.mono fun _ ha => (integrable_zero _ _ _).congr ha.symm, ?_⟩
    refine unitEllipticity_aeOsBound_zero ?_ hs0
      (mul_pos one_pos (Real.rpow_pos_of_pos (by linarith) _))
    filter_upwards [h0] with a ha
    simp [integral_congr_ae ha, euclideanNorm, euclideanSq, dot]
  · exact theorem_4_1_flux hd hΛ hs0 hs2

/-- **Theorem 4.1, (4.4)**, including `Λ = 1` and with the exponent range of E-4.4-s.
At unit ellipticity the energy density is constant. -/
theorem theorem_4_1_energy_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ (x : Vec d) (r : ℝ), 1 ≤ r →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y *
          dot (e + (S.corrector e).grad a y)
            ((a y).mulVec (e + (S.corrector e).grad a y))) volume) ∧
        AEOsBound P (fun a => |∫ y, heatKernel x r y *
            ((1 / 2 : ℝ) * dot (e + (S.corrector e).grad a y)
                ((a y).mulVec (e + (S.corrector e).grad a y)) -
              (1 / 2 : ℝ) * dot e (S.homogenized.mulVec e))|)
          s (C * r ^ (-(d : ℝ) / 2)) := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1, one_pos, fun P hP S e _ x r hr => ?_⟩
    have := hP.1
    have hr0 : 0 < r := by linarith
    have hconst : ∀ᵐ a ∂P, (fun y => dot (e + (S.corrector e).grad a y)
        ((a y).mulVec (e + (S.corrector e).grad a y))) =ᵐ[volume] (fun _ => dot e e) :=
      ((S.corrector e).ae_grad_eq_zero_of_unit_ellipticity hd).mono fun a h =>
        h.mono fun y hy => by simp [hy, a.eq_one_of_unit_ellipticity]
    refine ⟨hconst.mono (fun a ha => ?_), ?_⟩
    · have heq : (fun y => heatKernel x r y * dot (e + (S.corrector e).grad a y)
          ((a y).mulVec (e + (S.corrector e).grad a y))) =ᵐ[volume]
          (fun y => heatKernel x r y * dot e e) := ha.mono fun y hy => congrArg (heatKernel x r y * ·) hy
      exact ((integrable_heatKernel x hr0).mul_const (dot e e)).congr heq.symm
    refine unitEllipticity_aeOsBound_zero ?_ hs0
      (mul_pos one_pos (Real.rpow_pos_of_pos hr0 _))
    filter_upwards [hconst] with a ha
    have h0 : (fun y => heatKernel x r y *
        ((1 / 2 : ℝ) * dot (e + (S.corrector e).grad a y)
            ((a y).mulVec (e + (S.corrector e).grad a y)) -
          (1 / 2 : ℝ) * dot e (S.homogenized.mulVec e))) =ᵐ[volume] (fun _ => (0 : ℝ)) :=
      ha.mono fun y hy => by simp [hy, S.homogenized_eq_one_of_unit_ellipticity]
    change |∫ y, heatKernel x r y * _| = 0
    rw [integral_congr_ae h0, integral_zero, abs_zero]
  · exact theorem_4_1_energy hd hΛ hs0 hs1

/-- **Theorem 4.1, (4.2) at `s = 1`**, with a choice of homogenization data for each law.
Restriction to `1 < Λ` gives the frozen averaged-corrector statement. -/
theorem averagedCorrectorGradient_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ (z : Vec d) (r : ℝ), 1 ≤ r →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y • (S.corrector e).grad a y) volume) ∧
        OsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • (S.corrector e).grad a y))
          1 (C * r ^ (-(d : ℝ) / 2)) := by
  obtain ⟨C, hC, h⟩ := theorem_4_1_gradient_of_one_le hd hΛ one_pos one_lt_two
  refine ⟨C, hC, fun P hP => ?_⟩
  obtain ⟨S⟩ := homogenizationDataExists_of_one_le hd hΛ P hP
  refine ⟨S, fun e he z r hr => ?_⟩
  obtain ⟨hi, hb⟩ := h P hP S e he z r hr
  exact ⟨hi, hb.osBound_of_measurable (measurable_euclideanNorm_integral_heatKernel_grad _ z r)⟩

end QSH
