import QuantitativeStochasticHomogenization.Ch03.Sec03.LinearCoefficients
import QuantitativeStochasticHomogenization.Ch05.Sec04.Lemma425
import QuantitativeStochasticHomogenization.Ch04.Sec01.UnitEllipticityEnergy
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitHomogenized
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitHarmonicGradient

/-!
# The three forms of Lemma 4.25 at unit ellipticity

For any prescribed homogenization datum the gradient of the corrector is
zero almost everywhere. Each of the three trial values then agrees with
the exact energy. The exponents of the corrected (4.137) and (4.138) and
the variational form are unchanged.
-/
open MeasureTheory Filter
namespace QSH
variable {d : ℕ} {Λ : ℝ}

/-- The three expressions use the same fixed datum, including at the endpoint. -/
private theorem lemma425_values_one (hd : 2 ≤ d) {P : Measure (CoefficientField d 1)}
    (hP : LawHypotheses P) (S : HomogenizationData P) (a : CoefficientField d 1)
    (x : Vec d) {r : ℝ} (hr : 0 < r) (p q : Vec d) :
    J1Heat a x r p q = (1 / 2 : ℝ) * ∫ y, heatKernel x r y *
      (-dot p ((a y).mulVec (lemma425Field S p q a y)) + dot q (lemma425Field S p q a y)) ∧
    J1Heat a x r p q = j1Functional a (heatKernel x r) p q (lemma425Field S p q a) ∧
    Integrable (fun y => heatKernel x r y *
      dot (lemma425Field S p q a y) ((a y).mulVec (lemma425Field S p q a y))) volume ∧
    J1Heat a x r p q = (1 / 2 : ℝ) * ∫ y, heatKernel x r y *
      dot (lemma425Field S p q a y) ((a y).mulVec (lemma425Field S p q a y)) := by
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨a',ha'⟩ := ((S.corrector (homogenizedSlope S.homogenized p q)).ae_grad_eq_zero_of_unit_ellipticity hd).exists
  have hf : ∀ᵐ y ∂(volume : Measure (Vec d)), lemma425Field S p q a y = q - p := by
    rw [a.eq_of_unit_ellipticity a']
    filter_upwards [ha'] with y hy
    rw [lemma425Field, hy, add_zero, S.homogenized_eq_one_of_unit_ellipticity,
      homogenizedSlope, inv_one, Matrix.one_mulVec]
  let G := lemma425Field S p q a
  have he : (fun y => heatKernel x r y * dot (G y) ((a y).mulVec (G y))) =ᵐ[volume]
      fun y => heatKernel x r y * dot (q-p) (q-p) := by
    filter_upwards [hf] with y hy
    simp only [G, hy, a.eq_one_of_unit_ellipticity, Matrix.one_mulVec]
  have hJ := J1Heat_eq_homogenized_of_unit_ellipticity hd hP a x hr p q
  have hs : homogenizedJ1 (1 : Mat d) p q = 1 / 2 * dot (q-p) (q-p) := by
    simp only [homogenizedJ1, inv_one, Matrix.one_mulVec, dot_sub_left, dot_sub_right_eq]
    rw [dot_comm' q p]
    ring
  rw [hJ,hs]
  refine ⟨?_,?_,((integrable_heatKernel x hr).mul_const _).congr he.symm,?_⟩
  · have hL : (fun y => heatKernel x r y *
        (-dot p ((a y).mulVec (G y)) + dot q (G y))) =ᵐ[volume]
        fun y => heatKernel x r y * dot (q-p) (q-p) := by
      filter_upwards [hf] with y hy
      simp only [G, hy, a.eq_one_of_unit_ellipticity, Matrix.one_mulVec, dot_sub_left]
      ring
    rw [integral_congr_ae hL, integral_mul_const, integral_heatKernel x hr, one_mul]
  · have hV : (fun y => heatKernel x r y * (-(1/2 : ℝ) * dot (G y) ((a y).mulVec (G y)) -
        dot p ((a y).mulVec (G y)) + dot q (G y))) =ᵐ[volume]
        fun y => heatKernel x r y * (1/2 * dot (q-p) (q-p)) := by
      filter_upwards [hf] with y hy
      simp only [G, hy, a.eq_one_of_unit_ellipticity, Matrix.one_mulVec, dot_sub_left]
      ring
    rw [j1Functional, integral_congr_ae hV, integral_mul_const, integral_heatKernel x hr, one_mul]
  · rw [integral_congr_ae he, integral_mul_const, integral_heatKernel x hr, one_mul]

theorem lemma_4_25_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {α s : ℝ} (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2)
    (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
        euclideanNorm p < 1 → euclideanNorm q < 1 →
        AEOsBound P (fun a => |J1Heat a x r p q - (1 / 2 : ℝ) * ∫ y, heatKernel x r y *
            (-dot p ((a y).mulVec (lemma425Field S p q a y)) + dot q (lemma425Field S p q a y))|)
          s (C * r ^ (-α)) := by
  rcases hΛ.lt_or_eq with hlt | rfl
  · exact lemma_4_25 hd hlt hα0 hα hs0 hs2
  refine ⟨1, one_pos, fun P hP S x r hr p q _ _ => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  have hr0 := one_pos.trans_le hr
  have H := fun a => lemma425_values_one hd hP S a x hr0 p q
  refine aeOsBound_zero_of_forall (fun a => ?_) hs0 (by positivity)
  rw [(H a).1, sub_self, abs_zero]

theorem lemma_4_25_variational_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
        euclideanNorm p < 1 → euclideanNorm q < 1 →
        (∀ᵐ a ∂P, 0 ≤ J1Heat a x r p q -
          j1Functional a (heatKernel x r) p q (lemma425Field S p q a)) ∧
        AEOsBound P (fun a => J1Heat a x r p q -
            j1Functional a (heatKernel x r) p q (lemma425Field S p q a))
          (s / 2) (C * r ^ (-(d : ℝ))) := by
  rcases hΛ.lt_or_eq with hlt | rfl
  · exact lemma_4_25_variational hd hlt hs0 hs2
  refine ⟨1, one_pos, fun P hP S x r hr p q _ _ => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  have hr0 := one_pos.trans_le hr
  have H := fun a => lemma425_values_one hd hP S a x hr0 p q
  refine ⟨Eventually.of_forall fun a => sub_nonneg.mpr (H a).2.1.ge,
    aeOsBound_zero_of_forall (fun a => ?_) (by positivity) (by positivity)⟩
  exact sub_eq_zero.mpr (H a).2.1

theorem lemma_4_25_energy_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {α s : ℝ} (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2)
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
        euclideanNorm p < 1 → euclideanNorm q < 1 →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y *
          dot (lemma425Field S p q a y) ((a y).mulVec (lemma425Field S p q a y))) volume) ∧
        AEOsBound P (fun a => |J1Heat a x r p q - (1 / 2 : ℝ) * ∫ y, heatKernel x r y *
            dot (lemma425Field S p q a y) ((a y).mulVec (lemma425Field S p q a y))|)
          s (C * r ^ (-α)) := by
  rcases hΛ.lt_or_eq with hlt | rfl
  · exact lemma_4_25_energy hd hlt hα0 hα hs0 hs1
  refine ⟨1, one_pos, fun P hP S x r hr p q _ _ => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  have hr0 := one_pos.trans_le hr
  have H := fun a => lemma425_values_one hd hP S a x hr0 p q
  refine ⟨Eventually.of_forall fun a => (H a).2.2.1, ?_⟩
  refine aeOsBound_zero_of_forall (fun a => ?_) hs0 (by positivity)
  rw [(H a).2.2.2, sub_self, abs_zero]

end QSH
