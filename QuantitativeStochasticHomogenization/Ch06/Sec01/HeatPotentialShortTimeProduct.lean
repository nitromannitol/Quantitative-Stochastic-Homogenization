import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatPotentialUntruncated

/-!
# Product integrability of the small-time heat gradient

The squared local bound for the absolute time integral implies integrability
over the product of space and small positive times.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

/-- Polynomial local energy bounds give integrability on the space-time
product all the way down to time zero. -/
theorem integrable_prod_shortTime_heatGradConv {d : ℕ} {F : Vec d → ℝ}
    (hFm : Measurable F) {M R₀ : ℝ} (hM : 0 ≤ M) (hR₀ : 0 < R₀)
    (hgrowth : ∀ R : ℝ, R₀ ≤ R → ∫⁻ y in ball 0 R, ‖F y‖ₑ ^ 2 ≤ ENNReal.ofReal (M * R ^ d))
    (i : Fin d) {r T : ℝ} (hr : R₀ ≤ r) (hT : 0 < T) (hTr : T ≤ r ^ 2) :
    Integrable (fun p : Vec d × ℝ => heatGradConv p.2 i F p.1)
      ((volume.restrict (ball 0 r)).prod (volume.restrict (Ioc 0 T))) := by
  let μ : Measure (Vec d) := volume.restrict (ball 0 r)
  let ν : Measure ℝ := volume.restrict (Ioc 0 T)
  let G : Vec d × ℝ → ℝ := fun p => heatGradConv p.2 i F p.1
  let A : Vec d → ENNReal := fun x => ∫⁻ t, ‖G (x, t)‖ₑ ∂ν
  have hm : Measurable G := by
    simp only [G, heatGradConv_eq_kernel]
    exact (stronglyMeasurable_heatGradKernelConv i hFm).measurable.comp measurable_swap
  have hA : Measurable A := hm.enorm.lintegral_prod_right'
  have hsq : (∫⁻ x, A x ^ 2 ∂μ) < ∞ :=
    lt_of_le_of_lt
      (lintegral_heatGradConv_time_sq_le hFm hM hR₀ hgrowth i hr hT hTr)
      ENNReal.ofReal_lt_top
  have hμ : μ univ < ∞ := by
    simpa only [μ, Measure.restrict_apply_univ] using volume_ball_zero_lt_top (d := d) r
  have ha : (∫⁻ x, A x ∂μ) < ∞ := calc
    _ ≤ ∫⁻ x, A x ^ 2 + 1 ∂μ := by
      apply lintegral_mono
      intro x
      change A x ≤ A x ^ 2 + 1
      by_cases h : A x ≤ 1
      · exact h.trans (le_add_of_nonneg_left zero_le)
      · rw [pow_two]
        exact (le_mul_of_one_le_right zero_le (le_of_not_ge h)).trans
          (le_add_of_nonneg_right zero_le_one)
    _ = (∫⁻ x, A x ^ 2 ∂μ) + μ univ := by
      rw [lintegral_add_left (hA.pow_const 2), lintegral_const, one_mul]
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨hsq, hμ⟩
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hm.enorm.aemeasurable]
  exact ha

end QSH
