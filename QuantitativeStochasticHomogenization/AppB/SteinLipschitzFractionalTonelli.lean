import QuantitativeStochasticHomogenization.Ch06.Sec02.SingularIntegrals
import QuantitativeStochasticHomogenization.AppD.LiftingSchurTest
import QuantitativeStochasticHomogenization.Front.BallBasics

/-!
# Averaged fractional difference estimates

Convert a difference estimate localized to pairs at distance at most L times
the translation length into the Gagliardo kernel, by Tonelli and the existing
radial power integral. The positive order s here will be d+σp.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace QSH.SteinLipschitz

variable {d : ℕ}

def averageDifferenceKernel (L s : ℝ) (v : Vec d) (q : Vec d × Vec d) : ℝ≥0∞ :=
  if euclideanNorm (q.1 - q.2) ≤ L * euclideanNorm v then
    ENNReal.ofReal (euclideanNorm v ^ (-(d : ℝ) - s)) else 0

/-- Integrating the averaging kernel over all translation vectors gives the
fractional difference kernel on the pair variable. A vanishing difference on
the diagonal suffices even without separately removing that null set. -/
theorem exists_averageDifferenceKernel_integral_le (hd : 0 < d) {L s : ℝ}
    (hL : 0 < L) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Vec d × Vec d → ℝ≥0∞), Measurable A →
      (∀ x, A (x,x) = 0) →
      (∫⁻ v : Vec d, ∫⁻ q : Vec d × Vec d,
        averageDifferenceKernel L s v q * A q ∂(volume.prod volume)) ≤
      ENNReal.ofReal C * ∫⁻ q : Vec d × Vec d,
        ENNReal.ofReal (euclideanNorm (q.1-q.2) ^ (-s)) * A q ∂(volume.prod volume) := by
  obtain ⟨c,hc,hb⟩ := exists_lintegral_rpow_ge_le (d := d) hd hs
  refine ⟨c * L ^ s, mul_pos hc (Real.rpow_pos_of_pos hL _), fun A hA hA0 => ?_⟩
  have hm : Measurable (Function.uncurry (averageDifferenceKernel (d := d) L s)) := by
    unfold averageDifferenceKernel Function.uncurry
    apply Measurable.ite
    · exact measurableSet_le (euclideanNorm_continuous.measurable.comp
        ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)))
        (measurable_const.mul (euclideanNorm_continuous.measurable.comp measurable_fst))
    · exact ENNReal.measurable_ofReal.comp
        ((euclideanNorm_continuous.measurable.comp measurable_fst).pow_const _)
    · exact measurable_const
  rw [lintegral_lintegral_swap (hm.mul (hA.comp measurable_snd)).aemeasurable]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun q => ?_
  rcases q with ⟨x,y⟩
  by_cases hxy : x = y
  · subst y
    simp [hA0]
  · have hr : 0 < euclideanNorm (x-y) := by
      refine lt_of_le_of_ne (zero_le_euclideanNorm _) ?_
      intro h
      exact hxy (sub_eq_zero.mp (eq_zero_of_euclideanNorm_eq_zero h.symm))
    have hS : MeasurableSet {v : Vec d | euclideanNorm (x-y) / L ≤ euclideanNorm v} :=
      measurableSet_le measurable_const euclideanNorm_continuous.measurable
    have he : (fun v => averageDifferenceKernel L s v (x,y)) =
        {v : Vec d | euclideanNorm (x-y) / L ≤ euclideanNorm v}.indicator
          (fun v => ENNReal.ofReal (euclideanNorm v ^ (-(d : ℝ) - s))) := by
      funext v
      simp only [averageDifferenceKernel, indicator_apply, mem_ofPred_eq,
        div_le_iff₀ hL, mul_comm L]
    have hKv : Measurable (fun v => averageDifferenceKernel L s v (x,y)) :=
      hm.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_mul_const _ hKv, he, lintegral_indicator hS]
    refine (mul_le_mul_left (hb _ (div_pos hr hL)) _).trans_eq ?_
    rw [Real.div_rpow hr.le hL.le, Real.rpow_neg hL.le, div_inv_eq_mul]
    rw [show c * (euclideanNorm (x-y) ^ (-s) * L ^ s) =
        (c * L ^ s) * euclideanNorm (x-y) ^ (-s) by ring,
      ENNReal.ofReal_mul (mul_nonneg hc.le (Real.rpow_nonneg hL.le _)), mul_assoc]

end QSH.SteinLipschitz
