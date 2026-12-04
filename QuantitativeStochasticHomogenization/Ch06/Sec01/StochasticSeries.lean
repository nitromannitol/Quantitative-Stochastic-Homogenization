import QuantitativeStochasticHomogenization.AppA.OsNotation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Stretched-exponential bounds for countable sums

The integral estimate for the counting measure gives summability and a
stretched-exponential bound with the sum of the individual scales.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

/-- Nonnegative random variables with summable scales have an almost surely
summable series and the same tail exponent for its sum. -/
theorem osBound_tsum_of_summable_scale {Ω ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    {P : Measure Ω} [SFinite P] {X : ι → Ω → ℝ} {θ : ι → ℝ} {s : ℝ}
    (hs : 1 ≤ s) (hX0 : ∀ i a, 0 ≤ X i a) (hθ : Summable θ)
    (hθpos : 0 < ∑' i, θ i) (hX : ∀ i, OsBound P (X i) s (θ i)) :
    (∀ᵐ a ∂P, Summable (fun i => X i a)) ∧
      OsBound P (fun a => ∑' i, X i a) s (∑' i, θ i) := by
  have hθi : Integrable θ Measure.count := by
    apply integrable_count_iff.mpr
    simpa only [Real.norm_eq_abs, abs_of_pos (hX _).scale_pos] using hθ
  have integral_eq_tsum {f : ι → ℝ} (hf : Integrable f Measure.count) :
      (∫ i, f i ∂Measure.count) = ∑' i, f i := by
    rw [integral_countable hf]
    simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  have hXm : Measurable (Function.uncurry X) :=
    measurable_from_prod_countable_right fun i => (hX i).1
  obtain ⟨hInt, hBound⟩ := osBound_integral hs hXm hX0 (measurable_of_countable θ) hθi
    (by rwa [integral_eq_tsum hθi]) hX
  refine ⟨hInt.mono fun a ha => ?_, ?_⟩
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (hX0 _ a)] using
      (integrable_count_iff.mp ha)
  · rw [integral_eq_tsum hθi] at hBound
    apply hBound.of_le_ae (Measurable.tsum fun i => (hX i).1)
    filter_upwards [hInt] with a ha
    rw [integral_eq_tsum ha]

end QSH
