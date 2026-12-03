import QuantitativeStochasticHomogenization.Ch05.Sec02.DyadicHaarOscillation
import QuantitativeStochasticHomogenization.AppD.HeatKernelOscillation

/-!
# Haar pairings with the heat kernel

A nonconstant Haar function on a cell no larger than the heat scale gains one
side length in its pairing with a translated heat kernel.
-/

open MeasureTheory
open scoped NNReal

noncomputable section

namespace QSH.WhiteNoise

private theorem heatKernel_oscillation_on_dyadicCell {d : ℕ} (n : ℤ) (z : Fin d → ℤ)
    {t : ℝ} (ht : 0 < t) (hs : (2 : ℝ) ^ (-n) ≤ Real.sqrt t) (y : Vec d) :
    ∀ x ∈ dyadicCell n z,
      |euclideanHeatKernel t (x - y) -
        euclideanHeatKernel t ((fun i => (2 : ℝ) ^ (-n) * (z i : ℝ)) - y)| ≤
      heatKernelOscillationConst d * (2 : ℝ) ^ (-n) / Real.sqrt t *
        euclideanHeatKernel (4 * t) ((fun i => (2 : ℝ) ^ (-n) * (z i : ℝ)) - y) := by
  intro x hx
  have hdist := norm_sub_dyadicCell_lowerCorner_le n z hx
  have hK := euclideanHeatKernel_nonneg (d := d) (t := 4 * t) (by positivity)
    ((fun i => (2 : ℝ) ^ (-n) * (z i : ℝ)) - y)
  exact (abs_heatKernel_sub_le_of_dist_le_sqrt ht _ x y (hdist.trans hs)).trans
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdist (heatKernelOscillationConst_nonneg d))
        (Real.sqrt_nonneg t)) hK)

private theorem heatKernel_translated_aestronglyMeasurable {d : ℕ} (n : ℤ)
    (z : Fin d → ℤ) (t : ℝ) (y : Vec d) :
    AEStronglyMeasurable (fun x => euclideanHeatKernel t (x - y))
      (volume.restrict (dyadicCell n z)) :=
  ((contDiff_euclideanHeatKernel_top t).continuous.comp
    (continuous_id.sub continuous_const)).aestronglyMeasurable.mono_measure Measure.restrict_le_self

/-- A Haar representative times a translated heat kernel is globally integrable. -/
theorem integrable_dyadicHaar_mul_heatKernel {d : ℕ} (n : ℤ) (z : Fin d → ℤ)
    (m : Fin d → Fin 2) {t : ℝ} (ht : 0 < t)
    (hs : (2 : ℝ) ^ (-n) ≤ Real.sqrt t) (y : Vec d) :
    Integrable (fun x => dyadicHaar n z m x * euclideanHeatKernel t (x - y)) volume := by
  let D : ℝ≥0 := ⟨heatKernelOscillationConst d * (2 : ℝ) ^ (-n) / Real.sqrt t *
    euclideanHeatKernel (4 * t) ((fun i => (2 : ℝ) ^ (-n) * (z i : ℝ)) - y),
    mul_nonneg (div_nonneg (mul_nonneg (heatKernelOscillationConst_nonneg d) (by positivity))
      (Real.sqrt_nonneg t)) (euclideanHeatKernel_nonneg (by positivity) _)⟩
  exact integrable_dyadicHaar_mul_of_oscillation n z m D _
    (heatKernel_translated_aestronglyMeasurable n z t y)
    (heatKernel_oscillation_on_dyadicCell n z ht hs y)

/-- A nonconstant Haar pairing with the heat kernel gains the cell side length. -/
theorem abs_integral_dyadicHaar_mul_heatKernel_le {d : ℕ} (n : ℤ) (z : Fin d → ℤ)
    {m : Fin d → Fin 2} (hm : m ≠ 0) {t : ℝ} (ht : 0 < t)
    (hs : (2 : ℝ) ^ (-n) ≤ Real.sqrt t) (y : Vec d) :
    |∫ x, dyadicHaar n z m x * euclideanHeatKernel t (x - y) ∂volume| ≤
      heatKernelOscillationConst d * (2 : ℝ) ^ (-n) / Real.sqrt t *
        euclideanHeatKernel (4 * t) ((fun i => (2 : ℝ) ^ (-n) * (z i : ℝ)) - y) *
        Real.sqrt (volume.real (dyadicCell n z)) := by
  let D : ℝ≥0 := ⟨heatKernelOscillationConst d * (2 : ℝ) ^ (-n) / Real.sqrt t *
    euclideanHeatKernel (4 * t) ((fun i => (2 : ℝ) ^ (-n) * (z i : ℝ)) - y),
    mul_nonneg (div_nonneg (mul_nonneg (heatKernelOscillationConst_nonneg d) (by positivity))
      (Real.sqrt_nonneg t)) (euclideanHeatKernel_nonneg (by positivity) _)⟩
  exact abs_integral_dyadicHaar_mul_le_of_oscillation n z hm D _
    (heatKernel_translated_aestronglyMeasurable n z t y)
    (heatKernel_oscillation_on_dyadicCell n z ht hs y)

end QSH.WhiteNoise
