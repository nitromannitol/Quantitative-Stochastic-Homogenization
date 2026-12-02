import QuantitativeStochasticHomogenization.Ch05.Sec02.DyadicCells
import QuantitativeStochasticHomogenization.Ch05.Sec02.CountableCellProjection

/-!
# Dyadic projections of white noise

At each scale the half-open dyadic cells give a step-function projection in L².
Evaluating white noise on the projection yields the variance in (5.29).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace QSH.WhiteNoise

private theorem volume_dyadicCell_ne_top {d : ℕ} (n : ℤ) (z : Fin d → ℤ) :
    volume (dyadicCell n z) ≠ ∞ := by
  rw [volume_dyadicCell]
  exact ENNReal.ofReal_ne_top

private theorem volume_dyadicCell_ne_zero {d : ℕ} (n : ℤ) (z : Fin d → ℤ) :
    volume (dyadicCell n z) ≠ 0 := by
  rw [volume_dyadicCell]
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

/-- The dyadic projection has a convergent L² series, and white noise evaluated on it has
the cell-average variance of (5.29). -/
theorem exists_hasSum_dyadicProjection_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P] (v : ℝ≥0)
    (W : Lp ℝ 2 (volume : Measure (Fin d → ℝ)) → Ω → ℝ)
    (hW : IsScalarWhiteNoise d P v W) (n : ℤ)
    (f : Lp ℝ 2 (volume : Measure (Fin d → ℝ))) :
    ∃ g : Lp ℝ 2 (volume : Measure (Fin d → ℝ)),
      (∀ z : Fin d → ℤ, IntegrableOn f (dyadicCell n z) volume) ∧
      HasSum (fun z : Fin d → ℤ => indicatorConstLp 2 (measurableSet_dyadicCell n z)
        (volume_dyadicCell_ne_top n z) (⨍ x in dyadicCell n z, f x ∂volume)) g ∧
      Summable (fun z : Fin d → ℤ => ((2 : ℝ) ^ (-n)) ^ d *
        (⨍ x in dyadicCell n z, f x ∂volume) ^ 2) ∧
      P.map (W g) = gaussianReal 0 (v * Real.toNNReal
        (∑' z : Fin d → ℤ, ((2 : ℝ) ^ (-n)) ^ d *
          (⨍ x in dyadicCell n z, f x ∂volume) ^ 2)) := by
  have hvol (z : Fin d → ℤ) : volume.real (dyadicCell n z) = ((2 : ℝ) ^ (-n)) ^ d := by
    rw [measureReal_def, volume_dyadicCell, ENNReal.toReal_ofReal (by positivity)]
  simpa only [hvol] using exists_hasSum_cellProjection_gaussian (dyadicCell n)
    (measurableSet_dyadicCell n) (volume_dyadicCell_ne_top n) (volume_dyadicCell_ne_zero n)
    (pairwise_disjoint_dyadicCell n) P v W hW f

end QSH.WhiteNoise
