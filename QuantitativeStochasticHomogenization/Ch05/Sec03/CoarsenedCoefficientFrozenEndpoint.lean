import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientUnitEllipticity

/-! The weak-ellipticity form of frozen input E5, by Lemma 5.24 at s=1. -/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace QSH

theorem coarsenedCoefficientEstimates_of_one_le :
    ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ →
      ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ (z : Vec d) (r : ℝ), 1 ≤ r →
        AEOsBound P (fun a => matrixSize (coarsenedCoefficient a S.homogenized z r)) 1
          (C * r ^ (-(d : ℝ) / 2)) ∧
        AEOsBound P (fun a => coarseFluxDefect a S.homogenized z r) (1 / 2) (C * r ^ (-(d : ℝ))) :=
  fun d hd Λ hΛ => lemma_5_24_of_one_le hd hΛ (s := 1) zero_lt_one (by norm_num)

end QSH
