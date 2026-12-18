import QuantitativeStochasticHomogenization.Ch02.Sec01.Theorem24

/-!
# Theorem 2.4: the proof

Proves the statement of `Challenge.lean` by the library theorem `QSH.theorem_2_4`.
-/

open MeasureTheory Filter Set

open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

theorem _root_.QSHAudit.Theorem2_4.theorem_2_4 (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ n : ℕ,
        OsBound P (fun a =>
          frobeniusNorm (coarseMatrix a (triadicCube d n) - homogenizedMatrix P) +
            frobeniusNorm (coarseDualMatrix a (triadicCube d n) - homogenizedMatrix P) -
            C * (3 : ℝ) ^ (-((n : ℝ) * α * ((d : ℝ) - s)))) 1 (C * (3 : ℝ) ^ (-((n : ℝ) * s))) :=
  QSH.theorem_2_4 hd hΛ

end QSH
end
