import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Convergence

/-!
# Theorem 5.32: the proof

Proves the statement of `Challenge.lean` by the library theorem `QSH.theorem_5_32`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace

open scoped ENNReal ContDiff

noncomputable section

namespace QSH

universe u

variable {d : ℕ} {Λ : ℝ}

theorem _root_.QSHAudit.Theorem5_32.theorem_5_32 : Theorem532Printed.{u} d :=
  QSH.theorem_5_32

end QSH
end
