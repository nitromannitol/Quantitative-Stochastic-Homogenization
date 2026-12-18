import QuantitativeStochasticHomogenization.Ch10.Sec03.Theorem1011

/-!
# Theorem 10.11: the proof

Proves the statement of `Challenge.lean` by the library theorem `QSH.theorem_10_11`.
-/

open MeasureTheory Filter ProbabilityTheory

noncomputable section

namespace QSH

open _root_.Homogenization (BlockVec BlockMat BlockCoord blockVecDot blockMatVecMul blockBasis
  ofFullBlockMat toFullBlockMat)

open _root_.Homogenization.Book.Ch02 (Domain)

variable {d : ℕ} {Λ : ℝ}

theorem _root_.QSHAudit.Theorem10_11.theorem_10_11 (d : ℕ) (Λ : ℝ) : theorem_10_11_statement d Λ :=
  QSH.theorem_10_11 d Λ

end QSH
end
