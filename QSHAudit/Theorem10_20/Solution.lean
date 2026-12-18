import QuantitativeStochasticHomogenization.Ch10.Sec04.Theorem1020

/-!
# Theorem 10.20: the proof

Proves the statement of `Challenge.lean` by the library theorem `QSH.theorem_10_20`.
-/

open MeasureTheory

noncomputable section

namespace QSH

theorem _root_.QSHAudit.Theorem10_20.theorem_10_20 (d : ℕ) (Λ : ℝ) : theorem_10_20_statement d Λ :=
  QSH.theorem_10_20 d Λ

end QSH
end
