import QuantitativeStochasticHomogenization.Ch08.Sec04.Theorem812UniformScale

/-!
# Theorem 8.12: the proof

Proves the statement of `Challenge.lean` by the library theorem `QSH.theorem_8_12`.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

theorem _root_.QSHAudit.Theorem8_12.theorem_8_12 {s : ℝ} : theorem_8_12_statement d Λ s :=
  QSH.theorem_8_12

end QSH
end
