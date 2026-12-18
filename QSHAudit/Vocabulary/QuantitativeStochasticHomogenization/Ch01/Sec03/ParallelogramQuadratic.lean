import Mathlib
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch01.Sec03.ParallelogramQuadratic`

The declarations of the module
`QuantitativeStochasticHomogenization.Ch01.Sec03.ParallelogramQuadratic` that the challenge
statements use, copied from the library source with their context. This file imports only Mathlib
and other vocabulary files.
-/

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The polarization `B(x, y) = (L(x + y) - L(x - y))/4` of a function `L`. -/
def polarization (L : Vec d → ℝ) (x y : Vec d) : ℝ :=
  (L (x + y) - L (x - y)) / 4

end QSH
