import Mathlib
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch03.Sec04.FrobeniusNorm`

The declarations of the module `QuantitativeStochasticHomogenization.Ch03.Sec04.FrobeniusNorm` that
the challenge statements use, copied from the library source with their context. This file imports
only Mathlib and other vocabulary files.
-/

open scoped BigOperators

namespace QSH

/-- Sum of squares of every matrix entry. -/
def frobeniusSq {d : ℕ} (A : Mat d) : ℝ := ∑ i, ∑ j, A i j * A i j

/-- Euclidean (Frobenius) norm of a matrix, with no new matrix norm instance. -/
noncomputable def frobeniusNorm {d : ℕ} (A : Mat d) : ℝ := Real.sqrt (frobeniusSq A)

end QSH
