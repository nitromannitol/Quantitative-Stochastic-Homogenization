import Mathlib
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch04.Opening
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelConvolution`

The declarations of the module
`QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelConvolution` that the challenge
statements use, copied from the library source with their context. This file imports only Mathlib
and other vocabulary files.
-/

open MeasureTheory Filter

open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Heat smoothing of a spatial kernel, with its actual initial value at time zero. -/
def heatKernelConvolution (t : ℝ) (K : Vec d → ℝ) (y : Vec d) : ℝ :=
  if t = 0 then K y else ∫ x, K x * euclideanHeatKernel t (x - y)

end QSH
