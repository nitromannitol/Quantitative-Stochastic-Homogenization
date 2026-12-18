import Mathlib
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch04.Opening`

The declarations of the module `QuantitativeStochasticHomogenization.Ch04.Opening` that the
challenge statements use, copied from the library source with their context. This file imports
Mathlib, modules of the dependencies CoarseGraining and EllipticRegularityLean, and other files of
this folder.
-/

noncomputable section

namespace QSH

/-- The heat kernel `(4πt)^{-d/2} exp(-|x|²/(4t))`. -/
def euclideanHeatKernel {d : ℕ} (t : ℝ) (x : Vec d) : ℝ :=
  (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-(euclideanSq x) / (4 * t))

/-- **The mask `Φ_{z,r}`**, (4.1): `Φ_{z,r}(x) = Φ(r², x - z)`. -/
def heatKernel {d : ℕ} (z : Vec d) (r : ℝ) (x : Vec d) : ℝ :=
  euclideanHeatKernel (r ^ 2) (x - z)

end QSH
