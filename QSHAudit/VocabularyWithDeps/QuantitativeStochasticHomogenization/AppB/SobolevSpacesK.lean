import Mathlib
import PDEFoundation.Ambient.Basic
import PDEFoundation.Sobolev.W1p.ZeroBoundary
import PDEFoundation.Sobolev.WeakDerivative
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.AppB.SobolevSpacesK`

The declarations of the module `QuantitativeStochasticHomogenization.AppB.SobolevSpacesK` that the
challenge statements use, copied from the library source with their context. This file imports
Mathlib, modules of the dependencies CoarseGraining and EllipticRegularityLean, and other files of
this folder.
-/

open MeasureTheory Filter

open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `∂_{l₁} ⋯ ∂_{l_m} φ` (classical derivatives) for a list `l` of coordinates. -/
def listDerivative (l : List (Fin d)) (φ : Vec d → ℝ) : Vec d → ℝ :=
  l.foldr (fun i f => coordinateDerivative i f) φ

/-- The norm (B.1), `Σ_{|l| ≤ k} ‖g l‖_{L^p(U)}` (over lists of coordinates). -/
def wkpNorm (U : Set (Vec d)) (p : ℝ≥0∞) (k : ℕ) (g : List (Fin d) → Vec d → ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d, eLpNorm (g (List.ofFn w)) p (volume.restrict U)

variable {U : Set (Vec d)} {p : ℝ≥0∞}

end QSH
