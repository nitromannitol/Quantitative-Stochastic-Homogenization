import Mathlib
import PDEFoundation.Ambient.Basic
import PDEFoundation.Sobolev.W1p.ZeroBoundary
import PDEFoundation.Sobolev.WeakDerivative
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch04.Opening
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch06.Sec02.Statements`

The declarations of the module `QuantitativeStochasticHomogenization.Ch06.Sec02.Statements` that the
challenge statements use, copied from the library source with their context. This file imports
Mathlib, modules of the dependencies CoarseGraining and EllipticRegularityLean, and other files of
this folder.
-/

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **The fractional seminorm** `[g]_{W^{α,p}(U)}` of (B.2) for `α ∈ (0, 1)`:
`((1 - α) ∫_U ∫_U |g(x) - g(y)|^p / |x - y|^{d + αp} dx dy)^{1/p}`, and for `p = ∞` the essential
supremum of `|g(x) - g(y)| / |x - y|^α`. -/
def fractionalSeminormOn (α : ℝ) (p : ℝ≥0∞) (U : Set (Vec d)) (g : Vec d → ℝ) : ℝ≥0∞ :=
  if p = ⊤ then
    essSup (fun q : Vec d × Vec d =>
      ENNReal.ofReal (|g q.1 - g q.2| / euclideanNorm (q.1 - q.2) ^ α))
      ((volume.restrict U).prod (volume.restrict U))
  else
    (ENNReal.ofReal (1 - α) * ∫⁻ x in U, ∫⁻ y in U,
      ENNReal.ofReal (|g x - g y| ^ p.toReal /
        euclideanNorm (x - y) ^ ((d : ℝ) + α * p.toReal))) ^ (1 / p.toReal)

end QSH
