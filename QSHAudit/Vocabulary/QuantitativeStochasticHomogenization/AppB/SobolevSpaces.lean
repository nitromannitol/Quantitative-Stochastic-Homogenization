import Mathlib
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basic
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basis
import QSHAudit.Vocabulary.PDEFoundation.Geometry.ConvexDomain
import QSHAudit.Vocabulary.PDEFoundation.Geometry.Domain
import QSHAudit.Vocabulary.PDEFoundation.Measure.RestrictedVolume
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.W1p.Basic
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.WeakDerivative
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.AppB.SobolevSpaces`

The declarations of the module `QuantitativeStochasticHomogenization.AppB.SobolevSpaces` that the
challenge statements use, copied from the library source with their context. This file imports only
Mathlib and other vocabulary files.
-/

open MeasureTheory Filter

open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `u ∈ W^{1,p}(U)` with weak gradient `g` (Definition B.2, `k = 1`). -/
def IsW1p (U : Set (Vec d)) (p : ℝ≥0∞) (u : Vec d → ℝ) (g : Vec d → Vec d) : Prop :=
  MemLp u p (volume.restrict U) ∧ MemLp g p (volume.restrict U) ∧ HasWeakGradient U u g

end QSH
