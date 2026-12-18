import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Real.Pointwise
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basic

/-!
# Restated from `PDEFoundation.Geometry.Domain`

The declarations of the module `PDEFoundation.Geometry.Domain` that the challenge statements use,
copied from the EllipticRegularityLean source with their context. This file imports only Mathlib and
other vocabulary files.
-/

section
open scoped Pointwise

namespace PDE

/-- Coordinatewise boundedness. -/
def IsBoundedDomain {d : ℕ} (U : Set (Vec d)) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ x ∈ U, ∀ i, |x i| ≤ R

end PDE
