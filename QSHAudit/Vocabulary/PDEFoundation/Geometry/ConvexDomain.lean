import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Real.Pointwise
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basic
import QSHAudit.Vocabulary.PDEFoundation.Geometry.Domain

/-!
# Restated from `PDEFoundation.Geometry.ConvexDomain`

The declarations of the module `PDEFoundation.Geometry.ConvexDomain` that the challenge statements
use, copied from the EllipticRegularityLean source with their context. This file imports only
Mathlib and other vocabulary files.
-/

section
open scoped Pointwise

namespace PDE

/-- Bounded open convex sets in the native ambient space.

This predicate does not encode nonemptiness. Results involving an integral mean add a
nonemptiness or positive-volume hypothesis at their theorem boundary. -/
def IsOpenBoundedConvexDomain {d : ℕ}
    (U : Set (Vec d)) : Prop :=
  IsOpen U ∧ IsBoundedDomain U ∧ Convex ℝ U

end PDE
