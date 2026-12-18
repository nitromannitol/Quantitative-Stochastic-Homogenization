import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Constructions
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import QSHAudit.Vocabulary.Homogenization.Ambient.Basic
import QSHAudit.Vocabulary.Homogenization.Geometry.Domain

/-!
# Restated from `Homogenization.Geometry.ConvexDomain`

The declarations of the module `Homogenization.Geometry.ConvexDomain` that the challenge statements
use, copied from the CoarseGraining source with their context. This file imports only Mathlib and
other vocabulary files.
-/

section
namespace Homogenization

/-- Bounded open convex domains in the ambient space `Vec d = Fin d → ℝ`. -/
def IsOpenBoundedConvexDomain {d : ℕ} (U : Set (Vec d)) : Prop :=
  IsOpen U ∧ IsBoundedDomain U ∧ Convex ℝ U

end Homogenization
