import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import QSHAudit.Vocabulary.Homogenization.Ambient.Basic

/-!
# Restated from `Homogenization.Geometry.Domain`

The declarations of the module `Homogenization.Geometry.Domain` that the challenge statements use,
copied from the CoarseGraining source with their context. This file imports only Mathlib and other
vocabulary files.
-/

section
namespace Homogenization

def IsBoundedDomain {d : ℕ} (U : Set (Vec d)) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ x ∈ U, ∀ i, |x i| ≤ R

end Homogenization
