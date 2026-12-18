import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import QSHAudit.Vocabulary.Homogenization.Ambient.Basic
import QSHAudit.Vocabulary.Homogenization.Ambient.BlockMatrix

/-!
# Restated from `Homogenization.Sobolev.L2Ambient`

The declarations of the module `Homogenization.Sobolev.L2Ambient` that the challenge statements use,
copied from the CoarseGraining source with their context. This file imports only Mathlib and other
vocabulary files.
-/

section
namespace Homogenization

/-- The restricted Lebesgue measure on a domain `U ⊆ \R^d`. -/
noncomputable abbrev volumeMeasureOn {d : ℕ} (U : Set (Vec d)) :=
  MeasureTheory.volume.restrict U

/-- Scalar-valued `L²(U)` with respect to restricted Lebesgue measure. -/
noncomputable abbrev ScalarL2 {d : ℕ} (U : Set (Vec d)) :=
  MeasureTheory.Lp ℝ 2 (volumeMeasureOn U)

/-- Predicate-level vector `L²` membership on `U`. -/
noncomputable abbrev MemVectorL2 {d : ℕ} (U : Set (Vec d)) (f : Vec d → Vec d) : Prop :=
  MeasureTheory.MemLp f 2 (volumeMeasureOn U)

end Homogenization
