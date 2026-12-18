import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Function
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Pi
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.ClosedSubmodule
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Constructions
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sets.Opens
import QSHAudit.Vocabulary.Homogenization.Ambient.Basic
import QSHAudit.Vocabulary.Homogenization.Ambient.BlockMatrix
import QSHAudit.Vocabulary.Homogenization.Geometry.ConvexDomain
import QSHAudit.Vocabulary.Homogenization.Geometry.Domain
import QSHAudit.Vocabulary.Homogenization.Sobolev.H1.Definitions
import QSHAudit.Vocabulary.Homogenization.Sobolev.L2Ambient
import QSHAudit.Vocabulary.Homogenization.Sobolev.WeakDerivatives

/-!
# Restated from `Homogenization.Book.Ch01.FieldSpaces`

The declarations of the module `Homogenization.Book.Ch01.FieldSpaces` that the challenge statements
use, copied from the CoarseGraining source with their context. This file imports only Mathlib and
other vocabulary files.
-/

section
namespace Homogenization

namespace Book

namespace Ch01

/-- Representative-level `L²` potential predicate on `U`, stated up to a.e.
equality.  The literal Hilbert-space submodule is `PotentialHilbertL2`. -/
def PotentialFieldOn {d : ℕ} (U : Set (Vec d)) (f : Vec d → Vec d) : Prop :=
  MemVectorL2 U f ∧ ∃ u : H1Function U, f =ᵐ[volumeMeasureOn U] u.grad

/-- Representative-level zero-trace `L²` potential predicate on `U`, stated up
to a.e. equality.  The literal Hilbert-space submodule is
`PotentialZeroTraceHilbertL2`. -/
def PotentialZeroTraceFieldOn {d : ℕ} (U : Set (Vec d))
    (f : Vec d → Vec d) : Prop :=
  MemVectorL2 U f ∧
    ∃ u : H10Function U, f =ᵐ[volumeMeasureOn U] u.toH1Function.grad

/-- Representative-level `L²` solenoidal predicate on `U`. The integral
formulation is a.e.-insensitive once the `L²` representative is fixed; the
literal Hilbert-space submodule is `SolenoidalHilbertL2`. -/
def SolenoidalFieldOn {d : ℕ} (U : Set (Vec d)) (g : Vec d → Vec d) : Prop :=
  MemVectorL2 U g ∧
    ∀ φ : H10Function U,
      ∫ x in U, vecDot (g x) (φ.toH1Function.grad x) ∂MeasureTheory.volume = 0

/-- Representative-level `L²` solenoidal predicate with zero normal trace on
`U`.  The literal Hilbert-space submodule is
`SolenoidalZeroNormalTraceHilbertL2`. -/
def SolenoidalZeroNormalTraceFieldOn {d : ℕ} (U : Set (Vec d))
    (g : Vec d → Vec d) : Prop :=
  MemVectorL2 U g ∧
    ∀ φ : H1Function U,
      ∫ x in U, vecDot (g x) (φ.grad x) ∂MeasureTheory.volume = 0

end Ch01

end Book

end Homogenization
