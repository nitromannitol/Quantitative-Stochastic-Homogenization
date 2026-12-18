import Mathlib
import Homogenization.Ambient.Basic
import Homogenization.Probability.RandomField
import Homogenization.Sobolev.H1.OriginCubeSymmetry
import PDEFoundation.Ambient.Basic
import PDEFoundation.Sobolev.H1.GradientProjection
import PDEFoundation.Sobolev.W1p.ZeroBoundary
import PDEFoundation.Sobolev.WeakDerivative
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.AppB.DefinitionB3
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.AppB.DefinitionB4
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.AppB.SobolevSpacesK
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch03.Sec03HigherOrderRegularityAndLiouville
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch03.Sec04FirstOrderCorrectors
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch04.Opening
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch04.Sec01EnergyQuantityJ1
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch05.Sec02.GradientGFF
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch05.Sec02.VectorWhiteNoise
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch05.Sec04.Proposition525Steps
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch05.Sec04.QuadraticFormWhiteNoise
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch05.Sec05.CorrectorGFF
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Ball
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Reduction
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Statement
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Theorem 5.32

Armstrong–Kuusi–Mourrat, Theorem 5.32, as stated in the library by `QSH.theorem_5_32`. The statement
is copied from the library. The definitions of this library that the statement uses are copied into
the files imported above. Those files import Mathlib and the modules of CoarseGraining and
EllipticRegularityLean that hold the remaining definitions, which are used as they are. The proof is
left as `sorry`. `Solution.lean` proves the same statement from the library, and the comparator
checks that the two statements agree, definitions included.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set TopologicalSpace

open scoped ENNReal ContDiff

noncomputable section

namespace QSH

universe u

variable {d : ℕ} {Λ : ℝ}

/-- Theorem 5.32 in its full positive-order range, with the existence of the
versions and the joint convergence in law for every version. -/
theorem _root_.QSHAudit.Theorem5_32.theorem_5_32 : Theorem532Printed.{u} d :=
  sorry

end QSH
end
