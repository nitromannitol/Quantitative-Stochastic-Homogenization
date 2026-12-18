import Mathlib
import Homogenization.Ambient.Basic
import Homogenization.Probability.RandomField
import Homogenization.Sobolev.H1.OriginCubeSymmetry
import PDEFoundation.Ambient.Basic
import PDEFoundation.Sobolev.H1.GradientProjection
import PDEFoundation.Sobolev.W1p.ZeroBoundary
import PDEFoundation.Sobolev.WeakDerivative
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch03.Sec03HigherOrderRegularityAndLiouville
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch03.Sec04FirstOrderCorrectors
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch04.Opening
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch04.Sec01EnergyQuantityJ1
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch05.Sec02.VectorWhiteNoise
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch05.Sec04.Proposition525Steps
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch05.Sec04.QuadraticFormWhiteNoise
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch05.Sec05.CorrectorGFF`

The declarations of the module `QuantitativeStochasticHomogenization.Ch05.Sec05.CorrectorGFF` that
the challenge statements use, copied from the library source with their context. This file imports
Mathlib, modules of the dependencies CoarseGraining and EllipticRegularityLean, and other files of
this folder.
-/

open MeasureTheory ProbabilityTheory

open scoped RealInnerProductSpace

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `V(G, e) = W(L_e G)` (Section 5.5, before (5.126)): `L_e` has the entries
`½ (c(e_j + e, ā e_j) - c(e_j - e, ā e_j))` with `c = quadCoeff`. -/
def correctorNoiseMap (A : Mat d) (e : Vec d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin ((d + d) * (d + d))) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin fun l j =>
    (1 / 2 : ℝ) * ((quadCoeff (unitVector j + e) (A.mulVec (unitVector j))).ofLp l -
      (quadCoeff (unitVector j - e) (A.mulVec (unitVector j))).ofLp l))

end QSH
