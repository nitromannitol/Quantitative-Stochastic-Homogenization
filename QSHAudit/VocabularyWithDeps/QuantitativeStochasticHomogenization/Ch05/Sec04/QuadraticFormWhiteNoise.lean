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
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch05.Sec04.QuadraticFormWhiteNoise`

The declarations of the module
`QuantitativeStochasticHomogenization.Ch05.Sec04.QuadraticFormWhiteNoise` that the challenge
statements use, copied from the library source with their context. This file imports Mathlib,
modules of the dependencies CoarseGraining and EllipticRegularityLean, and other files of this
folder.
-/

open MeasureTheory ProbabilityTheory Filter Complex

open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The `(2d)²` entries of a `2d × 2d` matrix, as `Fin ((d + d) * (d + d))`. -/
def quadIndex (k : Fin ((d + d) * (d + d))) : Fin (d + d) × Fin (d + d) :=
  finProdFinEquiv.symm k

/-- The covariance matrix of the entries `(Q_{ij})` of a Gaussian quadratic form (centred). -/
def quadFormCovariance (μ : ProbabilityMeasure (Fin (d + d) → Fin (d + d) → ℝ)) :
    Matrix (Fin ((d + d) * (d + d))) (Fin ((d + d) * (d + d))) ℝ := fun k l =>
  ∫ M, M (quadIndex k).1 (quadIndex k).2 * M (quadIndex l).1 (quadIndex l).2
    ∂(μ : Measure (Fin (d + d) → Fin (d + d) → ℝ))

/-- The coefficients `(½ v_i v_j)_{ij}`, `v = (p, q)`, so that
`W(·, p, q) = Σ_{ij} ½ v_i v_j W_{ij}` (5.75). -/
def quadCoeff (p q : Vec d) : EuclideanSpace ℝ (Fin ((d + d) * (d + d))) :=
  WithLp.toLp 2 fun k => (1 / 2 : ℝ) * pairVec p q (quadIndex k).1 * pairVec p q (quadIndex k).2

/-- The vector test `f ⊗ (½ v_i v_j)_{ij}`: for a vector white noise `W`,
`W (quadNoiseTest f p q)` is `∫ f(x) W(x, p, q) dx` of (5.76). -/
def quadNoiseTest (f : Lp ℝ 2 (volume : Measure (Vec d))) (p q : Vec d) :
    Lp (EuclideanSpace ℝ (Fin ((d + d) * (d + d)))) 2 (volume : Measure (Vec d)) :=
  (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (quadCoeff p q)).compLp f

end QSH
