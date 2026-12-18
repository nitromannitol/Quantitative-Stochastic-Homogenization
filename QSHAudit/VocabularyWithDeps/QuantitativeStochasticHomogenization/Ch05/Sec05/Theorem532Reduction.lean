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
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Reduction`

The declarations of the module `QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Reduction`
that the challenge statements use, copied from the library source with their context. This file
imports Mathlib, modules of the dependencies CoarseGraining and EllipticRegularityLean, and other
files of this folder.
-/

open MeasureTheory Filter Module

open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The left side of (5.137): `r^{d/2} ∫ F(x)·∇φ_e(rx) dx`. -/
def correctorFluctuation {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)
    (e : Vec d) (r : ℝ) (F : Vec d → Vec d) (a : CoefficientField d Λ) : ℝ :=
  r ^ ((d : ℝ) / 2) * ∫ x, dot (F x) ((S.corrector e).grad a (r • x))

end QSH
