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
# Restated from `QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526`

The declarations of the module `QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem526` that the
challenge statements use, copied from the library source with their context. This file imports
Mathlib, modules of the dependencies CoarseGraining and EllipticRegularityLean, and other files of
this folder.
-/

open MeasureTheory ProbabilityTheory Filter Topology Function

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The left side of (5.77):
`r^{d/2} ∫ f(x) (J₁(Φ_{rx,r^η}, p, q) - E[J₁(Φ_{rx,r^η}, p, q)]) dx`. -/
def j1WeightedFluctuation (P : Measure (CoefficientField d Λ)) (η r : ℝ) (f : Vec d → ℝ)
    (p q : Vec d) (a : CoefficientField d Λ) : ℝ :=
  r ^ ((d : ℝ) / 2) *
    ∫ x, f x * (J1Heat a (r • x) (r ^ η) p q - ∫ a', J1Heat a' (r • x) (r ^ η) p q ∂P)

/-- The left side of (5.78): `r^{d/2} (J₁(Φ_{rz,r}, p, q) - E[J₁(Φ_{rz,r}, p, q)])`. -/
def j1PointFluctuation (P : Measure (CoefficientField d Λ)) (r : ℝ) (z p q : Vec d)
    (a : CoefficientField d Λ) : ℝ :=
  r ^ ((d : ℝ) / 2) * (J1Heat a (r • z) r p q - ∫ a', J1Heat a' (r • z) r p q ∂P)

universe u

end QSH
