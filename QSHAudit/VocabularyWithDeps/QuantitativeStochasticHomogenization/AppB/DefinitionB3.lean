import Mathlib
import Homogenization.Ambient.Basic
import Homogenization.Probability.RandomField
import Homogenization.Sobolev.H1.OriginCubeSymmetry
import PDEFoundation.Ambient.Basic
import PDEFoundation.Sobolev.H1.GradientProjection
import PDEFoundation.Sobolev.W1p.ZeroBoundary
import PDEFoundation.Sobolev.WeakDerivative
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.AppB.SobolevSpacesK
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch03.Sec03HigherOrderRegularityAndLiouville
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch03.Sec04FirstOrderCorrectors
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch04.Opening
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch04.Sec01EnergyQuantityJ1
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.AppB.DefinitionB3`

The declarations of the module `QuantitativeStochasticHomogenization.AppB.DefinitionB3` that the
challenge statements use, copied from the library source with their context. This file imports
Mathlib, modules of the dependencies CoarseGraining and EllipticRegularityLean, and other files of
this folder.
-/

open MeasureTheory Filter

open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The norm (B.3) of `W^{k+α,p}(U)`**: `‖v‖_{W^{k,p}(U)} + Σ_{|l| = k} [g l]_{W^{α,p}(U)}`
for `v = g []` given with its weak derivatives `g l` along lists of coordinates. -/
def fractionalSobolevNormOn (k : ℕ) (α : ℝ) (p : ℝ≥0∞) (U : Set (Vec d))
    (g : List (Fin d) → Vec d → ℝ) : ℝ≥0∞ :=
  wkpNorm U p k g + ∑ w : Fin k → Fin d, fractionalSeminormOn α p U (g (List.ofFn w))

end QSH
