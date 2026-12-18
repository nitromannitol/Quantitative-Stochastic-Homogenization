import Mathlib
import Homogenization.Ambient.Basic
import Homogenization.Probability.RandomField
import Homogenization.Sobolev.H1.OriginCubeSymmetry
import PDEFoundation.Ambient.Basic
import PDEFoundation.Sobolev.H1.GradientProjection
import PDEFoundation.Sobolev.W1p.ZeroBoundary
import PDEFoundation.Sobolev.WeakDerivative
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.AppB.DefinitionB3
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
# Restated from `QuantitativeStochasticHomogenization.AppB.DefinitionB4`

The declarations of the module `QuantitativeStochasticHomogenization.AppB.DefinitionB4` that the
challenge statements use, copied from the library source with their context. This file imports
Mathlib, modules of the dependencies CoarseGraining and EllipticRegularityLean, and other files of
this folder.
-/

open MeasureTheory Set

open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The norm of `W^{α,q}(U)` of a test function, every order `α`** (Definition B.3, frozen):
(B.1) `wkpNorm U q α` if `α ∈ ℕ`, and (B.3) `fractionalSobolevNormOn ⌊α⌋ (α − ⌊α⌋) q U`
otherwise, of the family `l ↦ ∂_l g` of classical derivatives along lists of coordinates. -/
def sobolevTestNormOn (α : ℝ) (q : ℝ≥0∞) (U : Set (Vec d)) (g : Vec d → ℝ) : ℝ≥0∞ :=
  if α = (⌊α⌋₊ : ℝ) then wkpNorm U q ⌊α⌋₊ (fun l => listDerivative l g)
  else fractionalSobolevNormOn ⌊α⌋₊ (α - ⌊α⌋₊) q U (fun l => listDerivative l g)

/-- **The norm (B.4) of `W^{-α,p}(U)`** (p. 467) of a distribution `h` on `U`: the supremum
of `|h g|` over the tests `g` of `U` with `‖g‖_{W^{α,p'}(U)} ≤ 1`, `p' = p.conjExponent`. -/
def negativeSobolevNormOn (α : ℝ) (p : ℝ≥0∞) (U : Set (Vec d))
    (h : PDE.WeakTestFunction U →ₗ[ℝ] ℝ) : ℝ≥0∞ :=
  ⨆ g : {g : PDE.WeakTestFunction U // sobolevTestNormOn α p.conjExponent U g.toFun ≤ 1},
    ENNReal.ofReal |h g.1|

end QSH
