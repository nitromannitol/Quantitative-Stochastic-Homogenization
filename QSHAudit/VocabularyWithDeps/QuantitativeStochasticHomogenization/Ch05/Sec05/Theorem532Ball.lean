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
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Reduction
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.VocabularyWithDeps.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Ball`

The declarations of the module `QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Ball` that
the challenge statements use, copied from the library source with their context. This file imports
Mathlib, modules of the dependencies CoarseGraining and EllipticRegularityLean, and other files of
this folder.
-/

open MeasureTheory Filter

open scoped ENNReal Distributions

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- Test vector fields `C_c^∞(ℝ^d; ℝ^d)` (Mathlib's `𝓓(⊤, ℝ^d)`). -/
abbrev TestVecField (d : ℕ) : Type :=
  𝓓((⊤ : TopologicalSpace.Opens (Vec d)), Vec d)

/-- The test vector field `x ↦ g(x) eᵢ` of a scalar test `g` of `U` (`eᵢ = Pi.single i 1`). -/
def weakTestVecField {U : Set (Vec d)} (i : Fin d) (g : PDE.WeakTestFunction U) :
    TestVecField d where
  toFun x := g x • (Pi.single i 1 : Vec d)
  contDiff' := g.contDiff.smul contDiff_const
  hasCompactSupport' := g.hasCompactSupport.smul_right
  tsupport_subset' := fun _ _ => trivial

/-- `g ↦ g eᵢ`, linear from the scalar tests of `U` to the test vector fields. -/
def weakTestVecFieldLinear (U : Set (Vec d)) (i : Fin d) :
    PDE.WeakTestFunction U →ₗ[ℝ] TestVecField d where
  toFun := weakTestVecField i
  map_add' g h := TestFunction.ext fun x => funext fun j => by
    change (g.toFun x + h.toFun x) * (Pi.single i 1 : Vec d) j =
      g.toFun x * (Pi.single i 1 : Vec d) j + h.toFun x * (Pi.single i 1 : Vec d) j
    ring
  map_smul' c g := TestFunction.ext fun x => funext fun j => by
    change (c * g.toFun x) * (Pi.single i 1 : Vec d) j = c * (g.toFun x * (Pi.single i 1 : Vec d) j)
    ring

/-- The `i`-th component of `u` on `U`: the distribution `g ↦ u(g eᵢ)` on the tests of `U`. -/
def testVecComponent (U : Set (Vec d)) (i : Fin d) (u : TestVecField d →ₗ[ℝ] ℝ) :
    PDE.WeakTestFunction U →ₗ[ℝ] ℝ :=
  u ∘ₗ weakTestVecFieldLinear U i

/-- **The norm (B.4) of `H^{-γ}(B_R; ℝ^d)`** (p. 467, `p = 2`): Definition B.4's
`negativeSobolevNormOn γ 2 B_R` of each component of `u`, maximum over the components. -/
def negSobolevBallNorm (γ R : ℝ) (u : TestVecField d →ₗ[ℝ] ℝ) : ℝ≥0∞ :=
  ⨆ i : Fin d, negativeSobolevNormOn γ 2 (QSH.ball (0 : Vec d) R) (testVecComponent _ i u)

end QSH
