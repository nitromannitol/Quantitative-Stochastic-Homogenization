import Mathlib
import QSHAudit.Vocabulary.Homogenization.Ambient.Basic
import QSHAudit.Vocabulary.Homogenization.Ambient.BlockMatrix
import QSHAudit.Vocabulary.Homogenization.Book.Ch01.FieldSpaces
import QSHAudit.Vocabulary.Homogenization.Book.Ch02.Block
import QSHAudit.Vocabulary.Homogenization.Book.Ch02.Setup
import QSHAudit.Vocabulary.Homogenization.Geometry.ConvexDomain
import QSHAudit.Vocabulary.Homogenization.Geometry.Domain
import QSHAudit.Vocabulary.Homogenization.Probability.RandomField
import QSHAudit.Vocabulary.Homogenization.Sobolev.H1.Definitions
import QSHAudit.Vocabulary.Homogenization.Sobolev.L2Ambient
import QSHAudit.Vocabulary.Homogenization.Sobolev.WeakDerivatives
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basic
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basis
import QSHAudit.Vocabulary.PDEFoundation.Geometry.ConvexDomain
import QSHAudit.Vocabulary.PDEFoundation.Geometry.Domain
import QSHAudit.Vocabulary.PDEFoundation.Measure.NormalizedLp
import QSHAudit.Vocabulary.PDEFoundation.Measure.RestrictedVolume
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.ClassicalLaplacian
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.H1.Basic
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.W1p.Basic
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.WeakDerivative
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppA.OsNotation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppB.DefinitionB1
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppB.NegativeSobolevTwo
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppB.SobolevSpaces
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppC.NegativeSobolevPairing
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyTests
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizer
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02.Lemma11
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.ParallelogramQuadratic
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17Ext
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition18
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.SubadditiveLimit
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec05.CorrectorScaling
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec05.Theorem117
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergy
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch02.Sec01.DualMaximizer
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch02.Sec01.Lemma22
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch02.Sec01.Theorem24Prelim
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04.FrobeniusNorm
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelConvolution
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04FirstOrderCorrectors
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch04.Opening
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch04.Sec01.HomogenizedFluxIdentification
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch10.Sec01.GeneralCoefficients
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch10.Sec01.VariationalRepresentation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma1010
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch10.Sec02.Quantities
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch10.Sec03.Lemma1012
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch10.Sec03.Setting
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch10.Sec03.Theorem1011
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch11.Sec01.Lagrangian
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch11.Sec02.Quantities
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch10.Sec04.Statements`

The declarations of the module `QuantitativeStochasticHomogenization.Ch10.Sec04.Statements` that the
challenge statements use, copied from the library source with their context. This file imports only
Mathlib and other vocabulary files.
-/

open MeasureTheory

noncomputable section

namespace QSH

open _root_.Homogenization (BlockVec blockVecDot blockMatVecMul)

open _root_.Homogenization.Book.Ch02 (blockMatInv)

variable {d : ℕ} {Λ : ℝ}

/-- **Theorem 10.20**, (10.71)-(10.73), the analogue of Theorem 2.18 for nonsymmetric fields: for
`d ≥ 2`, a Lipschitz domain `U ⊆ □_0` and `δ > 0` there is `β > 0` such that for every
`s ∈ (0, d)` there is `C < ∞` with, for every law satisfying (0.10)-(0.11) and the matrix `ā` of
Lemma 10.17 (represented by `½ X·ĀX`), a random variable `0 ≤ X ≤ O₁(C)` (so `X = O₁(C)`, (10.71))
such that, for almost every coefficient field `a`, every `ε ∈ (0, 1]`, every `f ∈ W^{1,2+δ}(U)` of
gradient `∇f` and the solutions `u^ε, u ∈ f + H¹₀(U)` of (10.72),
`‖u^ε - u‖²_{L̲²(U)} + ‖∇u^ε - ∇u‖²_{Ĥ̲⁻¹(U)} + ‖a(·/ε)∇u^ε - ā∇u‖²_{Ĥ̲⁻¹(U)}
≤ C ‖∇f‖²_{L̲^{2+δ}(U)} (ε^{β(d-s)} + X ε^s)`. -/
def theorem_10_20_statement (d : ℕ) (Λ : ℝ) : Prop :=
  2 ≤ d → ∀ U : Set (Vec d), IsLipschitzDomain U → U ⊆ triadicCube d 0 → ∀ δ : ℝ, 0 < δ →
  ∃ β : ℝ, 0 < β ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P →
    ∀ abar : Mat d,
      VariationallyRepresents
        (fun p q : Vec d => (1 / 2 : ℝ) * blockVecDot (p, q)
          (blockMatVecMul (effectiveBlockMatrix P) (p, q)))
        (fun p => abar.mulVec p) →
      ∃ X : GeneralCoefficientField d Λ → ℝ, OsBound P X 1 C ∧ (∀ a, 0 ≤ X a) ∧ ∀ᵐ a ∂P,
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∀ (f : Vec d → ℝ) (F : Vec d → Vec d), IsW1p U (ENNReal.ofReal (2 + δ)) f F →
        ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
        H01 U (fun x => uε x - f x) (fun x => gε x - F x) →
        HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gε x)) (fun _ => 0) →
        H01 U (fun x => u x - f x) (fun x => g x - F x) →
        HasWeakDivergence U (fun x => abar.mulVec (g x)) (fun _ => 0) →
        ENNReal.ofReal (scalarRms volume U (fun x => uε x - u x)) ^ 2 +
            vectorHatNegativeSobolevNorm U (fun x => gε x - g x) ^ 2 +
            vectorHatNegativeSobolevNorm U
              (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - abar.mulVec (g x)) ^ 2 ≤
          ENNReal.ofReal C *
            PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) ^ 2 *
            ENNReal.ofReal (ε ^ (β * ((d : ℝ) - s)) + X a * ε ^ s)

end QSH
