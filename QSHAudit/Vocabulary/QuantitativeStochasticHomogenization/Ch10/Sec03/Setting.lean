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
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch11.Sec01.Lagrangian
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch11.Sec02.Quantities
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch10.Sec03.Setting`

The declarations of the module `QuantitativeStochasticHomogenization.Ch10.Sec03.Setting` that the
challenge statements use, copied from the library source with their context. This file imports only
Mathlib and other vocabulary files.
-/

open MeasureTheory Filter

open scoped Topology ENNReal

noncomputable section

namespace QSH

namespace GeneralCoefficientField

variable {d : ℕ} {Λ : ℝ}

/-- The test integral `∫ u a_{ij}` of (0.8) for a field of `Ω`. -/
def testIntegral (a : GeneralCoefficientField d Λ) (u : SmoothCompactTest d) (i j : Fin d) : ℝ :=
  ∫ x, u x * a.field x i j

/-- The translation `T_y a = a(y + ·)` of (0.9) on `Ω`. -/
def translate (y : Vec d) (a : GeneralCoefficientField d Λ) : GeneralCoefficientField d Λ where
  field := fun x => a.field (y + x)
  aestronglyMeasurable := fun i j =>
    (a.aestronglyMeasurable i j).comp_quasiMeasurePreserving
      (measurePreserving_add_left volume y).quasiMeasurePreserving
  elliptic := fun x ξ => a.elliptic (y + x) ξ

end GeneralCoefficientField

/-- The σ-algebra `F` of (0.8) on the set `Ω` of (10.2), generated by the test integrals. -/
instance instMeasurableSpaceGeneralCoefficientField {d : ℕ} {Λ : ℝ} :
    MeasurableSpace (GeneralCoefficientField d Λ) :=
  ⨆ u : SmoothCompactTest d, ⨆ i : Fin d, ⨆ j : Fin d,
    MeasurableSpace.comap (fun a : GeneralCoefficientField d Λ => a.testIntegral u i j) inferInstance

/-- The local σ-algebra `F(U)` of (0.8) on `Ω`, generated by the tests supported in `U`. -/
@[instance_reducible]
def generalLocalSigma {d : ℕ} {Λ : ℝ} (U : Set (Vec d)) :
    MeasurableSpace (GeneralCoefficientField d Λ) :=
  ⨆ u : {u : SmoothCompactTest d // tsupport u.toFun ⊆ U}, ⨆ i : Fin d, ⨆ j : Fin d,
    MeasurableSpace.comap (fun a : GeneralCoefficientField d Λ => a.testIntegral u.1 i j) inferInstance

/-- **The assumptions on the law** (0.10)-(0.11) on `Ω`: `P` is a probability measure, invariant
under the translations `T_z`, `z ∈ ℤ^d`, and the σ-algebras `F(U)` and `F(W)` of sets at distance
larger than one are independent. -/
def GeneralLawHypotheses {d : ℕ} {Λ : ℝ} (P : Measure (GeneralCoefficientField d Λ)) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ z : LatticeIndex d,
    Measure.map (GeneralCoefficientField.translate (latticeShift z)) P = P) ∧
  ∀ U W : Set (Vec d), MeasurableSet U → MeasurableSet W →
    (∃ t : ℝ, 1 < t ∧ ∀ x ∈ U, ∀ y ∈ W, t ≤ euclideanNorm (x - y)) →
    ProbabilityTheory.Indep (generalLocalSigma U) (generalLocalSigma W) P

/-- The triadic cube `□_n` as a domain of the coarse-graining library. -/
def triadicCubeDomain (d n : ℕ) : _root_.Homogenization.Book.Ch02.Domain d :=
  toCGDomain (isOpen_triadicCube' n) (isBounded_triadicCube n) (convex_triadicCube n)
    (triadicCube_nonempty n)

namespace GeneralCoefficientField

variable {d : ℕ} {Λ : ℝ}

/-- **`J(U, X, X*)`**, (10.20), for `X = (p, q)` and `X* = (q*, p*)` in `ℝ^{2d}`. -/
def blockJ (a : GeneralCoefficientField d Λ) (U : Set (Vec d))
    (X Xs : _root_.Homogenization.BlockVec d) : ℝ :=
  a.doubleJ U X.1 X.2 Xs.1 Xs.2

end GeneralCoefficientField

section Quantities

variable {d : ℕ} {Λ : ℝ}

/-- The entrywise expectation `E[M(a)]` of a random block matrix. -/
def expectedBlockMat (P : Measure (GeneralCoefficientField d Λ))
    (M : GeneralCoefficientField d Λ → _root_.Homogenization.BlockMat d) :
    _root_.Homogenization.BlockMat d :=
  _root_.Homogenization.ofFullBlockMat
    (Matrix.of fun α β => ∫ a, _root_.Homogenization.blockMatEntry (M a) α β ∂P)

/-- The matrix `E[A(□_n)]`. -/
def expectedCoarseMatrix (P : Measure (GeneralCoefficientField d Λ)) (n : ℕ) :
    _root_.Homogenization.BlockMat d :=
  expectedBlockMat P fun a => a.coarseMatrix (triadicCubeDomain d n)

/-- **The effective matrix `Ā`**, (10.47): the entrywise limit of `E[A(□_n)]`
(`effectiveBlockMatrix_statement` states that the limit exists). -/
def effectiveBlockMatrix (P : Measure (GeneralCoefficientField d Λ)) :
    _root_.Homogenization.BlockMat d :=
  _root_.Homogenization.ofFullBlockMat
    (Matrix.of fun α β => limUnder atTop fun n : ℕ =>
      _root_.Homogenization.blockMatEntry (expectedCoarseMatrix P n) α β)

/-- **The deterministic limit `J(X, X*)`** of Section 10.3:
`J(X, X*) = ½ X·ĀX + ½ X*·Ā⁻¹X* - X·X*`. -/
def effectiveBlockJ (P : Measure (GeneralCoefficientField d Λ))
    (X Xs : _root_.Homogenization.BlockVec d) : ℝ :=
  (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot X
      (_root_.Homogenization.blockMatVecMul (effectiveBlockMatrix P) X) +
    (1 / 2 : ℝ) * _root_.Homogenization.blockVecDot Xs
      (_root_.Homogenization.blockMatVecMul
        (_root_.Homogenization.Book.Ch02.blockMatInv (effectiveBlockMatrix P)) Xs) -
    _root_.Homogenization.blockVecDot X Xs

end Quantities

end QSH
