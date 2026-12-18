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
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyTests
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizer
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02.Lemma11
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.ParallelogramQuadratic
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17Ext
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.SubadditiveLimit
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04.FrobeniusNorm
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelConvolution
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04FirstOrderCorrectors
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch04.Opening
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch10.Sec01.VariationalRepresentation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch10.Sec01.GeneralCoefficients`

The declarations of the module `QuantitativeStochasticHomogenization.Ch10.Sec01.GeneralCoefficients`
that the challenge statements use, copied from the library source with their context. This file
imports only Mathlib and other vocabulary files.
-/

open MeasureTheory Matrix

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **The set `Ω` of Chapter 10**, (10.2): Lebesgue measurable fields `a : ℝ^d → ℝ^{d×d}`, not
necessarily symmetric, with `|ξ|² ≤ ξ·a(x)ξ` and `|a(x)ξ| ≤ Λ|ξ|` for every `x, ξ ∈ ℝ^d`. -/
structure GeneralCoefficientField (d : ℕ) (Λ : ℝ) where
  field : Vec d → Mat d
  aestronglyMeasurable : ∀ i j, AEStronglyMeasurable (fun x => field x i j) volume
  elliptic : ∀ x ξ, euclideanSq ξ ≤ dot ξ ((field x).mulVec ξ) ∧
    euclideanNorm ((field x).mulVec ξ) ≤ Λ * euclideanNorm ξ

instance instCoeFunGeneralCoefficientFieldForallVecMat :
    CoeFun (GeneralCoefficientField d Λ) (fun _ => Vec d → Mat d) :=
  ⟨GeneralCoefficientField.field⟩

/-- The bilinear form `X'·A X` of the quadratic form (10.7), for `X = (p, q)` and `X' = (p', q')`:
`p'·s p + (q' - m p')·s⁻¹(q - m p)`, with `s` and `m` the symmetric and antisymmetric parts of
`a`. In block form, `A = [[s - m s⁻¹ m, m s⁻¹], [-s⁻¹ m, s⁻¹]]`. -/
def representativePairing (a : Mat d) (p' q' p q : Vec d) : ℝ :=
  dot p' ((symmetricPart a).mulVec p) +
    dot (q' - (antisymmetricPart a).mulVec p')
      ((symmetricPart a)⁻¹.mulVec (q - (antisymmetricPart a).mulVec p))

end QSH
