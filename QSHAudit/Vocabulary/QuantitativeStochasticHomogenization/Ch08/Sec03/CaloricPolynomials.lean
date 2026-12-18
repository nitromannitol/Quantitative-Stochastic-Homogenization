import Mathlib
import QSHAudit.Vocabulary.EllipticRegularity.Parabolic.ParabolicDef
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
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch08.Sec01.ParabolicSolutions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPolynomials`

The declarations of the module `QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPolynomials`
that the challenge statements use, copied from the library source with their context. This file
imports only Mathlib and other vocabulary files.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

section CaloricPolynomials

/-- The substitution `t ↦ t²` on the variables of a space-time polynomial (`none` is time). -/
def parabolicSubstitution (d : ℕ) : Option (Fin d) → MvPolynomial (Option (Fin d)) ℝ
  | none => MvPolynomial.X none ^ 2
  | some i => MvPolynomial.X (some i)

/-- The parabolic degree of a space-time polynomial: the total degree of `(t, x) ↦ P(t², x)`. -/
def parabolicDegree (P : MvPolynomial (Option (Fin d)) ℝ) : ℕ :=
  (MvPolynomial.bind₁ (parabolicSubstitution d) P).totalDegree

/-- The function `(x, t) ↦ P(t, x)` of a space-time polynomial. -/
def evalSpaceTime (P : MvPolynomial (Option (Fin d)) ℝ) (z : Vec d × ℝ) : ℝ :=
  MvPolynomial.eval (fun i => i.elim z.2 z.1) P

/-- The pointwise caloric residual `∂ₜ p - ∑ᵢⱼ Aᵢⱼ ∂ᵢⱼ p` of a space-time function. -/
def caloricResidual (A : Mat d) (p : Vec d × ℝ → ℝ) (z : Vec d × ℝ) : ℝ :=
  PDE.parTimeDeriv p z -
    ∑ i, ∑ j, A i j * PDE.euclideanCoordSecondDeriv i j (fun y => p (y, z.2)) z.1

/-- **The space `Ā_k(Q_∞)` of (8.31)**: the `A`-caloric polynomials of parabolic degree at most
`k`, as functions on `ℝ^d × ℝ`. -/
def caloricPolys (A : Mat d) (k : ℕ) : Set (Vec d × ℝ → ℝ) :=
  {p | (∃ P : MvPolynomial (Option (Fin d)) ℝ, parabolicDegree P ≤ k ∧
      ∀ z, p z = evalSpaceTime P z) ∧ ∀ z, caloricResidual A p z = 0}

end CaloricPolynomials

end QSH
