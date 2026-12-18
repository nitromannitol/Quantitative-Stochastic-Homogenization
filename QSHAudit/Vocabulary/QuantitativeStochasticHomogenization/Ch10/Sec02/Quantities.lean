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
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition18
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.SubadditiveLimit
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergy
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch02.Sec01.DualMaximizer
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04.FrobeniusNorm
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelConvolution
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04FirstOrderCorrectors
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch04.Opening
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch10.Sec01.GeneralCoefficients
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch10.Sec01.VariationalRepresentation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch10.Sec02.Quantities`

The declarations of the module `QuantitativeStochasticHomogenization.Ch10.Sec02.Quantities` that the
challenge statements use, copied from the library source with their context. This file imports only
Mathlib and other vocabulary files.
-/

open MeasureTheory

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- `L²_pot(U)`, (0.33). -/
abbrev IsL2PotOn (U : Set (Vec d)) (f : Vec d → Vec d) : Prop :=
  _root_.Homogenization.Book.Ch01.PotentialFieldOn U f

/-- `L²_sol(U)`, (0.34). -/
abbrev IsL2SolOn (U : Set (Vec d)) (g : Vec d → Vec d) : Prop :=
  _root_.Homogenization.Book.Ch01.SolenoidalFieldOn U g

/-- `L²_pot,0(U)`, (0.35). -/
abbrev IsL2Pot0On (U : Set (Vec d)) (f : Vec d → Vec d) : Prop :=
  _root_.Homogenization.Book.Ch01.PotentialZeroTraceFieldOn U f

/-- `L²_sol,0(U)`, (0.36). -/
abbrev IsL2Sol0On (U : Set (Vec d)) (g : Vec d → Vec d) : Prop :=
  _root_.Homogenization.Book.Ch01.SolenoidalZeroNormalTraceFieldOn U g

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ)

/-- **The space `S(U)`**, (10.19): pairs `S = (S₁, S₂) ∈ L²_pot(U) × L²_sol(U)` with
`∫_U S'·A S = 0` for every `S' ∈ L²_pot,0(U) × L²_sol,0(U)`. -/
def IsResponseField (U : Set (Vec d)) (S₁ S₂ : Vec d → Vec d) : Prop :=
  IsL2PotOn U S₁ ∧ IsL2SolOn U S₂ ∧
    ∀ T₁ T₂ : Vec d → Vec d, IsL2Pot0On U T₁ → IsL2Sol0On U T₂ →
      ∫ x in U, representativePairing (a x) (T₁ x) (T₂ x) (S₁ x) (S₂ x) = 0

/-- **`μ(U, p, q)`**, (10.15): the infimum of `⨍_U A(∇v, h, ·)` over `∇v ∈ p + L²_pot,0(U)`
(that is, `v ∈ ℓ_p + H¹₀(U)`) and `h ∈ q + L²_sol,0(U)`. -/
noncomputable def doubleMu (U : Set (Vec d)) (p q : Vec d) : ℝ :=
  sInf {E : ℝ | ∃ V h : Vec d → Vec d, IsL2Pot0On U (fun x => V x - p) ∧
    IsL2Sol0On U (fun x => h x - q) ∧ E = ⨍ x in U, linearRepresentative (a x) (V x) (h x)}

/-- The value `⨍_U (-½ S·AS - X·AS + X*·S)` of an element `S = (S₁, S₂)` in (10.20), for
`X = (p, q)` and `X* = (q*, p*)`. -/
noncomputable def responseValue (U : Set (Vec d)) (p q qs ps : Vec d) (S₁ S₂ : Vec d → Vec d) : ℝ :=
  ⨍ x in U, (-(1 / 2 : ℝ) * representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) -
    representativePairing (a x) p q (S₁ x) (S₂ x) + (dot qs (S₁ x) + dot ps (S₂ x)))

/-- **`J(U, X, X*)`**, (10.20), for `X = (p, q)` and `X* = (q*, p*)`: the supremum of the response
value over `S ∈ S(U)`. -/
noncomputable def doubleJ (U : Set (Vec d)) (p q qs ps : Vec d) : ℝ :=
  sSup {E : ℝ | ∃ S₁ S₂ : Vec d → Vec d, a.IsResponseField U S₁ S₂ ∧
    E = a.responseValue U p q qs ps S₁ S₂}

end GeneralCoefficientField

end QSH
