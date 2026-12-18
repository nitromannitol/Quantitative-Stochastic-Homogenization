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
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.SubadditiveLimit
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04.FrobeniusNorm
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04.HeatKernelConvolution
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04FirstOrderCorrectors
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch04.Opening
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch07.Sec01.Statements
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch08.Sec01.ParabolicSolutions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.AppE.Statements`

The declarations of the module `QuantitativeStochasticHomogenization.AppE.Statements` that the
challenge statements use, copied from the library source with their context. This file imports only
Mathlib and other vocabulary files.
-/

open MeasureTheory Set Filter

open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **`(∂ₜ - ∇·a∇)v = 0` in `(0, ∞) × ℝ^d`** with spatial gradient `Dv`: on every bounded cylinder
`B_R × [t₀, t₁]` with `0 < t₀ < t₁`, the pair `(v, Dv)` is (the representative of) a function of
`H¹_par([t₀, t₁] × B_R)` which is a weak solution there (`IsParabolicSolution` with `F = 0`). This
is local `H¹_par` membership in `(0, ∞) × ℝ^d` together with the equation. -/
def IsHalfSpaceParabolicSolution {Λ : ℝ} (a : CoefficientField d Λ) (v : Vec d × ℝ → ℝ)
    (Dv : Vec d × ℝ → Vec d) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ t₀ t₁ : ℝ, 0 < t₀ → t₀ < t₁ →
    ∃ u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc t₀ t₁),
      (∀ z ∈ ball (0 : Vec d) R ×ˢ Icc t₀ t₁, u.toFun z = v z ∧ u.grad z = Dv z) ∧
      IsParabolicSolution a (ball (0 : Vec d) R) (Icc t₀ t₁) u (fun _ => 0)

/-- **The initial value `v(0, ·) = δ_y`**: `∫_{ℝ^d} v(t, x) φ(x) dx → φ(y)` as `t ↓ 0` for every
continuous compactly supported `φ`. -/
def HasInitialDirac (v : Vec d × ℝ → ℝ) (y : Vec d) : Prop :=
  ∀ φ : Vec d → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun t => ∫ x, v (x, t) * φ x) (𝓝[>] 0) (𝓝 (φ y))

/-- **`P` is the parabolic Green function of `a`**, p. 499:

"The parabolic Green function P : (0, ∞) × Rd × Rd → R is a nonnegative function that, for each
t > 0 and x, y ∈ Rd , solves the equations (∂t − ∇ · a∇) P(·, ·, y) = 0 in (0, ∞) × Rd ,
P(0, ·, y) = δ y , (E.1) and (∂t − ∇ · a∇) P(·, x, ·) = 0 in (0, ∞) × Rd , P(0, x, ·) = δx . (E.2)
Since a(·) is symmetric, P is also symmetric in x, y: P(t, x, y) = P(t, y, x). (E.3) Moreover, since
the equations preserve mass, we have ‖P(t, ·, y)‖_{L¹(Rd)} = ‖P(t, x, ·)‖_{L¹(Rd)} = 1. (E.4)"

`DxP t x y = ∇ₓP(t, x, y)` and `DyP t x y = ∇_yP(t, x, y)` are the spatial gradients of the
solutions of (E.1) and (E.2). Continuity on `(0, ∞) × ℝ^d × ℝ^d` (part of Proposition E.1) is
included so that `P` is determined at every point, not only almost everywhere: two functions with
this property agree at every `t > 0` (`parabolicGreenFunction_unique_statement`; a nonnegative
weak solution in `(0, ∞) × ℝ^d` is determined by its initial trace, Aronson), which is why the book
can speak of *the* Green function. -/
structure IsParabolicGreenFunction {Λ : ℝ} (a : CoefficientField d Λ)
    (P : ℝ → Vec d → Vec d → ℝ) (DxP DyP : ℝ → Vec d → Vec d → Vec d) : Prop where
  /-- `P` is continuous on `(0, ∞) × ℝ^d × ℝ^d`. -/
  continuousOn : ContinuousOn (fun p : ℝ × Vec d × Vec d => P p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ)
  /-- `P` is nonnegative. -/
  nonneg : ∀ t : ℝ, 0 < t → ∀ x y : Vec d, 0 ≤ P t x y
  /-- (E.1): the equation for `P(·, ·, y)`. -/
  solves_fst : ∀ y : Vec d,
    IsHalfSpaceParabolicSolution a (fun z => P z.2 z.1 y) (fun z => DxP z.2 z.1 y)
  /-- (E.1): `P(0, ·, y) = δ_y`. -/
  initial_fst : ∀ y : Vec d, HasInitialDirac (fun z => P z.2 z.1 y) y
  /-- (E.2): the equation for `P(·, x, ·)`. -/
  solves_snd : ∀ x : Vec d,
    IsHalfSpaceParabolicSolution a (fun z => P z.2 x z.1) (fun z => DyP z.2 x z.1)
  /-- (E.2): `P(0, x, ·) = δ_x`. -/
  initial_snd : ∀ x : Vec d, HasInitialDirac (fun z => P z.2 x z.1) x
  /-- (E.3). -/
  symm : ∀ t : ℝ, 0 < t → ∀ x y : Vec d, P t x y = P t y x
  /-- (E.4) for `P(t, ·, y)`. -/
  mass_fst : ∀ t : ℝ, 0 < t → ∀ y : Vec d, ∫⁻ x, ENNReal.ofReal |P t x y| = 1
  /-- (E.4) for `P(t, x, ·)`. -/
  mass_snd : ∀ t : ℝ, 0 < t → ∀ x : Vec d, ∫⁻ y, ENNReal.ofReal |P t x y| = 1

end QSH
