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
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppE.Statements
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
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04.StationaryFields
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04FirstOrderCorrectors
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch04.Opening
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch07.Sec01.Statements
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch08.Sec01.ParabolicSolutions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch09.Sec01.Statements`

The declarations of the module `QuantitativeStochasticHomogenization.Ch09.Sec01.Statements` that the
challenge statements use, copied from the library source with their context. This file imports only
Mathlib and other vocabulary files.
-/

open MeasureTheory Set Filter

open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **The heat kernel of a constant matrix `A`**, (8.45), p. 321:
`P̄(t, x) = (4πt)^{-d/2} (det A)^{-1/2} exp(-x·A⁻¹x/(4t))`; with `A = ā` it is the book's `P̄`. -/
def homogenizedHeatKernel (A : Mat d) (t : ℝ) (x : Vec d) : ℝ :=
  (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(dot x (A⁻¹.mulVec x)) / (4 * t))

/-- **The solution of (9.1) by the Green function formula (9.2)**, p. 347:
`u(t, x) := -∫_{ℝ^d} g(y) · ∇_yP(t, x, y) dy`, for each coefficient field `a`. -/
def semigroupSolution (g : CoefficientField d Λ → Vec d → Vec d)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) (a : CoefficientField d Λ) (t : ℝ)
    (x : Vec d) : ℝ :=
  -∫ y, dot (g a y) (DyG a t x y)

/-- **The hypotheses of Theorem 9.1, in force throughout Section 9.1** (pp. 349–350): `P` satisfies (0.10)–(0.11); `g` is an `ℝ^d`-valued `ℤ^d`-stationary random field
(Definition 3.14) with `‖g‖_{L^∞(ℝ^d)} ≤ 1` and `g(x)` `F(B₁(x))`-measurable for every `x`; and
`G` is, for every `a`, the parabolic Green function of `a`, with gradients `DxG`, `DyG`, which
are, for every `a` and `t > 0`, the weak gradients of `G a t x ·` and of `G a t · y` in `ℝ^d`
(`sliceGradY`, `sliceGradX`; this pins `∇_yP(t, x, ·)` and `∇ₓP(t, ·, y)` at every time `t`, as
the book uses them pointwise in `t` in (9.2) and in Lemmas 9.3–9.10). -/
structure IsSemigroupDecayData (P : Measure (CoefficientField d Λ))
    (g : CoefficientField d Λ → Vec d → Vec d)
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) : Prop where
  law : LawHypotheses P
  stationary : IsStationaryRandomField P g
  bounded : ∀ a, ∀ᵐ x ∂(volume : Measure (Vec d)), euclideanNorm (g a x) ≤ 1
  localDependence : ∀ x : Vec d, Measurable[localSigma (ball x 1)] (fun a => g a x)
  green : ∀ a, IsParabolicGreenFunction a (G a) (DxG a) (DyG a)
  sliceGradY : ∀ a, ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G a t x) (DyG a t x)
  sliceGradX : ∀ a, ∀ t : ℝ, 0 < t → ∀ y : Vec d,
    HasWeakGradient univ (fun z => G a t z y) (fun z => DxG a t z y)
  /-- `(a, t, x, y) ↦ DyG a t x y` is measurable. Filled gap: omitted measurability hypothesis, used by
    Lemma A.4 in the proof of Theorem 9.1, pp. 368–369. -/
  measurable_gradY : Measurable
    (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2.1 p.2.2.2)
  /-- `(a, t, x, y) ↦ G a t x y` is measurable. Filled gap: omitted measurability hypothesis (as
    `measurable_gradY`), needed to apply Lemma 9.3 to the Section 9.1 data
    (p. 351). Statement repair. -/
  measurable_green : Measurable
    (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d => G p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- **Theorem 9.1 (Optimal decay of the parabolic semigroup)**, pp. 349–350:

"Theorem 9.1 (Optimal decay of the parabolic semigroup) For every σ ∈ (0, 2), there exists a
constant C(σ, d, Λ) < ∞ such that the following holds. Let g be an Rd-valued, Zd-stationary random
field (in the sense of Definition 3.14) such that ‖g‖_{L∞(Rd)} ⩽ 1 and, for every x ∈ Rd, g(x) is
F(B1(x))-measurable. Let u be the solution of the parabolic initial-value problem (9.1). Then, for
every t ∈ [1, ∞) and x ∈ Rd, |u(t, x)| ⩽ Oσ(Ct^{−1/2−d/4}). (9.7)"

`u` is given by (9.2) (`semigroupSolution`). -/
def theorem_9_1_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ σ ∈ Ioo (0 : ℝ) 2, ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (g : CoefficientField d Λ → Vec d → Vec d)
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG →
      ∀ t : ℝ, 1 ≤ t → ∀ x : Vec d,
        AEOsBound P (fun a => |semigroupSolution g DyG a t x|) σ
          (C * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4))

end QSH
