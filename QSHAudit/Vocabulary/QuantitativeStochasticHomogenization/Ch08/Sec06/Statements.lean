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
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch09.Sec01.Statements
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch08.Sec06.Statements`

The declarations of the module `QuantitativeStochasticHomogenization.Ch08.Sec06.Statements` that the
challenge statements use, copied from the library source with their context. This file imports only
Mathlib and other vocabulary files.
-/

open MeasureTheory Set Filter

open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The Gaussian envelope `t^{-d/2} exp(-α|x|²/(4t))` of (8.47). -/
def gaussianDecay (α t : ℝ) (x : Vec d) : ℝ :=
  t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq x) / (4 * t))

/-- **The semigroup property** `P(t + s, x, y) = ∫ P(t, x, z) P(s, z, y) dz` for `t, s > 0`, used
throughout Section 8.6 ("by the semigroup property", p. 337, (8.91)). For the Green function
it follows from the uniqueness of the Cauchy problem (`parabolicGreenFunction_unique_statement`
of Appendix E); it is a separate hypothesis until that is proved. -/
def HasGreenSemigroupProperty (P : ℝ → Vec d → Vec d → ℝ) : Prop :=
  ∀ t s : ℝ, 0 < t → 0 < s → ∀ x y : Vec d,
    Integrable (fun z => P t x z * P s z y) ∧ P (t + s) x y = ∫ z, P t x z * P s z y

/-- **The upper Nash–Aronson bound** (8.47), (E.7), with the constant `CA α`: for every
`α ∈ (0, Λ⁻¹)`, `|P(t, x, y)| ≤ CA(α) t^{-d/2} exp(-α|x - y|²/(4t))`. -/
def IsNashAronsonBounded (Λ : ℝ) (P : ℝ → Vec d → Vec d → ℝ) (CA : ℝ → ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → α < Λ⁻¹ → ∀ t : ℝ, 0 < t → ∀ x y : Vec d,
    |P t x y| ≤ CA α * gaussianDecay α t (x - y)

/-- **The heat average `(K ∗ Φ(t, ·))(y)` exists**: `x ↦ K(x) Φ(t, x - y)` is integrable (the
integral `heatKernelConvolution t K y` is otherwise `0` by convention). -/
def HasHeatAverage (K : Vec d → ℝ) (t : ℝ) (y : Vec d) : Prop :=
  Integrable (fun x => K x * euclideanHeatKernel t (x - y))

/-- **The two-scale expansion of `P`**, (8.68):
`H(t, x, y) = P̄(t, x - y) + ∑_k (φ_{e_k}(x) - (φ_{e_k} ∗ Φ(t, ·))(y)) ∂_{x_k}P̄(t, x - y)`, with
`(φ ∗ Φ(t, ·))(y) = heatKernelConvolution t φ y`. -/
def greenTwoScaleExpansion (aBar : Mat d) (φ : Vec d → Vec d → ℝ) (t : ℝ) (x y : Vec d) : ℝ :=
  homogenizedHeatKernel aBar t (x - y) +
    ∑ k : Fin d, (φ (unitVector k) x - heatKernelConvolution t (φ (unitVector k)) y) *
      coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y)

/-- **The spatial gradient of `H`** in `x`, with the weak gradients `Dφ_{e_k}` of the correctors:
`∇P̄ + ∑_k (Dφ_{e_k}(x) ∂_kP̄ + (φ_{e_k}(x) - (φ_{e_k} ∗ Φ(t, ·))(y)) ∇∂_kP̄)` at `(t, x - y)`. -/
def greenTwoScaleExpansionGrad (aBar : Mat d) (φ : Vec d → Vec d → ℝ)
    (Dφ : Vec d → Vec d → Vec d) (t : ℝ) (x y : Vec d) : Vec d :=
  gradient (homogenizedHeatKernel aBar t) (x - y) +
    ∑ k : Fin d,
      (coordinateDerivative k (homogenizedHeatKernel aBar t) (x - y) • Dφ (unitVector k) x +
        (φ (unitVector k) x - heatKernelConvolution t (φ (unitVector k)) y) •
          gradient (coordinateDerivative k (homogenizedHeatKernel aBar t)) (x - y))

/-- **Theorem 8.20**, (8.69)–(8.71), with (8.76). For `d ≥ 2` and `Λ > 1` there is `δ(d, Λ) > 0`
such that for `σ ∈ (0, d)` there is `C(σ, d, Λ)` with the following property. For every law
satisfying (0.10)–(0.11), its homogenization data `S` (correctors `φ_e` and `aBar`) and every
family of parabolic Green functions `P_a` (Green functions of `a` with the semigroup property and a uniform
(8.47)), there is a random field `Y_σ(y) ≤ O_σ(C)`, jointly measurable and continuous in `y`, with `Y_σ ≥ 1` and
`y ↦ Y_σ(y)^{1/(1+θ)}` 1-Lipschitz (Euclidean) for a `θ(σ, d, Λ) > 0` (the print's `Y_σ := X_{(σ+d)/2}^{1+θ}`,
p. 341, with `X` 1-Lipschitz by Remark 8.14; the exposure used by Lemma 9.9 Step 2), such
that for every `α ∈ (0, Λ⁻¹)`, with `C(α, σ, d, Λ)` (and `CA`) chosen before the law, almost surely, for every `x, y` and
`t > 0`:
* if `√t ≥ Y_σ(y)`: `|H(t, x, y) - P(t, x, y)| + |P(t, x, y) - P̄(t, x - y)| ≤
  C t^{-δ(d-σ)} t^{-d/2} exp(-α|x - y|²/(4t))`, (8.70);
* if moreover `r ∈ [Y_σ(x), √t/2]`: `‖∇_xP(t, ·, y) - ∇_xH(t, ·, y)‖_{L̲²(B_r(x))} ≤
  C t^{-δ(d-σ)} t^{-1/2 - d/2} exp(-α|x - y|²/(4t))`, (8.71);
* if `√t ≥ Y_σ(x) ∧ Y_σ(y)`: `|P(t, x, y) - P̄(t, x - y)| ≤ C t^{-δ(d-σ)} t^{-d/2}
  exp(-α|x - y|²/(4t))`, (8.76).

Differences with the print: `Λ > 1` (the library's corrector bounds); the joint measurability and
continuity of `Y_σ`, which the print gets from Remark 8.14 and Chapter 9 uses (pp. 356, 379);
`P_a` is any family of Green functions (`IsParabolicGreenFunction`, unique by Appendix E) with the semigroup property and (8.47) as hypotheses (see the module docstring); the gradient in (8.71) is the
weak gradient `DP_a`; `aBar = homogenizedMatrix`.

The constants `C(α)` are chosen before the law (as `theorem_6_11_random_statement`),
after the Nash–Aronson constant function `CA` of the hypothesis (8.47) (as in the lemmas); the
potentials `φ_e` are the continuous representatives (De Giorgi–Nash, the "true pointwise estimate"
of p. 333), since (8.70) evaluates `φ_e` at the point `x`; `DP_a(t, ·, y)` is the weak
gradient of `P_a(t, ·, y)` at every time `t` (the predicate `IsParabolicGreenFunction` fixes it only
for almost every `t`, and (8.71) is at a fixed `t`). -/
def theorem_8_20_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∃ δ : ℝ, 0 < δ ∧ ∀ σ : ℝ, 0 < σ → σ < d →
  ∃ C₀ θ : ℝ, 0 < C₀ ∧ 0 < θ ∧ ∀ CA : ℝ → ℝ, ∃ C : ℝ → ℝ, (∀ α, 0 < C α) ∧
  ∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
  ∀ (S : HomogenizationData Pr) (Pg : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DPg DyPg : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
    (∀ e, ∀ᵐ a ∂Pr, Continuous ((S.corrector e).potential a)) →
    (∀ a, IsParabolicGreenFunction a (Pg a) (DPg a) (DyPg a)) →
    (∀ a t, 0 < t → ∀ y, HasWeakGradient univ (fun x => Pg a t x y) (fun x => DPg a t x y)) →
    (∀ a, HasGreenSemigroupProperty (Pg a)) →
    (∀ a, IsNashAronsonBounded Λ (Pg a) CA) →
  ∃ Y : Vec d → CoefficientField d Λ → ℝ,
    Measurable (fun p : Vec d × CoefficientField d Λ => Y p.1 p.2) ∧
    (∀ a, Continuous (fun y => Y y a)) ∧ (∀ y, OsBound Pr (Y y) σ C₀) ∧
    (∀ y a, 1 ≤ Y y a) ∧
    (∀ a (x x' : Vec d), |Y x a ^ (1 / (1 + θ)) - Y x' a ^ (1 / (1 + θ))| ≤ euclideanNorm (x - x')) ∧
    ∀ α : ℝ, 0 < α → α < Λ⁻¹ → ∀ᵐ a ∂Pr,
      ∀ (x y : Vec d) (t : ℝ), 0 < t →
        (∀ k : Fin d, HasHeatAverage ((S.corrector (unitVector k)).potential a) t y) ∧
        (Y y a ≤ Real.sqrt t →
          |greenTwoScaleExpansion (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) t x y - Pg a t x y| +
            |Pg a t x y - homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y)| ≤
          C α * t ^ (-δ * ((d : ℝ) - σ)) * gaussianDecay α t (x - y)) ∧
        (Y y a ≤ Real.sqrt t → ∀ r : ℝ, Y x a ≤ r → r ≤ Real.sqrt t / 2 →
          MemLp (fun z => DPg a t z y -
            greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) 2
            (volume.restrict (ball x r)) ∧
          vectorRms volume (ball x r) (fun z => DPg a t z y -
            greenTwoScaleExpansionGrad (homogenizedMatrix Pr)
              (fun e => (S.corrector e).potential a) (fun e => (S.corrector e).grad a) t z y) ≤
          C α * t ^ (-δ * ((d : ℝ) - σ)) * t ^ (-(1 : ℝ) / 2) * gaussianDecay α t (x - y)) ∧
        (min (Y x a) (Y y a) ≤ Real.sqrt t →
          |Pg a t x y - homogenizedHeatKernel (homogenizedMatrix Pr) t (x - y)| ≤
          C α * t ^ (-δ * ((d : ℝ) - σ)) * gaussianDecay α t (x - y))

end QSH
