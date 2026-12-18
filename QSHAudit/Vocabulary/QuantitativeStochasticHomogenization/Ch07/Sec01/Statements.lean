import Mathlib
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basic
import QSHAudit.Vocabulary.PDEFoundation.Ambient.Basis
import QSHAudit.Vocabulary.PDEFoundation.Geometry.ConvexDomain
import QSHAudit.Vocabulary.PDEFoundation.Geometry.Domain
import QSHAudit.Vocabulary.PDEFoundation.Measure.NormalizedLp
import QSHAudit.Vocabulary.PDEFoundation.Measure.RestrictedVolume
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.H1.Basic
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.W1p.Basic
import QSHAudit.Vocabulary.PDEFoundation.Sobolev.WeakDerivative
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppA.OsNotation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppB.SobolevSpaces
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppC.NegativeSobolevPairing
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch04.Opening
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Restated from `QuantitativeStochasticHomogenization.Ch07.Sec01.Statements`

The declarations of the module `QuantitativeStochasticHomogenization.Ch07.Sec01.Statements` that the
challenge statements use, copied from the library source with their context. This file imports only
Mathlib and other vocabulary files.
-/

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The coarsened maximal function** `M_{δ(·)} f(x) = sup_{r > δ(x)} ⨍_{B_r(x)} |f|` of the opening
of Section 7.1, with extended values; `δ` is a function of the point, and only the scales larger
than `δ(x)` enter at `x`. With `δ = 0` this is the maximal function `M f` of Lemma D.4
(`maximalFunction`). -/
def coarsenedMaximalFunction (δ : Vec d → ℝ) (f : Vec d → ℝ) (x : Vec d) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ (_ : 0 < r ∧ δ x < r), (volume (ball x r))⁻¹ * ∫⁻ y in ball x r, ‖f y‖ₑ

/-- **The variable mollification** `ζ_{δ(·)} ∗ f (x) = (ζ_{δ(x)} ∗ f)(x)` of the opening of
Section 7.1 (`mollifierConv` is the convolution with `ζ_ε` of (0.23)). -/
def variableMollifierConv (δ : Vec d → ℝ) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  mollifierConv (δ x) f x

/-- The normalized `L̲^q(U)` norm `(⨍_U h^q)^{1/q}` of an extended-valued function, `q > 0`. -/
def normalizedLqNorm (U : Set (Vec d)) (q : ℝ) (h : Vec d → ℝ≥0∞) : ℝ≥0∞ :=
  ((volume U)⁻¹ * ∫⁻ x in U, h x ^ q) ^ (1 / q)

/-- The function `1_U |G|²` of a vector field `G`, whose maximal function and mollification enter
(7.4), (7.5) and (7.18). -/
def indicatorSqNorm (U : Set (Vec d)) (G : Vec d → Vec d) : Vec d → ℝ :=
  U.indicator fun x => euclideanSq (G x)

/-- **`u ∈ H¹(U)` (weak gradient `g`) solves `-∇·(a∇u) = ∇·F` in `U`**, with `F ∈ L²(U; ℝ^d)`:
the flux `a∇u + F` has weak divergence `0` in `U`, which is the equation (7.3) tested against
`C_c^∞(U)`. The coefficient field is a function `a : ℝ^d → ℝ^{d×d}` so that `a^ε = a(·/ε)` can be
used. -/
def IsDivergenceFormSolution (a : Vec d → Mat d) (U : Set (Vec d)) (u : Vec d → ℝ)
    (g F : Vec d → Vec d) : Prop :=
  H1 U u g ∧ (∀ i, MemLp (fun x => F x i) 2 (volume.restrict U)) ∧
    HasWeakDivergence U (fun x => (a x).mulVec (g x) + F x) (fun _ => 0)

/-- **The Lipschitz estimate (3.17)-(3.18) above the scale `ρ`, at every centre**: for every `x`,
every `R ≥ ρ(x)`, every weak solution `u ∈ H¹(B_R(x))` of `-∇·(a∇u) = 0` in `B_R(x)` and every
`r ∈ [ρ(x), R]`,
`r⁻¹ ‖u - (u)_{B_r(x)}‖_{L̲²(B_r(x))} ≤ C R⁻¹ ‖u - (u)_{B_R(x)}‖_{L̲²(B_R(x))}` and
`‖u‖_{L̲²(B_r(x))} ≤ C ‖u‖_{L̲²(B_R(x))}`. This is the conclusion of Theorem 3.3 on balls centred at
`x`, with `ρ(x) = X(x)` the stationary scale of Remark 3.13; for `a^ε = a(·/ε)` the scale is
`ε X(·/ε)`. -/
def LipschitzEstimateAbove (a : Vec d → Mat d) (ρ : Vec d → ℝ) (C : ℝ) : Prop :=
  ∀ (x : Vec d) (R : ℝ), ρ x ≤ R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
    MemLp u 2 (volume.restrict (ball x R)) →
    (∀ i, MemLp (fun y => g y i) 2 (volume.restrict (ball x R))) →
    HasWeakGradient (ball x R) u g →
    HasWeakDivergence (ball x R) (fun y => (a y).mulVec (g y)) (fun _ => 0) →
    ∀ r : ℝ, 0 < r → ρ x ≤ r → r ≤ R →
      1 / r * scalarRms volume (ball x r) (fun y => u y - ⨍ z in ball x r, u z) ≤
          C / R * scalarRms volume (ball x R) (fun y => u y - ⨍ z in ball x R, u z) ∧
        scalarRms volume (ball x r) u ≤ C * scalarRms volume (ball x R) u

/-- **The random scale `X(x)` of Remark 3.13 used in Theorem 7.1**: a jointly measurable
`X(a, x) ≥ 1` with `X(·, x) ≤ O_s(CX)` at every `x`, 2-Lipschitz in `x` (3.84), such that for
almost every `a` the Lipschitz estimate of Theorem 3.3 with constant `CL` holds on balls centred
at every `x` above `X(a, x)`. Theorem 7.1 takes `s` to be `s d / 2`. -/
def IsLipschitzScale {Λ : ℝ} (P : Measure (CoefficientField d Λ)) (s CX CL : ℝ)
    (X : CoefficientField d Λ → Vec d → ℝ) : Prop :=
  Measurable (Function.uncurry X) ∧ (∀ x, OsBound P (fun a => X a x) s CX) ∧
    (∀ a x, 1 ≤ X a x) ∧ (∀ a x y, |X a x - X a y| ≤ 2 * euclideanNorm (x - y)) ∧
    ∀ᵐ a ∂P, LipschitzEstimateAbove a.field (X a) CL

/-- **Theorem 7.1** (7.4)-(7.5), the printed form. For `d ≥ 2`, `Λ > 1`, `s ∈ (0, 2)` and
`p ∈ (2, ∞)` there are constants `CX`, `CL` (those of the scale of Remark 3.13 with exponent
`s d / 2`) and `C(s, p, d, Λ)` such that for every law satisfying (0.10)-(0.11) there is the scale
`X`, and for every scale `X` with `IsLipschitzScale P (s d / 2) CX CL X`, for almost every `a`,
every `ε ∈ (0, 1/2]`, `F ∈ L²(B_1; ℝ^d)` and solution `u^ε ∈ H¹(B_1)` of
`-∇·(a(·/ε)∇u^ε) = ∇·F` in `B_1`, (7.4) holds with `ρ = ε X(·/ε)`; and for every `q ∈ [2, p)` there
are `C(q, s, p, d, Λ)` and random variables `Y_ε ≤ O_{s/2}(C)` such that almost surely, for every
`ε ∈ (0, 1/2]`, `F` and `u^ε`, (7.5) holds with the factor `Y_ε`.

Differences with the print: the book's `p ∈ [2, ∞)` is `p ∈ (2, ∞)` (the proof of (7.5) fixes
`p ∈ (2, ∞)`, and (7.4) at `p = 2` is not uniform in `ε`: the example in CORRESPONDENCE.md,
Section 7.1); the integrability of
`Y_{ε,s}` is `O_{s/2}`, not `O_s`: the proof's Hölder factor is `‖X(·/ε)^d‖_{L̲^m(B_{1/2})}`, and
`X ≤ O_{sd/2}(C)` gives `X^d ≤ O_{s/2}(C)` (the print's `O_s` is that of `X^{d/2}`, whose square
is the factor); `Y_ε` multiplies both terms of (7.5) as in `theorem_7_1_mollified_statement`;
`Λ > 1` as in Theorem 3.3; the scale, an existential in the print, is universally quantified here
(with its constants, which do not depend on `p`, fixed first), and its existence is
`lipschitzScale_exists_statement`. -/
def theorem_7_1_statement : Prop :=
  ∀ (d : ℕ) (Λ s : ℝ), 2 ≤ d → 1 < Λ → 0 < s → s < 2 →
  ∃ CX CL : ℝ, 0 < CX ∧ 0 < CL ∧
    (∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → Vec d → ℝ, IsLipschitzScale P (s * d / 2) CX CL X) ∧
    ∀ p : ℝ, 2 < p →
    (∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ X : CoefficientField d Λ → Vec d → ℝ, IsLipschitzScale P (s * d / 2) CX CL X →
      ∀ᵐ a ∂P, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d),
          IsDivergenceFormSolution (fun x => a.field (ε⁻¹ • x)) (ball (0 : Vec d) 1) u g F →
            normalizedLqNorm (ball (0 : Vec d) (1 / 2)) (p / 2)
                (coarsenedMaximalFunction (fun x => ε * X a (ε⁻¹ • x))
                  (indicatorSqNorm (ball (0 : Vec d) 1) g)) ≤
              ENNReal.ofReal C *
                ((PDE.eLpMeanNormOn (ball (0 : Vec d) 1) 2 (fun x => euclideanNorm (g x))) ^ 2 +
                  normalizedLqNorm (ball (0 : Vec d) 1) (p / 2)
                    (fun x => ENNReal.ofReal
                      (variableMollifierConv (fun y => ε * X a (ε⁻¹ • y))
                        (indicatorSqNorm (ball (0 : Vec d) 1) F) x)))) ∧
    ∀ q : ℝ, 2 ≤ q → q < p →
      ∃ C' : ℝ, 0 < C' ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ X : CoefficientField d Λ → Vec d → ℝ, IsLipschitzScale P (s * d / 2) CX CL X →
      ∃ Y : ℝ → CoefficientField d Λ → ℝ,
        (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → OsBound P (Y ε) (s / 2) C') ∧
        ∀ᵐ a ∂P, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
          ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d),
            IsDivergenceFormSolution (fun x => a.field (ε⁻¹ • x)) (ball (0 : Vec d) 1) u g F →
              normalizedLqNorm (ball (0 : Vec d) (1 / 2)) (q / 2)
                  (fun x => ENNReal.ofReal
                    (mollifierConv ε (indicatorSqNorm (ball (0 : Vec d) 1) g) x)) ≤
                ENNReal.ofReal (Y ε a) *
                  ((PDE.eLpMeanNormOn (ball (0 : Vec d) 1) 2 (fun x => euclideanNorm (g x))) ^ 2 +
                    normalizedLqNorm (ball (0 : Vec d) 1) (p / 2)
                      (fun x => ENNReal.ofReal
                        (mollifierConv ε (indicatorSqNorm (ball (0 : Vec d) 1) F) x)))

end QSH
