import QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QuantitativeStochasticHomogenization.AppA.OsNotation
import QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import QuantitativeStochasticHomogenization.AppD.MaximalFunction

/-!
# Section 7.1: statements of Theorem 7.1, Proposition 7.3 and Lemma 7.6

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 7, Section 7.1 (Interior Calderón-Zygmund Estimates).

As in Chapter 6 (`Ch06/Sec03/Statements.lean`), the main statements are deterministic: a
coefficient field `a` and a scale function `ρ : ℝ^d → ℝ` at which the Lipschitz estimate of
Theorem 3.3 holds are given as data (`LipschitzEstimateAbove`); the book's random scale `X`
(Remark 3.13) enters only through the separate statements `lipschitzScale_exists_statement`
(Theorem 3.3 with the scale of Remark 3.13, 2-Lipschitz by (3.84)) and `theorem_7_1_statement`
(the printed form of Theorem 7.1).

Defined here:

* the coarsened maximal function `M_{δ(·)} f(x) = sup_{r > δ(x)} ⨍_{B_r(x)} |f|`
  (`coarsenedMaximalFunction`) and the variable mollification `ζ_{δ(·)} ∗ f (x) = (ζ_{δ(x)} ∗ f)(x)`
  (`variableMollifierConv`), both of the opening of Section 7.1;
* the normalized `L̲^q(U)` norm of an extended-valued function (`normalizedLqNorm`), used for the
  maximal functions, which may take the value `∞`;
* the weak solutions of `-∇·(a∇u) = ∇·F` in `U` (`IsDivergenceFormSolution`), the Lipschitz estimate
  (3.17)-(3.18) above a scale function at every centre (`LipschitzEstimateAbove`) and the random
  scale of Remark 3.13 (`IsLipschitzScale`);
* the statements, as `Prop`s: `proposition_7_3_statement`, `lemma_7_6_statement`,
  `theorem_7_1_maximal_statement` ((7.4), deterministic), `theorem_7_1_mollified_statement`
  ((7.5), deterministic), `lipschitzScale_exists_statement` and `theorem_7_1_statement`.

Lemma 7.2 is not restated: `lemma_7_2_ball` (`Ch07/Sec01/Lemma72.lean`) with `R = 1` is the form
that Proposition 7.3 uses. Differences with the printed statements are listed in the docstrings.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The coarsened maximal function, the variable mollification, normalized norms -/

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

/-! ## Weak solutions and the Lipschitz estimate above a scale -/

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

/-! ## The deterministic statements -/

/-- **Proposition 7.3** (7.16). For `p ∈ (2, ∞)`, `d ≥ 1` and `Λ ≥ 1` there are `δ₀(p, d, Λ) > 0` and
`C(p, d, Λ) < ∞` such that for every `δ ∈ (0, δ₀]`, every `a ∈ Ω` and symmetric constant matrix
`a₀` with `sup_{B_1} |a - a₀| ≤ δ` and every `u ∈ H¹(B_1)`,
`‖∇u‖_{L̲^p(B_{1/2})} ≤ C (‖∇u‖_{L̲²(B_1)} + ‖∇·(a∇u)‖_{W̲^{-1,p}(B_1)})`,
the last norm being the normalized norm of Definition B.4 (`negativeSobolevOneNorm`) of the
distribution `∇·(a∇u)`, whose flux is `a∇u`.

Differences with the print: the matrix norm of `|a - a₀|` is the operator norm for the Euclidean
norm (any other norm changes `δ₀` by a factor `C(d)`); the sup is pointwise on `B_1`; the estimate
is an inequality in `[0, ∞]`, so that `∇u ∈ L^p(B_{1/2})` is part of the conclusion when the right
side is finite. The print's `1/2 Id ≤ a₀ ≤ 2 Id` in the proof holds only for `Λ ≤ 3/2`
(`a₀ ≤ (Λ + δ₀) Id`); the constants depend on `Λ`, as `(7.17)` does. -/
def proposition_7_3_statement : Prop :=
  ∀ (d : ℕ) (Λ p : ℝ), 1 ≤ d → 1 ≤ Λ → 2 < p →
  ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
  ∀ (a : CoefficientField d Λ) (a₀ : Mat d), a₀.transpose = a₀ →
    (∀ x ∈ ball (0 : Vec d) 1, ∀ ξ : Vec d,
      euclideanNorm ((a x - a₀).mulVec ξ) ≤ δ * euclideanNorm ξ) →
  ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), H1 (ball (0 : Vec d) 1) u g →
    PDE.eLpMeanNormOn (ball (0 : Vec d) (1 / 2)) (ENNReal.ofReal p)
        (fun x => euclideanNorm (g x)) ≤
      ENNReal.ofReal C *
        (PDE.eLpMeanNormOn (ball (0 : Vec d) 1) 2 (fun x => euclideanNorm (g x)) +
          negativeSobolevOneNorm p (ball (0 : Vec d) 1) (fun _ => 0)
            (fun x => (a x).mulVec (g x)))

/-- **Lemma 7.6** (7.18), deterministic form. For `d ≥ 1`, `Λ ≥ 1`, `CL > 0` and `p ∈ (2, ∞)` there
is `C(d, p, Λ, CL)` such that for every coefficient field `a`, every positive 2-Lipschitz scale
function `ρ` above which the Lipschitz estimate (3.17)-(3.18) with constant `CL` holds on balls at
every centre, every `F ∈ L²(B_1; ℝ^d)` and every solution `u ∈ H¹(B_1)` of `-∇·(a∇u) = ∇·F` in `B_1`,
`‖M_ρ(1_{B_1} |∇u|²)‖_{L̲^{p/2}(B_{1/2})} ≤ C ‖∇u‖²_{L̲²(B_1)} + C ‖M_ρ(1_{B_1} |F|²)‖_{L̲^{p/2}(B_1)}`.

Differences with the print: `p ∈ (2, ∞)` (the print: `[2, ∞)`; the proof through Lemma 7.2 requires
`p > 2`, and the truth of (7.18) at `p = 2` is not decided here); the scale is a
general function `ρ`, the book's being `ρ = ε X(·/ε)` for `a^ε = a(·/ε)`, for which the Lipschitz
estimate is Theorem 3.3 rescaled; the dependence of `C` on the constant of Theorem 3.3 and on
`Λ` is explicit (the print: `C(d, p)`); the norms in (7.18) are those of `L^{p/2}`, as in (7.4) (the
text source loses the exponents; they are read as `L^{p/2}`, as in (7.4) and as the proof's
`f, g ∈ L^p` requires). -/
def lemma_7_6_statement : Prop :=
  ∀ (d : ℕ) (Λ CL p : ℝ), 1 ≤ d → 1 ≤ Λ → 0 < CL → 2 < p →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (ρ : Vec d → ℝ), (∀ x, 0 < ρ x) →
    (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → LipschitzEstimateAbove a.field ρ CL →
  ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d),
    IsDivergenceFormSolution a.field (ball (0 : Vec d) 1) u g F →
      normalizedLqNorm (ball (0 : Vec d) (1 / 2)) (p / 2)
          (coarsenedMaximalFunction ρ (indicatorSqNorm (ball (0 : Vec d) 1) g)) ≤
        ENNReal.ofReal C *
          ((PDE.eLpMeanNormOn (ball (0 : Vec d) 1) 2 (fun x => euclideanNorm (g x))) ^ 2 +
            normalizedLqNorm (ball (0 : Vec d) 1) (p / 2)
              (coarsenedMaximalFunction ρ (indicatorSqNorm (ball (0 : Vec d) 1) F)))

/-- **Theorem 7.1, (7.4)**, deterministic form: under the hypotheses of `lemma_7_6_statement`,
`‖M_ρ(1_{B_1} |∇u|²)‖_{L̲^{p/2}(B_{1/2})} ≤ C ‖∇u‖²_{L̲²(B_1)} + C ‖ζ_ρ ∗ 1_{B_1} |F|²‖_{L̲^{p/2}(B_1)}`,
with `ζ_ρ ∗ f (x) = (ζ_{ρ(x)} ∗ f)(x)` (`variableMollifierConv`). The book gets it from Lemma 7.6 and the
strong `(p/2, p/2)` estimate for the maximal function (Lemma D.4), which uses that `ρ` is
2-Lipschitz. For `p = 2` it does not hold with a constant independent of the scale (the example
in CORRESPONDENCE.md, Section 7.1). -/
def theorem_7_1_maximal_statement : Prop :=
  ∀ (d : ℕ) (Λ CL p : ℝ), 1 ≤ d → 1 ≤ Λ → 0 < CL → 2 < p →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (ρ : Vec d → ℝ), (∀ x, 0 < ρ x) →
    (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → LipschitzEstimateAbove a.field ρ CL →
  ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d),
    IsDivergenceFormSolution a.field (ball (0 : Vec d) 1) u g F →
      normalizedLqNorm (ball (0 : Vec d) (1 / 2)) (p / 2)
          (coarsenedMaximalFunction ρ (indicatorSqNorm (ball (0 : Vec d) 1) g)) ≤
        ENNReal.ofReal C *
          ((PDE.eLpMeanNormOn (ball (0 : Vec d) 1) 2 (fun x => euclideanNorm (g x))) ^ 2 +
            normalizedLqNorm (ball (0 : Vec d) 1) (p / 2)
              (fun x => ENNReal.ofReal
                (variableMollifierConv ρ (indicatorSqNorm (ball (0 : Vec d) 1) F) x)))

/-- **Theorem 7.1, (7.5)**, deterministic form. For `q ∈ [2, p)` there is `C(q, p, d, Λ, CL)` such
that, under the hypotheses of `lemma_7_6_statement` and with `ε ∈ (0, 1/2]` and `ε ≤ ρ`,
`‖ζ_ε ∗ 1_{B_1} |∇u|²‖_{L̲^{q/2}(B_{1/2})} ≤ C Z (‖∇u‖²_{L̲²(B_1)} + ‖ζ_ε ∗ 1_{B_1} |F|²‖_{L̲^{p/2}(B_1)})`
with `Z = ‖(ρ/ε)^d‖_{L̲^{m}(B_{1/2})}`, `1/m = 2/q - 2/p`. This is the book's proof: the pointwise bound
`M_ε f ≤ (ρ/ε)^d M_ρ f`, Hölder's inequality on `B_{1/2}` and (7.4); for `ρ = ε X(·/ε)`,
`Z = ‖X(·/ε)^d‖_{L̲^m(B_{1/2})}`.

Differences with the print: the factor `Z` multiplies both terms (the print's (7.5) has the constant
`C` on the first term and the random variable on the second only; the Hölder argument of the proof
gives `Z` on both); `ε ≤ 1/2` ensures that `ζ_ε ∗ 1_{B_1} |∇u|²` is the mollification of `|∇u|²`
itself on `B_{1/2}`; the print's `ζ_ε ∗ |F|²` on `B_1` is read as `ζ_ε ∗ 1_{B_1} |F|²`, as in (7.4). -/
def theorem_7_1_mollified_statement : Prop :=
  ∀ (d : ℕ) (Λ CL p q : ℝ), 1 ≤ d → 1 ≤ Λ → 0 < CL → 2 ≤ q → q < p →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (ρ : Vec d → ℝ), (∀ x, 0 < ρ x) →
    (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → LipschitzEstimateAbove a.field ρ CL →
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → (∀ x, ε ≤ ρ x) →
  ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d),
    IsDivergenceFormSolution a.field (ball (0 : Vec d) 1) u g F →
      normalizedLqNorm (ball (0 : Vec d) (1 / 2)) (q / 2)
          (fun x => ENNReal.ofReal
            (mollifierConv ε (indicatorSqNorm (ball (0 : Vec d) 1) g) x)) ≤
        ENNReal.ofReal C *
          normalizedLqNorm (ball (0 : Vec d) (1 / 2)) (p * q / (2 * (p - q)))
              (fun x => ENNReal.ofReal ((ρ x / ε) ^ d)) *
          ((PDE.eLpMeanNormOn (ball (0 : Vec d) 1) 2 (fun x => euclideanNorm (g x))) ^ 2 +
            normalizedLqNorm (ball (0 : Vec d) 1) (p / 2)
              (fun x => ENNReal.ofReal
                (mollifierConv ε (indicatorSqNorm (ball (0 : Vec d) 1) F) x)))

/-! ## The stochastic link and the printed form of Theorem 7.1 -/

/-- **The scale of Remark 3.13 for Theorem 3.3, with (3.84)**: for `d ≥ 2`, `Λ > 1` (the hypothesis of
Theorem 3.3) and `s ∈ (0, d)` there are constants `CX`, `CL` such that for every law satisfying
(0.10)-(0.11) there is a jointly measurable scale `X(a, x) ≥ 1`, `O_s(CX)` at every `x`, 2-Lipschitz
in `x`, above which Theorem 3.3 holds with constant `CL` on balls centred at every `x`. This is
not in the library: Theorem 3.3 is for the centre `0` (`theorem_3_3`), the scale at every `x` of
Remark 3.13 is not 2-Lipschitz (`theorem_3_8_i_one_at`), and the book's infimum construction
`inf_y (X(y) + 2|x - y|)` with the comparison of balls `B_r(x) ⊆ B_{2r}(y)` is to be added. -/
def lipschitzScale_exists_statement : Prop :=
  ∀ (d : ℕ) (Λ s : ℝ), 2 ≤ d → 1 < Λ → 0 < s → s < d →
  ∃ CX CL : ℝ, 0 < CX ∧ 0 < CL ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → Vec d → ℝ, IsLipschitzScale P s CX CL X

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
