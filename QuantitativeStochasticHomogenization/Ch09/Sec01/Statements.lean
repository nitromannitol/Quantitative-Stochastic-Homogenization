import QuantitativeStochasticHomogenization.AppE.Statements
import QuantitativeStochasticHomogenization.AppA.OsNotation
import QuantitativeStochasticHomogenization.Ch03.Sec04.StationaryFields
import QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17

/-!
# Section 9.1: statements of Theorem 9.1 and Lemmas 9.2–9.10

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 9 (Decay of the Parabolic Semigroup), opening and Section 9.1, AKM.txt 21511–22913.

Conventions.

* The probability space is the space of coefficient fields `CoefficientField d Λ` with a law `P`
  satisfying (0.10)–(0.11) (`LawHypotheses`); a random variable is a function of `a`, and
  "`X` is `F(U)`-measurable" is `Measurable[localSigma U] X`.
* The parabolic Green function of `a` (the book's `P(t, x, y)`) is written `G a t x y`, with
  spatial gradients `DxG a t x y = ∇ₓP(t, x, y)` and `DyG a t x y = ∇_yP(t, x, y)`; for every `a`,
  `IsParabolicGreenFunction a (G a) (DxG a) (DyG a)` (Appendix E, `AppE/Statements.lean`), which
  determines `G a` at every `t > 0` (`parabolicGreenFunction_unique_statement`). The letter `P`
  is the law, as in the rest of the repository.
* "The solution of (9.1)" is the function given by the book's formula (9.2),
  `u(t, x) = -∫ g(y) · ∇_yP(t, x, y) dy` (`semigroupSolution`). Its spatial gradient `∇u(t, ·)` is a
  weak gradient `Du a t` of `u(a, t, ·)` (`IsSolutionGradient`), given data of the statements that
  use `∇u` (Lemmas 9.2 and 9.8; batch b13), as the book's `u` is "the solution of (9.1)".
* `ā` is the homogenized matrix of Definition 1.2 (`homogenizedMatrix P`), and `P̄(t, x)` is the
  heat kernel (8.45) of `ā` (`homogenizedHeatKernel`).
* `X = O_σ(θ)` is `|X| ≤ O_σ(θ)`, written with `AEOsBound` (the convention of Remark 5.17 for
  random variables whose measurability the book does not discuss: the random variables here are
  integrals of the Green function, a function of `a` given by its defining properties).
* `|X| ≤ A ∧ O_σ(B)`, as in (9.26), (9.44), (9.50), is the pair of bounds `|X| ≤ A` almost surely
  and `|X| ≤ O_σ(B)`.
* The standing assumptions of the book: `d ≥ 2`, `Λ ≥ 1`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The heat kernel of `ā` and the solution (9.2) -/

/-- **The heat kernel of a constant matrix `A`**, (8.45), AKM.txt 19869–19873:
`P̄(t, x) = (4πt)^{-d/2} (det A)^{-1/2} exp(-x·A⁻¹x/(4t))`; with `A = ā` it is the book's `P̄`. -/
def homogenizedHeatKernel (A : Mat d) (t : ℝ) (x : Vec d) : ℝ :=
  (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(dot x (A⁻¹.mulVec x)) / (4 * t))

/-- **The solution of (9.1) by the Green function formula (9.2)**, AKM.txt 21523–21526:
`u(t, x) := -∫_{ℝ^d} g(y) · ∇_yP(t, x, y) dy`, for each coefficient field `a`. -/
def semigroupSolution (g : CoefficientField d Λ → Vec d → Vec d)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) (a : CoefficientField d Λ) (t : ℝ)
    (x : Vec d) : ℝ :=
  -∫ y, dot (g a y) (DyG a t x y)

/-- **The hypotheses of Theorem 9.1, in force throughout Section 9.1** (AKM.txt 21652–21660,
21665–21666): `P` satisfies (0.10)–(0.11); `g` is an `ℝ^d`-valued `ℤ^d`-stationary random field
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
  /-- `(a, t, x, y) ↦ DyG a t x y` is measurable. FILL: omitted measurability hypothesis (lc-coord 9 Dec 02:15Z); used by
    Lemma A.4 in the proof of Theorem 9.1, AKM.txt 22861-22866. -/
  measurable_gradY : Measurable
    (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2.1 p.2.2.2)
  /-- `(a, t, x, y) ↦ G a t x y` is measurable. FILL: omitted measurability hypothesis (as
    `measurable_gradY`; lc-coord 9 Dec 02:15Z); needed to apply Lemma 9.3 to the Section 9.1 data
    (AKM.txt 21723-21725). Statement repair G1 (check coord-check-L910-step2, ruling lc-coord2
    10 Dec 02:19Z/02:24Z). -/
  measurable_green : Measurable
    (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d => G p.1 p.2.1 p.2.2.1 p.2.2.2)

/-- **`Du` is the spatial gradient of `u`**: for every `a`, `(x, t) ↦ Du a t x` is measurable and,
for every `t > 0`, `Du a t` is the weak gradient of `u(a, t, ·)` in `ℝ^d`; and `(a, t, x) ↦ Du a t x`
is measurable (FILL: omitted measurability hypothesis (lc-coord 9 Dec 02:15Z); used by Lemma A.4 in
the proof of Theorem 9.1, AKM.txt 22861-22866). -/
def IsSolutionGradient (u : CoefficientField d Λ → ℝ → Vec d → ℝ)
    (Du : CoefficientField d Λ → ℝ → Vec d → Vec d) : Prop :=
  (∀ a, Measurable (fun z : Vec d × ℝ => Du a z.2 z.1) ∧
    ∀ t : ℝ, 0 < t → HasWeakGradient univ (u a t) (Du a t)) ∧
  Measurable (fun p : CoefficientField d Λ × ℝ × Vec d => Du p.1 p.2.1 p.2.2)

/-! ## Theorem 9.1 -/

/-- **Theorem 9.1 (Optimal decay of the parabolic semigroup)**, AKM.txt 21652–21660:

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

/-! ## Lemma 9.2 -/

/-- **Lemma 9.2**, AKM.txt 21661–21665 (proof 21667–21678):

"Lemma 9.2 There exists C(d, Λ) < ∞ such that, for every t ∈ (0, ∞),
‖u(t, ·)‖_{L∞(Rd)} + t^{1/2} ‖∇u(t, ·)‖_{L∞(Rd)} ⩽ Ct^{−1/2}. (9.8)"

The bound is deterministic (for every `a`). The book's `u` is "the solution of (9.1)" (AKM.txt
21516-21526: (9.1) and the formula (9.2)), and its proof (AKM.txt 21667-21678) uses `∇u` without
constructing it. So the gradient is given data, as in Lemma 9.8: `Du` with
`IsSolutionGradient (semigroupSolution g DyG) Du` is a hypothesis (FILL of the book's implicit
setting, batch b13), and the bound is for that `Du`.

FILL (batch b14, lc-coord2 2026-12-09T18:55Z): the book's u is the solution of (9.1)
(AKM.txt 21516-21526); Lemma 8.2 is applied to it in the proof (21667-21678). So, for every `a`,
`u = semigroupSolution g DyG a` solves (9.1) weakly in `H¹_par,loc((0, ∞) × ℝ^d)` with spatial
gradient `Du a` (`IsHalfSpaceParabolicSolution`: on every bounded cylinder `B_R × [t₀, t₁]`,
`0 < t₀ < t₁`, a `PDE.ParH1Function` that is a weak solution, `IsParabolicSolution` with `F = 0`,
the form Lemma 8.2 (`lemma_8_2`) consumes).

STATEMENT ERRATUM (L92-grad): the printed L∞ gradient bound is replaced by the local L² form the
proof (AKM.txt 21677-21678, Lemmas 8.1, 8.2) gives; L∞ is false for measurable a (lc-chk 19:21Z
REAL ERROR); approved lc-coord2 2026-12-09T19:23Z. The gradient half reads: for every `x`,
`t^{1/2} ‖∇u(t, ·)‖_{L̲²(B_{√t}(x))} ⩽ C t^{-1/2}` (`PDE.eLpMeanNormOn`, volume-normalized, of the
Euclidean norm of `Du a t`); the `L∞` bound on `u` is kept as printed. -/
def lemma_9_2_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (g : CoefficientField d Λ → Vec d → Vec d)
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (Du : CoefficientField d Λ → ℝ → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG → IsSolutionGradient (semigroupSolution g DyG) Du →
      (∀ a : CoefficientField d Λ, IsHalfSpaceParabolicSolution a
        (fun z => semigroupSolution g DyG a z.2 z.1) (fun z => Du a z.2 z.1)) →
      ∀ (a : CoefficientField d Λ) (t : ℝ), 0 < t →
        essSup (fun x => ENNReal.ofReal |semigroupSolution g DyG a t x|) volume ≤
            ENNReal.ofReal (C * t ^ (-(1 / 2 : ℝ))) ∧
          ∀ x : Vec d, ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
              PDE.eLpMeanNormOn (ball x (Real.sqrt t)) 2 (fun y => euclideanNorm (Du a t y)) ≤
            ENNReal.ofReal (C * t ^ (-(1 / 2 : ℝ)))

/-! ## Lemma 9.3 -/

/-- **The conclusions (9.10)–(9.14) of Lemma 9.3** for a family `Pr a t x y` with `y`-gradient
`DPr a t x y`, at the scale `r` and with the constant `C`:

* `Pr` is a random element of `L^∞_loc((0, r²] × ℝ^d × ℝ^d)`: for every `a`, it is bounded on
  `[τ, r²] × B_R × B_R` for `0 < τ` and `R > 0`; `DPr a t x` is the weak gradient of `Pr a t x` in
  `ℝ^d` (it enters (9.14));
* (9.10), with the integrand of (9.22) in mind: for `t ∈ (0, r²]` and `x`, the maps
  `(a, y) ↦ Pr a t x y` and `(a, y) ↦ DPr a t x y` are measurable for `F(B_r(x)) ⊗ Borel` (the
  book's "Pr(t, x, y) is F(B_r(x))-measurable" for every `y`, jointly in `y`, for the
  `y`-gradient too: the book uses both in the proof of Lemma 9.4); and, on `x ∈ B_ρ(z)`, jointly
  in `(x, y)` for `F(B_{ρ+r}(z)) ⊗ Borel` (repair G2; see the field `measurable`);
* (9.11), (9.12), (9.13), (9.14) for every `a`, `t ∈ (0, r²]`, `x, y`; the norm in (9.14) is
  volume-normalized. -/
structure IsLocalizedGreenFunction (C r : ℝ) (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (Pr : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DPr : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) : Prop where
  locallyBounded : ∀ a, ∀ τ : ℝ, 0 < τ → ∀ R : ℝ, 0 < R → ∃ M : ℝ,
    ∀ t ∈ Icc τ (r ^ 2), ∀ x ∈ ball (0 : Vec d) R, ∀ y ∈ ball (0 : Vec d) R, |Pr a t x y| ≤ M
  weakGradient : ∀ a, ∀ t ∈ Ioc (0 : ℝ) (r ^ 2), ∀ x : Vec d,
    HasWeakGradient univ (Pr a t x) (DPr a t x)
  /-- (9.10) for each `x`, and jointly in `(x', y)` with locality: on `x' ∈ B_ρ(x)`, the maps
    `(a, x', y) ↦ Pr a t x' y` and `(a, x', y) ↦ DPr a t x' y` are
    `F(B_{ρ+r}(x)) ⊗ Borel`-measurable
    (AKM.txt 21688-21725; true for the printed `P_{x',r}` with a partition of unity). Statement
    repair G2, joint-in-x locality (check coord-check-L910-S1S2, ruling lc-coord2 10 Dec
    02:19Z/02:24Z). -/
  measurable : ∀ t ∈ Ioc (0 : ℝ) (r ^ 2), ∀ x : Vec d,
    Measurable[(localSigma (ball x r)).prod inferInstance]
        (fun p : CoefficientField d Λ × Vec d => Pr p.1 t x p.2) ∧
      Measurable[(localSigma (ball x r)).prod inferInstance]
        (fun p : CoefficientField d Λ × Vec d => DPr p.1 t x p.2) ∧
      ∀ ρ : ℝ, 0 < ρ →
        Measurable[(localSigma (ball x (ρ + r))).prod inferInstance]
            (fun p : CoefficientField d Λ × (Vec d × Vec d) =>
              (ball x ρ).indicator (fun x' => Pr p.1 t x' p.2.2) p.2.1) ∧
          Measurable[(localSigma (ball x (ρ + r))).prod inferInstance]
            (fun p : CoefficientField d Λ × (Vec d × Vec d) =>
              (ball x ρ).indicator (fun x' => DPr p.1 t x' p.2.2) p.2.1)
  support : ∀ a, ∀ t ∈ Ioc (0 : ℝ) (r ^ 2), ∀ x y : Vec d, y ∉ ball x (r - 1) → Pr a t x y = 0
  mass : ∀ a, ∀ t ∈ Ioc (0 : ℝ) (r ^ 2), ∀ y : Vec d, ∫ x', Pr a t x' y = 1
  approx : ∀ a, ∀ t ∈ Ioc (0 : ℝ) (r ^ 2), ∀ x y : Vec d,
    |G a t x y - Pr a t x y| ≤
      C * t ^ (-(d : ℝ) / 2) * Real.exp (-(r ^ 2 + euclideanSq (x - y)) / (C * t))
  approxGrad : ∀ a, ∀ t ∈ Ioc (0 : ℝ) (r ^ 2), ∀ x y : Vec d,
    normalizedLqNorm (ball y (Real.sqrt t)) 2
        (fun y' => ENNReal.ofReal (euclideanNorm (DyG a t x y' - DPr a t x y'))) ≤
      ENNReal.ofReal (C * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) *
        Real.exp (-(r ^ 2 + euclideanSq (x - y)) / (C * t)))

/-- **Lemma 9.3 (Localization of P)**, AKM.txt 21688–21710:

"Lemma 9.3 (Localization of P) There exist a constant C(d, Λ) < ∞ and, for each r ∈ [2, ∞), a
random element of L∞loc((0, r²] × Rd × Rd), denoted by (t, x, y) → Pr(t, x, y) which satisfies,
for every t ∈ (0, r²] and x, y ∈ Rd, the following statements: Pr(t, x, y) is F(Br(x))-measurable,
(9.10) Pr(t, x, ·) ≡ 0 in Rd \ Br−1(x), (9.11) ∫_{Rd} Pr(t, x′, y) dx′ = 1, (9.12)
|P(t, x, y) − Pr(t, x, y)| ⩽ Ct^{−d/2} exp(−(r² + |x − y|²)/(Ct)), (9.13) and
‖∇P(t, x, ·) − ∇Pr(t, x, ·)‖_{L̲²(B√t(y))} ⩽ Ct^{−1/2−d/2} exp(−(r² + |x − y|²)/(Ct)). (9.14)"

The coefficient field is deterministic here: no law. `Pr` is chosen after the Green function
family (which is unique); the Green function gradients are its weak gradients at every time
`t > 0`, as in `IsSemigroupDecayData`. See `IsLocalizedGreenFunction` for the reading of "random
element" and of (9.10).

`(a, t, x, y) ↦ G a t x y` and `(a, t, x, y) ↦ DyG a t x y` are measurable. FILL: omitted
measurability hypothesis (lc-coord 9 Dec 02:15Z, as for Sections 9.1 and 9.2); used for the
measurability (9.10) of `Pr` and `DPr`, AKM.txt 21723-21725 ("It is clear that P_{x',r}(t, x, y)
is an F(x' + 2r□₀)-measurable random variable"), `P_{x',r}` being `G` and `DyG` at the modified
field `a_{x',r}`. Plain hypotheses, worded as the fields `measurable_green` (`IsGreenFamily`) and
`measurable_gradY` (`IsSemigroupDecayData`): the statement has no law and lists its Green function
hypotheses directly, so no existing structure fits. -/
def lemma_9_3_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∃ C : ℝ,
    ∀ (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      (∀ a, IsParabolicGreenFunction a (G a) (DxG a) (DyG a)) →
      (∀ a, ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G a t x) (DyG a t x)) →
      (∀ a, ∀ t : ℝ, 0 < t → ∀ y : Vec d,
        HasWeakGradient univ (fun z => G a t z y) (fun z => DxG a t z y)) →
      Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d => G p.1 p.2.1 p.2.2.1 p.2.2.2) →
      Measurable (fun p : CoefficientField d Λ × ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2.1 p.2.2.2) →
      ∀ r : ℝ, 2 ≤ r → ∃ (Pr : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
        (DPr : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
        IsLocalizedGreenFunction C r G DyG Pr DPr

/-! ## Lemma 9.4 -/

/-- **Lemma 9.4 (Localization of u)**, AKM.txt 21977–21994, with the definition (9.22):

"For each r ∈ [2, ∞), t ∈ (0, r²] and x ∈ Rd, we define
u′(r, t, x) := −∫_{Rd} g(y) · ∇y Pr(t, x, y) dy, (9.22) where Pr(t, x, y) is the function given by Lemma 9.3. Lemma 9.4 (Localization of u) There
exists a constant C(d, Λ) < ∞ such that for every r ∈ [2, ∞), t ∈ (0, r²] and x ∈ Rd, the random
variable u′(r, t, x) is F(Br(x))-measurable and satisfies the estimates
|u(t, x) − u′(r, t, x)| ⩽ Ct^{−1/2} exp(−r²/(Ct)) (9.23) and
|∇u(t, x) − ∇u′(r, t, x)| ⩽ Ct^{−1} exp(−r²/(Ct)). (9.24)"

`Pr` is any family with the conclusions of Lemma 9.3 with a constant `C₀`, chosen before `C`
(`C` depends on `C₀(d, Λ)`). "`F(B_r(x))`-measurable" is: almost surely equal to an
`F(B_r(x))`-measurable random variable (the integral (9.22) of the jointly measurable integrand
is `F(B_r(x))`-measurable up to a null set; the book does not discuss the exceptional set).
(9.23) holds for every `a`.

Statement erratum L94-grad: (9.24) is omitted: it bounds `∇ₓ(u − u′)` while (9.14) is a `∇_y`
bound; not true for the interface (check errata/L94-grad.md); no consumer uses it. -/
def lemma_9_4_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ C₀ : ℝ, ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (g : CoefficientField d Λ → Vec d → Vec d)
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (Du : CoefficientField d Λ → ℝ → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG → IsSolutionGradient (semigroupSolution g DyG) Du →
      ∀ r : ℝ, 2 ≤ r → ∀ (Pr : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
        (DPr : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
        IsLocalizedGreenFunction C₀ r G DyG Pr DPr →
        ∀ t ∈ Ioc (0 : ℝ) (r ^ 2),
          (∀ x : Vec d, ∃ X : CoefficientField d Λ → ℝ, Measurable[localSigma (ball x r)] X ∧
            (fun a => semigroupSolution g DPr a t x) =ᵐ[P] X) ∧
          ∀ a, ∀ x : Vec d,
            |semigroupSolution g DyG a t x - semigroupSolution g DPr a t x| ≤
              C * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(r ^ 2) / (C * t))

/-! ## The statement `S(T, K, σ)` and Lemma 9.5 -/

/-- **The statement `S(T, K, σ)`**, (9.25), AKM.txt 22002–22010: "given σ ∈ (0, 2), and
T, K ∈ [1, ∞), we denote by S(T, K, σ) the statement that, for every t ∈ [1, T], s ∈ [t, ∞) and
x ∈ Rd, ∫_{Rd} u(t, y)P̄(s, x − y) dy = Oσ(Ks^{−1/2−d/4})." (9.25) -/
def semigroupAverageBound (P : Measure (CoefficientField d Λ))
    (g : CoefficientField d Λ → Vec d → Vec d)
    (DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) (T K σ : ℝ) : Prop :=
  ∀ t ∈ Icc (1 : ℝ) T, ∀ s : ℝ, t ≤ s → ∀ x : Vec d,
    AEOsBound P (fun a => |∫ y, semigroupSolution g DyG a t y *
        homogenizedHeatKernel (homogenizedMatrix P) s (x - y)|) σ
      (K * s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4))

/-- **Lemma 9.5**, AKM.txt 22014–22018:

"Lemma 9.5 Fix σ ∈ (0, 2). There exists C(σ, d, Λ) < ∞ such that the following implication holds
for every T, K ⩾ 1: S(T, K, σ) =⇒ ∀(t, x) ∈ [1, 2T] × Rd, u(t, x) = Oσ(CKt^{−1/2−d/4})." -/
def lemma_9_5_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ σ ∈ Ioo (0 : ℝ) 2, ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (g : CoefficientField d Λ → Vec d → Vec d)
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG →
      ∀ T K : ℝ, 1 ≤ T → 1 ≤ K → semigroupAverageBound P g DyG T K σ →
        ∀ t ∈ Icc (1 : ℝ) (2 * T), ∀ x : Vec d,
          AEOsBound P (fun a => |semigroupSolution g DyG a t x|) σ
            (C * K * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4))

/-! ## Lemma 9.6 -/

/-- **Lemma 9.6**, AKM.txt 22029–22042:

"Lemma 9.6 There exist an exponent δ(d, Λ) > 0 and, for each σ ∈ (0, 2), a constant C(σ, d, Λ) < ∞
such that the following holds. Assume that for some K ∈ [1, ∞) and t ∈ [1, ∞), we have for every
x ∈ Rd that |u(t, x)| ⩽ Kt^{−1/2} ∧ Oσ(Kt^{−1/2−d/4}). (9.26) Then, for every s ∈ [t, ∞) and x ∈ Rd,
we have the estimate ∫_{Rd} u(t, y)(P(s, x, y) − P̄(s, x − y)) dy = Oσ(Cs^{−δ(2−σ)}Kt^{−1/2−d/4})."
(9.27) -/
def lemma_9_6_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧ ∀ σ ∈ Ioo (0 : ℝ) 2, ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (g : CoefficientField d Λ → Vec d → Vec d)
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG →
      ∀ K t : ℝ, 1 ≤ K → 1 ≤ t →
        (∀ x : Vec d, (∀ᵐ a ∂P, |semigroupSolution g DyG a t x| ≤ K * t ^ (-(1 / 2 : ℝ))) ∧
          AEOsBound P (fun a => |semigroupSolution g DyG a t x|) σ
            (K * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4))) →
        ∀ s : ℝ, t ≤ s → ∀ x : Vec d,
          AEOsBound P (fun a => |∫ y, semigroupSolution g DyG a t y *
              (G a s x y - homogenizedHeatKernel (homogenizedMatrix P) s (x - y))|) σ
            (C * s ^ (-(δ * (2 - σ))) * K * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4))

/-! ## Lemma 9.7 -/

/-- **Lemma 9.7**, AKM.txt 22165–22170:

"Lemma 9.7 There exists C(d, Λ) < ∞ such that for every t ∈ [1, ∞), s ∈ [t, ∞) and x ∈ Rd,
∫_{Rd} u(t, y)P̄(s, x − y) dy = O2(Ct^{d/4}s^{−1/2−d/4}). (9.30)" -/
def lemma_9_7_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (g : CoefficientField d Λ → Vec d → Vec d)
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG →
      ∀ t : ℝ, 1 ≤ t → ∀ s : ℝ, t ≤ s → ∀ x : Vec d,
        AEOsBound P (fun a => |∫ y, semigroupSolution g DyG a t y *
            homogenizedHeatKernel (homogenizedMatrix P) s (x - y)|) 2
          (C * t ^ ((d : ℝ) / 4) * s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4))

/-! ## Lemma 9.8 -/

/-- **Lemma 9.8**, AKM.txt 22367–22375:

"Lemma 9.8 For every t1, s ∈ [1, ∞), t2 ∈ [t1, ∞), and x ∈ Rd, we have
∫_{Rd} u(t2, y)P̄(s, x − y) dy = ∫_{Rd} u(t1, y)P̄(s + t2 − t1, x − y) dy
+ ∫_{t1}^{t2} ∫_{Rd} (ā − a(y))∇u(t, y) · ∇P̄(s + t2 − t, x − y) dy dt. (9.38)"

An identity for every coefficient field `a`; `∇P̄(s + t₂ − t, x − y)` is the gradient in `y` of
`y ↦ P̄(s + t₂ − t, x − y)`, the reading under which the book's proof (AKM.txt 22383–22405,
`∫ ∂ₜu P̄ = −∫ a∇u · ∇_y[P̄(·, x − y)]`) is consistent. -/
def lemma_9_8_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ →
    ∀ (P : Measure (CoefficientField d Λ)) (g : CoefficientField d Λ → Vec d → Vec d)
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (Du : CoefficientField d Λ → ℝ → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG → IsSolutionGradient (semigroupSolution g DyG) Du →
      ∀ (a : CoefficientField d Λ) (t₁ s t₂ : ℝ), 1 ≤ t₁ → 1 ≤ s → t₁ ≤ t₂ → ∀ x : Vec d,
        ∫ y, semigroupSolution g DyG a t₂ y *
            homogenizedHeatKernel (homogenizedMatrix P) s (x - y) =
          (∫ y, semigroupSolution g DyG a t₁ y *
              homogenizedHeatKernel (homogenizedMatrix P) (s + t₂ - t₁) (x - y)) +
            ∫ t in t₁..t₂, ∫ y, dot ((homogenizedMatrix P - a y).mulVec (Du a t y))
              (gradient
                (fun y' => homogenizedHeatKernel (homogenizedMatrix P) (s + t₂ - t) (x - y')) y)

/-! ## Lemma 9.9 -/

/-- **Lemma 9.9**, AKM.txt 22415–22427:

"Lemma 9.9 Fix σ ∈ (0, d) and α ∈ (0, Λ⁻¹). There exist an exponent δ(d, Λ) > 0, a constant
C(σ, α, d, Λ) < ∞, and, for each x ∈ Rd, a random variable Yσ(x) satisfying Yσ(x) ⩽ Oσ(C) (9.39)
such that for every x, y ∈ Rd, t ⩾ 1 ∨ Yσ²(y) and s ⩾ 1 ∨ Yσ²(x), we have
|∫_{Rd} (a(z) − ā)∇x P(t, z, y) · ∇P̄(s, x − z) dz|
⩽ Ct^{−δ(d−σ)−1/2} s^{−1/2} (t + s)^{−d/2} exp(−α|x − y|²/(4(t + s)))." (9.40)

The exponent `δ(d, Λ)` is chosen before `σ` and `α`, as its dependence says; the random variables
`Y_σ(x)` after the law (they are random variables of the law), and (9.40) holds for almost every
`a` under the law (the proof takes `Y_σ` from Lemma 3.17, Proposition 6.2 and Theorem 8.20, which
are almost sure statements). `∇ₓP(t, z, y)` is the gradient of
`P(t, ·, y)` at `z`.

`Y_σ(x) ⩾ 0`: the book's `Y_σ` is a length scale (its square is a time threshold), built from scales
`⩾ 1`; `OsBound` controls only `max(Y, 0)`. Statement repair S1, a completion (check
coord-check-L910-S1S2, ruling lc-coord2 10 Dec 02:19Z/02:24Z).

Statement repair L99-ts (statement erratum, ruling lc-coord2 10 Dec 11:22Z, check coord-check-L99-ts): the
hypothesis `t ≤ s`. The print has no relation between `s` and `t`. For `s ≪ t`, (9.40) fails for
non-degenerate laws. The leading term of the left side is
`−∑_k ∂_kP̄(t, x − y) ∂_s(φ_{e_k} ∗ P̄(s, ·))(x)`, of order `t^{-1/2-d/2}` with no gain `t^{-δ}`.
The printed Step 1 uses `t ≤ s` implicitly, in its bound `C t^{-1} s^{-1/2}` (AKM.txt 22516-22520).
The only use, Lemma 9.10 (AKM.txt 22629-22636), has time `t/2` and `s ⩾ t`. -/
def lemma_9_9_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧
    ∀ σ ∈ Ioo (0 : ℝ) d, ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (g : CoefficientField d Λ → Vec d → Vec d)
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG →
      ∃ Y : Vec d → CoefficientField d Λ → ℝ, (∀ x a, 0 ≤ Y x a) ∧
        (∀ x : Vec d, OsBound P (Y x) σ C) ∧
        ∀ᵐ a ∂P, ∀ (x y : Vec d) (t s : ℝ),
          max 1 (Y y a ^ 2) ≤ t → max 1 (Y x a ^ 2) ≤ s →
          t ≤ s →
          |∫ z, dot ((a z - homogenizedMatrix P).mulVec (DxG a t z y))
              (gradient (homogenizedHeatKernel (homogenizedMatrix P) s) (x - z))| ≤
            C * t ^ (-(δ * (d - σ)) - 1 / 2) * s ^ (-(1 / 2 : ℝ)) * (t + s) ^ (-(d : ℝ) / 2) *
              Real.exp (-α * euclideanSq (x - y) / (4 * (t + s)))

/-! ## Lemma 9.10 -/

/-- **Lemma 9.10**, AKM.txt 22586–22597:

"Lemma 9.10 The exist an exponent δ(d, Λ) > 0 and, for each σ ∈ (1, 2), a constant C(σ, d, Λ) < ∞
such that the following holds. Assume that for some K ∈ [1, ∞) and t ∈ [1, ∞), we have for every
x ∈ Rd that |u(t/2, x)| ⩽ Kt^{−1/2} ∧ Oσ(Kt^{−1/2−d/4}). (9.44) Then, for every s ∈ [t, ∞) and
x ∈ Rd, we have the estimate
∫_{Rd} (ā − a(y))∇u(t, y) · ∇P̄(s, x − y) dy = Oσ(CKt^{−δ(2−σ)−1}s^{−1/2−d/4})." (9.45) -/
def lemma_9_10_statement : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧ ∀ σ ∈ Ioo (1 : ℝ) 2, ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (g : CoefficientField d Λ → Vec d → Vec d)
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (Du : CoefficientField d Λ → ℝ → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG → IsSolutionGradient (semigroupSolution g DyG) Du →
      ∀ K t : ℝ, 1 ≤ K → 1 ≤ t →
        (∀ x : Vec d,
          (∀ᵐ a ∂P, |semigroupSolution g DyG a (t / 2) x| ≤ K * t ^ (-(1 / 2 : ℝ))) ∧
          AEOsBound P (fun a => |semigroupSolution g DyG a (t / 2) x|) σ
            (K * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4))) →
        ∀ s : ℝ, t ≤ s → ∀ x : Vec d,
          AEOsBound P (fun a => |∫ y, dot ((homogenizedMatrix P - a y).mulVec (Du a t y))
              (gradient (homogenizedHeatKernel (homogenizedMatrix P) s) (x - y))|) σ
            (C * K * t ^ (-(δ * (2 - σ)) - 1) * s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4))

end QSH
