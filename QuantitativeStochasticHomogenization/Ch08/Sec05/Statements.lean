import QuantitativeStochasticHomogenization.AppE.Statements
import QuantitativeStochasticHomogenization.Ch09.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch07.Sec01.Statements
import QuantitativeStochasticHomogenization.Ch08.Sec01.ParabolicSolutions
import QuantitativeStochasticHomogenization.Ch04.Opening

/-!
# Section 8.5: statements of Theorems 8.15, 8.16, Lemma 8.19 and Remark 8.14

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 8, Section 8.5 (Decay of the Green Functions and Their Gradients), AKM.txt 19820-20606.

Statements only. As in Sections 6.3, 7.1 and 8.2, the main statements are deterministic:

* the parabolic Green function is the predicate `IsParabolicGreenFunction a P DxP DyP` of
  Appendix E (`AppE/Statements.lean`), with the extra regularity used in the
  proofs (`IsParabolicGreenRegular`: gradients at every time, the mixed derivative `DDP`) and the
  bounds of Proposition E.1 as explicit hypotheses with an exponent `α₁` and a constant `K`
  ((8.47)/(E.7) `NashAronsonUpperBound`; (E.8) `GreenGradientEnergyBound`);
* the random scale `X_σ(x)` of Remark 8.14 is replaced by a scale function `X` above which the
  parabolic `C^{0,1}`-type estimate (8.24) of Theorem 8.7 holds at every centre
  (`ParabolicLipschitzEstimateAbove`), or the elliptic one (3.17) of Theorem 3.3
  (`LipschitzEstimateAbove`) for Theorem 8.16;
* the elliptic Green function of Theorem 8.16 is `ellipticGreenOf P`, the formulas (8.49)-(8.50)
  of Section 9.2 (`ellipticGreenOf`, `Ch09/Sec02/Statements.lean`).

The printed random forms are separate: (8.54) is `theorem_8_15_random_statement`, (8.55)-(8.57)
with the random scale is `theorem_8_16_random_statement`, and the
construction of `X_σ(x)` in Remark 8.14 is `remark_8_14_statement`.

Conventions: space-time points are `(x, t)`, space first (Section 8.1); the balls `B_r(x)` of the
norms are `ball x r`, the open Euclidean balls `{y | |y - x| < r}` of the library
(`Front/Notation.lean`), also in the step (8.62). Quantities that may be infinite (the
convolution of Lemma 8.19, `Γ_p[g]`) are in `[0, ∞]`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Notation -/

/-- The Frobenius norm `|M| = (∑_{i,j} M_{ij}²)^{1/2}` of a matrix, the pointwise norm of
`∇_x ∇_y P` in (8.53) and of `∇_x ∇_y G` in (8.57). -/
def matFrobeniusNorm (M : Mat d) : ℝ :=
  Real.sqrt (∑ i, ∑ j, M i j ^ 2)

/-- The volume-normalized `L^p(U)` norm `‖f‖_{L̲^p(U)} = (|U|⁻¹ ∫_U |f|^p)^{1/p}`, in `[0, ∞]`: the
norm of the conclusions (8.51)-(8.57) (the spatial analogue of `spaceTimeMeanLpNorm`). Each
conclusion also states `MemLp`, since a bound on this norm in `[0, ∞]` is used together with the
membership of the function in `L^p(U)`. -/
def setMeanLpNorm {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] (μ : Measure X)
    (U : Set X) (p : ℝ≥0∞) (f : X → E) : ℝ≥0∞ :=
  eLpNorm f p ((μ U)⁻¹ • μ.restrict U)

/-! ## Regularity of the Green function used in Section 8.5 -/

/-- **The regularity of the Green function used in Section 8.5**, beyond `IsParabolicGreenFunction`:

1. at every time `t > 0` (not only almost every), `DxP t · y` and `DyP t x ·` are the weak gradients
   of `P(t, ·, y)` and `P(t, x, ·)`: (8.51)-(8.53) are bounds at the single time `t`;
2. `DDP t x y i j = ∂_{y_j} ∂_{x_i} P(t, x, y)`: for almost every `x` and every `i`,
   `y ↦ ∂_{x_i} P(t, x, y)` has the weak gradient `DDP t x · i` at every `t > 0`, and
   `(y, τ) ↦ ∂_{x_i} P(τ, x, y)` solves the equation in `(0, ∞) × ℝ^d` (AKM 20134-20136: "the
   function (s, y) → ∂_{x_i} P(t, x, s, y) also solves the backwards equation", with `τ = t - s`).

Both hold for the Green function of Proposition E.1 by interior regularity (time derivatives of
solutions are solutions); they are not part of the predicate of Appendix E. -/
def IsParabolicGreenRegular {Λ : ℝ} (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
    (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d) : Prop :=
  (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) ∧
  (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) ∧
  ∀ᵐ x, ∀ i : Fin d,
    (∀ t, 0 < t → HasWeakGradient univ (fun y => DxP t x y i) (fun y j => DDP t x y i j)) ∧
    IsHalfSpaceParabolicSolution a (fun z => DxP z.2 x z.1 i) (fun z j => DDP z.2 x z.1 i j)

/-- **The Nash–Aronson upper bound** (8.47), (E.7) with exponent `α` and constant `K`:
`|P(t, x, y)| ≤ K t^{-d/2} exp(-α|x - y|²/(4t))` for every `t > 0` and `x, y`. -/
def NashAronsonUpperBound (P : ℝ → Vec d → Vec d → ℝ) (α K : ℝ) : Prop :=
  ∀ t x y, 0 < t →
    |P t x y| ≤ K * t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t))

/-- **The gradient bound (E.8) of Proposition E.1** with exponent `α` and constant `K`: for every
`t > 0`, `x, y` and `r ∈ (0, √t/2]`,
`r (‖∇_x P(·, ·, y)‖_{L̲²(Q_r(t,x))} + ‖∇_y P(·, x, ·)‖_{L̲²(Q_r(t,y))}) ≤ K t^{-d/2} exp(-α|x-y|²/(4t))`,
as in Proposition E.1 (`AppE/Statements.lean`). Cited in Step 3 of the proof of Lemma 8.19 (AKM 20476-20479). -/
def GreenGradientEnergyBound (DxP DyP : ℝ → Vec d → Vec d → Vec d)
    (α K : ℝ) : Prop :=
  ∀ t x y, 0 < t → ∀ r : ℝ, 0 < r → r ≤ Real.sqrt t / 2 →
    r * (vectorRms volume (backwardCylinder x t r) (fun z => DxP z.2 z.1 y) +
        vectorRms volume (backwardCylinder y t r) (fun z => DyP z.2 x z.1)) ≤
      K * t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t))

/-- **The parabolic `C^{0,1}`-type estimate (8.24) above the scale `ρ`, at every centre**: for every
`x`, every final time `t₀`, every `R ≥ ρ(x)`, every weak solution `u ∈ H¹_par(Q_R(t₀, x))` of
`∂_t u - ∇·(a∇u) = 0` and every `r ∈ [ρ(x), R]`,
`r⁻¹ ‖u - (u)_{Q_r(t₀,x)}‖_{L̲²(Q_r(t₀,x))} ≤ C R⁻¹ ‖u - (u)_{Q_R(t₀,x)}‖_{L̲²(Q_R(t₀,x))}`.
This is the conclusion of Theorem 8.7 at the centre `(t₀, x)` (the coefficients do not depend on
time), with `ρ = X_σ` of Remark 8.14. -/
def ParabolicLipschitzEstimateAbove {Λ : ℝ} (a : CoefficientField d Λ) (ρ : Vec d → ℝ) (C : ℝ) :
    Prop :=
  ∀ (x : Vec d) (t₀ R : ℝ), ρ x ≤ R →
    ∀ u : PDE.ParH1Function (ball x R) (Ioo (t₀ - R ^ 2) t₀),
      IsParabolicSolution a (ball x R) (Ioo (t₀ - R ^ 2) t₀) u (fun _ => 0) →
      ∀ r : ℝ, 0 < r → ρ x ≤ r → r ≤ R →
        1 / r * scalarRms volume (backwardCylinder x t₀ r)
            (fun z => u.toFun z - ⨍ w in backwardCylinder x t₀ r, u.toFun w) ≤
          C / R * scalarRms volume (backwardCylinder x t₀ R)
            (fun z => u.toFun z - ⨍ w in backwardCylinder x t₀ R, u.toFun w)

/-! ## Theorem 8.15 -/

/-- **Theorem 8.15** (8.51)-(8.53), deterministic form. For `d ≥ 2`, `Λ ≥ 1`, `0 < α < α₁`, `K > 0`
and `CL > 0` there is `C(α, α₁, K, CL, d, Λ)` such that, for every coefficient field `a`, every
Green function data `P` with the Nash–Aronson bound with exponent `α₁` and constant `K`, and every
scale `X ≥ 1` above which (8.24) holds at every centre with constant `CL`:

* (8.51) for `√t ≥ X(x)` and `r ∈ [X(x), √t]`,
  `‖∇_x P(t, ·, y)‖_{L̲²(B_r(x))} ≤ C t^{-d/2-1/2} exp(-α|x-y|²/(4t))`;
* (8.52) for `√t ≥ X(y)` and `r ∈ [X(y), √t]`, the same bound for `‖∇_y P(t, x, ·)‖_{L̲²(B_r(y))}`;
* (8.53) for `√t ≥ X(x) ∨ X(y)`, `r ∈ [X(x), √t]`, `r' ∈ [X(y), √t]`,
  `‖∇_x ∇_y P(t, ·, ·)‖_{L̲²(B_r(x) × B_{r'}(y))} ≤ C t^{-d/2-1} exp(-α|x-y|²/(4t))`.

The printed statement is the case `X = X_σ` of Remark 8.14, `CL` the constant of Theorem 8.7 for
`σ`, and `α₁ = (α + Λ⁻¹)/2` with `K` the constant of Proposition E.1 for `α₁` (the proof's
`α' = (α + Λ⁻¹)/2`), so that `C` depends on `(σ, α, d, Λ)` as printed.

`DxP` is jointly measurable in `(x', y', τ)` and `DDP t` in `(x', y')` for every `t`: (8.53) is a
norm on a product of balls at one time `t`, and its printed proof exchanges the integrals over
`Q_r(t, x)` and `Q_r(s, y)` (AKM 20150-20168); the approved `IsParabolicGreenRegular` fixes these
only section-wise (ruling lc-coord 10 Dec 03:32Z). -/
def theorem_8_15_statement : Prop :=
  ∀ (d : ℕ) (Λ α α₁ K CL : ℝ), 2 ≤ d → 1 ≤ Λ → 0 < α → α < α₁ → 0 < K → 0 < CL →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
    (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d) (X : Vec d → ℝ),
    IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
    (∀ i : Fin d, Measurable (fun p : Vec d × (Vec d × ℝ) => DxP p.2.2 p.1 p.2.1 i)) →
    (∀ (t : ℝ) (i j : Fin d), Measurable (fun q : Vec d × Vec d => DDP t q.1 q.2 i j)) →
    NashAronsonUpperBound P α₁ K →
    (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
    (∀ (x y : Vec d) (t : ℝ), 0 < t → X x ≤ Real.sqrt t →
      ∀ r : ℝ, X x ≤ r → r ≤ Real.sqrt t →
        MemLp (fun x' => DxP t x' y) 2 (volume.restrict (ball x r)) ∧
        setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DxP t x' y)) ≤
          ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) ∧
    (∀ (x y : Vec d) (t : ℝ), 0 < t → X y ≤ Real.sqrt t →
      ∀ r : ℝ, X y ≤ r → r ≤ Real.sqrt t →
        MemLp (fun y' => DyP t x y') 2 (volume.restrict (ball y r)) ∧
        setMeanLpNorm volume (ball y r) 2 (fun y' => euclideanNorm (DyP t x y')) ≤
          ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) ∧
    ∀ (x y : Vec d) (t : ℝ), 0 < t → max (X x) (X y) ≤ Real.sqrt t →
      ∀ r r' : ℝ, X x ≤ r → r ≤ Real.sqrt t → X y ≤ r' → r' ≤ Real.sqrt t →
        MemLp (fun q : Vec d × Vec d => fun i j => DDP t q.1 q.2 i j) 2
          (volume.restrict (ball x r ×ˢ ball y r')) ∧
        setMeanLpNorm volume (ball x r ×ˢ ball y r') 2
            (fun q => matFrobeniusNorm (DDP t q.1 q.2)) ≤
          ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))

/-- **(8.54)**, the random form of (8.51) (Remark 8.18). For `d ≥ 2`, `Λ ≥ 1`, `σ ∈ (0, 2)`,
`α ∈ (0, Λ⁻¹)` and a function `K` there is `C` such that, for every law satisfying (0.10)-(0.11)
and every jointly measurable family of Green function data `P_a` with the Nash–Aronson bound with
constant `K(α₁)` for every `α₁ ∈ (0, Λ⁻¹)`, for every `x, y` and `t ≥ 1`,
`‖∇_x P(t, ·, y)‖_{L̲²(B_1(x))} ≤ O_σ(C t^{-d/2-1/2} exp(-α|x-y|²/(4t)))`.

With `K` the constant function of Proposition E.1, `C` depends on `(σ, α, d, Λ)` as printed. The
measurability hypothesis on the family makes the left side a random variable; for the Green
function of Appendix E it is a property of the construction. -/
def theorem_8_15_random_statement : Prop :=
  ∀ (d : ℕ) (Λ σ α : ℝ) (K : ℝ → ℝ), 2 ≤ d → 1 ≤ Λ → 0 < σ → σ < 2 → 0 < α → α < Λ⁻¹ →
  ∃ C : ℝ, 0 < C ∧ ∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
  ∀ (P : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxP DyP : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (DDP : CoefficientField d Λ → ℝ → Vec d → Vec d → Mat d),
    (∀ a, IsParabolicGreenFunction a (P a) (DxP a) (DyP a)) →
    (∀ a, IsParabolicGreenRegular a (P a) (DxP a) (DyP a) (DDP a)) →
    (∀ a α₁, 0 < α₁ → α₁ < Λ⁻¹ → NashAronsonUpperBound (P a) α₁ (K α₁)) →
    (∀ t y, Measurable (fun q : CoefficientField d Λ × Vec d => DxP q.1 t q.2 y)) →
    ∀ (x y : Vec d) (t : ℝ), 1 ≤ t →
      (∀ᵐ a ∂Pr, MemLp (fun x' => DxP a t x' y) 2 (volume.restrict (ball x 1))) ∧
      AEOsBound Pr
        (fun a => (setMeanLpNorm volume (ball x 1) 2 (fun x' => euclideanNorm (DxP a t x' y))).toReal)
        σ (C * t ^ (-(d : ℝ) / 2 - 1 / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))

/-! ## Theorem 8.16 -/

/-- **Nash's Hölder estimate for `P`** in the form used for (8.59): for `t ≥ r²`,
`osc_{B_r(x₀)} P(t, ·, y) ≤ K (r²/t)^γ t^{-d/2}`. It follows from Proposition E.3 and (8.47). -/
def NashHolderOscillation (P : ℝ → Vec d → Vec d → ℝ) (γ K : ℝ) : Prop :=
  ∀ (t r : ℝ) (x₀ y : Vec d), 0 < r → r ^ 2 ≤ t → ∀ x ∈ ball x₀ r, ∀ x' ∈ ball x₀ r,
    |P t x y - P t x' y| ≤ K * (r ^ 2 / t) ^ γ * t ^ (-(d : ℝ) / 2)

/-- **Theorem 8.16** (8.55)-(8.57), deterministic form. For `d ≥ 2`, `Λ ≥ 1`, `α₁, K, γ, KH, CL > 0`
there is `C` such that, for every coefficient field `a`, Green function data `P` with the
Nash–Aronson bound (`α₁`, `K`) and Nash's Hölder estimate (`γ`, `KH`), with `G = ellipticGreenOf P`
the elliptic Green function given by (8.49)/(8.50), every weak gradient `DG = ∇_x G` solving `-∇·(a∇G(·, y)) = 0` in `ℝ^d \ {y}`, and
mixed derivative `DDG x y i j = ∂_{y_j}∂_{x_i} G(x, y)` with `y ↦ ∂_{x_i} G(x, y)` a solution in
`ℝ^d \ {x}`, both solutions in the printed sense (0.38), `A(U) ⊂ H¹_loc(U)` (AKM 1304): besides the
weak equation, the gradient is in `L²` of every ball whose closure avoids the pole (`R < |x - y|`)
(ruling lc-coord 9 Dec 22:56Z); `DG` and `DDG` are jointly a.e.-strongly measurable on `ℝ^d × ℝ^d`
(product measure), since (8.57) is a norm on products of balls and its printed proof integrates
`|∇_x G(x', y'')|²` over a product (rulings lc-coord 10 Dec 01:30Z, 01:35Z); and every scale
`X ≥ 1` above which (3.17)-(3.18) hold at every centre:

* (8.55) for `½|x - y| > X(x)` and `r ∈ [X(x), ½|x - y|]`, `‖∇_x G(·, y)‖_{L̲²(B_r(x))} ≤ C|x - y|^{1-d}`;
* (8.56) is (8.55) with `x` and `y` exchanged (erratum 8.5-a): for `½|y - x| > X(y)` and
  `r ∈ [X(y), ½|y - x|]`, `‖∇_x G(·, x)‖_{L̲²(B_r(y))} ≤ C|y - x|^{1-d}`;
* (8.57) for `¼|x - y| > X(x) ∨ X(y)` and `r ∈ [X(x), ¼|x - y|]`, `r' ∈ [X(y), ¼|x - y|]` (erratum 8.16-r:
  the print's `½` lets the two balls touch, where the mixed derivative is not square integrable),
  `‖∇_x∇_y G‖_{L̲²(B_r(x) × B_{r'}(y))} ≤ C|x - y|^{-d}`.

Each conclusion states that the gradient is in `L²` of the ball together with the bound on its
normalized norm `setMeanLpNorm`.

Print (erratum 8.5-a, approved 8 Dec): (8.56) reads `‖∇_y G(·, y)‖_{L̲²(B_r(y))}`, a gradient with respect
to the pole on a ball around the pole. The statement is (8.55) with the roles of `x` and `y` exchanged,
the gradient `∇_x G(·, x)` on `B_r(y)`, which is what the book's "by symmetry" proves; it is not
rewritten as `∇_y G(x, ·)`, because `G` is not symmetric in `d = 2`: with the renormalization (8.50),
`G(x, y) - G(y, x) = H(x) - H(y)` for a function `H` with `|∇H(y)| ≈ 1/(2π|y|)` when `a = Id`.
For `d ≥ 3`, `G` is symmetric and the two readings agree. (8.57) reads `B_r(y) × B_{r'}(y)`; the statement uses `B_r(x) × B_{r'}(y)`. -/
def theorem_8_16_statement : Prop :=
  ∀ (d : ℕ) (Λ α₁ K γ KH CL : ℝ), 2 ≤ d → 1 ≤ Λ → 0 < α₁ → 0 < K → 0 < γ → 0 < KH → 0 < CL →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
    (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d)
    (DG : Vec d → Vec d → Vec d) (DDG : Vec d → Vec d → Mat d)
    (X : Vec d → ℝ),
    IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP → NashAronsonUpperBound P α₁ K →
    NashHolderOscillation P γ KH →
    (∀ y, HasWeakGradient {y}ᶜ (fun x => ellipticGreenOf P x y) (fun x => DG x y) ∧
      HasWeakDivergence {y}ᶜ (fun x => (a x).mulVec (DG x y)) (fun _ => 0) ∧
      ∀ (x : Vec d) (R : ℝ), R < euclideanNorm (x - y) →
        ∀ i : Fin d, MemLp (fun x' => DG x' y i) 2 (volume.restrict (ball x R))) →
    (∀ᵐ x, (∀ i : Fin d, HasWeakGradient {x}ᶜ (fun y => DG x y i) (fun y j => DDG x y i j) ∧
      HasWeakDivergence {x}ᶜ (fun y => (a y).mulVec (fun j => DDG x y i j)) (fun _ => 0)) ∧
      ∀ (y' : Vec d) (R : ℝ), R < euclideanNorm (y' - x) →
        ∀ i j : Fin d, MemLp (fun y => DDG x y i j) 2 (volume.restrict (ball y' R))) →
    AEStronglyMeasurable (fun q : Vec d × Vec d => DG q.1 q.2) volume →
    AEStronglyMeasurable (fun q : Vec d × Vec d => DDG q.1 q.2) volume →
    (∀ x, 1 ≤ X x) → LipschitzEstimateAbove a X CL →
    (∀ x y : Vec d, X x < euclideanNorm (x - y) / 2 →
      ∀ r : ℝ, X x ≤ r → r ≤ euclideanNorm (x - y) / 2 →
        MemLp (fun x' => DG x' y) 2 (volume.restrict (ball x r)) ∧
        setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DG x' y)) ≤
          ENNReal.ofReal (C * euclideanNorm (x - y) ^ (1 - (d : ℝ)))) ∧
    (∀ x y : Vec d, X y < euclideanNorm (y - x) / 2 →
      ∀ r : ℝ, X y ≤ r → r ≤ euclideanNorm (y - x) / 2 →
        MemLp (fun y' => DG y' x) 2 (volume.restrict (ball y r)) ∧
        setMeanLpNorm volume (ball y r) 2 (fun y' => euclideanNorm (DG y' x)) ≤
          ENNReal.ofReal (C * euclideanNorm (y - x) ^ (1 - (d : ℝ)))) ∧
    ∀ x y : Vec d, max (X x) (X y) < euclideanNorm (x - y) / 4 →
      ∀ r r' : ℝ, X x ≤ r → r ≤ euclideanNorm (x - y) / 4 →
        X y ≤ r' → r' ≤ euclideanNorm (x - y) / 4 →
        MemLp (fun q : Vec d × Vec d => fun i j => DDG q.1 q.2 i j) 2
          (volume.restrict (ball x r ×ˢ ball y r')) ∧
        setMeanLpNorm volume (ball x r ×ˢ ball y r') 2 (fun q => matFrobeniusNorm (DDG q.1 q.2)) ≤
          ENNReal.ofReal (C * euclideanNorm (x - y) ^ (-(d : ℝ)))

/-- **Theorem 8.16** (8.55)-(8.57), the printed random form (AKM 20071-20090). For `d ≥ 2`,
`Λ > 1` and `s ∈ (0, d)` there are constants `CX`, `CL` (those of the scale of Remark 3.13 with
exponent `s`, `lipschitzScale_exists_statement`) such that for every law satisfying (0.10)-(0.11)
there is a scale `X`, and for every `α₁, K, γ, KH > 0` there is `C` such that, for every law
satisfying (0.10)-(0.11), every scale `X` with `IsLipschitzScale Pr s CX CL X` (`X(·, x) ≤ O_s(CX)`)
and every family, indexed by the coefficient field `a`, of Green function data `P_a` with the
Nash–Aronson bound (`α₁`, `K`), Nash's Hölder estimate (`γ`, `KH`), elliptic Green function
`G_a = ellipticGreenOf P_a` and derivatives `DG_a`, `DDG_a` as in `theorem_8_16_statement`, almost
surely (8.55)-(8.57) hold with the scale `X(a, ·)`:

* (8.55) for `½|x - y| > X(a, x)` and `r ∈ [X(a, x), ½|x - y|]`,
  `‖∇_x G_a(·, y)‖_{L̲²(B_r(x))} ≤ C|x - y|^{1-d}`;
* (8.56) the same with `x` and `y` exchanged (erratum 8.5-a);
* (8.57) for `¼|x - y| > X(a, x) ∨ X(a, y)` and `r ∈ [X(a, x), ¼|x - y|]`,
  `r' ∈ [X(a, y), ¼|x - y|]` (erratum 8.16-r), `‖∇_x∇_y G_a‖_{L̲²(B_r(x) × B_{r'}(y))} ≤ C|x - y|^{-d}`.

Reading choices:

* the scale. The print's `X_s(x)` is that of Remark 8.14 (the maximum of the scales of Theorems
  3.8, 8.12, Lemma 3.17 and Proposition 6.2, AKM 19935-19951); its proof (AKM 20262-20276) uses
  only Theorem 3.3 at the centre `x`, so the scale here is that of Theorem 3.3 with (3.84)
  (Remark 3.13), `IsLipschitzScale`, with exponent `s` and the integrability `O_s(CX)`. As in
  `theorem_7_1_statement`, the scale, an existential in the print, is universally quantified
  (with its constants fixed first), and its existence is the first conjunct;
* `Λ > 1`, the hypothesis of Theorem 3.3 (as in `lipschitzScale_exists_statement`);
* the Green function data. As in `theorem_8_15_random_statement`, the data are a family indexed by
  `a`, with the hypotheses of `theorem_8_16_statement` for every `a`; the constants `α₁, K` of
  (8.47) and `γ, KH` of the Hölder estimate are parameters, and `C` depends on them. With the
  constants of Propositions E.1 and E.3, which depend on `(d, Λ)`, `C` depends on `(s, d, Λ)` as
  printed. The conclusion holds almost surely, at every `x, y`, so no measurability in `a` is
  needed;
* (8.56) and (8.57) are read as in `theorem_8_16_statement` (errata 8.5-a, 8.16-r), and each
  conclusion states that the gradient is in `L²` of the ball together with the bound. -/
def theorem_8_16_random_statement : Prop :=
  ∀ (d : ℕ) (Λ s : ℝ), 2 ≤ d → 1 < Λ → 0 < s → s < d →
  ∃ CX CL : ℝ, 0 < CX ∧ 0 < CL ∧
    (∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
      ∃ X : CoefficientField d Λ → Vec d → ℝ, IsLipschitzScale Pr s CX CL X) ∧
    ∀ (α₁ K γ KH : ℝ), 0 < α₁ → 0 < K → 0 < γ → 0 < KH →
    ∃ C : ℝ, 0 < C ∧ ∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
    ∀ X : CoefficientField d Λ → Vec d → ℝ, IsLipschitzScale Pr s CX CL X →
    ∀ (P : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (DDP : CoefficientField d Λ → ℝ → Vec d → Vec d → Mat d)
      (DG : CoefficientField d Λ → Vec d → Vec d → Vec d)
      (DDG : CoefficientField d Λ → Vec d → Vec d → Mat d),
    (∀ a, IsParabolicGreenFunction a (P a) (DxP a) (DyP a)) →
    (∀ a, IsParabolicGreenRegular a (P a) (DxP a) (DyP a) (DDP a)) →
    (∀ a, NashAronsonUpperBound (P a) α₁ K) →
    (∀ a, NashHolderOscillation (P a) γ KH) →
    (∀ a y, HasWeakGradient {y}ᶜ (fun x => ellipticGreenOf (P a) x y) (fun x => DG a x y) ∧
      HasWeakDivergence {y}ᶜ (fun x => (a x).mulVec (DG a x y)) (fun _ => 0) ∧
      ∀ (x : Vec d) (R : ℝ), R < euclideanNorm (x - y) →
        ∀ i : Fin d, MemLp (fun x' => DG a x' y i) 2 (volume.restrict (ball x R))) →
    (∀ a, ∀ᵐ x, (∀ i : Fin d,
        HasWeakGradient {x}ᶜ (fun y => DG a x y i) (fun y j => DDG a x y i j) ∧
      HasWeakDivergence {x}ᶜ (fun y => (a y).mulVec (fun j => DDG a x y i j)) (fun _ => 0)) ∧
      ∀ (y' : Vec d) (R : ℝ), R < euclideanNorm (y' - x) →
        ∀ i j : Fin d, MemLp (fun y => DDG a x y i j) 2 (volume.restrict (ball y' R))) →
    (∀ a, AEStronglyMeasurable (fun q : Vec d × Vec d => DG a q.1 q.2) volume) →
    (∀ a, AEStronglyMeasurable (fun q : Vec d × Vec d => DDG a q.1 q.2) volume) →
    ∀ᵐ a ∂Pr,
    (∀ x y : Vec d, X a x < euclideanNorm (x - y) / 2 →
      ∀ r : ℝ, X a x ≤ r → r ≤ euclideanNorm (x - y) / 2 →
        MemLp (fun x' => DG a x' y) 2 (volume.restrict (ball x r)) ∧
        setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DG a x' y)) ≤
          ENNReal.ofReal (C * euclideanNorm (x - y) ^ (1 - (d : ℝ)))) ∧
    (∀ x y : Vec d, X a y < euclideanNorm (y - x) / 2 →
      ∀ r : ℝ, X a y ≤ r → r ≤ euclideanNorm (y - x) / 2 →
        MemLp (fun y' => DG a y' x) 2 (volume.restrict (ball y r)) ∧
        setMeanLpNorm volume (ball y r) 2 (fun y' => euclideanNorm (DG a y' x)) ≤
          ENNReal.ofReal (C * euclideanNorm (y - x) ^ (1 - (d : ℝ)))) ∧
    ∀ x y : Vec d, max (X a x) (X a y) < euclideanNorm (x - y) / 4 →
      ∀ r r' : ℝ, X a x ≤ r → r ≤ euclideanNorm (x - y) / 4 →
        X a y ≤ r' → r' ≤ euclideanNorm (x - y) / 4 →
        MemLp (fun q : Vec d × Vec d => fun i j => DDG a q.1 q.2 i j) 2
          (volume.restrict (ball x r ×ˢ ball y r')) ∧
        setMeanLpNorm volume (ball x r ×ˢ ball y r') 2 (fun q => matFrobeniusNorm (DDG a q.1 q.2)) ≤
          ENNReal.ofReal (C * euclideanNorm (x - y) ^ (-(d : ℝ)))

/-! ## Lemma 8.19 -/

/-- The Gaussian-weighted `L^p` tail of `g` around `x` at scale `ρ`, one of the two terms of `Γ_p[g]`
in Lemma 8.19 without the prefactor: for `p < ∞`,
`(∫_1^∞ r^{d+1} exp(-p κ r²/8) ‖g‖^p_{L̲^p(B_{rρ}(x))} dr)^{1/p}`, and for `p = ∞`,
`sup_{r ≥ 1} exp(-κ r²/8) ‖g‖_{L^∞(B_{rρ}(x))}`, with `κ = β - α`. -/
def greenTailLpNorm (p : ℝ≥0∞) (κ ρ : ℝ) (x : Vec d) (g : Vec d → ℝ) : ℝ≥0∞ :=
  if p = ∞ then
    ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-(κ * r ^ 2) / 8)) *
      eLpNorm g ∞ (volume.restrict (ball x (r * ρ)))
  else
    (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(p.toReal * κ * r ^ 2) / 8)) *
      normalizedLqNorm (ball x (r * ρ)) p.toReal (fun z => ‖g z‖ₑ) ^ p.toReal) ^ (1 / p.toReal)

/-- **`Γ_p[g]` of Lemma 8.19**:
`Γ_p[g] = (((t+s)/t)^{d/2} ∫_1^∞ r^{d+1} e^{-p(β-α)r²/8} ‖g‖^p_{L̲^p(B_{r√s}(y))} dr)^{1/p}
  ∧ (((t+s)/s)^{d/2} ∫_1^∞ r^{d+1} e^{-p(β-α)r²/8} ‖g‖^p_{L̲^p(B_{r√t}(x))} dr)^{1/p}`,
and the printed `Γ_∞[g]` for `p = ∞` (where the prefactors `(·)^{d/(2p)}` are `1`). -/
def lemma819Gamma (p : ℝ≥0∞) (α β t s : ℝ) (x y : Vec d) (g : Vec d → ℝ) : ℝ≥0∞ :=
  min (ENNReal.ofReal (((t + s) / t) ^ ((d : ℝ) / (2 * p.toReal))) *
      greenTailLpNorm p (β - α) (Real.sqrt s) y g)
    (ENNReal.ofReal (((t + s) / s) ^ ((d : ℝ) / (2 * p.toReal))) *
      greenTailLpNorm p (β - α) (Real.sqrt t) x g)

/-- **Lemma 8.19** (8.60), deterministic form. For `d ≥ 2`, `Λ ≥ 1`, `p ∈ [2, ∞]`,
`0 < α < β < α₁`, `K, CL > 0` there is `C(p, α, β, α₁, K, CL, d, Λ)` such that, for every
coefficient field `a`, Green function data `P` with the Nash–Aronson bound (8.47) and the gradient
bound (E.8) (both with `α₁`, `K`; the proof cites both), every
1-Lipschitz scale `X ≥ 1` above which (8.24) holds at every centre with constant `CL`, every
`x, y`, `t > 0`, `s ≥ X(y)²` and every measurable `g`,
`(Φ(s/β, ·) ∗ (|g| (|P(t, x, ·)| + t^{1/2} |∇_y P(t, x, ·)|)))(y)
  ≤ C Γ_p[g] (t + s)^{-d/2} exp(-α|x - y|²/(4(t + s)))`.

The printed statement has `β ∈ (α, Λ⁻¹)` and `C(σ, p, α, β, d, Λ)`; it is the case
`α₁ = (β + Λ⁻¹)/2`, `K` of Proposition E.1, `X = X_σ`. Both sides are in `[0, ∞]`, so no
integrability of `g` is assumed (`Γ_p[g] = ∞` unless `g ∈ L^p_loc`). -/
def lemma_8_19_statement : Prop :=
  ∀ (d : ℕ) (Λ α β α₁ K CL : ℝ) (p : ℝ≥0∞), 2 ≤ d → 1 ≤ Λ → 2 ≤ p →
    0 < α → α < β → β < α₁ → 0 < K → 0 < CL →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
    (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d) (X : Vec d → ℝ),
    IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP → NashAronsonUpperBound P α₁ K →
    GreenGradientEnergyBound DxP DyP α₁ K →
    (∀ x, 1 ≤ X x) → (∀ x z, |X x - X z| ≤ euclideanNorm (x - z)) →
    ParabolicLipschitzEstimateAbove a X CL →
    ∀ (x y : Vec d) (t s : ℝ), 0 < t → X y ^ 2 ≤ s → ∀ g : Vec d → ℝ, Measurable g →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (|P t x z| + Real.sqrt t * euclideanNorm (DyP t x z))) ≤
        ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
          lemma819Gamma p α β t s x y g

/-- **(8.62)**, Step 1 of the proof of Lemma 8.19, the layer-cake form of the heat kernel: for
`β, t > 0` and every measurable `f ≥ 0`,
`(Φ(t/β, ·) ∗ f)(z) = C(β, d) ∫_0^∞ r^{d+1} exp(-βr²/4) ⨍_{B_{r√t}(z)} f dr`
with `C(β, d) = (β/(4π))^{d/2} (β/2) |B_1|`, and (8.61):
`(Φ(t/β, ·) ∗ f)(z) ≤ C'(β, d) ∫_1^∞ r^{d+1} exp(-βr²/4) ⨍_{B_{r√t}(z)} f dr`. Used again in
Sections 8.6 and 9.1 (AKM 20765, 20956, 22525). -/
def heatKernel_layerCake_statement : Prop :=
  ∀ (d : ℕ) (β : ℝ), 1 ≤ d → 0 < β →
  ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∀ (t : ℝ), 0 < t → ∀ (f : Vec d → ℝ≥0∞), Measurable f →
    ∀ z : Vec d,
      ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (t / β) (z - w)) * f w =
        ENNReal.ofReal C * ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
            ((volume (ball z (r * Real.sqrt t)))⁻¹ *
              ∫⁻ w in ball z (r * Real.sqrt t), f w) ∧
      ∫⁻ w, ENNReal.ofReal (euclideanHeatKernel (t / β) (z - w)) * f w ≤
        ENNReal.ofReal C' * ∫⁻ r in Ioi (1 : ℝ),
          ENNReal.ofReal (r ^ (d + 1) * Real.exp (-(β * r ^ 2) / 4)) *
            ((volume (ball z (r * Real.sqrt t)))⁻¹ *
              ∫⁻ w in ball z (r * Real.sqrt t), f w)

/-! ## Remark 8.14 -/

/-- **The scale of Remark 8.14** built from a lattice family `Y(z)`, `z ∈ ℤ^d`:
`X(x) = sup_{z ∈ ℤ^d} (2d Y(z) - |x - z|)` (the junk value `0` of `sSup` when unbounded). -/
def latticeSupScale (Y : LatticeIndex d → ℝ) (x : Vec d) : ℝ :=
  ⨆ z : LatticeIndex d, (2 * d * Y z - euclideanNorm (x - latticeShift z))

/-- **Remark 8.14**: for `0 < σ < d` and `C₀ > 0` there is `C(σ, d, C₀)` such that, for every
probability measure and every family of random variables `Y(z) ≥ 0`, `z ∈ ℤ^d`, with
`Y(z) ≤ O_{(σ+d)/2}(C₀)`, the scale `X = latticeSupScale Y` satisfies

* almost surely the supremum defining `X` is finite (the family `2d Y(z) - |z|` is bounded above),
  so that `X` is not the junk value of `⨆`;
* `X(x) ≤ O_σ(C)` at every `x`;
* `x ↦ X(x)` is 1-Lipschitz, for every realization;
* `X(z) ≥ 2d Y(z)` at every lattice point, for every realization where the supremum is finite
  (almost surely, by the first point); with the bound at `x = 0`, it is finite at every `x`;
* `X ≥ 1` everywhere for such a realization when `Y ≥ 1` (the scales of the book take values in
  `[1, ∞]`), as Theorems 8.15, 8.16 and Lemma 8.19 require of their scale: the lattice point `z`
  nearest to `x` has `|x - z| ≤ √d/2` and `2d - √d/2 ≥ 1`.

Stationarity is not used. -/
def remark_8_14_statement : Prop :=
  ∀ (d : ℕ) (σ C₀ : ℝ), 1 ≤ d → 0 < σ → σ < d → 0 < C₀ →
  ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (Pr : Measure Ω), IsProbabilityMeasure Pr →
  ∀ Y : Ω → LatticeIndex d → ℝ, (∀ ω z, 0 ≤ Y ω z) →
    (∀ z, OsBound Pr (fun ω => Y ω z) ((σ + d) / 2) C₀) →
    (∀ᵐ ω ∂Pr, BddAbove (Set.range fun z => 2 * d * Y ω z - euclideanNorm (latticeShift z))) ∧
    (∀ x, AEOsBound Pr (fun ω => latticeSupScale (Y ω) x) σ C) ∧
    (∀ ω x x', |latticeSupScale (Y ω) x - latticeSupScale (Y ω) x'| ≤ euclideanNorm (x - x')) ∧
    (∀ ω, BddAbove (Set.range fun z => 2 * d * Y ω z - euclideanNorm (latticeShift z)) →
      ∀ z, 2 * d * Y ω z ≤ latticeSupScale (Y ω) (latticeShift z)) ∧
    ∀ ω, BddAbove (Set.range fun z => 2 * d * Y ω z - euclideanNorm (latticeShift z)) →
      (∀ z, 1 ≤ Y ω z) → ∀ x, 1 ≤ latticeSupScale (Y ω) x

end QSH
