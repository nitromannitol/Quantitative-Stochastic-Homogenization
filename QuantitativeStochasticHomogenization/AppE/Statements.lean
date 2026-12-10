import QuantitativeStochasticHomogenization.Ch08.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch07.Sec01.Statements
import QuantitativeStochasticHomogenization.AppB.DefinitionB1

/-!
# Appendix E: the parabolic Green function; statements of Propositions E.1, E.3 and Lemmas E.5,
E.7, E.8

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix E (Parabolic Green Functions), AKM.txt 30118–30660.

The coefficient field is a fixed `a : CoefficientField d Λ` (symmetric, `|ξ|² ≤ ξ·a(x)ξ ≤ Λ|ξ|²`,
(0.6)), independent of time, as in the book. Space-time points are written `(x, t)`, space first,
and `H¹_par(I × U)` is `PDE.ParH1Function U I`, as in Section 8.1
(`Ch08/Sec01/ParabolicSolutions.lean`); weak solutions are `IsParabolicSolution a U I u 0`.
The Green function is a function `P : ℝ → Vec d → Vec d → ℝ`, `P t x y = P(t, x, y)`, of which only
the values at `t > 0` matter.

Defined here:

* `IsHalfSpaceParabolicSolution a v Dv`: `(∂ₜ - ∇·a∇)v = 0` in `(0, ∞) × ℝ^d`, with spatial
  gradient `Dv`, on every bounded cylinder `B_R × [t₀, t₁]`, `0 < t₀ < t₁`;
* `HasInitialDirac v y`: `v(0, ·) = δ_y`, as the limit `∫ v(t, x) φ(x) dx → φ(y)` as `t ↓ 0`;
* `IsParabolicGreenFunction a P DxP DyP`: (E.1)–(E.4), with nonnegativity and continuity;
* `parabolicDist`, `parabolicHolderSeminorm`, `parabolicHolderNorm`, `IsParabolicHolder`: the
  parabolic `C^{0,β}_par` seminorm and norm of AKM.txt 30269–30284, for functions given pointwise;
  `essParabolicHolderSeminorm`, `essSupNorm`: the same for an a.e. class (the essential supremum
  over pairs), used for weak solutions;
* the statements, as `Prop`s: `parabolicGreenFunction_unique_statement` (why "the" Green function
  is well defined), `propositionE1_statement`, `propositionE3_statement`, `lemmaE5_statement`,
  `lemmaE7_statement`, `lemmaE8_statement`.

Norms with an underline in the book are volume-normalized: `spaceTimeMeanLpNorm` (Section 8.2) on
space-time sets, `normalizedLqNorm` (Section 7.1) on sets of `ℝ^d`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Solutions in `(0, ∞) × ℝ^d` and the Green function -/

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

/-- **`P` is the parabolic Green function of `a`**, AKM.txt 30134–30157:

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

/-- **The parabolic Green function is unique**: two functions satisfying (E.1)–(E.4), nonnegative
and continuous on `(0, ∞) × ℝ^d × ℝ^d`, agree at every `t > 0`. Library statement, not a numbered result of
the book: it is the meaning of the definite article in AKM.txt 30134–30135, "The parabolic Green function
P : (0, ∞) × Rd × Rd → R is a nonnegative function that, for each t > 0 and x, y ∈ Rd , solves the
equations". It follows from the uniqueness of nonnegative weak solutions of the Cauchy problem in
`(0, ∞) × ℝ^d` with a given initial trace (Aronson) and the continuity of both functions. -/
def parabolicGreenFunction_unique_statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∀ (a : CoefficientField d Λ) (P P' : ℝ → Vec d → Vec d → ℝ)
    (DxP DyP DxP' DyP' : ℝ → Vec d → Vec d → Vec d),
    IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenFunction a P' DxP' DyP' →
    ∀ t : ℝ, 0 < t → ∀ x y : Vec d, P t x y = P' t x y

/-! ## Parabolic Hölder seminorms -/

/-- The parabolic distance `|x - y| + |t - s|^{1/2}` between `(x, t)` and `(y, s)`. -/
def parabolicDist (z w : Vec d × ℝ) : ℝ :=
  euclideanNorm (z.1 - w.1) + Real.sqrt |z.2 - w.2|

/-- **The parabolic `C^{0,β}_par` seminorm**, AKM.txt 30272–30276:
`[u]_{C^{0,β}_par(V)} = sup_{z, w ∈ V} |u(z) - u(w)| / (|x - y| + |t - s|^{1/2})^β`, for a function
given at every point (the pairs `z = w` contribute `0`). -/
def parabolicHolderSeminorm (β : ℝ) (V : Set (Vec d × ℝ)) (u : Vec d × ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ z ∈ V, ⨆ w ∈ V, ENNReal.ofReal (|u z - u w| / parabolicDist z w ^ β)

/-- **The norm of `C^{0,β}_par(V)`**, AKM.txt 30278–30282: `‖u‖_{L^∞(V)} + [u]_{C^{0,β}_par(V)}`,
for a function given at every point (the supremum of `|u|` on `V`). -/
def parabolicHolderNorm (β : ℝ) (V : Set (Vec d × ℝ)) (u : Vec d × ℝ → ℝ) : ℝ≥0∞ :=
  (⨆ z ∈ V, ENNReal.ofReal |u z|) + parabolicHolderSeminorm β V u

/-- **`u ∈ C^{0,β}_par(V)`**, AKM.txt 30278–30282: `u` is continuous on `V` and
`‖u‖_{L^∞(V)} + [u]_{C^{0,β}_par(V)} < ∞`. -/
def IsParabolicHolder (β : ℝ) (V : Set (Vec d × ℝ)) (u : Vec d × ℝ → ℝ) : Prop :=
  ContinuousOn u V ∧ parabolicHolderNorm β V u < ∞

/-- The essential `L^∞(V)` norm of a function on space-time. -/
def essSupNorm (V : Set (Vec d × ℝ)) (u : Vec d × ℝ → ℝ) : ℝ≥0∞ :=
  essSup (fun z => ENNReal.ofReal |u z|) (volume.restrict V)

/-- **The parabolic `C^{0,β}_par` seminorm of an a.e. class**: the essential supremum over pairs
`(z, w) ∈ V × V` of `|u(z) - u(w)| / (|x - y| + |t - s|^{1/2})^β`. It does not depend on the
representative, and for a continuous `u` on an open `V` it is `parabolicHolderSeminorm β V u`. -/
def essParabolicHolderSeminorm (β : ℝ) (V : Set (Vec d × ℝ)) (u : Vec d × ℝ → ℝ) : ℝ≥0∞ :=
  essSup (fun p : (Vec d × ℝ) × (Vec d × ℝ) =>
      ENNReal.ofReal (|u p.1 - u p.2| / parabolicDist p.1 p.2 ^ β))
    ((volume.restrict V).prod (volume.restrict V))

/-- The backward parabolic cylinder `Q_r(t, x) = (t - r², t) × B_r(x)` of AKM.txt 30199–30202,
written space first. -/
def backwardCylinder (x : Vec d) (t r : ℝ) : Set (Vec d × ℝ) :=
  ball x r ×ˢ Ioo (t - r ^ 2) t

/-! ## Proposition E.1 -/

/-- **Proposition E.1**, AKM.txt 30204–30258:

"Proposition E.1 There exists a continuous nonnegative function P : (0, ∞) × Rd × Rd → R such that
P(·, ·, y) solves (E.1), P(·, x, ·) solves (E.2), and (E.3) and (E.4) are valid. Moreover, for each
α ∈ (0, Λ⁻¹), there exists a constant C(α, d, Λ) < ∞ such that we have, for every t > 0 and
x, y ∈ Rd , |P(t, x, y)| ⩽ Ct^{−d/2} exp(−α|x − y|²/(4t)), (E.7)
sup_{r ∈ (0, ½√t]} r (‖∇x P(·, ·, y)‖_{L̲²(Qr(t,x))} + ‖∇y P(·, x, ·)‖_{L̲²(Qr(t,y))})
⩽ Ct^{−d/2} exp(−α|x − y|²/(4t)), (E.8) and
sup_{r ∈ (0, ½√t]} r² ‖∇x ∇y P(·, ·, ·)‖_{L̲²((t−r²,t)×Br(x)×Br(y))} ⩽ Ct^{−d/2} exp(−α|x − y|²/(4t)).
(E.9) Finally, if f ∈ L¹loc(Rd) is such that, for some k ⩾ 0, ∫_{Rd} |f(x)| exp(−k|x − y|²) dx < ∞,
(E.10) and y ∈ Rd is a Lebesgue point of f in the sense lim_{h→0} ‖f(·) − f(y)‖_{L̲¹(Bh(y))} = 0
and |f(y)| < ∞, then lim_{t→0} ∫_{Rd} P(t, x, y) f(x) dx = f(y). (E.11)"

The constant is a function `C : ℝ → ℝ` of `α`, chosen before the coefficient field (so it depends
on `α, d, Λ` only), and `P` is chosen before `α`. The mixed derivative `∇ₓ∇_yP` of (E.9) is a field
`D2 t x y` (a matrix, row `i` the `y`-gradient of `∂_{x_i}P`) with
`∇_y (∇ₓP(t, x, ·))_i = (D2 t x ·)_i` weakly in `ℝ^d` for almost every `(x, t)`, `t > 0`; its norm
is the Frobenius norm. The underlined norms are volume-normalized. -/
def propositionE1_statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ C : ℝ → ℝ, ∀ a : CoefficientField d Λ,
    ∃ (P : ℝ → Vec d → Vec d → ℝ) (DxP DyP : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a P DxP DyP ∧
      (∃ D2 : ℝ → Vec d → Vec d → Mat d,
        (∀ᵐ z : Vec d × ℝ, 0 < z.2 → ∀ i : Fin d,
          HasWeakGradient univ (fun y => DxP z.2 z.1 y i) (fun y => D2 z.2 z.1 y i)) ∧
        ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∀ t : ℝ, 0 < t → ∀ x y : Vec d,
          -- (E.7)
          |P t x y| ≤ C α * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)) ∧
          -- (E.8)
          (∀ r ∈ Ioc (0 : ℝ) (Real.sqrt t / 2),
            ENNReal.ofReal r *
                (spaceTimeMeanLpNorm (backwardCylinder x t r) 2
                    (fun z => euclideanNorm (DxP z.2 z.1 y)) +
                  spaceTimeMeanLpNorm (backwardCylinder y t r) 2
                    (fun z => euclideanNorm (DyP z.2 x z.1))) ≤
              ENNReal.ofReal
                (C α * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)))) ∧
          -- (E.9)
          (∀ r ∈ Ioc (0 : ℝ) (Real.sqrt t / 2),
            ENNReal.ofReal (r ^ 2) *
                eLpNorm (fun p : (Vec d × Vec d) × ℝ =>
                    Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (D2 p.2 p.1.1 p.1.2 i j) ^ 2)) 2
                  ((volume ((ball x r ×ˢ ball y r) ×ˢ Ioo (t - r ^ 2) t))⁻¹ •
                    volume.restrict ((ball x r ×ˢ ball y r) ×ˢ Ioo (t - r ^ 2) t)) ≤
              ENNReal.ofReal
                (C α * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t))))) ∧
      -- (E.10)–(E.11)
      ∀ (f : Vec d → ℝ) (y : Vec d) (k : ℝ), 0 ≤ k → LocallyIntegrable f volume →
        Integrable (fun x => |f x| * Real.exp (-k * euclideanSq (x - y))) volume →
        Tendsto (fun h => ⨍ x in ball y h, |f x - f y|) (𝓝[>] 0) (𝓝 0) →
        Tendsto (fun t => ∫ x, P t x y * f x) (𝓝[>] 0) (𝓝 (f y))

/-! ## Proposition E.3 -/

/-- **Proposition E.3**, AKM.txt 30267–30287 (proof, AKM.txt 30288):

"Proposition E.3 There exist γ(d, Λ) > 0 and, for each bounded open connected interval I ⊆ R and
Lipschitz domain U ⊆ Rd , a constant C(U, d, Λ) < ∞ such that the following holds. Let β ∈ (0, 1],
ψ ∈ H¹par(I × U) ∩ C^{0,β}par(I × U) and u ∈ H¹par(I × U) be such that (∂t − ∇ · a∇) u = 0 in I × U,
u = ψ on ∂⊔(I × U). (E.12) Then we have, for every (t, x) ∈ I × U and r > 0,
‖u‖_{L∞(Qr(t,x)∩(I×U))} + r^{γ∧β} [u]_{C^{0,γ∧β}par(Qr(t,x)∩(I×U))}
⩽ C (‖u‖_{L̲²(Q2r(t,x)∩(I×U))} + ‖ψ‖_{C^{0,β}(Q2r(t,x)∩(I×U))})."

`I = (t₀, t₁)`. The boundary condition on the parabolic boundary
`∂⊔(I × U) = ([t₀, t₁] × ∂U) ∪ ({t₀} × U)` is `u - ψ ∈ H¹_par,⊔(I × U)`
(`IsParabolicDirichletZero`). `U` is bounded: (8.2), to which the statement refers for `H¹_par`,
defines `H¹_par(I × U)` for a bounded Lipschitz domain `U` (AKM.txt 18748–18754). The constant
is chosen after `U` and before the interval `I`, by its printed dependence `C(U, d, Λ)` (it does
not depend on `I`), and before `β`. On the left, `u` is an a.e. class: its
`L^∞` norm and Hölder seminorm are the essential ones (`essSupNorm`,
`essParabolicHolderSeminorm`); `ψ ∈ C^{0,β}_par` is given at every point.

STATEMENT ERRATUM (erratum E3-r): the printed "for every (t, x) ∈ I × U and r > 0" fails for large
`r`. Take `a = Id`, `u = ψ = x₁`: once `Q_r` and `Q_{2r}` contain `I × U` up to time `t`, the
right side is constant in `r` and the left side grows like `r^{γ∧β}`. So `r` ranges over
`(0, diam U ∧ |I|^{1/2}]`, with the Euclidean diameter `sup_{x, y ∈ U} |x - y|` and
`|I| = t₁ - t₀`; `C(U, d, Λ)` is unchanged (approved by lc-coord, 2026-12-09).

STATEMENT ERRATUM (E3-gamma): the book's γ(d, Λ) is replaced by γ(U, d, Λ): in d ≥ 3 a uniform
exponent fails for Lipschitz domains (thin-cone complement); balls keep a uniform γ
(propositionE3_balls_statement); approved lc-coord2 2026-12-09T21:08Z. -/
def propositionE3_statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
    ∃ γ : ℝ, 0 < γ ∧ ∃ C : ℝ, ∀ t₀ t₁ : ℝ, t₀ < t₁ → ∀ β ∈ Ioc (0 : ℝ) 1,
      ∀ (a : CoefficientField d Λ) (ψ u : PDE.ParH1Function U (Ioo t₀ t₁)),
      IsParabolicHolder β (U ×ˢ Ioo t₀ t₁) ψ.toFun →
      IsParabolicSolution a U (Ioo t₀ t₁) u (fun _ => 0) →
      IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - ψ.toFun z)
        (fun z => u.grad z - ψ.grad z) →
      ∀ x ∈ U, ∀ t ∈ Ioo t₀ t₁, ∀ r : ℝ, 0 < r →
        r ≤ min (sSup ((fun p : Vec d × Vec d => euclideanNorm (p.1 - p.2)) '' (U ×ˢ U)))
          (Real.sqrt (t₁ - t₀)) →
        essSupNorm (backwardCylinder x t r ∩ U ×ˢ Ioo t₀ t₁) u.toFun +
            ENNReal.ofReal (r ^ min γ β) *
              essParabolicHolderSeminorm (min γ β) (backwardCylinder x t r ∩ U ×ˢ Ioo t₀ t₁)
                u.toFun ≤
          ENNReal.ofReal C *
            (spaceTimeMeanLpNorm (backwardCylinder x t (2 * r) ∩ U ×ˢ Ioo t₀ t₁) 2 u.toFun +
              parabolicHolderNorm β (backwardCylinder x t (2 * r) ∩ U ×ˢ Ioo t₀ t₁) ψ.toFun)

/-! ## Lemma E.5 -/

/-- **Lemma E.5**, AKM.txt 30352–30360:

"Lemma E.5 For each q ∈ (0, 2] and ε > 0, there exists a constant C(q, ε, d, Λ) < ∞ such that the
following holds. Let r > 0, V := (−εr², 0) × Br . and let u ∈ H¹par(V) satisfy (∂t − ∇ · a∇)u = 0
in V. Then we have the estimate ‖u(0, ·)‖_{L̲²(Br/2)} ⩽ C ‖u‖_{L̲^q(V)}. (E.15)"

The slice `u(0, ·)` at the final time is the value of the representative of `H¹_par` which is
weakly continuous up to `t = 0`, so `u` is taken in `H¹_par((−εr², 0] × B_r)` (the carrier of
`parabolicCylinder`); the equation is tested in the open cylinder `V`, and `V` and `(−εr², 0] × B_r`
differ by a null set. -/
def lemmaE5_statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∀ q ∈ Ioc (0 : ℝ) 2, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ (a : CoefficientField d Λ) (r : ℝ), 0 < r →
    ∀ u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc (-(ε * r ^ 2)) 0),
      IsParabolicSolution a (ball (0 : Vec d) r) (Ioc (-(ε * r ^ 2)) 0) u (fun _ => 0) →
      normalizedLqNorm (ball (0 : Vec d) (r / 2)) 2 (fun x => ENNReal.ofReal |u.toFun (x, 0)|) ≤
        ENNReal.ofReal C *
          spaceTimeMeanLpNorm (ball (0 : Vec d) r ×ˢ Ioo (-(ε * r ^ 2)) 0) (ENNReal.ofReal q)
            u.toFun

/-! ## Lemma E.7 -/

/-- The weight `ψ_{α,δ}(t, x) = (t + δ²)^{d/2} exp(α|x|²/(4(t + δ²)))` of (E.21). -/
def greenWeight (d : ℕ) (α δ t : ℝ) (x : Vec d) : ℝ :=
  (t + δ ^ 2) ^ ((d : ℝ) / 2) * Real.exp (α * euclideanSq x / (4 * (t + δ ^ 2)))

/-- **Lemma E.7**, AKM.txt 30457–30480:

"Lemma E.7 There exists a constant δ0(d, Λ) > 0, and, for each α ∈ (0, Λ⁻¹), a constant
C(α, d, Λ) < ∞ such that the following holds for every δ ∈ (0, δ0]. Let u ∈ H¹par((0, ∞) × B1/δ)
be such that (∂t − ∇ · a∇)u = 0 in (0, ∞) × B1/δ , u = 0 on (0, ∞) × ∂B1/δ , supp u(0, ·) ⊆ Bδ ,
and let M ∈ [1, ∞) be such that 0 ⩽ u(0, ·) ⩽ M|Bδ|⁻¹. (E.19) For every t > 0, we have
‖ψα,δ ∇u‖_{L²((0,t)×B1/δ)} + ‖u(t, ·)ψα,δ(t, ·)‖_{L²(B1/δ)} ⩽ CM(t + δ²)^{d/4}, (E.20) where ψα,δ
is defined, for (t, x) ∈ [0, ∞) × Rd , by ψα,δ(t, x) := (t + δ²)^{d/2} exp(α|x|²/(4(t + δ²)))."
(E.21)

`u` is in `H¹_par([0, ∞) × B_{1/δ})`, so that `u(0, ·)` is the value of its weakly continuous
representative; the equation is tested in `(0, ∞) × B_{1/δ}`. The lateral condition is
`u(t, ·) ∈ H¹₀(B_{1/δ})` for almost every `t > 0`; `supp u(0, ·) ⊆ B_δ` is `u(0, ·) = 0` almost
everywhere outside `B_δ`. The norms are not normalized. -/
def lemmaE7_statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∃ C : ℝ, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
    ∀ (a : CoefficientField d Λ) (u : PDE.ParH1Function (ball (0 : Vec d) (1 / δ)) (Ici 0)),
      IsParabolicSolution a (ball (0 : Vec d) (1 / δ)) (Ici 0) u (fun _ => 0) →
      (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        H01 (ball (0 : Vec d) (1 / δ)) (PDE.parSlice u.toFun t) (PDE.parSlice u.grad t)) →
      (∀ᵐ x : Vec d, x ∉ ball (0 : Vec d) δ → u.toFun (x, 0) = 0) →
      ∀ M : ℝ, 1 ≤ M →
      (∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (1 / δ))),
        0 ≤ u.toFun (x, 0) ∧ u.toFun (x, 0) ≤ M * ((volume (ball (0 : Vec d) δ)).toReal)⁻¹) →
      ∀ t : ℝ, 0 < t →
        eLpNorm (fun z => greenWeight d α δ z.2 z.1 * euclideanNorm (u.grad z)) 2
            (volume.restrict (ball (0 : Vec d) (1 / δ) ×ˢ Ioo 0 t)) +
          eLpNorm (fun x => u.toFun (x, t) * greenWeight d α δ t x) 2
            (volume.restrict (ball (0 : Vec d) (1 / δ))) ≤
        ENNReal.ofReal (C * M * (t + δ ^ 2) ^ ((d : ℝ) / 4))

/-! ## Lemma E.8 -/

/-- **Lemma E.8**, AKM.txt 30603–30660:

"Lemma E.8 Fix y ∈ Rd and t > 0. There exist a nonnegative solution u of (∂t − ∇ · a∇) u = 0 in
(0, ∞) × Rd , u = δy , (E.27) and there exists β(d, Λ) ∈ (0, 1) such that, for any ε > 0, we have
u ∈ H¹par((ε², ∞) × Rd) ∩ H¹par((0, ∞) × (Rd \ Bε(y))) ∩ C^{0,β}par((0, ∞) × Rd \ (0, ε²) × Bε(y)).
(E.28) Moreover, u satisfies the following estimates. For all t > 0, ‖u(t, ·)‖_{L¹(Rd)} = 1, (E.29)
and, for every α ∈ (0, Λ⁻¹), there exists a constant C(α, d, Λ) < ∞ such that, for every x ∈ Rd , we
have |u(t, x)| ⩽ Ct^{−d/2} exp(−α|x − y|²/(4t)) (E.30) and
sup_{r ∈ (0, ½√t]} r ‖∇u(t, ·)‖_{L̲²(Br(x))} ⩽ Ct^{−d/2} exp(−α|x − y|²/(4t)). (E.31) Finally, if
f ∈ L¹(Rd) is such that, for some k > 0, ∫_{Rd} |f(x)| exp(−k|x − y|²) dx < ∞ (E.32) and y ∈ Rd is
a Lebesgue point of f in the sense that lim_{h→0} ‖f(·) − f(y)‖_{L̲¹(Bh(y))} = 0, |f(y)| < ∞, then
lim_{t→0} ∫_{Rd} u(t, x) f(x) dx = f(y). (E.33)"

The `t > 0` fixed in the first sentence plays no role (the estimates hold for every `t > 0`). The
exponent `β(d, Λ)` and the constant, a function `C : ℝ → ℝ` of `α`, are chosen before `a` and `y`.
`u` has spatial gradient `Du`, which is the weak gradient of `u(t, ·)` at every `t > 0` (needed for
(E.31) to be a statement at every `t`). In (E.28), the two `H¹_par` memberships on unbounded sets are
local, as (8.2) defines `H¹_par(I × U)` only for bounded `U` (AKM.txt 18748–18754): on every
`B_R(y) × [t₀, t₁]` with `ε² < t₀ < t₁`, and on every `(B_R(y) \ B̄_ε(y)) × (0, t₁]`, with the closed
Euclidean ball `B̄_ε(y)` (the sphere is a null set). (A global membership would fail for `d ≤ 2`:
`‖Φ(t)‖²_{L²} = (8πt)^{-d/2}` is not integrable at `t = ∞`.) In (E.32) `f ∈ L¹(ℝ^d)` is as printed (the
weighted condition is then automatic); Proposition E.1 needs (E.33) for `f ∈ L¹_loc`. -/
def lemmaE8_statement (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ β ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ → ℝ, ∀ (a : CoefficientField d Λ) (y : Vec d),
    ∃ (u : Vec d × ℝ → ℝ) (Du : Vec d × ℝ → Vec d),
      -- (E.27)
      (∀ z : Vec d × ℝ, 0 < z.2 → 0 ≤ u z) ∧ IsHalfSpaceParabolicSolution a u Du ∧
      HasInitialDirac u y ∧
      (∀ t : ℝ, 0 < t → HasWeakGradient univ (PDE.parSlice u t) (PDE.parSlice Du t)) ∧
      -- (E.28)
      (∀ ε : ℝ, 0 < ε →
        (∀ R : ℝ, 0 < R → ∀ t₀ t₁ : ℝ, ε ^ 2 < t₀ → t₀ < t₁ →
          ∃ v : PDE.ParH1Function (ball y R) (Icc t₀ t₁),
            ∀ z ∈ ball y R ×ˢ Icc t₀ t₁, v.toFun z = u z ∧ v.grad z = Du z) ∧
        (∀ R : ℝ, 0 < R → ∀ t₁ : ℝ, 0 < t₁ →
          ∃ v : PDE.ParH1Function (ball y R \ {x : Vec d | euclideanNorm (x - y) ≤ ε}) (Ioc 0 t₁),
            ∀ z ∈ (ball y R \ {x : Vec d | euclideanNorm (x - y) ≤ ε}) ×ˢ Ioc 0 t₁,
              v.toFun z = u z ∧ v.grad z = Du z) ∧
        IsParabolicHolder β ((univ ×ˢ Ioi 0) \ (ball y ε ×ˢ Ioo 0 (ε ^ 2))) u) ∧
      (∀ t : ℝ, 0 < t →
        -- (E.29)
        ∫⁻ x, ENNReal.ofReal |u (x, t)| = 1 ∧
        ∀ α ∈ Ioo (0 : ℝ) Λ⁻¹, ∀ x : Vec d,
          -- (E.30)
          |u (x, t)| ≤ C α * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)) ∧
          -- (E.31)
          (∀ r ∈ Ioc (0 : ℝ) (Real.sqrt t / 2),
            ENNReal.ofReal r *
                normalizedLqNorm (ball x r) 2 (fun w => ENNReal.ofReal (euclideanNorm (Du (w, t)))) ≤
              ENNReal.ofReal
                (C α * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t))))) ∧
      -- (E.32)–(E.33)
      ∀ (f : Vec d → ℝ) (k : ℝ), 0 < k → Integrable f volume →
        Integrable (fun x => |f x| * Real.exp (-k * euclideanSq (x - y))) volume →
        Tendsto (fun h => ⨍ x in ball y h, |f x - f y|) (𝓝[>] 0) (𝓝 0) →
        Tendsto (fun t => ∫ x, u (x, t) * f x) (𝓝[>] 0) (𝓝 (f y))

end QSH
