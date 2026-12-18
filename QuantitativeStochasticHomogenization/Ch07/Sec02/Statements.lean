import QuantitativeStochasticHomogenization.Ch07.Sec01.Statements
import QuantitativeStochasticHomogenization.AppB.DefinitionB1
import QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity

/-!
# Section 7.2: statements of Theorem 7.7, Lemma 7.8 and Lemma 7.15

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 7, Section 7.2 (Global Calderón-Zygmund Estimates).

As in Section 7.1 (`Ch07/Sec01/Statements.lean`), the main statements are deterministic: a
coefficient field `a` and a positive 2-Lipschitz scale function `ρ` are given as data, together
with the interior Lipschitz estimate above `ρ` (`LipschitzEstimateAbove`, Theorem 3.3) and its
boundary version for zero Dirichlet data (`BoundaryLipschitzEstimateAbove`, Theorem 3.26 with
`g = 0`). The random scale enters only through `boundaryLipschitzScale_exists_statement` and the
printed form `theorem_7_7_statement`.

Defined here:

* the auxiliary set `Ũ` of the proof of Lemma 7.15 (`IsLemma715Domain`), an open set with
  `C^{1,γ}` boundary (`IsCkAlphaOpenSet`, defined with Definition B.1 in `AppB/DefinitionB1.lean`),
  and the statement of its existence (`lemma715Domain_exists_statement`);
* the doubling condition (7.30) of `U` relative to the Lebesgue measure (`IsRelativelyDoubling`);
* the Dirichlet condition `u = 0` on `V ∩ ∂U` for `u ∈ H¹(V ∩ U)` (`VanishesOnFrontierWithin`): the
  zero extension of `u` to `V` has the zero extension of its gradient as weak gradient in `V`;
* the boundary Lipschitz estimate (3.114) with `g = 0` above a scale at every boundary point
  (`BoundaryLipschitzEstimateAbove`), and the random scale controlling both the interior and the
  boundary estimates for `a(·/ε)` (`IsBoundaryLipschitzScale`);
* the statements, as `Prop`s: `lemma_7_8_statement`, `lemma_7_15_statement`,
  `theorem_7_7_maximal_statement` ((7.29), deterministic), `theorem_7_7_global_statement` (the
  global form on `U` used in Section 7.3, (7.56)-(7.57)), `boundaryLipschitzScale_exists_statement`
  and `theorem_7_7_statement` (the printed form).

Differences with the printed statements are listed in the docstrings.
-/

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Domains and boundary conditions -/

/-- **The auxiliary set `Ũ` of the proof of Lemma 7.15**: `V` is an open set with
`C^{1,γ}` boundary such that `B_{3/4} ∩ U ⊆ V ⊆ B_1 ∩ U` and `B_{3/4} ∩ ∂V = B_{3/4} ∩ ∂U`.

The print selects `Ũ` "a `C^{1,γ}` domain". A domain is connected (Definition B.1), and a connected
`Ũ` need not exist: for a horseshoe-shaped `U` the set `B_1 ∩ U` has two components that both meet
`B_{3/4}`. Here `Ũ` is an open set with `C^{1,γ}` boundary, not necessarily connected; when `Ũ` is bounded, it is a finite disjoint union of `C^{1,γ}` domains. Nothing in the proof
of Lemma 7.15 uses the connectedness of `Ũ`. -/
def IsLemma715Domain (γ : ℝ≥0) (U V : Set (Vec d)) : Prop :=
  IsCkAlphaOpenSet 1 γ V ∧ ball (0 : Vec d) (3 / 4) ∩ U ⊆ V ∧ V ⊆ ball (0 : Vec d) 1 ∩ U ∧
    ball (0 : Vec d) (3 / 4) ∩ frontier V = ball (0 : Vec d) (3 / 4) ∩ frontier U

/-- **The existence of `Ũ`** (the choice in the proof of Lemma 7.15): for `γ ∈ (0, 1]`
and a `C^{1,γ}` domain `U` there is an open set `Ũ` with `C^{1,γ}` boundary such that
`B_{3/4} ∩ U ⊆ Ũ ⊆ B_{7/8} ∩ U` and `B_{3/4} ∩ ∂Ũ = B_{3/4} ∩ ∂U`.

Not proved in the book (the print asserts the choice). Differences with the print: `Ũ` is not
required to be connected (see `IsLemma715Domain`); the inclusion `Ũ ⊆ B_{7/8} ∩ U` is stronger than
the printed `Ũ ⊆ B_1 ∩ U`. `U` need not be bounded. -/
def lemma715Domain_exists_statement : Prop :=
  ∀ (d : ℕ) (γ : ℝ≥0) (U : Set (Vec d)), 0 < γ → γ ≤ 1 → IsCkAlphaDomain 1 γ U →
  ∃ V : Set (Vec d), IsCkAlphaOpenSet 1 γ V ∧ ball (0 : Vec d) (3 / 4) ∩ U ⊆ V ∧
    V ⊆ ball (0 : Vec d) (7 / 8) ∩ U ∧
    ball (0 : Vec d) (3 / 4) ∩ frontier V = ball (0 : Vec d) (3 / 4) ∩ frontier U

/-- The existence statement gives a set `Ũ` as in `IsLemma715Domain`, so the hypotheses on `Ũ` in
`lemma_7_15_statement`, `theorem_7_7_maximal_statement` and `theorem_7_7_statement` can be met. -/
theorem exists_isLemma715Domain (h : lemma715Domain_exists_statement) {γ : ℝ≥0}
    {U : Set (Vec d)} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (hU : IsCkAlphaDomain 1 γ U) :
    ∃ V : Set (Vec d), IsLemma715Domain γ U V ∧ V ⊆ ball (0 : Vec d) (7 / 8) := by
  obtain ⟨V, hV, h34, h78, hfr⟩ := h d γ U hγ₀ hγ₁ hU
  have hball : ball (0 : Vec d) (7 / 8) ⊆ ball (0 : Vec d) 1 := fun y hy => by
    simp only [ball, Set.mem_ofPred_eq] at hy ⊢
    linarith
  exact ⟨V, ⟨hV, h34, fun y hy => ⟨hball (h78 hy).1, (h78 hy).2⟩, hfr⟩, fun y hy => (h78 hy).1⟩

/-- **The geometric condition (7.30)**: `|B_{2r}(x) ∩ U| ≤ C_U |B_r(x) ∩ U|` for every `x ∈ U` and
`r > 0`. Bounded Lipschitz domains satisfy it (from the boundary density of
`hasBoundaryDensity_of_isLipschitzDomain`). -/
def IsRelativelyDoubling (U : Set (Vec d)) (CU : ℝ) : Prop :=
  ∀ x ∈ U, ∀ r : ℝ, 0 < r →
    volume (ball x (2 * r) ∩ U) ≤ ENNReal.ofReal CU * volume (ball x r ∩ U)

/-- **`u = 0` on `V ∩ ∂U`**, for `u ∈ H¹(V ∩ U)` with weak gradient `g`: the zero extension `1_U u`
has the weak gradient `1_U g` in `V`. On a Lipschitz domain `U` this is the vanishing of the trace
of `u` on `V ∩ ∂U`; with `V = ℝ^d` it is implied by `u ∈ H¹₀(U)`. -/
def VanishesOnFrontierWithin (V U : Set (Vec d)) (u : Vec d → ℝ) (g : Vec d → Vec d) : Prop :=
  HasWeakGradient V (U.indicator u) (U.indicator g)

/-- **The boundary Lipschitz estimate (3.114) with zero Dirichlet data above the scale `ρ`, at every
boundary point**: for every `z ∈ ∂U`, every `R ≥ ρ(z)`, every `u ∈ H¹(B_R(z) ∩ U)` with `u = 0` on
`B_R(z) ∩ ∂U` and `-∇·(a∇u) = 0` in `B_R(z) ∩ U`, and every `r ∈ [ρ(z), R]`,
`r⁻¹ ‖u‖_{L̲²(B_r(z) ∩ U)} ≤ C R⁻¹ ‖u‖_{L̲²(B_R(z) ∩ U)}`.

This is the conclusion of Theorem 3.26 with `g = 0` (then `g(0) = 0` and `∇g = 0` in (3.114)), at
the boundary point `z` instead of `0`, for `a(·/ε)` with `ρ(z) = ε X(z)`. The print has
`r ∈ [ε X_s, R/2]` and `R ≥ 2 ε X_s`; the radii `r ∈ (R/2, R]` follow with a constant depending on
the doubling constant of `U` at boundary points. Combined with `LipschitzEstimateAbove`, it gives
the estimate on balls centred near the boundary (Remark 3.28). -/
def BoundaryLipschitzEstimateAbove (a : Vec d → Mat d) (U : Set (Vec d)) (ρ : Vec d → ℝ)
    (C : ℝ) : Prop :=
  ∀ z ∈ frontier U, ∀ R : ℝ, ρ z ≤ R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
    H1 (ball z R ∩ U) u g → VanishesOnFrontierWithin (ball z R) U u g →
    HasWeakDivergence (ball z R ∩ U) (fun y => (a y).mulVec (g y)) (fun _ => 0) →
    ∀ r : ℝ, 0 < r → ρ z ≤ r → r ≤ R →
      1 / r * scalarRms volume (ball z r ∩ U) u ≤ C / R * scalarRms volume (ball z R ∩ U) u

/-- **The random scale of Theorem 7.7 for the domain `U`**: for every `ε ∈ (0, 1/2]` a jointly
measurable `X_ε(a, x) ≥ 1`, `O_s(CX)` at every `x`, 2-Lipschitz in `x`, such that for every `ε ∈ (0, 1/2]` and
almost every `a`, the interior Lipschitz estimate (Theorem 3.3) and the boundary
Lipschitz estimate on `U` (Theorem 3.26 with `g = 0`) hold for `a(·/ε)` with constant `CL` above
the scale `ε X_ε(a, ·/ε)`.

The scale depends on `ε`: the boundary estimate at `z ∈ ∂U` concerns `a(·/ε)` near `z`, that is the
translate of `a` by `z/ε`, and the domain `(U - z)/ε`. The print uses the interior scale `X` of
Remark 3.13 alone; the proof of Lemma 7.15 needs Theorem 3.26, whose scale is another random
variable, so the scale of the statement controls both (see `theorem_7_7_statement`). -/
def IsBoundaryLipschitzScale {Λ : ℝ} (P : Measure (CoefficientField d Λ)) (U : Set (Vec d))
    (s CX CL : ℝ) (X : ℝ → CoefficientField d Λ → Vec d → ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    Measurable (Function.uncurry (X ε)) ∧ (∀ x, OsBound P (fun a => X ε a x) s CX) ∧
      (∀ a x, 1 ≤ X ε a x) ∧ (∀ a x y, |X ε a x - X ε a y| ≤ 2 * euclideanNorm (x - y))) ∧
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ᵐ a ∂P,
    LipschitzEstimateAbove (fun x => a.field (ε⁻¹ • x)) (fun x => ε * X ε a (ε⁻¹ • x)) CL ∧
      BoundaryLipschitzEstimateAbove (fun x => a.field (ε⁻¹ • x)) U
        (fun x => ε * X ε a (ε⁻¹ • x)) CL

/-! ## Lemma 7.8 -/

/-- **Lemma 7.8** (7.33). For `p ∈ [2, ∞)`, `q ∈ (p, ∞]`, `A ≥ 1` and `C_U ≥ 1` there are
`δ₀(p, q, A, C_U, d) > 0` and `C(p, q, A, C_U, d) < ∞` such that for every `δ ∈ (0, δ₀]`, every
open `U` satisfying (7.30) with constant `C_U` and of Euclidean diameter at most `D`, and every
`f ∈ L²(U)`, `g ∈ L^p(U)` such that for every `x ∈ U` and `r ∈ (0, 8D)` there is
`f_{x,r} ∈ L^q(B_r(x) ∩ U)` with
`‖f_{x,r}‖_{L̲^q(B_r(x) ∩ U)} ≤ A ‖g‖_{L̲²(B_{2r}(x) ∩ U)} + A ‖f‖_{L̲²(B_{2r}(x) ∩ U)}` (7.31) and
`‖f - f_{x,r}‖_{L̲²(B_r(x) ∩ U)} ≤ A ‖g‖_{L̲²(B_{2r}(x) ∩ U)} + δ ‖f‖_{L̲²(B_{2r}(x) ∩ U)}` (7.32),
we have `f ∈ L^p(U)` and `‖f‖_{L̲^p(U)} ≤ C (‖g‖_{L̲^p(U)} + ‖f‖_{L̲²(U)})`.

Differences with the print: the norms are the normalized ones (`PDE.eLpMeanNormOn`), in the
hypotheses as in Lemma 7.2 and in the conclusion; in unnormalized norms the conclusion reads
`‖f‖_{L^p(U)} ≤ C ‖g‖_{L^p(U)} + C |U|^{-(p-2)/(2p)} ‖f‖_{L²(U)}`, which is what the proof gives
(`μ_f(U) λ₀^{p-2}` with `λ₀ ≤ C ‖f‖_{L̲²(U)} + ...`); erratum E1: (7.33) has the exponent
`-(p-2)/p` (the printed page (p. 288) agrees), which does not scale correctly under dilations
of `U` (the hypotheses are dilation invariant). The diameter enters through a bound `D`
(Euclidean, the metric of `Vec d` being the sup metric); the print's `D = diam U` is a special
case, so the stated lemma is implied by the printed one. `U` need not be connected. At `p = 2` the
conclusion holds with `C = 1` (the print's "assume `p > 2`"). -/
def lemma_7_8_statement : Prop :=
  ∀ (d : ℕ) (p A CU : ℝ) (q : ℝ≥0∞), 1 ≤ d → 2 ≤ p → ENNReal.ofReal p < q → 1 ≤ A → 1 ≤ CU →
  ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
  ∀ (U : Set (Vec d)) (D : ℝ), IsOpen U → IsRelativelyDoubling U CU →
    (∀ x ∈ U, ∀ y ∈ U, euclideanNorm (x - y) ≤ D) →
  ∀ f g : Vec d → ℝ, MemLp f 2 (volume.restrict U) →
    MemLp g (ENNReal.ofReal p) (volume.restrict U) →
    (∀ x ∈ U, ∀ r : ℝ, 0 < r → r < 8 * D →
      ∃ fxr : Vec d → ℝ, MemLp fxr q (volume.restrict (ball x r ∩ U)) ∧
        PDE.eLpMeanNormOn (ball x r ∩ U) q fxr ≤
          ENNReal.ofReal A * PDE.eLpMeanNormOn (ball x (2 * r) ∩ U) 2 g +
            ENNReal.ofReal A * PDE.eLpMeanNormOn (ball x (2 * r) ∩ U) 2 f ∧
        PDE.eLpMeanNormOn (ball x r ∩ U) 2 (f - fxr) ≤
          ENNReal.ofReal A * PDE.eLpMeanNormOn (ball x (2 * r) ∩ U) 2 g +
            ENNReal.ofReal δ * PDE.eLpMeanNormOn (ball x (2 * r) ∩ U) 2 f) →
    MemLp f (ENNReal.ofReal p) (volume.restrict U) ∧
      PDE.eLpMeanNormOn U (ENNReal.ofReal p) f ≤
        ENNReal.ofReal C * (PDE.eLpMeanNormOn U (ENNReal.ofReal p) g +
          PDE.eLpMeanNormOn U 2 f)

/-! ## Lemma 7.15 and Theorem 7.7, deterministic forms -/

/-- **Lemma 7.15** (7.37), deterministic form. For `d ≥ 1`, `Λ ≥ 1`, `CL > 0`, `p ∈ (2, ∞)`,
`γ ∈ (0, 1]`, a bounded `C^{1,γ}` domain `U` and an open set `Ũ` with `C^{1,γ}` boundary such that
`B_{3/4} ∩ U ⊆ Ũ ⊆ B_1 ∩ U` and `B_{3/4} ∩ ∂Ũ = B_{3/4} ∩ ∂U` (`IsLemma715Domain`), there is
`C(d, Λ, CL, p, U, Ũ)` such that for every coefficient field `a`, every positive 2-Lipschitz scale
function `ρ` above which the interior Lipschitz estimate and the boundary Lipschitz estimates on `U`
and on `Ũ` with constant `CL` hold, every `F ∈ L²(B_1 ∩ U; ℝ^d)` and every solution
`u ∈ H¹(B_1 ∩ U)` of `-∇·(a∇u) = ∇·F` in `B_1 ∩ U`, `u = 0` on `B_1 ∩ ∂U`,
`‖M_ρ(1_{B_1 ∩ U} |∇u|²)‖_{L̲^{p/2}(B_{1/2} ∩ U)}
  ≤ C ‖∇u‖²_{L̲²(B_1 ∩ U)} + C ‖M_ρ(1_{B_1 ∩ U} |F|²)‖_{L̲^{p/2}(B_1 ∩ U)}`.

Differences with the print: `p ∈ (2, ∞)` (the print: `[2, ∞)`; as for Lemma 7.6, the truth at
`p = 2` is not decided here); `U` is bounded (as in Theorem 7.7; the print of Lemma 7.15 does not say
so); the scale is a general function `ρ` (the book's `ε X(·/ε)`), the constants of Theorems 3.3 and
3.26 and `Λ` are explicit; the norms are normalized and of `L^{p/2}` as in (7.4). The auxiliary set
`Ũ` of the proof is a datum of the statement, for every admissible `Ũ`, and the
constant depends on it (in the print `Ũ` is chosen from `U`, so `C(s, p, d, U, Λ)`); it is an open set
with `C^{1,γ}` boundary, not necessarily connected (see `IsLemma715Domain`); one exists by
`lemma715Domain_exists_statement`. The `C^{1,γ}` regularity of `U` and `Ũ` enters the proof through
Theorem 3.26, which is the hypothesis `BoundaryLipschitzEstimateAbove` here: on `∂U`, and on `∂Ũ`,
since Step 2 applies Lemma 7.8 on `Ũ` and checks (7.31)-(7.32) at every centre of `Ũ`, near the part
`∂Ũ \ ∂U` inside `U` too ("using this time Theorem 3.26"). -/
def lemma_7_15_statement : Prop :=
  ∀ (d : ℕ) (Λ CL p : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 1 ≤ d → 1 ≤ Λ → 0 < CL → 2 < p →
    0 < γ → γ ≤ 1 → IsCkAlphaDomain 1 γ U → Bornology.IsBounded U →
  ∀ V : Set (Vec d), IsLemma715Domain γ U V →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (ρ : Vec d → ℝ), (∀ x, 0 < ρ x) →
    (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → LipschitzEstimateAbove a.field ρ CL →
    BoundaryLipschitzEstimateAbove a.field U ρ CL →
    BoundaryLipschitzEstimateAbove a.field V ρ CL →
  ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d),
    IsDivergenceFormSolution a.field (ball (0 : Vec d) 1 ∩ U) u g F →
    VanishesOnFrontierWithin (ball (0 : Vec d) 1) U u g →
      normalizedLqNorm (ball (0 : Vec d) (1 / 2) ∩ U) (p / 2)
          (coarsenedMaximalFunction ρ (indicatorSqNorm (ball (0 : Vec d) 1 ∩ U) g)) ≤
        ENNReal.ofReal C *
          ((PDE.eLpMeanNormOn (ball (0 : Vec d) 1 ∩ U) 2 (fun x => euclideanNorm (g x))) ^ 2 +
            normalizedLqNorm (ball (0 : Vec d) 1 ∩ U) (p / 2)
              (coarsenedMaximalFunction ρ (indicatorSqNorm (ball (0 : Vec d) 1 ∩ U) F)))

/-- **Theorem 7.7, (7.29)**, deterministic form: under the hypotheses of `lemma_7_15_statement`,
`‖M_ρ(1_{B_1 ∩ U} |∇u|²)‖_{L̲^{p/2}(B_{1/2} ∩ U)}
  ≤ C ‖∇u‖²_{L̲²(B_1 ∩ U)} + C ‖ζ_ρ ∗ 1_{B_1 ∩ U} |F|²‖_{L̲^{p/2}(B_1 ∩ U)}`.

Differences with the print: `p ∈ (2, ∞)` (the print: `[2, ∞)`). At `p = 2` (7.29) does not hold
with a constant independent of the scale. Example (`d ≥ 2`): `U = B_2` (smooth, and
`B_1 ∩ ∂U = ∅`), `a = I`, `ρ ≡ εK` constant (the interior and boundary estimates hold for harmonic
functions at every scale, with a constant depending on `d`), `F = ε^{-d/2} 1_{B_ε} e_1`, `u` the
Newtonian solution of `-Δu = ∇·F`. Then `‖∇u‖_{L²(B_1)} ≤ ‖F‖_{L²} = |B_1|^{1/2}` and
`‖ζ_ρ ∗ 1_{B_1} |F|²‖_{L¹(B_1)} ≤ |B_1|`, while `∫_{B_ε} |∇u|² = κ_d > 0` (by scaling; inside a ball
the gradient part of `1_{B_1} e_1` is the constant `e_1/d`), so `M_ρ(1_{B_1} |∇u|²)(x) ≥ c |x|^{-d}`
for `2εK ≤ |x| < 1/2` and the left side is at least `c log(1/(εK))`. This is the example of
Section 7.1 for (7.4); the strong-type maximal estimate needs the exponent `p/2 > 1`.
The other differences are those of `lemma_7_15_statement` (the set `Ũ` and the boundary estimate on
`∂Ũ`). -/
def theorem_7_7_maximal_statement : Prop :=
  ∀ (d : ℕ) (Λ CL p : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 1 ≤ d → 1 ≤ Λ → 0 < CL → 2 < p →
    0 < γ → γ ≤ 1 → IsCkAlphaDomain 1 γ U → Bornology.IsBounded U →
  ∀ V : Set (Vec d), IsLemma715Domain γ U V →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (ρ : Vec d → ℝ), (∀ x, 0 < ρ x) →
    (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → LipschitzEstimateAbove a.field ρ CL →
    BoundaryLipschitzEstimateAbove a.field U ρ CL →
    BoundaryLipschitzEstimateAbove a.field V ρ CL →
  ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d),
    IsDivergenceFormSolution a.field (ball (0 : Vec d) 1 ∩ U) u g F →
    VanishesOnFrontierWithin (ball (0 : Vec d) 1) U u g →
      normalizedLqNorm (ball (0 : Vec d) (1 / 2) ∩ U) (p / 2)
          (coarsenedMaximalFunction ρ (indicatorSqNorm (ball (0 : Vec d) 1 ∩ U) g)) ≤
        ENNReal.ofReal C *
          ((PDE.eLpMeanNormOn (ball (0 : Vec d) 1 ∩ U) 2 (fun x => euclideanNorm (g x))) ^ 2 +
            normalizedLqNorm (ball (0 : Vec d) 1 ∩ U) (p / 2)
              (fun x => ENNReal.ofReal
                (variableMollifierConv ρ (indicatorSqNorm (ball (0 : Vec d) 1 ∩ U) F) x)))

/-- **Theorem 7.7, global form** (the form applied in the proof of Theorem 7.16, (7.56)-(7.57)):
for `d ≥ 1`, `Λ ≥ 1`, `CL > 0`, `p ∈ (2, ∞)` and a bounded Lipschitz domain `U` there is
`C(d, Λ, CL, p, U)` such that for every coefficient field `a`, every positive 2-Lipschitz scale
function `ρ` above which the interior Lipschitz estimate and the boundary Lipschitz estimate on `U`
with constant `CL` hold, for every `F ∈ L²(U; ℝ^d)` and every solution
`u ∈ H¹₀(U)` of `-∇·(a∇u) = ∇·F` in `U`,
`‖M_ρ(1_U |∇u|²)‖_{L̲^{p/2}(U)} ≤ C ‖∇u‖²_{L̲²(U)} + C ‖ζ_ρ ∗ 1_U |F|²‖_{L̲^{p/2}(U)}`.

Not a numbered statement of the book: Section 7.3 quotes Theorem 7.7 in this form, with norms on
all of `U` and `u ∈ H¹₀(U)`. Its proof is Step 2 of the proof of Lemma 7.15 with `Ũ = U` and
`u^ε_1 = u` (Lemma 7.8 on `U` itself; no Step 3), followed by the comparison of `M_ρ` with `ζ_ρ ∗`
on `U` as in the proof of (7.4). `p ∈ (2, ∞)`: the example of `theorem_7_7_maximal_statement` with
`U = B_1`, `u ∈ H¹₀(B_1)` differs from the Newtonian solution by a harmonic function whose gradient is
bounded on `B_{1/2}`, so the left side is again at least `c log(1/(εK))` at `p = 2`. -/
def theorem_7_7_global_statement : Prop :=
  ∀ (d : ℕ) (Λ CL p : ℝ) (U : Set (Vec d)), 1 ≤ d → 1 ≤ Λ → 0 < CL → 2 < p →
    IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (ρ : Vec d → ℝ), (∀ x, 0 < ρ x) →
    (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → LipschitzEstimateAbove a.field ρ CL →
    BoundaryLipschitzEstimateAbove a.field U ρ CL →
  ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d),
    IsDivergenceFormSolution a.field U u g F → H01 U u g →
      normalizedLqNorm U (p / 2) (coarsenedMaximalFunction ρ (indicatorSqNorm U g)) ≤
        ENNReal.ofReal C *
          ((PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (g x))) ^ 2 +
            normalizedLqNorm U (p / 2)
              (fun x => ENNReal.ofReal (variableMollifierConv ρ (indicatorSqNorm U F) x)))

/-! ## The stochastic link and the printed form of Theorem 7.7 -/

/-- **`boundaryLipschitzScale_exists_statement` at fixed `d` and `Λ`**: for `s ∈ (0, d)`,
`γ ∈ (0, 1]` and a bounded `C^{1,γ}` domain `U` there are `CX, CL > 0` such that every law
satisfying (0.10)-(0.11) has a scale `X_ε` with `IsBoundaryLipschitzScale P U s CX CL X`. -/
def boundaryLipschitzScaleAt (d : ℕ) (Λ : ℝ) : Prop :=
  ∀ (s : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 0 < s → s < d → 0 < γ → γ ≤ 1 →
    IsCkAlphaDomain 1 γ U → Bornology.IsBounded U →
  ∃ CX CL : ℝ, 0 < CX ∧ 0 < CL ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : ℝ → CoefficientField d Λ → Vec d → ℝ, IsBoundaryLipschitzScale P U s CX CL X

/-- **The scale of Theorems 3.3 and 3.26 at every point, 2-Lipschitz**: for `d ≥ 2`, `Λ > 1`,
`s ∈ (0, d)`, `γ ∈ (0, 1]` and a bounded `C^{1,γ}` domain `U` there are constants `CX`, `CL` such
that for every law satisfying (0.10)-(0.11) there is a scale `X_ε` with
`IsBoundaryLipschitzScale P U s CX CL X`.

Not a statement of the book: Theorem 3.26 is stated at the boundary point `0` only, with a constant
depending on `U`, and Remark 3.13 (the stationary extension and the 2-Lipschitz modification (3.84))
only for the interior estimates. The proof needs Theorem 3.26 at every point of `∂U` with one
constant (uniformity over the translates `U - z`), and the infimum of (3.84) taken over a field that
dominates the boundary scales of the nearby boundary points. This is the input that the proof of
Theorem 7.7 takes from Section 3.5 (not formalized). -/
def boundaryLipschitzScale_exists_statement : Prop :=
  ∀ (d : ℕ) (Λ s : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 2 ≤ d → 1 < Λ → 0 < s → s < d → 0 < γ →
    γ ≤ 1 → IsCkAlphaDomain 1 γ U → Bornology.IsBounded U →
  ∃ CX CL : ℝ, 0 < CX ∧ 0 < CL ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : ℝ → CoefficientField d Λ → Vec d → ℝ, IsBoundaryLipschitzScale P U s CX CL X

/-- The common boundary Lipschitz scale including `Λ = 1`. -/
def boundaryLipschitzScale_exists_statement_of_one_le : Prop :=
  ∀ (d : ℕ) (Λ s : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 2 ≤ d → 1 ≤ Λ → 0 < s → s < d → 0 < γ →
    γ ≤ 1 → IsCkAlphaDomain 1 γ U → Bornology.IsBounded U →
  ∃ CX CL : ℝ, 0 < CX ∧ 0 < CL ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : ℝ → CoefficientField d Λ → Vec d → ℝ, IsBoundaryLipschitzScale P U s CX CL X

/-- **Theorem 7.7** (7.29), the printed form. For `d ≥ 2`, `Λ > 1`, `s ∈ (0, 2)`, `γ ∈ (0, 1]`, a
bounded `C^{1,γ}` domain `U`, an open set `Ũ` with `C^{1,γ}` boundary as in `IsLemma715Domain` and
`p ∈ (2, ∞)` there are constants `CX`, `CL` (those of the scale with exponent `s d / 2`) and
`C(s, p, U, Ũ, d, Λ)` such that for every law satisfying (0.10)-(0.11) there is the scale `X_ε`, and
for every scale with `IsBoundaryLipschitzScale P U (s d / 2) CX CL X` and
`IsBoundaryLipschitzScale P Ũ (s d / 2) CX CL X`, for every `ε ∈ (0, 1/2]`, almost every `a`,
`F ∈ L²(B_1 ∩ U; ℝ^d)` and solution `u^ε ∈ H¹(B_1 ∩ U)` of `-∇·(a(·/ε)∇u^ε) = ∇·F` in `B_1 ∩ U`,
`u^ε = 0` on `B_1 ∩ ∂U`, (7.29) holds with the scale `ε X_ε(·/ε)`.

Differences with the print: `p ∈ (2, ∞)` (the print: `[2, ∞)`; the example at `p = 2` is in the
docstring of `theorem_7_7_maximal_statement`); the scale is `X_ε`, which controls the interior
estimate of Theorem 3.3 and the boundary estimate of Theorem 3.26 on `U` and on `Ũ` (the print:
`X_{sd/2}` of Remark 3.13, the interior scale; its proof uses Theorem 3.26, whose scale is another
random variable, the scale of the boundary estimate at `z ∈ ∂U` for `a(·/ε)` depends on `ε`, and
Step 2 of the proof of Lemma 7.15 uses Theorem 3.26 for `Ũ`); the scale is universally quantified
(with its constants fixed first) and its existence is the first conjunct; `Ũ` is a datum of the
statement, as in `lemma_7_15_statement`, and one exists by `lemma715Domain_exists_statement`;
`Λ > 1` and `d ≥ 2` as in Theorem 3.3. The existence conjunct follows from
`boundaryLipschitzScale_exists_statement` for `U` and for each of the finitely many components of
`Ũ` (each a bounded `C^{1,γ}` domain) and the maximum of the scales. -/
def theorem_7_7_statement : Prop :=
  ∀ (d : ℕ) (Λ s : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 2 ≤ d → 1 < Λ → 0 < s → s < 2 → 0 < γ →
    γ ≤ 1 → IsCkAlphaDomain 1 γ U → Bornology.IsBounded U →
  ∀ V : Set (Vec d), IsLemma715Domain γ U V →
  ∃ CX CL : ℝ, 0 < CX ∧ 0 < CL ∧
    (∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : ℝ → CoefficientField d Λ → Vec d → ℝ,
        IsBoundaryLipschitzScale P U (s * d / 2) CX CL X ∧
          IsBoundaryLipschitzScale P V (s * d / 2) CX CL X) ∧
    ∀ p : ℝ, 2 < p →
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ X : ℝ → CoefficientField d Λ → Vec d → ℝ,
        IsBoundaryLipschitzScale P U (s * d / 2) CX CL X →
        IsBoundaryLipschitzScale P V (s * d / 2) CX CL X →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ᵐ a ∂P,
        ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d),
          IsDivergenceFormSolution (fun x => a.field (ε⁻¹ • x)) (ball (0 : Vec d) 1 ∩ U) u g F →
          VanishesOnFrontierWithin (ball (0 : Vec d) 1) U u g →
            normalizedLqNorm (ball (0 : Vec d) (1 / 2) ∩ U) (p / 2)
                (coarsenedMaximalFunction (fun x => ε * X ε a (ε⁻¹ • x))
                  (indicatorSqNorm (ball (0 : Vec d) 1 ∩ U) g)) ≤
              ENNReal.ofReal C *
                ((PDE.eLpMeanNormOn (ball (0 : Vec d) 1 ∩ U) 2
                    (fun x => euclideanNorm (g x))) ^ 2 +
                  normalizedLqNorm (ball (0 : Vec d) 1 ∩ U) (p / 2)
                    (fun x => ENNReal.ofReal
                      (variableMollifierConv (fun y => ε * X ε a (ε⁻¹ • y))
                        (indicatorSqNorm (ball (0 : Vec d) 1 ∩ U) F) x)))

/-- Theorem 7.7 with the same scale and universal estimate, allowing `Λ = 1`. -/
def theorem_7_7_statement_of_one_le : Prop :=
  ∀ (d : ℕ) (Λ s : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 2 ≤ d → 1 ≤ Λ → 0 < s → s < 2 → 0 < γ →
    γ ≤ 1 → IsCkAlphaDomain 1 γ U → Bornology.IsBounded U →
  ∀ V : Set (Vec d), IsLemma715Domain γ U V →
  ∃ CX CL : ℝ, 0 < CX ∧ 0 < CL ∧
    (∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : ℝ → CoefficientField d Λ → Vec d → ℝ,
        IsBoundaryLipschitzScale P U (s * d / 2) CX CL X ∧
          IsBoundaryLipschitzScale P V (s * d / 2) CX CL X) ∧
    ∀ p : ℝ, 2 < p →
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ X : ℝ → CoefficientField d Λ → Vec d → ℝ,
        IsBoundaryLipschitzScale P U (s * d / 2) CX CL X →
        IsBoundaryLipschitzScale P V (s * d / 2) CX CL X →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ᵐ a ∂P,
        ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d),
          IsDivergenceFormSolution (fun x => a.field (ε⁻¹ • x)) (ball (0 : Vec d) 1 ∩ U) u g F →
          VanishesOnFrontierWithin (ball (0 : Vec d) 1) U u g →
            normalizedLqNorm (ball (0 : Vec d) (1 / 2) ∩ U) (p / 2)
                (coarsenedMaximalFunction (fun x => ε * X ε a (ε⁻¹ • x))
                  (indicatorSqNorm (ball (0 : Vec d) 1 ∩ U) g)) ≤
              ENNReal.ofReal C *
                ((PDE.eLpMeanNormOn (ball (0 : Vec d) 1 ∩ U) 2
                    (fun x => euclideanNorm (g x))) ^ 2 +
                  normalizedLqNorm (ball (0 : Vec d) 1 ∩ U) (p / 2)
                    (fun x => ENNReal.ofReal
                      (variableMollifierConv (fun y => ε * X ε a (ε⁻¹ • y))
                        (indicatorSqNorm (ball (0 : Vec d) 1 ∩ U) F) x)))

end QSH
