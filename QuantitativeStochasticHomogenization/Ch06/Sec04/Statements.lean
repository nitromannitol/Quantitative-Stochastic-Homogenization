import QuantitativeStochasticHomogenization.Ch06.Sec03.Statements

/-!
# Section 6.4: statements of Theorem 6.17 and Propositions 6.18, 6.19

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.4 (Boundary Layer Estimates).

As in Sections 6.2 and 6.3 (`Ch06/Sec02/Statements.lean`, `Ch06/Sec03/Statements.lean`), the main
statements are deterministic: a coefficient field `a`, a symmetric matrix `aBar` of ellipticity
`[1, Λ]`, correctors and flux correctors given as data (`CorrectorData a aBar`) and a function
`u ∈ W^{1+α,p}(ℝ^d)`. The book's random variables `Y_{r,ε}` (Proposition 6.18) and `X_ε`
(Proposition 6.19, Theorem 6.17) are explicit functions of the corrector data
(`dirichletLayerY`, `boundaryLayerSolutionX`, `optimalErrorX`), built from the random variables of
Section 6.3. Their stochastic integrability is the separate statement
`section_6_4_stochastic_input_statement` ((6.25) on `U`, (6.47), and the analogue of (6.47) on the
layers of every width `ρ ≥ R(ε)`, for every exponent `p > 2`), and the printed forms with the
bound (6.63) and the bounds of Proposition 6.19 and Theorem 6.17 are
`proposition_6_18_random_statement`, `proposition_6_19_random_statement` and
`theorem_6_17_random_statement`.

Defined here:

* the bounded domains which are convex or `C^{1,1}` (`IsConvexOrC11Domain`), the hypothesis of
  Theorem 6.17, Proposition 6.19 and Proposition B.18;
* the weight `ρ_U^ε = ε ∨ dist(·, ∂U)` of (6.58) (`boundaryWeight`);
* the lattice norm of the open layer of width `r`, normalized by `r` (`layerLatticeNorm`), and the
  layer norms of the correctors and of their gradients (`layerCorrectorX`, `layerCorrectorGradX`);
* the random variable of Proposition 6.18 (`dirichletLayerY`), the integrability exponent of the
  dual problem in the proof of Proposition 6.19 (`dualProblemExponent`), the random variables of
  Proposition 6.19 and Theorem 6.17 (`boundaryLayerSolutionX`, `optimalErrorX`);
* the rates and exponents of (6.63), Proposition 6.19 and Theorem 6.17 (`dirichletLayerRate`,
  `boundaryLayerSolutionRate`, `productIntegrabilityExponent`);
* the statements, as `Prop`s.

Distances are those of the supremum norm of `Vec d`, as in Section 6.3; they are within a factor
`√d` of the Euclidean ones. Differences with the printed statements are listed in the docstrings.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Domains, the weight of (6.58) and the layer norms -/

/-- **A bounded domain which is convex or `C^{1,1}`** (Theorem 6.17, Proposition 6.19,
Proposition B.18): an open, nonempty, convex set (hence connected), or a `C^{1,1}` domain of
Definition B.1. Boundedness is a separate hypothesis. -/
def IsConvexOrC11Domain (U : Set (Vec d)) : Prop :=
  (IsOpen U ∧ U.Nonempty ∧ Convex ℝ U) ∨ IsCkAlphaDomain 1 1 U

/-- **The weight `ρ_U^ε(x) = ε ∨ dist(x, ∂U)`** of (6.58), with the distance to `Uᶜ`; for `x` in
an open `U` with `Uᶜ ≠ ∅` it is the distance to `∂U` (`infDist_frontier_eq_of_mem`). -/
def boundaryWeight (U : Set (Vec d)) (ε : ℝ) (x : Vec d) : ℝ :=
  max ε (Metric.infDist x Uᶜ)

/-- The lattice norm of the open layer of width `r`, normalized by `r`:
`(ε^d / r ∑_{z ∈ εℤ^d ∩ (L_r + ε □₀)} A(z)^{2p/(p-2)})^{(p-2)/(2p)}`, with
`L_r = {x ∈ U : dist(x, ∂U) < r}` (`boundaryLayer U r`). -/
def layerLatticeNorm (U : Set (Vec d)) (r ε : ℝ) (p : ℝ≥0∞) (A : Vec d → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (r ^ (-(1 / dualExponent p))) *
    latticeLqNorm ε (cubeThickening (boundaryLayer U r) ε) (dualExponent p) A

/-- The layer norms of the rescaled correctors, `‖φ^ε_{e_k}‖_{L̲²(z + 2ε □₀)}` on the layer of width
`r`, summed over `k`. For `r = 3R(ε)` this is `X¹_ε` of (6.46) (`boundaryLayerCorrectorX`) divided
by `3^{(p-2)/(2p)}`. -/
def layerCorrectorX (U : Set (Vec d)) (r ε : ℝ) (p : ℝ≥0∞) (φ : Vec d → Vec d → ℝ) : ℝ≥0∞ :=
  ∑ k : Fin d, layerLatticeNorm U r ε p (cubeMeanL2 ε (rescaledCorrector ε (φ (unitVector k))))

/-- The layer norms of the corrector gradients, `‖(∇φ_{e_k})(·/ε)‖_{L̲²(z + 2ε □₀)}` on the layer of
width `r`, summed over `k`. For `r = 3R(ε)` this is `X²_ε` of (6.46) (`boundaryLayerCorrectorGradX`)
divided by `3^{(p-2)/(2p)}`. -/
def layerCorrectorGradX (U : Set (Vec d)) (r ε : ℝ) (p : ℝ≥0∞) (Dφ : Vec d → Vec d → Vec d) :
    ℝ≥0∞ :=
  ∑ k : Fin d, layerLatticeNorm U r ε p
    (cubeMeanL2 ε fun x => euclideanNorm (Dφ (unitVector k) (ε⁻¹ • x)))

/-! ## The random variables, as functions of the corrector data -/

/-- **The random variable `Y_{r,ε}` of Proposition 6.18** (up to the constant `C`), as given by its
proof (Step 4) with the corrections listed in `proposition_6_18_statement`:
`R(ε)^{-(α ∧ 1/2)} X_ε + 1 + Y²_{2r} + ε^{α ∧ (1/2 - 1/p)} Y¹_{2r}`, where `X_ε` is the random
variable of Theorem 6.11 (`dirichletTwoScaleX`), `Y²_{2r}` the layer norm of `(∇φ_{e_k})(·/ε)`
with the exponent `q = (p + 2)/2` of the proof, and `Y¹_{2r}` the layer norm of `φ^ε_{e_k}` with
the exponent `p`, both on the open layer of width `2r`, which contains `U \ U_r`. -/
def dirichletLayerY (U : Set (Vec d)) (r ε : ℝ) (p : ℝ≥0∞) (α γ : ℝ) (φ : Vec d → Vec d → ℝ)
    (Dφ : Vec d → Vec d → Vec d) (S : Vec d → Vec d → Mat d) : ℝ≥0∞ :=
  ENNReal.ofReal (boundaryLayerWidth d ε ^ (-min α (1 / 2))) *
      dirichletTwoScaleX U ε p α γ φ Dφ S +
    1 + layerCorrectorGradX U (2 * r) ε ((p + 2) / 2) Dφ +
    ENNReal.ofReal (ε ^ min α (1 / 2 - 1 / p.toReal)) * layerCorrectorX U (2 * r) ε p φ

/-- **The integrability exponent of the dual problem** in the proof of Proposition 6.19:
`p₁ = 8d/(4d - 1) ∈ (2, 16/7]` for `d ≥ 2`, used with the smoothness `α₁ = 3/4` and the exponent `γ₁ = 1/p₁`
of Lemma 6.14 (the book: `W^{3/2, 2+δ(d)}`, that is `α₁ = 1/2`; see
`proposition_6_19_statement`). The embedding `H²(U) ⊆ W^{1+α₁,p₁}(U)` holds since
`α₁ < 1 - d(1/2 - 1/p₁) = 7/8` (`dualProblem_exponents_admissible`). -/
def dualProblemExponent (d : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (8 * d / (4 * d - 1))

/-- **The random variable `X_ε` of Proposition 6.19** (up to the constant `C`), as given by its
proof: `R(ε)^{1/2} Y_{3R(ε),ε} Z_ε`, with `Z_ε` the random variable of Lemma 6.13 for `u`
(`boundaryLayerZ`) and `Y_{3R(ε),ε}` the random variable of Proposition 6.18 for the dual problem,
at the exponents `p₁ = dualProblemExponent d`, `α₁ = 3/4`, `γ₁ = 1/p₁`. The other terms of the
proof, `R(ε) Z_ε` (from `‖T_ε‖_{L²(U)}`) and `ε Z_ε` (Step 2), are at most a constant times this
one, since `Y ≥ 1` and `R(ε) + ε ≤ C R(ε)^{1/2}`. -/
def boundaryLayerSolutionX (U : Set (Vec d)) (ε : ℝ) (p : ℝ≥0∞) (α γ : ℝ)
    (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d) (S : Vec d → Vec d → Mat d) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (boundaryLayerWidth d ε)) *
    dirichletLayerY U (3 * boundaryLayerWidth d ε) ε (dualProblemExponent d) (3 / 4)
      (1 / (dualProblemExponent d).toReal) φ Dφ S *
    boundaryLayerZ U ε p α γ φ Dφ

/-- **The random variable `X_ε` of Theorem 6.17** (up to the constant `C`), as given by its proof:
`ε^α (1 + X_{ε,p}(U))`, the bound (6.56) of `∇(u^ε + v^ε - w^ε)` (with the erratum to (6.24) and
`X_{ε,p}` on `U`, as in `estimate_6_56_statement`) and of `‖w^ε - u‖_{L²(U)}` (by (6.33)), plus the
random variable of Proposition 6.19. -/
def optimalErrorX (U : Set (Vec d)) (ε : ℝ) (p : ℝ≥0∞) (α γ : ℝ) (φ : Vec d → Vec d → ℝ)
    (Dφ : Vec d → Vec d → Vec d) (S : Vec d → Vec d → Mat d) : ℝ≥0∞ :=
  ENNReal.ofReal (ε ^ α) * (1 + twoScaleXOn U ε p φ S) + boundaryLayerSolutionX U ε p α γ φ Dφ S

/-! ## Rates and exponents of (6.63), Proposition 6.19 and Theorem 6.17 -/

/-- The integrability exponent of Proposition 6.19 and Theorem 6.17 (products of two random
variables of Section 6.3): `s / 2` if `d = 2`, `1 + δ` if `d > 2`. -/
def productIntegrabilityExponent (d : ℕ) (s δ : ℝ) : ℝ :=
  if d = 2 then s / 2 else 1 + δ

/-- **The rate of (6.63)**, as given by the proof: `1`, except `|log ε|^{(1-α)/2}` if `d = 2` and
`α ≤ 1/2` (see `proposition_6_18_random_statement`). -/
def dirichletLayerRate (d : ℕ) (α ε : ℝ) : ℝ :=
  if d = 2 ∧ α ≤ 1 / 2 then |Real.log ε| ^ ((1 - α) / 2) else 1

/-- **The rate of Proposition 6.19**: `ε |log ε|^{1/2}` if `d = 2` and `α > 1/p`,
`ε^β |log ε|^{1/4}` if `d = 2` and `α ≤ 1/p`, `ε^β` if `d > 2`. -/
def boundaryLayerSolutionRate (d : ℕ) (p : ℝ≥0∞) (α β ε : ℝ) : ℝ :=
  if d = 2 then
    (if 1 / p.toReal < α then ε * Real.sqrt |Real.log ε|
      else ε ^ β * |Real.log ε| ^ (1 / 4 : ℝ))
  else ε ^ β

/-! ## Elementary facts -/

/-- The weight `ρ_U^ε` of (6.58) is positive for `ε > 0`. -/
theorem boundaryWeight_pos {U : Set (Vec d)} {ε : ℝ} (hε : 0 < ε) (x : Vec d) :
    0 < boundaryWeight U ε x :=
  lt_max_of_lt_left hε

/-- The value of the exponent `p₁` of the dual problem. -/
theorem dualProblemExponent_toReal (hd : 1 ≤ d) :
    (dualProblemExponent d).toReal = 8 * d / (4 * d - 1) := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold dualProblemExponent
  exact ENNReal.toReal_ofReal (div_nonneg (by positivity) (by linarith))

/-- The exponents of the dual problem, `p₁ = 8d/(4d - 1)`, `α₁ = 3/4`, `γ₁ = 1/p₁`, satisfy the
hypotheses of `proposition_6_18_statement` (`2 < p₁`, `0 ≤ γ₁ ≤ 1/p₁`, `γ₁ < α₁`), `α₁ > 1/2`, and
the condition `α₁ < 1 - d(1/2 - 1/p₁)` of the embedding `H²(U) ⊆ W^{1+α₁,p₁}(U)`. -/
theorem dualProblem_exponents_admissible (hd : 1 ≤ d) :
    2 < dualProblemExponent d ∧ 0 ≤ 1 / (dualProblemExponent d).toReal ∧
      1 / (dualProblemExponent d).toReal < 3 / 4 ∧ (1 / 2 : ℝ) < 3 / 4 ∧
      (3 / 4 : ℝ) < 1 - d * (1 / 2 - 1 / (dualProblemExponent d).toReal) := by
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < 4 * d - 1 := by linarith
  have hd0 : (0 : ℝ) < 8 * d := by linarith
  have hlt : (2 : ℝ) < 8 * d / (4 * d - 1) := by
    rw [lt_div_iff₀ hpos]
    linarith
  rw [dualProblemExponent_toReal hd, one_div_div]
  refine ⟨?_, div_nonneg hpos.le hd0.le, ?_, by norm_num, ?_⟩
  · unfold dualProblemExponent
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [h2, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    exact hlt
  · rw [div_lt_iff₀ hd0]
    linarith
  · have hd' : (d : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
    have e : (d : ℝ) * (1 / 2 - (4 * d - 1) / (8 * d)) = 1 / 8 := by
      field_simp
      ring
    linarith [e]

/-! ## The deterministic statements -/

/-- **Proposition 6.18** (6.64), deterministic form. For `d ≥ 2`, `α ∈ (0, 1]`, `p ∈ (2, ∞]`, an
exponent `γ ∈ [0, 1/p]` with `γ < α` (the exponent of Lemma 6.14 in `theorem_6_11_statement`) and a
bounded Lipschitz domain `U` there is `C(α, p, γ, U, d, Λ)` such that for every coefficient field
`a`, symmetric `aBar` of ellipticity `[1, Λ]`, correctors and flux correctors `D`, `ε ∈ (0, 1/2]`,
`r ∈ [R(ε), 1]`, `u ∈ W^{1+α,p}(ℝ^d)` and solution `u^ε ∈ u + H¹₀(U)` (weak gradient `gε`) of
(6.38), `‖∇u^ε‖_{L²(U \ U_r)} ≤ C r^{α ∧ 1/2} Y_{r,ε} ‖u‖_{W^{1+α,p}(ℝ^d)}` (`dirichletLayerY`).

Differences with the print: (6.64) bounds the normalized norm `‖∇u^ε‖_{L̲²(U \ U_r)}` (the proof
writes it `(r⁻¹ ∫_{U \ U_r} |·|²)^{1/2}`) by `Y_{r,ε} r^{α - 1/2}`; here the norm is not normalized
and the power is `r^{α ∧ 1/2}`, which is equivalent since `c r ≤ |U \ U_r| ≤ C r` for `r ≤ 1`;
`α ∈ (0, 1]` (the print: `α ∈ (0, 1/2]`; for `α > 1/2` the bound is the one at `α = 1/2`, as for
smooth data, and Proposition 6.19 uses the case `α = 3/4`); `Y_{r,ε}` is the explicit function of
the correctors given by Step 4 of the proof, with three corrections: `R(ε)^{-(α ∧ 1/2)}` in place
of `R(ε)^{-1/2}` in front of `X_ε` (the step needs only `r^{-1/2} ≤ r^{α ∧ 1/2 - 1/2} R(ε)^{-(α ∧ 1/2)}`
for `r ≥ R(ε)`, while `R(ε)^{-1/2} X_ε ≥ R(ε)^{-1/2} ε^α` is unbounded for `α < 1/2`); the term of
Step 3, `ε φ^ε_{e_k} ∇(∂_k u ∗ ζ_ε)`, bounded by (6.34) (the factor `ε^{α ∧ (1/2 - 1/p)}` times the
layer norm of `φ^ε`, in place of `ε ‖φ^ε ∗ ζ_ε‖`: the gradient falls on `ζ_ε`); the norms of
Steps 2 and 3 are the lattice sums of Lemma 6.9 on the open layer of width `2r` (the print: norms
of `· ∗ ζ_ε` in `L^{q/(q-2)}(U^r \ U_{2r})`, `q = (p + 2)/2`); `ā` is a hypothesis and every
solution `u^ε` is covered, as in `theorem_6_11_statement`; the bound (6.63) of `Y_{r,ε}` is
`proposition_6_18_random_statement`. -/
def proposition_6_18_statement : Prop :=
  ∀ (d : ℕ) (Λ α γ : ℝ) (p : ℝ≥0∞), 2 ≤ d → 0 < α → α ≤ 1 → 2 < p → 0 ≤ γ →
    γ ≤ 1 / p.toReal → γ < α →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (D : CorrectorData a aBar) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
    ∀ r : ℝ, boundaryLayerWidth d ε ≤ r → r ≤ 1 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ p u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
    ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d),
    H01 U (fun x => uε x - u x) (fun x => gε x - Du x) →
    HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - aBar.mulVec (Du x))
      (fun _ => 0) →
      eLpNorm (fun x => euclideanNorm (gε x)) 2 (volume.restrict (U \ innerParallelSet U r)) ≤
        ENNReal.ofReal (C * r ^ min α (1 / 2)) * dirichletLayerY U r ε p α γ D.φ D.Dφ D.S *
          sobolevOnePlusNorm α p u Du D2u

/-- **Proposition 6.19** (6.71), deterministic form. For `d ≥ 2`, `α ∈ (0, 1]`, `p ∈ (2, ∞]`, an
exponent `γ ∈ [0, 1/p]` with `γ < α` and a bounded domain `U` which is convex or `C^{1,1}` there is
`C(α, p, γ, U, d, Λ)` such that for `a`, `aBar`, `D`, `ε ∈ (0, 1/2]` and `u ∈ W^{1+α,p}(ℝ^d)` as in
`theorem_6_11_statement`, every weak gradient `Dw` of `w^ε` in `U` and every solution `v^ε` (weak
gradient `gv`) of (6.40), as in `estimate_6_52_statement`,
`‖v^ε‖_{L²(U)} + ‖ρ_U^ε ∇v^ε‖_{L²(U)} ≤ C X_ε ‖u‖_{W^{1+α,p}(ℝ^d)}`, with
`X_ε = R(ε)^{1/2} Y_{3R(ε),ε} Z_ε` (`boundaryLayerSolutionX`).

Differences with the print: `X_ε` is the explicit function of the correctors given by the proof;
the dual problem (6.72) is treated with Proposition 6.18 at the smoothness `α₁ = 3/4` and the
exponent `p₁ = 8d/(4d - 1)` (`dualProblemExponent`), using `ψ ∈ H²(U) ⊆ W^{1+α₁,p₁}(U)`, in place
of the book's `W^{3/2, 2+δ}(U)` (`α₁ = 1/2`): at `α₁ = 1/2` in `d = 2` the bound (6.63) does not
follow from the proof of Proposition 6.18 (`R(ε)^{-1/2} X_ε` is only `O_s(C |log ε|^{1/4})` by the
first line of (6.37)), and the rates of the statement would carry an extra `|log ε|^{1/4}`; at
`α₁ ∈ (1/2, 1)` the second line of (6.37) gives `R(ε)^{-1/2} X_ε ≤ O_s(C)`. Also `α ∈ (0, 1]` (the
print: `α ∈ (0, ∞)`; for `α ≥ 1` the printed rates are those of `α = 1`), `p = ∞` is allowed (the
print: `p ∈ (2, ∞)`; Theorem 6.17 uses `p = ∞`), `ā` is a hypothesis and every solution `v^ε` is
covered; the bounds of `X_ε` are `proposition_6_19_random_statement`. -/
def proposition_6_19_statement : Prop :=
  ∀ (d : ℕ) (Λ α γ : ℝ) (p : ℝ≥0∞), 2 ≤ d → 0 < α → α ≤ 1 → 2 < p → 0 ≤ γ →
    γ ≤ 1 / p.toReal → γ < α →
  ∀ U : Set (Vec d), Bornology.IsBounded U → IsConvexOrC11Domain U →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (D : CorrectorData a aBar) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ p u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
    ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
    ∀ (vε : Vec d → ℝ) (gv : Vec d → Vec d),
    H01 U (fun x => vε x - (twoScaleExpansion ε u Du D.φ x - u x))
      (fun x => gv x - (Dw x - Du x)) →
    HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gv x)) (fun _ => 0) →
      eLpNorm vε 2 (volume.restrict U) +
          eLpNorm (fun x => boundaryWeight U ε x * euclideanNorm (gv x)) 2 (volume.restrict U) ≤
        ENNReal.ofReal C * boundaryLayerSolutionX U ε p α γ D.φ D.Dφ D.S *
          sobolevOnePlusNorm α p u Du D2u

/-- **Theorem 6.17** (6.59)-(6.60), deterministic form. For `d ≥ 2`, `α ∈ (0, 1]`, `p ∈ (2, ∞]`, an
exponent `γ ∈ [0, 1/p]` with `γ < α` and a bounded domain `U` which is convex or `C^{1,1}` there is
`C(α, p, γ, U, d, Λ)` such that for `a`, `aBar`, `D`, `ε ∈ (0, 1/2]`, `u ∈ W^{1+α,p}(ℝ^d)` and every
solution `u^ε ∈ u + H¹₀(U)` (weak gradient `gε`) of (6.38), as in `theorem_6_11_statement`,
`‖u^ε - u‖_{L²(U)} ≤ C X_ε ‖u‖_{W^{1+α,p}(ℝ^d)}` (6.60), and for every weak gradient `Dw` of the
two-scale expansion `w^ε` (6.19) in `U`, `‖(∇u^ε - Dw) ρ_U^ε‖_{L²(U)} ≤ C X_ε ‖u‖_{W^{1+α,p}(ℝ^d)}`
(6.59), with `X_ε = ε^α (1 + X_{ε,p}(U)) + R(ε)^{1/2} Y_{3R(ε),ε} Z_ε` (`optimalErrorX`).

Differences with the print: the random variable is the explicit function of the correctors given
by the proof (Proposition 6.19 as in `proposition_6_19_statement`), and its bound is
`theorem_6_17_random_statement`; the factor `1 + X_{ε,p}` (erratum to (6.24)) and `X_{ε,p}` on `U`,
as in `theorem_6_11_statement`; `ρ_U^ε` uses the supremum-norm distance; `ā` is a hypothesis and
every solution `u^ε` is covered. -/
def theorem_6_17_statement : Prop :=
  ∀ (d : ℕ) (Λ α γ : ℝ) (p : ℝ≥0∞), 2 ≤ d → 0 < α → α ≤ 1 → 2 < p → 0 ≤ γ →
    γ ≤ 1 / p.toReal → γ < α →
  ∀ U : Set (Vec d), Bornology.IsBounded U → IsConvexOrC11Domain U →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (D : CorrectorData a aBar) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ p u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
    ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d),
    H01 U (fun x => uε x - u x) (fun x => gε x - Du x) →
    HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - aBar.mulVec (Du x))
      (fun _ => 0) →
    eLpNorm (fun x => uε x - u x) 2 (volume.restrict U) ≤
        ENNReal.ofReal C * optimalErrorX U ε p α γ D.φ D.Dφ D.S *
          sobolevOnePlusNorm α p u Du D2u ∧
      ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
        eLpNorm (fun x => boundaryWeight U ε x * euclideanNorm (gε x - Dw x)) 2
            (volume.restrict U) ≤
          ENNReal.ofReal C * optimalErrorX U ε p α γ D.φ D.Dφ D.S *
            sobolevOnePlusNorm α p u Du D2u

/-! ## The stochastic link and the printed forms -/

/-- **The stochastic input of Section 6.4**: (6.25) on `U` (Remark 6.5), (6.47), and the analogue
of (6.47) on the layers of every width `ρ ≥ R(ε)`, for every exponent `p > 2` and one choice of
correctors. For `d ≥ 2` and `Λ ≥ 1` there is `δ(d, Λ) > 0` such that for `s ∈ (0, 2)` and a bounded
Lipschitz domain `U` there are constants `C(s, p, U, d, Λ)` with, for every law satisfying
(0.10)-(0.11), random variables `X ≤ O_s(C |log ε|^{1/2})` (`d = 2`), `X ≤ O_{2+δ}(C)` (`d > 2`) and
`Y ≤ O_{2+δ}(C)`, and almost surely correctors and flux correctors `D` with `X_{ε,p}(U)`, `X¹_ε` and
the layer norms of `φ^ε_{e_k}` at most `X`, and `X²_ε` and the layer norms of `(∇φ_{e_k})(·/ε)` at
most `Y`, for every `p > 2`, `ε ∈ (0, 1/2]` and `ρ ≥ R(ε)`. -/
def section_6_4_stochastic_input_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧
  ∀ s : ℝ, 0 < s → s < 2 →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ≥0∞ → ℝ, (∀ p : ℝ≥0∞, 0 < C p) ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X Y : ℝ≥0∞ → ℝ → ℝ → CoefficientField d Λ → ℝ,
    (∀ p : ℝ≥0∞, 2 < p → ∀ ε ρ : ℝ, 0 < ε → ε ≤ 1 / 2 → boundaryLayerWidth d ε ≤ ρ →
      OsBound P (X p ε ρ) (twoScaleIntegrabilityExponent d s δ)
          (C p * correctorSizeFactor d ε) ∧
        OsBound P (Y p ε ρ) (2 + δ) (C p)) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ p : ℝ≥0∞, 2 < p →
      ∀ ε ρ : ℝ, 0 < ε → ε ≤ 1 / 2 → boundaryLayerWidth d ε ≤ ρ →
      twoScaleXOn U ε p D.φ D.S ≤ ENNReal.ofReal (X p ε ρ a) ∧
      boundaryLayerCorrectorX U ε p D.φ ≤ ENNReal.ofReal (X p ε ρ a) ∧
      layerCorrectorX U ρ ε p D.φ ≤ ENNReal.ofReal (X p ε ρ a) ∧
      boundaryLayerCorrectorGradX U ε p D.Dφ ≤ ENNReal.ofReal (Y p ε ρ a) ∧
      layerCorrectorGradX U ρ ε p D.Dφ ≤ ENNReal.ofReal (Y p ε ρ a)

/-- **Proposition 6.18** as printed, (6.63)-(6.64), in the form given by the proof: for `d ≥ 2` and
`Λ ≥ 1` there is `δ(d, Λ) > 0` such that for `s ∈ (0, 2)`, `α ∈ (0, 1]`, `p ∈ (2, ∞]` and a bounded
Lipschitz domain `U` there is `C(s, α, p, U, d, Λ)` with, for every law satisfying (0.10)-(0.11),
random variables `Y_{r,ε}` (`r ∈ [R(ε), 1]`) with `Y_{r,ε} ≤ O_s(C)` (`d = 2`, `α > 1/2`),
`Y_{r,ε} ≤ O_s(C |log ε|^{(1-α)/2})` (`d = 2`, `α ≤ 1/2`), `Y_{r,ε} ≤ O_{2+δ}(C)` (`d > 2`), such
that almost surely, for every `ε ∈ (0, 1/2]`, `r ∈ [R(ε), 1]`, `u ∈ W^{1+α,p}(ℝ^d)` and solution
`u^ε` of (6.38) with `aBar` the homogenized matrix,
`‖∇u^ε‖_{L²(U \ U_r)} ≤ r^{α ∧ 1/2} Y_{r,ε} ‖u‖_{W^{1+α,p}(ℝ^d)}`.

Difference with the print: in `d = 2` with `α ≤ 1/2` (the range of the print) the print claims
`Y_{r,ε} ≤ O_s(C)`; the proof gives the factor `|log ε|^{(1-α)/2}`, from
`R(ε)^{-α} ε^α X_{ε,p} = |log ε|^{-α/2} X_{ε,p}` and (6.25) (`dirichletLayerRate`). This case is not
used by Proposition 6.19 in the form `proposition_6_19_statement`. -/
def proposition_6_18_random_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧
  ∀ (s α : ℝ) (p : ℝ≥0∞), 0 < s → s < 2 → 0 < α → α ≤ 1 → 2 < p →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ Y : ℝ → ℝ → CoefficientField d Λ → ℝ,
    (∀ ε r : ℝ, 0 < ε → ε ≤ 1 / 2 → boundaryLayerWidth d ε ≤ r → r ≤ 1 →
      OsBound P (Y r ε) (twoScaleIntegrabilityExponent d s δ) (C * dirichletLayerRate d α ε)) ∧
    ∀ᵐ a ∂P, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ r : ℝ, boundaryLayerWidth d ε ≤ r → r ≤ 1 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ p u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
    ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d),
    H01 U (fun x => uε x - u x) (fun x => gε x - Du x) →
    HasWeakDivergence U
      (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - (homogenizedMatrix P).mulVec (Du x)) (fun _ => 0) →
      eLpNorm (fun x => euclideanNorm (gε x)) 2 (volume.restrict (U \ innerParallelSet U r)) ≤
        ENNReal.ofReal (r ^ min α (1 / 2) * Y r ε a) * sobolevOnePlusNorm α p u Du D2u

/-- **Proposition 6.19** as printed, (6.70)-(6.71): for `d ≥ 2` and `Λ ≥ 1` there is `δ(d, Λ) > 0`
such that for `s ∈ (0, 2)`, `α ∈ (0, 1]`, `p ∈ (2, ∞]`, `β ∈ (0, 1] ∩ (0, 1 + α - 1/p)` and a bounded
domain `U` which is convex or `C^{1,1}` there is `C(s, α, p, β, U, d, Λ)` with, for every law
satisfying (0.10)-(0.11), random variables `X_ε ≤ O_{s/2}(C ε |log ε|^{1/2})` (`d = 2`, `α > 1/p`),
`X_ε ≤ O_{s/2}(C ε^β |log ε|^{1/4})` (`d = 2`, `α ≤ 1/p`), `X_ε ≤ O_{1+δ}(C ε^β)` (`d > 2`), and
almost surely correctors and flux correctors `D` such that for every `ε ∈ (0, 1/2]`,
`u ∈ W^{1+α,p}(ℝ^d)`, weak gradient `Dw` of `w^ε` in `U` and solution `v^ε` of (6.40),
`‖v^ε‖_{L²(U)} + ‖ρ_U^ε ∇v^ε‖_{L²(U)} ≤ X_ε ‖u‖_{W^{1+α,p}(ℝ^d)}`. -/
def proposition_6_19_random_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧
  ∀ (s α β : ℝ) (p : ℝ≥0∞), 0 < s → s < 2 → 0 < α → α ≤ 1 → 2 < p → 0 < β → β ≤ 1 →
    β < 1 + α - 1 / p.toReal →
  ∀ U : Set (Vec d), Bornology.IsBounded U → IsConvexOrC11Domain U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X : ℝ → CoefficientField d Λ → ℝ,
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (X ε) (productIntegrabilityExponent d s δ)
        (C * boundaryLayerSolutionRate d p α β ε)) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ p u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
    ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
    ∀ (vε : Vec d → ℝ) (gv : Vec d → Vec d),
    H01 U (fun x => vε x - (twoScaleExpansion ε u Du D.φ x - u x))
      (fun x => gv x - (Dw x - Du x)) →
    HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gv x)) (fun _ => 0) →
      eLpNorm vε 2 (volume.restrict U) +
          eLpNorm (fun x => boundaryWeight U ε x * euclideanNorm (gv x)) 2 (volume.restrict U) ≤
        ENNReal.ofReal (X ε a) * sobolevOnePlusNorm α p u Du D2u

/-- **Theorem 6.17** as printed, (6.59)-(6.60): for `d ≥ 2` and `Λ ≥ 1` there is `δ(d, Λ) > 0` such
that for `s ∈ (0, 2)`, `α ∈ (0, 1]`, `p ∈ (2, ∞]` and a bounded domain `U` which is convex or
`C^{1,1}` there is `C(s, α, p, U, d, Λ)` with, for every law satisfying (0.10)-(0.11), random
variables `X_ε ≤ O_{s/2}(C ε^α |log ε|^{1/2})` (`d = 2`), `X_ε ≤ O_{1+δ}(C ε^α)` (`d > 2`), and almost
surely correctors and flux correctors `D` such that for every `ε ∈ (0, 1/2]`,
`u ∈ W^{1+α,p}(ℝ^d)` and solution `u^ε` of (6.38) with `aBar` the homogenized matrix,
`‖u^ε - u‖_{L²(U)} ≤ X_ε ‖u‖_{W^{1+α,p}(ℝ^d)}`, and for every weak gradient `Dw` of `w^ε` in `U`,
`‖(∇u^ε - Dw) ρ_U^ε‖_{L²(U)} ≤ X_ε ‖u‖_{W^{1+α,p}(ℝ^d)}`. -/
def theorem_6_17_random_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧
  ∀ (s α : ℝ) (p : ℝ≥0∞), 0 < s → s < 2 → 0 < α → α ≤ 1 → 2 < p →
  ∀ U : Set (Vec d), Bornology.IsBounded U → IsConvexOrC11Domain U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X : ℝ → CoefficientField d Λ → ℝ,
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (X ε) (productIntegrabilityExponent d s δ)
        (C * ε ^ α * correctorSizeFactor d ε)) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ p u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
    ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d),
    H01 U (fun x => uε x - u x) (fun x => gε x - Du x) →
    HasWeakDivergence U
      (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - (homogenizedMatrix P).mulVec (Du x)) (fun _ => 0) →
    eLpNorm (fun x => uε x - u x) 2 (volume.restrict U) ≤
        ENNReal.ofReal (X ε a) * sobolevOnePlusNorm α p u Du D2u ∧
      ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
        eLpNorm (fun x => boundaryWeight U ε x * euclideanNorm (gε x - Dw x)) 2
            (volume.restrict U) ≤
          ENNReal.ofReal (X ε a) * sobolevOnePlusNorm α p u Du D2u

end QSH
