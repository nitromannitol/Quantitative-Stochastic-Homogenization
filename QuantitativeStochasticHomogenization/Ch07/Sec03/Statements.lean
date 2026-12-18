import QuantitativeStochasticHomogenization.Ch07.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch06.Sec03.Statements

/-!
# Section 7.3: statements of Theorem 7.16, Proposition 7.17 and Lemma 7.18

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 7, Section 7.3 (`W^{1,p}`-Type Estimates for the Two-Scale Expansion Error).

As in Sections 6.2-6.3 and 7.1-7.2, the main statements are deterministic: a coefficient field `a`,
a symmetric elliptic matrix `aBar`, correctors and flux correctors given as data
(`CorrectorData a aBar`), and, for Theorem 7.16, a positive 2-Lipschitz scale `ρ ≥ ε` above which
the interior and boundary Lipschitz estimates hold for `a(·/ε)` (`LipschitzEstimateAbove`,
`BoundaryLipschitzEstimateAbove`). The book's random variables `Y_{ε,p,q}` (Theorem 7.16),
`Z_{ε,p,q}` (Proposition 7.17) and `Z_ε` (Lemma 7.18) are explicit functions of the corrector
data, and the printed forms with the bounds (7.39), (7.42), (7.47) are the `_random_statement`s.

Defined here:

* the exponent `p'` with `2p'/(p'-2) = pq/(q-p)`, that is `1/p' = 1/2 - 1/p + 1/q`
  (`lpTwoScaleExponent`): with it, the corrector norms of the proofs of Proposition 7.17 and
  Lemma 7.18 (exponent `qp/(q-p)`) are the random variables `X_{ε,p'}` of (6.23)
  (`twoScaleXOn`) and `X¹_ε`, `X²_ε` of (6.46) (`boundaryLayerCorrectorX`,
  `boundaryLayerCorrectorGradX`) of Sections 6.2-6.3, with `p'` in place of `p`;
* the bound of the proof of Lemma 7.18 (`lpBoundaryLayerBound`, `lpBoundaryLayerZ`) and the random
  variable of Theorem 7.16 (`lpDirichletTwoScaleY`);
* the rates of (7.39) and (7.47) (`lpDirichletTwoScaleRate`, `lpBoundaryLayerRate`);
* the statements, as `Prop`s.

Differences with the printed statements are listed in the docstrings.
-/

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Exponents and the random variables, as functions of the corrector data -/

/-- **The exponent `p'` of the corrector norms of Section 7.3**: `1/p' = 1/2 - 1/p + 1/q`, so that
`2p'/(p'-2) = pq/(q-p)` (`dualExponent_lpTwoScaleExponent`), the exponent of the corrector norms in
the proofs of Proposition 7.17 and Lemma 7.18; `p' = 2p/(p-2)` for `q = ∞`. -/
def lpTwoScaleExponent (p : ℝ) (q : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 2 - 1 / p + 1 / q.toReal)⁻¹

/-- The exponent `2p'/(p'-2)` of `p' = lpTwoScaleExponent p q` is `(1/p - 1/q)⁻¹ = pq/(q-p)`. -/
theorem dualExponent_lpTwoScaleExponent {p : ℝ} (hp : 2 < p) {q : ℝ≥0∞}
    (hq : ENNReal.ofReal p < q) :
    dualExponent (lpTwoScaleExponent p q) = (1 / p - 1 / q.toReal)⁻¹ := by
  have hp0 : 0 < p := by linarith
  have hpq : 1 / q.toReal < 1 / p := by
    by_cases htop : q = ⊤
    · rw [htop, ENNReal.toReal_top, div_zero]
      exact one_div_pos.2 hp0
    · exact one_div_lt_one_div_of_lt hp0 ((ENNReal.ofReal_lt_iff_lt_toReal hp0.le htop).1 hq)
  have hp2 : 1 / p < 1 / 2 := one_div_lt_one_div_of_lt two_pos hp
  have hq0 : 0 ≤ 1 / q.toReal := one_div_nonneg.2 ENNReal.toReal_nonneg
  set c := 1 / 2 - 1 / p + 1 / q.toReal with hc_def
  have hc : 0 < c := by rw [hc_def]; linarith
  have hc2 : c < 1 / 2 := by rw [hc_def]; linarith
  have hden : c⁻¹ - 2 ≠ 0 := by
    have : 2 < c⁻¹ := by
      rw [lt_inv_comm₀ two_pos hc]
      linarith
    linarith
  have hpq' : 1 / p - 1 / q.toReal = (1 - 2 * c) / 2 := by rw [hc_def]; ring
  unfold dualExponent lpTwoScaleExponent
  split_ifs with htop
  · exact absurd htop ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal (inv_nonneg.2 hc.le), hpq']
  have h12 : 1 - 2 * c ≠ 0 := by linarith
  field_simp

/-- For `2 < p < q`, the exponent `p' = lpTwoScaleExponent p q` is in `(2, ∞)`, the range of the
exponent `p` of (6.23) and of the stochastic input `section_6_3_stochastic_input_statement`. -/
theorem two_lt_lpTwoScaleExponent {p : ℝ} (hp : 2 < p) {q : ℝ≥0∞} (hq : ENNReal.ofReal p < q) :
    2 < lpTwoScaleExponent p q := by
  have hp0 : 0 < p := by linarith
  have hpq : 1 / q.toReal < 1 / p := by
    by_cases htop : q = ⊤
    · rw [htop, ENNReal.toReal_top, div_zero]
      exact one_div_pos.2 hp0
    · exact one_div_lt_one_div_of_lt hp0 ((ENNReal.ofReal_lt_iff_lt_toReal hp0.le htop).1 hq)
  have hp2 : 1 / p < 1 / 2 := one_div_lt_one_div_of_lt two_pos hp
  have hq0 : 0 ≤ 1 / q.toReal := one_div_nonneg.2 ENNReal.toReal_nonneg
  have hc : 0 < 1 / 2 - 1 / p + 1 / q.toReal := by linarith
  unfold lpTwoScaleExponent
  rw [← ENNReal.ofReal_ofNat 2, ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 hc),
    lt_inv_comm₀ two_pos hc]
  linarith

/-- **The bound of the proof of Lemma 7.18**, for layer quantities `A` (potential) and `B`
(gradient): `R^{1/p} ε^α R^{-1/q} A + R^{1/p + γ - 1/q} (ε / R · A + B)`, `R = R(ε)` of (6.42),
with `1/q = 0` for `q = ∞` (pass `q.toReal`); `γ` is the exponent of Lemma 6.14 for
`‖∇u‖_{L^q}` on the layer, `γ = β - 1/p + 1/q` for the `β` of (7.46). For `p = 2` this is
`boundaryLayerBound` of Lemma 6.13 (with `q` in place of its `p`). -/
def lpBoundaryLayerBound (d : ℕ) (ε p q α γ : ℝ) (A B : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (boundaryLayerWidth d ε ^ (1 / p) * ε ^ α *
      boundaryLayerWidth d ε ^ (-(1 / q))) * A +
    ENNReal.ofReal (boundaryLayerWidth d ε ^ (1 / p + γ - 1 / q)) *
      (ENNReal.ofReal (ε / boundaryLayerWidth d ε) * A + B)

/-- **The random variable `Z_ε` of Lemma 7.18**, as given by its proof: `lpBoundaryLayerBound` of
the layer norms `X¹_ε`, `X²_ε` of (6.46) with the exponent `qp/(q-p)` (that is, with `p'` of
`lpTwoScaleExponent` in place of the `p` of (6.46)). -/
def lpBoundaryLayerZ (U : Set (Vec d)) (ε p : ℝ) (q : ℝ≥0∞) (α γ : ℝ) (φ : Vec d → Vec d → ℝ)
    (Dφ : Vec d → Vec d → Vec d) : ℝ≥0∞ :=
  lpBoundaryLayerBound d ε p q.toReal α γ
    (boundaryLayerCorrectorX U ε (lpTwoScaleExponent p q) φ)
    (boundaryLayerCorrectorGradX U ε (lpTwoScaleExponent p q) Dφ)

/-- **The random variable `Y_{ε,p,q}` of Theorem 7.16** (up to the constant `C`), as given by its
proof: `ε^α (1 + X_{ε,p'}(U + B_2)) + Z_ε`, the error of Proposition 7.17 (on the neighbourhood
`U + B_1` of `U`, whose corrector norms are taken on `U + B_2`) and the boundary layer of
Lemma 7.18. -/
def lpDirichletTwoScaleY (U : Set (Vec d)) (ε p : ℝ) (q : ℝ≥0∞) (α γ : ℝ)
    (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d) (S : Vec d → Vec d → Mat d) : ℝ≥0∞ :=
  ENNReal.ofReal (ε ^ α) *
      (1 + twoScaleXOn (Metric.thickening 2 U) ε (lpTwoScaleExponent p q) φ S) +
    lpBoundaryLayerZ U ε p q α γ φ Dφ

/-! ## Rates of (7.39) and (7.47) -/

/-- **The rate of (7.39)**: `ε^α |log ε|^{1/2}` if `d = 2` and `α ≤ 1/p`,
`ε^{1/p} |log ε|^{1/(2p)}` if `d = 2` and `α > 1/p`, `ε^{α ∧ 1/p}` if `d > 2`. -/
def lpDirichletTwoScaleRate (d : ℕ) (p α ε : ℝ) : ℝ :=
  if d = 2 then
    (if α ≤ 1 / p then ε ^ α * Real.sqrt |Real.log ε|
      else ε ^ (1 / p) * |Real.log ε| ^ (1 / (2 * p)))
  else ε ^ (min α (1 / p))

/-- **The rate of (7.47)**: `ε^{1/p} |log ε|^{1/(2p)}` if `d = 2` and `α > 1/q`, `ε^β`
otherwise. -/
def lpBoundaryLayerRate (d : ℕ) (p q α β ε : ℝ) : ℝ :=
  if d = 2 ∧ 1 / q < α then ε ^ (1 / p) * |Real.log ε| ^ (1 / (2 * p)) else ε ^ β

/-! ## The deterministic statements -/

/-- **Proposition 7.17** (7.44), deterministic form. For `d ≥ 2`, `α ∈ (0, 1]`, `p ∈ (2, ∞)`,
`q ∈ (p, ∞]` and a bounded open `V` there is `C(α, p, q, V, d, Λ)` such that for every coefficient
field `a`, symmetric `aBar` of ellipticity `[1, Λ]`, correctors and flux correctors `D`,
`ε ∈ (0, 1/2]` and `u ∈ W^{1+α,q}(ℝ^d)`, the field `F^ε` of (6.28) satisfies
`‖ζ_ε ∗ |F^ε|²‖^{1/2}_{L^{p/2}(V)} ≤ C ε^α (1 + X_{ε,p'}(V + B_1)) ‖u‖_{W^{1+α,q}(ℝ^d)}`,
with `X_{ε,p'}` the random variable (6.23) (`twoScaleXOn`) for the exponent `p'` of
`lpTwoScaleExponent`, whose corrector norms carry the exponent `qp/(q-p)` of the proof.

The identity (7.43) with `F = F^ε` is (6.27), the first part of `lemma_6_7_statement`.

Differences with the print: the bound is on any bounded open `V`, with the corrector norms on the
neighbourhood `V + B_1` (sup-metric thickening), and the print's `B_2`, `B_3` are `V = B_2`,
`V + B_1`; the proof of Theorem 7.16 needs it on a neighbourhood of `U`. The factor is
`1 + X_{ε,p'}`, as in the erratum to (6.24): the term `(a^ε - aBar)∇(u - ζ_ε ∗ u)` of `F^ε` is
bounded by `C ε^α ‖u‖` with no corrector factor; the printed form (where `Z_{ε,p,q}` is an
existential random variable) is unaffected. The proof's `‖∇u‖_{W^{α,p}(ℝ^d)}` for the first term is
read `‖∇u‖_{W^{α,q}}` (Lemma 6.8 with exponent `q` and Hölder on the bounded set; `W^{α,q}` does not
embed in `W^{α,p}` on bounded sets for fractional `α`). The corrector norm of the proof,
`‖‖S^ε‖_{L²(·+3ε□₀)} + ‖φ^ε‖_{L²(·+3ε□₀)}‖_{L^{qp/(q-p)}(B_3)}`, is replaced by its lattice
version (6.23) (normalized `L̲²` norms on the cubes `z + 2ε □₀`), comparable up to `C(d)`;
`α ≤ 1`; `aBar` is a hypothesis, as in `theorem_6_4_statement`; the norms are unnormalized. -/
def proposition_7_17_statement : Prop :=
  ∀ (d : ℕ) (Λ α p : ℝ) (q : ℝ≥0∞), 2 ≤ d → 0 < α → α ≤ 1 → 2 < p → ENNReal.ofReal p < q →
  ∀ V : Set (Vec d), IsOpen V → Bornology.IsBounded V →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (D : CorrectorData a aBar) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ q u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ q (fun x => Du x k) (D2u k)) →
      eLpNorm (mollifierConv ε fun x => euclideanSq (twoScaleFlux a aBar ε u Du D.φ D.S x))
          (ENNReal.ofReal (p / 2)) (volume.restrict V) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (C * ε ^ α) *
          (1 + twoScaleXOn (Metric.thickening 1 V) ε (lpTwoScaleExponent p q) D.φ D.S) *
          sobolevOnePlusNorm α q u Du D2u

/-- **Lemma 7.18** (7.48), deterministic form. For `d ≥ 2`, `p ∈ (2, ∞)`, `q ∈ (p, ∞]`,
`α ∈ (0, 1]`, an exponent `γ ∈ [0, 1/q]` with `γ < α` (the exponent of Lemma 6.14 for `∇u` in
`L^q`, `γ = β - 1/p + 1/q` for the `β` of (7.46)) and a bounded Lipschitz domain `U` there is
`C(p, q, α, γ, U, d)` such that for correctors `D`, `ε ∈ (0, 1/2]`, `u ∈ W^{1+α,q}(ℝ^d)` and every
weak gradient `DT` of the test function `T_ε` of (6.41) in `U`,
`‖ζ_ε ∗ 1_U |DT|²‖^{1/2}_{L^{p/2}(U)} ≤ C Z_ε ‖u‖_{W^{1+α,q}(ℝ^d)}`,
with `Z_ε = R^{1/p} ε^α R^{-1/q} X¹_ε + R^{1/p + γ - 1/q} (ε/R X¹_ε + X²_ε)` (`lpBoundaryLayerZ`)
and `X¹_ε`, `X²_ε` the layer norms of (6.46) with the exponent `qp/(q-p)`.

Differences with the print: the left side is `ζ_ε ∗ 1_U |∇T_ε|²`, not `ζ_ε ∗ |∇T_ε|²`; it is at
most the print's, and it is what the proof of Theorem 7.16 uses ((7.57) has `ζ ∗ 1_U |a^ε ∇T_ε|²`;
the passage (7.58) from the scale `ε X(·/ε)` to the scale `ε` holds with norms on `U` by the
interior density of the Lipschitz domain `U`). It uses `∇T_ε` in `U` only, so the layer norms are
those of the inner layer `{x ∈ U : dist(x, ∂U) < 3R(ε)}` of Section 6.3. `Z_ε` is the explicit function of the
correctors given by the proof, its bound (7.47) is `lemma_7_18_random_statement`; `q = ∞` is allowed
(then `γ = 0`, Lemma 6.14 is not needed, and Theorem 7.16 includes `q = ∞`); `α ≤ 1` as in
`lemma_6_13_statement`; the norms are unnormalized. -/
def lemma_7_18_statement : Prop :=
  ∀ (d : ℕ) (p α γ : ℝ) (q : ℝ≥0∞), 2 ≤ d → 2 < p → ENNReal.ofReal p < q → 0 < α → α ≤ 1 →
    0 ≤ γ → γ ≤ 1 / q.toReal → γ < α →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ (Λ : ℝ) (a : CoefficientField d Λ) (aBar : Mat d) (D : CorrectorData a aBar)
    (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ q u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ q (fun x => Du x k) (D2u k)) →
    ∀ DT : Vec d → Vec d, HasWeakGradient U (boundaryLayerTest U ε u Du D.φ) DT →
      eLpNorm (mollifierConv ε (indicatorSqNorm U DT)) (ENNReal.ofReal (p / 2))
          (volume.restrict U) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal C * lpBoundaryLayerZ U ε p q α γ D.φ D.Dφ * sobolevOnePlusNorm α q u Du D2u

/-- **Theorem 7.16** (7.41), deterministic form. For `d ≥ 2`, `Λ ≥ 1`, `CL > 0`, `α ∈ (0, 1]`,
`p ∈ (2, ∞)`, `q ∈ (p, ∞]`, an exponent `γ ∈ [0, 1/q]` with `γ < α` (that of
`lemma_7_18_statement`) and a bounded Lipschitz domain `U` there is `C(α, p, q, γ, U, d, Λ, CL)`
such that for every coefficient field `a`, symmetric `aBar` of ellipticity `[1, Λ]`, correctors and
flux correctors `D`, `ε ∈ (0, 1/2]`, every 2-Lipschitz scale `ρ ≥ ε` above which the interior and
the boundary Lipschitz estimates on `U` hold for `a(·/ε)` with constant `CL`, every
`u ∈ W^{1+α,q}(ℝ^d)`, solution `u^ε ∈ u + H¹₀(U)` (weak gradient `gε`) of (7.40) and weak gradient
`Dw` of the two-scale expansion `w^ε` (6.19) in `U`,
`‖M_ρ(1_U |∇(u^ε - w^ε)|²)‖^{1/2}_{L̲^{p/2}(U)} ≤ C Y_ε ‖u‖_{W^{1+α,q}(ℝ^d)}`
with `Y_ε = ε^α (1 + X_{ε,p'}(U + B_2)) + Z_ε` (`lpDirichletTwoScaleY`).

Differences with the print: `p ∈ (2, ∞)` (the print: `[2, ∞)`; the proof applies Theorem 7.7,
which fails at `p = 2`, see `theorem_7_7_maximal_statement`; the truth of (7.41) at `p = 2` is not
decided here); the scale is a general `ρ ≥ ε` (the book's `ε X(·/ε)`, `X ≥ 1`) with the hypotheses
of `theorem_7_7_global_statement`; `Y_ε` is the explicit function of the correctors given by the
proof, its bound (7.39) is `theorem_7_16_random_statement`; the domain is a bounded Lipschitz domain
(the `C^{1,γ}` regularity enters through the boundary estimate only, which is a hypothesis here),
and `γ` here is the exponent of Lemma 6.14, not the regularity of `∂U`; `α ≤ 1`; `aBar` is a hypothesis, as in `theorem_6_11_statement`; the
norm on the left is the normalized one of Theorem 7.7; every solution `u^ε` is covered. -/
def theorem_7_16_statement : Prop :=
  ∀ (d : ℕ) (Λ CL α γ p : ℝ) (q : ℝ≥0∞), 2 ≤ d → 1 ≤ Λ → 0 < CL → 0 < α → α ≤ 1 → 2 < p →
    ENNReal.ofReal p < q → 0 ≤ γ → γ ≤ 1 / q.toReal → γ < α →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (D : CorrectorData a aBar) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
    ∀ ρ : Vec d → ℝ, (∀ x, ε ≤ ρ x) → (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) →
    LipschitzEstimateAbove (fun x => a (ε⁻¹ • x)) ρ CL →
    BoundaryLipschitzEstimateAbove (fun x => a (ε⁻¹ • x)) U ρ CL →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ q u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ q (fun x => Du x k) (D2u k)) →
    ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d),
    H01 U (fun x => uε x - u x) (fun x => gε x - Du x) →
    HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - aBar.mulVec (Du x))
      (fun _ => 0) →
    ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
      normalizedLqNorm U (p / 2)
          (coarsenedMaximalFunction ρ (indicatorSqNorm U fun x => gε x - Dw x)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal C * lpDirichletTwoScaleY U ε p q α γ D.φ D.Dφ D.S *
          sobolevOnePlusNorm α q u Du D2u

/-! ## The stochastic link and the printed forms -/

/-- **The stochastic input of Section 7.3**: (6.25) on a bounded set `V` and (6.47) on a bounded
Lipschitz domain `U`, for one choice of correctors. For `d ≥ 2` and `Λ ≥ 1` there is `δ(d, Λ) > 0`
such that for `s ∈ (0, 2)`, `p ∈ (2, ∞]`, a bounded Lipschitz domain `U` and a bounded set `V` there
is `C(s, p, U, V, d, Λ)` with, for every law satisfying (0.10)-(0.11), random variables
`X_ε ≤ O_s(C |log ε|^{1/2})` (`d = 2`), `X_ε ≤ O_{2+δ}(C)` (`d > 2`) and `Y_ε ≤ O_{2+δ}(C)`, and
almost surely correctors and flux correctors `D` with `X_{ε,p}(V)` and `X¹_ε(U)` at most `X_ε` and
`X²_ε(U)` at most `Y_ε`, for every `ε ∈ (0, 1/2]`.

Not a statement of the book: Section 7.3 uses (6.25) (p. 295, "as explained in Remark 6.5") and
(7.52) ("as in the proof of Lemma 6.13") at the exponent `qp/(q-p)` (here `p = lpTwoScaleExponent`),
on a neighbourhood of `U` and on the layer of `U`, for the same correctors, while
`section_6_3_stochastic_input_statement` gives one choice of correctors per set. The proof is that of
the Section 6.3 input (the correctors of Lemma 6.1, stationarity, (6.25)-(6.26)); (6.25) needs no
regularity of `V`. It also bounds the flux layer norm (the Neumann input of Section 6.3), so that
`section_6_3_stochastic_input_statement` is the case `V = U`. -/
def section_7_3_stochastic_input_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧
  ∀ (s : ℝ) (p : ℝ≥0∞), 0 < s → s < 2 → 2 < p →
  ∀ U V : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U → Bornology.IsBounded V →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X Y : ℝ → CoefficientField d Λ → ℝ,
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (X ε) (twoScaleIntegrabilityExponent d s δ) (C * correctorSizeFactor d ε) ∧
      OsBound P (Y ε) (2 + δ) C) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      twoScaleXOn V ε p D.φ D.S ≤ ENNReal.ofReal (X ε a) ∧
      boundaryLayerCorrectorX U ε p D.φ ≤ ENNReal.ofReal (X ε a) ∧
      boundaryLayerFluxX U ε p D.S ≤ ENNReal.ofReal (X ε a) ∧
      boundaryLayerCorrectorGradX U ε p D.Dφ ≤ ENNReal.ofReal (Y ε a)

/-- **Proposition 7.17** as printed, (7.42)-(7.44): for `d ≥ 2` and `Λ ≥ 1` there is
`δ(d, Λ) > 0` such that for `s ∈ (0, 2)`, `α ∈ (0, 1]`, `p ∈ (2, ∞)` and `q ∈ (p, ∞]` there is
`C(s, α, p, q, d, Λ)` with, for every law satisfying (0.10)-(0.11), random variables `Z_ε`
satisfying (7.42) and almost surely correctors and flux correctors `D` such that for every
`ε ∈ (0, 1/2]` and `u ∈ W^{1+α,q}(ℝ^d)` there is `F ∈ L²_loc(ℝ^d; ℝ^d)` with
`∇·(a^ε ∇w^ε - aBar ∇u) = ∇·F` (7.43) (for every weak gradient of `w^ε`), `aBar` the homogenized
matrix, and `‖ζ_ε ∗ |F|²‖^{1/2}_{L^{p/2}(B_2)} ≤ ε^α Z_ε ‖u‖_{W^{1+α,q}(ℝ^d)}` (7.44).

Differences with the print: `α ≤ 1`; one choice of correctors for all `ε` (as in Section 6.3);
the norm is unnormalized; `B_2` is the ball of the supremum norm of `Vec d`, a larger set than the
Euclidean ball (as in `theorem_7_7_statement`); `w^ε` has a weak gradient (the print takes
`w^ε ∈ H¹_loc` for granted). No `1 + Z` correction is needed here: `Z_ε` is existential, and a
constant is `O_s(C |log ε|^{1/2})` and `O_{2+δ}(C)` for `C` large, so `C ε^α (1 + X)` is of the
printed form. -/
def proposition_7_17_random_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧
  ∀ (s α p : ℝ) (q : ℝ≥0∞), 0 < s → s < 2 → 0 < α → α ≤ 1 → 2 < p → ENNReal.ofReal p < q →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ Z : ℝ → CoefficientField d Λ → ℝ,
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (Z ε) (twoScaleIntegrabilityExponent d s δ) (C * correctorSizeFactor d ε)) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ q u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ q (fun x => Du x k) (D2u k)) →
    ∃ F : Vec d → Vec d,
      (∀ R : ℝ, 0 < R → ∀ i, MemLp (fun x => F x i) 2 (volume.restrict (ball (0 : Vec d) R))) ∧
      (∃ Dw : Vec d → Vec d, HasWeakGradient Set.univ (twoScaleExpansion ε u Du D.φ) Dw) ∧
      (∀ Dw : Vec d → Vec d, HasWeakGradient Set.univ (twoScaleExpansion ε u Du D.φ) Dw →
        HasWeakDivergence Set.univ
          (fun x => (a (ε⁻¹ • x)).mulVec (Dw x) - (homogenizedMatrix P).mulVec (Du x) - F x)
          (fun _ => 0)) ∧
      eLpNorm (mollifierConv ε fun x => euclideanSq (F x)) (ENNReal.ofReal (p / 2))
          (volume.restrict (ball (0 : Vec d) 2)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (ε ^ α * Z ε a) * sobolevOnePlusNorm α q u Du D2u

/-- **Lemma 7.18** as printed, (7.46)-(7.48): for `d ≥ 2` and `Λ ≥ 1` there is `δ(d, Λ) > 0` such
that for `s ∈ (0, 2)`, `p ∈ (2, ∞)`, `q ∈ (p, ∞)`, `α ∈ (0, 1]`,
`β ∈ (0, 1/p] ∩ (0, 1/p + α - 1/q)` and a bounded Lipschitz domain `U` there is
`C(s, p, q, α, β, U, d, Λ)` with, for every law satisfying (0.10)-(0.11), random variables `Z_ε`
satisfying (7.47) and almost surely correctors `D` such that for every `ε ∈ (0, 1/2]`,
`u ∈ W^{1+α,q}(ℝ^d)` and weak gradient `DT` of `T_ε` in `U`,
`‖ζ_ε ∗ 1_U |DT|²‖^{1/2}_{L^{p/2}(U)} ≤ Z_ε ‖u‖_{W^{1+α,q}(ℝ^d)}`.

Differences with the print: the left side is that of `lemma_7_18_statement` (`1_U`, at most the print's);
`α ≤ 1` (the print: `α ∈ (0, ∞)`); the domain, unnamed in the print (that of Theorem 7.16), is a
bounded Lipschitz domain. In the case `d = 2`, `α ≤ 1/q` the proof gives `R(ε)^β = ε^β |log ε|^{β/2}`
for the `β` it is run with; (7.47) follows by running it with some `β' ∈ (β, 1/p + α - 1/q)`. -/
def lemma_7_18_random_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧
  ∀ (s p q α β : ℝ), 0 < s → s < 2 → 2 < p → p < q → 0 < α → α ≤ 1 → 0 < β → β ≤ 1 / p →
    β < 1 / p + α - 1 / q →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ Z : ℝ → CoefficientField d Λ → ℝ,
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (Z ε) (twoScaleIntegrabilityExponent d s δ)
        (C * lpBoundaryLayerRate d p q α β ε)) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ (ENNReal.ofReal q) u Du →
    (α = 1 → ∀ k : Fin d, IsW1p Set.univ (ENNReal.ofReal q) (fun x => Du x k) (D2u k)) →
    ∀ DT : Vec d → Vec d, HasWeakGradient U (boundaryLayerTest U ε u Du D.φ) DT →
      eLpNorm (mollifierConv ε (indicatorSqNorm U DT)) (ENNReal.ofReal (p / 2))
          (volume.restrict U) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Z ε a) * sobolevOnePlusNorm α (ENNReal.ofReal q) u Du D2u

/-- **Theorem 7.16** as printed, (7.39)-(7.41): for `d ≥ 2` and `Λ > 1` there is `δ(d, Λ) > 0`
such that for `s ∈ (0, 2)`, `γ ∈ (0, 1]` and a bounded `C^{1,γ}` domain `U` there are the constants
`CX`, `CL` of the scale of Theorem 7.7 (exponent `s d / 2`), and for `α ∈ (0, 1]`, `p ∈ (2, ∞)`,
`q ∈ (p, ∞]` a constant `C(s, α, p, q, U, d, Λ)` with, for every law satisfying (0.10)-(0.11),
random variables `Y_ε` satisfying (7.39) such that for every scale `X_ε` of Theorem 7.7 and almost
every `a` there are correctors with, for every `ε ∈ (0, 1/2]` at which the interior and boundary
estimates above the scale `ε X_ε(·/ε)` hold: for every `u ∈ W^{1+α,q}(ℝ^d)`,
solution `u^ε ∈ u + H¹₀(U)` of (7.40) with `aBar` the homogenized matrix, and weak gradient `Dw`
of `w^ε` in `U`,
`‖M_{ε X_ε(·/ε)}(1_U |∇(u^ε - w^ε)|²)‖^{1/2}_{L̲^{p/2}(U)} ≤ Y_ε ‖u‖_{W^{1+α,q}(ℝ^d)}`.

Differences with the print: `p ∈ (2, ∞)` (see `theorem_7_16_statement`); the scale is that of
`theorem_7_7_statement` (`IsBoundaryLipschitzScale`, interior and boundary, per `ε`); `Y_ε` does
not depend on the scale; the case `d = 2`, `α = 1/p` is in the first line of (7.39) (the term
`ε^α X_{ε,p'}` of the proof is of order `ε^{1/p} |log ε|^{1/2}` there, larger than
`ε^{1/p} |log ε|^{1/(2p)}`), the source's brackets being lost; `α ≤ 1`; `1 < Λ` as in
Theorem 7.7; the norm on the left is the normalized one; one choice of correctors for every `ε` (as
in Section 6.3), the estimates of the scale being hypotheses at each `ε` (their almost sure validity
is part of `IsBoundaryLipschitzScale`). -/
def theorem_7_16_random_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∃ δ : ℝ, 0 < δ ∧
  ∀ (s : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 0 < s → s < 2 → 0 < γ → γ ≤ 1 →
    IsCkAlphaDomain 1 γ U → Bornology.IsBounded U →
  ∃ CX CL : ℝ, 0 < CX ∧ 0 < CL ∧
    (∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : ℝ → CoefficientField d Λ → Vec d → ℝ,
        IsBoundaryLipschitzScale P U (s * d / 2) CX CL X) ∧
    ∀ (α p : ℝ) (q : ℝ≥0∞), 0 < α → α ≤ 1 → 2 < p → ENNReal.ofReal p < q →
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ Y : ℝ → CoefficientField d Λ → ℝ,
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        OsBound P (Y ε) (twoScaleIntegrabilityExponent d s δ)
          (C * lpDirichletTwoScaleRate d p α ε)) ∧
      ∀ X : ℝ → CoefficientField d Λ → Vec d → ℝ,
        IsBoundaryLipschitzScale P U (s * d / 2) CX CL X →
      ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      LipschitzEstimateAbove (fun x => a.field (ε⁻¹ • x)) (fun x => ε * X ε a (ε⁻¹ • x)) CL →
      BoundaryLipschitzEstimateAbove (fun x => a.field (ε⁻¹ • x)) U
        (fun x => ε * X ε a (ε⁻¹ • x)) CL →
      ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
      IsW1p Set.univ q u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ q (fun x => Du x k) (D2u k)) →
      ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d),
      H01 U (fun x => uε x - u x) (fun x => gε x - Du x) →
      HasWeakDivergence U
        (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - (homogenizedMatrix P).mulVec (Du x))
        (fun _ => 0) →
      ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
        normalizedLqNorm U (p / 2)
            (coarsenedMaximalFunction (fun x => ε * X ε a (ε⁻¹ • x))
              (indicatorSqNorm U fun x => gε x - Dw x)) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (Y ε a) * sobolevOnePlusNorm α q u Du D2u

/-- The random form of Theorem 7.16 including `Λ = 1`, with the same scale and rate. -/
def theorem_7_16_random_statement_of_one_le : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧
  ∀ (s : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 0 < s → s < 2 → 0 < γ → γ ≤ 1 →
    IsCkAlphaDomain 1 γ U → Bornology.IsBounded U →
  ∃ CX CL : ℝ, 0 < CX ∧ 0 < CL ∧
    (∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : ℝ → CoefficientField d Λ → Vec d → ℝ,
        IsBoundaryLipschitzScale P U (s * d / 2) CX CL X) ∧
    ∀ (α p : ℝ) (q : ℝ≥0∞), 0 < α → α ≤ 1 → 2 < p → ENNReal.ofReal p < q →
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ Y : ℝ → CoefficientField d Λ → ℝ,
      (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        OsBound P (Y ε) (twoScaleIntegrabilityExponent d s δ)
          (C * lpDirichletTwoScaleRate d p α ε)) ∧
      ∀ X : ℝ → CoefficientField d Λ → Vec d → ℝ,
        IsBoundaryLipschitzScale P U (s * d / 2) CX CL X →
      ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      LipschitzEstimateAbove (fun x => a.field (ε⁻¹ • x)) (fun x => ε * X ε a (ε⁻¹ • x)) CL →
      BoundaryLipschitzEstimateAbove (fun x => a.field (ε⁻¹ • x)) U
        (fun x => ε * X ε a (ε⁻¹ • x)) CL →
      ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
      IsW1p Set.univ q u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ q (fun x => Du x k) (D2u k)) →
      ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d),
      H01 U (fun x => uε x - u x) (fun x => gε x - Du x) →
      HasWeakDivergence U
        (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - (homogenizedMatrix P).mulVec (Du x))
        (fun _ => 0) →
      ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
        normalizedLqNorm U (p / 2)
            (coarsenedMaximalFunction (fun x => ε * X ε a (ε⁻¹ • x))
              (indicatorSqNorm U fun x => gε x - Dw x)) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (Y ε a) * sobolevOnePlusNorm α q u Du D2u

end QSH

