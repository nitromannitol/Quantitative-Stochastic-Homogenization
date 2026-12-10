import QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QuantitativeStochasticHomogenization.AppB.DefinitionB1
import QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17
import QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17Ext
import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# Section 6.3: statements of Theorems 6.11, 6.15 and Lemmas 6.13, 6.14

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.3 (Two-Scale Expansions for the Dirichlet Problem).

As in Section 6.2 (`Ch06/Sec02/Statements.lean`), the main statements are deterministic: a
coefficient field `a`, a symmetric elliptic matrix `aBar`, correctors and flux correctors given
as data (`CorrectorData a aBar`), and a function `u ∈ W^{1+α,p}(ℝ^d)`. The book's random
variables `X_ε` (Theorem 6.11, Theorem 6.15) and `Z_ε` (Lemma 6.13) are explicit functions of
the corrector data (`dirichletTwoScaleX`, `neumannTwoScaleX`, `boundaryLayerZ`); their
stochastic integrability is the separate statement `section_6_3_stochastic_input_statement`
((6.25) on `U` and (6.47)), and the printed forms with the bounds (6.37) and (6.44) are
`theorem_6_11_random_statement`, `lemma_6_13_random_statement` and
`theorem_6_15_random_statement`.

Defined here:

* `innerParallelSet U r = U_r = {x ∈ U : dist(x, ∂U) > r}` of (0.19), the open boundary layer
  `boundaryLayer U r = {x ∈ U : dist(x, ∂U) < r}`, the width `R(ε)` of (6.42)
  (`boundaryLayerWidth`), the cutoff `1_{ℝ^d \ U_{2R}} ∗ ζ_R` and the test function `T_ε` of
  (6.41) (`boundaryLayerCutoff`, `boundaryLayerTest`);
* `twoScaleXOn V`: the random variable `X_{ε,p}` of (6.23) with the ball `B₁` replaced by `V`
  (`twoScaleXOn (originBall d 1) = twoScaleX`, `twoScaleXOn_originBall`);
* the random variables `X¹_ε`, `X²_ε` of (6.46) (`boundaryLayerCorrectorX`,
  `boundaryLayerCorrectorGradX`), the flux analogue of `X¹_ε` (`boundaryLayerFluxX`), the bound
  of the proof of Lemma 6.13 (`boundaryLayerBound`, `boundaryLayerZ`), and the random variables
  of Theorems 6.11 and 6.15 (`dirichletTwoScaleX`, `neumannTwoScaleX`);
* the rates of (6.37) and (6.44) (`dirichletTwoScaleRate`, `boundaryLayerRate`);
* the statements, as `Prop`s.

Distances are those of the supremum norm of `Vec d`, as in the library's boundary layer results
(`exists_volume_boundaryLayer_le`, `exists_boundaryCutoff`); they are within a factor `√d` of
the Euclidean ones. Differences with the printed statements are listed in the docstrings.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Boundary layers and the test function `T_ε` of (6.41) -/

/-- `U_r = {x ∈ U : dist(x, ∂U) > r}` of (0.19); for an open `U` the distance of `x ∈ U` to `∂U`
is its distance to `Uᶜ`. -/
def innerParallelSet (U : Set (Vec d)) (r : ℝ) : Set (Vec d) :=
  {x | x ∈ U ∧ r < Metric.infDist x Uᶜ}

/-- The open boundary layer `{x ∈ U : dist(x, ∂U) < r}`; the print's `U \ U_r` is the same set
together with the level set `{dist(x, ∂U) = r}`. -/
def boundaryLayer (U : Set (Vec d)) (r : ℝ) : Set (Vec d) :=
  {x | x ∈ U ∧ Metric.infDist x Uᶜ < r}

/-- **The width `R(ε)` of the boundary layer**, (6.42): `ε |log ε|^{1/2}` if `d = 2` and `ε` if
`d > 2`. -/
def boundaryLayerWidth (d : ℕ) (ε : ℝ) : ℝ :=
  if d = 2 then ε * Real.sqrt |Real.log ε| else ε

/-- The cutoff `1_{ℝ^d \ U_{2R}} ∗ ζ_R` of (6.41): equal to `1` where `dist(x, Uᶜ) < R` and to `0`
where `dist(x, Uᶜ) ≥ 3R`. -/
def boundaryLayerCutoff (U : Set (Vec d)) (R : ℝ) : Vec d → ℝ :=
  mollifierConv R ((innerParallelSet U (2 * R))ᶜ.indicator fun _ => 1)

/-- **The test function `T_ε`** of (6.41):
`T_ε = (1_{ℝ^d \ U_{2R(ε)}} ∗ ζ_{R(ε)}) ε ∑_k φ^ε_{e_k} (ζ_ε ∗ ∂_k u)`, that is the cutoff times
`w^ε - u` (the two-scale expansion (6.19) minus `u`). -/
def boundaryLayerTest (U : Set (Vec d)) (ε : ℝ) (u : Vec d → ℝ) (Du : Vec d → Vec d)
    (φ : Vec d → Vec d → ℝ) (x : Vec d) : ℝ :=
  boundaryLayerCutoff U (boundaryLayerWidth d ε) x * (twoScaleExpansion ε u Du φ x - u x)

/-! ## The random variables, as functions of the corrector data -/

/-- **The random variable `X_{ε,p}` of (6.23) on a set `V`**:
`sup_{e ∈ ∂B₁} (ε^d ∑_{z ∈ εℤ^d ∩ (V + ε □₀)} (‖S^ε_e‖_{L̲²(z + 2ε □₀)}
  + ‖φ^ε_e‖_{L̲²(z + 2ε □₀)})^{2p/(p-2)})^{(p-2)/(2p)}`; for `V = B₁` this is `twoScaleX`. -/
def twoScaleXOn (V : Set (Vec d)) (ε : ℝ) (p : ℝ≥0∞) (φ : Vec d → Vec d → ℝ)
    (S : Vec d → Vec d → Mat d) : ℝ≥0∞ :=
  ⨆ e : {e : Vec d // euclideanNorm e = 1},
    latticeLqNorm ε (cubeThickening V ε) (dualExponent p) fun z =>
      cubeMeanL2Matrix ε (rescaledFluxCorrector ε (S e.1)) z +
        cubeMeanL2 ε (rescaledCorrector ε (φ e.1)) z

/-- On the unit ball, `twoScaleXOn` is the random variable `X_{ε,p}` of (6.23). -/
theorem twoScaleXOn_originBall (ε : ℝ) (p : ℝ≥0∞) (φ : Vec d → Vec d → ℝ)
    (S : Vec d → Vec d → Mat d) : twoScaleXOn (originBall d 1) ε p φ S = twoScaleX ε p φ S :=
  rfl

/-- The lattice norm of the layer, normalized by its width:
`(ε^d / R(ε) ∑_{z ∈ εℤ^d ∩ (L + ε □₀)} A(z)^{2p/(p-2)})^{(p-2)/(2p)}`, with `L` the open boundary
layer of width `3R(ε)` (the sums of (6.46)). -/
def boundaryLayerLatticeNorm (U : Set (Vec d)) (ε : ℝ) (p : ℝ≥0∞) (A : Vec d → ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (boundaryLayerWidth d ε ^ (-(1 / dualExponent p))) *
    latticeLqNorm ε (cubeThickening (boundaryLayer U (3 * boundaryLayerWidth d ε)) ε)
      (dualExponent p) A

/-- **`X¹_ε` of (6.46)**: the layer norms of `‖φ^ε_{e_k}‖_{L̲²(z + 2ε □₀)}`, summed over `k`. -/
def boundaryLayerCorrectorX (U : Set (Vec d)) (ε : ℝ) (p : ℝ≥0∞) (φ : Vec d → Vec d → ℝ) :
    ℝ≥0∞ :=
  ∑ k : Fin d, boundaryLayerLatticeNorm U ε p (cubeMeanL2 ε (rescaledCorrector ε (φ (unitVector k))))

/-- **`X²_ε` of (6.46)**: the layer norms of `‖(∇φ_{e_k})(·/ε)‖_{L̲²(z + 2ε □₀)}`, summed over `k`. -/
def boundaryLayerCorrectorGradX (U : Set (Vec d)) (ε : ℝ) (p : ℝ≥0∞)
    (Dφ : Vec d → Vec d → Vec d) : ℝ≥0∞ :=
  ∑ k : Fin d, boundaryLayerLatticeNorm U ε p
    (cubeMeanL2 ε fun x => euclideanNorm (Dφ (unitVector k) (ε⁻¹ • x)))

/-- The flux analogue of `X¹_ε`: the layer norms of `‖S^ε_{e_k}‖_{L̲²(z + 2ε □₀)}` (sum of the
entries' norms), summed over `k`; it enters the boundary layer of the Neumann problem. -/
def boundaryLayerFluxX (U : Set (Vec d)) (ε : ℝ) (p : ℝ≥0∞) (S : Vec d → Vec d → Mat d) :
    ℝ≥0∞ :=
  ∑ k : Fin d, boundaryLayerLatticeNorm U ε p
    (cubeMeanL2Matrix ε (rescaledFluxCorrector ε (S (unitVector k))))

/-- The bound of the proof of Lemma 6.13, for layer quantities `A` (potential) and `B` (gradient):
`R^{1/2} (ε^α R^{-1/p} A + R^{γ - 1/p} (ε / R · A + B))`, `R = R(ε)`, with `1/p = 0` for
`p = ∞`; `γ` is the exponent of Lemma 6.14 used for `‖∇u‖_{L^p}` on the layer. -/
def boundaryLayerBound (d : ℕ) (ε : ℝ) (p : ℝ≥0∞) (α γ : ℝ) (A B : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (boundaryLayerWidth d ε ^ (1 / 2 : ℝ) * ε ^ α *
      boundaryLayerWidth d ε ^ (-(1 / p.toReal))) * A +
    ENNReal.ofReal (boundaryLayerWidth d ε ^ ((1 / 2 : ℝ) + γ - 1 / p.toReal)) *
      (ENNReal.ofReal (ε / boundaryLayerWidth d ε) * A + B)

/-- **The random variable `Z_ε` of Lemma 6.13**, as given by its proof: `boundaryLayerBound` of
`X¹_ε` and `X²_ε`. -/
def boundaryLayerZ (U : Set (Vec d)) (ε : ℝ) (p : ℝ≥0∞) (α γ : ℝ) (φ : Vec d → Vec d → ℝ)
    (Dφ : Vec d → Vec d → Vec d) : ℝ≥0∞ :=
  boundaryLayerBound d ε p α γ (boundaryLayerCorrectorX U ε p φ)
    (boundaryLayerCorrectorGradX U ε p Dφ)

/-- **The random variable `X_ε` of Theorem 6.11** (up to the constant `C`), as given by its proof:
`ε^α (1 + X_{ε,p}(U)) + Z_ε`, the two-scale error of Theorem 6.4 (with the factor `1 + X_{ε,p}`
of the erratum to (6.24)) and the boundary layer of Lemma 6.13. -/
def dirichletTwoScaleX (U : Set (Vec d)) (ε : ℝ) (p : ℝ≥0∞) (α γ : ℝ)
    (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d) (S : Vec d → Vec d → Mat d) : ℝ≥0∞ :=
  ENNReal.ofReal (ε ^ α) * (1 + twoScaleXOn U ε p φ S) + boundaryLayerZ U ε p α γ φ Dφ

/-- **The random variable `X_ε` of Theorem 6.15** (up to the constant `C`): `ε^α (1 + X_{ε,p}(U))`
plus the boundary layer of the flux, `boundaryLayerBound` of the flux layer norm and of
`1 + X²_ε` (the row divergences of `S_e` are `a(e + ∇φ_e) - aBar e`, (6.6)). -/
def neumannTwoScaleX (U : Set (Vec d)) (ε : ℝ) (p : ℝ≥0∞) (α γ : ℝ)
    (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d) (S : Vec d → Vec d → Mat d) : ℝ≥0∞ :=
  ENNReal.ofReal (ε ^ α) * (1 + twoScaleXOn U ε p φ S) +
    boundaryLayerBound d ε p α γ (boundaryLayerFluxX U ε p S)
      (1 + boundaryLayerCorrectorGradX U ε p Dφ)

/-! ## Rates and exponents of (6.37), (6.44), (6.47) -/

/-- The stochastic integrability exponent: `s` if `d = 2`, `2 + δ` if `d > 2`. -/
def twoScaleIntegrabilityExponent (d : ℕ) (s δ : ℝ) : ℝ :=
  if d = 2 then s else 2 + δ

/-- The size of `X_{ε,p}` (6.25) and of `X¹_ε` (6.47): `|log ε|^{1/2}` if `d = 2`, `1` if
`d > 2`. -/
def correctorSizeFactor (d : ℕ) (ε : ℝ) : ℝ :=
  if d = 2 then Real.sqrt |Real.log ε| else 1

/-- **The rate of (6.37)**: `ε^α |log ε|^{1/2}` if `d = 2` and `α ≤ 1/2`,
`ε^{1/2} |log ε|^{1/4}` if `d = 2` and `α > 1/2`, `ε^{α ∧ 1/2}` if `d > 2`. -/
def dirichletTwoScaleRate (d : ℕ) (α ε : ℝ) : ℝ :=
  if d = 2 then
    (if α ≤ 1 / 2 then ε ^ α * Real.sqrt |Real.log ε|
      else Real.sqrt ε * |Real.log ε| ^ (1 / 4 : ℝ))
  else ε ^ (min α (1 / 2))

/-- **The rate of (6.44)**: `ε^{1/2} |log ε|^{1/4}` if `d = 2` and `α > 1/p`, `ε^β` otherwise. -/
def boundaryLayerRate (d : ℕ) (p : ℝ≥0∞) (α β ε : ℝ) : ℝ :=
  if d = 2 ∧ 1 / p.toReal < α then Real.sqrt ε * |Real.log ε| ^ (1 / 4 : ℝ) else ε ^ β

/-! ## Elementary facts -/

/-- The boundary layer of an open set is open. -/
theorem isOpen_boundaryLayer {U : Set (Vec d)} (hU : IsOpen U) (r : ℝ) :
    IsOpen (boundaryLayer U r) := by
  have h : boundaryLayer U r = U ∩ {x | Metric.infDist x Uᶜ < r} := rfl
  rw [h]
  exact hU.inter (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const)

/-- The width `R(ε)` of (6.42) is positive for `ε ∈ (0, 1/2]`. -/
theorem boundaryLayerWidth_pos {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    0 < boundaryLayerWidth d ε := by
  unfold boundaryLayerWidth
  split_ifs
  · exact mul_pos hε (Real.sqrt_pos.2 (abs_pos.2
      (Real.log_ne_zero_of_pos_of_ne_one hε (by linarith : ε < 1).ne)))
  · exact hε

/-! ## The deterministic statements -/

/-- **Lemma 6.14** (6.50). For a bounded Lipschitz domain `U`, `α ∈ (0, 1]`, `p ∈ (1, ∞]`,
`q ∈ [1, p]` and `β ∈ (0, 1/q] ∩ (0, 1/q - 1/p + α)` there is `C(α, β, p, q, U, d)` such that for
every `f ∈ W^{α,p}(ℝ^d)` (with weak gradient `Df` if `α = 1`) and `r ∈ (0, 1]`,
`‖f‖_{L^q(∂U + B_r)} ≤ C r^β (‖f‖_{L^p(ℝ^d)} + [f]_{W^{α,p}(ℝ^d)})`.

Differences with the print: `α ≤ 1` (the print: `α ∈ (0, ∞)`; for `α ≥ 1` the admissible `β` are
those of `α = 1`, and the library's seminorm `sobolevSeminorm` is for `α ∈ [0, 1]`);
`∂U + B_r` is the thickening of `∂U` for the supremum norm (a larger set than the Euclidean one,
within a factor `√d` of it); `1/p = 0` and `1/q = 0` for an infinite exponent. -/
def lemma_6_14_statement : Prop :=
  ∀ (d : ℕ) (U : Set (Vec d)), IsLipschitzDomain U → Bornology.IsBounded U →
  ∀ (α β : ℝ) (p q : ℝ≥0∞), 0 < α → α ≤ 1 → 1 < p → 1 ≤ q → q ≤ p → 0 < β →
    β ≤ 1 / q.toReal → β < 1 / q.toReal - 1 / p.toReal + α →
  ∃ C : ℝ, 0 < C ∧ ∀ (f : Vec d → ℝ) (Df : Vec d → Vec d), MemLp f p volume →
    (α = 1 → HasWeakGradient Set.univ f Df) → ∀ r : ℝ, 0 < r → r ≤ 1 →
      eLpNorm f q (volume.restrict (Metric.thickening r (frontier U))) ≤
        ENNReal.ofReal (C * r ^ β) * (eLpNorm f p volume + sobolevSeminorm α p Set.univ f Df)

/-- **Lemma 6.13** (6.45), deterministic form. For `d ≥ 2`, `p ∈ (2, ∞]`, `α ∈ (0, 1]`, an exponent
`γ ∈ [0, 1/p]` with `γ < α` (the exponent of Lemma 6.14 for `q = p`) and a bounded Lipschitz
domain `U` there is `C(p, α, γ, U, d)` such that for correctors `D` (as in `CorrectorData`),
`ε ∈ (0, 1/2]` and `u ∈ W^{1+α,p}(ℝ^d)`, the test function `T_ε` of (6.41) has a weak gradient,
and every weak gradient `DT` of `T_ε` in `U` satisfies
`R(ε)⁻¹ ‖T_ε‖_{L²(U)} + ‖DT‖_{L²(U)} ≤ C Z_ε ‖u‖_{W^{1+α,p}(ℝ^d)}`,
with `Z_ε = R^{1/2} (ε^α R^{-1/p} X¹_ε + R^{γ-1/p} (ε/R X¹_ε + X²_ε))` (`boundaryLayerZ`).

Differences with the print: `Z_ε` is the explicit function of the correctors given by the proof
(Step 1), and its bound (6.44) is `lemma_6_13_random_statement` (from (6.47),
`section_6_3_stochastic_input_statement`); `α ≤ 1` (the print: `α ∈ (0, ∞)`; for `α > 1` the norm
`W^{1+α,p}` is not in the library and (6.44) is the same as for `α = 1`); `p = ∞` is allowed
(Theorem 6.11 includes it); `X¹_ε`, `X²_ε` are summed over the open layer
`{x ∈ U : dist(x, ∂U) < 3R(ε)}` (the print: `U \ U_{3R(ε)}`; `∇T_ε` vanishes off the open
layer), with the normalized `L̲²` cube norms as in (6.23), and the sum over `k` is outside the
power (equivalent up to `C(d)`); `T_ε` uses `ζ_ε ∗ ∂_k u = ∂_k (ζ_ε ∗ u)`. -/
def lemma_6_13_statement : Prop :=
  ∀ (d : ℕ) (p : ℝ≥0∞) (α γ : ℝ), 2 ≤ d → 2 < p → 0 < α → α ≤ 1 → 0 ≤ γ →
    γ ≤ 1 / p.toReal → γ < α →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ (Λ : ℝ) (a : CoefficientField d Λ) (aBar : Mat d) (D : CorrectorData a aBar)
    (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ p u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
    (∃ DT : Vec d → Vec d, HasWeakGradient Set.univ (boundaryLayerTest U ε u Du D.φ) DT) ∧
    ∀ DT : Vec d → Vec d, HasWeakGradient U (boundaryLayerTest U ε u Du D.φ) DT →
      ENNReal.ofReal ((boundaryLayerWidth d ε)⁻¹) *
          eLpNorm (boundaryLayerTest U ε u Du D.φ) 2 (volume.restrict U) +
        eLpNorm (fun x => euclideanNorm (DT x)) 2 (volume.restrict U) ≤
      ENNReal.ofReal C * boundaryLayerZ U ε p α γ D.φ D.Dφ * sobolevOnePlusNorm α p u Du D2u

/-- **Theorem 6.11** (6.39), deterministic form. For `d ≥ 2`, `α ∈ (0, 1]`, `p ∈ (2, ∞]`, an
exponent `γ ∈ [0, 1/p]` with `γ < α` and a bounded Lipschitz domain `U` there is
`C(α, p, γ, U, d, Λ)` such that for every coefficient field `a`, symmetric `aBar` of ellipticity
`[1, Λ]`, correctors and flux correctors `D` (as in `CorrectorData`), `ε ∈ (0, 1/2]`,
`u ∈ W^{1+α,p}(ℝ^d)`, solution `u^ε ∈ u + H¹₀(U)` (weak gradient `gε`) of
`-∇·(a(·/ε)∇u^ε) = -∇·(aBar ∇u)` in `U` (6.38), and weak gradient `Dw` of the two-scale expansion
`w^ε` (6.19) in `U`,
`‖u^ε - w^ε‖_{H¹(U)} ≤ C (ε^α (1 + X_{ε,p}(U)) + Z_ε) ‖u‖_{W^{1+α,p}(ℝ^d)}`
(`dirichletTwoScaleX`), with the norm `‖·‖_{L²(U)} + ∑_i ‖∂_i ·‖_{L²(U)}` (`w1pNorm U 2`).

Differences with the print: the random variable is the explicit function of the correctors given
by the proof, its bound (6.37) is `theorem_6_11_random_statement`; the factor `1 + X_{ε,p}` is the
erratum to (6.24); `X_{ε,p}` is taken on `U` (`twoScaleXOn U`): the print's (6.56) bounds the
pairing with `z^ε ∈ H¹₀(U)` by the `H⁻¹(B₁)` norm, which needs `U ⊆ B₁`, while the identity
(6.27) and the bound of `‖F^ε‖_{L²(U)}` (the proof of Theorem 6.4 on `U`) need no such
inclusion; `α ≤ 1` (the print: `α ∈ (0, ∞)`, "without loss of generality `α ≤ 1`"); `aBar` is a
hypothesis (symmetric, ellipticity `[1, Λ]`) as in `theorem_6_4_statement`; every solution `u^ε`
is covered (existence is not part of the statement). -/
def theorem_6_11_statement : Prop :=
  ∀ (d : ℕ) (Λ α γ : ℝ) (p : ℝ≥0∞), 2 ≤ d → 0 < α → α ≤ 1 → 2 < p → 0 ≤ γ →
    γ ≤ 1 / p.toReal → γ < α →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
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
    ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
      w1pNorm U 2 (fun x => uε x - twoScaleExpansion ε u Du D.φ x) (fun x => gε x - Dw x) ≤
        ENNReal.ofReal C * dirichletTwoScaleX U ε p α γ D.φ D.Dφ D.S *
          sobolevOnePlusNorm α p u Du D2u

/-- **(6.52)**, Step 1 of the proof of Theorem 6.11, deterministic form (used again by
Proposition 6.19). With the data of `lemma_6_13_statement`, every solution `v^ε` (weak gradient
`gv`) of the boundary layer problem (6.40), `-∇·(a(·/ε)∇v^ε) = 0` in `U` with `v^ε = w^ε - u` on
`∂U` (that is `v^ε - (w^ε - u) ∈ H¹₀(U)`, for a weak gradient `Dw` of `w^ε` in `U`), satisfies
`‖∇v^ε‖_{L²(U)} ≤ C Z_ε ‖u‖_{W^{1+α,p}(ℝ^d)}`, `C = C(p, α, γ, U, d, Λ)`. -/
def estimate_6_52_statement : Prop :=
  ∀ (d : ℕ) (Λ α γ : ℝ) (p : ℝ≥0∞), 2 ≤ d → 0 < α → α ≤ 1 → 2 < p → 0 ≤ γ →
    γ ≤ 1 / p.toReal → γ < α →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d) (D : CorrectorData a aBar)
    (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ p u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
    ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
    ∀ (vε : Vec d → ℝ) (gv : Vec d → Vec d),
    H01 U (fun x => vε x - (twoScaleExpansion ε u Du D.φ x - u x))
      (fun x => gv x - (Dw x - Du x)) →
    HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gv x)) (fun _ => 0) →
      eLpNorm (fun x => euclideanNorm (gv x)) 2 (volume.restrict U) ≤
        ENNReal.ofReal C * boundaryLayerZ U ε p α γ D.φ D.Dφ * sobolevOnePlusNorm α p u Du D2u

/-- **(6.56)**, Step 2 of the proof of Theorem 6.11, deterministic form (used again by
Theorem 6.17). For `d ≥ 2`, `α ∈ (0, 1]`, `p ∈ (2, ∞]` and a bounded open `U` there is
`C(α, p, U, d, Λ)` such that, with `a`, `aBar`, `D`, `ε`, `u`, `u^ε` as in `theorem_6_11_statement`
and `v^ε` as in `estimate_6_52_statement`, `z^ε = u^ε + v^ε - w^ε ∈ H¹₀(U)` satisfies
`‖∇z^ε‖_{L²(U)} ≤ C ε^α (1 + X_{ε,p}(U)) ‖u‖_{W^{1+α,p}(ℝ^d)}`.

Differences with the print: the factor `1 + X_{ε,p}` (erratum to (6.24)) and `X_{ε,p}` on `U`
instead of the `H⁻¹(B₁)` norm, which needs `U ⊆ B₁` (see `theorem_6_11_statement`). -/
def estimate_6_56_statement : Prop :=
  ∀ (d : ℕ) (Λ α : ℝ) (p : ℝ≥0∞), 2 ≤ d → 0 < α → α ≤ 1 → 2 < p →
  ∀ U : Set (Vec d), IsOpen U → Bornology.IsBounded U →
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
    ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
    ∀ (vε : Vec d → ℝ) (gv : Vec d → Vec d),
    H01 U (fun x => vε x - (twoScaleExpansion ε u Du D.φ x - u x))
      (fun x => gv x - (Dw x - Du x)) →
    HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gv x)) (fun _ => 0) →
      eLpNorm (fun x => euclideanNorm (gε x + gv x - Dw x)) 2 (volume.restrict U) ≤
        ENNReal.ofReal (C * ε ^ α) * (1 + twoScaleXOn U ε p D.φ D.S) *
          sobolevOnePlusNorm α p u Du D2u

/-- **Theorem 6.15** (6.57), deterministic form. For `d ≥ 2`, `α ∈ (0, 1/2]`, `p ∈ (2, ∞]`, an
exponent `γ ∈ [0, 1/p]` with `γ < α` and a bounded Lipschitz domain `U` there is
`C(α, p, γ, U, d, Λ)` such that for `a`, `aBar`, `D`, `ε ∈ (0, 1/2]` and `u ∈ W^{1+α,p}(ℝ^d)` as
in `theorem_6_11_statement`, every solution `u^ε ∈ H¹(U)` (weak gradient `gε`) of the Neumann
problem `-∇·(a(·/ε)∇u^ε) = -∇·(aBar ∇u)` in `U`, `n·a(·/ε)∇u^ε = n·aBar ∇u` on `∂U`, in the weak
form `∫_U ∇ψ·(a(·/ε)∇u^ε - aBar ∇u) = 0` for every `ψ ∈ H¹(U)`, and every weak gradient `Dw` of
`w^ε` in `U` satisfy `‖∇u^ε - Dw‖_{L²(U)} ≤ C X_ε ‖u‖_{W^{1+α,p}(ℝ^d)}` with
`X_ε = ε^α (1 + X_{ε,p}(U)) + R^{1/2} (ε^α R^{-1/p} X^S_ε + R^{γ-1/p} (ε/R X^S_ε + 1 + X²_ε))`
(`neumannTwoScaleX`), `X^S_ε` the layer norm of the flux correctors (`boundaryLayerFluxX`).

Differences with the print: the print gives no proof (Exercise 6.16); the random variable is the
one of the route of the plan (the field `a^ε ∇w^ε - aBar ∇u - F^ε` is the row divergence of the
skew field `M = ε ∑_k (ζ_ε ∗ ∂_k u) S^ε_{e_k}`, cut off near `∂U` with the cutoff of (6.41)), and
its bound (6.37) is `theorem_6_15_random_statement`; `X_{ε,p}` on `U` and the factor
`1 + X_{ε,p}` as in `theorem_6_11_statement`. -/
def theorem_6_15_statement : Prop :=
  ∀ (d : ℕ) (Λ α γ : ℝ) (p : ℝ≥0∞), 2 ≤ d → 0 < α → α ≤ 1 / 2 → 2 < p → 0 ≤ γ →
    γ ≤ 1 / p.toReal → γ < α →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (aBar : Mat d), aBar.transpose = aBar →
    (∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (aBar.mulVec ξ) ∧
      dot ξ (aBar.mulVec ξ) ≤ Λ * euclideanSq ξ) →
    ∀ (D : CorrectorData a aBar) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d), IsW1p Set.univ p u Du →
    ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d), H1 U uε gε →
    (∀ (ψ : Vec d → ℝ) (h : Vec d → Vec d), H1 U ψ h →
      ∫ x in U, dot (h x) ((a (ε⁻¹ • x)).mulVec (gε x) - aBar.mulVec (Du x)) = 0) →
    ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
      eLpNorm (fun x => euclideanNorm (gε x - Dw x)) 2 (volume.restrict U) ≤
        ENNReal.ofReal C * neumannTwoScaleX U ε p α γ D.φ D.Dφ D.S *
          sobolevOnePlusNorm α p u Du fun _ _ => 0

/-! ## The stochastic link and the printed forms -/

/-- **The stochastic input of Section 6.3**: (6.25) on `U` (Remark 6.5) and (6.47). For `d ≥ 2`
and `Λ ≥ 1` there is `δ(d, Λ) > 0` such that for `s ∈ (0, 2)`, `p ∈ (2, ∞]` and a bounded
Lipschitz domain `U` there is `C(s, p, U, d, Λ)` with, for every law satisfying (0.10)-(0.11),
random variables `X_ε ≤ O_s(C |log ε|^{1/2})` (`d = 2`), `X_ε ≤ O_{2+δ}(C)` (`d > 2`) and
`Y_ε ≤ O_{2+δ}(C)`, and almost surely correctors and flux correctors `D` (one choice for every
`ε`) with `X_{ε,p}(U)`, `X¹_ε` and the flux layer norm at most `X_ε`, and `X²_ε` at most `Y_ε`,
for every `ε ∈ (0, 1/2]`. The flux layer norm is the input of the Neumann case. -/
def section_6_3_stochastic_input_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧
  ∀ (s : ℝ) (p : ℝ≥0∞), 0 < s → s < 2 → 2 < p →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X Y : ℝ → CoefficientField d Λ → ℝ,
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (X ε) (twoScaleIntegrabilityExponent d s δ) (C * correctorSizeFactor d ε) ∧
      OsBound P (Y ε) (2 + δ) C) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      twoScaleXOn U ε p D.φ D.S ≤ ENNReal.ofReal (X ε a) ∧
      boundaryLayerCorrectorX U ε p D.φ ≤ ENNReal.ofReal (X ε a) ∧
      boundaryLayerFluxX U ε p D.S ≤ ENNReal.ofReal (X ε a) ∧
      boundaryLayerCorrectorGradX U ε p D.Dφ ≤ ENNReal.ofReal (Y ε a)

/-- **Theorem 6.11** as printed, (6.37)-(6.39): for `d ≥ 2` and `Λ ≥ 1` there is `δ(d, Λ) > 0`
such that for `s ∈ (0, 2)`, `α ∈ (0, 1]`, `p ∈ (2, ∞]` and a bounded Lipschitz domain `U` there is
`C(s, α, p, U, d, Λ)` with, for every law satisfying (0.10)-(0.11), random variables `X_ε`
satisfying (6.37) and almost surely correctors and flux correctors `D` such that for every
`ε ∈ (0, 1/2]`, `u ∈ W^{1+α,p}(ℝ^d)`, solution `u^ε` of (6.38) with `aBar` the homogenized matrix
and weak gradient `Dw` of `w^ε` in `U`, `‖u^ε - w^ε‖_{H¹(U)} ≤ X_ε ‖u‖_{W^{1+α,p}(ℝ^d)}`.
The case `d = 2`, `α = 1/2` is in the first line of (6.37) (the term `ε^α X_{ε,p}` of the proof is
of order `ε^{1/2} |log ε|^{1/2}` there). -/
def theorem_6_11_random_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧
  ∀ (s α : ℝ) (p : ℝ≥0∞), 0 < s → s < 2 → 0 < α → α ≤ 1 → 2 < p →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X : ℝ → CoefficientField d Λ → ℝ,
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (X ε) (twoScaleIntegrabilityExponent d s δ) (C * dirichletTwoScaleRate d α ε)) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ p u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
    ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d),
    H01 U (fun x => uε x - u x) (fun x => gε x - Du x) →
    HasWeakDivergence U
      (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - (homogenizedMatrix P).mulVec (Du x)) (fun _ => 0) →
    ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
      w1pNorm U 2 (fun x => uε x - twoScaleExpansion ε u Du D.φ x) (fun x => gε x - Dw x) ≤
        ENNReal.ofReal (X ε a) * sobolevOnePlusNorm α p u Du D2u

/-- **Lemma 6.13** as printed, (6.44)-(6.45): for `d ≥ 2` and `Λ ≥ 1` there is `δ(d, Λ) > 0` such
that for `s ∈ (0, 2)`, `α ∈ (0, 1]`, `p ∈ (2, ∞]`, `β ∈ (0, 1/2] ∩ (0, 1/2 + α - 1/p)` and a
bounded Lipschitz domain `U` there is `C(s, p, α, β, U, d, Λ)` with, for every law satisfying
(0.10)-(0.11), random variables `Z_ε` satisfying (6.44) and almost surely correctors `D` such that
for every `ε ∈ (0, 1/2]`, `u ∈ W^{1+α,p}(ℝ^d)` and weak gradient `DT` of `T_ε` in `U`,
`R(ε)⁻¹ ‖T_ε‖_{L²(U)} + ‖DT‖_{L²(U)} ≤ Z_ε ‖u‖_{W^{1+α,p}(ℝ^d)}`. -/
def lemma_6_13_random_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧
  ∀ (s α β : ℝ) (p : ℝ≥0∞), 0 < s → s < 2 → 0 < α → α ≤ 1 → 2 < p → 0 < β → β ≤ 1 / 2 →
    β < 1 / 2 + α - 1 / p.toReal →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ Z : ℝ → CoefficientField d Λ → ℝ,
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (Z ε) (twoScaleIntegrabilityExponent d s δ) (C * boundaryLayerRate d p α β ε)) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ p u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
    ∀ DT : Vec d → Vec d, HasWeakGradient U (boundaryLayerTest U ε u Du D.φ) DT →
      ENNReal.ofReal ((boundaryLayerWidth d ε)⁻¹) *
          eLpNorm (boundaryLayerTest U ε u Du D.φ) 2 (volume.restrict U) +
        eLpNorm (fun x => euclideanNorm (DT x)) 2 (volume.restrict U) ≤
      ENNReal.ofReal (Z ε a) * sobolevOnePlusNorm α p u Du D2u

/-- **Theorem 6.15** as printed, (6.57) with (6.37): for `d ≥ 2` and `Λ ≥ 1` there is
`δ(d, Λ) > 0` such that for `s ∈ (0, 2)`, `α ∈ (0, 1/2]`, `p ∈ (2, ∞]` and a bounded Lipschitz
domain `U` there is `C(s, α, p, U, d, Λ)` with, for every law satisfying (0.10)-(0.11), random
variables `X_ε` satisfying (6.37) and almost surely correctors and flux correctors `D` such that
for every `ε ∈ (0, 1/2]`, `u ∈ W^{1+α,p}(ℝ^d)`, solution `u^ε ∈ H¹(U)` of the Neumann problem with
`aBar` the homogenized matrix and weak gradient `Dw` of `w^ε` in `U`,
`‖∇u^ε - Dw‖_{L²(U)} ≤ X_ε ‖u‖_{W^{1+α,p}(ℝ^d)}`. -/
def theorem_6_15_random_statement : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧
  ∀ (s α : ℝ) (p : ℝ≥0∞), 0 < s → s < 2 → 0 < α → α ≤ 1 / 2 → 2 < p →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X : ℝ → CoefficientField d Λ → ℝ,
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (X ε) (twoScaleIntegrabilityExponent d s δ) (C * dirichletTwoScaleRate d α ε)) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d), IsW1p Set.univ p u Du →
    ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d), H1 U uε gε →
    (∀ (ψ : Vec d → ℝ) (h : Vec d → Vec d), H1 U ψ h →
      ∫ x in U, dot (h x) ((a (ε⁻¹ • x)).mulVec (gε x) - (homogenizedMatrix P).mulVec (Du x)) =
        0) →
    ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
      eLpNorm (fun x => euclideanNorm (gε x - Dw x)) 2 (volume.restrict U) ≤
        ENNReal.ofReal (X ε a) * sobolevOnePlusNorm α p u Du fun _ _ => 0

end QSH
