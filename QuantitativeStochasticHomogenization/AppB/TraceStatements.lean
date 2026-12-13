import QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch06.Sec02.CubeLattice
import QuantitativeStochasticHomogenization.AppB.DefinitionB1
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Proposition B.15, the `L^p(∂V)` bound of the trace, with uniform chart constants

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.15 (Sobolev trace theorem), in the case used by Step 1 of the proof of
Lemma 6.14: for `p ∈ (1, ∞)` and `α ∈ (1/p, 1]`, the `L^p(∂V)` part of (B.10),
`‖Tr u‖_{L^p(∂V)} ≤ C ‖u‖_{W^{α,p}}`. The Besov seminorm of `B^{α-1/p}_{p,p}(∂V)` in (B.10) is not
stated here (it is in `AppB/PropositionB15Statement.lean`). The range `α ∈ (1, 1 + 1/p)` of the full
(B.10) (after erratum E-B15-range) is not stated: statement restriction S-B15-α≤1 (DEVIATIONS.md),
one row for both parts; the `L^p(∂V)` part alone is meaningful for every `α > 1/p`.
The constant depends only on `d`, `α`, `p` and the number and the Lipschitz constant of the charts
(`IsLipschitzChartCover`), so that the bound applies with one constant to the boundaries of the
parallel sets `{x ∈ U : dist(x, ∂U) > t}`, `0 < t ≤ t₀`, of a bounded Lipschitz domain `U`.

Choices.

* The measure on `∂V` is the `(d-1)`-dimensional Hausdorff measure `μH[d - 1]` of `Vec d` (for the
  supremum distance of `Vec d`; on Lipschitz graphs it is bounded above and below by the Euclidean
  surface measure times constants depending only on `d`). In a chart `y ↦ (y', γ(y'))`, Lipschitz
  images change `μH[d-1]` by at most a power of the Lipschitz constant
  (`LipschitzWith.hausdorffMeasure_image_le`) and `μH[d-1] = volume` on `ℝ^{d-1}`
  (`hausdorffMeasure_pi_real`), in both directions (the graph map and the projection), which is
  what the trace bound and the coarea inequality need.
* The trace of a continuous `f` is its restriction to `∂V`. Lemma 6.14 applies the bound to the
  smooth function `ζ_r ∗ f`, with `f - ζ_r ∗ f` bounded by (6.31) (Lemma 6.8).
* The norm on the right is the `W^{α,p}` norm on the neighborhood `∂V + B_1` of `∂V`. It is at
  most the norm on `ℝ^d` (`proposition_B_15_lp_of_uniform`), and it is a local quantity like the
  norm `‖u‖_{W^{α,p}(U)}` of (B.10), so the bounds of Lemma 6.8 on bounded sets apply to it.

Statements (as `Prop`s):

* `exists_isLipschitzChartCover_statement`: a bounded Lipschitz domain has chart data;
* `proposition_B_15_lp_uniform_statement`: the trace bound with the uniform constant;
* `proposition_B_15_lp_statement`: the trace bound on a bounded Lipschitz domain, with the
  `W^{α,p}(ℝ^d)` norm (derived from the two above in `proposition_B_15_lp_of_uniform`);
* `levelSet_isLipschitzChartCover_statement`: the parallel sets of a bounded Lipschitz domain have
  chart data with constants independent of `t ≤ t₀`, and the level set `{dist(·, ∂U) = t}` is the
  union of their boundaries;
* `coarea_inequality_statement`: `∫_{∂U + B_r} F ≤ C ∫_0^r ∫_{{dist(·,∂U) = t}} F dμH[d-1] dt`;
* `lemma_6_14_step_one_continuous_statement`: Step 1 of Lemma 6.14 for continuous functions, in
  the form `∫_{∂U + B_r} |f|^p ≤ C r ‖f‖^p_{W^{α,p}(∂U + B_2)}`, derived from the three statements
  above in `lemma_6_14_step_one_continuous_of_statements`.

Distances, thickenings and Lipschitz constants are those of the supremum norm of `Vec d`, as in
`lemma_6_14_statement` and in `exists_volume_boundaryLayer_le`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Chart data and parallel sets -/

/-- **Lipschitz chart data with `J` charts and constant `L`**, a quantitative form of
Definition B.1 without connectedness: `V` is open, and there are open sets `N j` (`j < J`) covering
`∂V`, orthogonal matrices `Q j`, coordinates `i j` and functions `γ j` of the other `d - 1`
coordinates, `L`-Lipschitz on all of `ℝ^{d-1}` (for the supremum norm), such that
`V ∩ N j = {y ∈ N j : γ j (y') < (Q j y)_{i j}}`, where `y'` are the coordinates of `Q j y` other
than `i j`. (A chart of Definition B.1 has a function that is Lipschitz on an open set of
coordinates containing the image of `N j`; it extends to `ℝ^{d-1}` with the same constant.) -/
def IsLipschitzChartCover (J : ℕ) (L : ℝ≥0) (V : Set (Vec d)) : Prop :=
  IsOpen V ∧ ∃ (N : Fin J → Set (Vec d)) (Q : Fin J → Matrix (Fin d) (Fin d) ℝ)
    (i : Fin J → Fin d) (γ : (j : Fin J) → ({k : Fin d // k ≠ i j} → ℝ) → ℝ),
    (∀ j, IsOpen (N j)) ∧ (∀ j, Q j ∈ Matrix.orthogonalGroup (Fin d) ℝ) ∧
    (∀ j, LipschitzWith L (γ j)) ∧
    (∀ j, V ∩ N j = {y ∈ N j | γ j (coordsExcept (i j) (Q j *ᵥ y)) < (Q j *ᵥ y) (i j)}) ∧
    frontier V ⊆ ⋃ j, N j

/-- The level set `{x : dist(x, ∂U) = t}` of the proof of Lemma 6.14. -/
def boundaryDistLevelSet (U : Set (Vec d)) (t : ℝ) : Set (Vec d) :=
  {x | Metric.infDist x (frontier U) = t}

/-- The inner parallel set `{x ∈ U : dist(x, ∂U) > t}`; for an open `U` it is the set `U_t` of
(0.19). -/
def innerDistSuperlevelSet (U : Set (Vec d)) (t : ℝ) : Set (Vec d) :=
  {x | x ∈ U ∧ t < Metric.infDist x (frontier U)}

/-- The outer parallel set `{x ∉ Ū : dist(x, ∂U) > t}`. -/
def outerDistSuperlevelSet (U : Set (Vec d)) (t : ℝ) : Set (Vec d) :=
  {x | x ∉ closure U ∧ t < Metric.infDist x (frontier U)}

/-! ## The statements -/

/-- A bounded Lipschitz domain (Definition B.1) has Lipschitz chart data: finitely many charts
(compactness of `∂U`) with one Lipschitz constant (the largest one, after extension of each chart
function to `ℝ^{d-1}`). -/
def exists_isLipschitzChartCover_statement : Prop :=
  ∀ (d : ℕ) (U : Set (Vec d)), IsLipschitzDomain U → Bornology.IsBounded U →
    ∃ (J : ℕ) (L : ℝ≥0), IsLipschitzChartCover J L U

/-- **Proposition B.15, the `L^p(∂V)` bound (B.10), with a uniform constant.** For `p ∈ (1, ∞)`,
`α ∈ (1/p, 1]`, `J` and `L` there is `C(d, α, p, J, L)` such that for every set `V` with Lipschitz
chart data (`J` charts, constant `L`), every continuous `f` (with weak gradient `Df` near `∂V` if
`α = 1`),
`‖f‖_{L^p(∂V, μH[d-1])} ≤ C (‖f‖_{L^p(∂V + B_1)} + [f]_{W^{α,p}(∂V + B_1)})`.

Differences with the print: only the `L^p(∂V)` part of the Besov norm in (B.10); the trace of a
continuous `f` is its restriction; `α ≤ 1` (statement restriction S-B15-α≤1);
the right side is the norm on the two-sided neighborhood `∂V + B_1` instead of `W^{α,p}(V)`; the
constant depends on `V` only through `J` and `L`; `V` need not be bounded or connected. -/
def proposition_B_15_lp_uniform_statement : Prop :=
  ∀ (d : ℕ) (α : ℝ) (p : ℝ≥0∞), α ≤ 1 → 1 < p → p ≠ ⊤ → 1 / p.toReal < α →
  ∀ (J : ℕ) (L : ℝ≥0), ∃ C : ℝ, 0 < C ∧ ∀ V : Set (Vec d), IsLipschitzChartCover J L V →
    ∀ (f : Vec d → ℝ) (Df : Vec d → Vec d), Continuous f →
    (α = 1 → HasWeakGradient (Metric.thickening 1 (frontier V)) f Df) →
      eLpNorm f p ((μH[(d : ℝ) - 1]).restrict (frontier V)) ≤
        ENNReal.ofReal C *
          (eLpNorm f p (volume.restrict (Metric.thickening 1 (frontier V))) +
            sobolevSeminorm α p (Metric.thickening 1 (frontier V)) f Df)

/-- **Proposition B.15, the case of the `L^p(∂U)` bound (B.10) used in Lemma 6.14.** For a bounded
Lipschitz domain `U`, `p ∈ (1, ∞)` and `α ∈ (1/p, 1]` there is `C(α, p, U, d)` such that for every
continuous `f ∈ W^{α,p}(ℝ^d)` (with weak gradient `Df` if `α = 1`), whose trace on `∂U` is its
restriction, `‖f‖_{L^p(∂U, μH[d-1])} ≤ C (‖f‖_{L^p(ℝ^d)} + [f]_{W^{α,p}(ℝ^d)})`.

Differences with the print: only the `L^p(∂U)` part of (B.10); `u = f|_U` for a continuous
`f ∈ W^{α,p}(ℝ^d)`, with the norm of `f` on `ℝ^d` on the right (at least `‖u‖_{W^{α,p}(U)}`); the
measure on `∂U` is `μH[d-1]` of the supremum distance; `α ≤ 1` (statement restriction
S-B15-α≤1). -/
def proposition_B_15_lp_statement : Prop :=
  ∀ (d : ℕ) (U : Set (Vec d)), IsLipschitzDomain U → Bornology.IsBounded U →
  ∀ (α : ℝ) (p : ℝ≥0∞), α ≤ 1 → 1 < p → p ≠ ⊤ → 1 / p.toReal < α →
  ∃ C : ℝ, 0 < C ∧ ∀ (f : Vec d → ℝ) (Df : Vec d → Vec d), Continuous f →
    (α = 1 → HasWeakGradient Set.univ f Df) →
      eLpNorm f p ((μH[(d : ℝ) - 1]).restrict (frontier U)) ≤
        ENNReal.ofReal C * (eLpNorm f p volume + sobolevSeminorm α p Set.univ f Df)

/-- **The level sets of `dist(·, ∂U)` near `∂U`** (the gap of Step 1 of Lemma 6.14). For a bounded
Lipschitz domain `U` there are `t₀ > 0`, `J` and `L` such that for every `t ∈ (0, t₀]` the inner
and the outer parallel sets `{x ∈ U : dist(x, ∂U) > t}` and `{x ∉ Ū : dist(x, ∂U) > t}` have
Lipschitz chart data with `J` charts and constant `L`, and the level set `{dist(·, ∂U) = t}` is the
union of their boundaries. In a chart of `U`, the region above a Lipschitz graph is invariant under
the cone `{v : v_i > L |v'|}`, hence so is the set of its points at distance `> t` from the graph,
which is therefore the region above a graph with the same constant `L`. -/
def levelSet_isLipschitzChartCover_statement : Prop :=
  ∀ (d : ℕ) (U : Set (Vec d)), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ (t₀ : ℝ) (J : ℕ) (L : ℝ≥0), 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
    IsLipschitzChartCover J L (innerDistSuperlevelSet U t) ∧
    IsLipschitzChartCover J L (outerDistSuperlevelSet U t) ∧
    boundaryDistLevelSet U t =
      frontier (innerDistSuperlevelSet U t) ∪ frontier (outerDistSuperlevelSet U t)

/-- **The coarea step of Lemma 6.14, as an inequality.** For a bounded Lipschitz domain `U` there
are `t₀ > 0` and `C` such that for every `r ∈ (0, t₀]` and every measurable `F ≥ 0`,
`∫_{∂U + B_r} F ≤ C ∫_0^r ∫_{{dist(·, ∂U) = t}} F dμH[d-1] dt`.
Chart by chart it is the change of variables `(x', t) ↦` the point of the level set `t` above `x'`,
which is Lipschitz, followed by the comparison of `μH[d-1]` on the level set with the Lebesgue
measure of the coordinates `x'`. -/
def coarea_inequality_statement : Prop :=
  ∀ (d : ℕ) (U : Set (Vec d)), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ t₀ C : ℝ, 0 < t₀ ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ t₀ →
    ∀ F : Vec d → ℝ≥0∞, Measurable F →
      ∫⁻ x in Metric.thickening r (frontier U), F x ≤
        ENNReal.ofReal C *
          ∫⁻ t in Ioo 0 r, ∫⁻ x in boundaryDistLevelSet U t, F x ∂(μH[(d : ℝ) - 1])

/-- **Step 1 of Lemma 6.14 for continuous functions.** For a bounded Lipschitz domain `U`,
`p ∈ (1, ∞)` and `α ∈ (1/p, 1]` there are `t₀ > 0` and `C` such that for every `r ∈ (0, t₀]` and
every continuous `f` (with weak gradient `Df` on `∂U + B_2` if `α = 1`),
`‖f‖^p_{L^p(∂U + B_r)} ≤ C r (‖f‖_{L^p(∂U + B_2)} + [f]_{W^{α,p}(∂U + B_2)})^p`. -/
def lemma_6_14_step_one_continuous_statement : Prop :=
  ∀ (d : ℕ) (U : Set (Vec d)), IsLipschitzDomain U → Bornology.IsBounded U →
  ∀ (α : ℝ) (p : ℝ≥0∞), α ≤ 1 → 1 < p → p ≠ ⊤ → 1 / p.toReal < α →
  ∃ t₀ C : ℝ, 0 < t₀ ∧ 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ t₀ →
    ∀ (f : Vec d → ℝ) (Df : Vec d → Vec d), Continuous f →
    (α = 1 → HasWeakGradient (Metric.thickening 2 (frontier U)) f Df) →
      ∫⁻ x in Metric.thickening r (frontier U), ‖f x‖ₑ ^ p.toReal ≤
        ENNReal.ofReal (C * r) *
          (eLpNorm f p (volume.restrict (Metric.thickening 2 (frontier U))) +
            sobolevSeminorm α p (Metric.thickening 2 (frontier U)) f Df) ^ p.toReal

/-! ## The statements compose -/

/-- The trace bound on a bounded Lipschitz domain follows from the uniform bound and the existence
of chart data. -/
theorem proposition_B_15_lp_of_uniform (h0 : exists_isLipschitzChartCover_statement)
    (htr : proposition_B_15_lp_uniform_statement) : proposition_B_15_lp_statement := by
  intro d U hU hUb α p hα1 hp hpt hαp
  obtain ⟨J, L, hJL⟩ := h0 d U hU hUb
  obtain ⟨C, hC, h⟩ := htr d α p hα1 hp hpt hαp J L
  refine ⟨C, hC, fun f Df hf hDf => (h U hJL f Df hf fun h1 =>
    (hDf h1).mono (subset_univ _)).trans ?_⟩
  exact mul_le_mul' le_rfl (add_le_add (eLpNorm_mono_measure f Measure.restrict_le_self)
    (sobolevSeminorm_mono (subset_univ _) f Df))

/-- **Step 1 of Lemma 6.14 for continuous functions, from the level sets, the coarea inequality
and Proposition B.15**: `∫_{∂U + B_r} |f|^p ≤ C ∫_0^r ∫_{{dist = t}} |f|^p dμH[d-1] dt`, the level
set is the union of the boundaries of the two parallel sets, and on each of them the trace bound
holds with one constant. -/
theorem lemma_6_14_step_one_continuous_of_statements
    (hlev : levelSet_isLipschitzChartCover_statement) (hco : coarea_inequality_statement)
    (htr : proposition_B_15_lp_uniform_statement) :
    lemma_6_14_step_one_continuous_statement := by
  intro d U hU hUb α p hα1 hp hpt hαp
  obtain ⟨t₁, J, L, ht₁, hlevel⟩ := hlev d U hU hUb
  obtain ⟨t₂, C₂, ht₂, hC₂, hcoarea⟩ := hco d U hU hUb
  obtain ⟨C₃, hC₃, htrace⟩ := htr d α p hα1 hp hpt hαp J L
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hpt
  refine ⟨min (min t₁ t₂) 1, 2 * C₂ * C₃ ^ p.toReal, lt_min (lt_min ht₁ ht₂) one_pos,
    by positivity, ?_⟩
  intro r hr hrt f Df hf hDf
  have hrt₁ : r ≤ t₁ := hrt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrt₂ : r ≤ t₂ := hrt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr1 : r ≤ 1 := hrt.trans (min_le_right _ _)
  set T : Set (Vec d) := Metric.thickening 2 (frontier U) with hT
  set N : ℝ≥0∞ := eLpNorm f p (volume.restrict T) + sobolevSeminorm α p T f Df with hN
  -- the trace bound on the boundary of a set with chart data whose neighborhood lies in `T`
  have hbd : ∀ V : Set (Vec d), IsLipschitzChartCover J L V →
      Metric.thickening 1 (frontier V) ⊆ T →
      ∫⁻ x in frontier V, ‖f x‖ₑ ^ p.toReal ∂(μH[(d : ℝ) - 1]) ≤
        (ENNReal.ofReal C₃ * N) ^ p.toReal := by
    intro V hV hVT
    have h1 := htrace V hV f Df hf fun h => (hDf h).mono hVT
    have h2 : eLpNorm f p ((μH[(d : ℝ) - 1]).restrict (frontier V)) ≤
        ENNReal.ofReal C₃ * N := by
      refine h1.trans (mul_le_mul' le_rfl ?_)
      rw [hN]
      exact add_le_add (eLpNorm_mono_measure f (Measure.restrict_mono hVT le_rfl))
        (sobolevSeminorm_mono hVT f Df)
    rw [eLpNorm_eq_eLpNorm' (zero_lt_one.trans hp).ne' hpt hf.aestronglyMeasurable] at h2
    rw [lintegral_rpow_enorm_eq_rpow_eLpNorm' hp0]
    exact ENNReal.rpow_le_rpow h2 hp0.le
  -- a set whose boundary lies on a level set `t < 1` has its `1`-neighborhood in `T`
  have hlevT : ∀ t : ℝ, 0 < t → t < 1 → ∀ V : Set (Vec d),
      frontier V ⊆ boundaryDistLevelSet U t → Metric.thickening 1 (frontier V) ⊆ T := by
    intro t ht ht1 V hV
    have hsub : boundaryDistLevelSet U t ⊆ Metric.thickening 1 (frontier U) := by
      intro x hx
      have hxt : Metric.infDist x (frontier U) = t := hx
      rcases (frontier U).eq_empty_or_nonempty with he | hne
      · rw [he, Metric.infDist_empty] at hxt
        linarith
      · rw [Metric.mem_thickening_iff_infDist_lt hne]
        linarith
    calc Metric.thickening 1 (frontier V)
        ⊆ Metric.thickening 1 (Metric.thickening 1 (frontier U)) :=
          Metric.thickening_subset_of_subset 1 (hV.trans hsub)
      _ ⊆ Metric.thickening (1 + 1) (frontier U) := Metric.thickening_thickening_subset 1 1 _
      _ = T := by rw [hT, one_add_one_eq_two]
  -- the bound on one level set
  have hone : ∀ t ∈ Ioo (0 : ℝ) r,
      ∫⁻ x in boundaryDistLevelSet U t, ‖f x‖ₑ ^ p.toReal ∂(μH[(d : ℝ) - 1]) ≤
        2 * (ENNReal.ofReal C₃ * N) ^ p.toReal := by
    intro t ht
    obtain ⟨hin, hout, heq⟩ := hlevel t ht.1 (ht.2.le.trans hrt₁)
    have ht1 : t < 1 := ht.2.trans_le hr1
    have hinT :=
      hlevT t ht.1 ht1 (innerDistSuperlevelSet U t) (by rw [heq]; exact subset_union_left)
    have houtT :=
      hlevT t ht.1 ht1 (outerDistSuperlevelSet U t) (by rw [heq]; exact subset_union_right)
    rw [heq, two_mul]
    exact (lintegral_union_le _ _ _).trans (add_le_add (hbd _ hin hinT) (hbd _ hout houtT))
  have hmeas : Measurable fun x => ‖f x‖ₑ ^ p.toReal := hf.measurable.enorm.pow_const _
  calc ∫⁻ x in Metric.thickening r (frontier U), ‖f x‖ₑ ^ p.toReal
      ≤ ENNReal.ofReal C₂ * ∫⁻ t in Ioo 0 r,
          ∫⁻ x in boundaryDistLevelSet U t, ‖f x‖ₑ ^ p.toReal ∂(μH[(d : ℝ) - 1]) :=
        hcoarea r hr hrt₂ _ hmeas
    _ ≤ ENNReal.ofReal C₂ * ∫⁻ _ in Ioo 0 r, 2 * (ENNReal.ofReal C₃ * N) ^ p.toReal := by
        gcongr _ * ?_
        exact setLIntegral_mono' measurableSet_Ioo hone
    _ = ENNReal.ofReal C₂ * (2 * (ENNReal.ofReal C₃ * N) ^ p.toReal * ENNReal.ofReal r) := by
        rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
    _ = ENNReal.ofReal (2 * C₂ * C₃ ^ p.toReal * r) * N ^ p.toReal := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.ofReal_rpow_of_nonneg hC₃.le hp0.le,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
        ring

end QSH
