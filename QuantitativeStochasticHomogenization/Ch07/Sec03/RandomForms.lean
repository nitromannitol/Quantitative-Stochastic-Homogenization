import QuantitativeStochasticHomogenization.Ch07.Sec03.Statements
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67
import QuantitativeStochasticHomogenization.Ch06.Sec02.Bridge
import QuantitativeStochasticHomogenization.Ch06.Sec03.LayerCutoff
import QuantitativeStochasticHomogenization.AppB.ConvexLipschitz
import QuantitativeStochasticHomogenization.AppB.C11Lipschitz
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace
import QuantitativeStochasticHomogenization.Ch04.Sec03.TrialGapCore
import QuantitativeStochasticHomogenization.Ch03.Sec03.TestMollification
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorLinearCombination
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorMeasurability
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientDilation
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianWeightedEnergy
import QuantitativeStochasticHomogenization.Ch06.Sec03.RandomRateCalculus

/-!
# Section 7.3: the printed forms of Proposition 7.17, Lemma 7.18 and Theorem 7.16

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 7, Section 7.3, the bounds (7.39), (7.42) and (7.47) on the random variables of
Theorem 7.16, Proposition 7.17 and Lemma 7.18.

The printed (random) forms follow from the deterministic forms and the stochastic input
`section_7_3_stochastic_input_statement`, applied at the exponent `p' = lpTwoScaleExponent p q`
(`two_lt_lpTwoScaleExponent`), dimension by dimension. Each statement is
`∀ d Λ, 2 ≤ d → 1 ≤ Λ → <form> d Λ` (`1 < Λ` for Theorem 7.16) (`section73StochasticInputAt`,
`proposition717RandomAt`, `lemma718RandomAt`, `theorem716RandomAt`, the bodies copied from the
statements), and for `d ≥ 2`:

* `proposition717RandomAt_of_section73StochasticInputAt`: from `proposition_7_17_statement` on
  `V = B_2`, with `Z_ε = C (1 + X_ε)`; the field `F` is `F^ε` of (6.28), and (7.43) is Lemma 6.7
  (`lemma_6_7`);
* `lemma718RandomAt_of_section73StochasticInputAt`: from `lemma_7_18_statement` with the
  exponent `γ` of Lemma 6.14 chosen from `β` (for `d = 2`, `α ≤ 1/q` the proof is run with some
  `β' ∈ (β, 1/p + α - 1/q)`, which absorbs the factor `|log ε|^{β/2}` of `R(ε)^β`);
* `theorem716RandomAt_of_section73StochasticInputAt`: from `theorem_7_16_statement` with
  `β = α ∧ 1/p` and `boundaryLipschitzScale_exists_statement` for the existence of the scale.

The forms over all `d` and `Λ` (`proposition_7_17_random_of`, `lemma_7_18_random_of`,
`theorem_7_16_random_of`) are these implications applied at each `d` and `Λ`.

The `O_s` calculus is that of Appendix A (`osBound_max`, `OsBound.const_mul`,
`OsBound.mono_exponent`, `osBound_of_le_const`): a constant is `O_s(C)` and, since
`|log ε| ≥ log 2`, `O_s(C |log ε|^{1/2})`; finite sums are bounded by the quasi-triangle
inequality `X + Y ≤ 2 max(X, Y)`. The rates are compared through the bound
`ε^t |log ε|^c ≤ C(t, c)` on `(0, 1/2]` for `t > 0` (or `t = 0`, `c ≤ 0`). These helpers are
shared with Section 6.3 (`Ch06/Sec03/RandomRateCalculus.lean`).

Difference of form (DEVIATIONS, "Section 7.3, printed forms"): the printed
random variables are nonnegative ("a random variable Zε, p,q satisfying", p. 294) and
`q ∈ (p, ∞)`; the input gives real `X_ε, Y_ε`, used through
their positive parts (`OsBound.max_zero`, `osBound_one_add_posPart`, `1 + X₊`), and `q` enters the
random forms as `ENNReal.ofReal q`.
-/

open MeasureTheory
open scoped ENNReal NNReal Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Rates on `(0, 1/2]` -/

/-- The coefficient of `X¹_ε` in the bound of Lemma 7.18. -/
private def layerCoeffX (d : ℕ) (ε p q α γ : ℝ) : ℝ :=
  boundaryLayerWidth d ε ^ (1 / p) * ε ^ α * boundaryLayerWidth d ε ^ (-(1 / q)) +
    boundaryLayerWidth d ε ^ (1 / p + γ - 1 / q) * (ε / boundaryLayerWidth d ε)

/-- The coefficient of `X²_ε` in the bound of Lemma 7.18. -/
private def layerCoeffY (d : ℕ) (ε p q γ : ℝ) : ℝ :=
  boundaryLayerWidth d ε ^ (1 / p + γ - 1 / q)

private theorem layerCoeffX_pos {ε p q α γ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    0 < layerCoeffX d ε p q α γ := by
  have hR := boundaryLayerWidth_pos (d := d) hε hε2
  unfold layerCoeffX
  have h1 := Real.rpow_pos_of_pos hR (1 / p)
  have h2 := Real.rpow_pos_of_pos hε α
  have h3 := Real.rpow_pos_of_pos hR (-(1 / q))
  have h4 := Real.rpow_pos_of_pos hR (1 / p + γ - 1 / q)
  have h5 := div_pos hε hR
  positivity

private theorem layerCoeffY_pos {ε p q γ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    0 < layerCoeffY d ε p q γ :=
  Real.rpow_pos_of_pos (boundaryLayerWidth_pos hε hε2) _

/-- The bound of Lemma 7.18 for real layer norms. -/
private theorem lpBoundaryLayerBound_le_ofReal {ε p q α γ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    {A B : ℝ≥0∞} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hA : A ≤ ENNReal.ofReal x)
    (hB : B ≤ ENNReal.ofReal y) :
    lpBoundaryLayerBound d ε p q α γ A B ≤
      ENNReal.ofReal (layerCoeffX d ε p q α γ * x + layerCoeffY d ε p q γ * y) := by
  have hR := boundaryLayerWidth_pos (d := d) hε hε2
  have h1 := Real.rpow_pos_of_pos hR (1 / p)
  have h2 := Real.rpow_pos_of_pos hε α
  have h3 := Real.rpow_pos_of_pos hR (-(1 / q))
  have h4 := Real.rpow_pos_of_pos hR (1 / p + γ - 1 / q)
  have h5 := div_pos hε hR
  unfold lpBoundaryLayerBound layerCoeffX layerCoeffY
  calc _ ≤ ENNReal.ofReal (boundaryLayerWidth d ε ^ (1 / p) * ε ^ α *
          boundaryLayerWidth d ε ^ (-(1 / q))) * ENNReal.ofReal x +
        ENNReal.ofReal (boundaryLayerWidth d ε ^ (1 / p + γ - 1 / q)) *
          (ENNReal.ofReal (ε / boundaryLayerWidth d ε) * ENNReal.ofReal x +
            ENNReal.ofReal y) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) hy, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- **The rate of Lemma 7.18**: for `β ≤ 1/p`, `β < 1/p + α - 1/q` there is an exponent `γ` of
Lemma 6.14 with which the bound of the proof is `O(rate of (7.47))`; `1/q = 0` encodes `q = ∞`.
The exponent is the book's ("Lemma 6.14 implies that, for `β` as in (7.46),
`‖∇u‖_{L^q(∂U+B_{6R(ε)})} ≤ C R(ε)^{β − 1/p + 1/q} ‖u‖_{W^{1+α,q}}`"), clamped at `0`:

* `d > 2`: Lemma 6.14 at `γ = β − 1/p + 1/q`, `R(ε) = ε`;
* `d = 2`, `α ≤ 1/q`: at `β' − 1/p + 1/q` with `β' ∈ (β, 1/p + α − 1/q)`, the slack of the proof of
  Lemma 6.13 that the print cites, absorbing the factor `|log ε|^{β/2}` of
  `R(ε)^β`;
* `d = 2`, `α > 1/q`: at `β = 1/p`, as the proof of Lemma 6.13 fixes `σ = α − 1/p`.

Difference of form: Lemma 6.14 at the exponent `β − 1/p + 1/q`, which
can be `≤ 0` under (7.46) where Lemma 6.14 does not apply; the exponent is `max 0 (β' − 1/p + 1/q)`, with the
trivial bound at `γ = 0`. -/
private theorem exists_lpBoundaryLayer_rate {p q α β : ℝ} (hp : 2 < p) (hq0 : 0 ≤ 1 / q)
    (hα : 0 < α) (hβp : β ≤ 1 / p) (hβ : β < 1 / p + α - 1 / q) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 / q ∧ γ < α ∧ ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      layerCoeffX d ε p q α γ * correctorSizeFactor d ε + layerCoeffY d ε p q γ ≤
        K * lpBoundaryLayerRate d p q α β ε := by
  have hp0 : 0 < 1 / p := one_div_pos.2 (by linarith)
  -- the two monomials of the bound
  have hsplit : ∀ γ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      layerCoeffX d ε p q α γ * correctorSizeFactor d ε + layerCoeffY d ε p q γ =
        ε ^ (1 / p + α - 1 / q) *
            |Real.log ε| ^ (layerLogExponent d / 2 * (1 / p - 1 / q + 1)) +
          2 * (ε ^ (1 / p + γ - 1 / q) *
            |Real.log ε| ^ (layerLogExponent d / 2 * (1 / p + γ - 1 / q))) := by
    intro γ ε h0 h1
    have hL := abs_log_pos h0 h1
    have hm : 0 < |Real.log ε| ^ (layerLogExponent d / 2) := Real.rpow_pos_of_pos hL _
    unfold layerCoeffX layerCoeffY
    have hεR : ε / boundaryLayerWidth d ε * correctorSizeFactor d ε = 1 := by
      rw [boundaryLayerWidth_eq, correctorSizeFactor_eq]
      field_simp
    have eT : boundaryLayerWidth d ε ^ (1 / p) * ε ^ α * boundaryLayerWidth d ε ^ (-(1 / q)) *
        correctorSizeFactor d ε = ε ^ (1 / p + α - 1 / q) *
          |Real.log ε| ^ (layerLogExponent d / 2 * (1 / p - 1 / q + 1)) := by
      rw [boundaryLayerWidth_rpow h0, boundaryLayerWidth_rpow h0, correctorSizeFactor_eq,
        show 1 / p + α - 1 / q = 1 / p + α + -(1 / q) by ring,
        show layerLogExponent d / 2 * (1 / p - 1 / q + 1) = layerLogExponent d / 2 * (1 / p) +
          layerLogExponent d / 2 * -(1 / q) + layerLogExponent d / 2 by ring,
        Real.rpow_add h0, Real.rpow_add h0, Real.rpow_add hL, Real.rpow_add hL]
      ring
    rw [add_mul, mul_assoc (boundaryLayerWidth d ε ^ (1 / p + γ - 1 / q)), hεR, eT,
      boundaryLayerWidth_rpow h0]
    ring
  by_cases hA : d = 2 ∧ 1 / q < α
  · refine ⟨1 / q, hq0, le_rfl, hA.2, ?_⟩
    have hlam : layerLogExponent d = 1 := by simp [layerLogExponent, hA.1]
    obtain ⟨K₁, hK₁, h₁⟩ := exists_monomial_le
      (e := 1 / p + α - 1 / q) (b := layerLogExponent d / 2 * (1 / p - 1 / q + 1))
      (e' := 1 / p) (b' := 1 / (2 * p)) (by linarith [hA.2]) fun h => by linarith [hA.2]
    obtain ⟨K₂, hK₂, h₂⟩ := exists_monomial_le
      (e := 1 / p + 1 / q - 1 / q)
      (b := layerLogExponent d / 2 * (1 / p + 1 / q - 1 / q))
      (e' := 1 / p) (b' := 1 / (2 * p)) (by linarith) fun _ => by rw [hlam]; ring_nf; rfl
    refine ⟨K₁ + 2 * K₂, by positivity, fun ε h0 h1 => ?_⟩
    rw [hsplit _ ε h0 h1]
    have hr : lpBoundaryLayerRate d p q α β ε = ε ^ (1 / p) * |Real.log ε| ^ (1 / (2 * p)) := by
      unfold lpBoundaryLayerRate
      rw [ite_eq_left hA]
    rw [hr]
    have := h₁ ε h0 h1
    have := h₂ ε h0 h1
    nlinarith
  · -- the exponent with which the proof is run: the book's `β` for `d > 2`; for
    -- `d = 2` some `β' ∈ (β, 1/p] ∩ (β, 1/p + α - 1/q)`, the slack of Lemma 6.13
    set β' := if d = 2 then min ((β + (1 / p + α - 1 / q)) / 2) (1 / p) else β with hβ'
    have hββ' : β ≤ β' := by
      rw [hβ']
      split_ifs
      · exact le_min (by linarith) hβp
      · exact le_rfl
    have hβ'p : β' ≤ 1 / p := by
      rw [hβ']
      split_ifs
      · exact min_le_right _ _
      · exact hβp
    have hβ'α : β' < 1 / p + α - 1 / q := by
      rw [hβ']
      split_ifs
      · exact (min_le_left _ _).trans_lt (by linarith)
      · exact hβ
    have hd2 : d = 2 → β < β' := fun hd => by
      have hαq : α ≤ 1 / q := by
        by_contra h
        exact hA ⟨hd, lt_of_not_ge h⟩
      rw [hβ']
      split_ifs
      exact lt_min (by linarith) (by linarith)
    set γ := max 0 (β' - 1 / p + 1 / q) with hγ
    have hγβ : β' ≤ 1 / p + γ - 1 / q := by linarith [le_max_right 0 (β' - 1 / p + 1 / q)]
    refine ⟨γ, le_max_left _ _, max_le hq0 (by linarith), max_lt hα (by linarith), ?_⟩
    obtain ⟨K₁, hK₁, h₁⟩ := exists_monomial_le
      (e := 1 / p + α - 1 / q) (b := layerLogExponent d / 2 * (1 / p - 1 / q + 1))
      (e' := β) (b' := 0) (by linarith) fun h => by linarith
    obtain ⟨K₂, hK₂, h₂⟩ := exists_monomial_le
      (e := 1 / p + γ - 1 / q) (b := layerLogExponent d / 2 * (1 / p + γ - 1 / q))
      (e' := β) (b' := 0) (by linarith) fun h => by
        by_cases hd : d = 2
        · linarith [hd2 hd]
        · simp [layerLogExponent, hd]
    refine ⟨K₁ + 2 * K₂, by positivity, fun ε h0 h1 => ?_⟩
    rw [hsplit _ ε h0 h1]
    have hr : lpBoundaryLayerRate d p q α β ε = ε ^ β * |Real.log ε| ^ (0 : ℝ) := by
      unfold lpBoundaryLayerRate
      rw [ite_eq_right hA, Real.rpow_zero, mul_one]
    rw [hr]
    have := h₁ ε h0 h1
    have := h₂ ε h0 h1
    nlinarith

private theorem lpBoundaryLayerRate_nonneg {p q α β ε : ℝ} (hε : 0 < ε) :
    0 ≤ lpBoundaryLayerRate d p q α β ε := by
  unfold lpBoundaryLayerRate
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg (abs_nonneg _) _)
  · exact Real.rpow_nonneg hε.le _

/-- **The rate of Theorem 7.16**: `ε^α X_{ε,p'}` and the rate of (7.47) with `β = α ∧ 1/p` are
`O(rate of (7.39))`; `1/q = 0` encodes `q = ∞`. -/
private theorem exists_lpDirichlet_rate {p q α : ℝ} (hp : 2 < p) (hqp : 1 / q < 1 / p) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ε ^ α * correctorSizeFactor d ε + lpBoundaryLayerRate d p q α (min α (1 / p)) ε ≤
        K * lpDirichletTwoScaleRate d p α ε := by
  have hp0 : 0 < p := by linarith
  have hp2 : 1 / (2 * p) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
  by_cases hd : d = 2
  · have hcs : ∀ ε, correctorSizeFactor d ε = |Real.log ε| ^ (1 / 2 : ℝ) := fun ε => by
      unfold correctorSizeFactor
      rw [ite_eq_left hd, Real.sqrt_eq_rpow]
    by_cases hαp : α ≤ 1 / p
    · have hD : ∀ ε, lpDirichletTwoScaleRate d p α ε = ε ^ α * |Real.log ε| ^ (1 / 2 : ℝ) :=
        fun ε => by
          unfold lpDirichletTwoScaleRate
          rw [ite_eq_left hd, ite_eq_left hαp, Real.sqrt_eq_rpow]
      have hmin : min α (1 / p) = α := min_eq_left hαp
      obtain ⟨K₂, hK₂, h₂⟩ := exists_monomial_le (e := 1 / p) (b := 1 / (2 * p)) (e' := α)
        (b' := 1 / 2) hαp fun _ => hp2
      obtain ⟨K₃, hK₃, h₃⟩ := exists_monomial_le (e := α) (b := 0) (e' := α) (b' := 1 / 2)
        le_rfl fun _ => by norm_num
      refine ⟨1 + K₂ + K₃, by positivity, fun ε h0 h1 => ?_⟩
      have h2' := h₂ ε h0 h1
      have h3' : ε ^ α ≤ K₃ * (ε ^ α * |Real.log ε| ^ (1 / 2 : ℝ)) := by
        simpa only [Real.rpow_zero, mul_one] using h₃ ε h0 h1
      have hpos : 0 ≤ ε ^ α * |Real.log ε| ^ (1 / 2 : ℝ) :=
        mul_nonneg (Real.rpow_nonneg h0.le _) (Real.rpow_nonneg (abs_nonneg _) _)
      have hb : lpBoundaryLayerRate d p q α (min α (1 / p)) ε ≤
          (K₂ + K₃) * (ε ^ α * |Real.log ε| ^ (1 / 2 : ℝ)) := by
        unfold lpBoundaryLayerRate
        split_ifs
        · nlinarith
        · rw [hmin]
          nlinarith
      rw [hcs, hD]
      nlinarith
    · have hαp' : 1 / p < α := lt_of_not_ge hαp
      have hD : ∀ ε, lpDirichletTwoScaleRate d p α ε =
          ε ^ (1 / p) * |Real.log ε| ^ (1 / (2 * p)) := fun ε => by
        unfold lpDirichletTwoScaleRate
        rw [ite_eq_left hd, ite_eq_right hαp]
      have hB : ∀ ε, lpBoundaryLayerRate d p q α (min α (1 / p)) ε =
          ε ^ (1 / p) * |Real.log ε| ^ (1 / (2 * p)) := fun ε => by
        unfold lpBoundaryLayerRate
        rw [ite_eq_left ⟨hd, by linarith⟩]
      obtain ⟨K₁, hK₁, h₁⟩ := exists_monomial_le (e := α) (b := 1 / 2) (e' := 1 / p)
        (b' := 1 / (2 * p)) hαp'.le fun h => by linarith
      refine ⟨K₁ + 1, by positivity, fun ε h0 h1 => ?_⟩
      have := h₁ ε h0 h1
      rw [hcs, hD, hB]
      nlinarith [mul_nonneg (Real.rpow_nonneg h0.le (1 / p))
        (Real.rpow_nonneg (abs_nonneg (Real.log ε)) (1 / (2 * p)))]
  · have hD : ∀ ε, lpDirichletTwoScaleRate d p α ε = ε ^ min α (1 / p) := fun ε => by
      unfold lpDirichletTwoScaleRate
      rw [ite_eq_right hd]
    have hB : ∀ ε, lpBoundaryLayerRate d p q α (min α (1 / p)) ε = ε ^ min α (1 / p) :=
      fun ε => by
        unfold lpBoundaryLayerRate
        rw [ite_eq_right fun h => hd h.1]
    refine ⟨2, two_pos, fun ε h0 h1 => ?_⟩
    have hcs : correctorSizeFactor d ε = 1 := by
      unfold correctorSizeFactor
      rw [ite_eq_right hd]
    rw [hcs, hD, hB, mul_one]
    have : ε ^ α ≤ ε ^ min α (1 / p) :=
      Real.rpow_le_rpow_of_exponent_ge h0 (by linarith) (min_le_left _ _)
    linarith

/-! ## `F^ε ∈ L²_loc` -/

private theorem aestronglyMeasurable_comp_smul_of_pos {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume) {c : ℝ} (hc : 0 < c) :
    AEStronglyMeasurable (fun x => f (c • x)) volume := by
  have hm : Measure.map (fun x : Vec d => c • x) volume =
      ENNReal.ofReal |(c ^ d)⁻¹| • volume := by
    rw [Measure.map_addHaar_smul volume hc.ne', Module.finrank_fin_fun]
  have hf' : AEStronglyMeasurable f (Measure.map (fun x : Vec d => c • x) volume) := by
    rw [hm]
    exact hf.smul_measure _
  exact hf'.comp_aemeasurable (measurable_const_smul c).aemeasurable

private theorem memLp_continuous_mul_ball {f h : Vec d → ℝ} (hh : Continuous h) {R : ℝ}
    (hf : MemLp f 2 (volume.restrict (ball 0 R))) :
    MemLp (fun x => h x * f x) 2 (volume.restrict (ball 0 R)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Vec d) R).exists_bound_of_continuousOn
    hh.continuousOn
  refine hf.of_le_mul (c := C) (hh.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball_zero (d := d) R)] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x (ball_subset_closedBall_zero R hx)) (norm_nonneg _)

private theorem memLp_comp_inv_smul_ball' {f : Vec d → ℝ}
    (hf : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball 0 R))) {ε : ℝ} (hε : 0 < ε) {R : ℝ}
    (hR : 0 < R) : MemLp (fun x => f (ε⁻¹ • x)) 2 (volume.restrict (ball 0 R)) := by
  have hsub : ε⁻¹ • ball (0 : Vec d) R ⊆ ball 0 (ε⁻¹ * R) := by
    rintro y ⟨x, hx, rfl⟩
    have hx' : euclideanNorm x < R := by simpa [ball] using hx
    show euclideanNorm (ε⁻¹ • x - 0) < ε⁻¹ * R
    rw [sub_zero, euclideanNorm_smul_of_zero_le _ (inv_nonneg.2 hε.le)]
    exact mul_lt_mul_of_pos_left hx' (inv_pos.2 hε)
  exact MemLp.comp_smul_restrict (inv_pos.2 hε).ne' (measurableSet_ball_zero (d := d) R)
    ((hf (ε⁻¹ * R) (mul_pos (inv_pos.2 hε) hR)).mono_measure (Measure.restrict_mono hsub le_rfl))

/-- **`F^ε ∈ L²_loc(ℝ^d)`**, for `u ∈ H¹_loc(ℝ^d)`: the field of (6.28) is a sum of bounded
coefficients times `L²_loc` functions and of continuous functions times the rescaled correctors. -/
private theorem memLp_twoScaleFlux_apply_ball {Λ : ℝ} {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsH1Loc u Du) {R : ℝ} (hR : 0 < R) (i : Fin d) :
    MemLp (fun x => twoScaleFlux a aBar ε u Du D.φ D.S x i) 2 (volume.restrict (ball 0 R)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
    isFiniteMeasure_restrict.mpr (measure_ball_zero_lt_top R).ne
  have hA : ∀ j, AEStronglyMeasurable (fun x => a (ε⁻¹ • x) i j) volume := fun j =>
    aestronglyMeasurable_comp_smul_of_pos (f := fun x => a x i j)
      (a.locally_integrable i j).aestronglyMeasurable (inv_pos.2 hε)
  have hbdd : ∀ (j : Fin d) (c : ℝ) {f : Vec d → ℝ}, MemLp f 2 (volume.restrict (ball 0 R)) →
      MemLp (fun x => (a (ε⁻¹ • x) i j - c) * f x) 2 (volume.restrict (ball 0 R)) := by
    intro j c f hf
    refine hf.of_le_mul (c := Λ + |c|)
      ((((hA j).sub aestronglyMeasurable_const).restrict).mul hf.aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have h1 := abs_add_le (a (ε⁻¹ • x) i j) (-c)
    rw [abs_neg, ← sub_eq_add_neg] at h1
    linarith [a.abs_apply_le (ε⁻¹ • x) i j]
  have hcont : ∀ {h : Vec d → ℝ}, Continuous h → MemLp h 2 (volume.restrict (ball 0 R)) :=
    fun {h} hh => by
      have h1 := memLp_continuous_mul_ball (R := R) hh (memLp_const (1 : ℝ))
      simp only [mul_one] at h1
      exact h1
  have hD1 : ∀ j, Continuous (coordinateDerivative j (mollifierConv ε u)) := fun j => by
    rw [coordinateDerivative_mollifierConv_of_isH1Loc hε hu j]
    exact (contDiff_mollifiedPartial hε hu j).continuous
  have hD2 : ∀ j k, Continuous
      (coordinateDerivative j (coordinateDerivative k (mollifierConv ε u))) := fun j k => by
    rw [coordinateDerivative_coordinateDerivative_mollifierConv_of_hasWeakGradient hε hu.2 j k]
    exact continuous_coordinateDerivative ((contDiff_mollifiedPartial hε hu k).of_le (by simp)) j
  have hφ : ∀ k, MemLp (rescaledCorrector ε (D.φ (unitVector k))) 2
      (volume.restrict (ball 0 R)) := fun k =>
    (memLp_comp_inv_smul_ball' (fun R hR =>
      ((D.corrector_h1 _ (euclideanNorm_unitVector k)).1 R hR).1) hε hR).sub (memLp_const _)
  have hS : ∀ k j, MemLp (fun x => rescaledFluxCorrector ε (D.S (unitVector k)) x i j) 2
      (volume.restrict (ball 0 R)) := fun k j => by
    have e : (fun x => rescaledFluxCorrector ε (D.S (unitVector k)) x i j) =
        fun x => D.S (unitVector k) (ε⁻¹ • x) i j -
          ∫ y, heatKernel 0 ε⁻¹ y * D.S (unitVector k) y i j := by
      funext x
      simp only [rescaledFluxCorrector, Matrix.of_apply]
    rw [e]
    exact (memLp_comp_inv_smul_ball' (fun R hR =>
      ((D.flux_h1 _ (euclideanNorm_unitVector k) i j).1 R hR).1) hε hR).sub (memLp_const _)
  have hDu : ∀ j, MemLp (fun x => Du x j) 2 (volume.restrict (ball 0 R)) := fun j =>
    memLp_pi_iff.1 (hu.1 R hR).2 j
  have hT1 : MemLp (fun x => ∑ j : Fin d, (a (ε⁻¹ • x) i j - aBar i j) *
      (Du x j - coordinateDerivative j (mollifierConv ε u) x)) 2 (volume.restrict (ball 0 R)) :=
    memLp_finsetSum (f := fun j x => (a (ε⁻¹ • x) i j - aBar i j) *
      (Du x j - coordinateDerivative j (mollifierConv ε u) x)) _
      fun j _ => hbdd j _ ((hDu j).sub (hcont (hD1 j)))
  have hbr : ∀ j k, MemLp (fun x => -rescaledFluxCorrector ε (D.S (unitVector k)) x i j +
      a (ε⁻¹ • x) i j * rescaledCorrector ε (D.φ (unitVector k)) x) 2
      (volume.restrict (ball 0 R)) := fun j k => by
    have h1 := hbdd j 0 (hφ k)
    simp only [sub_zero] at h1
    exact (hS k j).neg.add h1
  have hT2 : MemLp (fun x => ∑ j : Fin d, ∑ k : Fin d,
      coordinateDerivative j (coordinateDerivative k (mollifierConv ε u)) x *
        (-rescaledFluxCorrector ε (D.S (unitVector k)) x i j +
          a (ε⁻¹ • x) i j * rescaledCorrector ε (D.φ (unitVector k)) x)) 2
      (volume.restrict (ball 0 R)) :=
    memLp_finsetSum (f := fun j x => ∑ k : Fin d,
      coordinateDerivative j (coordinateDerivative k (mollifierConv ε u)) x *
        (-rescaledFluxCorrector ε (D.S (unitVector k)) x i j +
          a (ε⁻¹ • x) i j * rescaledCorrector ε (D.φ (unitVector k)) x)) _ fun j _ =>
      memLp_finsetSum (f := fun k x =>
        coordinateDerivative j (coordinateDerivative k (mollifierConv ε u)) x *
          (-rescaledFluxCorrector ε (D.S (unitVector k)) x i j +
            a (ε⁻¹ • x) i j * rescaledCorrector ε (D.φ (unitVector k)) x)) _ fun k _ =>
        memLp_continuous_mul_ball (hD2 j k) (hbr j k)
  exact hT1.add (hT2.const_mul ε)

/-! ## Common facts -/

private theorem one_div_toReal_lt {p : ℝ} (hp : 2 < p) {q : ℝ≥0∞}
    (hq : ENNReal.ofReal p < q) : 1 / q.toReal < 1 / p := by
  have hp0 : 0 < p := by linarith
  by_cases htop : q = ⊤
  · rw [htop, ENNReal.toReal_top, div_zero]
    exact one_div_pos.2 hp0
  · exact one_div_lt_one_div_of_lt hp0 ((ENNReal.ofReal_lt_iff_lt_toReal hp0.le htop).1 hq)

/-! ## The forms at fixed `d` and `Λ` -/

/-- The stochastic input of Section 7.3 at fixed `d` and `Λ` (the body of
`section_7_3_stochastic_input_statement`). -/
def section73StochasticInputAt (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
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

/-- Proposition 7.17 as printed at fixed `d` and `Λ` (the body of
`proposition_7_17_random_statement`). -/
def proposition717RandomAt (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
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

/-- Lemma 7.18 as printed at fixed `d` and `Λ` (the body of `lemma_7_18_random_statement`). -/
def lemma718RandomAt (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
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

/-- Theorem 7.16 as printed at fixed `d` and `Λ` (the body of `theorem_7_16_random_statement`). -/
def theorem716RandomAt (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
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

theorem section_7_3_stochastic_input_statement_iff_forall :
    section_7_3_stochastic_input_statement ↔
      ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → section73StochasticInputAt d Λ :=
  Iff.rfl

theorem proposition_7_17_random_statement_iff_forall :
    proposition_7_17_random_statement ↔
      ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → proposition717RandomAt d Λ :=
  Iff.rfl

theorem lemma_7_18_random_statement_iff_forall :
    lemma_7_18_random_statement ↔ ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → lemma718RandomAt d Λ :=
  Iff.rfl

theorem theorem_7_16_random_statement_iff_forall :
    theorem_7_16_random_statement ↔ ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → theorem716RandomAt d Λ :=
  Iff.rfl

/-! ## The printed forms -/

/-- **Proposition 7.17**, the printed form (7.42)-(7.44), at fixed `d ≥ 2`, `Λ ≥ 1`, from the
deterministic form and the stochastic input: `Z_ε = C (1 + X_{ε,p'}(B_2 + B_1))`, `F = F^ε`, and
(7.43) is Lemma 6.7.

Difference of form: (6.25) "as explained in Remark 6.5" and (7.52) "as
in the proof of Lemma 6.13" bound the correctors of `a`; (6.25)/(7.52) from the joint input: correctors
are data in the model, so the bound comes with an a.s. choice (`section_7_3_stochastic_input_statement`). -/
theorem proposition717RandomAt_of_section73StochasticInputAt
    (hdet : proposition_7_17_statement) {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (h : section73StochasticInputAt d Λ) : proposition717RandomAt d Λ := by
  obtain ⟨δ, hδ, hin⟩ := h
  have h67s : lemma_6_7_statement := lemma_6_7
  obtain ⟨_, _, h67⟩ := h67s d hd
  refine ⟨δ, hδ, fun s α p q hs0 hs2 hα hα1 hp hpq => ?_⟩
  have hp' : 2 < lpTwoScaleExponent p q := two_lt_lpTwoScaleExponent hp hpq
  obtain ⟨C₁, hC₁, hdet⟩ := hdet d Λ α p q hd hα hα1 hp hpq (ball (0 : Vec d) 2) (isOpen_ball _ _)
    (isBounded_ball _ _)
  have hU : IsLipschitzDomain (Metric.ball (0 : Vec d) 1) :=
    isLipschitzDomain_of_convex Metric.isOpen_ball (Metric.nonempty_ball.2 one_pos)
      (convex_ball _ _) Metric.isBounded_ball
  obtain ⟨C₂, hC₂, hX⟩ := hin s (lpTwoScaleExponent p q) hs0 hs2 hp' (Metric.ball 0 1)
    (Metric.thickening 1 (ball (0 : Vec d) 2)) hU Metric.isBounded_ball
    (isBounded_ball _ _).thickening
  set s' := twoScaleIntegrabilityExponent d s δ
  have hs' : 0 < s' := twoScaleIntegrabilityExponent_pos hs0 hδ
  set K := 2 * 2 ^ s'⁻¹ * (1 / Real.log 2 ^ s'⁻¹ / min 1 (Real.sqrt (Real.log 2)) + C₂)
  refine ⟨C₁ * K, ?_, fun P hP => ?_⟩
  · have hκ : 0 < min 1 (Real.sqrt (Real.log 2)) :=
      lt_min one_pos (Real.sqrt_pos.2 (Real.log_pos one_lt_two))
    have hl : 0 < Real.log 2 ^ s'⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
    have h2s : 0 < (2 : ℝ) ^ s'⁻¹ := Real.rpow_pos_of_pos two_pos _
    positivity
  have := hP.1
  obtain ⟨X, Y, hXY, hae⟩ := hX P hP
  refine ⟨fun ε a => C₁ * (1 + max (X ε a) 0), fun ε hε0 hε1 => ?_, ?_⟩
  · have h1 := (osBound_one_add_posPart hs' (correctorSizeFactor_ge hε0 hε1)
      (hXY ε hε0 hε1).1).const_mul hC₁
    refine h1.mono_scale (le_of_eq ?_)
    ring
  · have hsym := homogenizedMatrix_symmetric_elliptic hΛ hP
    filter_upwards [hae] with a ⟨D, hD⟩
    refine ⟨D, fun ε hε0 hε1 u Du D2u hu hu2 => ?_⟩
    have hq2 : (2 : ℝ≥0∞) ≤ q :=
      (le_trans (by rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hp.le)
        hpq.le)
    have hH1 : IsH1Loc u Du := hu.isH1Loc hq2
    obtain ⟨hex, hdiv⟩ := h67 Λ a (homogenizedMatrix P) D ε hε0 u Du hH1
    refine ⟨twoScaleFlux a (homogenizedMatrix P) ε u Du D.φ D.S,
      fun R hR i => memLp_twoScaleFlux_apply_ball D hε0 hH1 hR i, hex,
      fun Dw hDw => (hdiv Dw hDw).1, ?_⟩
    have hXa := (hD ε hε0 hε1).1
    have hm : 0 ≤ max (X ε a) 0 := le_max_right _ _
    calc _ ≤ ENNReal.ofReal (C₁ * ε ^ α) *
          (1 + twoScaleXOn (Metric.thickening 1 (ball (0 : Vec d) 2)) ε
            (lpTwoScaleExponent p q) D.φ D.S) * sobolevOnePlusNorm α q u Du D2u :=
          hdet a (homogenizedMatrix P) hsym.1 hsym.2 D ε hε0 hε1 u Du D2u hu hu2
      _ ≤ ENNReal.ofReal (C₁ * ε ^ α) * (1 + ENNReal.ofReal (max (X ε a) 0)) *
          sobolevOnePlusNorm α q u Du D2u := by
          gcongr
          exact hXa.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      _ = ENNReal.ofReal (ε ^ α * (C₁ * (1 + max (X ε a) 0))) *
          sobolevOnePlusNorm α q u Du D2u := by
          congr 1
          rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm,
            ← ENNReal.ofReal_add zero_le_one hm,
            ← ENNReal.ofReal_mul (mul_nonneg hC₁.le (Real.rpow_nonneg hε0.le _))]
          congr 1
          ring

/-- **Lemma 7.18**, the printed form (7.46)-(7.48), at fixed `d ≥ 2`, from the deterministic
form and the stochastic input: `Z_ε` is `C` times the bound of the proof with the layer norms
`X¹_ε`, `X²_ε` of the input, for the exponent `γ` of Lemma 6.14 given by
`exists_lpBoundaryLayer_rate`.

Difference of form: (6.25) "as explained in Remark 6.5" and (7.52) "as
in the proof of Lemma 6.13" bound the correctors of `a`; (6.25)/(7.52) from the joint input: correctors
are data in the model, so the bound comes with an a.s. choice (`section_7_3_stochastic_input_statement`). -/
theorem lemma718RandomAt_of_section73StochasticInputAt
    (hdet : lemma_7_18_statement) {Λ : ℝ} (hd : 2 ≤ d)
    (h : section73StochasticInputAt d Λ) : lemma718RandomAt d Λ := by
  obtain ⟨δ, hδ, hin⟩ := h
  refine ⟨δ, hδ, fun s p q α β hs0 hs2 hp hpq hα hα1 hβ0 hβp hβ U hU hUb => ?_⟩
  have hq0 : 0 < q := by linarith
  have hpq' : ENNReal.ofReal p < ENNReal.ofReal q :=
    (ENNReal.ofReal_lt_ofReal_iff hq0).2 hpq
  have hqt : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  obtain ⟨γ, hγ0, hγq, hγα, K, hK, hrate⟩ := exists_lpBoundaryLayer_rate (d := d) hp
    (one_div_pos.2 hq0).le hα hβp hβ
  obtain ⟨C₁, hC₁, hdet⟩ := hdet d p α γ (ENNReal.ofReal q) hd hp hpq' hα hα1 hγ0
    (by rw [hqt]; exact hγq) hγα U hU hUb
  have hp' : 2 < lpTwoScaleExponent p (ENNReal.ofReal q) := two_lt_lpTwoScaleExponent hp hpq'
  obtain ⟨C₂, hC₂, hX⟩ := hin s _ hs0 hs2 hp' U U hU hUb hUb
  set s' := twoScaleIntegrabilityExponent d s δ
  have hs' : 0 < s' := twoScaleIntegrabilityExponent_pos hs0 hδ
  set κ := (2 * Real.exp 1 - 1) ^ s'⁻¹
  have hκ : 1 ≤ κ := Real.one_le_rpow (by linarith [Real.add_one_le_exp 1]) (by positivity)
  have h2s : 0 < (2 : ℝ) ^ s'⁻¹ := Real.rpow_pos_of_pos two_pos _
  refine ⟨C₁ * (2 * 2 ^ s'⁻¹ * (κ * C₂ * K)), by positivity, fun P hP => ?_⟩
  have := hP.1
  obtain ⟨X, Y, hXY, hae⟩ := hX P hP
  refine ⟨fun ε a => C₁ * (layerCoeffX d ε p q α γ * max (X ε a) 0 +
    layerCoeffY d ε p q γ * max (Y ε a) 0), fun ε hε0 hε1 => ?_, ?_⟩
  · have hYs := (hXY ε hε0 hε1).2.mono_exponent hs' (twoScaleIntegrabilityExponent_le hs2 hδ)
    have hcX := layerCoeffX_pos (d := d) (p := p) (q := q) (α := α) (γ := γ) hε0 hε1
    have hcY := layerCoeffY_pos (d := d) (p := p) (q := q) (γ := γ) hε0 hε1
    have h1 := (osBound_linear (hXY ε hε0 hε1).1 hYs hcX hcY).const_mul hC₁
    refine h1.mono_scale ?_
    have hr := hrate ε hε0 hε1
    have hcs := correctorSizeFactor_nonneg (d := d) (ε := ε)
    have hXc : layerCoeffX d ε p q α γ * (C₂ * correctorSizeFactor d ε) ≤
        κ * C₂ * (layerCoeffX d ε p q α γ * correctorSizeFactor d ε) := by
      have : 0 ≤ C₂ * (layerCoeffX d ε p q α γ * correctorSizeFactor d ε) := by positivity
      nlinarith
    have hYc : layerCoeffY d ε p q γ * (κ * C₂) = κ * C₂ * layerCoeffY d ε p q γ := by ring
    calc C₁ * (2 * 2 ^ s'⁻¹ * (layerCoeffX d ε p q α γ * (C₂ * correctorSizeFactor d ε) +
          layerCoeffY d ε p q γ * (κ * C₂)))
        ≤ C₁ * (2 * 2 ^ s'⁻¹ * (κ * C₂ * (layerCoeffX d ε p q α γ * correctorSizeFactor d ε +
          layerCoeffY d ε p q γ))) := by
          rw [hYc, mul_add (κ * C₂)]
          gcongr
      _ ≤ C₁ * (2 * 2 ^ s'⁻¹ * (κ * C₂ * (K * lpBoundaryLayerRate d p q α β ε))) := by
          gcongr
      _ = C₁ * (2 * 2 ^ s'⁻¹ * (κ * C₂ * K)) * lpBoundaryLayerRate d p q α β ε := by ring
  · filter_upwards [hae] with a ⟨D, hD⟩
    refine ⟨D, fun ε hε0 hε1 u Du D2u hu hu2 DT hDT => ?_⟩
    obtain ⟨-, hX1, -, hX2⟩ := hD ε hε0 hε1
    have hm1 : 0 ≤ max (X ε a) 0 := le_max_right _ _
    have hm2 : 0 ≤ max (Y ε a) 0 := le_max_right _ _
    have hcX := layerCoeffX_pos (d := d) (p := p) (q := q) (α := α) (γ := γ) hε0 hε1
    have hcY := layerCoeffY_pos (d := d) (p := p) (q := q) (γ := γ) hε0 hε1
    calc _ ≤ ENNReal.ofReal C₁ * lpBoundaryLayerZ U ε p (ENNReal.ofReal q) α γ D.φ D.Dφ *
          sobolevOnePlusNorm α (ENNReal.ofReal q) u Du D2u :=
          hdet Λ a (homogenizedMatrix P) D ε hε0 hε1 u Du D2u hu hu2 DT hDT
      _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal (layerCoeffX d ε p q α γ * max (X ε a) 0 +
          layerCoeffY d ε p q γ * max (Y ε a) 0) *
          sobolevOnePlusNorm α (ENNReal.ofReal q) u Du D2u := by
          gcongr
          unfold lpBoundaryLayerZ
          rw [hqt]
          exact lpBoundaryLayerBound_le_ofReal hε0 hε1 hm1 hm2
            (hX1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
            (hX2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      _ = _ := by
          rw [← ENNReal.ofReal_mul hC₁.le]

/-- **Theorem 7.16**, the printed form (7.39)-(7.41), at fixed `d ≥ 2`, `Λ > 1`, from the
deterministic form, the stochastic input and the existence of the scale: `Y_ε` is `C` times
`ε^α (1 + X_{ε,p'}(U + B_2)) + Z_ε`, with the bound of Lemma 7.18 run with `β = α ∧ 1/p`.

Difference of form: p. 299 "apply Proposition 7.17 and Lemma 7.18"; the two
printed random forms each give their own a.s. choice of correctors and the deterministic Theorem 7.16 needs one,
so the two printed random bounds are run on one choice `D` of the input and summed. -/
theorem theorem716RandomAt_of_section73StochasticInputAt_of_scale
    (hdet : theorem_7_16_statement) {Λ : ℝ} (hscale : boundaryLipschitzScaleAt d Λ)
    (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (h : section73StochasticInputAt d Λ) : theorem716RandomAt d Λ := by
  obtain ⟨δ, hδ, hin⟩ := h
  refine ⟨δ, hδ, fun s γU U hs0 hs2 hγU hγU1 hCk hUb => ?_⟩
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨CX, CL, hCX, hCL, hex⟩ := hscale (s * d / 2) γU U (by positivity)
    (by nlinarith) hγU hγU1 hCk hUb
  refine ⟨CX, CL, hCX, hCL, hex, fun α p q hα hα1 hp hpq => ?_⟩
  have hU : IsLipschitzDomain U := isLipschitzDomain_of_isCkAlphaDomain_one hCk
  have hqp := one_div_toReal_lt hp hpq
  have hq0 : 0 ≤ 1 / q.toReal := one_div_nonneg.2 ENNReal.toReal_nonneg
  have hβp : min α (1 / p) ≤ 1 / p := min_le_right _ _
  have hβ : min α (1 / p) < 1 / p + α - 1 / q.toReal := by
    have := min_le_left α (1 / p)
    linarith
  obtain ⟨γ, hγ0, hγq, hγα, KB, hKB, hrateB⟩ := exists_lpBoundaryLayer_rate (d := d) hp hq0
    hα hβp hβ
  obtain ⟨KD, hKD, hrateD⟩ := exists_lpDirichlet_rate (d := d) hp hqp
  obtain ⟨C₁, hC₁, hdet⟩ := hdet d Λ CL α γ p q hd hΛ hCL hα hα1 hp hpq hγ0 hγq hγα U hU hUb
  have hp' : 2 < lpTwoScaleExponent p q := two_lt_lpTwoScaleExponent hp hpq
  obtain ⟨C₂, hC₂, hX⟩ := hin s _ hs0 hs2 hp' U (Metric.thickening 2 U) hU hUb hUb.thickening
  set s' := twoScaleIntegrabilityExponent d s δ
  have hs' : 0 < s' := twoScaleIntegrabilityExponent_pos hs0 hδ
  set κ := (2 * Real.exp 1 - 1) ^ s'⁻¹
  have hκ : 1 ≤ κ := Real.one_le_rpow (by linarith [Real.add_one_le_exp 1]) (by positivity)
  have h2s : 0 < (2 : ℝ) ^ s'⁻¹ := Real.rpow_pos_of_pos two_pos _
  have hκ0 : 0 < min 1 (Real.sqrt (Real.log 2)) :=
    lt_min one_pos (Real.sqrt_pos.2 (Real.log_pos one_lt_two))
  have hl : 0 < Real.log 2 ^ s'⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  set K₀ := 2 * 2 ^ s'⁻¹ * (1 / Real.log 2 ^ s'⁻¹ / min 1 (Real.sqrt (Real.log 2)) + C₂)
  have hK₀ : 0 < K₀ := by positivity
  set M := K₀ + 2 * 2 ^ s'⁻¹ * (κ * C₂)
  have hM : 0 < M := by positivity
  refine ⟨C₁ * (2 * 2 ^ s'⁻¹ * (M * ((1 + KB) * KD))), by positivity, fun P hP => ?_⟩
  have := hP.1
  obtain ⟨X, Y, hXY, hae⟩ := hX P hP
  refine ⟨fun ε a => C₁ * (ε ^ α * (1 + max (X ε a) 0) +
    (layerCoeffX d ε p q.toReal α γ * max (X ε a) 0 +
      layerCoeffY d ε p q.toReal γ * max (Y ε a) 0)), fun ε hε0 hε1 => ?_, ?_⟩
  · have hYs := (hXY ε hε0 hε1).2.mono_exponent hs' (twoScaleIntegrabilityExponent_le hs2 hδ)
    have hcX := layerCoeffX_pos (d := d) (p := p) (q := q.toReal) (α := α) (γ := γ) hε0 hε1
    have hcY := layerCoeffY_pos (d := d) (p := p) (q := q.toReal) (γ := γ) hε0 hε1
    have hεα : 0 < ε ^ α := Real.rpow_pos_of_pos hε0 α
    have h1 := (osBound_one_add_posPart hs' (correctorSizeFactor_ge hε0 hε1)
      (hXY ε hε0 hε1).1).const_mul hεα
    have h2 := osBound_linear (hXY ε hε0 hε1).1 hYs hcX hcY
    have h3 := (osBound_add_le_sum h1 h2).const_mul hC₁
    refine h3.mono_scale ?_
    have hcs := correctorSizeFactor_nonneg (d := d) (ε := ε)
    have hrB := hrateB ε hε0 hε1
    have hrD := hrateD ε hε0 hε1
    have hB0 := lpBoundaryLayerRate_nonneg (d := d) (p := p) (q := q.toReal) (α := α)
      (β := min α (1 / p)) hε0
    set cX := layerCoeffX d ε p q.toReal α γ
    set cY := layerCoeffY d ε p q.toReal γ
    set cs := correctorSizeFactor d ε
    set rB := lpBoundaryLayerRate d p q.toReal α (min α (1 / p)) ε
    set rD := lpDirichletTwoScaleRate d p α ε
    -- the scale of the sum, bounded by `M (ε^α cs + cX cs + cY)`
    have hsum : ε ^ α * (K₀ * cs) + 2 * 2 ^ s'⁻¹ * (cX * (C₂ * cs) + cY * (κ * C₂)) ≤
        M * (ε ^ α * cs + (cX * cs + cY)) := by
      have hq1 : 0 ≤ 2 * 2 ^ s'⁻¹ * (κ * C₂) := by positivity
      have hQ : (0 : ℝ) < 2 * 2 ^ s'⁻¹ := by positivity
      have hcX0 : 0 ≤ C₂ * (cX * cs) := by positivity
      have ea : cX * (C₂ * cs) ≤ κ * C₂ * (cX * cs) := by
        calc cX * (C₂ * cs) = C₂ * (cX * cs) * 1 := by ring
          _ ≤ C₂ * (cX * cs) * κ := mul_le_mul_of_nonneg_left hκ hcX0
          _ = κ * C₂ * (cX * cs) := by ring
      have eb : cX * (C₂ * cs) + cY * (κ * C₂) ≤ κ * C₂ * (cX * cs + cY) := by
        have : cY * (κ * C₂) = κ * C₂ * cY := by ring
        rw [this, mul_add]
        linarith
      have e1 : 2 * 2 ^ s'⁻¹ * (cX * (C₂ * cs) + cY * (κ * C₂)) ≤
          2 * 2 ^ s'⁻¹ * (κ * C₂) * (cX * cs + cY) := by
        rw [mul_assoc (2 * 2 ^ s'⁻¹)]
        exact mul_le_mul_of_nonneg_left eb hQ.le
      have e2 : 0 ≤ ε ^ α * cs := by positivity
      have e3 : 0 ≤ cX * cs + cY := by positivity
      have f1 : K₀ * (ε ^ α * cs) ≤ M * (ε ^ α * cs) :=
        mul_le_mul_of_nonneg_right (by simp only [M]; linarith [hq1]) e2
      have f2 : 2 * 2 ^ s'⁻¹ * (κ * C₂) * (cX * cs + cY) ≤ M * (cX * cs + cY) :=
        mul_le_mul_of_nonneg_right (by simp only [M]; linarith [hK₀]) e3
      have f3 : ε ^ α * (K₀ * cs) = K₀ * (ε ^ α * cs) := by ring
      have f4 : M * (ε ^ α * cs + (cX * cs + cY)) = M * (ε ^ α * cs) + M * (cX * cs + cY) := by
        ring
      rw [f3, f4]
      linarith
    have hrates : ε ^ α * cs + (cX * cs + cY) ≤ (1 + KB) * KD * rD := by
      have e2 : 0 ≤ KB * (ε ^ α * cs) := by positivity
      have g1 : (1 + KB) * (ε ^ α * cs + rB) ≤ (1 + KB) * (KD * rD) :=
        mul_le_mul_of_nonneg_left hrD (by positivity)
      have g2 : (1 + KB) * (ε ^ α * cs + rB) = ε ^ α * cs + KB * rB + (KB * (ε ^ α * cs) + rB) := by
        ring
      have g3 : (1 + KB) * (KD * rD) = (1 + KB) * KD * rD := by ring
      linarith
    calc C₁ * (2 * 2 ^ s'⁻¹ * (ε ^ α * (K₀ * cs) +
          2 * 2 ^ s'⁻¹ * (cX * (C₂ * cs) + cY * (κ * C₂))))
        ≤ C₁ * (2 * 2 ^ s'⁻¹ * (M * ((1 + KB) * KD * rD))) := by
          gcongr
          exact hsum.trans (mul_le_mul_of_nonneg_left hrates hM.le)
      _ = C₁ * (2 * 2 ^ s'⁻¹ * (M * ((1 + KB) * KD))) * rD := by ring
  · intro Xs hXs
    have hsym := homogenizedMatrix_symmetric_elliptic hΛ hP
    filter_upwards [hae] with a ⟨D, hD⟩
    refine ⟨D, fun ε hε0 hε1 hLip hBLip u Du D2u hu hu2 uε gε hH01 hdiv Dw hDw => ?_⟩
    obtain ⟨hV, hX1, -, hX2⟩ := hD ε hε0 hε1
    obtain ⟨-, -, hge, hlip⟩ := hXs.1 ε hε0 hε1
    have hρ : ∀ x, ε ≤ ε * Xs ε a (ε⁻¹ • x) := fun x =>
      le_mul_of_one_le_right hε0.le (hge a _)
    have hρlip : ∀ x y, |ε * Xs ε a (ε⁻¹ • x) - ε * Xs ε a (ε⁻¹ • y)| ≤
        2 * euclideanNorm (x - y) := fun x y => by
      calc |ε * Xs ε a (ε⁻¹ • x) - ε * Xs ε a (ε⁻¹ • y)|
          = ε * |Xs ε a (ε⁻¹ • x) - Xs ε a (ε⁻¹ • y)| := by
            rw [← mul_sub, abs_mul, abs_of_pos hε0]
        _ ≤ ε * (2 * euclideanNorm (ε⁻¹ • x - ε⁻¹ • y)) := by
            gcongr
            exact hlip a _ _
        _ = 2 * euclideanNorm (x - y) := by
            rw [← smul_sub, euclideanNorm_smul_of_zero_le _ (inv_nonneg.2 hε0.le)]
            field_simp
    have hm1 : 0 ≤ max (X ε a) 0 := le_max_right _ _
    have hm2 : 0 ≤ max (Y ε a) 0 := le_max_right _ _
    have hcX := layerCoeffX_pos (d := d) (p := p) (q := q.toReal) (α := α) (γ := γ) hε0 hε1
    have hcY := layerCoeffY_pos (d := d) (p := p) (q := q.toReal) (γ := γ) hε0 hε1
    have hεα : 0 < ε ^ α := Real.rpow_pos_of_pos hε0 α
    have hY : lpDirichletTwoScaleY U ε p q α γ D.φ D.Dφ D.S ≤
        ENNReal.ofReal (ε ^ α * (1 + max (X ε a) 0) +
          (layerCoeffX d ε p q.toReal α γ * max (X ε a) 0 +
            layerCoeffY d ε p q.toReal γ * max (Y ε a) 0)) := by
      unfold lpDirichletTwoScaleY lpBoundaryLayerZ
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hεα.le,
        ENNReal.ofReal_add zero_le_one hm1, ENNReal.ofReal_one]
      gcongr
      · exact hV.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      · exact lpBoundaryLayerBound_le_ofReal hε0 hε1 hm1 hm2
          (hX1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
          (hX2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    calc _ ≤ ENNReal.ofReal C₁ * lpDirichletTwoScaleY U ε p q α γ D.φ D.Dφ D.S *
          sobolevOnePlusNorm α q u Du D2u :=
          hdet a (homogenizedMatrix P) hsym.1 hsym.2 D ε hε0 hε1 _ hρ hρlip hLip hBLip u Du D2u
            hu hu2 uε gε hH01 hdiv Dw hDw
      _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal (ε ^ α * (1 + max (X ε a) 0) +
            (layerCoeffX d ε p q.toReal α γ * max (X ε a) 0 +
              layerCoeffY d ε p q.toReal γ * max (Y ε a) 0)) *
            sobolevOnePlusNorm α q u Du D2u := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul hC₁.le]

/-- The original formulation with the strict ellipticity bound. -/
theorem theorem716RandomAt_of_section73StochasticInputAt
    (hdet : theorem_7_16_statement) (hscale : boundaryLipschitzScale_exists_statement)
    {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (h : section73StochasticInputAt d Λ) : theorem716RandomAt d Λ :=
  theorem716RandomAt_of_section73StochasticInputAt_of_scale hdet
    (fun s γ U hs hsd hγ hγ1 hU hUb => hscale d Λ s γ U hd hΛ hs hsd hγ hγ1 hU hUb)
    hd hΛ.le h

/-! ## The statements -/

/-- **Proposition 7.17** as printed (`proposition_7_17_random_statement`), from the deterministic
form and the stochastic input of Section 7.3. -/
theorem proposition_7_17_random_of (h : proposition_7_17_statement)
    (hs : section_7_3_stochastic_input_statement) : proposition_7_17_random_statement :=
  fun d Λ hd hΛ => proposition717RandomAt_of_section73StochasticInputAt h hd hΛ (hs d Λ hd hΛ)

/-- **Lemma 7.18** as printed (`lemma_7_18_random_statement`), from the deterministic form and
the stochastic input of Section 7.3. -/
theorem lemma_7_18_random_of (h : lemma_7_18_statement)
    (hs : section_7_3_stochastic_input_statement) : lemma_7_18_random_statement :=
  fun d Λ hd hΛ => lemma718RandomAt_of_section73StochasticInputAt h hd (hs d Λ hd hΛ)

/-- **Theorem 7.16** as printed (`theorem_7_16_random_statement`), from the deterministic form,
the stochastic input of Section 7.3 and the existence of the scale. -/
theorem theorem_7_16_random_of (h : theorem_7_16_statement)
    (hs : section_7_3_stochastic_input_statement)
    (hscale : boundaryLipschitzScale_exists_statement) : theorem_7_16_random_statement :=
  fun d Λ hd hΛ =>
    theorem716RandomAt_of_section73StochasticInputAt h hscale hd hΛ (hs d Λ hd hΛ.le)

/-- The random form with the weak ellipticity bound, from the same deterministic and stochastic
inputs and an available boundary scale. -/
theorem theorem_7_16_random_of_inputs_of_one_le (h : theorem_7_16_statement)
    (hs : section_7_3_stochastic_input_statement)
    (hscale : boundaryLipschitzScale_exists_statement_of_one_le) :
    theorem_7_16_random_statement_of_one_le :=
  fun d Λ hd hΛ => theorem716RandomAt_of_section73StochasticInputAt_of_scale h
    (fun s γ U hs hsd hγ hγ1 hU hUb => hscale d Λ s γ U hd hΛ hs hsd hγ hγ1 hU hUb)
    hd hΛ (hs d Λ hd hΛ)

end QSH
