import QuantitativeStochasticHomogenization.Ch06.Sec02.FracPoincare
import QuantitativeStochasticHomogenization.Ch06.Sec02.MollifierConv

/-!
# Section 6.2: the first bound (6.31) of Lemma 6.8

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.2, proof of Lemma 6.8, first step.

For `0 < α ≤ 1`, `1 ≤ q ≤ p ≤ ∞`, a bounded open set `U`, `ε > 0` and `g ∈ L^p(U + 3ε □₀)` (with a
weak gradient there if `α = 1`),
`‖g - ζ_ε ∗ g‖_{L^q(U)} ≤ C |U|^{1/q - 1/p} ε^α [g]_{W^{α,p}(U + 3ε □₀)}`
(`lemma_6_8_first`, the first conjunct of `lemma_6_8_statement`).

The route is the one of the print: `g - ζ_ε ∗ g = (g - (g)_Q) + ((g)_Q - ζ_ε ∗ g)` on the piece
`U ∩ (z + ε' □₀)` of a cut of `U` into cubes, where `Q ⊇ ball (x, ε)` is a cube around the piece and
`(g)_Q` its mean (`eLpNorm_sub_mollifierConv_le_of_cube`: the second term is
`ζ_ε ∗ (1_Q ((g)_Q - g))`, bounded by Young's inequality `eLpNorm_mollifierConv_le_of_one_le`, which
gives the printed constant `2`), then the Poincaré inequality on
`Q` (`exists_eLpNorm_sub_setAverage_cube_le`), the sum over the cubes with the overlap bound
(`tsum_eLpNorm_sub_setAverage_cube_rpow_le`), and Hölder for `q ≤ p` on `U`.

The cut uses the lattice of mesh `ε' = ε / 2` and the cubes `Q = z + 5 ε' □₀ = z + (5/2) ε □₀` for
`z ∈ ε' ℤ^d ∩ (U + ε' □₀)`: for `x ∈ z + ε' □₀` the ball `B_ε(x)` lies in `Q`, and `Q ⊆
U + (ε' + 5 ε') □₀ = U + 3 ε □₀`. (With the mesh `ε` of the print the cubes `z + 2 ε □₀` would only
lie in `U + 4 ε □₀`.)
-/

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary facts -/

/-- The cube thickening of a bounded set is bounded. -/
theorem isBounded_cubeThickening {U : Set (Vec d)} (hU : Bornology.IsBounded U) (r : ℝ) :
    Bornology.IsBounded (cubeThickening U r) := by
  obtain ⟨R, hR⟩ := hU.subset_closedBall (0 : Vec d)
  refine (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := R + |r|)).subset ?_
  rintro x ⟨y, hy, hxy⟩
  have hy' := hR hy
  rw [Metric.mem_closedBall, dist_zero_right] at hy' ⊢
  have hR0 : 0 ≤ R := (norm_nonneg y).trans hy'
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have h1 : ‖y i‖ ≤ R := (norm_le_pi_norm y i).trans hy'
  have h2 : |x i - y i| < r / 2 := hxy i
  rw [Real.norm_eq_abs] at h1 ⊢
  calc |x i| = |(x i - y i) + y i| := by rw [sub_add_cancel]
    _ ≤ |x i - y i| + |y i| := abs_add_le _ _
    _ ≤ R + |r| := by
      have := le_abs_self r
      have := abs_nonneg r
      linarith

/-- `0 ≤ 1 / p ≤ 1` for the exponent `1 / p.toReal` (also for `p = ∞`). -/
theorem one_div_toReal_mem {p : ℝ≥0∞} (hp : 1 ≤ p) :
    0 ≤ 1 / p.toReal ∧ 1 / p.toReal ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp
  · have h : (1 : ℝ) ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
    rw [div_le_one (by linarith)]
    exact h

/-- The Hölder exponent `1 / q - 1 / p` is nonnegative for `q ≤ p`. -/
theorem one_div_toReal_sub_nonneg {q p : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p) :
    0 ≤ 1 / q.toReal - 1 / p.toReal := by
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp only [ENNReal.toReal_top, div_zero, sub_zero]
    positivity
  · have hqt : q ≠ ⊤ := ne_top_of_le_ne_top hpt hqp
    have h1 : (1 : ℝ) ≤ q.toReal := by simpa using ENNReal.toReal_mono hqt hq
    have h2 : q.toReal ≤ p.toReal := ENNReal.toReal_mono hpt hqp
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by linarith) h2

/-- From `X^t ≤ N Y^t` with `N ≥ 1`, `t ≥ 1`, to `X ≤ N Y`. -/
theorem le_mul_of_rpow_le_mul {X Y N : ℝ≥0∞} {t : ℝ} (ht : 1 ≤ t) (hN : 1 ≤ N)
    (h : X ^ t ≤ N * Y ^ t) : X ≤ N * Y := by
  have ht0 : 0 < t := by linarith
  have h1 : N ≤ N ^ t := by
    simpa using ENNReal.rpow_le_rpow_of_exponent_le hN ht
  have h2 : X ^ t ≤ (N * Y) ^ t :=
    calc X ^ t ≤ N * Y ^ t := h
      _ ≤ N ^ t * Y ^ t := by gcongr
      _ = (N * Y) ^ t := (ENNReal.mul_rpow_of_nonneg _ _ ht0.le).symm
  exact (ENNReal.rpow_le_rpow_iff ht0).1 h2

/-! ## The mollification near a cube -/

/-- The mollification of a measurable function is measurable. -/
theorem aestronglyMeasurable_mollifierConv_volume {ε : ℝ} {h : Vec d → ℝ}
    (hh : AEStronglyMeasurable h volume) : AEStronglyMeasurable (mollifierConv ε h) volume := by
  have hk : Continuous (fun z : Vec d × Vec d => scaledMollifier ε (z.1 - z.2)) :=
    (contDiff_scaledMollifier (ε := ε)).continuous.comp (continuous_fst.sub continuous_snd)
  have hF : AEStronglyMeasurable (fun z : Vec d × Vec d => scaledMollifier ε (z.1 - z.2) * h z.2)
      ((volume : Measure (Vec d)).prod volume) :=
    hk.aestronglyMeasurable.mul hh.comp_snd
  exact hF.integral_prod_right'

/-- `∫⁻ ζ_ε (x - y) dy = 1`. -/
theorem lintegral_ofReal_scaledMollifier_sub {ε : ℝ} (hε : 0 < ε) (x : Vec d) :
    ∫⁻ y, ENNReal.ofReal (scaledMollifier ε (x - y)) = 1 := by
  rw [lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (scaledMollifier ε z)) x,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_scaledMollifier hε)
      (Eventually.of_forall fun z => scaledMollifier_nonneg hε z), integral_scaledMollifier hε,
    ENNReal.ofReal_one]

/-- **Young's inequality for `ζ_ε`, lower integral form**: for `t ≥ 1`,
`∫ |ζ_ε ∗ h|^t ≤ ∫ |h|^t` (Hölder for the unit mass `ζ_ε(x - ·)`, then Tonelli). -/
theorem lintegral_enorm_mollifierConv_rpow_le_of_one_le {ε : ℝ} (hε : 0 < ε) {h : Vec d → ℝ}
    (hh : AEStronglyMeasurable h volume) {t : ℝ} (ht : 1 ≤ t) :
    ∫⁻ x, ‖mollifierConv ε h x‖ₑ ^ t ≤ ∫⁻ y, ‖h y‖ₑ ^ t := by
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  set k : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (scaledMollifier ε z) with hk_def
  have hk : Measurable k :=
    ENNReal.measurable_ofReal.comp (contDiff_scaledMollifier (ε := ε)).continuous.measurable
  have hmass : ∫⁻ z, k z = 1 := by
    rw [hk_def, ← ofReal_integral_eq_lintegral_ofReal (integrable_scaledMollifier hε)
      (Eventually.of_forall fun z => scaledMollifier_nonneg hε z), integral_scaledMollifier hε,
      ENNReal.ofReal_one]
  obtain ⟨G, hGm, hFG⟩ := hh.enorm
  have hG : ∀ᵐ y ∂(volume : Measure (Vec d)), ‖h y‖ₑ = G y := hFG
  have hkx : ∀ x : Vec d, Measurable fun y => k (x - y) := fun x =>
    hk.comp (measurable_const.sub measurable_id)
  have hpt1 : ∀ x, ‖mollifierConv ε h x‖ₑ ≤ ∫⁻ y, k (x - y) * G y := by
    intro x
    refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
    refine lintegral_congr_ae (hG.mono fun y hy => ?_)
    show ‖scaledMollifier ε (x - y) * h y‖ₑ = k (x - y) * G y
    rw [enorm_mul, Real.enorm_eq_ofReal (scaledMollifier_nonneg hε _), hy]
  have hpt2 : ∀ x, (∫⁻ y, k (x - y) * G y) ^ t ≤ ∫⁻ y, k (x - y) * G y ^ t := by
    intro x
    have hmx : ∫⁻ y, k (x - y) = 1 := by
      rw [lintegral_sub_left_eq_self k x, hmass]
    have hpt : ∀ y, k (x - y) ^ (1 - 1 / t) * (k (x - y) * G y ^ t) ^ (1 / t) =
        k (x - y) * G y := by
      intro y
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel ht0.ne', ENNReal.rpow_one, ← mul_assoc,
        ← ENNReal.rpow_add_of_nonneg _ _ (by rw [sub_nonneg]; exact (div_le_one ht0).2 ht)
          (by positivity), sub_add_cancel, ENNReal.rpow_one]
    have hH : ∫⁻ y, k (x - y) ^ (1 - 1 / t) * (k (x - y) * G y ^ t) ^ (1 / t) ≤
        (∫⁻ y, k (x - y)) ^ (1 - 1 / t) * (∫⁻ y, k (x - y) * G y ^ t) ^ (1 / t) :=
      ENNReal.lintegral_mul_norm_pow_le (μ := volume) (hkx x).aemeasurable
        ((hkx x).mul (hGm.pow_const t)).aemeasurable
        (by rw [sub_nonneg]; exact (div_le_one ht0).2 ht) (by positivity) (by ring)
    rw [lintegral_congr hpt, hmx, ENNReal.one_rpow, one_mul] at hH
    calc (∫⁻ y, k (x - y) * G y) ^ t
        ≤ ((∫⁻ y, k (x - y) * G y ^ t) ^ (1 / t)) ^ t :=
          ENNReal.rpow_le_rpow hH ht0.le
      _ = ∫⁻ y, k (x - y) * G y ^ t := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel ht0.ne', ENNReal.rpow_one]
  have hjoint : Measurable (Function.uncurry fun x y : Vec d => k (x - y) * G y ^ t) :=
    (hk.comp (measurable_fst.sub measurable_snd)).mul ((hGm.comp measurable_snd).pow_const t)
  calc ∫⁻ x, ‖mollifierConv ε h x‖ₑ ^ t
      ≤ ∫⁻ x, ∫⁻ y, k (x - y) * G y ^ t :=
        lintegral_mono fun x => (ENNReal.rpow_le_rpow (hpt1 x) ht0.le).trans (hpt2 x)
    _ = ∫⁻ y, ∫⁻ x, k (x - y) * G y ^ t := lintegral_lintegral_swap hjoint.aemeasurable
    _ = ∫⁻ y, G y ^ t := by
        refine lintegral_congr fun y => ?_
        rw [lintegral_mul_const _
            (show Measurable fun x : Vec d => k (x - y) from hk.comp (measurable_id.sub_const y)),
          lintegral_sub_right_eq_self k y, hmass, one_mul]
    _ = ∫⁻ y, ‖h y‖ₑ ^ t := lintegral_congr_ae (hG.mono fun y hy => by
        show G y ^ t = ‖h y‖ₑ ^ t
        rw [hy])

/-- **Young's inequality for `ζ_ε`** ("the convolution contracts `L^p` norms", AKM 15906-15907):
`‖ζ_ε ∗ h‖_{L^p} ≤ ‖ζ_ε‖_{L¹} ‖h‖_{L^p} = ‖h‖_{L^p}`, `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_mollifierConv_le_of_one_le {ε : ℝ} (hε : 0 < ε) {h : Vec d → ℝ}
    (hh : AEStronglyMeasurable h volume) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (mollifierConv ε h) p volume ≤ eLpNorm h p volume := by
  by_cases hpt : p = ⊤
  · subst hpt
    rw [eLpNorm_exponent_top (aestronglyMeasurable_mollifierConv_volume hh),
      eLpNorm_exponent_top hh]
    refine essSup_le_of_ae_le _ (Eventually.of_forall fun x => ?_)
    have hb := enorm_ae_le_eLpNormEssSup h volume
    have hkm : Measurable fun y : Vec d => ENNReal.ofReal (scaledMollifier ε (x - y)) :=
      ENNReal.measurable_ofReal.comp
        ((contDiff_scaledMollifier (ε := ε)).continuous.measurable.comp
          (measurable_const.sub measurable_id))
    show ‖mollifierConv ε h x‖ₑ ≤ eLpNormEssSup h volume
    calc ‖mollifierConv ε h x‖ₑ
        ≤ ∫⁻ y, ENNReal.ofReal (scaledMollifier ε (x - y)) * ‖h y‖ₑ := by
          refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun y => ?_)
          rw [enorm_mul, Real.enorm_eq_ofReal (scaledMollifier_nonneg hε _)]
      _ ≤ ∫⁻ y, ENNReal.ofReal (scaledMollifier ε (x - y)) * eLpNormEssSup h volume :=
          lintegral_mono_ae (hb.mono fun y hy => mul_le_mul' le_rfl hy)
      _ = eLpNormEssSup h volume := by
          rw [lintegral_mul_const _ hkm, lintegral_ofReal_scaledMollifier_sub hε x, one_mul]
  · have ht1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
    have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt
        (aestronglyMeasurable_mollifierConv_volume hh),
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hh]
    exact ENNReal.rpow_le_rpow (lintegral_enorm_mollifierConv_rpow_le_of_one_le hε hh ht1)
      (by have : 0 < p.toReal := by linarith
          positivity)

/-- **`g - ζ_ε ∗ g` on a piece `W` of a cube `Q`** (AKM 15906-15910): if `W ⊆ Q = cube c s` and
the Euclidean ball of radius `ε` around every point of `W` lies in `Q`, then
`‖g - ζ_ε ∗ g‖_{L^p(W)} ≤ 2 ‖g - (g)_Q‖_{L^p(Q)}`, `1 ≤ p ≤ ∞`. As printed: since
`(a ∗ ζ_ε) = a` for a constant `a`, `ζ_ε ∗ g - (g)_Q = ζ_ε ∗ (1_Q (g - (g)_Q))` on `W`, and the
convolution contracts `L^p` norms (`eLpNorm_mollifierConv_le_of_one_le`). -/
theorem eLpNorm_sub_mollifierConv_le_of_cube {ε s : ℝ} (hε : 0 < ε) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {c : Vec d} {W : Set (Vec d)} (hW : MeasurableSet W) (hWQ : W ⊆ cube c s)
    (hball : ∀ x ∈ W, ∀ y ∈ ball x ε, y ∈ cube c s) {g : Vec d → ℝ}
    (hg : MemLp g p (volume.restrict (cube c s))) :
    eLpNorm (fun x => g x - mollifierConv ε g x) p (volume.restrict W) ≤
      2 * eLpNorm (fun x => g x - ⨍ y in cube c s, g y) p (volume.restrict (cube c s)) := by
  have hQm : MeasurableSet (cube c s) := measurableSet_cube_eq c s
  have : IsFiniteMeasure (volume.restrict (cube c s)) := isFiniteMeasure_restrict_cube c s
  have hgi : IntegrableOn g (cube c s) := hg.integrable hp
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ⨍ y in cube c s, g y := ⟨_, rfl⟩
  rw [← hm]
  have hgm : AEStronglyMeasurable (fun y => g y - m) (volume.restrict (cube c s)) :=
    hg.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hhm : AEStronglyMeasurable ((cube c s).indicator (fun y => g y - m)) volume :=
    (aestronglyMeasurable_indicator_iff hQm).2 hgm
  -- `ζ_ε ∗ g - (g)_Q = ζ_ε ∗ (1_Q (g - (g)_Q))` on `W`
  have hconv : ∀ x ∈ W, g x - mollifierConv ε g x =
      ((fun y => g y - m) - mollifierConv ε ((cube c s).indicator (fun y => g y - m))) x := by
    intro x hx
    have h1 := sub_mollifierConv_eq hε (hgi.mono_set (hball x hx)) m
    have h2 : mollifierConv ε ((cube c s).indicator (fun y => g y - m)) x =
        -∫ y, scaledMollifier ε (x - y) * (m - g y) := by
      rw [mollifierConv, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      show scaledMollifier ε (x - y) * (cube c s).indicator (fun y => g y - m) y =
        -(scaledMollifier ε (x - y) * (m - g y))
      by_cases hy : y ∈ cube c s
      · rw [Set.indicator_of_mem hy]
        ring
      · have h3 : ε ≤ euclideanNorm (y - x) := not_lt.1 fun h' => hy (hball x hx y h')
        rw [scaledMollifier_sub_eq_zero_of_le hε h3]
        ring
    rw [Pi.sub_apply, h2, ← h1]
    ring
  calc eLpNorm (fun x => g x - mollifierConv ε g x) p (volume.restrict W)
      = eLpNorm ((fun y => g y - m) -
          mollifierConv ε ((cube c s).indicator (fun y => g y - m))) p (volume.restrict W) :=
        eLpNorm_congr_ae ((ae_restrict_iff' hW).2 (Eventually.of_forall hconv))
    _ ≤ eLpNorm (fun y => g y - m) p (volume.restrict W) +
        eLpNorm (mollifierConv ε ((cube c s).indicator (fun y => g y - m))) p
          (volume.restrict W) := eLpNorm_sub_le hp
    _ ≤ eLpNorm (fun y => g y - m) p (volume.restrict (cube c s)) +
        eLpNorm ((cube c s).indicator (fun y => g y - m)) p volume :=
        add_le_add (eLpNorm_mono_measure _ (Measure.restrict_mono hWQ le_rfl))
          ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
            (eLpNorm_mollifierConv_le_of_one_le hε hhm hp))
    _ = 2 * eLpNorm (fun y => g y - m) p (volume.restrict (cube c s)) := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hQm, two_mul]

/-! ## Measurability of `g - ζ_ε ∗ g` -/

/-- `g - ζ_ε ∗ g` is measurable on `U` for `g ∈ L^p(U + 3ε □₀)`. -/
theorem aestronglyMeasurable_sub_mollifierConv {U : Set (Vec d)} (hU : IsOpen U)
    (hUb : Bornology.IsBounded U) {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {g : Vec d → ℝ} (hg : MemLp g p (volume.restrict (cubeThickening U (3 * ε)))) :
    AEStronglyMeasurable (fun x => g x - mollifierConv ε g x) (volume.restrict U) := by
  have hV : IsOpen (cubeThickening U (3 * ε)) := isOpen_cubeThickening _ _
  have hVb := isBounded_cubeThickening hUb (3 * ε)
  have : IsFiniteMeasure (volume.restrict (cubeThickening U (3 * ε))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hVb.measure_lt_top⟩
  have hint : IntegrableOn g (cubeThickening U (3 * ε)) := hg.integrable hp
  have hloc : LocallyIntegrableOn g (cubeThickening U (3 * ε)) volume :=
    hint.locallyIntegrableOn
  have hcont : ContinuousOn (mollifierConv ε g) U := fun x hx =>
    (contDiffAt_mollifierConv_of_locallyIntegrableOn hε hV hloc (x := x) (fun y hy =>
      ⟨x, hx, fun i => by
        have h1 : ‖(y - x) i‖ ≤ euclideanNorm (y - x) :=
          (norm_le_pi_norm (y - x) i).trans (mollifier_norm_le_euclideanNorm _)
        rw [Pi.sub_apply, Real.norm_eq_abs] at h1
        linarith⟩)).continuousAt.continuousWithinAt
  have hUV : U ⊆ cubeThickening U (3 * ε) := subset_cubeThickening (by positivity)
  exact (hg.aestronglyMeasurable.mono_measure (Measure.restrict_mono hUV le_rfl)).sub
    (hcont.aestronglyMeasurable hU.measurableSet)

/-! ## One cube of the cut -/

/-- The estimate on one piece `U ∩ (z + ε' □₀)` of the cut, `ε' = ε / 2`, `z = ε' n`: the cube
`z + 5 ε' □₀` contains the `ε`-ball around every point of the piece. -/
theorem eLpNorm_sub_mollifierConv_le_lattice_cube {U : Set (Vec d)} (hU : IsOpen U) {ε : ℝ}
    (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 ≤ p) {g : Vec d → ℝ} (n : LatticeIndex d)
    (hg : MemLp g p (volume.restrict (cube ((ε / 2) • latticeShift n) (5 * (ε / 2))))) :
    eLpNorm (fun x => g x - mollifierConv ε g x) p
        (volume.restrict (U ∩ cube ((ε / 2) • latticeShift n) (ε / 2))) ≤
      ENNReal.ofReal (2 : ℝ) *
        eLpNorm (fun x => g x - ⨍ y in cube ((ε / 2) • latticeShift n) (5 * (ε / 2)), g y) p
          (volume.restrict (cube ((ε / 2) • latticeShift n) (5 * (ε / 2)))) := by
  have hW : MeasurableSet (U ∩ cube ((ε / 2) • latticeShift n) (ε / 2)) :=
    hU.measurableSet.inter (measurableSet_cube_eq _ _)
  have hWQ : U ∩ cube ((ε / 2) • latticeShift n) (ε / 2) ⊆
      cube ((ε / 2) • latticeShift n) (5 * (ε / 2)) :=
    Set.inter_subset_right.trans (cube_subset_cube_of_le _ (by linarith))
  have hball : ∀ x ∈ U ∩ cube ((ε / 2) • latticeShift n) (ε / 2), ∀ y ∈ ball x ε,
      y ∈ cube ((ε / 2) • latticeShift n) (5 * (ε / 2)) := by
    intro x hx y hy i
    have h1 : |x i - ((ε / 2) • latticeShift n) i| < ε / 2 / 2 := hx.2 i
    have h2 : |y i - x i| < ε := by
      have h3 : ‖(y - x) i‖ ≤ euclideanNorm (y - x) :=
        (norm_le_pi_norm (y - x) i).trans (mollifier_norm_le_euclideanNorm _)
      rw [Pi.sub_apply, Real.norm_eq_abs] at h3
      exact h3.trans_lt hy
    calc |y i - ((ε / 2) • latticeShift n) i|
        ≤ |y i - x i| + |x i - ((ε / 2) • latticeShift n) i| := abs_sub_le _ _ _
      _ < ε + ε / 2 / 2 := add_lt_add h2 h1
      _ = 5 * (ε / 2) / 2 := by ring
  rw [ENNReal.ofReal_ofNat]
  exact eLpNorm_sub_mollifierConv_le_of_cube hε (s := 5 * (ε / 2)) hp hW hWQ hball hg

/-! ## The first bound of Lemma 6.8 for one exponent -/

/-- (6.31) for `q = p`: `‖g - ζ_ε ∗ g‖_{L^p(U)} ≤ C ε^α [g]_{W^{α,p}(U + 3ε □₀)}`, `1 ≤ p ≤ ∞`,
`0 ≤ α ≤ 1`. -/
theorem exists_eLpNorm_sub_mollifierConv_le {α : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), IsOpen U → Bornology.IsBounded U → ∀ ε : ℝ, 0 < ε →
      ∀ (g : Vec d → ℝ) (Dg : Vec d → Vec d),
      MemLp g p (volume.restrict (cubeThickening U (3 * ε))) →
      (α = 1 → HasWeakGradient (cubeThickening U (3 * ε)) g Dg) →
      eLpNorm (fun x => g x - mollifierConv ε g x) p (volume.restrict U) ≤
        ENNReal.ofReal (C * ε ^ α) * sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg := by
  have hA0 : 0 < (2 : ℝ) := by norm_num
  by_cases hpt : p = ⊤
  · subst hpt
    obtain ⟨CP, hCP0, hCP⟩ := exists_eLpNorm_sub_setAverage_cube_le (d := d) (α := α) (p := ⊤)
      hp hα0 hα1
    refine ⟨(2 : ℝ) * CP * (5 / 2) ^ α, by positivity, ?_⟩
    intro U hU hUb ε hε g Dg hg hDg
    have hδ : 0 < ε / 2 := half_pos hε
    have hFm := aestronglyMeasurable_sub_mollifierConv hU hUb hε hp hg
    have hQV : ∀ n : {n : LatticeIndex d // (ε / 2) • latticeShift n ∈ cubeThickening U (ε / 2)},
        cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)) ⊆ cubeThickening U (3 * ε) := by
      intro n
      have h := cube_subset_cubeThickening_add (z := (ε / 2) • latticeShift n.1) (r := ε / 2) n.2
        (5 * (ε / 2))
      have e : ε / 2 + 5 * (ε / 2) = 3 * ε := by ring
      rwa [e] at h
    have hB : ∀ n : {n : LatticeIndex d // (ε / 2) • latticeShift n ∈ cubeThickening U (ε / 2)},
        eLpNorm (fun x => g x - mollifierConv ε g x) ⊤
            (volume.restrict (U ∩ cube ((ε / 2) • latticeShift n.1) (ε / 2))) ≤
          ENNReal.ofReal ((2 : ℝ) * CP * (5 / 2) ^ α * ε ^ α) *
            sobolevSeminorm α ⊤ (cubeThickening U (3 * ε)) g Dg := by
      intro n
      have hgQ := hg.mono_measure (Measure.restrict_mono (hQV n) le_rfl)
      have h1 := eLpNorm_sub_mollifierConv_le_lattice_cube hU hε hp n.1 hgQ
      have h2 := hCP ((ε / 2) • latticeShift n.1) (5 * (ε / 2)) (by positivity) g Dg hgQ
        (fun h => (hDg h).mono (hQV n))
      have h3 := sobolevSeminorm_mono (α := α) (p := ⊤) (hQV n) g Dg
      have hreal : (2 : ℝ) * (CP * (5 * (ε / 2)) ^ α) =
          (2 : ℝ) * CP * (5 / 2) ^ α * ε ^ α := by
        rw [show 5 * (ε / 2) = 5 / 2 * ε by ring, Real.mul_rpow (by norm_num) hε.le]
        ring
      calc _ ≤ _ := h1
        _ ≤ ENNReal.ofReal (2 : ℝ) *
            (ENNReal.ofReal (CP * (5 * (ε / 2)) ^ α) *
              sobolevSeminorm α ⊤ (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2))) g Dg) := by
          gcongr
        _ ≤ ENNReal.ofReal (2 : ℝ) *
            (ENNReal.ofReal (CP * (5 * (ε / 2)) ^ α) *
              sobolevSeminorm α ⊤ (cubeThickening U (3 * ε)) g Dg) := by
          gcongr
        _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hA0.le, hreal]
    have hae : ∀ᵐ x ∂(volume.restrict U), ‖g x - mollifierConv ε g x‖ₑ ≤
        ENNReal.ofReal ((2 : ℝ) * CP * (5 / 2) ^ α * ε ^ α) *
          sobolevSeminorm α ⊤ (cubeThickening U (3 * ε)) g Dg := by
      refine Filter.Eventually.filter_mono (ae_mono (volume_restrict_le_sum_cubes hδ U)) ?_
      rw [Measure.ae_sum_eq, Filter.eventually_iSup]
      intro n
      have hFW := hFm.mono_measure (Measure.restrict_mono
        (Set.inter_subset_left : U ∩ cube ((ε / 2) • latticeShift n.1) (ε / 2) ⊆ U) le_rfl)
      filter_upwards [enorm_ae_le_eLpNormEssSup (fun x => g x - mollifierConv ε g x)
        (volume.restrict (U ∩ cube ((ε / 2) • latticeShift n.1) (ε / 2)))] with x hx
      refine hx.trans ?_
      rw [← eLpNorm_exponent_top hFW]
      exact hB n
    rw [eLpNorm_exponent_top hFm]
    exact essSup_le_of_ae_le _ hae
  · obtain ⟨CT, hCT0, hCT⟩ := tsum_eLpNorm_sub_setAverage_cube_rpow_le (d := d) (α := α) hp hpt
      hα0 hα1
    have hpt1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
    have hpt0 : 0 < p.toReal := by linarith
    refine ⟨(2 : ℝ) * CT * (5 / 2) ^ α * 5 ^ d, by positivity, ?_⟩
    intro U hU hUb ε hε g Dg hg hDg
    have hδ : 0 < ε / 2 := half_pos hε
    have hFm := aestronglyMeasurable_sub_mollifierConv hU hUb hε hp hg
    have hQV : ∀ n : {n : LatticeIndex d // (ε / 2) • latticeShift n ∈ cubeThickening U (ε / 2)},
        cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)) ⊆ cubeThickening U (3 * ε) := by
      intro n
      have h := cube_subset_cubeThickening_add (z := (ε / 2) • latticeShift n.1) (r := ε / 2) n.2
        (5 * (ε / 2))
      have e : ε / 2 + 5 * (ε / 2) = 3 * ε := by ring
      rwa [e] at h
    have hper : ∀ n : {n : LatticeIndex d // (ε / 2) • latticeShift n ∈ cubeThickening U (ε / 2)},
        eLpNorm (fun x => g x - mollifierConv ε g x) p
            (volume.restrict (U ∩ cube ((ε / 2) • latticeShift n.1) (ε / 2))) ≤
          ENNReal.ofReal (2 : ℝ) *
            eLpNorm (fun x => g x - ⨍ y in cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)), g y) p
              (volume.restrict (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)))) := by
      intro n
      exact eLpNorm_sub_mollifierConv_le_lattice_cube hU hε hp n.1
        (hg.mono_measure (Measure.restrict_mono (hQV n) le_rfl))
    have hsum : eLpNorm (fun x => g x - mollifierConv ε g x) p (volume.restrict U) ^ p.toReal ≤
        ENNReal.ofReal (2 : ℝ) ^ p.toReal *
          ∑' n : {n : LatticeIndex d // (ε / 2) • latticeShift n ∈ cubeThickening U (ε / 2)},
            eLpNorm (fun x => g x - ⨍ y in cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)), g y) p
              (volume.restrict (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)))) ^ p.toReal := by
      calc eLpNorm (fun x => g x - mollifierConv ε g x) p (volume.restrict U) ^ p.toReal
          = ∫⁻ x in U, ‖g x - mollifierConv ε g x‖ₑ ^ p.toReal :=
            eLpNorm_toReal_rpow_eq_lintegral hpt0 hFm
        _ ≤ ∑' n : {n : LatticeIndex d // (ε / 2) • latticeShift n ∈ cubeThickening U (ε / 2)},
            ∫⁻ x in U ∩ cube ((ε / 2) • latticeShift n.1) (ε / 2),
              ‖g x - mollifierConv ε g x‖ₑ ^ p.toReal :=
            lintegral_le_tsum_lintegral_cubes hδ U _
        _ = ∑' n : {n : LatticeIndex d // (ε / 2) • latticeShift n ∈ cubeThickening U (ε / 2)},
            eLpNorm (fun x => g x - mollifierConv ε g x) p
              (volume.restrict (U ∩ cube ((ε / 2) • latticeShift n.1) (ε / 2))) ^ p.toReal :=
            tsum_congr fun n => (eLpNorm_toReal_rpow_eq_lintegral hpt0
              (hFm.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl))).symm
        _ ≤ ∑' n : {n : LatticeIndex d // (ε / 2) • latticeShift n ∈ cubeThickening U (ε / 2)},
            (ENNReal.ofReal (2 : ℝ) *
              eLpNorm (fun x => g x - ⨍ y in cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)), g y)
                p (volume.restrict (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2))))) ^
              p.toReal :=
            ENNReal.tsum_le_tsum fun n => ENNReal.rpow_le_rpow (hper n) hpt0.le
        _ = _ := by
            simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpt0.le]
            exact ENNReal.tsum_mul_left
    have h3 := hCT (ε / 2) 5 hδ (by norm_num)
      {n : LatticeIndex d | (ε / 2) • latticeShift n ∈ cubeThickening U (ε / 2)}
      (cubeThickening U (3 * ε)) hQV g Dg hg hDg
    have h5 : ⌈(5 : ℝ)⌉₊ = 5 := by norm_num
    rw [h5] at h3
    have hN : (1 : ℝ≥0∞) ≤ ((5 ^ d : ℕ) : ℝ≥0∞) :=
      Nat.one_le_cast.2 (Nat.one_le_pow _ _ (by norm_num))
    have hX : eLpNorm (fun x => g x - mollifierConv ε g x) p (volume.restrict U) ^ p.toReal ≤
        ((5 ^ d : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (2 : ℝ) *
          ENNReal.ofReal (CT * (5 * (ε / 2)) ^ α) *
            sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg) ^ p.toReal := by
      calc _ ≤ _ := hsum
        _ ≤ ENNReal.ofReal (2 : ℝ) ^ p.toReal *
            (ENNReal.ofReal ((CT * (5 * (ε / 2)) ^ α) ^ p.toReal) * ((5 ^ d : ℕ) : ℝ≥0∞) *
              sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg ^ p.toReal) := by
          gcongr
          exact h3
        _ = _ := by
          simp only [ENNReal.mul_rpow_of_nonneg _ _ hpt0.le]
          rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hpt0.le]
          ring
    have hfin := le_mul_of_rpow_le_mul hpt1 hN hX
    have hNr : ((5 ^ d : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((5 : ℝ) ^ d) := by
      rw [← ENNReal.ofReal_natCast]
      push_cast
      rfl
    have hreal : (5 : ℝ) ^ d * ((2 : ℝ) * (CT * (5 * (ε / 2)) ^ α)) =
        (2 : ℝ) * CT * (5 / 2) ^ α * 5 ^ d * ε ^ α := by
      rw [show 5 * (ε / 2) = 5 / 2 * ε by ring, Real.mul_rpow (by norm_num) hε.le]
      ring
    calc _ ≤ _ := hfin
      _ = (((5 ^ d : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (2 : ℝ) *
          ENNReal.ofReal (CT * (5 * (ε / 2)) ^ α))) *
            sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg := by ring
      _ = ENNReal.ofReal ((5 : ℝ) ^ d * ((2 : ℝ) * (CT * (5 * (ε / 2)) ^ α))) *
            sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg := by
        rw [hNr, ← ENNReal.ofReal_mul hA0.le, ← ENNReal.ofReal_mul (by positivity)]
      _ = _ := by rw [hreal]

/-! ## Lemma 6.8, first bound -/

/-- **Lemma 6.8, (6.31)**: the first conjunct of `lemma_6_8_statement`. For `0 < α ≤ β ≤ 1` and
`1 ≤ q ≤ p ≤ ∞` there is `C(α, p, d)` such that, for every bounded open `U`, `ε > 0` and
`g ∈ L^p(U + 3ε □₀)` (with weak gradient `Dg` there if `α = 1`),
`‖g - ζ_ε ∗ g‖_{L^q(U)} ≤ C |U|^{1/q - 1/p} ε^α [g]_{W^{α,p}(U + 3ε □₀)}`. -/
theorem lemma_6_8_first : ∀ (d : ℕ) (p : ℝ≥0∞) (α β : ℝ), 0 < d → 1 ≤ p → 0 < α → α ≤ β → β ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℝ≥0∞), 1 ≤ q → q ≤ p →
    ∀ (U : Set (Vec d)), IsOpen U → Bornology.IsBounded U → ∀ ε : ℝ, 0 < ε →
    ∀ (g : Vec d → ℝ) (Dg : Vec d → Vec d),
    MemLp g p (volume.restrict (cubeThickening U (3 * ε))) →
    (α = 1 → HasWeakGradient (cubeThickening U (3 * ε)) g Dg) →
      eLpNorm (fun x => g x - mollifierConv ε g x) q (volume.restrict U) ≤
        ENNReal.ofReal (C * (volume U).toReal ^ (1 / q.toReal - 1 / p.toReal) * ε ^ α) *
          sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg := by
  intro d p α β _ hp hα hαβ hβ
  obtain ⟨C0, hC0, hC⟩ := exists_eLpNorm_sub_mollifierConv_le (d := d) hp hα.le (hαβ.trans hβ)
  refine ⟨C0, hC0, fun q hq hqp U hU hUb ε hε g Dg hg hDg => ?_⟩
  have hFm := aestronglyMeasurable_sub_mollifierConv hU hUb hε hp hg
  have h1 := hC U hU hUb ε hε g Dg hg hDg
  have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict U)
    (f := fun x => g x - mollifierConv ε g x) hqp hFm
  rw [Measure.restrict_apply_univ] at h2
  have hr := one_div_toReal_sub_nonneg hq hqp
  have hvol : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have h3 : volume U ^ (1 / q.toReal - 1 / p.toReal) =
      ENNReal.ofReal ((volume U).toReal ^ (1 / q.toReal - 1 / p.toReal)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr, ENNReal.ofReal_toReal hvol]
  calc _ ≤ _ := h2
    _ ≤ (ENNReal.ofReal (C0 * ε ^ α) * sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg) *
        ENNReal.ofReal ((volume U).toReal ^ (1 / q.toReal - 1 / p.toReal)) := by
      rw [h3]
      gcongr
    _ = ENNReal.ofReal (C0 * ε ^ α * (volume U).toReal ^ (1 / q.toReal - 1 / p.toReal)) *
        sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg := by
      have hm : ENNReal.ofReal (C0 * ε ^ α * (volume U).toReal ^ (1 / q.toReal - 1 / p.toReal)) =
          ENNReal.ofReal (C0 * ε ^ α) *
            ENNReal.ofReal ((volume U).toReal ^ (1 / q.toReal - 1 / p.toReal)) :=
        ENNReal.ofReal_mul (by positivity)
      rw [hm]
      ring
    _ = _ := by
      rw [show C0 * ε ^ α * (volume U).toReal ^ (1 / q.toReal - 1 / p.toReal) =
        C0 * (volume U).toReal ^ (1 / q.toReal - 1 / p.toReal) * ε ^ α by ring]

end QSH
