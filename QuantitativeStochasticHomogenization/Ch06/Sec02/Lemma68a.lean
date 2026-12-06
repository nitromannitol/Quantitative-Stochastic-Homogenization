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
`(g)_Q` its mean (`eLpNorm_sub_mollifierConv_le_of_cube`: the second term is bounded pointwise
by `ζ_ε ≤ C ε^{-d}` and Hölder, which replaces Young's inequality), then the Poincaré inequality on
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

/-- **`(g)_Q - ζ_ε ∗ g` at a point whose `ε`-ball lies in `Q`**:
`|c - (ζ_ε ∗ f)(x)| ≤ ‖ζ‖⁻¹ ε^{-d} ∫_Q |c - f|` (the `L¹` norm over `Q` of `c - f`, with the
bound `ζ_ε ≤ ‖ζ‖⁻¹ ε^{-d}`). -/
theorem enorm_sub_mollifierConv_le {ε : ℝ} (hε : 0 < ε) {x : Vec d} {Q : Set (Vec d)}
    (hQ : MeasurableSet Q) (hball : ∀ y ∈ ball x ε, y ∈ Q) {f : Vec d → ℝ}
    (hf : IntegrableOn f Q) (c : ℝ) :
    ‖c - mollifierConv ε f x‖ₑ ≤
      ENNReal.ofReal ((∫ y : Vec d, standardMollifierProfile y)⁻¹ * (ε ^ d)⁻¹) *
        ∫⁻ y in Q, ‖c - f y‖ₑ := by
  have hfb : IntegrableOn f (ball x ε) := hf.mono_set hball
  rw [sub_mollifierConv_eq hε hfb c]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have key : ∀ y, ‖scaledMollifier ε (x - y) * (c - f y)‖ₑ ≤
      Q.indicator (fun y => ENNReal.ofReal ((∫ y : Vec d, standardMollifierProfile y)⁻¹ *
        (ε ^ d)⁻¹) * ‖c - f y‖ₑ) y := by
    intro y
    by_cases hy : y ∈ Q
    · rw [Set.indicator_of_mem hy, enorm_mul]
      gcongr
      rw [Real.enorm_eq_ofReal (scaledMollifier_nonneg hε _)]
      exact ENNReal.ofReal_le_ofReal (scaledMollifier_le hε _)
    · rw [Set.indicator_of_notMem hy]
      have h1 : ¬ euclideanNorm (y - x) < ε := fun h => hy (hball y h)
      have h0 : scaledMollifier ε (x - y) = 0 :=
        scaledMollifier_sub_eq_zero_of_le hε (not_lt.1 h1)
      simp [h0]
  calc _ ≤ ∫⁻ y, Q.indicator (fun y => ENNReal.ofReal ((∫ y : Vec d, standardMollifierProfile y)⁻¹ *
        (ε ^ d)⁻¹) * ‖c - f y‖ₑ) y := lintegral_mono key
    _ = ∫⁻ y in Q, ENNReal.ofReal ((∫ y : Vec d, standardMollifierProfile y)⁻¹ * (ε ^ d)⁻¹) *
        ‖c - f y‖ₑ := lintegral_indicator hQ _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **`g - ζ_ε ∗ g` on a piece `W` of a cube `Q`**: if `W ⊆ Q = cube c s` and the Euclidean ball
of radius `ε` around every point of `W` lies in `Q`, then
`‖g - ζ_ε ∗ g‖_{L^p(W)} ≤ (1 + ‖ζ‖⁻¹ (s / ε)^d) ‖g - (g)_Q‖_{L^p(Q)}`, `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_sub_mollifierConv_le_of_cube {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {c : Vec d} {W : Set (Vec d)} (hW : MeasurableSet W) (hWQ : W ⊆ cube c s)
    (hball : ∀ x ∈ W, ∀ y ∈ ball x ε, y ∈ cube c s) {g : Vec d → ℝ}
    (hg : MemLp g p (volume.restrict (cube c s)))
    (hF : AEStronglyMeasurable (fun x => g x - mollifierConv ε g x) (volume.restrict W)) :
    eLpNorm (fun x => g x - mollifierConv ε g x) p (volume.restrict W) ≤
      ENNReal.ofReal (1 + (∫ y : Vec d, standardMollifierProfile y)⁻¹ * (s / ε) ^ d) *
        eLpNorm (fun x => g x - ⨍ y in cube c s, g y) p (volume.restrict (cube c s)) := by
  have hQm : MeasurableSet (cube c s) := measurableSet_cube_eq c s
  have : IsFiniteMeasure (volume.restrict (cube c s)) := isFiniteMeasure_restrict_cube c s
  have hgi : IntegrableOn g (cube c s) := hg.integrable hp
  have hK0 : 0 < (∫ y : Vec d, standardMollifierProfile y)⁻¹ :=
    inv_pos.2 integral_standardMollifierProfile_pos
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (∫ y : Vec d, standardMollifierProfile y)⁻¹ := ⟨_, rfl⟩
  rw [← hK] at hK0 ⊢
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ⨍ y in cube c s, g y := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨e, he⟩ : ∃ e : ℝ≥0∞,
      e = eLpNorm (fun y => g y - m) p (volume.restrict (cube c s)) := ⟨_, rfl⟩
  rw [← he]
  have hgm : AEStronglyMeasurable (fun y => g y - m) (volume.restrict (cube c s)) :=
    hg.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hgm' : MemLp (fun y => g y - m) p (volume.restrict (cube c s)) :=
    hg.sub (memLp_const m)
  have he_top : e ≠ ⊤ := by rw [he]; exact hgm'.eLpNorm_lt_top.ne
  have hvol : volume (cube c s) = ENNReal.ofReal (s ^ d) := by
    rw [volume_cube_eq_ofReal_pow, ENNReal.ofReal_pow hs.le]
  have hvol0 : volume (cube c s) ≠ 0 := volume_cube_ne_zero c hs
  have hvolt : volume (cube c s) ≠ ⊤ := (volume_cube_lt_top c s).ne
  obtain ⟨ht0, ht1⟩ := one_div_toReal_mem hp
  have hkn : 0 ≤ K * (ε ^ d)⁻¹ := (mul_pos hK0 (inv_pos.2 (pow_pos hε d))).le
  -- the `L¹` norm over `Q` of `m - g`
  have h1 : ∫⁻ y in cube c s, ‖m - g y‖ₑ ≤ e * volume (cube c s) ^ (1 - 1 / p.toReal) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (cube c s))
      (f := fun y => g y - m) hp hgm
    rw [eLpNorm_one_eq_lintegral_enorm hgm, Measure.restrict_apply_univ, ENNReal.toReal_one,
      div_one, ← he] at h
    calc ∫⁻ y in cube c s, ‖m - g y‖ₑ = ∫⁻ y in cube c s, ‖g y - m‖ₑ :=
          lintegral_congr fun y => enorm_sub_rev _ _
      _ ≤ _ := h
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0∞, k = ENNReal.ofReal (K * (ε ^ d)⁻¹) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0∞, M = k * (e * volume (cube c s) ^ (1 - 1 / p.toReal)) :=
    ⟨_, rfl⟩
  have hMt : M ≠ ⊤ := by
    rw [hM, hk]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top he_top
      (ENNReal.rpow_ne_top_of_nonneg (by linarith) hvolt))
  have hpt : ∀ x ∈ W, ‖g x - mollifierConv ε g x‖ₑ ≤ ‖|g x - m| + M.toReal‖ₑ := by
    intro x hx
    have h2 := enorm_sub_mollifierConv_le hε hQm (hball x hx) hgi m
    rw [← hK, ← hk] at h2
    have h3 : g x - mollifierConv ε g x = (g x - m) + (m - mollifierConv ε g x) := by ring
    have h4 : ‖|g x - m| + M.toReal‖ₑ = ‖g x - m‖ₑ + M := by
      rw [Real.enorm_eq_ofReal (add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg),
        ENNReal.ofReal_add (abs_nonneg _) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hMt,
        Real.enorm_eq_ofReal_abs]
    rw [h3, h4]
    refine (enorm_add_le _ _).trans (add_le_add le_rfl ?_)
    exact h2.trans (by rw [hM]; exact mul_le_mul' le_rfl h1)
  have hmono : eLpNorm (fun x => g x - mollifierConv ε g x) p (volume.restrict W) ≤
      eLpNorm (fun x => |g x - m| + M.toReal) p (volume.restrict W) :=
    eLpNorm_mono_enorm_ae hF ((ae_restrict_iff' hW).2 (Eventually.of_forall hpt))
  have htri : eLpNorm (fun x => |g x - m| + M.toReal) p (volume.restrict W) ≤
      eLpNorm (fun x => |g x - m|) p (volume.restrict W) +
        eLpNorm (fun _ : Vec d => M.toReal) p (volume.restrict W) :=
    eLpNorm_add_le (f := fun x => |g x - m|) (g := fun _ => M.toReal) hp
  have habs : eLpNorm (fun x => |g x - m|) p (volume.restrict W) ≤ e := by
    have : (fun x => |g x - m|) = fun x => ‖g x - m‖ := by
      funext x
      rw [Real.norm_eq_abs]
    rw [this, eLpNorm_norm (hf := hgm.mono_measure (Measure.restrict_mono hWQ le_rfl)), he]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hWQ le_rfl)
  have hconst : eLpNorm (fun _ : Vec d => M.toReal) p (volume.restrict W) ≤
      volume (cube c s) ^ (p.toReal)⁻¹ * M := by
    refine (eLpNorm_le_of_ae_bound (f := fun _ : Vec d => M.toReal) (C := M.toReal)
      aestronglyMeasurable_const (ae_of_all _ fun x => ?_)).trans ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    · rw [Measure.restrict_apply_univ, ENNReal.ofReal_toReal hMt]
      exact mul_le_mul' (ENNReal.rpow_le_rpow (measure_mono hWQ) (by positivity)) le_rfl
  have hV : volume (cube c s) ^ (p.toReal)⁻¹ * volume (cube c s) ^ (1 - 1 / p.toReal) =
      volume (cube c s) := by
    rw [← ENNReal.rpow_add _ _ hvol0 hvolt, one_div, add_sub_cancel, ENNReal.rpow_one]
  have hid : volume (cube c s) ^ (p.toReal)⁻¹ * M = k * volume (cube c s) * e :=
    calc volume (cube c s) ^ (p.toReal)⁻¹ * M
        = k * e * (volume (cube c s) ^ (p.toReal)⁻¹ *
            volume (cube c s) ^ (1 - 1 / p.toReal)) := by rw [hM]; ring
      _ = k * e * volume (cube c s) := by rw [hV]
      _ = _ := by ring
  have hcoef : ENNReal.ofReal (1 + K * (s / ε) ^ d) = 1 + k * volume (cube c s) := by
    have h5 : K * (s / ε) ^ d = K * (ε ^ d)⁻¹ * s ^ d := by
      rw [div_pow, div_eq_mul_inv]
      ring
    rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hK0.le (pow_nonneg (div_pos hs hε).le d)),
      ENNReal.ofReal_one, h5, hk, hvol, ENNReal.ofReal_mul hkn]
  calc eLpNorm (fun x => g x - mollifierConv ε g x) p (volume.restrict W)
      ≤ e + volume (cube c s) ^ (p.toReal)⁻¹ * M :=
        hmono.trans (htri.trans (add_le_add habs hconst))
    _ = ENNReal.ofReal (1 + K * (s / ε) ^ d) * e := by
      rw [hid, hcoef]
      ring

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
    (hg : MemLp g p (volume.restrict (cube ((ε / 2) • latticeShift n) (5 * (ε / 2)))))
    (hF : AEStronglyMeasurable (fun x => g x - mollifierConv ε g x) (volume.restrict U)) :
    eLpNorm (fun x => g x - mollifierConv ε g x) p
        (volume.restrict (U ∩ cube ((ε / 2) • latticeShift n) (ε / 2))) ≤
      ENNReal.ofReal (1 + (∫ y : Vec d, standardMollifierProfile y)⁻¹ * (5 / 2) ^ d) *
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
  have h := eLpNorm_sub_mollifierConv_le_of_cube hε (s := 5 * (ε / 2)) (by positivity) hp hW hWQ
    hball hg (hF.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl))
  have hε' : ε ≠ 0 := hε.ne'
  have hs : 5 * (ε / 2) / ε = 5 / 2 := by field_simp
  rwa [hs] at h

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
  have hK0 : 0 < (∫ y : Vec d, standardMollifierProfile y)⁻¹ :=
    inv_pos.2 integral_standardMollifierProfile_pos
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (∫ y : Vec d, standardMollifierProfile y)⁻¹ := ⟨_, rfl⟩
  rw [← hK] at hK0
  have hA0 : 0 < 1 + K * (5 / 2 : ℝ) ^ d := by positivity
  by_cases hpt : p = ⊤
  · subst hpt
    obtain ⟨CP, hCP0, hCP⟩ := exists_eLpNorm_sub_setAverage_cube_le (d := d) (α := α) (p := ⊤)
      hp hα0 hα1
    refine ⟨(1 + K * (5 / 2 : ℝ) ^ d) * CP * (5 / 2) ^ α, by positivity, ?_⟩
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
          ENNReal.ofReal ((1 + K * (5 / 2 : ℝ) ^ d) * CP * (5 / 2) ^ α * ε ^ α) *
            sobolevSeminorm α ⊤ (cubeThickening U (3 * ε)) g Dg := by
      intro n
      have hgQ := hg.mono_measure (Measure.restrict_mono (hQV n) le_rfl)
      have h1 := eLpNorm_sub_mollifierConv_le_lattice_cube hU hε hp n.1 hgQ hFm
      rw [← hK] at h1
      have h2 := hCP ((ε / 2) • latticeShift n.1) (5 * (ε / 2)) (by positivity) g Dg hgQ
        (fun h => (hDg h).mono (hQV n))
      have h3 := sobolevSeminorm_mono (α := α) (p := ⊤) (hQV n) g Dg
      have hreal : (1 + K * (5 / 2 : ℝ) ^ d) * (CP * (5 * (ε / 2)) ^ α) =
          (1 + K * (5 / 2 : ℝ) ^ d) * CP * (5 / 2) ^ α * ε ^ α := by
        rw [show 5 * (ε / 2) = 5 / 2 * ε by ring, Real.mul_rpow (by norm_num) hε.le]
        ring
      calc _ ≤ _ := h1
        _ ≤ ENNReal.ofReal (1 + K * (5 / 2 : ℝ) ^ d) *
            (ENNReal.ofReal (CP * (5 * (ε / 2)) ^ α) *
              sobolevSeminorm α ⊤ (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2))) g Dg) := by
          gcongr
        _ ≤ ENNReal.ofReal (1 + K * (5 / 2 : ℝ) ^ d) *
            (ENNReal.ofReal (CP * (5 * (ε / 2)) ^ α) *
              sobolevSeminorm α ⊤ (cubeThickening U (3 * ε)) g Dg) := by
          gcongr
        _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hA0.le, hreal]
    have hae : ∀ᵐ x ∂(volume.restrict U), ‖g x - mollifierConv ε g x‖ₑ ≤
        ENNReal.ofReal ((1 + K * (5 / 2 : ℝ) ^ d) * CP * (5 / 2) ^ α * ε ^ α) *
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
    refine ⟨(1 + K * (5 / 2 : ℝ) ^ d) * CT * (5 / 2) ^ α * 5 ^ d, by positivity, ?_⟩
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
          ENNReal.ofReal (1 + K * (5 / 2 : ℝ) ^ d) *
            eLpNorm (fun x => g x - ⨍ y in cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)), g y) p
              (volume.restrict (cube ((ε / 2) • latticeShift n.1) (5 * (ε / 2)))) := by
      intro n
      have h := eLpNorm_sub_mollifierConv_le_lattice_cube hU hε hp n.1
        (hg.mono_measure (Measure.restrict_mono (hQV n) le_rfl)) hFm
      rwa [← hK] at h
    have hsum : eLpNorm (fun x => g x - mollifierConv ε g x) p (volume.restrict U) ^ p.toReal ≤
        ENNReal.ofReal (1 + K * (5 / 2 : ℝ) ^ d) ^ p.toReal *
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
            (ENNReal.ofReal (1 + K * (5 / 2 : ℝ) ^ d) *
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
        ((5 ^ d : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (1 + K * (5 / 2 : ℝ) ^ d) *
          ENNReal.ofReal (CT * (5 * (ε / 2)) ^ α) *
            sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg) ^ p.toReal := by
      calc _ ≤ _ := hsum
        _ ≤ ENNReal.ofReal (1 + K * (5 / 2 : ℝ) ^ d) ^ p.toReal *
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
    have hreal : (5 : ℝ) ^ d * ((1 + K * (5 / 2 : ℝ) ^ d) * (CT * (5 * (ε / 2)) ^ α)) =
        (1 + K * (5 / 2 : ℝ) ^ d) * CT * (5 / 2) ^ α * 5 ^ d * ε ^ α := by
      rw [show 5 * (ε / 2) = 5 / 2 * ε by ring, Real.mul_rpow (by norm_num) hε.le]
      ring
    calc _ ≤ _ := hfin
      _ = (((5 ^ d : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (1 + K * (5 / 2 : ℝ) ^ d) *
          ENNReal.ofReal (CT * (5 * (ε / 2)) ^ α))) *
            sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg := by ring
      _ = ENNReal.ofReal ((5 : ℝ) ^ d * ((1 + K * (5 / 2 : ℝ) ^ d) * (CT * (5 * (ε / 2)) ^ α))) *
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
