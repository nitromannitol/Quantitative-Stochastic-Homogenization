import QuantitativeStochasticHomogenization.Front.Notation

/-!
# Uniform Hölder bounds pass to distributional limits

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, proof of (11.75).

If integrable functions `f n` on a ball converge to `F` against every smooth test function
supported in the ball, and each `f n` has a continuous representative bounded by `M` and
`β`-Hölder continuous with constant `H`, then `F` has a continuous representative with the same
bounds.  The proof mollifies with a smooth bump of radius `1 / (k + 1)`: the mollified limit
inherits the bounds on the points at distance `> 1 / (k + 1)` from the boundary, the mollifications
converge almost everywhere to `F` (Lebesgue differentiation), and the uniform Hölder bound makes
the mollifications converge at every point of the ball.

## Main result

* `QSH.exists_holder_of_tendsto_integral`: the limit has a representative with the bounds.
-/

open MeasureTheory Filter Topology
open scoped Convolution

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem continuous_euclideanNorm_holderLimit : Continuous (euclideanNorm (d := d)) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

private theorem isOpen_ball_holderLimit (x : Vec d) (r : ℝ) : IsOpen (ball x r) :=
  isOpen_lt (continuous_euclideanNorm_holderLimit.comp (continuous_id.sub continuous_const))
    continuous_const

/-- The mollification of an indicator-restricted function, written as an integral over the
bump's support. -/
private theorem setIntegral_mul_sub_eq {B : Set (Vec d)} (hB : MeasurableSet B)
    (u ψ : Vec d → ℝ) (x : Vec d) :
    ∫ t in B, u t * ψ (x - t) = ∫ s, ψ s * B.indicator u (x - s) := by
  rw [← integral_indicator hB, ← integral_sub_left_eq_self _ volume x]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  by_cases h : x - s ∈ B <;> simp [Set.indicator, h, mul_comm]

private theorem integrable_mollify {B : Set (Vec d)} (hB : MeasurableSet B) {u ψ : Vec d → ℝ}
    {x : Vec d} (hint : IntegrableOn (fun t => u t * ψ (x - t)) B) :
    Integrable (fun s => ψ s * B.indicator u (x - s)) := by
  have h := ((integrable_indicator_iff hB).2 hint).comp_sub_left x
  refine h.congr (Eventually.of_forall fun s => ?_)
  by_cases hs : x - s ∈ B <;> simp [Set.indicator, hs, mul_comm]

private theorem integrableOn_mul_bump {B : Set (Vec d)} {u ψ : Vec d → ℝ} {x : Vec d}
    (hu : IntegrableOn u B) (hψc : Continuous ψ) (hψk : HasCompactSupport ψ) :
    IntegrableOn (fun t => u t * ψ (x - t)) B := by
  obtain ⟨C, hC⟩ := hψc.bounded_above_of_compact_support hψk
  exact Integrable.mul_bdd hu (hψc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (c := C) (Eventually.of_forall fun t => hC _)

private theorem mem_closedBall_sub {x s : Vec d} {ε : ℝ} (h : ‖s‖ ≤ ε) :
    x - s ∈ Metric.closedBall x ε := by
  rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
  exact h

/-- A mollification of a function bounded by `M` on the set is bounded by `M`. -/
private theorem abs_mollify_le {B : Set (Vec d)} (hB : MeasurableSet B) {u ψ : Vec d → ℝ}
    {M ε : ℝ} {x : Vec d} (hψ0 : ∀ s, 0 ≤ ψ s) (hψ : Integrable ψ) (hψ1 : ∫ s, ψ s = 1)
    (hsupp : ∀ s, ψ s ≠ 0 → ‖s‖ ≤ ε) (hx : Metric.closedBall x ε ⊆ B)
    (hu : ∀ t ∈ B, |u t| ≤ M) : |∫ t in B, u t * ψ (x - t)| ≤ M := by
  rw [setIntegral_mul_sub_eq hB]
  have h := norm_integral_le_of_norm_le (hψ.const_mul M)
    (f := fun s => ψ s * B.indicator u (x - s))
    (Eventually.of_forall fun s => ?_)
  · rw [integral_const_mul, hψ1, mul_one] at h
    simpa using h
  · by_cases hs : ψ s = 0
    · simp [hs]
    · have hmem : x - s ∈ B := hx (mem_closedBall_sub (hsupp s hs))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hψ0 s), Set.indicator_of_mem hmem, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hu _ hmem) (hψ0 s)

/-- Mollifications of a function with a uniform Hölder bound on the set satisfy the same bound. -/
private theorem abs_mollify_sub_le {B : Set (Vec d)} (hB : MeasurableSet B) {u ψ : Vec d → ℝ}
    {H β ε : ℝ} {x y : Vec d} (hψ0 : ∀ s, 0 ≤ ψ s) (hψ : Integrable ψ) (hψ1 : ∫ s, ψ s = 1)
    (hsupp : ∀ s, ψ s ≠ 0 → ‖s‖ ≤ ε) (hx : Metric.closedBall x ε ⊆ B)
    (hy : Metric.closedBall y ε ⊆ B)
    (hix : IntegrableOn (fun t => u t * ψ (x - t)) B)
    (hiy : IntegrableOn (fun t => u t * ψ (y - t)) B)
    (hu : ∀ t ∈ B, ∀ s ∈ B, |u t - u s| ≤ H * euclideanNorm (t - s) ^ β) :
    |(∫ t in B, u t * ψ (x - t)) - ∫ t in B, u t * ψ (y - t)|
      ≤ H * euclideanNorm (x - y) ^ β := by
  rw [setIntegral_mul_sub_eq hB, setIntegral_mul_sub_eq hB,
    ← integral_sub (integrable_mollify hB hix) (integrable_mollify hB hiy)]
  have h := norm_integral_le_of_norm_le (hψ.const_mul (H * euclideanNorm (x - y) ^ β))
    (f := fun s => ψ s * B.indicator u (x - s) - ψ s * B.indicator u (y - s))
    (Eventually.of_forall fun s => ?_)
  · rw [integral_const_mul, hψ1, mul_one] at h
    simpa using h
  · by_cases hs : ψ s = 0
    · simp [hs]
    · have hmx : x - s ∈ B := hx (mem_closedBall_sub (hsupp s hs))
      have hmy : y - s ∈ B := hy (mem_closedBall_sub (hsupp s hs))
      have hh := hu _ hmx _ hmy
      rw [sub_sub_sub_cancel_right] at hh
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (hψ0 s),
        Set.indicator_of_mem hmx, Set.indicator_of_mem hmy, mul_comm _ (ψ s)]
      exact mul_le_mul_of_nonneg_left hh (hψ0 s)

/-- A bump function of inner radius `1 / (2 (k + 1))` and outer radius `1 / (k + 1)`. -/
private def mollBump (d k : ℕ) : ContDiffBump (0 : Vec d) where
  rIn := 1 / (2 * ((k : ℝ) + 1))
  rOut := 1 / ((k : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact one_div_lt_one_div_of_lt hk (by linarith)

private theorem tendsto_mollBump_rOut :
    Tendsto (fun k : ℕ => (mollBump d k).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem mollBump_rOut_le (k : ℕ) : (mollBump d k).rOut ≤ 2 * (mollBump d k).rIn := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  simp only [mollBump]
  exact le_of_eq (by field_simp)

/-- The translated and reflected mollifier `t ↦ ψ (x - t)` is a test function in the ball once the
closed ball of radius `ρ.rOut` around `x` lies in the ball. -/
private theorem isSpatialTest_normed_sub {U : Set (Vec d)} (ρ : ContDiffBump (0 : Vec d))
    {x : Vec d} (hx : Metric.closedBall x ρ.rOut ⊆ U) :
    IsSpatialTest U (fun t => ρ.normed volume (x - t)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (ρ.contDiff_normed (μ := volume) (n := ⊤)).comp (contDiff_const.sub contDiff_id)
  · exact ρ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft x)
  · refine (closure_minimal ?_ Metric.isClosed_closedBall).trans hx
    intro t ht
    have h : x - t ∈ Function.support (ρ.normed volume) := ht
    rw [ρ.support_normed_eq, Metric.mem_ball, dist_zero_right] at h
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    exact h.le

/-- Bounds on the mollification of the limit `F`, obtained from the bounds on the mollifications of
the approximants. -/
private theorem mollified_limit_bounds {x₀ : Vec d} {r β H M : ℝ}
    {f : ℕ → Vec d → ℝ} {F : Vec d → ℝ}
    (hf : ∀ n, IntegrableOn (f n) (ball x₀ r))
    (hlim : ∀ φ : Vec d → ℝ, IsSpatialTest (ball x₀ r) φ →
      Tendsto (fun n => ∫ x in ball x₀ r, f n x * φ x) atTop (𝓝 (∫ x in ball x₀ r, F x * φ x)))
    (hreg : ∀ n, ∃ v : Vec d → ℝ, (∀ᵐ x ∂volume, x ∈ ball x₀ r → v x = f n x) ∧
      (∀ x ∈ ball x₀ r, |v x| ≤ M) ∧
      ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, |v x - v y| ≤ H * euclideanNorm (x - y) ^ β)
    (ρ : ContDiffBump (0 : Vec d)) {x y : Vec d}
    (hx : Metric.closedBall x ρ.rOut ⊆ ball x₀ r) (hy : Metric.closedBall y ρ.rOut ⊆ ball x₀ r) :
    |∫ t in ball x₀ r, F t * ρ.normed volume (x - t)| ≤ M ∧
      |(∫ t in ball x₀ r, F t * ρ.normed volume (x - t)) -
          ∫ t in ball x₀ r, F t * ρ.normed volume (y - t)| ≤ H * euclideanNorm (x - y) ^ β := by
  have hB : MeasurableSet (ball x₀ r) := (isOpen_ball_holderLimit x₀ r).measurableSet
  choose v hae hb hh using hreg
  have hsupp : ∀ s, ρ.normed volume s ≠ 0 → ‖s‖ ≤ ρ.rOut := by
    intro s hs
    have h : s ∈ Function.support (ρ.normed volume) := hs
    rw [ρ.support_normed_eq, Metric.mem_ball, dist_zero_right] at h
    exact h.le
  have hvi : ∀ n, IntegrableOn (v n) (ball x₀ r) := fun n =>
    (hf n).congr_fun_ae ((ae_restrict_iff' hB).2 ((hae n).mono fun t ht ht' => (ht ht').symm))
  have heq : ∀ n z, ∫ t in ball x₀ r, f n t * ρ.normed volume (z - t) =
      ∫ t in ball x₀ r, v n t * ρ.normed volume (z - t) := fun n z =>
    setIntegral_congr_ae hB ((hae n).mono fun t ht ht' => by rw [ht ht'])
  have hlx := hlim _ (isSpatialTest_normed_sub ρ hx)
  have hly := hlim _ (isSpatialTest_normed_sub ρ hy)
  simp_rw [heq] at hlx hly
  have hψ0 := fun s => ρ.nonneg_normed (μ := volume) s
  have hψi := ρ.integrable_normed (μ := volume)
  have hψ1 := ρ.integral_normed (μ := volume)
  refine ⟨le_of_tendsto hlx.abs (Eventually.of_forall fun n => ?_),
    le_of_tendsto (hlx.sub hly).abs (Eventually.of_forall fun n => ?_)⟩
  · exact abs_mollify_le hB hψ0 hψi hψ1 hsupp hx (hb n)
  · exact abs_mollify_sub_le hB hψ0 hψi hψ1 hsupp hx hy
      (integrableOn_mul_bump (hvi n) ρ.continuous_normed ρ.hasCompactSupport_normed)
      (integrableOn_mul_bump (hvi n) ρ.continuous_normed ρ.hasCompactSupport_normed) (hh n)

/-- Uniform sup and Hölder bounds on continuous representatives pass to distributional limits
on a ball.  If the integrable functions `f n` converge to `F` against every smooth test function
supported in the ball, and each `f n` agrees almost everywhere in the ball with a function bounded
by `M` and `β`-Hölder continuous with constant `H` there, then `F` has such a representative. -/
theorem exists_holder_of_tendsto_integral {x₀ : Vec d} {r β H M : ℝ} (hβ : 0 < β)
    {f : ℕ → Vec d → ℝ} {F : Vec d → ℝ} (hF : IntegrableOn F (ball x₀ r))
    (hf : ∀ n, IntegrableOn (f n) (ball x₀ r))
    (hlim : ∀ φ : Vec d → ℝ, IsSpatialTest (ball x₀ r) φ →
      Tendsto (fun n => ∫ x in ball x₀ r, f n x * φ x) atTop (𝓝 (∫ x in ball x₀ r, F x * φ x)))
    (hreg : ∀ n, ∃ v : Vec d → ℝ, (∀ᵐ x ∂volume, x ∈ ball x₀ r → v x = f n x) ∧
      (∀ x ∈ ball x₀ r, |v x| ≤ M) ∧
      ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, |v x - v y| ≤ H * euclideanNorm (x - y) ^ β) :
    ∃ v : Vec d → ℝ, (∀ᵐ x ∂volume, x ∈ ball x₀ r → v x = F x) ∧
      (∀ x ∈ ball x₀ r, |v x| ≤ M) ∧
      ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r, |v x - v y| ≤ H * euclideanNorm (x - y) ^ β := by
  have hBo : IsOpen (ball x₀ r) := isOpen_ball_holderLimit x₀ r
  have hBm : MeasurableSet (ball x₀ r) := hBo.measurableSet
  set G : ℕ → Vec d → ℝ := fun k x =>
    ∫ t in ball x₀ r, F t * (mollBump d k).normed volume (x - t) with hG
  have hconv : ∀ k x, ((mollBump d k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (ball x₀ r).indicator F) x = G k x := by
    intro k x
    rw [convolution_eq_swap]
    show _ = ∫ t in ball x₀ r, F t * (mollBump d k).normed volume (x - t)
    rw [← integral_indicator hBm]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases h : t ∈ ball x₀ r <;> simp [Set.indicator, h, mul_comm]
  have hloc : LocallyIntegrable ((ball x₀ r).indicator F) volume :=
    ((integrable_indicator_iff hBm).2 hF).locallyIntegrable
  have hae : ∀ᵐ x ∂volume, x ∈ ball x₀ r → Tendsto (fun k => G k x) atTop (𝓝 (F x)) := by
    have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
      (φ := mollBump d) (l := atTop) (K := 2) tendsto_mollBump_rOut
      (Eventually.of_forall mollBump_rOut_le) hloc
    filter_upwards [h] with x hx hxB
    simpa [hconv, Set.indicator_of_mem hxB] using hx
  have hev : ∀ x ∈ ball x₀ r,
      ∀ᶠ k in atTop, Metric.closedBall x (mollBump d k).rOut ⊆ ball x₀ r := by
    intro x hx
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hBo x hx
    filter_upwards [tendsto_mollBump_rOut.eventually (gt_mem_nhds hε)] with k hk
    exact (Metric.closedBall_subset_ball hk).trans hsub
  have hbound : ∀ k x y, Metric.closedBall x (mollBump d k).rOut ⊆ ball x₀ r →
      Metric.closedBall y (mollBump d k).rOut ⊆ ball x₀ r →
      |G k x| ≤ M ∧ |G k x - G k y| ≤ H * euclideanNorm (x - y) ^ β := fun k x y hx hy =>
    mollified_limit_bounds hf hlim hreg (mollBump d k) hx hy
  have hcauchy : ∀ x ∈ ball x₀ r, CauchySeq (fun k => G k x) := by
    intro x hx
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hcont : Continuous fun y : Vec d => H * euclideanNorm (x - y) ^ β :=
      continuous_const.mul ((continuous_euclideanNorm_holderLimit.comp
        (continuous_const.sub continuous_id)).rpow_const fun _ => Or.inr hβ.le)
    have hUo : IsOpen (ball x₀ r ∩ {y | H * euclideanNorm (x - y) ^ β < ε / 3}) :=
      hBo.inter (isOpen_lt hcont continuous_const)
    have hxU : x ∈ ball x₀ r ∩ {y | H * euclideanNorm (x - y) ^ β < ε / 3} := by
      refine ⟨hx, ?_⟩
      have h0 : euclideanNorm (x - x) = 0 := by simp [euclideanNorm, euclideanSq, dot]
      show H * euclideanNorm (x - x) ^ β < ε / 3
      rw [h0, Real.zero_rpow hβ.ne', mul_zero]
      positivity
    obtain ⟨y, ⟨hyB, hyH⟩, hy⟩ := ((frequently_ae_mem_iff.2
      (hUo.measure_pos volume ⟨x, hxU⟩).ne').and_eventually hae).exists
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 (hy hyB).cauchySeq (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 ((hev x hx).and (hev y hyB))
    refine ⟨max N₁ N₂, fun m hm n hn => ?_⟩
    have h1 := hbound m x y (hN₂ m ((le_max_right _ _).trans hm)).1
      (hN₂ m ((le_max_right _ _).trans hm)).2
    have h2 := hbound n x y (hN₂ n ((le_max_right _ _).trans hn)).1
      (hN₂ n ((le_max_right _ _).trans hn)).2
    have h3 := hN₁ m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
    rw [Real.dist_eq] at h3 ⊢
    have h1' := abs_le.1 h1.2
    have h2' := abs_le.1 h2.2
    have h3' := abs_lt.1 h3
    have hyH' : H * euclideanNorm (x - y) ^ β < ε / 3 := hyH
    rw [abs_lt]
    constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2, h3'.1, h3'.2]
  have hlimv : ∀ x ∈ ball x₀ r,
      Tendsto (fun k => G k x) atTop (𝓝 (atTop.limUnder fun k => G k x)) := fun x hx =>
    (hcauchy x hx).tendsto_limUnder
  refine ⟨fun x => atTop.limUnder fun k => G k x, ?_, ?_, ?_⟩
  · filter_upwards [hae] with x hx hxB
    exact tendsto_nhds_unique (hlimv x hxB) (hx hxB)
  · intro x hx
    refine le_of_tendsto (hlimv x hx).abs ?_
    filter_upwards [(hev x hx).and (hev x hx)] with k hk
    exact (hbound k x x hk.1 hk.2).1
  · intro x hx y hy
    refine le_of_tendsto ((hlimv x hx).sub (hlimv y hy)).abs ?_
    filter_upwards [(hev x hx).and (hev y hy)] with k hk
    exact (hbound k x y hk.1 hk.2).2

end QSH
