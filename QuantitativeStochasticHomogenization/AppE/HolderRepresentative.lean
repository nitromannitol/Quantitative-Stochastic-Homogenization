import QuantitativeStochasticHomogenization.AppE.Statements
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp

/-!
# Appendix E: the continuous representative of a parabolic Hölder class

Library lemma (no book statement), behind AKM.txt 30666-30667 of the proof of Lemma E.8
("by Proposition E.3, u_δ is continuous on [0, ∞) × ℝ^d"): Proposition E.3 bounds the *essential*
parabolic Hölder seminorm of a weak solution (`essParabolicHolderSeminorm`), and "continuous"
means that the a.e. class has a continuous representative.

The representative is canonical: `holderRep u z` is the limit of the averages of `u` over the
neighbourhoods `Metric.ball z (1/(n+1))` of `ℝ^d × ℝ` (`avgSeq`). These are the balls of the sup
norm of `Vec d × ℝ` (cubes), not the Euclidean balls `QSH.ball` of the book: they are only a
device to define the representative (any shrinking neighbourhoods would do), and no statement of
the book refers to them. If `W` is open, `u` is integrable on `W` and
`[u]_{C^{0,β}_par(W)}` (essential) is finite, `β > 0`, then on `W` the representative
* is Hölder with the same constant (`abs_holderRep_sub_le`), hence continuous (`continuousOn_holderRep`);
* equals `u` almost everywhere (`holderRep_ae_eq`).
Since the definition does not depend on `W`, the representatives on different open sets agree.
No Lebesgue differentiation is needed: the a.e. pair bound on `W × W` is averaged directly.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

namespace HolderRep

variable {d : ℕ}

/-! ## The parabolic distance -/

theorem euclideanNorm_le_succ_mul_norm (v : Vec d) : euclideanNorm v ≤ (d + 1) * ‖v‖ := by
  have hv : 0 ≤ ‖v‖ := norm_nonneg v
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (d + 1) * ‖v‖)]
  refine Real.sqrt_le_sqrt ?_
  unfold euclideanSq dot
  have h1 : ∀ i, v i * v i ≤ ‖v‖ ^ 2 := fun i => by
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Real.norm_eq_abs (v i)) ▸ norm_le_pi_norm v i) 2
  calc ∑ i, v i * v i ≤ ∑ _i : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => h1 i
    _ = d * ‖v‖ ^ 2 := by simp
    _ ≤ ((d + 1) * ‖v‖) ^ 2 := by nlinarith [sq_nonneg ‖v‖]

theorem euclideanNorm_sub_comm (x y : Vec d) : euclideanNorm (x - y) = euclideanNorm (y - x) := by
  rw [show y - x = (-1 : ℝ) • (x - y) by module, euclideanNorm_smul_abs]
  simp

theorem sqrt_abs_sub_le (a b c : ℝ) : √|a - c| ≤ √|a - b| + √|b - c| := by
  have h0 : 0 ≤ √|a - b| + √|b - c| := by positivity
  rw [← Real.sqrt_sq h0]
  apply Real.sqrt_le_sqrt
  have h1 := Real.sq_sqrt (abs_nonneg (a - b))
  have h2 := Real.sq_sqrt (abs_nonneg (b - c))
  have h3 : |a - c| ≤ |a - b| + |b - c| := abs_sub_le a b c
  nlinarith [mul_nonneg (Real.sqrt_nonneg |a - b|) (Real.sqrt_nonneg |b - c|)]

theorem parabolicDist_nonneg (z w : Vec d × ℝ) : 0 ≤ parabolicDist z w :=
  add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem parabolicDist_comm (z w : Vec d × ℝ) : parabolicDist z w = parabolicDist w z := by
  unfold parabolicDist
  rw [euclideanNorm_sub_comm, abs_sub_comm]

theorem parabolicDist_self (z : Vec d × ℝ) : parabolicDist z z = 0 := by
  simp [parabolicDist, euclideanNorm, euclideanSq, dot]

theorem parabolicDist_triangle (z v w : Vec d × ℝ) :
    parabolicDist z w ≤ parabolicDist z v + parabolicDist v w := by
  unfold parabolicDist
  have h1 : euclideanNorm (z.1 - w.1) ≤ euclideanNorm (z.1 - v.1) + euclideanNorm (v.1 - w.1) := by
    have := euclideanNorm_add_le (z.1 - v.1) (v.1 - w.1)
    rwa [sub_add_sub_cancel] at this
  have h2 := sqrt_abs_sub_le z.2 v.2 w.2
  linarith

theorem eq_of_parabolicDist_eq_zero {z w : Vec d × ℝ} (h : parabolicDist z w = 0) : z = w := by
  unfold parabolicDist at h
  have h1 : euclideanNorm (z.1 - w.1) = 0 := by
    have := Real.sqrt_nonneg |z.2 - w.2|
    have := Real.sqrt_nonneg (euclideanSq (z.1 - w.1))
    unfold euclideanNorm at h ⊢
    linarith
  have h2 : √|z.2 - w.2| = 0 := by
    have := Real.sqrt_nonneg (euclideanSq (z.1 - w.1))
    unfold euclideanNorm at h
    linarith [Real.sqrt_nonneg |z.2 - w.2|]
  rw [euclideanNorm_eq_norm_toLp, norm_eq_zero] at h1
  have h1' : z.1 - w.1 = 0 := by
    have := congrArg (WithLp.ofLp) h1
    simpa using this
  rw [Real.sqrt_eq_zero (abs_nonneg _), abs_eq_zero] at h2
  exact Prod.ext (sub_eq_zero.1 h1') (sub_eq_zero.1 h2)

theorem continuous_parabolicDist_left (w : Vec d × ℝ) :
    Continuous fun z : Vec d × ℝ => parabolicDist z w := by
  unfold parabolicDist euclideanNorm euclideanSq dot
  fun_prop

/-- The gauge `(d + 1) r + √r`: the parabolic distance of two points at distance `≤ r`. -/
def gauge (d : ℕ) (r : ℝ) : ℝ := (d + 1) * r + Real.sqrt r

theorem continuous_gauge : Continuous (gauge d) := by
  unfold gauge
  fun_prop

theorem gauge_zero : gauge d 0 = 0 := by simp [gauge]

theorem gauge_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ gauge d r := by
  unfold gauge
  positivity

theorem gauge_mono {r s : ℝ} (hrs : r ≤ s) : gauge d r ≤ gauge d s := by
  unfold gauge
  gcongr

theorem parabolicDist_le_gauge {z w : Vec d × ℝ} {r : ℝ} (h : dist z w ≤ r) :
    parabolicDist z w ≤ gauge d r := by
  rw [dist_eq_norm] at h
  have h1 : ‖z.1 - w.1‖ ≤ r := (norm_fst_le (z - w)).trans h
  have h2 : ‖z.2 - w.2‖ ≤ r := (norm_snd_le (z - w)).trans h
  rw [Real.norm_eq_abs] at h2
  unfold parabolicDist gauge
  refine add_le_add ?_ (Real.sqrt_le_sqrt h2)
  exact (euclideanNorm_le_succ_mul_norm _).trans (by gcongr)

/-! ## Averages -/

/-- The average of `u` over `S` is within `C` of `c` if `u` is a.e. within `C` of `c` on `S`. -/
theorem abs_setAverage_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α}
    (hS0 : μ S ≠ 0) (hSt : μ S ≠ ∞) {u : α → ℝ} (hu : IntegrableOn u S μ) {c C : ℝ}
    (h : ∀ᵐ x ∂(μ.restrict S), |u x - c| ≤ C) :
    |(⨍ x in S, u x ∂μ) - c| ≤ C := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hSt
  have hm : 0 < μ.real S := ENNReal.toReal_pos hS0 hSt
  have hint : ∫ x in S, (u x - c) ∂μ = ∫ x in S, u x ∂μ - μ.real S * c := by
    rw [integral_sub hu (integrable_const c), setIntegral_const, smul_eq_mul]
  have hb : |∫ x in S, (u x - c) ∂μ| ≤ C * μ.real S := by
    have := norm_integral_le_of_norm_le_const (μ := μ.restrict S) (f := fun x => u x - c)
      (by simpa only [Real.norm_eq_abs] using h)
    simpa only [Real.norm_eq_abs, measureReal_restrict_apply_univ] using this
  rw [hint] at hb
  rw [setAverage_eq, smul_eq_mul]
  have : (μ.real S)⁻¹ * ∫ x in S, u x ∂μ - c =
      (μ.real S)⁻¹ * (∫ x in S, u x ∂μ - μ.real S * c) := by
    field_simp
  rw [this, abs_mul, abs_inv, abs_of_pos hm]
  calc (μ.real S)⁻¹ * |∫ x in S, u x ∂μ - μ.real S * c| ≤ (μ.real S)⁻¹ * (C * μ.real S) := by
        gcongr
    _ = C := by field_simp

variable {W : Set (Vec d × ℝ)} {u : Vec d × ℝ → ℝ} {A β : ℝ}

/-- The pair bound of `W × W` restricted to `B × B'` and averaged twice. -/
theorem abs_setAverage_sub_setAverage_le
    (hW : ∀ᵐ p ∂((volume.restrict W).prod (volume.restrict W)),
      |u p.1 - u p.2| ≤ A * parabolicDist p.1 p.2 ^ β)
    (hβ : 0 ≤ β) (hA : 0 ≤ A) {B B' : Set (Vec d × ℝ)} (hB : MeasurableSet B)
    (hB' : MeasurableSet B') (hBW : B ⊆ W) (hB'W : B' ⊆ W) (hB0 : volume B ≠ 0)
    (hBt : volume B ≠ ∞) (hB'0 : volume B' ≠ 0) (hB't : volume B' ≠ ∞)
    (huB : IntegrableOn u B) (huB' : IntegrableOn u B') {M : ℝ}
    (hM : ∀ p ∈ B, ∀ q ∈ B', parabolicDist p q ≤ M) :
    |(⨍ p in B, u p) - ⨍ q in B', u q| ≤ A * M ^ β := by
  rw [Measure.prod_restrict] at hW
  have h1 : ∀ᵐ p ∂((volume : Measure ((Vec d × ℝ) × (Vec d × ℝ))).restrict (B ×ˢ B')),
      |u p.1 - u p.2| ≤ A * M ^ β := by
    have hsub := ae_restrict_of_ae_restrict_of_subset (prod_mono hBW hB'W) hW
    filter_upwards [hsub, ae_restrict_mem (hB.prod hB')] with p hp hmem
    refine hp.trans (mul_le_mul_of_nonneg_left ?_ hA)
    exact Real.rpow_le_rpow (parabolicDist_nonneg _ _) (hM _ hmem.1 _ hmem.2) hβ
  have hvol : (volume : Measure ((Vec d × ℝ) × (Vec d × ℝ))) =
      (volume : Measure (Vec d × ℝ)).prod volume := rfl
  rw [hvol, ← Measure.prod_restrict] at h1
  have h2 := Measure.ae_ae_of_ae_prod h1
  have h3 : ∀ᵐ x ∂(volume.restrict B), |u x - ⨍ q in B', u q| ≤ A * M ^ β := by
    filter_upwards [h2] with x hx
    rw [abs_sub_comm]
    refine abs_setAverage_sub_le hB'0 hB't huB' ?_
    filter_upwards [hx] with y hy
    rwa [abs_sub_comm]
  exact abs_setAverage_sub_le hB0 hBt huB h3

/-! ## The representative -/

/-- The averages of `u` over the sup-norm balls (cubes) `Metric.ball z (1/(n+1))` of `ℝ^d × ℝ`. -/
def avgSeq (u : Vec d × ℝ → ℝ) (z : Vec d × ℝ) (n : ℕ) : ℝ :=
  ⨍ w in Metric.ball z (1 / ((n : ℝ) + 1)), u w

/-- **The canonical representative**: the limit of `avgSeq u z`. -/
def holderRep (u : Vec d × ℝ → ℝ) (z : Vec d × ℝ) : ℝ :=
  limUnder atTop (avgSeq u z)

theorem radius_pos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat

theorem radius_anti {n m : ℕ} (h : n ≤ m) : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
  Nat.one_div_le_one_div h

theorem tendsto_radius : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Eventually the balls `B_{1/(n+1)}(z)` lie in the open set `W`. -/
theorem exists_ball_subset (hWo : IsOpen W) {z : Vec d × ℝ} (hz : z ∈ W) :
    ∃ N : ℕ, ∀ n, N ≤ n → Metric.ball z (1 / ((n : ℝ) + 1)) ⊆ W := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hWo z hz
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  exact ⟨N, fun n hn => (Metric.ball_subset_ball ((radius_anti hn).trans hN.le)).trans hball⟩

theorem volume_ball_ne_zero (z : Vec d × ℝ) {r : ℝ} (hr : 0 < r) : volume (Metric.ball z r) ≠ 0 :=
  (Metric.measure_ball_pos volume z hr).ne'

theorem volume_ball_ne_top (z : Vec d × ℝ) (r : ℝ) : volume (Metric.ball z r) ≠ ∞ :=
  measure_ball_lt_top.ne

/-- Two averages of `u` over balls in `W`. -/
theorem abs_avgSeq_sub_le
    (hW : ∀ᵐ p ∂((volume.restrict W).prod (volume.restrict W)),
      |u p.1 - u p.2| ≤ A * parabolicDist p.1 p.2 ^ β)
    (hβ : 0 ≤ β) (hA : 0 ≤ A) (hu : IntegrableOn u W) {z z' : Vec d × ℝ} {n m : ℕ}
    (hn : Metric.ball z (1 / ((n : ℝ) + 1)) ⊆ W) (hm : Metric.ball z' (1 / ((m : ℝ) + 1)) ⊆ W) :
    |avgSeq u z n - avgSeq u z' m| ≤
      A * (gauge d (1 / ((n : ℝ) + 1)) + parabolicDist z z' + gauge d (1 / ((m : ℝ) + 1))) ^ β := by
  refine abs_setAverage_sub_setAverage_le hW hβ hA Metric.isOpen_ball.measurableSet
    Metric.isOpen_ball.measurableSet hn hm (volume_ball_ne_zero _ (radius_pos n))
    (volume_ball_ne_top _ _) (volume_ball_ne_zero _ (radius_pos m)) (volume_ball_ne_top _ _)
    (hu.mono_set hn) (hu.mono_set hm) ?_
  intro p hp q hq
  have h1 : parabolicDist p z ≤ gauge d (1 / ((n : ℝ) + 1)) :=
    parabolicDist_le_gauge (Metric.mem_ball.1 hp).le
  have h2 : parabolicDist z' q ≤ gauge d (1 / ((m : ℝ) + 1)) := by
    rw [parabolicDist_comm]
    exact parabolicDist_le_gauge (Metric.mem_ball.1 hq).le
  calc parabolicDist p q ≤ parabolicDist p z + parabolicDist z q := parabolicDist_triangle _ _ _
    _ ≤ parabolicDist p z + (parabolicDist z z' + parabolicDist z' q) := by
        gcongr
        exact parabolicDist_triangle _ _ _
    _ ≤ _ := by linarith

theorem tendsto_gauge_radius :
    Tendsto (fun n : ℕ => gauge d (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
  have := (continuous_gauge (d := d)).tendsto 0
  rw [gauge_zero] at this
  exact this.comp tendsto_radius

/-- At a point of `W` the averages converge. -/
theorem tendsto_avgSeq (hWo : IsOpen W)
    (hW : ∀ᵐ p ∂((volume.restrict W).prod (volume.restrict W)),
      |u p.1 - u p.2| ≤ A * parabolicDist p.1 p.2 ^ β)
    (hβ : 0 < β) (hA : 0 ≤ A) (hu : IntegrableOn u W) {z : Vec d × ℝ} (hz : z ∈ W) :
    Tendsto (avgSeq u z) atTop (𝓝 (holderRep u z)) := by
  obtain ⟨N, hN⟩ := exists_ball_subset hWo hz
  have hc : CauchySeq (fun n => avgSeq u z (n + N)) := by
    refine cauchySeq_of_le_tendsto_0
      (fun k => A * (2 * gauge d (1 / (((k + N : ℕ) : ℝ) + 1))) ^ β) ?_ ?_
    · intro n m k hkn hkm
      rw [Real.dist_eq]
      have hb := abs_avgSeq_sub_le hW hβ.le hA hu (hN (n + N) (by omega)) (hN (m + N) (by omega))
      rw [parabolicDist_self, add_zero] at hb
      refine hb.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ hβ.le) hA)
      · exact add_nonneg (gauge_nonneg (radius_pos _).le) (gauge_nonneg (radius_pos _).le)
      · rw [two_mul]
        exact add_le_add (gauge_mono (radius_anti (by omega)))
          (gauge_mono (radius_anti (by omega)))
    · have h0 : Tendsto (fun k : ℕ => 2 * gauge d (1 / (((k + N : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
        have := (tendsto_gauge_radius (d := d)).comp (tendsto_add_atTop_nat N)
        simpa using this.const_mul 2
      have h1 := ((Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto.comp h0).const_mul A
      simpa [Real.zero_rpow hβ.ne'] using h1
  have hc' : CauchySeq (avgSeq u z) := (cauchySeq_shift N).1 hc
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc'
  exact tendsto_nhds_limUnder ⟨L, hL⟩

/-- The pair bound of `W × W` from a finite essential seminorm. -/
theorem ae_abs_sub_le_of_ess {β : ℝ} (hfin : essParabolicHolderSeminorm β W u ≠ ∞) :
    ∀ᵐ p ∂((volume.restrict W).prod (volume.restrict W)),
      |u p.1 - u p.2| ≤ (essParabolicHolderSeminorm β W u).toReal * parabolicDist p.1 p.2 ^ β := by
  filter_upwards [ae_le_essSup (f := fun p : (Vec d × ℝ) × (Vec d × ℝ) =>
    ENNReal.ofReal (|u p.1 - u p.2| / parabolicDist p.1 p.2 ^ β))] with p hp
  have hq := (ENNReal.ofReal_le_iff_le_toReal hfin).1 hp
  rcases (parabolicDist_nonneg p.1 p.2).eq_or_lt with h0 | hpos
  · rw [eq_of_parabolicDist_eq_zero h0.symm, sub_self, abs_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (parabolicDist_nonneg _ _) _)
  · rwa [div_le_iff₀ (Real.rpow_pos_of_pos hpos β)] at hq

variable (hWo : IsOpen W) (hβ : 0 < β) (hu : IntegrableOn u W)
  (hfin : essParabolicHolderSeminorm β W u ≠ ∞)
include hWo hβ hu hfin

/-- **The representative is Hölder on `W`** with the essential seminorm as constant. -/
theorem abs_holderRep_sub_le {z w : Vec d × ℝ} (hz : z ∈ W) (hw : w ∈ W) :
    |holderRep u z - holderRep u w| ≤
      (essParabolicHolderSeminorm β W u).toReal * parabolicDist z w ^ β := by
  set A := (essParabolicHolderSeminorm β W u).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hW := ae_abs_sub_le_of_ess hfin
  obtain ⟨N, hN⟩ := exists_ball_subset hWo hz
  obtain ⟨N', hN'⟩ := exists_ball_subset hWo hw
  have hlim := ((tendsto_avgSeq hWo hW hβ hA hu hz).sub (tendsto_avgSeq hWo hW hβ hA hu hw)).abs
  have hg : Tendsto (fun n : ℕ => gauge d (1 / ((n : ℝ) + 1)) + parabolicDist z w +
      gauge d (1 / ((n : ℝ) + 1))) atTop (𝓝 (parabolicDist z w)) := by
    have := ((tendsto_gauge_radius (d := d)).add_const (parabolicDist z w)).add
      (tendsto_gauge_radius (d := d))
    simpa using this
  have hr := ((Real.continuousAt_rpow_const _ β (Or.inr hβ.le)).tendsto.comp hg).const_mul A
  refine le_of_tendsto_of_tendsto hlim hr ?_
  filter_upwards [eventually_ge_atTop (max N N')] with n hn
  exact abs_avgSeq_sub_le hW hβ.le hA hu (hN n (le_of_max_le_left hn)) (hN' n (le_of_max_le_right hn))

/-- **The representative is continuous on `W`.** -/
theorem continuousOn_holderRep : ContinuousOn (holderRep u) W := by
  intro z hz
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hρ : Tendsto (fun w => (essParabolicHolderSeminorm β W u).toReal *
      parabolicDist w z ^ β) (𝓝[W] z) (𝓝 0) := by
    have h1 : Tendsto (fun w => parabolicDist w z) (𝓝[W] z) (𝓝 0) := by
      have := ((continuous_parabolicDist_left z).tendsto z).mono_left (nhdsWithin_le_nhds (s := W))
      rwa [parabolicDist_self] at this
    have h2 := ((Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto.comp h1).const_mul
      (essParabolicHolderSeminorm β W u).toReal
    simpa [Real.zero_rpow hβ.ne'] using h2
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hρ
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [Real.dist_eq]
  exact abs_holderRep_sub_le hWo hβ hu hfin hw hz

/-- **The representative equals `u` almost everywhere on `W`.** -/
theorem holderRep_ae_eq : holderRep u =ᵐ[volume.restrict W] u := by
  set A := (essParabolicHolderSeminorm β W u).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hW := ae_abs_sub_le_of_ess hfin
  have h2 := Measure.ae_ae_of_ae_prod hW
  filter_upwards [h2, ae_restrict_mem hWo.measurableSet] with p hp hpW
  obtain ⟨N, hN⟩ := exists_ball_subset hWo hpW
  have hlim : Tendsto (avgSeq u p) atTop (𝓝 (u p)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hb : Tendsto (fun n : ℕ => A * gauge d (1 / ((n : ℝ) + 1)) ^ β) atTop (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto.comp
        (tendsto_gauge_radius (d := d))).const_mul A
      simpa [Real.zero_rpow hβ.ne'] using this
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hb
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.dist_eq]
    refine abs_setAverage_sub_le (volume_ball_ne_zero _ (radius_pos n)) (volume_ball_ne_top _ _)
      (hu.mono_set (hN n hn)) ?_
    have hsub := ae_restrict_of_ae_restrict_of_subset (hN n hn) hp
    filter_upwards [hsub, ae_restrict_mem Metric.isOpen_ball.measurableSet] with q hq hqB
    rw [abs_sub_comm]
    refine hq.trans (mul_le_mul_of_nonneg_left ?_ hA)
    refine Real.rpow_le_rpow (parabolicDist_nonneg _ _) ?_ hβ.le
    rw [parabolicDist_comm]
    exact parabolicDist_le_gauge (Metric.mem_ball.1 hqB).le
  exact tendsto_nhds_unique (tendsto_avgSeq hWo hW hβ hA hu hpW) hlim

/-- The pointwise parabolic Hölder seminorm of the representative on `W` is at most the
essential one. -/
theorem parabolicHolderSeminorm_holderRep_le :
    parabolicHolderSeminorm β W (holderRep u) ≤ essParabolicHolderSeminorm β W u := by
  unfold parabolicHolderSeminorm
  refine iSup₂_le fun z hz => iSup₂_le fun w hw => ?_
  rw [← ENNReal.ofReal_toReal hfin]
  apply ENNReal.ofReal_le_ofReal
  rcases (parabolicDist_nonneg z w).eq_or_lt with h0 | hpos
  · rw [← h0, Real.zero_rpow hβ.ne', div_zero]
    exact ENNReal.toReal_nonneg
  · rw [div_le_iff₀ (Real.rpow_pos_of_pos hpos β)]
    exact abs_holderRep_sub_le hWo hβ hu hfin hz hw

omit hβ hfin in
/-- **The representative is bounded by the essential supremum** of `u` on `W`. -/
theorem abs_holderRep_le_essSupNorm (hβ : 0 < β) (hfin : essParabolicHolderSeminorm β W u ≠ ⊤)
    (hsup : essSupNorm W u ≠ ⊤) {z : Vec d × ℝ} (hz : z ∈ W) :
    |holderRep u z| ≤ (essSupNorm W u).toReal := by
  have hA : 0 ≤ (essParabolicHolderSeminorm β W u).toReal := ENNReal.toReal_nonneg
  have hW := ae_abs_sub_le_of_ess hfin
  have hb : ∀ᵐ p ∂(volume.restrict W), |u p| ≤ (essSupNorm W u).toReal := by
    filter_upwards [ae_le_essSup (f := fun p => ENNReal.ofReal |u p|)
      (μ := volume.restrict W)] with p hp
    exact (ENNReal.ofReal_le_iff_le_toReal hsup).1 hp
  obtain ⟨N, hN⟩ := exists_ball_subset hWo hz
  refine le_of_tendsto (tendsto_avgSeq hWo hW hβ hA hu hz).abs ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  have h := abs_setAverage_sub_le (c := 0) (volume_ball_ne_zero z (radius_pos n))
    (volume_ball_ne_top _ _) (hu.mono_set (hN n hn))
    (by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hN n hn) hb] with p hp
      rwa [sub_zero])
  rwa [sub_zero] at h

end HolderRep

end QSH
