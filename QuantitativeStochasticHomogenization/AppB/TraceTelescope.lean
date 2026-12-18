import QuantitativeStochasticHomogenization.AppB.TraceConeCubes

/-!
# Telescoping over the cone cubes

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.15 (Sobolev trace theorem, (B.10) with the Besov norm). No printed proof
(p. 470: a special case of [82, Chap. VII, Theorem 1], see also [94]; neither source
available); the proof formalized here is a standard argument, reconstructed, not compared with the
sources (no deviation row): averages over cubes in the cones of the Lipschitz charts.

For a chart direction `(Q, i)`, a constant `L`, a base height `t₀ > 0` and a continuous `f`,
`coneMean Q i L t₀ f y j` is the mean of `f` over the cone cube `Q_j⁺(y)` of height `t₀ 2^{-j}`
and `coneIncrement Q i L t₀ f y j = |(f)_{Q_{j+1}⁺(y)} − (f)_{Q_j⁺(y)}|`.

* `enorm_sub_le_tsum_of_tendsto`: `|a − m_k| ≤ ∑_{j ≥ k} |m_{j+1} − m_j|` for `m_n → a`;
* `tendsto_coneMean`: the means converge to `f y` (continuity of `f`);
* `enorm_sub_coneMean_le` (C1): `|f(y) − (f)_{Q_k⁺(y)}| ≤ ∑_{j ≥ k} a_j⁺(y)`;
* `enorm_sub_le_coneIncrement` (C2): `|f(x) − f(y)| ≤ ∑_{j ≥ k} a_j⁺(x) +
  |(f)_{Q_k⁺(x)} − (f)_{Q_k⁺(y)}| + ∑_{j ≥ k} a_j⁺(y)`;
* `dist_le_of_mem_coneCube`: points of `Q_t⁺(x)` and `Q_t⁺(y)` are at distance `≤ 4t + |x − y|`
  (the middle term compares averages over nearby cubes);
* `measurable_coneMean`, `measurable_coneIncrement`: measurability in `y`.

Distances are those of the supremum norm of `Vec d`.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal NNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Telescoping for a convergent sequence**: if `m_n → a`, then
`|a − m_k| ≤ ∑_j |m_{k+j+1} − m_{k+j}|`. -/
theorem enorm_sub_le_tsum_of_tendsto {m : ℕ → ℝ} {a : ℝ} (hm : Tendsto m atTop (𝓝 a))
    (k : ℕ) : ‖a - m k‖ₑ ≤ ∑' j, ‖m (k + j + 1) - m (k + j)‖ₑ := by
  have hT : ∀ n, ‖m (k + n) - m k‖ₑ ≤ ∑' j, ‖m (k + j + 1) - m (k + j)‖ₑ := by
    intro n
    refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range n))
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      calc ‖m (k + (n + 1)) - m k‖ₑ
          = ‖(m (k + n + 1) - m (k + n)) + (m (k + n) - m k)‖ₑ := by
            rw [← add_assoc]
            congr 1
            ring
        _ ≤ ‖m (k + n + 1) - m (k + n)‖ₑ + ‖m (k + n) - m k‖ₑ := enorm_add_le _ _
        _ ≤ _ := by
            rw [add_comm]
            gcongr
  have h1 : Tendsto (fun n => m (k + n)) atTop (𝓝 a) := by
    refine ((tendsto_add_atTop_iff_nat k).2 hm).congr fun n => ?_
    rw [add_comm]
  have hlim : Tendsto (fun n => ‖m (k + n) - m k‖ₑ) atTop (𝓝 ‖a - m k‖ₑ) :=
    (continuous_enorm.tendsto _).comp (h1.sub tendsto_const_nhds)
  exact le_of_tendsto' hlim hT

/-- The mean `(f)_{Q_j⁺(y)}` of `f` over the cone cube of height `t₀ 2^{-j}` above `y`. -/
def coneMean (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (L : ℝ≥0) (t₀ : ℝ) (f : Vec d → ℝ)
    (y : Vec d) (j : ℕ) : ℝ :=
  ⨍ w in coneCube Q i L y (t₀ * (2⁻¹ : ℝ) ^ j), f w

/-- The increment `a_j⁺(y) = |(f)_{Q_{j+1}⁺(y)} − (f)_{Q_j⁺(y)}|`. -/
def coneIncrement (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (L : ℝ≥0) (t₀ : ℝ)
    (f : Vec d → ℝ) (y : Vec d) (j : ℕ) : ℝ≥0∞ :=
  ‖coneMean Q i L t₀ f y (j + 1) - coneMean Q i L t₀ f y j‖ₑ

/-- **(C1), the limit.** For a continuous `f`, the means over the cone cubes `Q_j⁺(y)` converge
to `f y`. -/
theorem tendsto_coneMean {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin d) (L : ℝ≥0) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {f : Vec d → ℝ} (hf : Continuous f) (y : Vec d) :
    Tendsto (coneMean Q i L t₀ f y) atTop (𝓝 (f y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hf y (ε / 2) (by positivity)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (2 * t₀) by positivity)
    (by norm_num : (2⁻¹ : ℝ) < 1)
  refine ⟨n, fun j hj => ?_⟩
  have htpos : 0 < t₀ * (2⁻¹ : ℝ) ^ j := by positivity
  have htδ : 2 * (t₀ * (2⁻¹ : ℝ) ^ j) < δ := by
    have h1 : (2⁻¹ : ℝ) ^ j ≤ (2⁻¹ : ℝ) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    have h2 : (2⁻¹ : ℝ) ^ n * (2 * t₀) < δ := (lt_div_iff₀ (by positivity)).1 hn
    have h3 := mul_le_mul_of_nonneg_left h1 ht₀.le
    linarith
  have hmem : coneMean Q i L t₀ f y j ∈ Metric.closedBall (f y) (ε / 2) := by
    unfold coneMean
    refine Convex.set_average_mem (convex_closedBall _ _) Metric.isClosed_closedBall
      (volume_cube_ne_zero _ (mul_pos (coneRatio_pos d L) htpos)) (volume_cube_lt_top _ _).ne
      ?_ (continuous_integrableOn_cube hf _ (mul_pos (coneRatio_pos d L) htpos).le)
    refine ae_restrict_of_forall_mem (measurableSet_cube_eq _ _) fun w hw => ?_
    have hw' := coneCube_subset_cube hQ i L y htpos hw
    rw [Metric.mem_closedBall]
    refine (hball w ?_).le
    rw [dist_pi_lt_iff hδ]
    intro l
    rw [Real.dist_eq]
    have := hw' l
    linarith
  rw [Metric.mem_closedBall] at hmem
  linarith

/-- **(C1).** `|f(y) − (f)_{Q_k⁺(y)}| ≤ ∑_{j ≥ k} a_j⁺(y)` for a continuous `f`. -/
theorem enorm_sub_coneMean_le {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin d) (L : ℝ≥0) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {f : Vec d → ℝ} (hf : Continuous f) (y : Vec d) (k : ℕ) :
    ‖f y - coneMean Q i L t₀ f y k‖ₑ ≤ ∑' j, coneIncrement Q i L t₀ f y (k + j) :=
  enorm_sub_le_tsum_of_tendsto (tendsto_coneMean hQ i L ht₀ hf y) k

/-- **(C2).** For a continuous `f`, `|f(x) − f(y)| ≤ ∑_{j ≥ k} a_j⁺(x) +
|(f)_{Q_k⁺(x)} − (f)_{Q_k⁺(y)}| + ∑_{j ≥ k} a_j⁺(y)`. -/
theorem enorm_sub_le_coneIncrement {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin d) (L : ℝ≥0) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {f : Vec d → ℝ} (hf : Continuous f) (x y : Vec d) (k : ℕ) :
    ‖f x - f y‖ₑ ≤ ∑' j, coneIncrement Q i L t₀ f x (k + j) +
      ‖coneMean Q i L t₀ f x k - coneMean Q i L t₀ f y k‖ₑ +
        ∑' j, coneIncrement Q i L t₀ f y (k + j) := by
  have e : f x - f y = ((f x - coneMean Q i L t₀ f x k) +
      (coneMean Q i L t₀ f x k - coneMean Q i L t₀ f y k)) -
        (f y - coneMean Q i L t₀ f y k) := by ring
  rw [e]
  refine enorm_sub_le.trans ?_
  gcongr
  · refine (enorm_add_le _ _).trans ?_
    gcongr
    exact enorm_sub_coneMean_le hQ i L ht₀ hf x k
  · exact enorm_sub_coneMean_le hQ i L ht₀ hf y k

/-- Points of the cone cubes `Q_t⁺(x)` and `Q_t⁺(y)` are at distance `≤ 4t + |x − y|`. -/
theorem dist_le_of_mem_coneCube {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin d) (L : ℝ≥0) {x y z w : Vec d} {t : ℝ}
    (ht : 0 < t) (hz : z ∈ coneCube Q i L x t) (hw : w ∈ coneCube Q i L y t) :
    dist z w ≤ 4 * t + dist x y := by
  have hz' := coneCube_subset_cube hQ i L x ht hz
  have hw' := coneCube_subset_cube hQ i L y ht hw
  have h0 : 0 ≤ dist x y := dist_nonneg
  refine (dist_pi_le_iff (by linarith)).2 fun l => ?_
  rw [Real.dist_eq]
  obtain ⟨h1, h2⟩ := abs_lt.1 (hz' l)
  obtain ⟨h3, h4⟩ := abs_lt.1 (hw' l)
  have h5 : |x l - y l| ≤ dist x y := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x y l
  obtain ⟨h6, h7⟩ := abs_le.1 h5
  rw [abs_le]
  constructor <;> linarith

/-- The set of pairs `(y, w)` with `w ∈ Q_t⁺(y)` is open. -/
theorem isOpen_setOf_mem_coneCube (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (L : ℝ≥0)
    (t : ℝ) : IsOpen {p : Vec d × Vec d | p.2 ∈ coneCube Q i L p.1 t} := by
  have e : {p : Vec d × Vec d | p.2 ∈ coneCube Q i L p.1 t} = ⋂ l : Fin d,
      {p : Vec d × Vec d | |p.2 l - (p.1 + t • coneDirection Q i) l| < coneRatio d L * t / 2} := by
    ext p
    simp [coneCube, cube, coneCubeCenter]
  rw [e]
  refine isOpen_iInter_of_finite fun l => isOpen_lt ?_ continuous_const
  exact (((continuous_apply l).comp continuous_snd).sub
    ((continuous_apply l).comp (continuous_fst.add continuous_const))).abs

/-- **Measurability in `y`** of the mean of `f` over `Q_t⁺(y)`, for a continuous `f`. -/
theorem measurable_setAverage_coneCube (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (L : ℝ≥0)
    (t : ℝ) {f : Vec d → ℝ} (hf : Continuous f) :
    Measurable fun y => ⨍ w in coneCube Q i L y t, f w := by
  have hF : StronglyMeasurable (uncurry fun y w => (coneCube Q i L y t).indicator f w) := by
    have e : (uncurry fun y w => (coneCube Q i L y t).indicator f w) =
        {p : Vec d × Vec d | p.2 ∈ coneCube Q i L p.1 t}.indicator (fun p => f p.2) := by
      ext ⟨y, w⟩
      rfl
    rw [e]
    exact (hf.comp continuous_snd).stronglyMeasurable.indicator
      (isOpen_setOf_mem_coneCube Q i L t).measurableSet
  have hI := hF.integral_prod_right (ν := (volume : Measure (Vec d)))
  have e : (fun y => ⨍ w in coneCube Q i L y t, f w) = fun y =>
      (volume.real (cube (0 : Vec d) (coneRatio d L * t)))⁻¹ •
        ∫ w, (coneCube Q i L y t).indicator f w := by
    funext y
    rw [setAverage_eq, integral_indicator (s := coneCube Q i L y t) (measurableSet_cube_eq _ _)]
    simp only [measureReal_def, coneCube, volume_cube_eq_ofReal_pow]
  rw [e]
  exact (measurable_const (a := (volume.real (cube (0 : Vec d) (coneRatio d L * t)))⁻¹)).smul
    hI.measurable

/-- **Measurability in `y`** of the mean `(f)_{Q_j⁺(y)}`, for a continuous `f`. -/
theorem measurable_coneMean (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (L : ℝ≥0) (t₀ : ℝ)
    {f : Vec d → ℝ} (hf : Continuous f) (j : ℕ) :
    Measurable fun y => coneMean Q i L t₀ f y j :=
  measurable_setAverage_coneCube Q i L _ hf

/-- **Measurability in `y`** of the increment `a_j⁺(y)`, for a continuous `f`. -/
theorem measurable_coneIncrement (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (L : ℝ≥0) (t₀ : ℝ)
    {f : Vec d → ℝ} (hf : Continuous f) (j : ℕ) :
    Measurable fun y => coneIncrement Q i L t₀ f y j :=
  ((measurable_coneMean Q i L t₀ hf (j + 1)).sub (measurable_coneMean Q i L t₀ hf j)).enorm

end QSH
