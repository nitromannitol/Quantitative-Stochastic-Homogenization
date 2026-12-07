import QuantitativeStochasticHomogenization.AppB.TraceStatements
import QuantitativeStochasticHomogenization.Ch06.Sec02.FracPoincare

/-!
# The trace bound along one Lipschitz graph

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.15 (Sobolev trace theorem), the part of the proof for one graph.

For an orthogonal matrix `Q`, a coordinate `i` and a measurable function `γ` of the other `d - 1`
coordinates, `graphMap Q i γ x' = Qᵀ (x', γ x')` (the graph of `γ` in the chart `(Q, i)`, with the
value `γ x'` inserted at the coordinate `i`). Let `p ∈ (1, ∞)`, `α ∈ (1/p, 1]`, let `A` be a
measurable set of horizontal coordinates and `W` a set containing the unit cube `cube (Φ x') 1`
for every `x' ∈ A`. Then for every continuous `f` (with a weak gradient on `W` if `α = 1`)

`∫_A |f(Φ x')|^p dx' ≤ C(d, α, p) (‖f‖_{L^p(W)} + [f]_{W^{α,p}(W)})^p`
(`exists_lintegral_enorm_graphMap_le`); the constant depends neither on `γ` (beyond its
measurability) nor on the chart, nor on `A`.

The proof is that of the book. Write `Q_k(z)` for the cube `cube z 2^{-k}`.

* `exists_enorm_sub_setAverage_cube_le`: for a continuous `f`, the averages of `f` over `Q_k(z)`
  converge to `f(z)`;
* `enorm_le_add_tsum_of_continuous`: the telescoping bound
  `|f(z)| ≤ |(f)_{Q_0}| + ∑_k |(f)_{Q_{k+1}} - (f)_{Q_k}|`;
* `enorm_setAverage_sub_le_of_poincare`: each difference is at most `|Q_{k+1}|^{-1/p}` times the
  `L^p(Q_k)` distance of `f` to its mean, which the Poincaré inequality on cubes bounds by
  `C 2^{-kα} [f]_{W^{α,p}(Q_k)}`;
* `lintegral_lintegral_cube_graphMap_le`: for a function `H ≥ 0`, Tonelli's theorem in
  `(x', x)` and the bound `λ^{d-1}{x' : x ∈ Q_s(Φ x')} ≤ (d s)^{d-1}` give
  `∫_A ∫_{Q_s(Φ x')} H dx dx' ≤ (d s)^{d-1} ∫_W H` (`volume_graphMap_preimage_cube_le`; it uses only
  the measurability of `γ`);
* `lintegral_tsum_rpow_le`: Minkowski's inequality for a series, with which the `k`-th term, of
  norm `≤ C 2^{-k(α - 1/p)} [f]_{W^{α,p}(W)}` in `L^p(A)`, is summed since `α > 1/p`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Matrix Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The graph map -/

/-- The point of `ℝ^d` whose coordinates other than `i` are `x'` and whose `i`-th coordinate is
`t`. -/
def insertCoord (i : Fin d) (x' : {k : Fin d // k ≠ i} → ℝ) (t : ℝ) : Vec d :=
  fun j => if h : j = i then t else x' ⟨j, h⟩

theorem insertCoord_apply_ne (i : Fin d) (x' : {k : Fin d // k ≠ i} → ℝ) (t : ℝ)
    (j : {k : Fin d // k ≠ i}) : insertCoord i x' t j.1 = x' j := by
  simp [insertCoord, j.2]

/-- The graph map `x' ↦ Qᵀ (x', γ x')` of the chart `(Q, i)` and the function `γ`. -/
def graphMap (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ) (x' : {k : Fin d // k ≠ i} → ℝ) : Vec d :=
  Qᵀ *ᵥ insertCoord i x' (γ x')

theorem measurable_graphMap {Q : Matrix (Fin d) (Fin d) ℝ} {i : Fin d}
    {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : Measurable γ) : Measurable (graphMap Q i γ) := by
  have hv : Measurable fun x' => insertCoord i x' (γ x') := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases h : j = i
    · simpa [insertCoord, h] using hγ
    · simp only [insertCoord, h, dite_false]
      exact measurable_pi_apply _
  exact (continuous_const.matrix_mulVec continuous_id).measurable.comp hv

theorem abs_apply_le_one_of_mem_orthogonalGroup {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (j l : Fin d) : |Q j l| ≤ 1 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 hQ) j) j
  simp [Matrix.mul_apply] at h
  have : Q j l * Q j l ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun k => Q j k * Q j k) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ l)
  exact abs_le_one_iff_mul_self_le_one.2 this

theorem abs_sub_le_of_mem_cube_graphMap {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} {x' : {k : Fin d // k ≠ i} → ℝ} {s : ℝ} {y : Vec d}
    (hy : y ∈ cube (graphMap Q i γ x') s) (j : {k : Fin d // k ≠ i}) :
    |(Q *ᵥ y) j.1 - x' j| ≤ d * s / 2 := by
  have h1 : Q *ᵥ graphMap Q i γ x' = insertCoord i x' (γ x') :=
    mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ _
  have h2 : (Q *ᵥ y) j.1 - x' j = ∑ l, Q j.1 l * (y l - graphMap Q i γ x' l) := by
    have : (Q *ᵥ y) j.1 - (Q *ᵥ graphMap Q i γ x') j.1 =
        ∑ l, Q j.1 l * (y l - graphMap Q i γ x' l) := by
      simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [h1, insertCoord_apply_ne] at this
    exact this
  rw [h2]
  calc |∑ l, Q j.1 l * (y l - graphMap Q i γ x' l)|
      ≤ ∑ l, |Q j.1 l * (y l - graphMap Q i γ x' l)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin d, s / 2 := Finset.sum_le_sum fun l _ => by
        rw [abs_mul]
        calc |Q j.1 l| * |y l - graphMap Q i γ x' l| ≤ 1 * (s / 2) :=
              mul_le_mul (abs_apply_le_one_of_mem_orthogonalGroup hQ _ _) (hy l).le
                (abs_nonneg _) zero_le_one
          _ = s / 2 := one_mul _
    _ = d * s / 2 := by simp; ring

theorem card_subtype_ne_eq (i : Fin d) : Fintype.card {k : Fin d // k ≠ i} = d - 1 := by
  simp

/-- **The projection bound**: `λ^{d-1}{x' : y ∈ cube (Φ x') s} ≤ (d s)^{d-1}`. -/
theorem volume_graphMap_preimage_cube_le {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    (γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ) (y : Vec d) {s : ℝ} :
    volume {x' | y ∈ cube (graphMap Q i γ x') s} ≤ ENNReal.ofReal (d * s) ^ (d - 1) := by
  calc volume {x' | y ∈ cube (graphMap Q i γ x') s}
      ≤ volume (Set.pi Set.univ fun j : {k : Fin d // k ≠ i} =>
          Icc ((Q *ᵥ y) j.1 - d * s / 2) ((Q *ᵥ y) j.1 + d * s / 2)) := by
        refine measure_mono fun x' hx' j _ => ?_
        have := abs_sub_le_of_mem_cube_graphMap hQ hx' j
        rw [abs_le] at this
        constructor <;> linarith [this.1, this.2]
    _ = ENNReal.ofReal (d * s) ^ (d - 1) := by
        rw [volume_pi_pi]
        have h : ∀ j : {k : Fin d // k ≠ i}, volume
            (Icc ((Q *ᵥ y) j.1 - d * s / 2) ((Q *ᵥ y) j.1 + d * s / 2)) =
            ENNReal.ofReal (d * s) := fun j => by
          rw [Real.volume_Icc]
          congr 1
          ring
        simp only [h, Finset.prod_const, Finset.card_univ, card_subtype_ne_eq]

/-! ## Tonelli along the graph -/

theorem measurableSet_mem_cube_graphMap {Q : Matrix (Fin d) (Fin d) ℝ} {i : Fin d}
    {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : Measurable γ) (s : ℝ) :
    MeasurableSet {p : ({k : Fin d // k ≠ i} → ℝ) × Vec d | p.2 ∈ cube (graphMap Q i γ p.1) s} := by
  have hΦ := measurable_graphMap (Q := Q) hγ
  have : {p : ({k : Fin d // k ≠ i} → ℝ) × Vec d | p.2 ∈ cube (graphMap Q i γ p.1) s} =
      ⋂ l : Fin d, {p | |p.2 l - graphMap Q i γ p.1 l| < s / 2} := by
    ext p
    simp [cube]
  rw [this]
  refine MeasurableSet.iInter fun l => ?_
  refine measurableSet_lt ?_ measurable_const
  exact continuous_abs.measurable.comp
    (((measurable_pi_apply l).comp measurable_snd).sub
      ((measurable_pi_apply l).comp (hΦ.comp measurable_fst)))

theorem measurable_lintegral_cube_graphMap {Q : Matrix (Fin d) (Fin d) ℝ} {i : Fin d}
    {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : Measurable γ) (s : ℝ) {H : Vec d → ℝ≥0∞}
    (hH : Measurable H) :
    Measurable fun x' => ∫⁻ x in cube (graphMap Q i γ x') s, H x := by
  have hF : Measurable fun p : ({k : Fin d // k ≠ i} → ℝ) × Vec d =>
      {p : ({k : Fin d // k ≠ i} → ℝ) × Vec d | p.2 ∈ cube (graphMap Q i γ p.1) s}.indicator
        (fun p => H p.2) p := (hH.comp measurable_snd).indicator (measurableSet_mem_cube_graphMap hγ s)
  have := hF.lintegral_prod_right' (ν := volume)
  convert this using 2 with x'
  rw [← lintegral_indicator (measurableSet_cube_eq _ _)]
  refine lintegral_congr fun x => ?_
  simp [Set.indicator]

/-- **Tonelli along the graph**: for measurable `H ≥ 0`,
`∫_A ∫_{cube (Φ x') s} H dx dx' ≤ (d s)^{d-1} ∫_W H`, if the cubes lie in `W`. -/
theorem lintegral_lintegral_cube_graphMap_le {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : Measurable γ)
    {A : Set ({k : Fin d // k ≠ i} → ℝ)} (s : ℝ) {W : Set (Vec d)}
    (hAW : ∀ x' ∈ A, cube (graphMap Q i γ x') s ⊆ W) {H : Vec d → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ x' in A, ∫⁻ x in cube (graphMap Q i γ x') s, H x ≤
      ENNReal.ofReal (d * s) ^ (d - 1) * ∫⁻ x in W, H x := by
  have hΦ : Measurable (graphMap Q i γ) := measurable_graphMap hγ
  have hset := measurableSet_mem_cube_graphMap (Q := Q) hγ s
  have hF : Measurable fun p : ({k : Fin d // k ≠ i} → ℝ) × Vec d =>
      {p : ({k : Fin d // k ≠ i} → ℝ) × Vec d | p.2 ∈ cube (graphMap Q i γ p.1) s}.indicator
        (fun p => H p.2) p := (hH.comp measurable_snd).indicator hset
  set U : Set (Vec d) := ⋃ x' ∈ A, cube (graphMap Q i γ x') s with hU
  have hUo : IsOpen U := isOpen_biUnion fun x' _ => isOpen_cube_eq _ _
  have hUW : U ⊆ W := iUnion₂_subset hAW
  calc ∫⁻ x' in A, ∫⁻ x in cube (graphMap Q i γ x') s, H x
      = ∫⁻ x' in A, ∫⁻ x, {p : ({k : Fin d // k ≠ i} → ℝ) × Vec d |
          p.2 ∈ cube (graphMap Q i γ p.1) s}.indicator (fun p => H p.2) (x', x) := by
        refine lintegral_congr fun x' => ?_
        rw [← lintegral_indicator (measurableSet_cube_eq _ _)]
        refine lintegral_congr fun x => ?_
        simp [Set.indicator]
    _ = ∫⁻ x, ∫⁻ x' in A, {p : ({k : Fin d // k ≠ i} → ℝ) × Vec d |
          p.2 ∈ cube (graphMap Q i γ p.1) s}.indicator (fun p => H p.2) (x', x) :=
        lintegral_lintegral_swap hF.aemeasurable
    _ ≤ ∫⁻ x, U.indicator (fun x => ENNReal.ofReal (d * s) ^ (d - 1) * H x) x := by
        refine lintegral_mono fun x => ?_
        have hsec : MeasurableSet {x' | x ∈ cube (graphMap Q i γ x') s} := by
          have : {x' | x ∈ cube (graphMap Q i γ x') s} = graphMap Q i γ ⁻¹' cube x s := by
            ext x'
            exact mem_cube_comm
          rw [this]
          exact hΦ (measurableSet_cube_eq x s)
        have h1 : (∫⁻ x' in A, {p : ({k : Fin d // k ≠ i} → ℝ) × Vec d |
            p.2 ∈ cube (graphMap Q i γ p.1) s}.indicator (fun p => H p.2) (x', x)) =
            H x * (volume.restrict A) {x' | x ∈ cube (graphMap Q i γ x') s} := by
          rw [← lintegral_indicator_const hsec]
          refine lintegral_congr fun x' => ?_
          simp [Set.indicator]
        rw [h1, Measure.restrict_apply hsec]
        by_cases hx : x ∈ U
        · rw [Set.indicator_of_mem hx, mul_comm]
          gcongr
          exact (measure_mono inter_subset_left).trans (volume_graphMap_preimage_cube_le hQ γ x)
        · rw [Set.indicator_of_notMem hx]
          have : {x' | x ∈ cube (graphMap Q i γ x') s} ∩ A = ∅ := by
            refine eq_empty_of_forall_notMem fun x' hx' => hx ?_
            exact mem_biUnion hx'.2 hx'.1
          simp [this]
    _ = ENNReal.ofReal (d * s) ^ (d - 1) * ∫⁻ x in U, H x := by
        rw [lintegral_indicator hUo.measurableSet, lintegral_const_mul _ hH]
    _ ≤ ENNReal.ofReal (d * s) ^ (d - 1) * ∫⁻ x in W, H x := by
        gcongr

/-! ## Minkowski's inequality for a series -/

theorem lintegral_tsum_rpow_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {q : ℝ}
    (hq : 1 ≤ q) {g : ℕ → X → ℝ≥0∞} (hg : ∀ k, AEMeasurable (g k) μ) :
    (∫⁻ x, (∑' k, g k x) ^ q ∂μ) ^ (1 / q) ≤ ∑' k, (∫⁻ x, g k x ^ q ∂μ) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hfin : ∀ n : ℕ, (∫⁻ x, (∑ k ∈ Finset.range n, g k x) ^ q ∂μ) ^ (1 / q) ≤
      ∑ k ∈ Finset.range n, (∫⁻ x, g k x ^ q ∂μ) ^ (1 / q) := by
    intro n
    induction n with
    | zero => simp [ENNReal.zero_rpow_of_pos hq0, hq0]
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      calc (∫⁻ x, (∑ k ∈ Finset.range n, g k x + g n x) ^ q ∂μ) ^ (1 / q)
          ≤ (∫⁻ x, (∑ k ∈ Finset.range n, g k x) ^ q ∂μ) ^ (1 / q) +
              (∫⁻ x, g n x ^ q ∂μ) ^ (1 / q) :=
            ENNReal.lintegral_Lp_add_le (Finset.aemeasurable_fun_sum _ fun k _ => hg k) (hg n) hq
        _ ≤ _ := by gcongr
  have hsup : ∀ x, (∑' k, g k x) ^ q = ⨆ n : ℕ, (∑ k ∈ Finset.range n, g k x) ^ q := fun x => by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact (ENNReal.monotone_rpow_of_nonneg hq0.le).map_iSup_of_continuousAt
      ENNReal.continuous_rpow_const.continuousAt (by simp [ENNReal.zero_rpow_of_pos hq0])
  have hmono : ∀ x, Monotone fun n : ℕ => (∑ k ∈ Finset.range n, g k x) ^ q := fun x m n hmn =>
    ENNReal.monotone_rpow_of_nonneg hq0.le (Finset.sum_le_sum_of_subset (Finset.range_mono hmn))
  have hint : ∫⁻ x, (∑' k, g k x) ^ q ∂μ =
      ⨆ n : ℕ, ∫⁻ x, (∑ k ∈ Finset.range n, g k x) ^ q ∂μ := by
    simp_rw [hsup]
    exact lintegral_iSup' (fun n => (Finset.aemeasurable_fun_sum _ fun k _ => hg k).pow_const q)
      (Eventually.of_forall hmono)
  have hbound : (∫⁻ x, (∑' k, g k x) ^ q ∂μ) ≤ (∑' k, (∫⁻ x, g k x ^ q ∂μ) ^ (1 / q)) ^ q := by
    rw [hint]
    refine iSup_le fun n => ?_
    have h1 : (∫⁻ x, (∑ k ∈ Finset.range n, g k x) ^ q ∂μ) ^ (1 / q) ≤
        ∑' k, (∫⁻ x, g k x ^ q ∂μ) ^ (1 / q) :=
      (hfin n).trans (ENNReal.sum_le_tsum _)
    calc (∫⁻ x, (∑ k ∈ Finset.range n, g k x) ^ q ∂μ)
        = ((∫⁻ x, (∑ k ∈ Finset.range n, g k x) ^ q ∂μ) ^ (1 / q)) ^ q := by
          rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow h1 hq0.le
  calc (∫⁻ x, (∑' k, g k x) ^ q ∂μ) ^ (1 / q)
      ≤ ((∑' k, (∫⁻ x, g k x ^ q ∂μ) ^ (1 / q)) ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow hbound (one_div_pos.2 hq0).le
    _ = _ := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

/-! ## Averages over cubes of a continuous function -/

theorem integrableOn_cube_of_continuous {f : Vec d → ℝ} (hf : Continuous f) (z : Vec d) {s : ℝ}
    (hs : 0 ≤ s) : IntegrableOn f (cube z s) := by
  refine (hf.continuousOn.integrableOn_compact (isCompact_closedBall z s)).mono_set ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_pi_le_iff hs]
  intro l
  rw [Real.dist_eq]
  have := hx l
  linarith

/-- For a continuous `f`, the averages of `f` over the cubes `cube z 2^{-n}` converge to `f z`. -/
theorem exists_enorm_sub_setAverage_cube_le {f : Vec d → ℝ} (hf : Continuous f) (z : Vec d)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ n : ℕ, ‖f z - ⨍ y in cube z ((2⁻¹ : ℝ) ^ n), f y‖ₑ ≤ ε := by
  have hlim : Tendsto (fun x => ‖f z - f x‖ₑ) (𝓝 z) (𝓝 0) := by
    have hc : Continuous fun x => ‖f z - f x‖ₑ := continuous_enorm.comp (continuous_const.sub hf)
    simpa using hc.tendsto z
  have hev : ∀ᶠ x in 𝓝 z, ‖f z - f x‖ₑ < ε := hlim.eventually (gt_mem_nhds hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2⁻¹ : ℝ) < 1)
  have hs : 0 < (2⁻¹ : ℝ) ^ n := by positivity
  have hQ : ∀ y ∈ cube z ((2⁻¹ : ℝ) ^ n), ‖f z - f y‖ₑ ≤ ε := fun y hy => (hball (by
    rw [dist_pi_lt_iff hδ]
    intro l
    rw [Real.dist_eq]
    have := hy l
    linarith)).le
  refine ⟨n, ?_⟩
  have h0 := enorm_sub_setAverage_le (p := 1) (volume_cube_ne_zero z hs)
    (volume_cube_lt_top z _).ne le_rfl (integrableOn_cube_of_continuous hf z hs.le) (f z)
  have hm : AEStronglyMeasurable (fun y => f z - f y) (volume.restrict (cube z ((2⁻¹ : ℝ) ^ n))) :=
    aestronglyMeasurable_const.sub hf.aestronglyMeasurable
  rw [ENNReal.toReal_one, div_one, ENNReal.rpow_one, eLpNorm_one_eq_lintegral_enorm hm] at h0
  refine h0.trans ?_
  calc (volume (cube z ((2⁻¹ : ℝ) ^ n)))⁻¹ * ∫⁻ y in cube z ((2⁻¹ : ℝ) ^ n), ‖f z - f y‖ₑ
      ≤ (volume (cube z ((2⁻¹ : ℝ) ^ n)))⁻¹ * (ε * volume (cube z ((2⁻¹ : ℝ) ^ n))) := by
        gcongr
        calc ∫⁻ y in cube z ((2⁻¹ : ℝ) ^ n), ‖f z - f y‖ₑ
            ≤ ∫⁻ _ in cube z ((2⁻¹ : ℝ) ^ n), ε := setLIntegral_mono' (measurableSet_cube_eq _ _) hQ
          _ = ε * volume (cube z ((2⁻¹ : ℝ) ^ n)) := setLIntegral_const _ _
    _ = ε := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel (volume_cube_ne_zero z hs)
          (volume_cube_lt_top z _).ne, mul_one]

/-- The telescoping bound `|f z| ≤ |(f)_{Q_0}| + ∑_k |(f)_{Q_{k+1}} - (f)_{Q_k}|`. -/
theorem enorm_le_add_tsum_of_continuous {f : Vec d → ℝ} (hf : Continuous f) (z : Vec d) :
    ‖f z‖ₑ ≤ ‖⨍ y in cube z ((2⁻¹ : ℝ) ^ 0), f y‖ₑ +
      ∑' k : ℕ, ‖(⨍ y in cube z ((2⁻¹ : ℝ) ^ (k + 1)), f y) -
        ⨍ y in cube z ((2⁻¹ : ℝ) ^ k), f y‖ₑ := by
  set a : ℕ → ℝ := fun k => ⨍ y in cube z ((2⁻¹ : ℝ) ^ k), f y with ha
  have hT : ∀ n, ‖a n‖ₑ ≤ ‖a 0‖ₑ + ∑ k ∈ Finset.range n, ‖a (k + 1) - a k‖ₑ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← add_assoc]
      calc ‖a (n + 1)‖ₑ = ‖(a (n + 1) - a n) + a n‖ₑ := by rw [sub_add_cancel]
        _ ≤ ‖a (n + 1) - a n‖ₑ + ‖a n‖ₑ := enorm_add_le _ _
        _ ≤ _ := by rw [add_comm ‖a (n + 1) - a n‖ₑ]; gcongr
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨n, hn⟩ := exists_enorm_sub_setAverage_cube_le hf z (ε := (ε : ℝ≥0∞))
    (by exact_mod_cast hε)
  calc ‖f z‖ₑ = ‖(f z - a n) + a n‖ₑ := by rw [sub_add_cancel]
    _ ≤ ‖f z - a n‖ₑ + ‖a n‖ₑ := enorm_add_le _ _
    _ ≤ ε + (‖a 0‖ₑ + ∑' k : ℕ, ‖a (k + 1) - a k‖ₑ) :=
        add_le_add hn ((hT n).trans (by gcongr; exact ENNReal.sum_le_tsum _))
    _ = _ := by rw [add_comm]

/-- **One term of the telescoping sum**: if the `L^p(Q)` distance of `f` to its mean over
`Q = cube z s` is at most `K`, then the means over `cube z s'` and `Q` (`s' ≤ s`) differ by at most
`|cube z s'|^{-1/p} K`. -/
theorem enorm_setAverage_sub_le_of_poincare {f : Vec d → ℝ} (hf : Continuous f) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {z : Vec d} {s s' : ℝ} (hs' : 0 < s') (hss' : s' ≤ s) {K : ℝ≥0∞}
    (hK : eLpNorm (fun x => f x - ⨍ y in cube z s, f y) p (volume.restrict (cube z s)) ≤ K) :
    ‖(⨍ y in cube z s', f y) - ⨍ y in cube z s, f y‖ₑ ≤
      (volume (cube z s'))⁻¹ ^ (1 / p.toReal) * K := by
  have h0 := enorm_sub_setAverage_le (volume_cube_ne_zero z hs') (volume_cube_lt_top z s').ne hp
    (integrableOn_cube_of_continuous hf z hs'.le) (⨍ y in cube z s, f y)
  rw [enorm_sub_rev]
  refine h0.trans ?_
  gcongr
  have : eLpNorm (fun y => (⨍ y in cube z s, f y) - f y) p (volume.restrict (cube z s')) =
      eLpNorm (fun x => f x - ⨍ y in cube z s, f y) p (volume.restrict (cube z s')) := by
    have e : (fun y => (⨍ y in cube z s, f y) - f y) =
        -(fun x => f x - ⨍ y in cube z s, f y) := by
      funext y
      simp
    rw [e, eLpNorm_neg]
  rw [this]
  exact (eLpNorm_mono_measure _ (Measure.restrict_mono (cube_subset_cube_of_le z hss') le_rfl)).trans hK

theorem enorm_setAverage_cube_one_le {f : Vec d → ℝ} (hf : Continuous f) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (z : Vec d) :
    ‖⨍ y in cube z ((2⁻¹ : ℝ) ^ 0), f y‖ₑ ≤ eLpNorm f p (volume.restrict (cube z 1)) := by
  rw [pow_zero]
  have h0 := enorm_sub_setAverage_le (volume_cube_ne_zero z one_pos) (volume_cube_lt_top z 1).ne
    hp (integrableOn_cube_of_continuous hf z zero_le_one) 0
  rw [volume_cube_eq_ofReal_pow, ENNReal.ofReal_one, one_pow, inv_one, ENNReal.one_rpow, one_mul,
    zero_sub, enorm_neg] at h0
  refine h0.trans (le_of_eq ?_)
  have e : (fun y => (0 : ℝ) - f y) = -f := by
    funext y
    simp
  rw [e, eLpNorm_neg]

/-! ## The seminorm as the integral of a measurable density -/

/-- The kernel of the fractional seminorm. -/
private def fracKernel (α q : ℝ) (f : Vec d → ℝ) (z : Vec d × Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (|f z.1 - f z.2| ^ q / euclideanNorm (z.1 - z.2) ^ ((d : ℝ) + α * q))

/-- For `α ∈ (0, 1]`, `p ∈ [1, ∞)`: the `p`-th power of the seminorm `[f]_{W^{α,p}(S)}`, for
`S ⊆ W`, is at most `c ∫_S H` for one measurable density `H` (with equality for `S = W`). -/
theorem exists_density_sobolevSeminorm_rpow {α : ℝ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hpt : p ≠ ⊤)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {W : Set (Vec d)} {f : Vec d → ℝ} {Df : Vec d → Vec d}
    (hf : Continuous f) (hDf : α = 1 → HasWeakGradient W f Df) :
    ∃ (c : ℝ≥0∞) (H : Vec d → ℝ≥0∞), c ≠ ⊤ ∧ Measurable H ∧
      (∀ S ⊆ W, sobolevSeminorm α p S f Df ^ p.toReal ≤ c * ∫⁻ x in S, H x) ∧
      sobolevSeminorm α p W f Df ^ p.toReal = c * ∫⁻ x in W, H x := by
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp1).ne' hpt
  rcases lt_or_ge α 1 with h1 | h1
  · have hKm : Measurable (fracKernel α p.toReal f) := by
      refine ENNReal.measurable_ofReal.comp (Measurable.div ?_ ?_)
      · exact (continuous_abs.comp ((hf.comp continuous_fst).sub
          (hf.comp continuous_snd))).measurable.pow_const _
      · exact (mollifier_continuous_euclideanNorm.comp
          (continuous_fst.sub continuous_snd)).measurable.pow_const _
    refine ⟨ENNReal.ofReal (1 - α), fun x => ∫⁻ y in W, fracKernel α p.toReal f (x, y),
      ENNReal.ofReal_ne_top, hKm.lintegral_prod_right', fun S hS => ?_, ?_⟩
    · rw [sobolevSeminorm_of_pos_of_lt_one hα0 h1, fractionalSeminormOn_rpow_eq hq0]
      exact mul_le_mul' le_rfl (lintegral_mono fun x => lintegral_mono_set hS)
    · rw [sobolevSeminorm_of_pos_of_lt_one hα0 h1, fractionalSeminormOn_rpow_eq hq0]
      rfl
  · have hα : α = 1 := le_antisymm hα1 h1
    have hDf' := hDf hα
    have hm : AEMeasurable (fun x => ‖euclideanNorm (Df x)‖ₑ ^ p.toReal) (volume.restrict W) :=
      (aestronglyMeasurable_euclideanNorm_of_hasWeakGradient hDf').enorm.pow_const _
    have key : ∀ S ⊆ W, sobolevSeminorm α p S f Df ^ p.toReal = 1 * ∫⁻ x in S, hm.mk _ x := by
      intro S hS
      rw [sobolevSeminorm_of_one_le h1, eLpNorm_toReal_rpow_eq_lintegral hq0
        ((aestronglyMeasurable_euclideanNorm_of_hasWeakGradient hDf').mono_measure
          (Measure.restrict_mono hS le_rfl)), one_mul]
      exact lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset hS hm.ae_eq_mk)
    exact ⟨1, hm.mk _, ENNReal.one_ne_top, hm.measurable_mk, fun S hS => (key S hS).le,
      key W subset_rfl⟩

end QSH
