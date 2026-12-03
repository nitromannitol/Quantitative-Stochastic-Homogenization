import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPoleWeightBound
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianL2
import QuantitativeStochasticHomogenization.Ch08.Sec01.ParabolicSolutions
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace

/-!
# Spatial remainder for the backward caloric pole

The spatial heat approximation, multiplied by the temporal pole weight, is
uniformly bounded on the support of that weight. Integrable functions have
vanishing mass on the shrinking time slabs.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

/-- The weight and heat approximation error have a uniform product bound. -/
theorem exists_backwardKernelTimeWeight_heatConv_sub_bound {d : ℕ} {ψ : Vec d → ℝ}
    (hψ : IsSmoothCompact ψ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ τ ε s : ℝ, 0 < ε →
      s ∈ Icc (τ - ε) (τ - ε / 2) → ∀ y : Vec d,
      |backwardKernelTimeWeight τ ε s * (heatConv (τ - s) ψ y - ψ y)| ≤ K := by
  obtain ⟨C, hC, hweight⟩ := exists_backwardKernelTimeWeight_bound
  obtain ⟨M, hM, hheat⟩ := abs_heatConv_sub_le_of_smooth hψ
  refine ⟨C * M, mul_nonneg hC hM, ?_⟩
  intro τ ε s hε hs y
  have htime : 0 < τ - s := by linarith [hs.2]
  have htime' : τ - s ≤ ε := by linarith [hs.1]
  have hw := hweight τ ε s hε
  rw [abs_mul, abs_of_nonneg hw.1]
  calc
    backwardKernelTimeWeight τ ε s * |heatConv (τ - s) ψ y - ψ y|
        ≤ (C / ε) * (M * (τ - s)) :=
      mul_le_mul hw.2 (hheat (τ - s) htime y) (abs_nonneg _) (div_nonneg hC hε.le)
    _ ≤ (C / ε) * (M * ε) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htime' hM) (div_nonneg hC hε.le)
    _ = C * M := by field_simp

/-- The integral of an integrable function over a slab approaching a fixed time vanishes. -/
theorem tendsto_integral_shrinking_time_slab {α : Type*} [MeasurableSpace α]
    (μ : Measure (α × ℝ)) (f : α × ℝ → ℝ) (hf : Integrable f μ) (τ : ℝ) :
    Tendsto (fun ε : ℝ => ∫ z in {z : α × ℝ | z.2 ∈ Icc (τ - ε) (τ - ε / 2)}, f z ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  have hm : ∀ ε : ℝ, MeasurableSet {z : α × ℝ | z.2 ∈ Icc (τ - ε) (τ - ε / 2)} :=
    fun _ => measurable_snd measurableSet_Icc
  have hvanish (z : α × ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ({z : α × ℝ | z.2 ∈ Icc (τ - ε) (τ - ε / 2)}).indicator f z = 0 := by
    by_cases hz : z.2 < τ
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hz)] with ε hε
      have hn : z ∉ {z : α × ℝ | z.2 ∈ Icc (τ - ε) (τ - ε / 2)} := by
        simp only [mem_ofPred_eq, mem_Icc, not_and_or, not_le]
        left
        linarith [hε.2]
      simp only [indicator_of_notMem hn]
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hn : z ∉ {z : α × ℝ | z.2 ∈ Icc (τ - ε) (τ - ε / 2)} := by
        simp only [mem_ofPred_eq, mem_Icc, not_and_or, not_le]
        right
        simp only [mem_Ioi] at hε
        linarith
      simp only [indicator_of_notMem hn]
  have hlim : Tendsto (fun ε : ℝ => ∫ z,
      ({z : α × ℝ | z.2 ∈ Icc (τ - ε) (τ - ε / 2)}).indicator f z ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝[>] (0 : ℝ))
      (F := fun ε : ℝ => ({z : α × ℝ | z.2 ∈ Icc (τ - ε) (τ - ε / 2)}).indicator f)
      (f := fun _ => (0 : ℝ)) (fun z => ‖f z‖)
      (Eventually.of_forall fun ε => hf.aestronglyMeasurable.indicator (hm ε))
      (Eventually.of_forall fun ε => Eventually.of_forall fun z => by
        simp only [norm_indicator_eq_indicator_norm]
        exact indicator_le_self' (fun _ _ => norm_nonneg _) _)
      hf.norm (Eventually.of_forall fun z => (tendsto_congr' (hvanish z)).2 tendsto_const_nhds)
    simpa only [integral_zero] using h
  simpa only [integral_indicator (hm _)] using hlim

/-- A parabolic energy function is integrable on every bounded time slab of a ball. -/
theorem integrableOn_parH1_ball_time_slab {d : ℕ} {r a b : ℝ} {I : Set ℝ}
    (w : PDE.ParH1Function (ball (0 : Vec d) r) I) :
    IntegrableOn w.toFun (ball (0 : Vec d) r ×ˢ (I ∩ Icc a b)) := by
  have hfin : volume (ball (0 : Vec d) r ×ˢ (I ∩ Icc a b)) ≠ ⊤ := by
    apply measure_ne_top_of_subset (prod_mono (Subset.rfl) inter_subset_right)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_ne_top (volume_ball_lt_top 0 r).ne ENNReal.ofReal_ne_top
  let : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r ×ˢ (I ∩ Icc a b))) :=
    isFiniteMeasure_restrict.mpr hfin
  exact (w.memL2.mono_measure (Measure.restrict_mono (prod_mono Subset.rfl inter_subset_left)
    le_rfl)).integrable (by norm_num)

/-- The heat convolution is jointly measurable in space and backward time. -/
theorem measurable_heatConv_backward {d : ℕ} (τ : ℝ) {ψ : Vec d → ℝ}
    (hψ : Measurable ψ) : Measurable (fun z : Vec d × ℝ => heatConv (τ - z.2) ψ z.1) := by
  unfold heatConv
  refine (StronglyMeasurable.integral_prod_right' (ν := volume)
    (f := fun p : (Vec d × ℝ) × Vec d =>
      euclideanHeatKernel (τ - p.1.2) (p.1.1 - p.2) * ψ p.2) ?_).measurable
  apply Measurable.stronglyMeasurable
  exact (measurable_euclideanHeatKernel_joint.comp
    ((measurable_const.sub (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_fst.comp measurable_fst).sub measurable_snd))).mul
        (hψ.comp measurable_snd)

/-- The tested heat remainder tends to zero against an integrable function. -/
theorem tendsto_integral_backwardKernelTimeWeight_heatConv_sub
    {d : ℕ} (μ : Measure (Vec d × ℝ)) (f χ : Vec d × ℝ → ℝ)
    (hf : Integrable f μ) (hχ : Measurable χ) (hχb : ∀ z, |χ z| ≤ 1)
    (τ : ℝ) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    (∀ ε : ℝ, 0 < ε → IntegrableOn (fun z : Vec d × ℝ =>
      backwardKernelTimeWeight τ ε z.2 * χ z * f z *
        (heatConv (τ - z.2) ψ z.1 - ψ z.1))
      {z : Vec d × ℝ | z.2 ∈ Icc (τ - ε) (τ - ε / 2)} μ) ∧
    Tendsto (fun ε : ℝ => ∫ z in {z : Vec d × ℝ |
      z.2 ∈ Icc (τ - ε) (τ - ε / 2)},
      backwardKernelTimeWeight τ ε z.2 * χ z * f z *
        (heatConv (τ - z.2) ψ z.1 - ψ z.1) ∂μ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, hK, hbound⟩ := exists_backwardKernelTimeWeight_heatConv_sub_bound hψ
  let S : ℝ → Set (Vec d × ℝ) := fun ε => {z | z.2 ∈ Icc (τ - ε) (τ - ε / 2)}
  let F : ℝ → Vec d × ℝ → ℝ := fun ε z =>
    backwardKernelTimeWeight τ ε z.2 * χ z * f z * (heatConv (τ - z.2) ψ z.1 - ψ z.1)
  have hS (ε : ℝ) : MeasurableSet (S ε) := measurable_snd measurableSet_Icc
  have hFm (ε : ℝ) : AEStronglyMeasurable (F ε) μ := by
    have hw : AEStronglyMeasurable
        (fun z : Vec d × ℝ => backwardKernelTimeWeight τ ε z.2) μ :=
      ((continuous_backwardKernelTimeWeight τ ε).measurable.comp measurable_snd).aestronglyMeasurable
    have hh : AEStronglyMeasurable
        (fun z : Vec d × ℝ => heatConv (τ - z.2) ψ z.1 - ψ z.1) μ :=
      ((measurable_heatConv_backward τ hψ.1.continuous.measurable).sub
      (hψ.1.continuous.measurable.comp measurable_fst)).aestronglyMeasurable
    exact ((hw.mul hχ.aestronglyMeasurable).mul hf.aestronglyMeasurable).mul hh
  have hmaj : ∀ ε : ℝ, 0 < ε → ∀ z, ‖(S ε).indicator (F ε) z‖ ≤ K * ‖f z‖ := by
    intro ε hε z
    by_cases hz : z ∈ S ε
    · rw [indicator_of_mem hz, Real.norm_eq_abs]
      have hh := hbound τ ε z.2 hε hz z.1
      have heq : |F ε z| = |backwardKernelTimeWeight τ ε z.2 *
          (heatConv (τ - z.2) ψ z.1 - ψ z.1)| * |χ z| * |f z| := by
        simp only [F, abs_mul]
        ring
      rw [heq, Real.norm_eq_abs]
      calc
        _ ≤ (K * 1) * |f z| := mul_le_mul_of_nonneg_right
          (mul_le_mul hh (hχb z) (abs_nonneg _) hK) (abs_nonneg _)
        _ = K * |f z| := by ring
    · simp only [indicator_of_notMem hz, norm_zero]
      exact mul_nonneg hK (norm_nonneg _)
  have hvanish (z : Vec d × ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, z ∉ S ε := by
    by_cases hz : z.2 < τ
    · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hz)] with ε hε
      change z.2 ∉ Icc (τ - ε) (τ - ε / 2)
      simp only [mem_Icc, not_and_or, not_le]
      left
      linarith [hε.2]
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      change z.2 ∉ Icc (τ - ε) (τ - ε / 2)
      simp only [mem_Icc, not_and_or, not_le]
      right
      simp only [mem_Ioi] at hε
      linarith
  have hlim : Tendsto (fun ε : ℝ => ∫ z, (S ε).indicator (F ε) z ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝[>] (0 : ℝ))
      (F := fun ε => (S ε).indicator (F ε)) (f := fun _ => (0 : ℝ))
      (fun z => K * ‖f z‖)
      (Eventually.of_forall fun ε => (hFm ε).indicator (hS ε))
      (by filter_upwards [self_mem_nhdsWithin] with ε hε
          exact Eventually.of_forall (hmaj ε hε))
      (hf.norm.const_mul K)
      (Eventually.of_forall fun z => by
        have he : (fun ε => (S ε).indicator (F ε) z) =ᶠ[𝓝[>] 0] (fun _ => 0) :=
          (hvanish z).mono fun ε hε => indicator_of_notMem hε (F ε)
        exact (tendsto_congr' he).2 tendsto_const_nhds)
    simpa only [integral_zero] using h
  constructor
  · intro ε hε
    apply (integrable_indicator_iff (hS ε)).1
    exact (hf.norm.const_mul K).mono' ((hFm ε).indicator (hS ε))
      (Eventually.of_forall (hmaj ε hε))
  · simpa only [S, F, integral_indicator (hS _)] using hlim

/-- The spatial heat remainder vanishes for a parabolic energy function. -/
theorem tendsto_integral_parH1_backwardKernelTimeWeight_heatConv_sub
    {d : ℕ} {r : ℝ} {I : Set ℝ} (w : PDE.ParH1Function (ball (0 : Vec d) r) I)
    (χ : Vec d × ℝ → ℝ) (hχ : Measurable χ) (hχb : ∀ z, |χ z| ≤ 1)
    (τ : ℝ) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    Tendsto (fun ε : ℝ => ∫ z in ball (0 : Vec d) r ×ˢ
      (I ∩ Icc (τ - ε) (τ - ε / 2)),
      backwardKernelTimeWeight τ ε z.2 * χ z * w.toFun z *
        (heatConv (τ - z.2) ψ z.1 - ψ z.1)) (𝓝[>] 0) (𝓝 0) := by
  let μ := (volume : Measure (Vec d × ℝ)).restrict
    (ball (0 : Vec d) r ×ˢ (I ∩ Icc (τ - 1) τ))
  have hf : Integrable w.toFun μ := integrableOn_parH1_ball_time_slab w
  have h := (tendsto_integral_backwardKernelTimeWeight_heatConv_sub μ w.toFun χ hf hχ hχb τ hψ).2
  apply h.congr'
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
  have hm : MeasurableSet {z : Vec d × ℝ | z.2 ∈ Icc (τ - ε) (τ - ε / 2)} :=
    measurable_snd measurableSet_Icc
  have heq : {z : Vec d × ℝ | z.2 ∈ Icc (τ - ε) (τ - ε / 2)} ∩
      (ball (0 : Vec d) r ×ˢ (I ∩ Icc (τ - 1) τ)) =
      ball (0 : Vec d) r ×ˢ (I ∩ Icc (τ - ε) (τ - ε / 2)) := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Icc]
    constructor
    · rintro ⟨⟨ha, hb⟩, hx, hi, hc, hd⟩
      exact ⟨hx, hi, ha, hb⟩
    · rintro ⟨hx, hi, ha, hb⟩
      refine ⟨⟨ha, hb⟩, hx, hi, ?_, ?_⟩ <;> linarith [hε.1, hε.2]
  change (∫ z, _ ∂(μ.restrict _)) = _
  dsimp [μ]
  rw [Measure.restrict_restrict hm, heq]

/-- The spatial heat remainder is integrable on each positive-width slab. -/
theorem integrableOn_parH1_backwardKernelTimeWeight_heatConv_sub
    {d : ℕ} {r : ℝ} {I : Set ℝ} (w : PDE.ParH1Function (ball (0 : Vec d) r) I)
    (χ : Vec d × ℝ → ℝ) (hχ : Measurable χ) (hχb : ∀ z, |χ z| ≤ 1)
    (τ ε : ℝ) (hε : 0 < ε) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    IntegrableOn (fun z : Vec d × ℝ =>
      backwardKernelTimeWeight τ ε z.2 * χ z * w.toFun z *
        (heatConv (τ - z.2) ψ z.1 - ψ z.1))
      (ball (0 : Vec d) r ×ˢ (I ∩ Icc (τ - ε) (τ - ε / 2))) := by
  let μ := (volume : Measure (Vec d × ℝ)).restrict
    (ball (0 : Vec d) r ×ˢ (I ∩ Icc (τ - ε) (τ - ε / 2)))
  have hf : Integrable w.toFun μ := integrableOn_parH1_ball_time_slab w
  have h := (tendsto_integral_backwardKernelTimeWeight_heatConv_sub μ w.toFun χ hf hχ hχb τ hψ).1 ε hε
  have hm : MeasurableSet {z : Vec d × ℝ | z.2 ∈ Icc (τ - ε) (τ - ε / 2)} :=
    measurable_snd measurableSet_Icc
  have heq : {z : Vec d × ℝ | z.2 ∈ Icc (τ - ε) (τ - ε / 2)} ∩
      (ball (0 : Vec d) r ×ˢ (I ∩ Icc (τ - ε) (τ - ε / 2))) =
      ball (0 : Vec d) r ×ˢ (I ∩ Icc (τ - ε) (τ - ε / 2)) := by
    ext z
    simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Icc]
    tauto
  change Integrable _ (μ.restrict _) at h
  dsimp [μ] at h
  rwa [Measure.restrict_restrict hm, heq] at h

end QSH
