import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPoleWeakTrace

/-!
# Tested limit at a caloric pole

A spatially tested backward heat kernel recovers the terminal weak trace.
-/

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

namespace QSH

/-- The tested heat approximation and temporal pole weight recover the terminal trace. -/
theorem tendsto_integral_parH1_backwardKernelTimeWeight_heatConv
    {d : ℕ} {r t₀ τ : ℝ} (ht : t₀ < τ)
    (w : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc t₀ τ))
    {χ ψ : Vec d → ℝ} (hχ : IsSmoothCompact χ)
    (hχU : tsupport χ ⊆ ball (0 : Vec d) r) (hχb : ∀ y, |χ y| ≤ 1)
    (hψ : IsSmoothCompact ψ) :
    Tendsto (fun ε : ℝ => ∫ z in ball (0 : Vec d) r ×ˢ
      Icc (τ - ε) (τ - ε / 2),
      backwardKernelTimeWeight τ ε z.2 * χ z.1 * w.toFun z *
        heatConv (τ - z.2) ψ z.1)
      (𝓝[>] 0) (𝓝 (∫ y in ball (0 : Vec d) r, w.toFun (y, τ) * (χ y * ψ y))) := by
  have hχψ : IsSmoothCompact (fun y => χ y * ψ y) :=
    ⟨hχ.1.mul hψ.1, hχ.2.mul_right⟩
  have htrace := tendsto_integral_parH1_backwardKernelTimeWeight ht w hχψ
    (tsupport_mul_subset_left.trans hχU)
  have hrem := tendsto_integral_parH1_backwardKernelTimeWeight_heatConv_sub w
    (fun z => χ z.1) (hχ.1.continuous.measurable.comp measurable_fst)
    (fun z => hχb z.1) τ hψ
  have hsum := htrace.add hrem
  simp only [add_zero] at hsum
  apply hsum.congr'
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht)] with ε hε
  have hsub : Icc (τ - ε) (τ - ε / 2) ⊆ Ioc t₀ τ := by
    intro s hs
    simp only [mem_Icc, mem_Ioc] at *
    constructor <;> linarith [hε.1, hε.2]
  have hw : IntegrableOn w.toFun
      (ball (0 : Vec d) r ×ˢ Icc (τ - ε) (τ - ε / 2)) := by
    have h := integrableOn_parH1_ball_time_slab (a := τ - ε) (b := τ - ε / 2) w
    rwa [inter_eq_right.mpr hsub] at h
  obtain ⟨C, hC⟩ := hχψ.1.continuous.bounded_above_of_compact_support hχψ.2
  have hbase : IntegrableOn (fun z : Vec d × ℝ => w.toFun z * (χ z.1 * ψ z.1))
      (ball (0 : Vec d) r ×ˢ Icc (τ - ε) (τ - ε / 2)) :=
    hw.mul_bdd (hχψ.1.continuous.comp continuous_fst).aestronglyMeasurable
      (c := C) (Eventually.of_forall fun z => hC z.1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_backwardKernelTimeWeight τ ε).continuousOn
  have htrint : IntegrableOn (fun z : Vec d × ℝ =>
      backwardKernelTimeWeight τ ε z.2 * (w.toFun z * (χ z.1 * ψ z.1)))
      (ball (0 : Vec d) r ×ˢ Icc (τ - ε) (τ - ε / 2)) := by
    refine hbase.bdd_mul ((continuous_backwardKernelTimeWeight τ ε).comp
      continuous_snd).aestronglyMeasurable (c := M) ?_
    filter_upwards [ae_restrict_mem ((isOpen_ball (0 : Vec d) r).measurableSet.prod measurableSet_Icc)] with z hz
    exact hM z.2 hz.2
  have hremint := integrableOn_parH1_backwardKernelTimeWeight_heatConv_sub w
    (fun z => χ z.1) (hχ.1.continuous.measurable.comp measurable_fst)
    (fun z => hχb z.1) τ ε hε.1 hψ
  rw [inter_eq_right.mpr hsub] at hremint
  rw [inter_eq_right.mpr hsub, ← integral_add htrint hremint]
  congr 1
  funext z
  ring

end QSH
