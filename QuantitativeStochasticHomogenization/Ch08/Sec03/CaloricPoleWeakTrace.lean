import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPoleSpatialRemainder
import EllipticRegularity.Parabolic.WeakSlice.Product

/-!
# Weak time trace at a caloric pole

The temporal cutoff weight recovers the weak spatial trace at the terminal time.
-/

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

namespace QSH

/-- A compactly supported smooth spatial test recovers the terminal weak trace. -/
theorem tendsto_integral_parH1_backwardKernelTimeWeight
    {d : ℕ} {r t₀ τ : ℝ} (ht : t₀ < τ)
    (w : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc t₀ τ))
    {X : Vec d → ℝ} (hX : IsSmoothCompact X)
    (hXU : tsupport X ⊆ ball (0 : Vec d) r) :
    Tendsto (fun ε : ℝ => ∫ z in ball (0 : Vec d) r ×ˢ
      Icc (τ - ε) (τ - ε / 2),
      backwardKernelTimeWeight τ ε z.2 * (w.toFun z * X z.1))
      (𝓝[>] 0) (𝓝 (∫ y in ball (0 : Vec d) r, w.toFun (y, τ) * X y)) := by
  let F : ℝ → ℝ := fun s => ∫ y in ball (0 : Vec d) r, w.toFun (y, s) * X y
  have hX2 : PDE.IsL2c (ball (0 : Vec d) r) X :=
    ⟨hX.1.continuous.memLp_of_hasCompactSupport hX.2,
      tsupport X, hX.2, hXU, fun x hx => image_eq_zero_of_notMem_tsupport hx⟩
  have hF : ContinuousOn F (Ioc t₀ τ) := w.weakCont X hX2
  have hlim : Tendsto (fun ε : ℝ => ∫ s in (τ - ε)..(τ - ε / 2),
      backwardKernelTimeWeight τ ε s * F s) (𝓝[>] 0) (𝓝 (F τ)) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨δ, hδ, hmod⟩ := Metric.continuousWithinAt_iff.mp
      (hF τ ⟨ht, le_rfl⟩) (η / 2) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ (sub_pos.mpr ht))] with ε hε
    have heps : 0 < ε := hε.1
    have hsub : Icc (τ - ε) (τ - ε / 2) ⊆ Ioc t₀ τ := by
      intro s hs
      simp only [mem_Icc, mem_Ioc] at *
      have := lt_min_iff.mp hε.2
      constructor <;> linarith
    have hbound : ∀ s ∈ Icc (τ - ε) (τ - ε / 2), |F s - F τ| ≤ η / 2 := by
      intro s hs
      apply le_of_lt
      apply hmod (hsub hs)
      rw [Real.dist_eq, abs_of_nonpos]
      · have := (lt_min_iff.mp hε.2).1
        linarith [hs.1]
      · linarith [hs.2]
    have h := abs_integral_backwardKernelTimeWeight_sub_le τ ε (η / 2) F heps
      (hF.mono hsub) hbound
    rw [Real.dist_eq]
    linarith
  apply hlim.congr'
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht)] with ε hε
  have hsub : Icc (τ - ε) (τ - ε / 2) ⊆ Ioc t₀ τ := by
    intro s hs
    simp only [mem_Icc, mem_Ioc] at *
    constructor <;> linarith [hε.1, hε.2]
  have hw : IntegrableOn w.toFun
      (ball (0 : Vec d) r ×ˢ Icc (τ - ε) (τ - ε / 2)) := by
    have h := integrableOn_parH1_ball_time_slab (a := τ - ε) (b := τ - ε / 2) w
    rwa [inter_eq_right.mpr hsub] at h
  obtain ⟨C, hC⟩ := hX.1.continuous.bounded_above_of_compact_support hX.2
  have hbase : IntegrableOn (fun z : Vec d × ℝ => w.toFun z * X z.1)
      (ball (0 : Vec d) r ×ˢ Icc (τ - ε) (τ - ε / 2)) :=
    hw.mul_bdd (hX.1.continuous.comp continuous_fst).aestronglyMeasurable
      (c := C) (Eventually.of_forall fun z => hC z.1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuous_backwardKernelTimeWeight τ ε).continuousOn
  have hint : IntegrableOn (fun z : Vec d × ℝ =>
      backwardKernelTimeWeight τ ε z.2 * (w.toFun z * X z.1))
      (ball (0 : Vec d) r ×ˢ Icc (τ - ε) (τ - ε / 2)) := by
    refine hbase.bdd_mul ((continuous_backwardKernelTimeWeight τ ε).comp
      continuous_snd).aestronglyMeasurable (c := M) ?_
    filter_upwards [ae_restrict_mem ((isOpen_ball (0 : Vec d) r).measurableSet.prod measurableSet_Icc)] with z hz
    exact hM z.2 hz.2
  rw [(PDE.Parabolic.WeakSlice.integral_prod_slices hint).2,
    intervalIntegral.integral_of_le (by linarith [hε.1] : τ - ε ≤ τ - ε / 2),
    ← integral_Icc_eq_integral_Ioc]
  congr 1
  funext s
  change backwardKernelTimeWeight τ ε s * (∫ x in ball (0 : Vec d) r,
    w.toFun (x, s) * X x) = ∫ x in ball (0 : Vec d) r,
      backwardKernelTimeWeight τ ε s * (w.toFun (x, s) * X x)
  exact (integral_const_mul _ _).symm

end QSH
