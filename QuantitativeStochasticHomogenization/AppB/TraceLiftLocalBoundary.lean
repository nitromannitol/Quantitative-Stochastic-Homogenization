import QuantitativeStochasticHomogenization.AppB.TraceLiftTransportBound
import QuantitativeStochasticHomogenization.AppB.TraceClosedLipschitz

/-!
# Boundary convergence of the local chart lift

A shifted flat lift has continuous ambient values. The chart surface
measure estimate transfers its boundary convergence to the actual
Lipschitz boundary, including a second ambient cutoff.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Matrix
noncomputable section
namespace QSH
open PDE.TraceLane
variable {n : ℕ}

theorem levelGraph_zero_eq_chartGraphMap {Q : Mat (n+1)}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) :
    levelGraph Q i γ 0 = chartGraphMap Q i γ ∘ coordsFin i := by
  funext v
  rw [levelGraph, chartLevel_zero hQ hγ]
  rfl

theorem lipschitzWith_levelGraph_zero {Q : Mat (n+1)}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ) :
    LipschitzWith (chartLipschitzConst (n+1) L) (levelGraph Q i γ 0) := by
  rw [levelGraph_zero_eq_chartGraphMap hQ hγ]
  have hcoords : LipschitzWith 1 (coordsFin i) :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa using dist_coordsFin_le i x y
  simpa using (lipschitzWith_chartGraphMap hQ hγ).comp hcoords

theorem frontier_inter_subset_range_levelGraph_zero {U N : Set (Vec (n+1))}
    (hU : IsOpen U) (hN : IsOpen N) {Q : Mat (n+1)}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ)
    (hUN : U ∩ N = chartRegion Q i γ ∩ N) :
    frontier U ∩ N ⊆ range (levelGraph Q i γ 0) := by
  have hUN' : U ∩ N = {y ∈ N | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i} := by
    rw [hUN]
    ext y
    exact and_comm
  intro x hx
  obtain ⟨v,rfl⟩ := frontier_inter_subset_range_chartGraphMap hU hN hQ hγ.continuous hUN' hx
  refine ⟨fun k => v ⟨i.succAbove k, Fin.succAbove_ne i k⟩,?_⟩
  rw [levelGraph_zero_eq_chartGraphMap hQ hγ,Function.comp_apply]
  congr 1
  funext j
  simp only [coordsFin]
  congr 1
  exact Subtype.ext (Classical.choose_spec (Fin.exists_succAbove_eq j.2))

/-- The local shift's boundary values converge in Lp on the actual
boundary. The second cutoff equals one on the support of the first. -/
theorem traceChartShift_tendsto_boundary {U N : Set (Vec (n+1))}
    (hU : IsLipschitzDomain U) (hN : IsOpen N) {Q : Mat (n+1)}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n+1)) ℝ)
    {i : Fin (n+1)} {γ : ({j : Fin (n+1) // j ≠ i} → ℝ) → ℝ}
    {L : ℝ≥0} (hγ : LipschitzWith L γ)
    (hUN : U ∩ N = chartRegion Q i γ ∩ N)
    {ζ θ : Vec (n+1) → ℝ} (hζ : Continuous ζ) (hζN : tsupport ζ ⊆ N)
    (hθ : Continuous θ) (hθK : HasCompactSupport θ) (hθN : tsupport θ ⊆ N)
    (hθ1 : ∀ x ∈ tsupport ζ, θ x = 1)
    {p : ℝ} (hp : 1 < p) {g : Vec (n+1) → ℝ} (hgm : Measurable g)
    (hw : MemLp (localizedTracePullback (levelGraph Q i γ 0)
      ((levelGraph Q i γ 0) ⁻¹' (frontier U ∩ N)) (ζ ∘ levelGraph Q i γ 0) g)
      (ENNReal.ofReal p) volume) :
    let w := localizedTracePullback (levelGraph Q i γ 0)
      ((levelGraph Q i γ 0) ⁻¹' (frontier U ∩ N)) (ζ ∘ levelGraph Q i γ 0) g
    Tendsto (fun τ : ℝ => eLpNorm (fun x => θ x * traceFlatShift i w τ (chartFlatten Q i γ x) - ζ x*g x)
      (ENNReal.ofReal p) (PDE.boundarySurfaceMeasure U)) (𝓝[>] 0) (𝓝 0) := by
  let Φ := levelGraph Q i γ 0
  let A := Φ ⁻¹' (frontier U ∩ N)
  let w := localizedTracePullback Φ A (ζ ∘ Φ) g
  let K := chartLipschitzConst (n+1) L
  obtain ⟨M,hM,hMb⟩ := exists_abs_le_of_hasCompactSupport hθ hθK
  obtain ⟨C,_,hC,_,hcomp⟩ := traceSurfaceMeasure_comparable n
  let E (τ : ℝ) (x : Vec (n+1)) :=
    ENNReal.ofReal (|θ x * traceFlatShift i w τ (chartFlatten Q i γ x) - ζ x*g x|^p)
  let B (τ : ℝ) := ∫⁻ v, ENNReal.ofReal (|traceFlatShift i w τ (Fin.insertNth i 0 v)-w v|^p)
  have hB : Tendsto B (𝓝[>] 0) (𝓝 0) := traceFlatShift_tendsto_boundary i hp hw
  have hp0 : 0 < p := by linarith
  have hq0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hp0
  have hΦ : Measurable Φ := measurable_levelGraph hQ hγ le_rfl
  have hAm : MeasurableSet A := hΦ (isClosed_frontier.measurableSet.inter hN.measurableSet)
  have hS : frontier U ∩ N ⊆ Φ '' A := by
    intro x hx
    obtain ⟨v,rfl⟩ := frontier_inter_subset_range_levelGraph_zero hU.1 hN hQ hγ hUN hx
    exact ⟨v,hx,rfl⟩
  have hbd (τ : ℝ) (hτ : 0 < τ) :
      ∫⁻ x, E τ x ∂PDE.boundarySurfaceMeasure U ≤
        (C : ℝ≥0∞) * ((K : ℝ≥0∞)^(n : ℝ) * (ENNReal.ofReal (M^p) * B τ)) := by
    have hfm : Measurable (fun x => θ x * traceFlatShift i w τ (chartFlatten Q i γ x) - ζ x*g x) :=
      (hθ.measurable.mul ((continuous_traceFlatShift i hp hw hτ).measurable.comp
        (measurePreserving_chartFlatten hQ hγ.continuous.measurable).measurable)).sub (hζ.measurable.mul hgm)
    have hEm : Measurable (E τ) := (hfm.abs.pow_const p).ennreal_ofReal
    have hzero (x : Vec (n+1)) (hx : x ∉ N) : E τ x = 0 := by
      have hθx := image_eq_zero_of_notMem_tsupport (fun ht => hx (hθN ht))
      have hζx := image_eq_zero_of_notMem_tsupport (fun ht => hx (hζN ht))
      simp [E,hθx,hζx,Real.zero_rpow hp0.ne']
    have hEq : ∫⁻ x in frontier U, E τ x ∂μH[(n : ℝ)] =
        ∫⁻ x in frontier U ∩ N, E τ x ∂μH[(n : ℝ)] := by
      rw [inter_comm (frontier U) N, ← Measure.restrict_restrict hN.measurableSet,
        ← lintegral_indicator hN.measurableSet]
      apply lintegral_congr
      intro x
      by_cases hx : x ∈ N
      · simp [hx]
      · simp [hx,hzero x hx]
    have hchart : ∫⁻ x in frontier U ∩ N, E τ x ∂μH[(n : ℝ)] ≤
        (K : ℝ≥0∞)^(n : ℝ) * ∫⁻ v in A, E τ (Φ v) :=
      lintegral_hausdorff_le_of_subset_image (lipschitzWith_levelGraph_zero hQ hγ) hΦ hS hEm _
        (by simp)
    have hgraph (v : Vec n) (hv : v ∈ A) : E τ (Φ v) ≤
        ENNReal.ofReal (M^p) * ENNReal.ofReal (|traceFlatShift i w τ (Fin.insertNth i 0 v)-w v|^p) := by
      have hwv : w v = ζ (Φ v)*g (Φ v) := by
        simp [w, localizedTracePullback,hv,Function.comp_apply]
      have hθζ : θ (Φ v)*w v = ζ (Φ v)*g (Φ v) := by
        rw [hwv]
        by_cases hz : Φ v ∈ tsupport ζ
        · rw [hθ1 _ hz,one_mul]
        · simp [image_eq_zero_of_notMem_tsupport hz]
      have hs := traceFlatModel_chartFlatten_levelGraph hQ hγ v
      have hs' : chartFlatten Q i γ (Φ v) = Fin.insertNth i 0 v := by
        apply (traceSplit i).injective
        rw [hs]
        apply Prod.ext
        · funext j; simp [traceSplit_apply]
        · simp [traceSplit_apply]
      unfold E
      rw [hs', ← hθζ, ← mul_sub,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
      gcongr
      exact hMb _
    have hi : ∫⁻ v in A, E τ (Φ v) ≤ ENNReal.ofReal (M^p) * B τ := by
      refine (setLIntegral_mono' hAm hgraph).trans ?_
      have hInsert : Measurable (fun v : Vec n => (Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) i 0 v : Vec (n+1))) := by
        refine measurable_pi_iff.2 fun j => ?_
        rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
        · simp
        · simpa using (measurable_pi_apply k : Measurable (fun v : Vec n => v k))
      have hIntegrand : AEMeasurable (fun v => ENNReal.ofReal
          (|traceFlatShift i w τ (Fin.insertNth i 0 v)-w v|^p)) volume :=
        ((((continuous_traceFlatShift i hp hw hτ).measurable.comp hInsert).aemeasurable.sub
          hw.aemeasurable).abs.pow_const p).ennreal_ofReal
      rw [lintegral_const_mul'' _ hIntegrand.restrict]
      exact mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _
    calc _ ≤ ∫⁻ x, E τ x ∂((C : ℝ≥0∞) • (μH[(n : ℝ)] : Measure (Vec (n+1))).restrict (frontier U)) :=
        lintegral_mono' (hcomp U).1 le_rfl
      _ = (C : ℝ≥0∞) * ∫⁻ x in frontier U, E τ x ∂μH[(n : ℝ)]  := by rw [lintegral_smul_measure,smul_eq_mul]
      _ ≤ _ := by rw [hEq]; exact mul_le_mul_right (hchart.trans (mul_le_mul_right hi _)) _
  have hlim : Tendsto (fun τ => ((C : ℝ≥0∞)*((K : ℝ≥0∞)^(n : ℝ)*(ENNReal.ofReal (M^p)*B τ)))^(1/p))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (M^p)) hB (Or.inr ENNReal.ofReal_ne_top)
    have h2 := ENNReal.Tendsto.const_mul (a := (K : ℝ≥0∞)^(n : ℝ)) h1
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg n) ENNReal.coe_ne_top))
    have h3 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) h2 (Or.inr ENNReal.coe_ne_top)
    have h3' : Tendsto (fun τ => (C : ℝ≥0∞)*((K : ℝ≥0∞)^(n : ℝ)*(ENNReal.ofReal (M^p)*B τ)))
        (𝓝[>] 0) (𝓝 0) := by simpa only [mul_zero] using h3
    have h4 : Tendsto (fun τ => ((C : ℝ≥0∞)*((K : ℝ≥0∞)^(n : ℝ)*(ENNReal.ofReal (M^p)*B τ)))^(1/p))
        (𝓝[>] 0) (𝓝 ((0 : ℝ≥0∞)^(1/p))) :=
      ((ENNReal.continuous_rpow_const (y := 1/p)).tendsto (0 : ℝ≥0∞)).comp h3'
    simpa only [ENNReal.zero_rpow_of_pos (one_div_pos.2 hp0)] using h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hτ0 : 0 < τ := hτ
  have hm : AEStronglyMeasurable
      (fun x => θ x * traceFlatShift i w τ (chartFlatten Q i γ x) - ζ x*g x)
      (PDE.boundarySurfaceMeasure U) :=
    ((hθ.measurable.mul ((continuous_traceFlatShift i hp hw hτ0).measurable.comp
      (measurePreserving_chartFlatten hQ hγ.continuous.measurable).measurable)).sub
        (hζ.measurable.mul hgm)).aestronglyMeasurable
  change eLpNorm (fun x => θ x * traceFlatShift i w τ (chartFlatten Q i γ x) - ζ x*g x)
      (ENNReal.ofReal p) (PDE.boundarySurfaceMeasure U) ≤ _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hp0.le]
  simp only [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
  exact ENNReal.rpow_le_rpow (hbd τ hτ0) (by positivity)

end QSH
