import QuantitativeStochasticHomogenization.AppB.KadlecApproximationChart
import QuantitativeStochasticHomogenization.AppB.KadlecInequalitySmoothConvex

/-!
# The density of the class of Kadlec's identity in `H² ∩ H¹₀` on smooth convex domains

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.18 on convex domains (p. 471, which
cite Grisvard 3.1.2.1). Step 2 (density) of the route of `AppB/KadlecInequality.lean`, the assembly: on a bounded smooth convex
domain `U`, every `u ∈ H² ∩ H¹₀(U)` is the limit, in the second derivatives in `L²(U)`, of `C³`
functions vanishing on `∂U` (`HasKadlecApproximation U`). With the sign of Kadlec's identity
(`integral_sum_sq_hess_le_of_isSmoothConvexDomain`) this gives Kadlec's inequality on `U` and Proposition B.18.

Filled gap (p. 471 cite the result without proof).

* `exists_smoothConvexFlatChart`: at a boundary point, a flattening chart with a smooth chart
  function, constants `M`, `L` for the flattening, and a ball of the flat side centered on
  `{y_i = 0}`.
* `hasKadlecApproximation_of_isSmoothConvexDomain`: the approximation. The domain is covered by
  finitely many chart neighborhoods and an open set compactly inside `U`; for a subordinate
  partition of unity `∑ ζ_o = 1`, the pieces `ζ_o u` are approximated in their charts
  (`exists_kadlecApprox_chart`) or by mollification (`exists_kadlecApprox_interior`), and the
  approximants are summed; the second derivatives of the pieces add up to those of `u`
  (`IsW2p.ae_eq_hessian`).
* `kadlecInequality_of_isSmoothConvexDomain`, `proposition_B_18`: Kadlec's inequality on bounded
  smooth convex domains and Proposition B.18.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Charts of a smooth convex domain -/

private theorem ball_subset_metric_ball_ka (z : Vec d) (r : ℝ) :
    ball z r ⊆ Metric.ball z r := fun y hy => by
  rw [Metric.mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt ?_ (show euclideanNorm (y - z) < r from hy)
  exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j =>
    norm_apply_le_euclideanNorm (y - z) j

/-- **A chart ball at a boundary point of a smooth convex domain**: a `C^{1,1}` chart ball whose
chart function is smooth on its domain. -/
theorem exists_smoothConvexChartBall {U : Set (Vec d)} (hU : IsSmoothConvexDomain U) {x : Vec d}
    (hx : x ∈ frontier U) :
    ∃ (M L : ℝ≥0) (ρ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
      (γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ) (W : Set ({k : Fin d // k ≠ i} → ℝ)),
      IsC11ChartBall U M L x ρ Q i γ W ∧ ContDiffOn ℝ (⊤ : ℕ∞) γ W := by
  obtain ⟨-, -, -, hch⟩ := hU
  obtain ⟨N, hNo, hxN, Q, hQ, i, γ, W, hWo, -, hNW, hγs, hγh, -, hUN⟩ := hch x hx
  have hγ : IsCkAlphaOn 1 1 γ W := ⟨contDiffOn_infty.1 hγs 1, hγh 1⟩
  obtain ⟨L, hL⟩ := lipschitzOnWith_fderiv_of_isCkAlphaOn hγ
  set p : {k : Fin d // k ≠ i} → ℝ := coordsExcept i (Q *ᵥ x) with hp
  have hpW : p ∈ W := hNW hxN
  have hcont : ContinuousAt (fderiv ℝ γ) p :=
    (hγ.1.continuousOn_fderiv_of_isOpen hWo (by exact_mod_cast le_rfl)).continuousAt
      (hWo.mem_nhds hpW)
  have hev : ∀ᶠ q in nhds p, q ∈ W ∧ ‖fderiv ℝ γ q‖ < ‖fderiv ℝ γ p‖ + 1 :=
    (show ∀ᶠ q in nhds p, q ∈ W from hWo.mem_nhds hpW).and
      (hcont.norm.eventually (eventually_lt_nhds (lt_add_one _)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
  have hBW : Metric.ball p ε ⊆ W := fun q hq => (hball hq).1
  have hQc : Continuous fun y : Vec d => coordsExcept i (Q *ᵥ y) :=
    (continuous_coordsExcept i).comp (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 (hNo.inter (Metric.isOpen_ball.preimage hQc)) x
    ⟨hxN, Metric.mem_ball_self hε⟩
  have hγB := hγ.mono hBW
  refine ⟨‖fderiv ℝ γ p‖₊ + 1, L, ρ, Q, i, γ, Metric.ball p ε, ⟨hρ, hQ, Metric.isOpen_ball,
    fun y hy => (hρsub hy).2, hγB, hγB.1.differentiableOn one_ne_zero,
    fun q hq => by simpa using (hball hq).2.le, hL.mono hBW, ?_⟩, hγs.mono hBW⟩
  ext y
  constructor
  · rintro ⟨hyU, hyb⟩
    exact ⟨hyb, (hUN.subset ⟨hyU, (hρsub hyb).1⟩).2⟩
  · rintro ⟨hyb, hlt⟩
    exact ⟨(hUN.superset ⟨(hρsub hyb).1, hlt⟩).1, hyb⟩

/-- **A flattening chart at a boundary point of a smooth convex domain**: a flattening `Φ` with a
smooth chart function, slopes bounded by `M` and `L`-Lipschitz, a Euclidean ball `B_r(z)` of the
flat side centered on `{y_i = 0}` inside the flat chart domain, such that on `P = Φ⁻¹(B_r(z))`
the set `U` is `{(Φ x)_i > 0}`; `P` contains the boundary point and is bounded. -/
theorem exists_smoothConvexFlatChart {U : Set (Vec d)} (hU : IsSmoothConvexDomain U) {x : Vec d}
    (hx : x ∈ frontier U) :
    ∃ (Q : Mat d) (i : Fin d) (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ)
      (W : Set ({j : Fin d // j ≠ i} → ℝ)) (M L : ℝ≥0) (z : Vec d) (r : ℝ),
      Q ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧ IsOpen W ∧ ContDiffOn ℝ (⊤ : ℕ∞) γ W ∧
      (∀ k, ∀ p ∈ W, |shearSlope i γ k p| ≤ M) ∧ (∀ k, LipschitzOnWith L (shearSlope i γ k) W) ∧
      z i = 0 ∧ ball z r ⊆ chartFlatDomain i W ∧
      (∀ y ∈ chartFlatten Q i γ ⁻¹' ball z r, y ∈ U ↔ 0 < chartFlatten Q i γ y i) ∧
      x ∈ chartFlatten Q i γ ⁻¹' ball z r ∧
      Bornology.IsBounded (chartFlatten Q i γ ⁻¹' ball z r) := by
  obtain ⟨M, L, ρ, Q, i, γ, W, ⟨hρ, hQ, hWo, hBW, hγa, -, hM, hL, hUB⟩, hγs⟩ :=
    exists_smoothConvexChartBall hU hx
  have hγ : ContDiffOn ℝ 1 γ W := by exact_mod_cast hγa.1
  have hBD : Metric.ball x ρ ⊆ chartDomain Q i W := fun y hy => hBW hy
  have hO : IsOpen (chartUnflatten Q i γ ⁻¹' Metric.ball x ρ) :=
    isOpen_preimage_chartUnflatten hQ hWo hγ.continuousOn Metric.isOpen_ball hBD
  have hzO : chartFlatten Q i γ x ∈ chartUnflatten Q i γ ⁻¹' Metric.ball x ρ := by
    rw [Set.mem_preimage, chartUnflatten_chartFlatten hQ]
    exact Metric.mem_ball_self hρ
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO _ hzO
  have hzr : ball (chartFlatten Q i γ x) r ⊆ chartUnflatten Q i γ ⁻¹' Metric.ball x ρ :=
    (ball_subset_metric_ball_ka _ r).trans hrO
  have hPB : chartFlatten Q i γ ⁻¹' ball (chartFlatten Q i γ x) r ⊆ Metric.ball x ρ :=
    fun y hy => by
      have h := hzr hy
      rwa [Set.mem_preimage, chartUnflatten_chartFlatten hQ] at h
  have hfr := chartFlatten_image_frontier_inter hU.1 Metric.isOpen_ball hQ hγ.continuousOn hBW hUB
  have hz : chartFlatten Q i γ x ∈ chartFlatten Q i γ '' (frontier U ∩ Metric.ball x ρ) :=
    ⟨x, ⟨hx, Metric.mem_ball_self hρ⟩, rfl⟩
  rw [hfr] at hz
  refine ⟨Q, i, γ, W, M, L, chartFlatten Q i γ x, r, hQ, hWo, hγs,
    fun k => abs_shearSlope_le_of_norm_fderiv_le hM k, fun k => lipschitzOnWith_shearSlope hL k,
    hz.2, hzr.trans (preimage_chartUnflatten_subset hQ hBD), fun y hy => ?_, ?_,
    Metric.isBounded_ball.subset hPB⟩
  · have hyB := hPB hy
    rw [chartFlatten_apply_self, sub_pos]
    constructor
    · intro hyU
      exact (hUB.subset ⟨hyU, hyB⟩).2
    · intro h
      exact (hUB.superset ⟨hyB, h⟩).1
  · show euclideanNorm (chartFlatten Q i γ x - chartFlatten Q i γ x) < r
    rw [sub_self]
    simpa [euclideanNorm, euclideanSq, dot] using hr

/-! ## Second derivatives of finite sums -/

private theorem coordinateDerivative_sum_ka {ι : Type*} (s : Finset ι) {f : ι → Vec d → ℝ}
    (hf : ∀ i ∈ s, Differentiable ℝ (f i)) (j : Fin d) :
    coordinateDerivative j (fun x => ∑ i ∈ s, f i x) =
      fun x => ∑ i ∈ s, coordinateDerivative j (f i) x := by
  funext x
  unfold coordinateDerivative
  rw [fderiv_fun_sum fun i hi => (hf i hi) x]
  simp

private theorem smoothHess_sum_ka {ι : Type*} (s : Finset ι) {f : ι → Vec d → ℝ}
    (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) (k j : Fin d) (x : Vec d) :
    smoothHess (fun x => ∑ i ∈ s, f i x) k x j = ∑ i ∈ s, smoothHess (f i) k x j := by
  have h1 := coordinateDerivative_sum_ka s (fun i _ => (hf i).differentiable (by simp)) k
  have h2 := coordinateDerivative_sum_ka s
    (fun i _ => (contDiff_top_coordinateDerivative (hf i) k).differentiable (by simp)) j
  simp only [smoothHess]
  rw [h1, h2]

/-! ## The approximation -/

/-- **Density on bounded smooth convex domains**: every
`u ∈ H² ∩ H¹₀(U)` is the limit, in the second derivatives in `L²(U)`, of `C³` functions vanishing
on `∂U`. Localization by a partition of unity subordinate to finitely many flattening charts and
an interior open set; in each chart the flat step (odd reflection and mollification), in the
interior a mollification. -/
theorem hasKadlecApproximation_of_isSmoothConvexDomain {U : Set (Vec d)}
    (hU : IsSmoothConvexDomain U) (hUb : Bornology.IsBounded U) : HasKadlecApproximation U := by
  intro u Du D2u hu0' hu
  have hu0 := hu0'.h01_two
  have hUo : IsOpen U := hU.1
  have hUm : MeasurableSet U := hUo.measurableSet
  have hK : IsCompact (frontier U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hUb.closure.subset frontier_subset_closure)
  -- chart neighborhoods at the boundary points
  choose Q i γ W M L z r hQ hW hγ hM hL hz hzW hUP hxP hPb using
    fun x : frontier U => exists_smoothConvexFlatChart hU x.2
  have hPo : ∀ x : frontier U, IsOpen (chartFlatten (Q x) (i x) (γ x) ⁻¹' ball (z x) (r x)) :=
    fun x => isOpen_preimage_chartFlatten (hW x) (hγ x).continuousOn (isOpen_ball _ _) (hzW x)
  obtain ⟨t, hcov⟩ := hK.elim_nhds_subcover'
    (fun x hx => chartFlatten (Q ⟨x, hx⟩) (i ⟨x, hx⟩) (γ ⟨x, hx⟩) ⁻¹' ball (z ⟨x, hx⟩) (r ⟨x, hx⟩))
    fun x hx => (hPo ⟨x, hx⟩).mem_nhds (hxP ⟨x, hx⟩)
  set P : t → Set (Vec d) := fun j =>
    chartFlatten (Q j.1) (i j.1) (γ j.1) ⁻¹' ball (z j.1) (r j.1)
  have hcov' : frontier U ⊆ ⋃ j : t, P j := fun y hy => by
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcov hy)
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hyx⟩
  have hVo : IsOpen (⋃ j : t, P j) := isOpen_iUnion fun j => hPo j.1
  -- the interior piece and the partition of unity
  obtain ⟨U₀, hU₀o, hcl, hcomp, hUU₀⟩ :=
    exists_isOpen_isCompact_closure_subset hUo hUb hVo hcov'
  set V : Option t → Set (Vec d) := fun o => Option.elim o U₀ P
  have hVo' : ∀ o, IsOpen (V o) := fun o => by
    cases o with
    | none => exact hU₀o
    | some j => exact hPo j.1
  have hKV : closure U ⊆ ⋃ o, V o := fun y hy => by
    by_cases hyU : y ∈ U
    · rcases hUU₀ hyU with h | h
      · exact mem_iUnion.2 ⟨none, h⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨some j, hj⟩
    · have hyfr : y ∈ frontier U := by rw [hUo.frontier_eq]; exact ⟨hy, hyU⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov' hyfr)
      exact mem_iUnion.2 ⟨some j, hj⟩
  obtain ⟨Z, δ, hδ, hZ, hZs, -, hZsum⟩ := exists_smooth_partition_of_isCompact
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hUb.closure) V hVo' hKV
  have hZc : ∀ o, HasCompactSupport (Z o) := fun o => by
    cases o with
    | none => exact hcomp.of_isClosed_subset (isClosed_tsupport _) ((hZs none).trans subset_closure)
    | some j =>
      exact (hPb j.1).isCompact_closure.of_isClosed_subset (isClosed_tsupport _)
        ((hZs (some j)).trans subset_closure)
  have hZ0U : tsupport (Z none) ⊆ U := (hZs none).trans (subset_closure.trans hcl)
  -- the pieces `ζ_o u` and their approximants
  set D2p : Option t → Fin d → Vec d → Vec d := fun o k x =>
    Z o x • D2u k x + Du x k • gradient (Z o) x +
      (coordinateDerivative k (Z o) x • Du x + u x • gradient (coordinateDerivative k (Z o)) x)
    with hD2p
  have hpc : ∀ o, IsW2p U 2 (fun x => Z o x * u x)
      (fun x => Z o x • Du x + u x • gradient (Z o) x) (D2p o) := fun o =>
    hu.smooth_mul (hZ o) (hZc o)
  choose φc hφcs hφcc hφcfr hφcconv using fun j : t =>
    exists_kadlecApprox_chart hUo (hQ j.1) (hW j.1) (hγ j.1) (hM j.1) (hL j.1) (hz j.1) (hzW j.1)
      (hUP j.1) (hZ (some j)) (hZc (some j)) (hZs (some j)) hu0 hu
  obtain ⟨φ0, hφ0s, hφ0c, hφ0U, hφ0conv⟩ := exists_kadlecApprox_interior hUo
    (show IsCompact (tsupport (Z none)) from hZc none) hZ0U (hpc none) fun x hx => by
      simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  set F : Option t → ℕ → Vec d → ℝ := fun o => Option.elim o φ0 φc with hF
  have hFs : ∀ o n, ContDiff ℝ (⊤ : ℕ∞) (F o n) := fun o n => by
    cases o with
    | none => exact hφ0s n
    | some j => exact hφcs j n
  have hFc : ∀ o n, HasCompactSupport (F o n) := fun o n => by
    cases o with
    | none => exact hφ0c n
    | some j => exact hφcc j n
  have hFfr : ∀ o n, ∀ x ∈ frontier U, F o n x = 0 := fun o n x hx => by
    cases o with
    | none =>
      rw [hUo.frontier_eq] at hx
      exact image_eq_zero_of_notMem_tsupport fun h => hx.2 (hφ0U n h)
    | some j => exact hφcfr j n x hx
  have hFconv : ∀ o k j, Tendsto (fun n => eLpNorm (fun x => smoothHess (F o n) k x j -
      D2p o k x j) 2 (volume.restrict U)) atTop (𝓝 0) := fun o k j => by
    cases o with
    | none => exact hφ0conv k j
    | some j' => exact hφcconv j' k j
  have hF3 : ∀ o n, ContDiff ℝ 3 (F o n) := fun o n =>
    (hFs o n).of_le (WithTop.coe_le_coe.2 le_top)
  -- the pieces add up to `u`
  have hS := IsW2p.finset_sum Finset.univ fun o _ => hpc o
  have hSU : (fun x => ∑ o, Z o x * u x) =ᵐ[volume.restrict U] u :=
    ae_restrict_of_forall_mem hUm fun x hx => by
      have h := hZsum x (Metric.self_subset_thickening hδ _ (subset_closure hx))
      show ∑ o, Z o x * u x = u x
      rw [← Finset.sum_mul, h, one_mul]
  have hD2 : ∀ k, ∀ᵐ x ∂(volume.restrict U), ∑ o, D2p o k x = D2u k x := fun k =>
    IsW2p.ae_eq_hessian hUo hS hu hSU k
  -- the approximants
  refine ⟨fun n x => ∑ o, F o n x, fun n => ⟨ContDiff.sum fun o _ => hF3 o n,
    fun x hx => Finset.sum_eq_zero fun o _ => hFfr o n x hx⟩, fun n k j => ?_, fun k j => ?_⟩
  · have e : (fun x => smoothHess (fun x => ∑ o, F o n x) k x j) =
        fun x => ∑ o, smoothHess (F o n) k x j :=
      funext fun x => smoothHess_sum_ka _ (fun o => hFs o n) k j x
    rw [e]
    exact memLp_finsetSum _ fun o _ =>
      ((continuous_smoothHess (hF3 o n) k j).memLp_of_hasCompactSupport
      (HasCompactSupport.coordinateDerivative (HasCompactSupport.coordinateDerivative (hFc o n) k)
        j)).restrict U
  · have hle : ∀ n, eLpNorm (fun x => smoothHess (fun x => ∑ o, F o n x) k x j - D2u k x j) 2
        (volume.restrict U) ≤ ∑ o, eLpNorm (fun x => smoothHess (F o n) k x j - D2p o k x j) 2
          (volume.restrict U) := fun n => by
      have hae : (fun x => smoothHess (fun x => ∑ o, F o n x) k x j - D2u k x j)
          =ᵐ[volume.restrict U]
          ∑ o, fun x => smoothHess (F o n) k x j - D2p o k x j := by
        filter_upwards [hD2 k] with x hx
        rw [Finset.sum_apply, smoothHess_sum_ka _ (fun o => hFs o n), ← hx, Finset.sum_apply,
          Finset.sum_sub_distrib]
      refine (eLpNorm_congr_ae hae).trans_le (eLpNorm_sum_le one_le_two)
    have hlim := tendsto_finsetSum (Finset.univ : Finset (Option t)) fun o _ => hFconv o k j
    simp only [Finset.sum_const_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hle

/-! ## Kadlec's inequality and Proposition B.18 -/

/-- **Kadlec's inequality on bounded smooth convex domains** (the hypothesis of `proposition_B_18_of_kadlec` on
the domains `U_m` of `exists_smoothConvexDomain_approx`). -/
theorem kadlecInequality_of_isSmoothConvexDomain {U : Set (Vec d)} (hU : IsSmoothConvexDomain U)
    (hb : Bornology.IsBounded U) : KadlecInequality U :=
  kadlecInequality_of_hasKadlecApproximation hU hb
    (hasKadlecApproximation_of_isSmoothConvexDomain hU hb)

/-- **Proposition B.18** (`H²` regularity for the Dirichlet problem on bounded convex or `C^{1,1}`
domains). -/
theorem proposition_B_18 : proposition_B_18_statement :=
  proposition_B_18_of_hasKadlecApproximation fun _ _ hW hb =>
    hasKadlecApproximation_of_isSmoothConvexDomain hW hb

end QSH
