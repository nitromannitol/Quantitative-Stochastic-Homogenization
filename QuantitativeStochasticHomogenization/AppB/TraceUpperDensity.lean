import QuantitativeStochasticHomogenization.AppB.PropositionB15
import QuantitativeStochasticHomogenization.AppB.LipschitzChartCover

/-!
# The `(d − 1)`-dimensional upper density of the boundary of a Lipschitz domain

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.15 (Sobolev trace theorem, (B.10) with the Besov norm). No printed proof
(p. 470: a special case of [82, Chap. VII, Theorem 1], see also [94]; neither source
available); the proof formalized here is a standard argument, reconstructed, not compared with the
sources (no deviation row).

Filled gap: the `(d − 1)`-dimensional upper density of `∂U`, from the Lipschitz charts (upper bound
only). For a set `V` with Lipschitz chart data (`J` charts, constant `L`), every point `z` of `ℝ^d`
(on `∂V` or not) and every `r ≥ 0`,

`μH[d−1](∂V ∩ cube z r) ≤ J K^{d−1} (d r)^{d−1}`, `K = chartLipschitzConst d L`

(`hausdorff_frontier_inter_cube_le`): in each chart, `μH[d−1]` on `∂V ∩ N_j` is at most `K^{d−1}`
times the Lebesgue measure of the graph parameters (`lintegral_frontier_inter_chart_le`), and the
parameters whose graph point lies in `cube z r` have measure `≤ (d r)^{d−1}`
(`volume_graphMap_preimage_cube_le`). Since `x ∈ cube z r ↔ z ∈ cube x r`, this is also the bound of
`σ{x ∈ ∂V : z ∈ cube x r}` (`hausdorff_frontier_setOf_mem_cube_le`).

For a bounded Lipschitz domain `U`: `exists_hausdorff_frontier_inter_cube_le` (one constant
`C(U, d)`) and `hausdorff_frontier_lt_top` (`σ(∂U) < ∞`).
-/

open MeasureTheory Set
open scoped ENNReal NNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Upper density of `∂V` in one chart.** For a chart `(N, Q, i, γ)` of `V` with an `L`-Lipschitz
graph function, `μH[d−1](∂V ∩ N ∩ cube z r) ≤ K^{d−1} (d r)^{d−1}`. -/
theorem hausdorff_frontier_inter_chart_inter_cube_le {V N : Set (Vec d)} (hVo : IsOpen V)
    (hNo : IsOpen N) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {i : Fin d} {L : ℝ≥0} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    (hVN : V ∩ N = {y ∈ N | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i}) (z : Vec d) (r : ℝ) :
    μH[(d : ℝ) - 1] (frontier V ∩ N ∩ cube z r) ≤
      (chartLipschitzConst d L : ℝ≥0∞) ^ ((d : ℝ) - 1) * ENNReal.ofReal (d * r) ^ (d - 1) := by
  have hcm : MeasurableSet (cube z r) := (isOpen_cube_eq z r).measurableSet
  have hΦm : Measurable (chartGraphMap Q i γ) := measurable_chartGraphMap hγ.continuous.measurable
  have hg : Measurable ((cube z r).indicator (1 : Vec d → ℝ≥0∞)) :=
    measurable_one.indicator hcm
  have e : μH[(d : ℝ) - 1] (frontier V ∩ N ∩ cube z r) =
      ∫⁻ x in frontier V ∩ N, (cube z r).indicator 1 x ∂μH[(d : ℝ) - 1] := by
    rw [lintegral_indicator_one hcm, Measure.restrict_apply hcm, inter_comm]
  rw [e]
  refine lintegral_frontier_inter_chart_le hVo hNo hQ hγ hVN hg fun A _ _ => ?_
  calc ∫⁻ x' in A, (cube z r).indicator 1 (chartGraphMap Q i γ x')
      ≤ ∫⁻ x', (chartGraphMap Q i γ ⁻¹' cube z r).indicator 1 x' := by
        refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
        congr 1
    _ = volume (chartGraphMap Q i γ ⁻¹' cube z r) := lintegral_indicator_one (hΦm hcm)
    _ ≤ volume {x' | z ∈ cube (chartGraphMap Q i γ x') r} :=
        measure_mono fun x' hx' => mem_cube_comm.1 hx'
    _ ≤ ENNReal.ofReal (d * r) ^ (d - 1) := volume_graphMap_preimage_cube_le hQ γ z

/-- **The `(d − 1)`-dimensional upper density of `∂V`** (filled gap). For a set `V` with Lipschitz
chart data (`J` charts, constant `L`), every `z` and every `r`,
`μH[d−1](∂V ∩ cube z r) ≤ J K^{d−1} (d r)^{d−1}`, `K = chartLipschitzConst d L`. -/
theorem hausdorff_frontier_inter_cube_le {J : ℕ} {L : ℝ≥0} {V : Set (Vec d)}
    (hV : IsLipschitzChartCover J L V) (z : Vec d) (r : ℝ) :
    μH[(d : ℝ) - 1] (frontier V ∩ cube z r) ≤
      J * ((chartLipschitzConst d L : ℝ≥0∞) ^ ((d : ℝ) - 1) *
        ENNReal.ofReal (d * r) ^ (d - 1)) := by
  obtain ⟨hVo, N, Q, i, γ, hNo, hQ, hγ, hVN, hfr⟩ := hV
  have hsub : frontier V ∩ cube z r ⊆ ⋃ j, frontier V ∩ N j ∩ cube z r := fun x hx => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hfr hx.1)
    exact mem_iUnion.2 ⟨j, ⟨hx.1, hj⟩, hx.2⟩
  calc μH[(d : ℝ) - 1] (frontier V ∩ cube z r)
      ≤ μH[(d : ℝ) - 1] (⋃ j, frontier V ∩ N j ∩ cube z r) := measure_mono hsub
    _ ≤ ∑' j, μH[(d : ℝ) - 1] (frontier V ∩ N j ∩ cube z r) := measure_iUnion_le _
    _ = ∑ j, μH[(d : ℝ) - 1] (frontier V ∩ N j ∩ cube z r) := tsum_fintype _
    _ ≤ ∑ _j : Fin J,
          (chartLipschitzConst d L : ℝ≥0∞) ^ ((d : ℝ) - 1) * ENNReal.ofReal (d * r) ^ (d - 1) :=
        Finset.sum_le_sum fun j _ =>
          hausdorff_frontier_inter_chart_inter_cube_le hVo (hNo j) (hQ j) (hγ j) (hVN j) z r
    _ = _ := by simp

/-- The same bound for the set of boundary points `x` whose cube `cube x r` contains `z`:
`σ{x ∈ ∂V : z ∈ cube x r} ≤ J K^{d−1} (d r)^{d−1}`. -/
theorem hausdorff_frontier_setOf_mem_cube_le {J : ℕ} {L : ℝ≥0} {V : Set (Vec d)}
    (hV : IsLipschitzChartCover J L V) (z : Vec d) (r : ℝ) :
    μH[(d : ℝ) - 1] {x | x ∈ frontier V ∧ z ∈ cube x r} ≤
      J * ((chartLipschitzConst d L : ℝ≥0∞) ^ ((d : ℝ) - 1) *
        ENNReal.ofReal (d * r) ^ (d - 1)) := by
  have e : {x | x ∈ frontier V ∧ z ∈ cube x r} = frontier V ∩ cube z r := by
    ext x
    exact and_congr_right fun _ => mem_cube_comm
  rw [e]
  exact hausdorff_frontier_inter_cube_le hV z r

/-- **The upper density for a bounded Lipschitz domain**: there is `C(U, d)` such that
`μH[d−1](∂U ∩ cube z r) ≤ C r^{d−1}` for every `z` and every `r ≥ 0`. -/
theorem exists_hausdorff_frontier_inter_cube_le {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (r : ℝ), 0 ≤ r →
      μH[(d : ℝ) - 1] (frontier U ∩ cube z r) ≤ ENNReal.ofReal C * ENNReal.ofReal r ^ (d - 1) := by
  obtain ⟨J, L, hJL⟩ := exists_isLipschitzChartCover d U hU hUb
  set K : ℝ := (chartLipschitzConst d L : ℝ) with hK
  have hK0 : 0 < K := NNReal.coe_pos.2 (chartLipschitzConst_pos d L)
  refine ⟨((J : ℝ) + 1) * K ^ ((d : ℝ) - 1) * (d : ℝ) ^ (d - 1), ?_, fun z r hr => ?_⟩
  · have hd : (0 : ℝ) < (d : ℝ) ^ (d - 1) := by
      rcases Nat.eq_zero_or_pos d with h | h
      · simp [h]
      · exact pow_pos (Nat.cast_pos.2 h) _
    exact mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hK0 _)) hd
  refine (hausdorff_frontier_inter_cube_le hJL z r).trans (le_of_eq_of_le rfl ?_)
  have e2 : (chartLipschitzConst d L : ℝ≥0∞) ^ ((d : ℝ) - 1) =
      ENNReal.ofReal (K ^ ((d : ℝ) - 1)) := by
    rw [← ENNReal.ofReal_rpow_of_pos hK0, hK, ENNReal.ofReal_coe_nnreal]
  rw [e2, ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_pow,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast J,
    ENNReal.ofReal_one,
    ENNReal.ofReal_pow (Nat.cast_nonneg _)]
  calc (J : ℝ≥0∞) * (ENNReal.ofReal (K ^ ((d : ℝ) - 1)) *
        (ENNReal.ofReal (d : ℝ) ^ (d - 1) * ENNReal.ofReal r ^ (d - 1)))
      ≤ ((J : ℝ≥0∞) + 1) * (ENNReal.ofReal (K ^ ((d : ℝ) - 1)) *
          (ENNReal.ofReal (d : ℝ) ^ (d - 1) * ENNReal.ofReal r ^ (d - 1))) :=
        mul_le_mul' le_self_add le_rfl
    _ = ((J : ℝ≥0∞) + 1) * ENNReal.ofReal (K ^ ((d : ℝ) - 1)) *
          ENNReal.ofReal (d : ℝ) ^ (d - 1) * ENNReal.ofReal r ^ (d - 1) := by
        ring

/-- **`σ(∂U) < ∞`** for a bounded Lipschitz domain. -/
theorem hausdorff_frontier_lt_top {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) : μH[(d : ℝ) - 1] (frontier U) < ⊤ := by
  obtain ⟨C, -, hC⟩ := exists_hausdorff_frontier_inter_cube_le hU hUb
  obtain ⟨R, hR⟩ := (hUb.closure.subset frontier_subset_closure).subset_closedBall (0 : Vec d)
  have hR0 : 0 ≤ 2 * |R| + 1 := by positivity
  have hsub : frontier U ⊆ frontier U ∩ cube 0 (2 * |R| + 1) := fun x hx => by
    refine ⟨hx, fun l => ?_⟩
    have h1 : dist x 0 ≤ R := hR hx
    have h2 : |x l| ≤ R := by
      have := dist_le_pi_dist x 0 l
      rw [Real.dist_eq, Pi.zero_apply, sub_zero] at this
      linarith
    simp only [Pi.zero_apply, sub_zero]
    linarith [le_abs_self R]
  calc μH[(d : ℝ) - 1] (frontier U) ≤ μH[(d : ℝ) - 1] (frontier U ∩ cube 0 (2 * |R| + 1)) :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (2 * |R| + 1) ^ (d - 1) := hC 0 _ hR0
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)

end QSH
