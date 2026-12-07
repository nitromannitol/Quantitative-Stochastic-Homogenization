import QuantitativeStochasticHomogenization.AppB.TraceGraph

/-!
# Proposition B.15, the `L^p(∂V)` bound of the trace, with uniform chart constants

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.15 (Sobolev trace theorem), in the case stated by
`proposition_B_15_lp_uniform_statement`: the bound of `‖f‖_{L^p(∂V)}` by the norm of `f` in
`W^{α,p}(∂V + B_1)`, with a constant depending only on `d`, `α`, `p` and the number `J` and the
Lipschitz constant `L` of the charts of `V` (`IsLipschitzChartCover`).

The trace bound along one graph (`exists_lintegral_enorm_graphMap_le`) is combined with the
comparison of the Hausdorff measure of `∂V ∩ N_j` with the image of Lebesgue measure under the
graph map, then summed over the `J` charts.

* `frontier_inter_subset_range_chartGraphMap`: in a one-sided chart, a frontier point of `V` lies
  on the graph;
* `lipschitzWith_chartGraphMap`: the graph map is Lipschitz, with the constant `chartLipschitzConst`
  (for the supremum distances), `(d + 1) max(1, L)`;
* `lintegral_hausdorff_le_of_subset_image`: `∫_S g dμH[n] ≤ K^n ∫_A g ∘ Φ` if `Φ` is `K`-Lipschitz
  from `ℝ^n` and `S ⊆ Φ(A)`;
* `lintegral_frontier_inter_chart_le`: the combination for `∂V ∩ N_j`;
* `proposition_B_15_lp_uniform`: the sum over the charts and the `p`-th root, with
  `C = ((J + 1) K^{d-1} C_graph)^{1/p}`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The frontier lies on the graph -/

/-- In a one-sided chart `(N, Q, i, γ)` with a continuous graph function, a frontier point of `V`
in `N` is on the graph. -/
theorem frontier_inter_subset_range_chartGraphMap {V N : Set (Vec d)} (hVo : IsOpen V)
    (hNo : IsOpen N) {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {i : Fin d} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : Continuous γ)
    (hVN : V ∩ N = {y ∈ N | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i}) :
    frontier V ∩ N ⊆ range (chartGraphMap Q i γ) := by
  intro x hx0
  have h := frontier_inter_eq_graph_of_continuousOn hVo hNo hQ (W := univ) hγ.continuousOn
    (mapsTo_univ _ _) hVN
  rw [h] at hx0
  have hx : (Q *ᵥ x) i = γ (coordsExcept i (Q *ᵥ x)) := hx0.2
  refine ⟨coordsExcept i (Q *ᵥ x), ?_⟩
  have hins : insertCoord i (coordsExcept i (Q *ᵥ x)) (γ (coordsExcept i (Q *ᵥ x))) = Q *ᵥ x := by
    funext j
    by_cases hj : j = i
    · simpa [insertCoord, hj] using hx.symm
    · simp [insertCoord, hj, coordsExcept]
  unfold chartGraphMap
  rw [hins, Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ,
    Matrix.one_mulVec]

/-! ## The graph map is Lipschitz -/

/-- The Lipschitz constant `(d + 1) max(1, L)` of the graph map of an `L`-Lipschitz function, for
the supremum distances. -/
def chartLipschitzConst (d : ℕ) (L : ℝ≥0) : ℝ≥0 := ((d : ℝ≥0) + 1) * max 1 L

theorem chartLipschitzConst_pos (d : ℕ) (L : ℝ≥0) : 0 < chartLipschitzConst d L :=
  mul_pos (by positivity) (lt_max_of_lt_left one_pos)

theorem lipschitzWith_chartGraphMap {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d} {L : ℝ≥0}
    {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ) :
    LipschitzWith (chartLipschitzConst d L) (chartGraphMap Q i γ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  set D : ℝ := max 1 (L : ℝ) * dist x y with hD
  have hD0 : 0 ≤ D := by positivity
  have hcoe : ((chartLipschitzConst d L : ℝ≥0) : ℝ) * dist x y = ((d : ℝ) + 1) * D := by
    simp only [chartLipschitzConst, hD]
    push_cast
    ring
  rw [hcoe]
  have hcomp : ∀ l, |insertCoord i x (γ x) l - insertCoord i y (γ y) l| ≤ D := by
    intro l
    by_cases hl : l = i
    · rw [show insertCoord i x (γ x) l = γ x by simp [insertCoord, hl],
        show insertCoord i y (γ y) l = γ y by simp [insertCoord, hl]]
      calc |γ x - γ y| = dist (γ x) (γ y) := (Real.dist_eq _ _).symm
        _ ≤ L * dist x y := hγ.dist_le_mul x y
        _ ≤ max 1 (L : ℝ) * dist x y :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    · rw [show insertCoord i x (γ x) l = x ⟨l, hl⟩ by simp [insertCoord, hl],
        show insertCoord i y (γ y) l = y ⟨l, hl⟩ by simp [insertCoord, hl]]
      calc |x ⟨l, hl⟩ - y ⟨l, hl⟩| = dist (x ⟨l, hl⟩) (y ⟨l, hl⟩) := (Real.dist_eq _ _).symm
        _ ≤ dist x y := dist_le_pi_dist x y _
        _ ≤ D := by rw [hD]; exact le_mul_of_one_le_left dist_nonneg (le_max_left _ _)
  refine (dist_pi_le_iff (by positivity)).2 fun j => ?_
  rw [Real.dist_eq]
  have hsum : chartGraphMap Q i γ x j - chartGraphMap Q i γ y j =
      ∑ l, Q l j * (insertCoord i x (γ x) l - insertCoord i y (γ y) l) := by
    simp [chartGraphMap, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  rw [hsum]
  calc |∑ l, Q l j * (insertCoord i x (γ x) l - insertCoord i y (γ y) l)|
      ≤ ∑ l, |Q l j * (insertCoord i x (γ x) l - insertCoord i y (γ y) l)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin d, D := Finset.sum_le_sum fun l _ => by
        rw [abs_mul]
        calc |Q l j| * |insertCoord i x (γ x) l - insertCoord i y (γ y) l| ≤ 1 * D :=
              mul_le_mul (abs_apply_le_one_of_mem_orthogonalGroup hQ l j) (hcomp l)
                (abs_nonneg _) zero_le_one
          _ = D := one_mul _
    _ = d * D := by simp
    _ ≤ ((d : ℝ) + 1) * D := by nlinarith

/-! ## Comparison of the Hausdorff measure with the image of Lebesgue measure -/

/-- If `Φ : ℝ^n → ℝ^d` is `K`-Lipschitz and `S ⊆ Φ(A)`, then
`∫_S g dμH[n] ≤ K^n ∫_A g ∘ Φ dx'`. -/
theorem lintegral_hausdorff_le_of_subset_image {ι : Type*} [Fintype ι] {Φ : (ι → ℝ) → Vec d}
    {K : ℝ≥0} (hΦ : LipschitzWith K Φ) (hΦm : Measurable Φ) {A : Set (ι → ℝ)} {S : Set (Vec d)}
    (hS : S ⊆ Φ '' A) {g : Vec d → ℝ≥0∞} (hg : Measurable g) (s : ℝ)
    (hs : (Fintype.card ι : ℝ) = s) :
    ∫⁻ x in S, g x ∂μH[s] ≤ (K : ℝ≥0∞) ^ s * ∫⁻ x' in A, g (Φ x') := by
  subst hs
  have hle : (μH[(Fintype.card ι : ℝ)]).restrict S ≤
      (K : ℝ≥0∞) ^ (Fintype.card ι : ℝ) • Measure.map Φ (volume.restrict A) := by
    refine Measure.le_iff.2 fun E hE => ?_
    rw [Measure.restrict_apply hE, Measure.smul_apply, Measure.map_apply hΦm hE,
      Measure.restrict_apply (hΦm hE), smul_eq_mul]
    calc μH[(Fintype.card ι : ℝ)] (E ∩ S) ≤ μH[(Fintype.card ι : ℝ)] (Φ '' (Φ ⁻¹' E ∩ A)) := by
          refine measure_mono ?_
          rintro x ⟨hxE, hxS⟩
          obtain ⟨a, ha, rfl⟩ := hS hxS
          exact ⟨a, ⟨hxE, ha⟩, rfl⟩
      _ ≤ (K : ℝ≥0∞) ^ (Fintype.card ι : ℝ) * μH[(Fintype.card ι : ℝ)] (Φ ⁻¹' E ∩ A) :=
          hΦ.hausdorffMeasure_image_le (Nat.cast_nonneg _) _
      _ = (K : ℝ≥0∞) ^ (Fintype.card ι : ℝ) * volume (Φ ⁻¹' E ∩ A) := by
          rw [hausdorffMeasure_pi_real]
  calc ∫⁻ x in S, g x ∂μH[(Fintype.card ι : ℝ)]
      ≤ ∫⁻ x, g x ∂((K : ℝ≥0∞) ^ (Fintype.card ι : ℝ) • Measure.map Φ (volume.restrict A)) :=
        lintegral_mono' hle le_rfl
    _ = (K : ℝ≥0∞) ^ (Fintype.card ι : ℝ) * ∫⁻ x, g x ∂(Measure.map Φ (volume.restrict A)) :=
        lintegral_smul_measure _ _
    _ = (K : ℝ≥0∞) ^ (Fintype.card ι : ℝ) * ∫⁻ x' in A, g (Φ x') := by
        rw [lintegral_map hg hΦm]

/-! ## One chart -/

/-- The integral of `g ≥ 0` over `∂V ∩ N` against `μH[d-1]`, for one chart `(N, Q, i, γ)` with an
`L`-Lipschitz graph function: at most `K^{d-1}` times the bound `B` of the integrals
`∫_A g ∘ Φ`, over the measurable sets `A` of coordinates whose graph point is in `∂V`. -/
theorem lintegral_frontier_inter_chart_le {V N : Set (Vec d)} (hVo : IsOpen V) (hNo : IsOpen N)
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {L : ℝ≥0} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} (hγ : LipschitzWith L γ)
    (hVN : V ∩ N = {y ∈ N | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i})
    {g : Vec d → ℝ≥0∞} (hg : Measurable g) {B : ℝ≥0∞}
    (hB : ∀ A : Set ({k : Fin d // k ≠ i} → ℝ), MeasurableSet A →
      (∀ x' ∈ A, chartGraphMap Q i γ x' ∈ frontier V) →
        ∫⁻ x' in A, g (chartGraphMap Q i γ x') ≤ B) :
    ∫⁻ x in frontier V ∩ N, g x ∂μH[(d : ℝ) - 1] ≤
      (chartLipschitzConst d L : ℝ≥0∞) ^ ((d : ℝ) - 1) * B := by
  have hΦm : Measurable (chartGraphMap Q i γ) := measurable_chartGraphMap hγ.continuous.measurable
  have hsub := frontier_inter_subset_range_chartGraphMap hVo hNo hQ hγ.continuous hVN
  set A : Set ({k : Fin d // k ≠ i} → ℝ) := chartGraphMap Q i γ ⁻¹' (frontier V ∩ N) with hA
  have hAm : MeasurableSet A :=
    hΦm (isClosed_frontier.measurableSet.inter hNo.measurableSet)
  have hS : frontier V ∩ N ⊆ chartGraphMap Q i γ '' A := fun x hx => by
    obtain ⟨a, rfl⟩ := hsub hx
    exact ⟨a, hx, rfl⟩
  have h1 : 1 ≤ d := i.pos
  have hs : (Fintype.card {k : Fin d // k ≠ i} : ℝ) = (d : ℝ) - 1 := by
    rw [card_subtype_ne_eq, Nat.cast_sub h1, Nat.cast_one]
  calc ∫⁻ x in frontier V ∩ N, g x ∂μH[(d : ℝ) - 1]
      ≤ (chartLipschitzConst d L : ℝ≥0∞) ^ ((d : ℝ) - 1) *
          ∫⁻ x' in A, g (chartGraphMap Q i γ x') :=
        lintegral_hausdorff_le_of_subset_image (lipschitzWith_chartGraphMap hQ hγ) hΦm hS hg _ hs
    _ ≤ (chartLipschitzConst d L : ℝ≥0∞) ^ ((d : ℝ) - 1) * B := by
        gcongr
        exact hB A hAm fun x' hx' => hx'.1

/-! ## Proposition B.15 -/

/-- **Proposition B.15, the `L^p(∂V)` bound (B.10), with a uniform constant.** -/
theorem proposition_B_15_lp_uniform : proposition_B_15_lp_uniform_statement := by
  intro d α p hα1 hp hpt hαp J L
  obtain ⟨Cg, hCg, hgraph⟩ := exists_lintegral_enorm_graphMap_le d hα1 hp hpt hαp
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
  set K : ℝ≥0 := chartLipschitzConst d L with hK
  have hKpos : (0 : ℝ) < K := NNReal.coe_pos.2 (chartLipschitzConst_pos d L)
  have hX : 0 < ((J : ℝ) + 1) * (K : ℝ) ^ ((d : ℝ) - 1) * Cg :=
    mul_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hKpos _)) hCg
  refine ⟨(((J : ℝ) + 1) * (K : ℝ) ^ ((d : ℝ) - 1) * Cg) ^ (1 / p.toReal),
    Real.rpow_pos_of_pos hX _, ?_⟩
  rintro V ⟨hVo, N, Q, i, γ, hNo, hQ, hγ, hVN, hfr⟩ f Df hf hDf
  set W : Set (Vec d) := Metric.thickening 1 (frontier V) with hW
  set M : ℝ≥0∞ := eLpNorm f p (volume.restrict W) + sobolevSeminorm α p W f Df with hM
  have hgm : Measurable fun x => ‖f x‖ₑ ^ p.toReal := hf.measurable.enorm.pow_const _
  have hchart : ∀ j, ∫⁻ x in frontier V ∩ N j, ‖f x‖ₑ ^ p.toReal ∂μH[(d : ℝ) - 1] ≤
      (K : ℝ≥0∞) ^ ((d : ℝ) - 1) * (ENNReal.ofReal Cg * M ^ p.toReal) := by
    intro j
    refine lintegral_frontier_inter_chart_le hVo (hNo j) (hQ j) (hγ j) (hVN j) hgm ?_
    intro A hA hAF
    refine hgraph (Q j) (hQ j) (i j) (γ j) (hγ j).continuous.measurable A hA W ?_ f Df hf hDf
    intro x' hx' z hz
    rw [hW, Metric.mem_thickening_iff]
    refine ⟨chartGraphMap (Q j) (i j) (γ j) x', hAF x' hx', ?_⟩
    rw [dist_pi_lt_iff one_pos]
    intro b
    rw [Real.dist_eq]
    exact lt_trans (hz b) (by norm_num)
  have hsum : ∫⁻ x in frontier V, ‖f x‖ₑ ^ p.toReal ∂μH[(d : ℝ) - 1] ≤
      ENNReal.ofReal (((J : ℝ) + 1) * (K : ℝ) ^ ((d : ℝ) - 1) * Cg) * M ^ p.toReal := by
    have hsubset : frontier V ⊆ ⋃ j, (frontier V ∩ N j) := fun x hx => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hfr hx)
      exact mem_iUnion.2 ⟨j, hx, hj⟩
    have e1 : ENNReal.ofReal ((J : ℝ) + 1) = (J : ℝ≥0∞) + 1 := by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]
      simp
    have e2 : ENNReal.ofReal ((K : ℝ) ^ ((d : ℝ) - 1)) = (K : ℝ≥0∞) ^ ((d : ℝ) - 1) := by
      rw [← ENNReal.ofReal_rpow_of_pos hKpos, ENNReal.ofReal_coe_nnreal]
    calc ∫⁻ x in frontier V, ‖f x‖ₑ ^ p.toReal ∂μH[(d : ℝ) - 1]
        ≤ ∫⁻ x in ⋃ j, (frontier V ∩ N j), ‖f x‖ₑ ^ p.toReal ∂μH[(d : ℝ) - 1] :=
          lintegral_mono_set hsubset
      _ ≤ ∑' j, ∫⁻ x in frontier V ∩ N j, ‖f x‖ₑ ^ p.toReal ∂μH[(d : ℝ) - 1] :=
          lintegral_iUnion_le _ _
      _ = ∑ j, ∫⁻ x in frontier V ∩ N j, ‖f x‖ₑ ^ p.toReal ∂μH[(d : ℝ) - 1] := tsum_fintype _
      _ ≤ ∑ _j : Fin J, (K : ℝ≥0∞) ^ ((d : ℝ) - 1) * (ENNReal.ofReal Cg * M ^ p.toReal) :=
          Finset.sum_le_sum fun j _ => hchart j
      _ = (J : ℝ≥0∞) * ((K : ℝ≥0∞) ^ ((d : ℝ) - 1) * (ENNReal.ofReal Cg * M ^ p.toReal)) := by
          simp
      _ ≤ ((J : ℝ≥0∞) + 1) * ((K : ℝ≥0∞) ^ ((d : ℝ) - 1) * (ENNReal.ofReal Cg * M ^ p.toReal)) :=
          mul_le_mul' le_self_add le_rfl
      _ = ENNReal.ofReal (((J : ℝ) + 1) * (K : ℝ) ^ ((d : ℝ) - 1) * Cg) * M ^ p.toReal := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), e1, e2]
          ring
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt hf.aestronglyMeasurable]
  calc (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂(μH[(d : ℝ) - 1]).restrict (frontier V)) ^ (1 / p.toReal)
      ≤ (ENNReal.ofReal (((J : ℝ) + 1) * (K : ℝ) ^ ((d : ℝ) - 1) * Cg) * M ^ p.toReal) ^
          (1 / p.toReal) := ENNReal.rpow_le_rpow hsum (by positivity)
    _ = ENNReal.ofReal ((((J : ℝ) + 1) * (K : ℝ) ^ ((d : ℝ) - 1) * Cg) ^ (1 / p.toReal)) * M := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg hX.le (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq.ne', ENNReal.rpow_one]

end QSH
