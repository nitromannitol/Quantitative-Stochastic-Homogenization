import QuantitativeStochasticHomogenization.AppB.LevelSetCharts

/-!
# The coarea inequality for the boundary layer of a Lipschitz domain

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, proof of Lemma 6.14 (Step 1): the layer `∂U + B_r` of a bounded Lipschitz domain is
swept by the level sets `{dist(·, ∂U) = t}`, `0 < t < r`, and
`∫_{∂U + B_r} F ≤ C ∫_0^r ∫_{{dist(·, ∂U) = t}} F dμH[d-1] dt`
(`coarea_inequality`, the statement `coarea_inequality_statement`).

The proof follows the plan of the book's chart argument, chart by chart and side by side.

* One chart (`coarea_piece`). For `Q`, `i`, an `L`-Lipschitz `γ`, the map
  `(t, v) ↦ Qᵀ (v, γ_t(v))` (`levelCoord`, with `γ_t = chartLevel`) is Lipschitz with a constant
  `K(d, L)` (`lipschitzWith_levelMap`), and its image of `ℝ^{d-1} × [0, r)` contains the layer part
  `{y : γ(y') ≤ y_i, dist(y, Ωᶜ) < r}` of the chart (`chartLevel_chartDist_eq`). A Lipschitz map
  raises `μH[d] = volume` by at most `K^d` (`lintegral_le_mul_lintegral_comp_of_lipschitz`),
  Tonelli splits `ℝ^d = ℝ × ℝ^{d-1}` (`setLIntegral_levelMap_preimage`), and for fixed `t` the
  projection `Qy ↦ y'` is a `√d`-Lipschitz left inverse of the graph map, which bounds the
  Lebesgue integral of the coordinates by `(√d)^{d-1}` times the integral over the level set for
  `μH[d-1]` (`lintegral_levelGraph_le`).
* The cover (`coarea_inequality`). The charts of `exists_lipschitzChartBalls`, on the inside
  (`Q_j`, `γ_j`) and on the outside (the reflected chart `diag(…, -1, …) Q_j`, `-γ_j`), cover the
  layer; on the cores the distance to the chart complement is `dist(·, ∂U)`.

The outer integral in `t` is never required to be measurable: on each piece the right side is
bounded below by a function of `t` that is measurable (Tonelli), by `lintegral_mono`, which holds
for the lower integral. The set `{t = 0}` is null.
-/

open MeasureTheory Set
open scoped NNReal ENNReal Matrix

noncomputable section

namespace QSH

/-! ## Lipschitz images and the Hausdorff measure -/

/-- A `K`-Lipschitz map `f` raises `μH[s]` by at most `K^s`, in integral form: if `E ⊆ f '' T`,
`∫_E G dμH[s] ≤ K^s ∫_T G ∘ f dμH[s]`. -/
theorem lintegral_le_mul_lintegral_comp_of_lipschitz {X Y : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) {s : ℝ} (hs : 0 ≤ s) {T : Set X} {E : Set Y}
    (hE : E ⊆ f '' T) {G : Y → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y in E, G y ∂(μH[s] : Measure Y) ≤
      (K : ℝ≥0∞) ^ s * ∫⁻ x in T, G (f x) ∂(μH[s] : Measure X) := by
  have hmeas : Measurable f := hf.continuous.measurable
  have hle : (μH[s] : Measure Y).restrict E ≤
      (K : ℝ≥0∞) ^ s • Measure.map f ((μH[s] : Measure X).restrict T) := by
    refine Measure.le_iff.2 fun S hS => ?_
    rw [Measure.restrict_apply hS, Measure.smul_apply, Measure.map_apply hmeas hS,
      Measure.restrict_apply (hmeas hS), smul_eq_mul]
    calc (μH[s] : Measure Y) (S ∩ E) ≤ (μH[s] : Measure Y) (f '' (f ⁻¹' S ∩ T)) := by
          refine measure_mono fun y hy => ?_
          obtain ⟨x, hxT, rfl⟩ := hE hy.2
          exact ⟨x, ⟨hy.1, hxT⟩, rfl⟩
      _ ≤ _ := hf.hausdorffMeasure_image_le hs _
  calc ∫⁻ y in E, G y ∂(μH[s] : Measure Y)
      ≤ ∫⁻ y, G y ∂((K : ℝ≥0∞) ^ s • Measure.map f ((μH[s] : Measure X).restrict T)) :=
        lintegral_mono' hle le_rfl
    _ = _ := by rw [lintegral_smul_measure, lintegral_map hG hmeas, smul_eq_mul]

/-! ## Orthogonal matrices and the coordinates of `ℝ^{n+1}` -/

theorem norm_transpose_mulVec_le {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) :
    ‖Qᵀ *ᵥ x‖ ≤ Real.sqrt d * ‖x‖ := by
  have hQt : Qᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff (Fin d) ℝ, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  rw [Real.norm_eq_abs]
  exact abs_mulVec_apply_le_of_mem_orthogonalGroup hQt x j

theorem abs_sub_le_dist_pi {d : ℕ} (u u' : Vec d) (k : Fin d) : |u k - u' k| ≤ dist u u' := by
  have := dist_le_pi_dist u u' k
  rwa [Real.dist_eq] at this

variable {n : ℕ}

/-- The coordinates other than `i` of `ℝ^{n+1}`, from a point of `ℝ^n` (indexed by `Fin n`). -/
def coordsFin (i : Fin (n + 1)) (v : Fin n → ℝ) : {k : Fin (n + 1) // k ≠ i} → ℝ :=
  fun j => v (Classical.choose (Fin.exists_succAbove_eq j.2))

theorem coordsFin_succAbove (i : Fin (n + 1)) (v : Fin n → ℝ) (m : Fin n) :
    coordsFin i v ⟨i.succAbove m, Fin.succAbove_ne i m⟩ = v m :=
  congrArg v (Fin.succAbove_right_injective
    (Classical.choose_spec (Fin.exists_succAbove_eq (Fin.succAbove_ne i m))))

theorem insCoord_coordsFin (i : Fin (n + 1)) (a : ℝ) (v : Fin n → ℝ) :
    insCoord i (coordsFin i v) a = Fin.insertNth i a v := by
  ext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨m, rfl⟩
  · simp
  · rw [Fin.insertNth_apply_succAbove]
    simpa [insCoord, Fin.succAbove_ne] using coordsFin_succAbove i v m

theorem coordsFin_removeNth (i : Fin (n + 1)) (y : Vec (n + 1)) :
    coordsFin i (fun k => y (i.succAbove k)) = coordsExcept i y := by
  ext j
  simp only [coordsFin, coordsExcept]
  rw [Classical.choose_spec (Fin.exists_succAbove_eq j.2)]

theorem coordsExcept_insertNth (i : Fin (n + 1)) (a : ℝ) (v : Fin n → ℝ) :
    coordsExcept i (Fin.insertNth i a v : Vec (n + 1)) = coordsFin i v := by
  rw [← insCoord_coordsFin i a v, coordsExcept_insCoord]

theorem dist_coordsFin_le (i : Fin (n + 1)) (v v' : Fin n → ℝ) :
    dist (coordsFin i v) (coordsFin i v') ≤ dist v v' := by
  refine (dist_pi_le_iff dist_nonneg).2 fun j => ?_
  exact dist_le_pi_dist v v' _

theorem norm_insertNth_sub_le (i : Fin (n + 1)) (a a' : ℝ) (v v' : Fin n → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (ha : |a - a'| ≤ c) (hv : ‖v - v'‖ ≤ c) :
    ‖(Fin.insertNth i a v : Vec (n + 1)) - Fin.insertNth i a' v'‖ ≤ c := by
  refine (pi_norm_le_iff_of_nonneg hc).2 fun k => ?_
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨m, rfl⟩
  · simpa [Real.norm_eq_abs] using ha
  · simp only [Pi.sub_apply, Fin.insertNth_apply_succAbove]
    exact (norm_le_pi_norm (v - v') m).trans hv

/-! ## The graph map of the parallel sets -/

/-- The point `Qᵀ (v, γ_t v)` of the level set `t` over `v ∈ ℝ^n`. -/
def levelGraph (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1))
    (γ : ({k : Fin (n + 1) // k ≠ i} → ℝ) → ℝ) (t : ℝ) (v : Fin n → ℝ) : Vec (n + 1) :=
  chartPoint Q i (coordsFin i v) (chartLevel Q i γ t (coordsFin i v))

/-- The graph map on `ℝ × ℝ^n` (negative `t` is cut off at `0`). -/
def levelCoord (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1))
    (γ : ({k : Fin (n + 1) // k ≠ i} → ℝ) → ℝ) (p : ℝ × (Fin n → ℝ)) : Vec (n + 1) :=
  levelGraph Q i γ (max p.1 0) p.2

/-- The graph map on `ℝ^{n+1}`, with `t` the `i`-th coordinate. -/
def levelMap (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1))
    (γ : ({k : Fin (n + 1) // k ≠ i} → ℝ) → ℝ) (u : Vec (n + 1)) : Vec (n + 1) :=
  levelGraph Q i γ (max (u i) 0) (fun k => u (i.succAbove k))

/-- The projection `y ↦ (Q y)'` onto the coordinates other than `i`, a left inverse of
`levelGraph`. -/
def levelProj (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) (z : Vec (n + 1)) :
    Fin n → ℝ :=
  fun k => (Q *ᵥ z) (i.succAbove k)

/-- The splitting `ℝ^{n+1} ≃ ℝ × ℝ^n` along the `i`-th coordinate. -/
def levelSplit (i : Fin (n + 1)) : Vec (n + 1) ≃ᵐ ℝ × (Fin n → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i

theorem levelCoord_levelSplit (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1))
    (γ : ({k : Fin (n + 1) // k ≠ i} → ℝ) → ℝ) (u : Vec (n + 1)) :
    levelCoord Q i γ (levelSplit i u) = levelMap Q i γ u := rfl

theorem levelMap_levelSplit_symm (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1))
    (γ : ({k : Fin (n + 1) // k ≠ i} → ℝ) → ℝ) (p : ℝ × (Fin n → ℝ)) :
    levelMap Q i γ ((levelSplit i).symm p) = levelCoord Q i γ p := by
  have := levelCoord_levelSplit Q i γ ((levelSplit i).symm p)
  rw [(levelSplit i).apply_symm_apply] at this
  exact this.symm

/-- The constant `√(n+1) (L + M + 1)` of the Lipschitz bound of `levelMap`. -/
def levelMapConst (n : ℕ) (L : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (Real.sqrt ((n + 1 : ℕ) : ℝ) * (L + chartSlope (n + 1) L + 1))

/-- The constant `√(n+1)` of the Lipschitz bound of `levelProj`. -/
def projConst (n : ℕ) : ℝ≥0 := Real.toNNReal (Real.sqrt ((n + 1 : ℕ) : ℝ))

/-- The constant of the coarea inequality for one chart, `K^{n+1} (√(n+1))^n`. -/
def coareaConst (n : ℕ) (L : ℝ≥0) : ℝ≥0 := levelMapConst n L ^ (n + 1) * projConst n ^ n

/-- The layer part `{y ∈ B : γ(y') ≤ y_i, dist(y, Ωᶜ) < r}` of one chart. -/
def chartLayerPiece (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1))
    (γ : ({k : Fin (n + 1) // k ≠ i} → ℝ) → ℝ) (B : Set (Vec (n + 1))) (r : ℝ) :
    Set (Vec (n + 1)) :=
  {y | y ∈ B ∧ γ (coordsExcept i (Q *ᵥ y)) ≤ (Q *ᵥ y) i ∧ chartDist Q i γ y < r}

section Graph

variable {Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {i : Fin (n + 1)}
  {γ : ({k : Fin (n + 1) // k ≠ i} → ℝ) → ℝ} {L : ℝ≥0}

theorem mulVec_levelGraph (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (t : ℝ)
    (v : Fin n → ℝ) :
    Q *ᵥ levelGraph Q i γ t v = Fin.insertNth i (chartLevel Q i γ t (coordsFin i v)) v := by
  rw [levelGraph, mulVec_chartPoint hQ, insCoord_coordsFin]

theorem levelProj_levelGraph (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (t : ℝ)
    (v : Fin n → ℝ) : levelProj Q i (levelGraph Q i γ t v) = v := by
  funext k
  simp [levelProj, mulVec_levelGraph hQ]

theorem lipschitzWith_levelProj (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    LipschitzWith (projConst n) (levelProj Q i) := by
  refine LipschitzWith.of_dist_le_mul fun z z' => ?_
  rw [projConst, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  refine (dist_pi_le_iff (by positivity)).2 fun k => ?_
  rw [Real.dist_eq]
  have := abs_mulVec_apply_le_of_mem_orthogonalGroup hQ (z - z') (i.succAbove k)
  rw [Matrix.mulVec_sub, ← dist_eq_norm] at this
  exact this

theorem lipschitzWith_levelMap (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hγ : LipschitzWith L γ) : LipschitzWith (levelMapConst n L) (levelMap Q i γ) := by
  refine LipschitzWith.of_dist_le_mul fun u u' => ?_
  have hδ : 0 ≤ dist u u' := dist_nonneg
  have hvv : dist (fun k => u (i.succAbove k)) (fun k => u' (i.succAbove k)) ≤ dist u u' :=
    (dist_pi_le_iff hδ).2 fun k => dist_le_pi_dist u u' _
  have h1 : |max (u i) 0 - max (u' i) 0| ≤ dist u u' :=
    (abs_max_sub_max_le_abs _ _ _).trans (abs_sub_le_dist_pi u u' i)
  have hs : 0 ≤ max (u i) 0 := le_max_right _ _
  have hs' : 0 ≤ max (u' i) 0 := le_max_right _ _
  have hG1 : |chartLevel Q i γ (max (u i) 0) (coordsFin i fun k => u (i.succAbove k)) -
      chartLevel Q i γ (max (u i) 0) (coordsFin i fun k => u' (i.succAbove k))| ≤
        L * dist u u' := by
    have := (lipschitzWith_chartLevel hQ hγ hs).dist_le_mul
      (coordsFin i fun k => u (i.succAbove k)) (coordsFin i fun k => u' (i.succAbove k))
    rw [Real.dist_eq] at this
    exact this.trans (mul_le_mul_of_nonneg_left
      ((dist_coordsFin_le i _ _).trans hvv) L.2)
  have hG2 : |chartLevel Q i γ (max (u i) 0) (coordsFin i fun k => u' (i.succAbove k)) -
      chartLevel Q i γ (max (u' i) 0) (coordsFin i fun k => u' (i.succAbove k))| ≤
        chartSlope (n + 1) L * dist u u' := by
    have := (lipschitzOnWith_chartLevel_param hQ hγ
      (w' := coordsFin i fun k => u' (i.succAbove k))).dist_le_mul _ (mem_Ici.2 hs) _
      (mem_Ici.2 hs')
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ chartSlope_pos.le] at this
    exact this.trans (mul_le_mul_of_nonneg_left h1 chartSlope_pos.le)
  have hM1 : 1 ≤ chartSlope (n + 1) L := one_le_chartSlope
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hc : 0 ≤ ((L : ℝ) + chartSlope (n + 1) L + 1) * dist u u' := by positivity
  have hins := norm_insertNth_sub_le i
    (chartLevel Q i γ (max (u i) 0) (coordsFin i fun k => u (i.succAbove k)))
    (chartLevel Q i γ (max (u' i) 0) (coordsFin i fun k => u' (i.succAbove k)))
    (fun k => u (i.succAbove k)) (fun k => u' (i.succAbove k)) hc
    (by
      have := abs_sub_le (chartLevel Q i γ (max (u i) 0) (coordsFin i fun k => u (i.succAbove k)))
        (chartLevel Q i γ (max (u i) 0) (coordsFin i fun k => u' (i.succAbove k)))
        (chartLevel Q i γ (max (u' i) 0) (coordsFin i fun k => u' (i.succAbove k)))
      nlinarith)
    (by rw [← dist_eq_norm]; nlinarith)
  have hsub : levelMap Q i γ u - levelMap Q i γ u' = Qᵀ *ᵥ
      ((Fin.insertNth i (chartLevel Q i γ (max (u i) 0) (coordsFin i fun k => u (i.succAbove k)))
        (fun k => u (i.succAbove k)) : Vec (n + 1)) -
      Fin.insertNth i (chartLevel Q i γ (max (u' i) 0) (coordsFin i fun k => u' (i.succAbove k)))
        (fun k => u' (i.succAbove k))) := by
    simp only [levelMap, levelGraph, chartPoint, insCoord_coordsFin, Matrix.mulVec_sub]
  rw [dist_eq_norm, hsub]
  calc ‖Qᵀ *ᵥ _‖ ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) * ‖(Fin.insertNth i _ _ : Vec (n + 1)) - _‖ :=
        norm_transpose_mulVec_le hQ _
    _ ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) * (((L : ℝ) + chartSlope (n + 1) L + 1) * dist u u') :=
        mul_le_mul_of_nonneg_left hins (Real.sqrt_nonneg _)
    _ = _ := by
        rw [levelMapConst, Real.coe_toNNReal _ (by positivity)]
        ring

theorem measurable_levelCoord (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hγ : LipschitzWith L γ) : Measurable (levelCoord Q i γ) := by
  have : levelCoord Q i γ = levelMap Q i γ ∘ (levelSplit i).symm :=
    funext fun p => (levelMap_levelSplit_symm Q i γ p).symm
  rw [this]
  exact (lipschitzWith_levelMap hQ hγ).continuous.measurable.comp (levelSplit i).symm.measurable

theorem measurable_levelGraph (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hγ : LipschitzWith L γ) {t : ℝ} (ht : 0 ≤ t) : Measurable (levelGraph Q i γ t) := by
  have : levelGraph Q i γ t = fun v => levelCoord Q i γ (t, v) :=
    funext fun v => by simp [levelCoord, max_eq_left ht]
  rw [this]
  exact (measurable_levelCoord hQ hγ).comp (measurable_const.prodMk measurable_id)

/-! ## The layer of one chart is swept by the graphs -/

/-- Every point `y` on or above the graph is the point of the level set `dist(y, Ωᶜ)` over its
coordinates. -/
theorem chartLevel_chartDist_eq (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hγ : LipschitzWith L γ) {w' : {k : Fin (n + 1) // k ≠ i} → ℝ} {s : ℝ} (hs : γ w' ≤ s) :
    chartLevel Q i γ (chartDist Q i γ (chartPoint Q i w' s)) w' = s := by
  have ht : 0 ≤ chartDist Q i γ (chartPoint Q i w' s) := Metric.infDist_nonneg
  refine le_antisymm ?_ ?_
  · by_contra hlt
    rw [not_le] at hlt
    rcases hs.lt_or_eq with hlt' | heq
    · have hg := chartDist_chartPoint_add_ge hQ hγ hlt'
        (τ := chartLevel Q i γ (chartDist Q i γ (chartPoint Q i w' s)) w' - s)
        (sub_nonneg.2 hlt.le)
      rw [add_sub_cancel, chartDist_chartPoint_chartLevel hQ hγ ht] at hg
      have : 0 < (chartLevel Q i γ (chartDist Q i γ (chartPoint Q i w' s)) w' - s) /
          chartSlope (n + 1) L := div_pos (sub_pos.2 hlt) chartSlope_pos
      linarith
    · have hnot : chartPoint Q i w' s ∉ chartRegion Q i γ := by
        rw [chartPoint_mem_chartRegion_iff hQ, ← heq]
        exact lt_irrefl _
      have h0 : chartDist Q i γ (chartPoint Q i w' s) = 0 :=
        Metric.infDist_zero_of_mem (show _ ∈ (chartRegion Q i γ)ᶜ from hnot)
      rw [h0, chartLevel_zero hQ hγ, heq] at hlt
      exact lt_irrefl _ hlt
  · by_contra hlt
    rw [not_le] at hlt
    have := (mem_chartLevelSet_iff hQ hγ ht (w' := w')).2 hlt
    exact lt_irrefl _ (show _ < chartDist Q i γ (chartPoint Q i w' s) from this)

theorem levelGraph_chartDist (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hγ : LipschitzWith L γ) {y : Vec (n + 1)}
    (hy : γ (coordsExcept i (Q *ᵥ y)) ≤ (Q *ᵥ y) i) :
    levelGraph Q i γ (chartDist Q i γ y) (levelProj Q i y) = y := by
  have hpt : chartPoint Q i (coordsExcept i (Q *ᵥ y)) ((Q *ᵥ y) i) = y :=
    chartPoint_coordsExcept hQ y
  have := chartLevel_chartDist_eq hQ hγ hy
  rw [hpt] at this
  unfold levelGraph levelProj
  rw [coordsFin_removeNth, this, hpt]

/-- A point of the graph over `v` lies on or above the graph of `γ` and at distance `t` of `Ωᶜ`. -/
theorem levelGraph_data (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hγ : LipschitzWith L γ) {t : ℝ} (ht : 0 ≤ t) (v : Fin n → ℝ) :
    γ (coordsExcept i (Q *ᵥ levelGraph Q i γ t v)) ≤ (Q *ᵥ levelGraph Q i γ t v) i ∧
      chartDist Q i γ (levelGraph Q i γ t v) = t := by
  refine ⟨?_, chartDist_chartPoint_chartLevel hQ hγ ht⟩
  rw [mulVec_levelGraph hQ, coordsExcept_insertNth, Fin.insertNth_apply_same]
  exact le_chartLevel hQ hγ ht

/-! ## Tonelli and the slices -/

/-- **Tonelli in the coordinates `(t, v)`.** -/
theorem setLIntegral_levelMap_preimage (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hγ : LipschitzWith L γ) {H : Set (Vec (n + 1))} (hH : MeasurableSet H) {r : ℝ}
    {F : Vec (n + 1) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u in levelSplit i ⁻¹' ((Prod.fst ⁻¹' Ico 0 r) ∩ (levelCoord Q i γ ⁻¹' H)),
        F (levelMap Q i γ u) =
      ∫⁻ t in Ico 0 r, ∫⁻ v in {v | levelGraph Q i γ t v ∈ H}, F (levelGraph Q i γ t v) := by
  have hmp : MeasurePreserving (levelSplit i) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hΘ := measurable_levelCoord hQ hγ
  have hQ' : MeasurableSet ((Prod.fst ⁻¹' Ico 0 r) ∩ (levelCoord Q i γ ⁻¹' H)) :=
    (measurable_fst measurableSet_Ico).inter (hΘ hH)
  have h1 := hmp.setLIntegral_comp_preimage_emb (levelSplit i).measurableEmbedding
    (fun p => F (levelCoord Q i γ p)) ((Prod.fst ⁻¹' Ico 0 r) ∩ (levelCoord Q i γ ⁻¹' H))
  simp only [levelCoord_levelSplit] at h1
  rw [h1, ← lintegral_indicator hQ', Measure.volume_eq_prod,
    lintegral_prod _ (Measurable.indicator (f := fun b => F (levelCoord Q i γ b))
      (hF.comp hΘ) hQ').aemeasurable,
    ← lintegral_indicator measurableSet_Ico]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ Ico 0 r
  · have hA : MeasurableSet {v | levelGraph Q i γ t v ∈ H} :=
      (measurable_levelGraph hQ hγ ht.1) hH
    rw [indicator_of_mem ht, ← lintegral_indicator hA]
    refine lintegral_congr fun v => ?_
    have hmem : (t, v) ∈ (Prod.fst ⁻¹' Ico 0 r) ∩ (levelCoord Q i γ ⁻¹' H) ↔
        levelGraph Q i γ t v ∈ H := by
      constructor
      · rintro ⟨-, h⟩
        simpa [levelCoord, max_eq_left ht.1] using h
      · intro h
        exact ⟨ht, by simpa [levelCoord, max_eq_left ht.1] using h⟩
    by_cases h : levelGraph Q i γ t v ∈ H
    · rw [indicator_of_mem (hmem.2 h), indicator_of_mem (show v ∈ {v | levelGraph Q i γ t v ∈ H}
        from h)]
      simp [levelCoord, max_eq_left ht.1]
    · rw [indicator_of_notMem (fun hh => h (hmem.1 hh)),
        indicator_of_notMem (show v ∉ {v | levelGraph Q i γ t v ∈ H} from h)]
  · rw [indicator_of_notMem ht]
    exact (lintegral_congr fun v => indicator_of_notMem (fun h => ht h.1) _).trans lintegral_zero

/-- **The slice at height `t`.** The integral over the coordinates is at most `(√d)^{d-1}` times
the integral over any set `S` containing the graph points over `A`, for `μH[d-1]`. -/
theorem lintegral_levelGraph_le (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (hγ : LipschitzWith L γ) {t : ℝ} (ht : 0 ≤ t) {H S : Set (Vec (n + 1))}
    (hH : MeasurableSet H) (hS : ∀ v, levelGraph Q i γ t v ∈ H → levelGraph Q i γ t v ∈ S)
    {F : Vec (n + 1) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v in {v | levelGraph Q i γ t v ∈ H}, F (levelGraph Q i γ t v) ≤
      (projConst n : ℝ≥0∞) ^ (n : ℝ) * ∫⁻ z in S, F z ∂(μH[(n : ℝ)]) := by
  have hvolW : (μH[(n : ℝ)] : Measure (Fin n → ℝ)) = volume := by
    have := hausdorffMeasure_pi_real (ι := Fin n)
    rwa [Fintype.card_fin] at this
  have hΦ := measurable_levelGraph hQ hγ ht (Q := Q) (i := i) (γ := γ)
  have hπ : Measurable (levelProj Q i) := (lipschitzWith_levelProj hQ).continuous.measurable
  have hA : MeasurableSet {v | levelGraph Q i γ t v ∈ H} := hΦ hH
  set T : Set (Vec (n + 1)) :=
    {z | levelProj Q i z ∈ {v | levelGraph Q i γ t v ∈ H} ∧ levelGraph Q i γ t (levelProj Q i z) = z}
    with hTdef
  have hT : MeasurableSet T :=
    (hπ hA).inter (measurableSet_eq_fun (hΦ.comp hπ) measurable_id)
  have hTS : T ⊆ S := fun z hz => by
    have := hS _ hz.1
    rwa [hz.2] at this
  have hAT : {v | levelGraph Q i γ t v ∈ H} ⊆ levelProj Q i '' T := fun v hv =>
    ⟨levelGraph Q i γ t v, ⟨by rw [levelProj_levelGraph hQ]; exact hv,
      by rw [levelProj_levelGraph hQ]⟩, levelProj_levelGraph hQ t v⟩
  have key := lintegral_le_mul_lintegral_comp_of_lipschitz (lipschitzWith_levelProj hQ)
    (Nat.cast_nonneg n) hAT (G := fun v => F (levelGraph Q i γ t v)) (hF.comp hΦ)
  rw [← hvolW]
  have h2 : ∫⁻ z in T, F (levelGraph Q i γ t (levelProj Q i z)) ∂(μH[(n : ℝ)]) ≤
      ∫⁻ z in S, F z ∂(μH[(n : ℝ)]) :=
    calc ∫⁻ z in T, F (levelGraph Q i γ t (levelProj Q i z)) ∂(μH[(n : ℝ)])
        = ∫⁻ z in T, F z ∂(μH[(n : ℝ)]) :=
          setLIntegral_congr_fun hT (fun z hz => by rw [hz.2])
      _ ≤ _ := lintegral_mono_set hTS
  exact key.trans (by gcongr)

/-! ## The coarea inequality for one chart -/

/-- **The coarea inequality for one chart.** If on `H` the function `φ` is the distance to `Ωᶜ`
on the layer part, the integral over the layer part of the chart is at most
`K(d, L) ∫_0^r ∫_{{φ = t}} F dμH[d-1] dt`; the integral in `t` is the lower integral. -/
theorem coarea_piece (hQ : Q ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (hγ : LipschitzWith L γ)
    {H : Set (Vec (n + 1))} (hH : MeasurableSet H) {φ : Vec (n + 1) → ℝ} {r : ℝ}
    (hloc : ∀ y ∈ H, γ (coordsExcept i (Q *ᵥ y)) ≤ (Q *ᵥ y) i → chartDist Q i γ y < r →
      φ y = chartDist Q i γ y)
    {F : Vec (n + 1) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y in chartLayerPiece Q i γ H r, F y ≤
      (coareaConst n L : ℝ≥0∞) *
        ∫⁻ t in Ioo 0 r, ∫⁻ z in {z | φ z = t}, F z ∂(μH[((n + 1 : ℕ) : ℝ) - 1]) := by
  have hn : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
  rw [hn]
  have hvolV : (μH[((n + 1 : ℕ) : ℝ)] : Measure (Vec (n + 1))) = volume := by
    have := hausdorffMeasure_pi_real (ι := Fin (n + 1))
    rwa [Fintype.card_fin] at this
  have hE : chartLayerPiece Q i γ H r ⊆ levelMap Q i γ ''
      (levelSplit i ⁻¹' ((Prod.fst ⁻¹' Ico 0 r) ∩ (levelCoord Q i γ ⁻¹' H))) := by
    rintro y ⟨hyH, hyγ, hyD⟩
    have hD0 : 0 ≤ chartDist Q i γ y := Metric.infDist_nonneg
    have hcy : levelCoord Q i γ (chartDist Q i γ y, levelProj Q i y) = y := by
      simp only [levelCoord, max_eq_left hD0]
      exact levelGraph_chartDist hQ hγ hyγ
    refine ⟨(levelSplit i).symm (chartDist Q i γ y, levelProj Q i y), ?_, ?_⟩
    · rw [mem_preimage, (levelSplit i).apply_symm_apply]
      exact ⟨⟨hD0, hyD⟩, show levelCoord Q i γ _ ∈ H by rw [hcy]; exact hyH⟩
    · rw [levelMap_levelSplit_symm, hcy]
  have hA := lintegral_le_mul_lintegral_comp_of_lipschitz (lipschitzWith_levelMap hQ hγ)
    (s := ((n + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _) hE hF
  rw [hvolV, setLIntegral_levelMap_preimage hQ hγ hH hF] at hA
  refine hA.trans ?_
  have hslice : ∀ t ∈ Ioo 0 r,
      ∫⁻ v in {v | levelGraph Q i γ t v ∈ H}, F (levelGraph Q i γ t v) ≤
        (projConst n : ℝ≥0∞) ^ (n : ℝ) * ∫⁻ z in {z | φ z = t}, F z ∂(μH[(n : ℝ)]) :=
    fun t ht => lintegral_levelGraph_le hQ hγ ht.1.le hH (fun v hv => by
      obtain ⟨h1, h2⟩ := levelGraph_data hQ hγ ht.1.le v
      show φ _ = t
      rw [hloc _ hv h1 (by rw [h2]; exact ht.2), h2]) hF
  have hfin : (projConst n : ℝ≥0∞) ^ (n : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (Nat.cast_nonneg _) ENNReal.coe_ne_top
  have hc : (coareaConst n L : ℝ≥0∞) =
      (levelMapConst n L : ℝ≥0∞) ^ ((n + 1 : ℕ) : ℝ) * (projConst n : ℝ≥0∞) ^ (n : ℝ) := by
    rw [coareaConst, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_pow, ENNReal.rpow_natCast,
      ENNReal.rpow_natCast]
  rw [setLIntegral_congr (show (Ico 0 r : Set ℝ) =ᵐ[volume] Ioo 0 r from Ioo_ae_eq_Ico.symm),
    hc, mul_assoc, ← lintegral_const_mul' ((projConst n : ℝ≥0∞) ^ (n : ℝ)) _ hfin]
  exact mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioo hslice)

end Graph

/-! ## The charts of the domain -/

section Cover

variable {d : ℕ}

theorem exists_pos_le_div_eight {J : ℕ} {ρ : Fin J → ℝ} (hρ : ∀ j, 0 < ρ j) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ j, t₀ ≤ ρ j / 8 := by
  rcases isEmpty_or_nonempty (Fin J) with hJ | hJ
  · exact ⟨1, one_pos, fun j => hJ.elim j⟩
  · exact ⟨Finset.univ.inf' Finset.univ_nonempty fun j => ρ j / 8,
      (Finset.lt_inf'_iff _).2 fun j _ => by linarith [hρ j],
      fun j => Finset.inf'_le _ (Finset.mem_univ j)⟩

/-- A point of the closure of `U` in a chart ball lies on or above the graph. -/
theorem le_of_mem_closure_of_mem_ball {U : Set (Vec d)} {Q : Matrix (Fin d) (Fin d) ℝ}
    {i : Fin d} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} {x₀ y : Vec d} {ρ : ℝ}
    (hγ : Continuous γ) (h : U ∩ Metric.ball x₀ ρ = chartRegion Q i γ ∩ Metric.ball x₀ ρ)
    (hb : y ∈ Metric.ball x₀ ρ) (hy : y ∈ closure U) :
    γ (coordsExcept i (Q *ᵥ y)) ≤ (Q *ᵥ y) i := by
  have h1 : y ∈ closure (U ∩ Metric.ball x₀ ρ) := by
    have := Metric.isOpen_ball.inter_closure (t := U) ⟨hb, hy⟩
    rwa [inter_comm] at this
  have hQc : Continuous fun y : Vec d => Q *ᵥ y := continuous_const.matrix_mulVec continuous_id
  have hclosed : IsClosed {w : Vec d | γ (coordsExcept i (Q *ᵥ w)) ≤ (Q *ᵥ w) i} :=
    isClosed_le (hγ.comp ((continuous_coordsExcept i).comp hQc)) ((continuous_apply i).comp hQc)
  refine closure_minimal ?_ hclosed h1
  intro w hw
  rw [h] at hw
  exact (show γ (coordsExcept i (Q *ᵥ w)) < (Q *ᵥ w) i from hw.1).le

theorem infDist_compl_eq_chartDist_of_lt {R : Set (Vec d)} {Q : Matrix (Fin d) (Fin d) ℝ}
    {i : Fin d} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} {x₀ y : Vec d} {ρ : ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hRne : Rᶜ.Nonempty)
    (h : R ∩ Metric.ball x₀ ρ = chartRegion Q i γ ∩ Metric.ball x₀ ρ)
    (hy : y ∈ Metric.ball x₀ (ρ / 4)) (hD : chartDist Q i γ y < ρ / 4) :
    Metric.infDist y Rᶜ = chartDist Q i γ y := by
  refine le_antisymm ?_ ?_
  · by_contra hcon
    rw [not_le] at hcon
    exact lt_irrefl _ ((lt_infDist_compl_iff_lt_chartDist hQ hRne h hy hD).1 hcon)
  · by_contra hcon
    rw [not_le] at hcon
    exact lt_irrefl _ ((lt_infDist_compl_iff_lt_chartDist hQ hRne h hy (hcon.trans hD)).2 hcon)

/-- On the core of a chart ball, `dist(y, ∂U) = dist(y, Ωᶜ)` for the points on or above the graph
at distance `< ρ/4` of `Ωᶜ`, when `R = U` (inside) or `R = (Ū)ᶜ` (outside, reflected chart). -/
theorem infDist_frontier_eq_chartDist {U R : Set (Vec d)} {Q : Matrix (Fin d) (Fin d) ℝ}
    {i : Fin d} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ} {x₀ y : Vec d} {ρ : ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hRne : Rᶜ.Nonempty)
    (h : R ∩ Metric.ball x₀ ρ = chartRegion Q i γ ∩ Metric.ball x₀ ρ)
    (hR : ∀ z ∈ R, Metric.infDist z (frontier U) = Metric.infDist z Rᶜ)
    (hbd : ∀ z ∈ Metric.ball x₀ ρ, z ∉ R → γ (coordsExcept i (Q *ᵥ z)) ≤ (Q *ᵥ z) i →
      z ∈ frontier U)
    (hρ : 0 < ρ) (hy : y ∈ Metric.ball x₀ (ρ / 4))
    (hyγ : γ (coordsExcept i (Q *ᵥ y)) ≤ (Q *ᵥ y) i) (hD : chartDist Q i γ y < ρ / 4) :
    Metric.infDist y (frontier U) = chartDist Q i γ y := by
  by_cases hyR : y ∈ R
  · rw [hR y hyR]
    exact infDist_compl_eq_chartDist_of_lt hQ hRne h hy hD
  · have hyb : y ∈ Metric.ball x₀ ρ := Metric.ball_subset_ball (by linarith) hy
    have hf := hbd y hyb hyR hyγ
    have hyΩ : y ∉ chartRegion Q i γ := fun hΩ => hyR (by
      have : y ∈ chartRegion Q i γ ∩ Metric.ball x₀ ρ := ⟨hΩ, hyb⟩
      rw [← h] at this
      exact this.1)
    rw [Metric.infDist_zero_of_mem hf, chartDist,
      Metric.infDist_zero_of_mem (show y ∈ (chartRegion Q i γ)ᶜ from hyΩ)]

theorem coordsExcept_reflectCoord_mul_mulVec (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (w : Vec d) : coordsExcept i ((reflectCoord i * Q) *ᵥ w) = coordsExcept i (Q *ᵥ w) := by
  rw [← Matrix.mulVec_mulVec]
  ext j
  simp [coordsExcept, reflectCoord_mulVec_apply, j.2]

theorem reflectCoord_mul_mulVec_apply_self (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (w : Vec d) : ((reflectCoord i * Q) *ᵥ w) i = -(Q *ᵥ w) i := by
  rw [← Matrix.mulVec_mulVec, reflectCoord_mulVec_apply]
  simp

/-- **The coarea inequality** (the statement `coarea_inequality_statement`): for a bounded
Lipschitz domain `U` there are `t₀, C > 0` with
`∫_{∂U + B_r} F ≤ C ∫_0^r ∫_{{dist(·, ∂U) = t}} F dμH[d-1] dt` for `r ≤ t₀` and measurable
`F ≥ 0`. The integral in `t` is the lower integral of the map `t ↦ ∫_{dist = t} F dμH[d-1]`, and
no measurability of this map is used: each chart gives a bound by the (measurable) Tonelli
integral, and `lintegral_mono` holds for the lower integral. -/
theorem coarea_inequality : coarea_inequality_statement := by
  intro d U hU hUb
  by_cases hF : (frontier U).Nonempty
  swap
  · refine ⟨1, 1, one_pos, one_pos, fun r _ _ F _ => ?_⟩
    rw [not_nonempty_iff_eq_empty.1 hF, Metric.thickening_empty, Measure.restrict_empty,
      lintegral_zero_measure]
    exact zero_le
  obtain ⟨x₀, hx₀⟩ := id hF
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := by
    obtain ⟨N, -, -, Q, -, i, -⟩ := hU.2.2 x₀ hx₀
    exact ⟨d - 1, by have := i.pos; omega⟩
  obtain ⟨J, L, x, ρ, Q, i, γ, hρ, hQ, hγ, hch, hcov⟩ := exists_lipschitzChartBalls hU hUb
  obtain ⟨t₀, ht₀, ht₀ρ⟩ := exists_pos_le_div_eight hρ
  have hUo : IsOpen U := hU.1
  have hUc : Uᶜ.Nonempty := ⟨x₀, by rw [hUo.frontier_eq] at hx₀; exact hx₀.2⟩
  have hUne : U.Nonempty := closure_nonempty_iff.1 ⟨x₀, frontier_subset_closure hx₀⟩
  have hRne : ((closure U)ᶜ)ᶜ.Nonempty := by
    rw [compl_compl]
    exact ⟨x₀, frontier_subset_closure hx₀⟩
  have hin_ch : ∀ j, U ∩ Metric.ball (x j) (ρ j) =
      chartRegion (Q j) (i j) (γ j) ∩ Metric.ball (x j) (ρ j) := fun j => by
    rw [hch j]
    ext y
    exact and_comm
  have hQ' : ∀ j, reflectCoord (i j) * Q j ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ := fun j =>
    reflectCoord_mul_mem_orthogonalGroup (hQ j)
  have hγ' : ∀ j, LipschitzWith L (fun w' => -γ j w') := fun j =>
    LipschitzWith.of_dist_le_mul fun a b => by
      simpa [dist_neg_neg] using (hγ j).dist_le_mul a b
  have hout_ch : ∀ j, (closure U)ᶜ ∩ Metric.ball (x j) (ρ j) =
      chartRegion (reflectCoord (i j) * Q j) (i j) (fun w' => -γ j w') ∩
        Metric.ball (x j) (ρ j) := fun j =>
    compl_closure_inter_ball_eq (hQ j) (hγ j).continuous (hin_ch j)
  refine ⟨t₀, (((J + J : ℕ) : ℝ≥0) * coareaConst n L : ℝ≥0) + 1, ht₀, by positivity,
    fun r hr hrt F hF' => ?_⟩
  have hrρ : ∀ j, r ≤ ρ j / 8 := fun j => hrt.trans (ht₀ρ j)
  have hinner : ∀ j, ∫⁻ y in chartLayerPiece (Q j) (i j) (γ j) (Metric.ball (x j) (ρ j / 4)) r,
      F y ≤ (coareaConst n L : ℝ≥0∞) *
        ∫⁻ t in Ioo 0 r, ∫⁻ z in boundaryDistLevelSet U t, F z
          ∂(μH[((n + 1 : ℕ) : ℝ) - 1]) := fun j =>
    coarea_piece (hQ j) (hγ j) Metric.isOpen_ball.measurableSet (φ := fun y =>
      Metric.infDist y (frontier U)) (fun y hy hyγ hD =>
      infDist_frontier_eq_chartDist (hQ j) hUc (hin_ch j)
        (fun z hz => infDist_frontier_eq_of_mem hUo hUc hz)
        (fun z hz hzU hzγ => by
          rw [hUo.frontier_eq]
          exact ⟨mem_closure_of_le_of_mem_ball (hQ j) (hin_ch j) hz hzγ, hzU⟩)
        (hρ j) hy hyγ (by linarith [hrρ j, hρ j])) hF'
  have houter : ∀ j, ∫⁻ y in chartLayerPiece (reflectCoord (i j) * Q j) (i j)
      (fun w' => -γ j w') (Metric.ball (x j) (ρ j / 4)) r, F y ≤ (coareaConst n L : ℝ≥0∞) *
        ∫⁻ t in Ioo 0 r, ∫⁻ z in boundaryDistLevelSet U t, F z
          ∂(μH[((n + 1 : ℕ) : ℝ) - 1]) := fun j =>
    coarea_piece (hQ' j) (hγ' j) Metric.isOpen_ball.measurableSet (φ := fun y =>
      Metric.infDist y (frontier U)) (fun y hy hyγ hD =>
      infDist_frontier_eq_chartDist (hQ' j) hRne (hout_ch j)
        (fun z hz => by
          rw [compl_compl]
          exact infDist_frontier_eq_of_notMem_closure hF hz)
        (fun z hz hzR hzγ => by
          have hzc : z ∈ closure U := not_not.1 hzR
          rw [hUo.frontier_eq]
          refine ⟨hzc, fun hzU => ?_⟩
          have h1 : γ j (coordsExcept (i j) (Q j *ᵥ z)) < (Q j *ᵥ z) (i j) :=
            ((Set.ext_iff.1 (hin_ch j) z).1 ⟨hzU, hz⟩).1
          have h2 : -γ j (coordsExcept (i j) ((reflectCoord (i j) * Q j) *ᵥ z)) ≤
              ((reflectCoord (i j) * Q j) *ᵥ z) (i j) := hzγ
          rw [coordsExcept_reflectCoord_mul_mulVec, reflectCoord_mul_mulVec_apply_self] at h2
          linarith)
        (hρ j) hy hyγ (by linarith [hrρ j, hρ j])) hF'
  have hcover : Metric.thickening r (frontier U) ⊆
      (⋃ j, chartLayerPiece (Q j) (i j) (γ j) (Metric.ball (x j) (ρ j / 4)) r) ∪
      (⋃ j, chartLayerPiece (reflectCoord (i j) * Q j) (i j) (fun w' => -γ j w')
        (Metric.ball (x j) (ρ j / 4)) r) := by
    intro y hy
    obtain ⟨w, hw, hyw⟩ := Metric.mem_thickening_iff.1 hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hw)
    have hyb : y ∈ Metric.ball (x j) (ρ j / 4) := by
      rw [Metric.mem_ball] at hj ⊢
      have := dist_triangle y w (x j)
      linarith [hrρ j]
    have hyd : Metric.infDist y (frontier U) < r :=
      lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hw) hyw
    have hyb' : y ∈ Metric.ball (x j) (ρ j) :=
      Metric.ball_subset_ball (by linarith [hρ j]) hyb
    by_cases hyc : y ∈ closure U
    · refine Or.inl (mem_iUnion.2 ⟨j, hyb, le_of_mem_closure_of_mem_ball (hγ j).continuous
        (hin_ch j) hyb' hyc, ?_⟩)
      by_cases hyU : y ∈ U
      · rw [infDist_frontier_eq_of_mem hUo hUc hyU] at hyd
        rw [← infDist_compl_eq_chartDist (hQ j) hUc (hin_ch j) hyb
          (by linarith [hrρ j, hρ j])]
        exact hyd
      · have hyΩ : y ∉ chartRegion (Q j) (i j) (γ j) := fun hΩ =>
          hyU ((Set.ext_iff.1 (hin_ch j) y).2 ⟨hΩ, hyb'⟩).1
        rw [chartDist, Metric.infDist_zero_of_mem
          (show y ∈ (chartRegion (Q j) (i j) (γ j))ᶜ from hyΩ)]
        exact hr
    · refine Or.inr (mem_iUnion.2 ⟨j, hyb, ?_, ?_⟩)
      · have : y ∈ chartRegion (reflectCoord (i j) * Q j) (i j) (fun w' => -γ j w') :=
          ((Set.ext_iff.1 (hout_ch j) y).1 ⟨hyc, hyb'⟩).1
        exact le_of_lt this
      · have hd1 : Metric.infDist y (closure U) ≤ Metric.infDist y (frontier U) :=
          Metric.infDist_le_infDist_of_subset frontier_subset_closure hF
        rw [← infDist_closure_eq_chartDist_reflect (hQ j) (hγ j).continuous hUne (hin_ch j) hyb
          (by linarith [hrρ j, hρ j])]
        exact lt_of_le_of_lt hd1 hyd
  set I := ∫⁻ t in Ioo 0 r, ∫⁻ z in boundaryDistLevelSet U t, F z
    ∂(μH[((n + 1 : ℕ) : ℝ) - 1]) with hI
  have hsum : ∀ P : Fin J → Set (Vec (n + 1)), (∀ j, ∫⁻ y in P j, F y ≤ (coareaConst n L : ℝ≥0∞) * I) →
      ∫⁻ y in ⋃ j, P j, F y ≤ (J : ℝ≥0∞) * ((coareaConst n L : ℝ≥0∞) * I) := fun P hP => by
    refine (lintegral_iUnion_le _ _).trans ?_
    rw [tsum_fintype]
    refine (Finset.sum_le_sum fun j _ => hP j).trans ?_
    simp
  calc ∫⁻ y in Metric.thickening r (frontier U), F y
      ≤ ∫⁻ y in (⋃ j, chartLayerPiece (Q j) (i j) (γ j) (Metric.ball (x j) (ρ j / 4)) r) ∪
          (⋃ j, chartLayerPiece (reflectCoord (i j) * Q j) (i j) (fun w' => -γ j w')
            (Metric.ball (x j) (ρ j / 4)) r), F y := lintegral_mono_set hcover
    _ ≤ (J : ℝ≥0∞) * ((coareaConst n L : ℝ≥0∞) * I) + (J : ℝ≥0∞) * ((coareaConst n L : ℝ≥0∞) * I) :=
        (lintegral_union_le _ _ _).trans (add_le_add (hsum _ hinner) (hsum _ houter))
    _ = ((((J + J : ℕ) : ℝ≥0) * coareaConst n L : ℝ≥0) : ℝ≥0∞) * I := by
        push_cast
        ring
    _ ≤ ENNReal.ofReal ((((J + J : ℕ) : ℝ≥0) * coareaConst n L : ℝ≥0) + 1 : ℝ) * I := by
        refine mul_le_mul' ?_ le_rfl
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)

end Cover

end QSH
