import QuantitativeStochasticHomogenization.AppB.LipschitzChartCover
import QuantitativeStochasticHomogenization.AppB.LipschitzParallelSets
import QuantitativeStochasticHomogenization.Ch06.Sec03.LayerGeometry

/-!
# The parallel sets of a bounded Lipschitz domain have chart data

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, proof of Lemma 6.14 (Step 1). This file assembles the one-chart results of
`AppB/LipschitzParallelSets.lean` over the finite cover of `∂U` of `AppB/LipschitzChartCover.lean`
(`exists_lipschitzChartBalls`: balls `B_{ρ_j}(x_j)`, one constant `L`, the balls `B_{ρ_j/8}(x_j)`
covering `∂U`).

For `0 < t ≤ t₀ = min_j ρ_j / 8` the inner parallel set `{x ∈ U : dist(x, ∂U) > t}` and the outer
parallel set `{x ∉ Ū : dist(x, ∂U) > t}` have chart data on the balls `B_{ρ_j/4}(x_j)` with the same
`J` and `L` (`levelSet_isLipschitzChartCover`): there they are the regions above the graphs
`chartLevel Q_j i_j γ_j t` (inside) and `chartLevel (Q_j') i_j (-γ_j) t` (outside, the reflected
chart), which are `L`-Lipschitz; and the level set `{dist(·, ∂U) = t}` is the union of their
frontiers (the points at distance `t` of `∂U` lie in the balls, and the frontier of a parallel set
in a chart is the level set of the chart distance, `frontier_lt_chartDist`).

* `lt_infDist_iff_of_forall_lt`: the distances to two sets that agree on a ball of radius `r` around
  `y` have the same superlevel sets below `r`;
* `lt_infDist_compl_iff_lt_chartDist`, `mem_frontier_lt_infDist_compl`,
  `isLipschitzChartCover_infDist_compl`: the sets `{t < dist(·, Rᶜ)}` for `R` agreeing with the
  region above a graph on a ball (the core ball of radius `ρ/4`, `t < ρ/4`);
* `innerDistSuperlevelSet_eq`, `outerDistSuperlevelSet_eq`: the parallel sets are
  `{t < dist(·, Uᶜ)}` and `{t < dist(·, Ū)}` (distance to `∂U` equals the distance to `Uᶜ` inside,
  `infDist_frontier_eq_of_mem`, and to `Ū` outside, `infDist_frontier_eq_of_notMem_closure`).
-/

open Set
open scoped NNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Distances to sets that agree near a point -/

theorem min_infDist_le_infDist {A B : Set (Vec d)} {y : Vec d} {r : ℝ} (hB : B.Nonempty)
    (hBA : ∀ u ∈ B, dist y u < r → u ∈ A) :
    min (Metric.infDist y A) r ≤ Metric.infDist y B := by
  refine (Metric.le_infDist hB).2 fun u hu => ?_
  by_cases h : dist y u < r
  · exact (min_le_left _ _).trans (Metric.infDist_le_dist_of_mem (hBA u hu h))
  · exact (min_le_right _ _).trans (not_lt.1 h)

/-- If two nonempty sets agree on the ball of radius `r` around `y`, their distances to `y` have the
same superlevel sets `{t < ·}` for `t < r`. -/
theorem lt_infDist_iff_of_forall_lt {A B : Set (Vec d)} {y : Vec d} {r t : ℝ} (hA : A.Nonempty)
    (hB : B.Nonempty) (hiff : ∀ u, dist y u < r → (u ∈ A ↔ u ∈ B)) (ht : t < r) :
    t < Metric.infDist y A ↔ t < Metric.infDist y B := by
  constructor
  · intro h
    exact lt_of_lt_of_le (lt_min h ht) (min_infDist_le_infDist hB fun u hu hl => (hiff u hl).2 hu)
  · intro h
    exact lt_of_lt_of_le (lt_min h ht) (min_infDist_le_infDist hA fun u hu hl => (hiff u hl).1 hu)

theorem infDist_eq_of_mem_frontier_lt_infDist (S : Set (Vec d)) {t : ℝ} {y : Vec d}
    (hy : y ∈ frontier {z | t < Metric.infDist z S}) : Metric.infDist y S = t := by
  have hopen : IsOpen {z | t < Metric.infDist z S} :=
    isOpen_lt continuous_const (Metric.continuous_infDist_pt S)
  rw [hopen.frontier_eq] at hy
  have hle : t ≤ Metric.infDist y S :=
    closure_minimal (fun z hz => le_of_lt hz)
      (isClosed_le continuous_const (Metric.continuous_infDist_pt S)) hy.1
  exact le_antisymm (not_lt.1 hy.2) hle

/-! ## One chart -/

section Chart

variable {Q : Matrix (Fin d) (Fin d) ℝ} {i : Fin d} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
  {L : ℝ≥0} {R : Set (Vec d)} {x₀ y : Vec d} {ρ t : ℝ}

/-- In the core `B_{ρ/4}(x₀)`, for `t < ρ/4`, `t < dist(y, Rᶜ)` iff `t < D y`, when `R` agrees with the
region above the graph on `B_ρ(x₀)`. -/
theorem lt_infDist_compl_iff_lt_chartDist (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hRne : Rᶜ.Nonempty)
    (h : R ∩ Metric.ball x₀ ρ = chartRegion Q i γ ∩ Metric.ball x₀ ρ)
    (hy : y ∈ Metric.ball x₀ (ρ / 4)) (ht : t < ρ / 4) :
    t < Metric.infDist y Rᶜ ↔ t < chartDist Q i γ y := by
  refine lt_infDist_iff_of_forall_lt hRne (nonempty_compl_chartRegion hQ) (fun u hu => ?_) ht
  have hub : u ∈ Metric.ball x₀ ρ := by
    rw [Metric.mem_ball] at hy ⊢
    have := dist_triangle u y x₀
    rw [dist_comm u y] at this
    linarith [dist_nonneg (x := y) (y := x₀)]
  have h' := Set.ext_iff.1 h u
  simp only [mem_inter_iff, hub, and_true] at h'
  simp only [mem_compl_iff]
  tauto

/-- A point of the core at distance exactly `t` of `Rᶜ` is in the frontier of `{t < dist(·, Rᶜ)}`. -/
theorem mem_frontier_lt_infDist_compl (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hγ : LipschitzWith L γ) (hRne : Rᶜ.Nonempty)
    (h : R ∩ Metric.ball x₀ ρ = chartRegion Q i γ ∩ Metric.ball x₀ ρ)
    (hy : y ∈ Metric.ball x₀ (ρ / 4)) (ht : 0 < t) (htρ : t < ρ / 4)
    (hyt : Metric.infDist y Rᶜ = t) : y ∈ frontier {z | t < Metric.infDist z Rᶜ} := by
  have hD : chartDist Q i γ y = t := by
    rw [← infDist_compl_eq_chartDist hQ hRne h hy (by rw [hyt]; exact htρ)]
    exact hyt
  have h1 : {z | t < Metric.infDist z Rᶜ} ∩ Metric.ball x₀ (ρ / 4) =
      {w | t < chartDist Q i γ w} ∩ Metric.ball x₀ (ρ / 4) := by
    ext z
    constructor
    · rintro ⟨hz, hzb⟩
      exact ⟨(lt_infDist_compl_iff_lt_chartDist hQ hRne h hzb htρ).1 hz, hzb⟩
    · rintro ⟨hz, hzb⟩
      exact ⟨(lt_infDist_compl_iff_lt_chartDist hQ hRne h hzb htρ).2 hz, hzb⟩
  have hopen : IsOpen (Metric.ball x₀ (ρ / 4)) := Metric.isOpen_ball
  have e1 := frontier_inter_open_inter (s := {w | t < chartDist Q i γ w}) hopen
  have e2 := frontier_inter_open_inter (s := {z | t < Metric.infDist z Rᶜ}) hopen
  have hf : y ∈ frontier {w | t < chartDist Q i γ w} ∩ Metric.ball x₀ (ρ / 4) :=
    ⟨by rw [frontier_lt_chartDist hQ hγ ht]; exact hD, hy⟩
  rw [← e1, ← h1, e2] at hf
  exact hf.1

end Chart

/-! ## The cover -/

/-- **Chart data of `{t < dist(·, Rᶜ)}`.** If `R` agrees with the region above the graph of `γ j` on
each ball `B_{ρ_j}(x_j)`, `0 ≤ t < ρ_j / 4`, and the points at distance `t` from `Rᶜ` lie in the balls
`B_{ρ_j/4}(x_j)`, then `{t < dist(·, Rᶜ)}` has chart data with the same `J` and `L`. -/
theorem isLipschitzChartCover_infDist_compl {R : Set (Vec d)} {J : ℕ} {L : ℝ≥0}
    {x : Fin J → Vec d} {ρ : Fin J → ℝ} {Q : Fin J → Matrix (Fin d) (Fin d) ℝ} {i : Fin J → Fin d}
    {γ : (j : Fin J) → ({k : Fin d // k ≠ i j} → ℝ) → ℝ} (hRne : Rᶜ.Nonempty)
    (hQ : ∀ j, Q j ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hγ : ∀ j, LipschitzWith L (γ j))
    (h : ∀ j, R ∩ Metric.ball (x j) (ρ j) =
      chartRegion (Q j) (i j) (γ j) ∩ Metric.ball (x j) (ρ j))
    {t : ℝ} (ht : 0 ≤ t) (htρ : ∀ j, t < ρ j / 4)
    (hcov : ∀ y, Metric.infDist y Rᶜ = t → ∃ j, y ∈ Metric.ball (x j) (ρ j / 4)) :
    IsLipschitzChartCover J L {y | t < Metric.infDist y Rᶜ} := by
  have hopen : IsOpen {y | t < Metric.infDist y Rᶜ} :=
    isOpen_lt continuous_const (Metric.continuous_infDist_pt _)
  refine ⟨hopen, fun j => Metric.ball (x j) (ρ j / 4), Q, i,
    fun j => chartLevel (Q j) (i j) (γ j) t, fun j => Metric.isOpen_ball, hQ,
    fun j => lipschitzWith_chartLevel (hQ j) (hγ j) ht, ?_, ?_⟩
  · intro j
    ext y
    constructor
    · rintro ⟨hy, hyb⟩
      refine ⟨hyb, ?_⟩
      rw [← lt_chartDist_iff (hQ j) (hγ j) ht]
      exact (lt_infDist_compl_iff_lt_chartDist (hQ j) hRne (h j) hyb (htρ j)).1 hy
    · rintro ⟨hyb, hy⟩
      refine ⟨?_, hyb⟩
      rw [← lt_chartDist_iff (hQ j) (hγ j) ht] at hy
      exact (lt_infDist_compl_iff_lt_chartDist (hQ j) hRne (h j) hyb (htρ j)).2 hy
  · intro y hy
    obtain ⟨j, hj⟩ := hcov y (infDist_eq_of_mem_frontier_lt_infDist _ hy)
    exact mem_iUnion.2 ⟨j, hj⟩

/-! ## The distance to `∂U` -/

section Domain

variable {U : Set (Vec d)} {t : ℝ} {y : Vec d}

/-- `dist(y, ∂U) = dist(y, Ū)` for `y ∉ Ū`. -/
theorem infDist_frontier_eq_of_notMem_closure (hF : (frontier U).Nonempty) (hy : y ∉ closure U) :
    Metric.infDist y (frontier U) = Metric.infDist y (closure U) := by
  have hcne : (closure U).Nonempty := hF.mono frontier_subset_closure
  refine le_antisymm ?_ (Metric.infDist_le_infDist_of_subset frontier_subset_closure hF)
  obtain ⟨z, hz, hyz⟩ := isClosed_closure.exists_infDist_eq_dist hcne y
  obtain ⟨w, hw, hyw⟩ := exists_frontier_dist_le isClosed_closure.isOpen_compl
    (show y ∈ (closure U)ᶜ from hy) (show z ∉ (closure U)ᶜ from fun h => h hz)
  rw [frontier_compl] at hw
  rw [hyz]
  exact (Metric.infDist_le_dist_of_mem (frontier_closure_subset hw)).trans hyw

/-- The inner parallel set is `{t < dist(·, Uᶜ)}` for `t ≥ 0`. -/
theorem innerDistSuperlevelSet_eq (hUo : IsOpen U) (hne : Uᶜ.Nonempty) (ht : 0 ≤ t) :
    innerDistSuperlevelSet U t = {y | t < Metric.infDist y Uᶜ} := by
  ext y
  constructor
  · rintro ⟨hyU, hy⟩
    show t < _
    rwa [← infDist_frontier_eq_of_mem hUo hne hyU]
  · intro hy
    have hy' : t < Metric.infDist y Uᶜ := hy
    have hyU : y ∈ U := by
      by_contra hn
      have := Metric.infDist_zero_of_mem (show y ∈ Uᶜ from hn)
      linarith
    exact ⟨hyU, by rw [infDist_frontier_eq_of_mem hUo hne hyU]; exact hy'⟩

/-- The outer parallel set is `{t < dist(·, Ū)}` for `t ≥ 0`. -/
theorem outerDistSuperlevelSet_eq (hF : (frontier U).Nonempty) (ht : 0 ≤ t) :
    outerDistSuperlevelSet U t = {y | t < Metric.infDist y (closure U)} := by
  ext y
  constructor
  · rintro ⟨hy, h⟩
    show t < _
    rwa [← infDist_frontier_eq_of_notMem_closure hF hy]
  · intro h
    have h' : t < Metric.infDist y (closure U) := h
    have hy : y ∉ closure U := fun hc => by
      have := Metric.infDist_zero_of_mem hc
      linarith
    exact ⟨hy, by rw [infDist_frontier_eq_of_notMem_closure hF hy]; exact h'⟩

/-- `dist(y, Uᶜ) = t > 0` implies `dist(y, ∂U) = t`. -/
theorem infDist_frontier_eq_of_infDist_compl_eq (hUo : IsOpen U) (hne : Uᶜ.Nonempty) (ht : 0 < t)
    (h : Metric.infDist y Uᶜ = t) : Metric.infDist y (frontier U) = t := by
  have hyU : y ∈ U := by
    by_contra hn
    have := Metric.infDist_zero_of_mem (show y ∈ Uᶜ from hn)
    linarith
  rw [infDist_frontier_eq_of_mem hUo hne hyU]
  exact h

/-- `dist(y, Ū) = t > 0` implies `dist(y, ∂U) = t`. -/
theorem infDist_frontier_eq_of_infDist_closure_eq (hF : (frontier U).Nonempty) (ht : 0 < t)
    (h : Metric.infDist y (closure U) = t) : Metric.infDist y (frontier U) = t := by
  have hy : y ∉ closure U := fun hc => by
    have := Metric.infDist_zero_of_mem hc
    linarith
  rw [infDist_frontier_eq_of_notMem_closure hF hy]
  exact h

end Domain

theorem isLipschitzChartCover_empty {L : ℝ≥0} : IsLipschitzChartCover 0 L (∅ : Set (Vec d)) :=
  ⟨isOpen_empty, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
    fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, by simp⟩

/-- **The parallel sets of a bounded Lipschitz domain have chart data with uniform constants**
(the statement `levelSet_isLipschitzChartCover_statement`). -/
theorem levelSet_isLipschitzChartCover : levelSet_isLipschitzChartCover_statement := by
  intro d U hU hUb
  by_cases hF : (frontier U).Nonempty
  swap
  · refine ⟨1, 0, 0, one_pos, fun t ht _ => ?_⟩
    have hF' : frontier U = ∅ := not_nonempty_iff_eq_empty.1 hF
    have hin : innerDistSuperlevelSet U t = ∅ := eq_empty_of_forall_notMem fun y hy => by
      have := hy.2
      rw [hF', Metric.infDist_empty] at this
      linarith
    have hout : outerDistSuperlevelSet U t = ∅ := eq_empty_of_forall_notMem fun y hy => by
      have := hy.2
      rw [hF', Metric.infDist_empty] at this
      linarith
    rw [hin, hout]
    refine ⟨isLipschitzChartCover_empty, isLipschitzChartCover_empty, ?_⟩
    rw [frontier_empty, union_empty]
    refine eq_empty_of_forall_notMem fun y hy => ?_
    have : Metric.infDist y (frontier U) = t := hy
    rw [hF', Metric.infDist_empty] at this
    linarith
  obtain ⟨w₀, hw₀⟩ := id hF
  have hUo : IsOpen U := hU.1
  have hUc : Uᶜ.Nonempty := ⟨w₀, by rw [hUo.frontier_eq] at hw₀; exact hw₀.2⟩
  have hRne : ((closure U)ᶜ)ᶜ.Nonempty := by
    rw [compl_compl]
    exact ⟨w₀, frontier_subset_closure hw₀⟩
  have hK : IsCompact (frontier U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hUb.closure.subset frontier_subset_closure)
  obtain ⟨J, L, x, ρ, Q, i, γ, hρ, hQ, hγ, hch, hcov⟩ := exists_lipschitzChartBalls hU hUb
  obtain ⟨t₀, ht₀, ht₀ρ⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ j, t₀ ≤ ρ j / 8 := by
    rcases isEmpty_or_nonempty (Fin J) with hJ | hJ
    · exact ⟨1, one_pos, fun j => hJ.elim j⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty fun j => ρ j / 8,
        (Finset.lt_inf'_iff _).2 fun j _ => by linarith [hρ j],
        fun j => Finset.inf'_le _ (Finset.mem_univ j)⟩
  refine ⟨t₀, J, L, ht₀, fun t ht htle => ?_⟩
  have htρ : ∀ j, t < ρ j / 4 := fun j => by linarith [ht₀ρ j, hρ j]
  have hcovL : ∀ y, Metric.infDist y (frontier U) = t → ∃ j, y ∈ Metric.ball (x j) (ρ j / 4) := by
    intro y hy
    obtain ⟨w, hw, hyw⟩ := hK.exists_infDist_eq_dist ⟨w₀, hw₀⟩ y
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hw)
    refine ⟨j, ?_⟩
    rw [Metric.mem_ball] at hj ⊢
    have := dist_triangle y w (x j)
    linarith [ht₀ρ j]
  have hin_ch : ∀ j, U ∩ Metric.ball (x j) (ρ j) =
      chartRegion (Q j) (i j) (γ j) ∩ Metric.ball (x j) (ρ j) := fun j => by
    rw [hch j]
    ext y
    exact and_comm
  have hQ' : ∀ j, reflectCoord (i j) * Q j ∈ Matrix.orthogonalGroup (Fin d) ℝ := fun j =>
    reflectCoord_mul_mem_orthogonalGroup (hQ j)
  have hγ' : ∀ j, LipschitzWith L (fun w' => -γ j w') := fun j =>
    LipschitzWith.of_dist_le_mul fun a b => by
      simpa [dist_neg_neg] using (hγ j).dist_le_mul a b
  have hout_ch : ∀ j, (closure U)ᶜ ∩ Metric.ball (x j) (ρ j) =
      chartRegion (reflectCoord (i j) * Q j) (i j) (fun w' => -γ j w') ∩
        Metric.ball (x j) (ρ j) := fun j =>
    compl_closure_inter_ball_eq (hQ j) (hγ j).continuous (hin_ch j)
  have hinner : IsLipschitzChartCover J L (innerDistSuperlevelSet U t) := by
    rw [innerDistSuperlevelSet_eq hUo hUc ht.le]
    exact isLipschitzChartCover_infDist_compl hUc hQ hγ hin_ch ht.le htρ fun y hy =>
      hcovL y (infDist_frontier_eq_of_infDist_compl_eq hUo hUc ht hy)
  have houter : IsLipschitzChartCover J L (outerDistSuperlevelSet U t) := by
    rw [outerDistSuperlevelSet_eq hF ht.le]
    have := isLipschitzChartCover_infDist_compl (R := (closure U)ᶜ)
      (Q := fun j => reflectCoord (i j) * Q j) (γ := fun j w' => -γ j w') hRne hQ' hγ' hout_ch
      ht.le htρ fun y hy => by
        rw [compl_compl] at hy
        exact hcovL y (infDist_frontier_eq_of_infDist_closure_eq hF ht hy)
    rwa [compl_compl] at this
  refine ⟨hinner, houter, ?_⟩
  ext y
  constructor
  · intro hy
    have hy' : Metric.infDist y (frontier U) = t := hy
    obtain ⟨j, hj⟩ := hcovL y hy'
    by_cases hyU : y ∈ U
    · refine Or.inl ?_
      rw [innerDistSuperlevelSet_eq hUo hUc ht.le]
      refine mem_frontier_lt_infDist_compl (hQ j) (hγ j) hUc (hin_ch j) hj ht (htρ j) ?_
      rw [← infDist_frontier_eq_of_mem hUo hUc hyU]
      exact hy'
    · by_cases hyc : y ∈ closure U
      · exfalso
        have hyf : y ∈ frontier U := by
          rw [hUo.frontier_eq]
          exact ⟨hyc, hyU⟩
        have := Metric.infDist_zero_of_mem hyf
        linarith
      · refine Or.inr ?_
        rw [outerDistSuperlevelSet_eq hF ht.le]
        have := mem_frontier_lt_infDist_compl (R := (closure U)ᶜ) (hQ' j) (hγ' j) hRne
          (hout_ch j) hj ht (htρ j) (by
            rw [compl_compl, ← infDist_frontier_eq_of_notMem_closure hF hyc]
            exact hy')
        rwa [compl_compl] at this
  · rintro (hy | hy)
    · rw [innerDistSuperlevelSet_eq hUo hUc ht.le] at hy
      exact infDist_frontier_eq_of_infDist_compl_eq hUo hUc ht
        (infDist_eq_of_mem_frontier_lt_infDist _ hy)
    · rw [outerDistSuperlevelSet_eq hF ht.le] at hy
      exact infDist_frontier_eq_of_infDist_closure_eq hF ht
        (infDist_eq_of_mem_frontier_lt_infDist _ hy)

end QSH
