import QuantitativeStochasticHomogenization.AppB.C11ChartCover
import QuantitativeStochasticHomogenization.Ch07.Sec02.HolderCalculus

/-!
# A finite `C^{1,γ}` chart cover near a compact piece of the boundary

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Lemma 7.15, the choice of the `C^{1,γ}` domain `Ũ` (AKM.txt 18109–18113), step 2.1 of
the construction ("uniform charts"): every point `p ∈ ∂U ∩ B̄_1` of a `C^{1,γ}` domain has a chart
`U ∩ N_p = {g_p(y'_p) < y_{p,i}}` with `‖∇g_p‖ ≤ L` and `[∇g_p]_{C^{0,γ}} ≤ M`; by compactness
finitely many of them cover `∂U ∩ B̄_1`, with one `L` and one `M`.

Filled gap (AKM 18109-18113; plan qsh-7-15-utilde §2.1, ruling lc-coord 8 Dec): the print selects
`Ũ` without construction.

This is the `C^{1,γ}` version of `AppB/C11ChartCover.lean` (written for `C^{1,1}`, where the
gradient is Lipschitz). The compact set is a general compact `B` (the construction takes
`B = B̄_1`); `B ∩ ∂U` is compact because `∂U` is closed, so no boundedness of `U` is needed.
The balls `B_ρ(x)` in `ℝ^d` are the Euclidean balls `QSH.ball` of the notation chapter (on
`Fin d → ℝ`, `Metric.ball` is the ball of the sup norm, a cube); `Metric.ball` is used only in the
space of horizontal coordinates, for the open set `W` of the chart function.

* `IsC1GammaChartBall`: a ball `B_ρ(x)` on which `U` is the region above the graph of `g` in the
  coordinates of an orthogonal `Q` with distinguished coordinate `i`; `g` is `C^{1,γ}` on an open
  `W` containing the horizontal coordinates of the ball, with `‖Dg‖ ≤ L` on `W` and `Dg`
  `(M, γ)`-Hölder on `W`. Definition B.1 gives no bound on `Dg`; it holds after shrinking `W` to a
  small ball (`exists_c1GammaChartBall`).
* `IsC1GammaChartBall.frontier_inter_eq`: in a chart ball, `∂U` is the graph.
* `exists_c1GammaChartBalls`: finitely many chart balls centered on a compact `K ⊆ ∂U`, with
  common constants `L`, `M`, whose half balls cover `K`. The half balls play the part of the
  shrunken neighborhoods `Z_j` of the construction (their closures lie in the chart balls).
* `exists_c1GammaChartCover`: in addition, an open `U₀` with compact closure in `U` and
  `B ∩ Ū ⊆ U₀ ∪ ⋃_j B_{ρ_j/2}(x_j)`, and a smooth partition of unity `ζ₀, ζ_j` subordinate to
  `U₀` and the half balls, with `ζ₀ + ∑_j ζ_j = 1` on an open neighborhood of `B ∩ Ū` (the
  `χ_0, χ_1, …, χ_J` of step 2.2).
-/

open Set
open scoped NNReal Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Euclidean balls -/

namespace C1GammaBall

theorem continuous_euclideanNorm : Continuous fun y : Vec d => euclideanNorm y := by
  have h : Continuous fun y : Vec d => ∑ i, y i * y i :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)
  exact Real.continuous_sqrt.comp h

theorem isOpen_ball (x : Vec d) (r : ℝ) : IsOpen (ball x r) := by
  show IsOpen {y : Vec d | euclideanNorm (y - x) < r}
  exact isOpen_lt (continuous_euclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const

theorem mem_ball_self (x : Vec d) {r : ℝ} (hr : 0 < r) : x ∈ ball x r := by
  show euclideanNorm (x - x) < r
  simpa [euclideanNorm, euclideanSq, dot] using hr

theorem ball_subset_ball (x : Vec d) {r s : ℝ} (h : r ≤ s) : ball x r ⊆ ball x s :=
  fun y (hy : euclideanNorm (y - x) < r) => show euclideanNorm (y - x) < s from hy.trans_le h

/-- The sup norm is at most the Euclidean norm. -/
theorem norm_le_euclideanNorm (v : Vec d) : ‖v‖ ≤ euclideanNorm v := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j))
    (Finset.mem_univ i)

/-- The Euclidean ball lies in the sup-norm ball of the same radius. -/
theorem ball_subset_metricBall (x : Vec d) (r : ℝ) : ball x r ⊆ Metric.ball x r :=
  fun y (hy : euclideanNorm (y - x) < r) => by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_le_euclideanNorm (y - x)).trans_lt hy

/-- An open set contains a Euclidean ball around each of its points. -/
theorem exists_ball_subset_of_isOpen {s : Set (Vec d)} (hs : IsOpen s) {x : Vec d}
    (hx : x ∈ s) : ∃ ρ > 0, ball x ρ ⊆ s := by
  obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hs x hx
  exact ⟨ρ, hρ, (ball_subset_metricBall x ρ).trans hsub⟩

theorem isCompact_closure_ball (x : Vec d) (r : ℝ) : IsCompact (closure (ball x r)) :=
  (isCompact_closedBall x r).of_isClosed_subset isClosed_closure
    ((closure_mono (ball_subset_metricBall x r)).trans Metric.closure_ball_subset_closedBall)

end C1GammaBall

/-! ## Chart balls -/

/-- **A `C^{1,γ}` chart ball with constants `L`, `M`.** On the ball `B_ρ(x)` the set `U` is the
region `{g(y') < (Q y)_i}`, where `y'` are the coordinates of `Q y` other than `i`; the function
`g` is `C^{1,γ}` on an open set `W` that contains the coordinates `y'` of every point of the ball,
with `‖Dg‖ ≤ L` on `W` and `Dg` `(M, γ)`-Hölder on `W`. -/
def IsC1GammaChartBall (U : Set (Vec d)) (γ L M : ℝ≥0) (x : Vec d) (ρ : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (g : ({k : Fin d // k ≠ i} → ℝ) → ℝ)
    (W : Set ({k : Fin d // k ≠ i} → ℝ)) : Prop :=
  0 < ρ ∧ Q ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧ IsOpen W ∧
    MapsTo (fun y => coordsExcept i (Q *ᵥ y)) (ball x ρ) W ∧
    IsCkAlphaOn 1 γ g W ∧ DifferentiableOn ℝ g W ∧ (∀ q ∈ W, ‖fderiv ℝ g q‖ ≤ L) ∧
    HolderOnWith M γ (fderiv ℝ g) W ∧
    U ∩ ball x ρ = {y ∈ ball x ρ | g (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i}

section ChartBall

variable {U : Set (Vec d)} {γ L M L' M' : ℝ≥0} {x : Vec d} {ρ : ℝ}
  {Q : Matrix (Fin d) (Fin d) ℝ} {i : Fin d} {g : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
  {W : Set ({k : Fin d // k ≠ i} → ℝ)}

/-- Larger constants. -/
theorem IsC1GammaChartBall.mono_const (h : IsC1GammaChartBall U γ L M x ρ Q i g W)
    (hL : L ≤ L') (hM : M ≤ M') : IsC1GammaChartBall U γ L' M' x ρ Q i g W := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, fun q hq => (h7 q hq).trans (by exact_mod_cast hL),
    h8.mono_const hM, h9⟩

/-- A smaller concentric ball. -/
theorem IsC1GammaChartBall.mono_radius (h : IsC1GammaChartBall U γ L M x ρ Q i g W) {ρ' : ℝ}
    (hρ' : 0 < ρ') (hρρ' : ρ' ≤ ρ) : IsC1GammaChartBall U γ L M x ρ' Q i g W := by
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hsub : ball x ρ' ⊆ ball x ρ := C1GammaBall.ball_subset_ball x hρρ'
  refine ⟨hρ', h2, h3, h4.mono_left hsub, h5, h6, h7, h8, ?_⟩
  ext y
  constructor
  · rintro ⟨hyU, hyb⟩
    exact ⟨hyb, (h9.subset ⟨hyU, hsub hyb⟩).2⟩
  · rintro ⟨hyb, hlt⟩
    exact ⟨(h9.superset ⟨hsub hyb, hlt⟩).1, hyb⟩

/-- In a chart ball of an open set, the boundary is the graph of the chart function. -/
theorem IsC1GammaChartBall.frontier_inter_eq (hUo : IsOpen U)
    (h : IsC1GammaChartBall U γ L M x ρ Q i g W) :
    frontier U ∩ ball x ρ =
      {y ∈ ball x ρ | (Q *ᵥ y) i = g (coordsExcept i (Q *ᵥ y))} := by
  obtain ⟨-, hQ, -, hmaps, hg, -, -, -, hUN⟩ := h
  exact frontier_inter_eq_graph_of_continuousOn hUo (C1GammaBall.isOpen_ball x ρ) hQ
    hg.1.continuousOn hmaps hUN

end ChartBall

/-- **A chart ball at a boundary point** (step 2.1). Every boundary point of a `C^{1,γ}` domain is
the center of a `C^{1,γ}` chart ball, with constants depending on the point. The chart
neighborhood of Definition B.1 is cut down to a ball whose horizontal coordinates lie in a ball
`W` on which `Dg` stays within `1` of its value at the chart point; this gives the bound on `Dg`
that Definition B.1 does not. -/
theorem exists_c1GammaChartBall {U : Set (Vec d)} {γ : ℝ≥0} (hU : IsCkAlphaDomain 1 γ U)
    {x : Vec d} (hx : x ∈ frontier U) :
    ∃ (L M : ℝ≥0) (ρ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
      (g : ({k : Fin d // k ≠ i} → ℝ) → ℝ) (W : Set ({k : Fin d // k ≠ i} → ℝ)),
      IsC1GammaChartBall U γ L M x ρ Q i g W := by
  obtain ⟨N, hNo, hxN, Q, hQ, i, g, W, hWo, hNW, hg, hUN⟩ := hU.2.2 x hx
  obtain ⟨-, M, hM⟩ := HolderCalculus.isCkAlphaOn_one_iff.1 hg
  set p : {k : Fin d // k ≠ i} → ℝ := coordsExcept i (Q *ᵥ x)
  have hpW : p ∈ W := hNW hxN
  have hcont : ContinuousAt (fderiv ℝ g) p :=
    (hg.1.continuousOn_fderiv_of_isOpen hWo (by exact_mod_cast le_rfl)).continuousAt
      (hWo.mem_nhds hpW)
  have hev : ∀ᶠ q in nhds p, q ∈ W ∧ ‖fderiv ℝ g q‖ < ‖fderiv ℝ g p‖ + 1 :=
    (show ∀ᶠ q in nhds p, q ∈ W from hWo.mem_nhds hpW).and
      (hcont.norm.eventually (eventually_lt_nhds (lt_add_one _)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
  have hBW : Metric.ball p ε ⊆ W := fun q hq => (hball hq).1
  have hQc : Continuous fun y : Vec d => coordsExcept i (Q *ᵥ y) :=
    (continuous_coordsExcept i).comp (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨ρ, hρ, hρsub⟩ := C1GammaBall.exists_ball_subset_of_isOpen (x := x)
    (hNo.inter (Metric.isOpen_ball.preimage hQc)) ⟨hxN, Metric.mem_ball_self hε⟩
  have hgB := hg.mono hBW
  refine ⟨‖fderiv ℝ g p‖₊ + 1, M, ρ, Q, i, g, Metric.ball p ε, hρ, hQ, Metric.isOpen_ball,
    fun y hy => (hρsub hy).2, hgB, hgB.1.differentiableOn one_ne_zero,
    fun q hq => by simpa using (hball hq).2.le, hM.mono hBW, ?_⟩
  ext y
  constructor
  · rintro ⟨hyU, hyb⟩
    exact ⟨hyb, (hUN.subset ⟨hyU, (hρsub hyb).1⟩).2⟩
  · rintro ⟨hyb, hlt⟩
    exact ⟨(hUN.superset ⟨(hρsub hyb).1, hlt⟩).1, hyb⟩

/-- **Finitely many chart balls with common constants** (step 2.1). For a compact `K ⊆ ∂U` of a
`C^{1,γ}` domain there are finitely many `C^{1,γ}` chart balls `B_{ρ_j}(x_j)` centered in `K`,
with one bound `L` on the gradients of the chart functions and one Hölder constant `M` of these
gradients, such that the half balls `B_{ρ_j/2}(x_j)` cover `K`. -/
theorem exists_c1GammaChartBalls {U : Set (Vec d)} {γ : ℝ≥0} (hU : IsCkAlphaDomain 1 γ U)
    {K : Set (Vec d)} (hK : IsCompact K) (hKU : K ⊆ frontier U) :
    ∃ (J : ℕ) (L M : ℝ≥0) (x : Fin J → Vec d) (ρ : Fin J → ℝ)
      (Q : Fin J → Matrix (Fin d) (Fin d) ℝ) (i : Fin J → Fin d)
      (g : (j : Fin J) → ({k : Fin d // k ≠ i j} → ℝ) → ℝ)
      (W : (j : Fin J) → Set ({k : Fin d // k ≠ i j} → ℝ)),
      (∀ j, x j ∈ K) ∧
      (∀ j, IsC1GammaChartBall U γ L M (x j) (ρ j) (Q j) (i j) (g j) (W j)) ∧
      K ⊆ ⋃ j, ball (x j) (ρ j / 2) := by
  choose L M ρ Q i g W hch using fun x : K => exists_c1GammaChartBall hU (hKU x.2)
  obtain ⟨t, hcov⟩ := hK.elim_nhds_subcover'
    (fun x hx => ball x (ρ ⟨x, hx⟩ / 2)) fun x hx =>
      (C1GammaBall.isOpen_ball x _).mem_nhds
        (C1GammaBall.mem_ball_self x (by linarith [(hch ⟨x, hx⟩).1]))
  refine ⟨t.card, t.sup L, t.sup M, fun j => ((t.equivFin.symm j).1 : Vec d),
    fun j => ρ (t.equivFin.symm j).1, fun j => Q (t.equivFin.symm j).1,
    fun j => i (t.equivFin.symm j).1, fun j => g (t.equivFin.symm j).1,
    fun j => W (t.equivFin.symm j).1, fun j => (t.equivFin.symm j).1.2, fun j => ?_, ?_⟩
  · exact (hch _).mono_const (Finset.le_sup (t.equivFin.symm j).2)
      (Finset.le_sup (t.equivFin.symm j).2)
  · intro w hw
    obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 (hcov hw)
    refine mem_iUnion.2 ⟨t.equivFin ⟨x, hx⟩, ?_⟩
    simpa using hwx

/-- **The chart cover with an interior piece and a partition of unity** (steps 2.1–2.2). For a
`C^{1,γ}` domain `U` and a compact `B` (the construction takes `B = B̄_1`) there are
* finitely many `C^{1,γ}` chart balls `B_{ρ_j}(x_j)` centered on `B ∩ ∂U`, with common constants
  `L` (bound on `Dg_j`) and `M` (Hölder constant of `Dg_j`), whose half balls cover `B ∩ ∂U`;
* an open `U₀` with compact closure in `U` and `B ∩ Ū ⊆ U₀ ∪ ⋃_j B_{ρ_j/2}(x_j)`;
* smooth functions `ζ₀`, `ζ_j` with values in `[0, 1]`, compact supports `tsupport ζ₀ ⊆ U₀` and
  `tsupport ζ_j ⊆ B_{ρ_j/2}(x_j)`, with `ζ₀ + ∑_j ζ_j = 1` on an open set `O ⊇ B ∩ Ū`. -/
theorem exists_c1GammaChartCover {U : Set (Vec d)} {γ : ℝ≥0} (hU : IsCkAlphaDomain 1 γ U)
    {B : Set (Vec d)} (hB : IsCompact B) :
    ∃ (J : ℕ) (L M : ℝ≥0) (x : Fin J → Vec d) (ρ : Fin J → ℝ)
      (Q : Fin J → Matrix (Fin d) (Fin d) ℝ) (i : Fin J → Fin d)
      (g : (j : Fin J) → ({k : Fin d // k ≠ i j} → ℝ) → ℝ)
      (W : (j : Fin J) → Set ({k : Fin d // k ≠ i j} → ℝ))
      (U₀ : Set (Vec d)) (ζ₀ : Vec d → ℝ) (ζ : Fin J → Vec d → ℝ) (O : Set (Vec d)),
      (∀ j, x j ∈ B ∩ frontier U) ∧
      (∀ j, IsC1GammaChartBall U γ L M (x j) (ρ j) (Q j) (i j) (g j) (W j)) ∧
      B ∩ frontier U ⊆ ⋃ j, ball (x j) (ρ j / 2) ∧
      IsOpen U₀ ∧ closure U₀ ⊆ U ∧ IsCompact (closure U₀) ∧
      B ∩ closure U ⊆ U₀ ∪ ⋃ j, ball (x j) (ρ j / 2) ∧
      ContDiff ℝ (⊤ : ℕ∞) ζ₀ ∧ HasCompactSupport ζ₀ ∧ tsupport ζ₀ ⊆ U₀ ∧
      (∀ y, ζ₀ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ζ j)) ∧ (∀ j, HasCompactSupport (ζ j)) ∧
      (∀ j, tsupport (ζ j) ⊆ ball (x j) (ρ j / 2)) ∧ (∀ j y, ζ j y ∈ Icc (0 : ℝ) 1) ∧
      IsOpen O ∧ B ∩ closure U ⊆ O ∧ ∀ y ∈ O, ζ₀ y + ∑ j, ζ j y = 1 := by
  obtain ⟨J, L, M, x, ρ, Q, i, g, W, hx, hch, hcov⟩ :=
    exists_c1GammaChartBalls hU (hB.inter_right isClosed_frontier) inter_subset_right
  have hV₁o : IsOpen (⋃ j, ball (x j) (ρ j / 2)) :=
    isOpen_iUnion fun j => C1GammaBall.isOpen_ball (x j) (ρ j / 2)
  have hBU : IsCompact (B ∩ closure U) := hB.inter_right isClosed_closure
  -- the interior piece: `(B ∩ Ū) \ ⋃ B_{ρ_j/2}(x_j)` is a compact subset of `U`
  have hKU : (B ∩ closure U) \ ⋃ j, ball (x j) (ρ j / 2) ⊆ U := fun y hy => by
    by_contra hyU
    exact hy.2 (hcov ⟨hy.1.1, by rw [hU.1.frontier_eq]; exact ⟨hy.1.2, hyU⟩⟩)
  obtain ⟨U₀, hU₀o, hKU₀, hcl, hcomp⟩ :=
    exists_open_between_and_isCompact_closure (hBU.diff hV₁o) hU.1 hKU
  have hUU₀ : B ∩ closure U ⊆ U₀ ∪ ⋃ j, ball (x j) (ρ j / 2) := fun y hy => by
    by_cases hyV : y ∈ ⋃ j, ball (x j) (ρ j / 2)
    · exact Or.inr hyV
    · exact Or.inl (hKU₀ ⟨hy, hyV⟩)
  -- the open cover of `B ∩ Ū`, indexed by `Option (Fin J)`: `U₀` and the half balls
  set V : Option (Fin J) → Set (Vec d) := fun o =>
    Option.elim o U₀ fun j => ball (x j) (ρ j / 2)
  have hVo : ∀ o, IsOpen (V o) := fun o => by
    cases o with
    | none => exact hU₀o
    | some j => exact C1GammaBall.isOpen_ball (x j) (ρ j / 2)
  have hKV : B ∩ closure U ⊆ ⋃ o, V o := fun y hy => by
    rcases hUU₀ hy with h | h
    · exact mem_iUnion.2 ⟨none, h⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨some j, hj⟩
  obtain ⟨Z, δ, hδ, hZ, hZs, hZ01, hZsum⟩ := exists_smooth_partition_of_isCompact hBU V hVo hKV
  have hZc : ∀ o, HasCompactSupport (Z o) := fun o => by
    cases o with
    | none =>
      exact hcomp.of_isClosed_subset (isClosed_tsupport _) ((hZs none).trans subset_closure)
    | some j =>
      exact (C1GammaBall.isCompact_closure_ball (x j) (ρ j / 2)).of_isClosed_subset
        (isClosed_tsupport _) ((hZs (some j)).trans subset_closure)
  refine ⟨J, L, M, x, ρ, Q, i, g, W, U₀, Z none, fun j => Z (some j),
    Metric.thickening δ (B ∩ closure U), hx, hch, hcov, hU₀o, hcl, hcomp, hUU₀, hZ none,
    hZc none, hZs none, hZ01 none, fun j => hZ (some j), fun j => hZc (some j),
    fun j => hZs (some j), fun j => hZ01 (some j), Metric.isOpen_thickening,
    Metric.self_subset_thickening hδ _, fun y hy => ?_⟩
  rw [← hZsum y hy, Fintype.sum_option]

end QSH
