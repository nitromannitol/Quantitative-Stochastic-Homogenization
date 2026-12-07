import QuantitativeStochasticHomogenization.AppB.DefinitionB1
import QuantitativeStochasticHomogenization.AppB.W2pBasic

/-!
# A finite `C^{1,1}` chart cover and a partition of unity

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Definition B.1, and the localization step in the proof of Proposition B.18 (Grisvard,
*Elliptic Problems in Nonsmooth Domains*, 2.4.2.5): a bounded `C^{1,1}` domain `U` is covered by
finitely many chart balls with one bound on the gradients of the chart functions and one Lipschitz
constant for these gradients, an open set compactly inside `U`, and a smooth partition of unity
subordinate to this cover.

* `IsC11ChartBall`: a ball `B_ρ(x)` on which `U` is the region above the graph of `γ` in the
  coordinates of an orthogonal matrix `Q` with distinguished coordinate `i`; the function `γ` is
  `C¹` on an open set `W` containing the coordinates of the ball, with `|∇γ| ≤ M` and `∇γ`
  `L`-Lipschitz on `W`;
* `exists_c11ChartBall`, `exists_c11ChartBalls`: one chart ball at each boundary point, and finitely
  many of them with common constants `M`, `L`, whose half balls `B_{ρ_j/2}(x_j)` cover `∂U`;
* `exists_isOpen_isCompact_closure_subset`: the interior piece `U₀`, with compact closure in `U`
  and `U ⊆ U₀ ∪ V` for any open `V ⊇ ∂U`;
* `exists_smooth_partition_of_isCompact`: a smooth partition of unity on a neighborhood of a
  compact set, subordinate to a finite open cover (from Mathlib's `SmoothPartitionOfUnity`);
* `exists_forall_abs_coordinateDerivative_le`: common bounds for the first and second derivatives
  of finitely many smooth compactly supported functions;
* `exists_c11ChartCover`: the three combined, the form used for Proposition B.18 on `C^{1,1}`
  domains.
-/

open Set
open scoped NNReal Matrix Manifold ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Chart balls -/

/-- **A `C^{1,1}` chart ball with constants `M`, `L`.** On the ball `B_ρ(x)` the set `U` is the
region `{γ(y') < (Q y)_i}`, where `y'` are the coordinates of `Q y` other than `i`; the function `γ`
is `C¹` on an open set `W` that contains the coordinates `y'` of every point of the ball, with
`‖Dγ‖ ≤ M` on `W` and `Dγ` `L`-Lipschitz on `W`. -/
def IsC11ChartBall (U : Set (Vec d)) (M L : ℝ≥0) (x : Vec d) (ρ : ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ)
    (W : Set ({k : Fin d // k ≠ i} → ℝ)) : Prop :=
  0 < ρ ∧ Q ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧ IsOpen W ∧
    MapsTo (fun y => coordsExcept i (Q *ᵥ y)) (Metric.ball x ρ) W ∧
    IsCkAlphaOn 1 1 γ W ∧ DifferentiableOn ℝ γ W ∧ (∀ q ∈ W, ‖fderiv ℝ γ q‖ ≤ M) ∧
    LipschitzOnWith L (fderiv ℝ γ) W ∧
    U ∩ Metric.ball x ρ = {y ∈ Metric.ball x ρ | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i}

section ChartBall

variable {U : Set (Vec d)} {M L M' L' : ℝ≥0} {x : Vec d} {ρ : ℝ}
  {Q : Matrix (Fin d) (Fin d) ℝ} {i : Fin d} {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
  {W : Set ({k : Fin d // k ≠ i} → ℝ)}

/-- Larger constants. -/
theorem IsC11ChartBall.mono_const (h : IsC11ChartBall U M L x ρ Q i γ W) (hM : M ≤ M')
    (hL : L ≤ L') : IsC11ChartBall U M' L' x ρ Q i γ W := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, fun q hq => (h7 q hq).trans (by exact_mod_cast hM),
    h8.weaken hL, h9⟩

/-- A smaller concentric ball. -/
theorem IsC11ChartBall.mono_radius (h : IsC11ChartBall U M L x ρ Q i γ W) {ρ' : ℝ} (hρ' : 0 < ρ')
    (hρρ' : ρ' ≤ ρ) : IsC11ChartBall U M L x ρ' Q i γ W := by
  obtain ⟨-, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hsub : Metric.ball x ρ' ⊆ Metric.ball x ρ := Metric.ball_subset_ball hρρ'
  refine ⟨hρ', h2, h3, h4.mono_left hsub, h5, h6, h7, h8, ?_⟩
  ext y
  constructor
  · rintro ⟨hyU, hyb⟩
    exact ⟨hyb, (h9.subset ⟨hyU, hsub hyb⟩).2⟩
  · rintro ⟨hyb, hlt⟩
    exact ⟨(h9.superset ⟨hsub hyb, hlt⟩).1, hyb⟩

end ChartBall

/-- `C^{k,α}` regularity passes to subsets. -/
theorem IsCkAlphaOn.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {α : ℝ≥0} {γ : E → ℝ} {s t : Set E} (h : IsCkAlphaOn k α γ s) (hts : t ⊆ s) :
    IsCkAlphaOn k α γ t :=
  ⟨h.1.mono hts, h.2.imp fun _ hC a ha b hb => hC a (hts ha) b (hts hb)⟩

/-- A `C^{1,1}` function on `W` has a Lipschitz derivative on `W`. -/
theorem lipschitzOnWith_fderiv_of_isCkAlphaOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : E → ℝ} {W : Set E} (hγ : IsCkAlphaOn 1 1 γ W) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ γ) W := by
  obtain ⟨-, C, hC⟩ := hγ
  have hL := holderOnWith_one.1 hC
  refine ⟨C, LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_⟩
  rw [dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h1 := (iteratedFDeriv ℝ 1 γ a - iteratedFDeriv ℝ 1 γ b).le_opNorm (fun _ => v)
  have h2 : ‖iteratedFDeriv ℝ 1 γ a - iteratedFDeriv ℝ 1 γ b‖ ≤ C * dist a b := by
    rw [← dist_eq_norm]
    exact hL.dist_le_mul a ha b hb
  simp only [sub_apply, iteratedFDeriv_one_apply, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_one] at h1
  rw [sub_apply]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

/-- **A chart ball at a boundary point.** Every boundary point of a `C^{1,1}` domain is the center
of a `C^{1,1}` chart ball (with constants depending on the point). The chart neighborhood of
Definition B.1 is cut down to a ball whose coordinates lie in a ball of horizontal coordinates on
which `Dγ` stays within `1` of its value at the chart point. -/
theorem exists_c11ChartBall {U : Set (Vec d)} (hU : IsCkAlphaDomain 1 1 U) {x : Vec d}
    (hx : x ∈ frontier U) :
    ∃ (M L : ℝ≥0) (ρ : ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
      (γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ) (W : Set ({k : Fin d // k ≠ i} → ℝ)),
      IsC11ChartBall U M L x ρ Q i γ W := by
  obtain ⟨N, hNo, hxN, Q, hQ, i, γ, W, hWo, hNW, hγ, hUN⟩ := hU.2.2 x hx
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
  refine ⟨‖fderiv ℝ γ p‖₊ + 1, L, ρ, Q, i, γ, Metric.ball p ε, hρ, hQ, Metric.isOpen_ball,
    fun y hy => (hρsub hy).2, hγB, hγB.1.differentiableOn one_ne_zero,
    fun q hq => by simpa using (hball hq).2.le, hL.mono hBW, ?_⟩
  ext y
  constructor
  · rintro ⟨hyU, hyb⟩
    exact ⟨hyb, (hUN.subset ⟨hyU, (hρsub hyb).1⟩).2⟩
  · rintro ⟨hyb, hlt⟩
    exact ⟨(hUN.superset ⟨(hρsub hyb).1, hlt⟩).1, hyb⟩

/-- **H6a: finitely many chart balls with common constants.** A bounded `C^{1,1}` domain has
finitely many `C^{1,1}` chart balls `B_{ρ_j}(x_j)`, centered on `∂U`, with one bound `M` on the
gradients of the chart functions and one Lipschitz constant `L` of these gradients, such that the
half balls `B_{ρ_j/2}(x_j)` cover `∂U`. -/
theorem exists_c11ChartBalls {U : Set (Vec d)} (hU : IsCkAlphaDomain 1 1 U)
    (hUb : Bornology.IsBounded U) :
    ∃ (J : ℕ) (M L : ℝ≥0) (x : Fin J → Vec d) (ρ : Fin J → ℝ)
      (Q : Fin J → Matrix (Fin d) (Fin d) ℝ) (i : Fin J → Fin d)
      (γ : (j : Fin J) → ({k : Fin d // k ≠ i j} → ℝ) → ℝ)
      (W : (j : Fin J) → Set ({k : Fin d // k ≠ i j} → ℝ)),
      (∀ j, x j ∈ frontier U) ∧
      (∀ j, IsC11ChartBall U M L (x j) (ρ j) (Q j) (i j) (γ j) (W j)) ∧
      frontier U ⊆ ⋃ j, Metric.ball (x j) (ρ j / 2) := by
  have hK : IsCompact (frontier U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hUb.closure.subset frontier_subset_closure)
  choose M L ρ Q i γ W hch using fun x : frontier U => exists_c11ChartBall hU x.2
  obtain ⟨t, hcov⟩ := hK.elim_nhds_subcover'
    (fun x hx => Metric.ball x (ρ ⟨x, hx⟩ / 2)) fun x hx =>
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith [(hch ⟨x, hx⟩).1]))
  refine ⟨t.card, t.sup M, t.sup L, fun j => ((t.equivFin.symm j).1 : Vec d),
    fun j => ρ (t.equivFin.symm j).1, fun j => Q (t.equivFin.symm j).1,
    fun j => i (t.equivFin.symm j).1, fun j => γ (t.equivFin.symm j).1,
    fun j => W (t.equivFin.symm j).1, fun j => (t.equivFin.symm j).1.2, fun j => ?_, ?_⟩
  · exact (hch _).mono_const (Finset.le_sup (t.equivFin.symm j).2)
      (Finset.le_sup (t.equivFin.symm j).2)
  · intro w hw
    obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 (hcov hw)
    refine mem_iUnion.2 ⟨t.equivFin ⟨x, hx⟩, ?_⟩
    simpa using hwx

/-! ## The interior piece -/

/-- **H6b: the interior piece.** For a bounded open `U` and an open `V ⊇ ∂U` there is an open
`U₀` with compact closure inside `U` such that `U ⊆ U₀ ∪ V`. -/
theorem exists_isOpen_isCompact_closure_subset {U V : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hVo : IsOpen V) (hfr : frontier U ⊆ V) :
    ∃ U₀ : Set (Vec d), IsOpen U₀ ∧ closure U₀ ⊆ U ∧ IsCompact (closure U₀) ∧ U ⊆ U₀ ∪ V := by
  have hK : IsCompact (closure U \ V) :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hUb.closure).diff hVo
  have hKU : closure U \ V ⊆ U := fun y hy => by
    by_contra hyU
    exact hy.2 (hfr (by rw [hUo.frontier_eq]; exact ⟨hy.1, hyU⟩))
  obtain ⟨U₀, hU₀o, hKU₀, hcl, hcomp⟩ := exists_open_between_and_isCompact_closure hK hUo hKU
  refine ⟨U₀, hU₀o, hcl, hcomp, fun y hy => ?_⟩
  by_cases hyV : y ∈ V
  · exact Or.inr hyV
  · exact Or.inl (hKU₀ ⟨subset_closure hy, hyV⟩)

/-! ## The partition of unity -/

/-- **A smooth partition of unity near a compact set.** For a compact `K` covered by finitely many
open sets `V j` there are smooth functions `ζ j` with values in `[0, 1]` and `tsupport (ζ j) ⊆ V j`
whose sum is `1` on a neighborhood `{dist(·, K) < δ}` of `K`. -/
theorem exists_smooth_partition_of_isCompact {ι : Type*} [Fintype ι] {K : Set (Vec d)}
    (hK : IsCompact K) (V : ι → Set (Vec d)) (hVo : ∀ j, IsOpen (V j)) (hKV : K ⊆ ⋃ j, V j) :
    ∃ (ζ : ι → Vec d → ℝ) (δ : ℝ), 0 < δ ∧ (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ζ j)) ∧
      (∀ j, tsupport (ζ j) ⊆ V j) ∧ (∀ j y, ζ j y ∈ Icc (0 : ℝ) 1) ∧
      ∀ y ∈ Metric.thickening δ K, ∑ j, ζ j y = 1 := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open (isOpen_iUnion hVo) hKV
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Vec d)
    Metric.isClosed_cthickening V hVo hsub
  refine ⟨fun j => f j, δ, hδ, fun j => contMDiff_iff_contDiff.1 (f j).contMDiff, hf,
    fun j y => ⟨f.nonneg j y, f.le_one j y⟩, fun y hy => ?_⟩
  rw [← finsum_eq_sum_of_fintype]
  exact f.sum_eq_one (Metric.thickening_subset_cthickening δ K hy)

/-- **Common bounds on first and second derivatives** of finitely many smooth compactly supported
functions. -/
theorem exists_forall_abs_coordinateDerivative_le {ι : Type*} [Fintype ι]
    {ζ : ι → Vec d → ℝ} (hζ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ζ j))
    (hζc : ∀ j, HasCompactSupport (ζ j)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j y k l, |coordinateDerivative k (ζ j) y| ≤ C ∧
      |coordinateDerivative l (coordinateDerivative k (ζ j)) y| ≤ C := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_forall_norm_le_of_hasCompactSupport
    (F := fun p : ι × Fin d => coordinateDerivative p.2 (ζ p.1))
    (fun p => (contDiff_top_coordinateDerivative (hζ p.1) p.2).continuous)
    (fun p => HasCompactSupport.coordinateDerivative (hζc p.1) p.2)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_forall_norm_le_of_hasCompactSupport
    (F := fun p : ι × Fin d × Fin d =>
      coordinateDerivative p.2.2 (coordinateDerivative p.2.1 (ζ p.1)))
    (fun p => (contDiff_top_coordinateDerivative
      (contDiff_top_coordinateDerivative (hζ p.1) p.2.1) p.2.2).continuous)
    (fun p => HasCompactSupport.coordinateDerivative
      (HasCompactSupport.coordinateDerivative (hζc p.1) p.2.1) p.2.2)
  refine ⟨C₁ + C₂, by positivity, fun j y k l => ⟨?_, ?_⟩⟩
  · have := h₁ (j, k) y
    rw [Real.norm_eq_abs] at this
    linarith
  · have := h₂ (j, k, l) y
    rw [Real.norm_eq_abs] at this
    linarith

/-! ## The cover and the partition of unity together -/

/-- **H6: a finite `C^{1,1}` chart cover with an interior piece and a partition of unity.** For a
bounded `C^{1,1}` domain `U` there are
* finitely many `C^{1,1}` chart balls `B_{ρ_j}(x_j)` centered on `∂U`, with common constants `M`
  (bound on `Dγ_j`) and `L` (Lipschitz constant of `Dγ_j`), whose half balls cover `∂U`;
* an open `U₀` with compact closure in `U` and `U ⊆ U₀ ∪ ⋃_j B_{ρ_j/2}(x_j)`;
* smooth functions `ζ₀`, `ζ_j` with values in `[0, 1]`, compact supports `tsupport ζ₀ ⊆ U₀` and
  `tsupport ζ_j ⊆ B_{ρ_j/2}(x_j)`, with `ζ₀ + ∑_j ζ_j = 1` on a neighborhood `{dist(·, Ū) < δ}`
  of `Ū`, and a common bound `C` on their first and second coordinate derivatives. -/
theorem exists_c11ChartCover {U : Set (Vec d)} (hU : IsCkAlphaDomain 1 1 U)
    (hUb : Bornology.IsBounded U) :
    ∃ (J : ℕ) (M L : ℝ≥0) (x : Fin J → Vec d) (ρ : Fin J → ℝ)
      (Q : Fin J → Matrix (Fin d) (Fin d) ℝ) (i : Fin J → Fin d)
      (γ : (j : Fin J) → ({k : Fin d // k ≠ i j} → ℝ) → ℝ)
      (W : (j : Fin J) → Set ({k : Fin d // k ≠ i j} → ℝ))
      (U₀ : Set (Vec d)) (ζ₀ : Vec d → ℝ) (ζ : Fin J → Vec d → ℝ) (δ C : ℝ),
      (∀ j, x j ∈ frontier U) ∧
      (∀ j, IsC11ChartBall U M L (x j) (ρ j) (Q j) (i j) (γ j) (W j)) ∧
      frontier U ⊆ ⋃ j, Metric.ball (x j) (ρ j / 2) ∧
      IsOpen U₀ ∧ closure U₀ ⊆ U ∧ IsCompact (closure U₀) ∧
      U ⊆ U₀ ∪ ⋃ j, Metric.ball (x j) (ρ j / 2) ∧
      ContDiff ℝ (⊤ : ℕ∞) ζ₀ ∧ HasCompactSupport ζ₀ ∧ tsupport ζ₀ ⊆ U₀ ∧
      (∀ y, ζ₀ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ζ j)) ∧ (∀ j, HasCompactSupport (ζ j)) ∧
      (∀ j, tsupport (ζ j) ⊆ Metric.ball (x j) (ρ j / 2)) ∧ (∀ j y, ζ j y ∈ Icc (0 : ℝ) 1) ∧
      0 < δ ∧ (∀ y ∈ Metric.thickening δ (closure U), ζ₀ y + ∑ j, ζ j y = 1) ∧
      0 ≤ C ∧ (∀ y k l, |coordinateDerivative k ζ₀ y| ≤ C ∧
        |coordinateDerivative l (coordinateDerivative k ζ₀) y| ≤ C) ∧
      ∀ j y k l, |coordinateDerivative k (ζ j) y| ≤ C ∧
        |coordinateDerivative l (coordinateDerivative k (ζ j)) y| ≤ C := by
  obtain ⟨J, M, L, x, ρ, Q, i, γ, W, hx, hch, hcov⟩ := exists_c11ChartBalls hU hUb
  have hVo : IsOpen (⋃ j, Metric.ball (x j) (ρ j / 2)) := isOpen_iUnion fun _ => Metric.isOpen_ball
  obtain ⟨U₀, hU₀o, hcl, hcomp, hUU₀⟩ :=
    exists_isOpen_isCompact_closure_subset hU.1 hUb hVo hcov
  -- the open cover of `Ū`, indexed by `Option (Fin J)`: `U₀` and the half balls
  set V : Option (Fin J) → Set (Vec d) := fun o =>
    Option.elim o U₀ fun j => Metric.ball (x j) (ρ j / 2) with hV
  have hVo' : ∀ o, IsOpen (V o) := fun o => by
    cases o with
    | none => exact hU₀o
    | some j => exact Metric.isOpen_ball
  have hKV : closure U ⊆ ⋃ o, V o := fun y hy => by
    by_cases hyU : y ∈ U
    · rcases hUU₀ hyU with h | h
      · exact mem_iUnion.2 ⟨none, h⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨some j, hj⟩
    · have hyfr : y ∈ frontier U := by rw [hU.1.frontier_eq]; exact ⟨hy, hyU⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hyfr)
      exact mem_iUnion.2 ⟨some j, hj⟩
  obtain ⟨Z, δ, hδ, hZ, hZs, hZ01, hZsum⟩ := exists_smooth_partition_of_isCompact
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hUb.closure) V hVo' hKV
  have hZc : ∀ o, HasCompactSupport (Z o) := fun o => by
    cases o with
    | none => exact hcomp.of_isClosed_subset (isClosed_tsupport _) ((hZs none).trans subset_closure)
    | some j =>
      exact (isCompact_closedBall (x j) (ρ j / 2)).of_isClosed_subset (isClosed_tsupport _)
        ((hZs (some j)).trans Metric.ball_subset_closedBall)
  obtain ⟨C, hC, hCb⟩ := exists_forall_abs_coordinateDerivative_le hZ hZc
  refine ⟨J, M, L, x, ρ, Q, i, γ, W, U₀, Z none, fun j => Z (some j), δ, C, hx, hch, hcov,
    hU₀o, hcl, hcomp, hUU₀, hZ none, hZc none, hZs none, hZ01 none, fun j => hZ (some j),
    fun j => hZc (some j), fun j => hZs (some j), fun j => hZ01 (some j), hδ,
    fun y hy => ?_, hC, hCb none, fun j => hCb (some j)⟩
  rw [← hZsum y hy, Fintype.sum_option]

end QSH
