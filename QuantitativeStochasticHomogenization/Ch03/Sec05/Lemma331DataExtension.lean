import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331Hypotheses
import QuantitativeStochasticHomogenization.Ch03.Sec05.GraphCylinderDensity
import QuantitativeStochasticHomogenization.AppB.LipschitzProduct
import QuantitativeStochasticHomogenization.Ch06.Sec03.LayerGeometry
import QuantitativeStochasticHomogenization.AppB.C11Lipschitz
import QuantitativeStochasticHomogenization.Ch04.Sec04.CoordinateMinimizerCoercivity

/-!
# Lemma 3.31: the chart extension `g̃` of the boundary data (used in `BoundaryMeyersStatement`)

Filled gap (L331-unif), Armstrong–Kuusi–Mourrat Section 3.5, Lemma 3.31 (pp. 111–112), the
right side of the boundary Meyers estimate: it contains `‖∇g‖_{L^∞(B_t ∩ ∂U)}`, the gradient of `g`
on the boundary only, while `g ∈ C¹(ℝ^d)`. As in (3.127), `g` is replaced by the extension
`g̃ = g ∘ π` of `g|_{∂U}`, `π` the vertical projection onto the graph of the chart
`(Q, i, γ_U)` at `0` with `∇γ_U(0) = 0` (`exists_c1HolderChartBall_fderiv_eq_zero`):
`π(x) = x − ((Qx)_i − γ_U((Qx)')) Qᵀ e_i` (`chartGraphProj`).

`exists_chartExtension`: there are `T, C > 0` (chosen after `U`) such that for `0 < t ≤ T` and
every `g ∈ C¹(ℝ^d)`:
* `g̃` is `C¹` on `B_{2T}` and `g̃(0) = g(0)`;
* for `x ∈ B_{15t/16}`, `π(x) ∈ B_t ∩ ∂U` and `|∇g̃(x)| ≤ C |∇g(π(x))|`, so
  `|∇g̃(x)| ≤ C sup_{B_t ∩ ∂U} |∇g|`;
* `u = g` on `B_t ∩ ∂U` implies `u = g̃` on `B_t ∩ ∂U` (`VanishesOnFrontierWithin`): the zero
  extension `1_U (g − g̃)` is Lipschitz on `B_t` (a segment from `U` to its complement crosses
  `∂U`, where `g − g̃` vanishes), its weak gradient is its almost everywhere derivative
  `1_U ∇(g − g̃)` (`∂U` is a null set).
-/

open MeasureTheory Set Filter Topology
open scoped Matrix NNReal ENNReal

noncomputable section

namespace QSH

namespace Lemma331DataExtension

open GraphCylinderGeometry

variable {d : ℕ}

/-- **The vertical projection onto the graph of a chart** `(Q, i, ψ)`:
`π(x) = x − ((Qx)_i − ψ((Qx)')) Qᵀ e_i`, so that `(Qπ(x))' = (Qx)'` and `(Qπ(x))_i = ψ((Qx)')`. -/
def chartGraphProj (Q : Mat d) (i : Fin d) (ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ) (x : Vec d) :
    Vec d :=
  x - ((Q *ᵥ x) i - ψ (coordsExcept i (Q *ᵥ x))) • (Qᵀ *ᵥ Pi.single i 1)

section Proj

variable {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) (i : Fin d)
  (ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ)
include hQ

theorem mulVec_chartGraphProj (x : Vec d) :
    Q *ᵥ chartGraphProj Q i ψ x =
      Q *ᵥ x + (ψ (coordsExcept i (Q *ᵥ x)) - (Q *ᵥ x) i) • Pi.single i 1 := by
  rw [chartGraphProj, Matrix.mulVec_sub, Matrix.mulVec_smul,
    mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ, sub_eq_add_neg, ← neg_smul, neg_sub]

theorem coordsExcept_mulVec_chartGraphProj (x : Vec d) :
    coordsExcept i (Q *ᵥ chartGraphProj Q i ψ x) = coordsExcept i (Q *ᵥ x) := by
  rw [mulVec_chartGraphProj hQ, coordsExcept_add_smul_single]

theorem mulVec_chartGraphProj_apply_self (x : Vec d) :
    (Q *ᵥ chartGraphProj Q i ψ x) i = ψ (coordsExcept i (Q *ᵥ x)) := by
  rw [mulVec_chartGraphProj hQ]
  simp

theorem hor_mulVec_chartGraphProj (x : Vec d) :
    hor i (Q *ᵥ chartGraphProj Q i ψ x) = hor i (Q *ᵥ x) := by
  rw [mulVec_chartGraphProj hQ]
  funext k
  by_cases hk : k = i <;> simp [hor, hk]

end Proj

theorem chartGraphProj_eq_self {Q : Mat d} {i : Fin d} {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
    {x : Vec d} (h : (Q *ᵥ x) i = ψ (coordsExcept i (Q *ᵥ x))) : chartGraphProj Q i ψ x = x := by
  simp [chartGraphProj, h]

theorem norm_coordsExcept_le (i : Fin d) (v : Vec d) : ‖coordsExcept i v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun k => norm_le_pi_norm v k.1

theorem contDiff_mulVec (Q : Mat d) : ContDiff ℝ ⊤ fun x : Vec d => Q *ᵥ x :=
  (Matrix.toLin' Q).toContinuousLinearMap.contDiff

/-- `‖Dg(p)‖ ≤ d |∇g(p)|` (sup norm against the Euclidean norm of the gradient). -/
theorem norm_fderiv_le_card_mul_euclideanNorm_gradient (g : Vec d → ℝ) (p : Vec d) :
    ‖fderiv ℝ g p‖ ≤ d * euclideanNorm (gradient g p) := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) fun v => ?_
  have hv : v = ∑ k, v k • (Pi.single k 1 : Vec d) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun k _ => ?_
    funext j
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp
  have hsum : fderiv ℝ g p v = ∑ k, v k * gradient g p k := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
    rfl
  rw [hsum, Real.norm_eq_abs]
  calc |∑ k, v k * gradient g p k| ≤ ∑ k, |v k * gradient g p k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin d, ‖v‖ * euclideanNorm (gradient g p) := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        have h1 : |v k| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v k
        exact mul_le_mul h1 (abs_apply_le_euclideanNorm _ k) (abs_nonneg _) (norm_nonneg _)
    _ = d * euclideanNorm (gradient g p) * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem convex_ball' (z : Vec d) (r : ℝ) : Convex ℝ (ball z r) := by
  rcases le_or_gt r 0 with hr | hr
  · have : ball z r = ∅ := by
      ext y
      simp only [ball, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact hr.trans (by unfold euclideanNorm; exact Real.sqrt_nonneg _)
    rw [this]; exact convex_empty
  · rw [ball_eq_euclideanBall z hr]; exact PDE.convex_euclideanBall z r

theorem norm_le_of_mem_ball {x : Vec d} {r : ℝ} (hx : x ∈ ball (0 : Vec d) r) : ‖x‖ < r :=
  (norm_le_euclideanNorm'' x).trans_lt (mem_ball_zero_iff''.1 hx)

/-- A segment from a point of `U` to a point outside `U` meets `∂U`. -/
theorem exists_mem_segment_frontier {U : Set (Vec d)} (hUo : IsOpen U) {x y : Vec d}
    (hx : x ∈ U) (hy : y ∉ U) : ∃ z ∈ segment ℝ x y, z ∈ frontier U := by
  by_contra hcon'
  have hcon : ∀ p ∈ segment ℝ x y, p ∉ frontier U := fun p hp hpf => hcon' ⟨p, hp, hpf⟩
  have hsub : segment ℝ x y ⊆ U ∪ (closure U)ᶜ := fun p hp => by
    by_cases hpU : p ∈ U
    · exact Or.inl hpU
    · refine Or.inr fun hpc => hcon p hp ?_
      rw [frontier, hUo.interior_eq]
      exact ⟨hpc, hpU⟩
  have hy' : y ∈ (closure U)ᶜ := by
    rcases hsub (right_mem_segment ℝ x y) with h | h
    · exact absurd h hy
    · exact h
  obtain ⟨p, -, hpU, hpc⟩ := (convex_segment x y).isPreconnected U (closure U)ᶜ hUo
    isClosed_closure.isOpen_compl hsub ⟨x, left_mem_segment ℝ x y, hx⟩
    ⟨y, right_mem_segment ℝ x y, hy'⟩
  exact hpc (subset_closure hpU)

/-- The frontier of a `C^{1,γ}` domain is a null set: by the layer bound in a chart ball
(`exists_volume_frontier_layer_ball_le`) it is locally null, so null
(`measure_null_of_locally_null`). -/
theorem volume_frontier_eq_zero [NeZero d] {γ₀ : ℝ≥0} {U : Set (Vec d)}
    (hU : IsCkAlphaDomain 1 γ₀ U) : volume (frontier U) = 0 := by
  have hL := isLipschitzDomain_of_isCkAlphaDomain_one hU
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨ρ, C, hρ, hC, h⟩ := exists_volume_frontier_layer_ball_le hL hx
  refine ⟨frontier U ∩ Metric.ball x ρ, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x hρ), ?_⟩
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_) bot_le
  set r : ℝ := min (ρ / 2) (η / (C + 1)) with hrdef
  have hC1 : 0 < C + 1 := by linarith
  have hr : 0 < r := lt_min (by linarith) (div_pos (by exact_mod_cast hη) hC1)
  have hrρ : r < ρ := (min_le_left _ _).trans_lt (by linarith)
  calc volume (frontier U ∩ Metric.ball x ρ)
      ≤ volume {y ∈ Metric.ball x ρ | ∃ w ∈ frontier U, dist y w < r} :=
        measure_mono fun y hy => ⟨hy.2, y, hy.1, by rw [dist_self]; exact hr⟩
    _ ≤ ENNReal.ofReal (C * r) := h r hr hrρ
    _ ≤ 0 + (η : ℝ≥0∞) := by
        rw [zero_add]
        refine ENNReal.ofReal_le_of_le_toReal ?_
        rw [ENNReal.coe_toReal]
        calc C * r ≤ (C + 1) * (η / (C + 1)) :=
              mul_le_mul (by linarith) (min_le_right _ _) hr.le hC1.le
          _ = η := by field_simp

/-- **The chart extension of the boundary data, in a chart ball** (used in
`BoundaryMeyersStatement`). For a chart ball `(Q, i, ψ)` at `0` and
`r₁ > 0` with `|∇ψ| ≤ 1/16` on the ball `B_{r₁}` of horizontal coordinates, the
conclusion of `exists_chartExtension` holds with `T = min ρ (min r₁ ε) / 2` and
`C = 1 + d² (1 + 2d)`. Filled gap (L331-unif). -/
theorem exists_chartExtension_of_chartBall (hd : 1 ≤ d) {γ₀ : ℝ≥0} {U : Set (Vec d)}
    (hU : IsCkAlphaDomain 1 γ₀ U) (h0 : (0 : Vec d) ∈ frontier U)
    {H ρ ε r₁ : ℝ} {Q : Mat d} {i : Fin d} {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
    (hch : IsC1HolderChartBall U γ₀ H 0 ρ Q i ψ ε) (hr₁ : 0 < r₁)
    (hslope₁ : ∀ z ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) r₁, ‖fderiv ℝ ψ z‖ ≤ 1 / 16) :
    ∃ π : Vec d → Vec d, π 0 = 0 ∧ ContDiffOn ℝ 1 π (ball 0 (2 * (min ρ (min r₁ ε) / 2))) ∧
      ∀ t : ℝ, 0 < t → t ≤ min ρ (min r₁ ε) / 2 →
        (∀ x ∈ ball (0 : Vec d) (15 / 16 * t), π x ∈ ball 0 t ∩ frontier U) ∧
        ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
          (∀ x ∈ ball (0 : Vec d) (15 / 16 * t),
            euclideanNorm (gradient (fun y => g (π y)) x) ≤
              (1 + d ^ 2 * (1 + 2 * d)) * euclideanNorm (gradient g (π x))) ∧
          ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
            VanishesOnFrontierWithin (ball 0 t) U (fun x => u x - g x)
                (fun x => G x - gradient g x) →
            VanishesOnFrontierWithin (ball 0 t) U (fun x => u x - g (π x))
                (fun x => G x - gradient (fun y => g (π y)) x) := by
  have : NeZero d := ⟨by omega⟩
  have hz0 : coordsExcept i (Q *ᵥ (0 : Vec d)) = 0 := by rw [Matrix.mulVec_zero]; rfl
  have hψ0 : ψ 0 = 0 := by
    have h := hch.apply_eq hU.1 h0
    rwa [hz0, Matrix.mulVec_zero, Pi.zero_apply] at h
  obtain ⟨hρ, hQ, hmaps, hψC, -, hset⟩ := hch
  rw [hz0] at hmaps hψC
  have hε : 0 < ε := by
    have h0ρ : (0 : Vec d) ∈ ball 0 ρ := mem_ball_zero_iff''.2 (by
      simpa [euclideanNorm, euclideanSq, dot] using hρ)
    exact Metric.pos_of_mem_ball (hmaps h0ρ)
  -- the frontier near `0` is the graph
  have hfr := frontier_inter_eq_graph_of_continuousOn hU.1 (isOpen_ball 0 ρ) hQ
    hψC.1.continuousOn hmaps hset
  -- the slope of `ψ` is at most `1/16` near `0`
  set r : ℝ := min r₁ ε with hrdef
  have hr : 0 < r := lt_min hr₁ hε
  have hrε : Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) r ⊆ Metric.ball 0 ε :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hψdiff : ∀ z ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) r, DifferentiableAt ℝ ψ z :=
    fun z hz => (hψC.1.differentiableOn one_ne_zero).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hrε hz))
  have hslope : ∀ z ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) r, ‖fderiv ℝ ψ z‖ ≤ 1 / 16 :=
    fun z hz => hslope₁ z (Metric.ball_subset_ball (min_le_left _ _) hz)
  have hψL : LipschitzOnWith (Real.toNNReal (1 / 16)) ψ
      (Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) r) := by
    refine (convex_ball _ _).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) hψdiff fun z hz => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by norm_num)]
    exact hslope z hz
  have hψle : ∀ z ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) r, |ψ z| ≤ 1 / 16 * ‖z‖ :=
    fun z hz => by
      have h := hψL.dist_le_mul z hz 0 (Metric.mem_ball_self hr)
      rwa [Real.dist_eq, hψ0, sub_zero, dist_zero_right,
        Real.coe_toNNReal _ (by norm_num)] at h
  -- the scale
  set T : ℝ := min ρ r / 2 with hTdef
  have hT : 0 < T := by positivity
  have h2Tρ : 2 * T ≤ ρ := by rw [hTdef]; linarith [min_le_left ρ r]
  have h2Tr : 2 * T ≤ r := by rw [hTdef]; linarith [min_le_right ρ r]
  set π : Vec d → Vec d := chartGraphProj Q i ψ with hπdef
  set n : Vec d := Qᵀ *ᵥ Pi.single i 1 with hn
  have hnQ := euclideanNorm_mulVec hQ
  have hzr : ∀ x ∈ ball (0 : Vec d) (2 * T), coordsExcept i (Q *ᵥ x) ∈
      Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) r := fun x hx => by
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖coordsExcept i (Q *ᵥ x)‖ ≤ ‖Q *ᵥ x‖ := norm_coordsExcept_le i _
      _ ≤ euclideanNorm (Q *ᵥ x) := norm_le_euclideanNorm'' _
      _ = euclideanNorm x := hnQ x
      _ < 2 * T := mem_ball_zero_iff''.1 hx
      _ ≤ r := h2Tr
  have hball2T : ball (0 : Vec d) (2 * T) ⊆ ball 0 ρ := fun x hx =>
    mem_ball_zero_iff''.2 ((mem_ball_zero_iff''.1 hx).trans_le h2Tρ)
  -- `|π x| ≤ (17/16) |x|`
  have hπnorm : ∀ x ∈ ball (0 : Vec d) (2 * T),
      euclideanNorm (π x) ≤ 17 / 16 * euclideanNorm x := fun x hx => by
    have h1 := euclideanNorm_le_hor_add i (Q *ᵥ π x)
    rw [hnQ, hor_mulVec_chartGraphProj hQ, mulVec_chartGraphProj_apply_self hQ] at h1
    have h2 := euclideanNorm_hor_le i (Q *ᵥ x)
    rw [hnQ] at h2
    have h3 := hψle _ (hzr x hx)
    have h4 : ‖coordsExcept i (Q *ᵥ x)‖ ≤ euclideanNorm x :=
      ((norm_coordsExcept_le i _).trans (norm_le_euclideanNorm'' _)).trans_eq (hnQ x)
    linarith
  -- `π` is `C¹` on `B_{2T}`
  have hπC : ContDiffOn ℝ 1 π (ball 0 (2 * T)) := by
    have hL₂ : ContDiffOn ℝ 1 (fun x : Vec d => coordsExcept i (Q *ᵥ x)) (ball 0 (2 * T)) :=
      ((coordsExceptCLM i).contDiff.comp (contDiff_mulVec Q)).contDiffOn.of_le le_top
    have hψc : ContDiffOn ℝ 1 (fun x : Vec d => ψ (coordsExcept i (Q *ᵥ x))) (ball 0 (2 * T)) :=
      hψC.1.comp hL₂ fun x hx => hrε (hzr x hx)
    have hL₁ : ContDiffOn ℝ 1 (fun x : Vec d => (Q *ᵥ x) i) (ball 0 (2 * T)) :=
      ((contDiff_apply ℝ ℝ i).comp (contDiff_mulVec Q)).contDiffOn.of_le le_top
    exact contDiffOn_id.sub ((hL₁.sub hψc).smul contDiffOn_const)
  have hπdiff : ∀ x ∈ ball (0 : Vec d) (2 * T), DifferentiableAt ℝ π x := fun x hx =>
    (hπC.differentiableOn one_ne_zero).differentiableAt ((isOpen_ball 0 _).mem_nhds hx)
  -- `π` is Lipschitz on `B_{2T}`
  set K : ℝ := 1 + 2 * d with hK
  have hK0 : 0 ≤ K := by positivity
  have hnn : ‖n‖ ≤ 1 := by
    refine (norm_le_euclideanNorm'' n).trans ?_
    rw [hn, ← hnQ, mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ, euclideanNorm_single,
      abs_one]
  have hπL : ∀ x ∈ ball (0 : Vec d) (2 * T), ∀ y ∈ ball (0 : Vec d) (2 * T),
      dist (π x) (π y) ≤ K * dist x y := fun x hx y hy => by
    have hQv : ∀ v : Vec d, ‖Q *ᵥ v‖ ≤ d * ‖v‖ := fun v =>
      ((norm_le_euclideanNorm'' _).trans_eq (hnQ v)).trans (euclideanNorm_le_mul_norm v)
    have he : π x - π y = (x - y) - ((Q *ᵥ (x - y)) i -
        (ψ (coordsExcept i (Q *ᵥ x)) - ψ (coordsExcept i (Q *ᵥ y)))) • n := by
      simp only [hπdef, chartGraphProj, Matrix.mulVec_sub, Pi.sub_apply, ← hn]
      rw [sub_sub_sub_comm, ← sub_smul]
      congr 2
      ring
    have hψxy := hψL.dist_le_mul _ (hzr x hx) _ (hzr y hy)
    have hsubc : coordsExcept i (Q *ᵥ x) - coordsExcept i (Q *ᵥ y) =
        coordsExcept i (Q *ᵥ (x - y)) := by
      rw [Matrix.mulVec_sub]; rfl
    rw [Real.dist_eq, Real.coe_toNNReal _ (by norm_num), dist_eq_norm, hsubc] at hψxy
    have hi : |(Q *ᵥ (x - y)) i| ≤ d * ‖x - y‖ := by
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans (hQv _)
    have hc : ‖coordsExcept i (Q *ᵥ (x - y))‖ ≤ d * ‖x - y‖ :=
      (norm_coordsExcept_le i _).trans (hQv _)
    rw [dist_eq_norm, dist_eq_norm, he]
    calc ‖(x - y) - ((Q *ᵥ (x - y)) i - (ψ (coordsExcept i (Q *ᵥ x)) -
          ψ (coordsExcept i (Q *ᵥ y)))) • n‖
        ≤ ‖x - y‖ + |(Q *ᵥ (x - y)) i - (ψ (coordsExcept i (Q *ᵥ x)) -
          ψ (coordsExcept i (Q *ᵥ y)))| * ‖n‖ := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖x - y‖ + (d * ‖x - y‖ + 1 / 16 * (d * ‖x - y‖)) * 1 := by
          gcongr
          refine (abs_sub _ _).trans (add_le_add hi (hψxy.trans ?_))
          exact mul_le_mul_of_nonneg_left hc (by norm_num)
      _ ≤ K * ‖x - y‖ := by
          rw [hK]; nlinarith [norm_nonneg (x - y), (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hπfd : ∀ x ∈ ball (0 : Vec d) (2 * T), ‖fderiv ℝ π x‖ ≤ K := fun x hx => by
    have hLip : LipschitzOnWith (Real.toNNReal K) π (ball 0 (2 * T)) :=
      LipschitzOnWith.of_dist_le_mul fun a ha b hb => by
        rw [Real.coe_toNNReal _ hK0]; exact hπL a ha b hb
    have h := norm_fderiv_le_of_lipschitzOn ℝ ((isOpen_ball 0 _).mem_nhds hx) hLip
    rwa [Real.coe_toNNReal _ hK0] at h
  -- points of the graph in `B_ρ` are boundary points, and conversely
  have hgraph : ∀ z, z ∈ ball (0 : Vec d) ρ →
      (z ∈ frontier U ↔ (Q *ᵥ z) i = ψ (coordsExcept i (Q *ᵥ z))) := fun z hz => by
    constructor
    · intro hzf
      have h : z ∈ frontier U ∩ ball 0 ρ := ⟨hzf, hz⟩
      rw [hfr] at h
      exact h.2
    · intro hzg
      have h : z ∈ {y ∈ ball (0 : Vec d) ρ | (Q *ᵥ y) i = ψ (coordsExcept i (Q *ᵥ y))} :=
        ⟨hz, hzg⟩
      rw [← hfr] at h
      exact h.1
  have hπfix : ∀ z ∈ ball (0 : Vec d) ρ, z ∈ frontier U → π z = z := fun z hz hzf =>
    chartGraphProj_eq_self ((hgraph z hz).1 hzf)
  refine ⟨π, ?_, hπC, fun t ht htT => ?_⟩
  · refine chartGraphProj_eq_self ?_
    rw [hz0, hψ0, Matrix.mulVec_zero]
    rfl
  have htB : ball (0 : Vec d) t ⊆ ball 0 (2 * T) := fun x hx =>
    mem_ball_zero_iff''.2 ((mem_ball_zero_iff''.1 hx).trans_le (by linarith))
  -- `π(B_{15t/16}) ⊆ B_t ∩ ∂U`
  have hπmem : ∀ x ∈ ball (0 : Vec d) (15 / 16 * t), π x ∈ ball 0 t ∩ frontier U := by
    intro x hx
    have hx2 : x ∈ ball (0 : Vec d) (2 * T) :=
      mem_ball_zero_iff''.2 ((mem_ball_zero_iff''.1 hx).trans_le (by linarith))
    have hxt : euclideanNorm (π x) < t := by
      have h1 := hπnorm x hx2
      have h2 := mem_ball_zero_iff''.1 hx
      nlinarith
    have hπt : π x ∈ ball (0 : Vec d) t := mem_ball_zero_iff''.2 hxt
    refine ⟨hπt, (hgraph _ (hball2T (htB hπt))).2 ?_⟩
    rw [hπdef, mulVec_chartGraphProj_apply_self hQ, coordsExcept_mulVec_chartGraphProj hQ]
  refine ⟨hπmem, fun g hg => ⟨?_, ?_⟩⟩
  · -- the gradient bound
    intro x hx
    have hx2 : x ∈ ball (0 : Vec d) (2 * T) :=
      mem_ball_zero_iff''.2 ((mem_ball_zero_iff''.1 hx).trans_le (by linarith))
    have hgd : DifferentiableAt ℝ g (π x) := hg.differentiable one_ne_zero _
    have hgn : 0 ≤ euclideanNorm (gradient g (π x)) := by
      unfold euclideanNorm; exact Real.sqrt_nonneg _
    have hdK : 0 ≤ d * euclideanNorm (gradient g (π x)) * K := by positivity
    have hchain : fderiv ℝ (fun y => g (π y)) x = (fderiv ℝ g (π x)).comp (fderiv ℝ π x) :=
      fderiv_comp x hgd (hπdiff x hx2)
    have hop : ‖fderiv ℝ (fun y => g (π y)) x‖ ≤ d * euclideanNorm (gradient g (π x)) * K := by
      rw [hchain]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
        (norm_fderiv_le_card_mul_euclideanNorm_gradient g _) (hπfd x hx2) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hgn))
    have hcomp : ‖gradient (fun y => g (π y)) x‖ ≤ d * euclideanNorm (gradient g (π x)) * K := by
      refine (pi_norm_le_iff_of_nonneg hdK).2 fun k => ?_
      refine ((fderiv ℝ (fun y => g (π y)) x).le_opNorm _).trans ?_
      have hk : ‖unitVector k‖ ≤ (1 : ℝ) := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
        simp only [unitVector, Pi.single_apply]
        split_ifs <;> simp
      exact (mul_le_mul hop hk (norm_nonneg _) hdK).trans_eq (mul_one _)
    have he := euclideanNorm_le_mul_norm (gradient (fun y => g (π y)) x)
    calc euclideanNorm (gradient (fun y => g (π y)) x)
        ≤ d * (d * euclideanNorm (gradient g (π x)) * K) :=
          he.trans (mul_le_mul_of_nonneg_left hcomp (by positivity))
      _ ≤ (1 + d ^ 2 * K) * euclideanNorm (gradient g (π x)) := by nlinarith
  · -- the boundary condition for `g̃`
    intro u G hug
    set φ : Vec d → ℝ := fun x => g x - g (π x) with hφ
    -- `g` is Lipschitz on the closed cube of half-side `2T`
    set S : Set (Vec d) := Metric.closedBall 0 (2 * T)
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec d) (2 * T)).exists_bound_of_continuousOn
      ((hg.continuous_fderiv one_ne_zero).continuousOn (s := S))
    have hgL : LipschitzOnWith (Real.toNNReal M) g S := by
      refine (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
        (fun x _ => hg.differentiable one_ne_zero x) fun x hx => ?_
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      exact (hM x hx).trans (Real.le_coe_toNNReal M)
    have hBS : ∀ x ∈ ball (0 : Vec d) (2 * T), x ∈ S := fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (norm_le_of_mem_ball hx).le
    have hπS : ∀ x ∈ ball (0 : Vec d) t, π x ∈ S := fun x hx => by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (norm_le_euclideanNorm'' _).trans ((hπnorm x (htB hx)).trans ?_)
      have := mem_ball_zero_iff''.1 hx
      nlinarith
    set L : ℝ := (Real.toNNReal M : ℝ) * (1 + K) with hL
    have hL0 : 0 ≤ L := by positivity
    have hφL : ∀ x ∈ ball (0 : Vec d) t, ∀ y ∈ ball (0 : Vec d) t, |φ x - φ y| ≤ L * dist x y :=
      fun x hx y hy => by
        have h1 := hgL.dist_le_mul x (hBS x (htB hx)) y (hBS y (htB hy))
        have h2 := hgL.dist_le_mul _ (hπS x hx) _ (hπS y hy)
        have h3 := hπL x (htB hx) y (htB hy)
        rw [Real.dist_eq] at h1 h2
        have hM0 : (0 : ℝ) ≤ Real.toNNReal M := NNReal.coe_nonneg _
        calc |φ x - φ y| = |(g x - g y) - (g (π x) - g (π y))| := by simp only [hφ]; ring_nf
          _ ≤ |g x - g y| + |g (π x) - g (π y)| := abs_sub _ _
          _ ≤ Real.toNNReal M * dist x y + Real.toNNReal M * (K * dist x y) :=
              add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left h3 hM0))
          _ = L * dist x y := by rw [hL]; ring
    have hφ0 : ∀ z ∈ ball (0 : Vec d) t, z ∈ frontier U → φ z = 0 := fun z hz hzf => by
      simp only [hφ, hπfix z (hball2T (htB hz)) hzf, sub_self]
    have hcross : ∀ x ∈ ball (0 : Vec d) t, x ∈ U → ∀ y ∈ ball (0 : Vec d) t, y ∉ U →
        |φ x| ≤ L * dist x y := fun x hx hxU y hy hyU => by
      obtain ⟨z, hzs, hzf⟩ := exists_mem_segment_frontier hU.1 hxU hyU
      have hzb : z ∈ ball (0 : Vec d) t := (convex_ball' 0 t).segment_subset hx hy hzs
      have h := hφL x hx z hzb
      rw [hφ0 z hzb hzf, sub_zero] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hL0)
      rw [← dist_add_dist_of_mem_segment hzs]
      exact le_add_of_nonneg_right dist_nonneg
    -- the zero extension `w = 1_U φ` is Lipschitz on `B_t`
    set w : Vec d → ℝ := U.indicator φ with hw
    have hwL : LipschitzOnWith (Real.toNNReal L) w (ball 0 t) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.coe_toNNReal _ hL0, Real.dist_eq]
      by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
      · rw [hw, indicator_of_mem hxU, indicator_of_mem hyU]; exact hφL x hx y hy
      · rw [hw, indicator_of_mem hxU, indicator_of_notMem hyU, sub_zero]
        exact hcross x hx hxU y hy hyU
      · rw [hw, indicator_of_notMem hxU, indicator_of_mem hyU, zero_sub, abs_neg, dist_comm]
        exact hcross y hy hyU x hx hxU
      · rw [hw, indicator_of_notMem hxU, indicator_of_notMem hyU, sub_zero, abs_zero]
        positivity
    obtain ⟨c, hc, hcw⟩ := hwL.extend_real
    have hcg := LipschitzWith.hasWeakGradient_lineDerivGradient hc (ball (0 : Vec d) t)
    -- the derivative of `c` off `∂U`
    have hfrnull : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) t)), x ∉ frontier U :=
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (volume_frontier_eq_zero hU))
    have hgrad : lineDerivGradient c =ᵐ[volume.restrict (ball (0 : Vec d) t)]
        U.indicator (fun x => gradient g x - gradient (fun y => g (π y)) x) := by
      filter_upwards [hfrnull, ae_restrict_mem (isOpen_ball (0 : Vec d) t).measurableSet]
        with x hxf hxb
      funext k
      by_cases hxU : x ∈ U
      · have hev : c =ᶠ[𝓝 x] φ := by
          filter_upwards [(hU.1.inter (isOpen_ball 0 t)).mem_nhds ⟨hxU, hxb⟩] with y hy
          rw [← hcw hy.2, hw, indicator_of_mem hy.1]
        have hgπ : DifferentiableAt ℝ (fun y => g (π y)) x :=
          (hg.differentiable one_ne_zero _).comp x (hπdiff x (htB hxb))
        have hφd : DifferentiableAt ℝ φ x := (hg.differentiable one_ne_zero x).sub hgπ
        rw [indicator_of_mem hxU, lineDerivGradient, hev.lineDeriv_eq, hφd.lineDeriv_eq_fderiv,
          hφ, fderiv_fun_sub (hg.differentiable one_ne_zero x) hgπ]
        rfl
      · have hxc : x ∉ closure U := fun h => hxf ⟨h, by rwa [hU.1.interior_eq]⟩
        have hev : c =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_closure.isOpen_compl.inter (isOpen_ball 0 t)).mem_nhds
            ⟨hxc, hxb⟩] with y hy
          rw [← hcw hy.2, hw, indicator_of_notMem fun h => hy.1 (subset_closure h)]
        rw [indicator_of_notMem hxU, lineDerivGradient, hev.lineDeriv_eq,
          (differentiableAt_const (0 : ℝ)).lineDeriv_eq_fderiv, fderiv_const_apply]
        rfl
    have hφw : HasWeakGradient (ball 0 t) (U.indicator φ)
        (U.indicator fun x => gradient g x - gradient (fun y => g (π y)) x) :=
      hcg.congr_ae ((ae_restrict_mem (isOpen_ball (0 : Vec d) t).measurableSet).mono
        fun x hx => (hcw hx).symm) hgrad
    have hsum := hasWeakGradient_add hug hφw
    refine hsum.congr_ae (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · by_cases hxU : x ∈ U
      · simp only [indicator_of_mem hxU, hφ]; ring
      · simp only [indicator_of_notMem hxU, add_zero]
    · by_cases hxU : x ∈ U
      · simp only [indicator_of_mem hxU]
        funext k
        simp only [Pi.add_apply, Pi.sub_apply]
        ring
      · simp only [indicator_of_notMem hxU, add_zero]

/-- **The chart extension of the boundary data** (used in `BoundaryMeyersStatement`). Filled gap (L331-unif). -/
theorem exists_chartExtension (hd : 1 ≤ d) {γ₀ : ℝ≥0} {U : Set (Vec d)}
    (hU : IsCkAlphaDomain 1 γ₀ U) (h0 : (0 : Vec d) ∈ frontier U) :
    ∃ (T C : ℝ) (π : Vec d → Vec d), 0 < T ∧ 0 < C ∧ π 0 = 0 ∧
      ContDiffOn ℝ 1 π (ball 0 (2 * T)) ∧
      ∀ t : ℝ, 0 < t → t ≤ T →
        (∀ x ∈ ball (0 : Vec d) (15 / 16 * t), π x ∈ ball 0 t ∩ frontier U) ∧
        ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
          (∀ x ∈ ball (0 : Vec d) (15 / 16 * t),
            euclideanNorm (gradient (fun y => g (π y)) x) ≤
              C * euclideanNorm (gradient g (π x))) ∧
          ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
            VanishesOnFrontierWithin (ball 0 t) U (fun x => u x - g x)
                (fun x => G x - gradient g x) →
            VanishesOnFrontierWithin (ball 0 t) U (fun x => u x - g (π x))
                (fun x => G x - gradient (fun y => g (π y)) x) := by
  obtain ⟨H, ρ, ε, Q, i, ψ, -, hch, hD⟩ := exists_c1HolderChartBall_fderiv_eq_zero hU h0
  obtain ⟨hε, r₁, hr₁, hr₁c⟩ := hch.exists_slope_radius (c := 1 / 16) (by norm_num)
  obtain ⟨π, hπ0, hπC, hπ⟩ := exists_chartExtension_of_chartBall hd hU h0 hch hr₁
    fun z hz => by simpa [hD] using (hr₁c z hz).le
  exact ⟨_, _, π, div_pos (lt_min hch.1 (lt_min hr₁ hε)) two_pos, by positivity, hπ0, hπC, hπ⟩

end Lemma331DataExtension

end QSH
