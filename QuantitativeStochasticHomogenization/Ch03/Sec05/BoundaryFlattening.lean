import QuantitativeStochasticHomogenization.Ch03.Sec05.BoundaryChartNormal
import QuantitativeStochasticHomogenization.AppB.C11FlatteningH2
import QuantitativeStochasticHomogenization.AppC.VitaliCovering

/-!
# The flattened problem at a boundary point (proof of Lemma 3.29, Step 2)

Armstrong–Kuusi–Mourrat, proof of Lemma 3.29, Steps 1-2 (AKM 7531-7563): with `ũ = u ∘ Φ⁻¹` and
`g̃ = g ∘ Φ⁻¹`, "`ũ` satisfies the equation `∇_y · b(y)∇_y ũ(y) = 0` in `E_r`", with the
transformed coefficient `b` (`flattenedCoefficient`, `b = (DΦ a DΦᵀ) ∘ Φ⁻¹`, whose entries are
the printed `b_{ij}` when the chart is `Q = Id`, `i = d`), and
"`‖b(·) − a‖_{L^∞(E_r)} ⩽ C r^γ [∇ψ]_{C^{0,γ}(E_r)}`" (3.126), and
"`‖∇g̃‖_{L^∞(B_r)} ⩽ C r^γ [∇g]_{C^{0,γ}}`" (3.127).

All statements are for a chart ball `(Q, i, ψ)` centred at `0 ∈ ∂U` with `∇ψ(0) = 0`
(`exists_c1HolderChartBall_fderiv_eq_zero`), `Φ = chartFlatten Q i ψ`, `Ψ = Φ⁻¹ = chartUnflatten`.

* `IsC1HolderChartBall.chartUnflatten_mem_iff`, `preimage_chartUnflatten_ball_inter`: the
  boundary is flat in the new coordinates, `Φ(B_r ∩ U) = Ψ⁻¹(B_r) ∩ {y_i > 0}`.
* `abs_flattenedCoefficient_sub_le_of_chartBall` (3.126): the entries of `b(y) − Q a(Ψ(y)) Qᵀ`
  are at most `2 d² Λ (1 + d H r^γ) d H r^γ` when `Ψ(y) ∈ B_r` (the book's `a` is `Q a Qᵀ` in the
  chart coordinates).
* `euclideanNorm_gradient_comp_chartUnflatten_le` (3.127): with `∇g(0) = 0` (the book's
  reduction "we may assume `g(0) = 0` and `∇g(0) = 0`") and `[∇g]_{C^{0,γ}} ≤ H_g`,
  `|∇g̃(y)| ≤ √(2(1 + d (Hρ^γ)²)) H_g r^γ` when `Ψ(y) ∈ B_r`. Here `g` is `C¹` on `ℝ^d` (as in
  the statement of Theorem 3.26), so `g̃ = g ∘ Ψ` is already defined on the whole flattened ball and
  the extension of the print is `g ∘ Ψ` itself.
* `IsC1HolderChartBall.H1_comp_chartUnflatten`, `IsC1HolderChartBall.flattened_equation`: the
  `H¹` change of variables and the equation `−∇·(b∇ũ) = 0` on `Φ(B_r ∩ U)`.
-/

open MeasureTheory Set
open scoped Matrix NNReal

noncomputable section

namespace QSH

variable {d : ℕ} {U : Set (Vec d)} {α : ℝ≥0} {H ρ ε : ℝ} {Q : Mat d} {i : Fin d}
  {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}

private theorem coordsExcept_mulVec_zero' (Q : Mat d) (i : Fin d) :
    coordsExcept i (Q *ᵥ (0 : Vec d)) = 0 := by
  rw [Matrix.mulVec_zero]; rfl

private theorem ball_subset_ball' {r ρ : ℝ} (hr : r ≤ ρ) : ball (0 : Vec d) r ⊆ ball 0 ρ :=
  fun x hx => by
    show euclideanNorm (x - 0) < ρ
    exact lt_of_lt_of_le hx hr

/-! ## The boundary is flat in the new coordinates -/

/-- In the chart coordinates `U` is the upper half space: for `Ψ(y) ∈ B_ρ`,
`Ψ(y) ∈ U ↔ y_i > 0`. -/
theorem IsC1HolderChartBall.chartUnflatten_mem_iff (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε)
    {y : Vec d} (hy : chartUnflatten Q i ψ y ∈ ball (0 : Vec d) ρ) :
    chartUnflatten Q i ψ y ∈ U ↔ 0 < y i := by
  have hQx : Q *ᵥ chartUnflatten Q i ψ y = chartShear i ψ y := by
    rw [chartUnflatten, mulVec_transpose_mulVec_of_mem_orthogonalGroup h.2.1]
  have hset := Set.ext_iff.1 h.2.2.2.2.2 (chartUnflatten Q i ψ y)
  simp only [mem_inter_iff] at hset
  have hi : chartShear i ψ y i = y i + ψ (coordsExcept i y) := by simp [chartShear]
  constructor
  · intro hU
    have h1 := (hset.1 ⟨hU, hy⟩).2
    rw [hQx, coordsExcept_chartShear, hi] at h1
    linarith
  · intro hpos
    have h2 : ψ (coordsExcept i (Q *ᵥ chartUnflatten Q i ψ y)) <
        (Q *ᵥ chartUnflatten Q i ψ y) i := by
      rw [hQx, coordsExcept_chartShear, hi]
      linarith
    exact (hset.2 ⟨hy, h2⟩).1

/-- **`Φ(B_r ∩ U) = Ψ⁻¹(B_r) ∩ {y_i > 0}`** for `r ≤ ρ`: the boundary `B_r ∩ ∂U` is flattened to
the hyperplane `{y_i = 0}` (the book's `E_r^0`). -/
theorem IsC1HolderChartBall.preimage_chartUnflatten_ball_inter
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) {r : ℝ} (hr : r ≤ ρ) :
    chartUnflatten Q i ψ ⁻¹' (ball (0 : Vec d) r ∩ U) =
      chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) r ∩ {y | 0 < y i} := by
  ext y
  constructor
  · rintro ⟨hyr, hyU⟩
    exact ⟨hyr, (h.chartUnflatten_mem_iff (ball_subset_ball' hr hyr)).1 hyU⟩
  · rintro ⟨hyr, hpos⟩
    exact ⟨hyr, (h.chartUnflatten_mem_iff (ball_subset_ball' hr hyr)).2 hpos⟩

/-! ## (3.126): the transformed coefficient is close to the rotated one -/

/-- **(3.126)**: for a chart ball centred at `0 ∈ ∂U` with `∇ψ(0) = 0`, a coefficient field `A`
with entries bounded by `Λ`, `r ≤ ρ` and `Ψ(y) ∈ B_r`, every entry of
`b(y) − Q A(Ψ(y)) Qᵀ` is at most `2 d² Λ (1 + d H r^γ) (d H r^γ)`, where
`b = flattenedCoefficient Q i ψ A`. -/
theorem abs_flattenedCoefficient_sub_le_of_chartBall
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H) (hD : fderiv ℝ ψ 0 = 0)
    {A : Vec d → Mat d} {Λ : ℝ} (hA : ∀ x a c, |A x a c| ≤ Λ) {r : ℝ} (hr : r ≤ ρ) {y : Vec d}
    (hy : chartUnflatten Q i ψ y ∈ ball (0 : Vec d) r) (a c : Fin d) :
    |flattenedCoefficient Q i ψ A y a c - (Q * A (chartUnflatten Q i ψ y) * Qᵀ) a c| ≤
      2 * d ^ 2 * Λ * (1 + d * (H * r ^ (α : ℝ))) * (d * (H * r ^ (α : ℝ))) := by
  set x := chartUnflatten Q i ψ y with hx
  set η := H * r ^ (α : ℝ) with hη
  have hr0 : 0 ≤ r := by
    have : 0 ≤ euclideanNorm (x - 0) := Real.sqrt_nonneg _
    exact this.trans (le_of_lt hy)
  have hη0 : 0 ≤ η := mul_nonneg hH0 (Real.rpow_nonneg hr0 _)
  set S := shearMatrix i (fun z => -ψ z) (Q *ᵥ x) with hS
  have hSb : ∀ a b, |S a b - (1 : Mat d) a b| ≤ η := fun a b =>
    h.abs_shearMatrix_sub_one_le hH0 hD hr hy a b
  have hP : chartFlattenJacobian Q i ψ y = S * Q := (chartFlattenJacobian_eq h.2.1 i ψ y).symm
  have hQ1 := abs_entry_le_one_of_mem_orthogonalGroup h.2.1
  have hdiff : ∀ a c, |(S * Q) a c - Q a c| ≤ d * η := by
    intro a c
    have e : (S * Q) a c - Q a c = ∑ m, (S a m - (1 : Mat d) a m) * Q m c := by
      simp only [Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul,
        one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [e]
    calc |∑ m, (S a m - (1 : Mat d) a m) * Q m c|
        ≤ ∑ m, |(S a m - (1 : Mat d) a m) * Q m c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m : Fin d, η := Finset.sum_le_sum fun m _ => by
          rw [abs_mul]
          calc |S a m - (1 : Mat d) a m| * |Q m c| ≤ η * 1 :=
                mul_le_mul (hSb a m) (hQ1 m c) (abs_nonneg _) hη0
            _ = η := mul_one η
      _ = d * η := by simp
  have hdη : 0 ≤ (d : ℝ) * η := mul_nonneg (Nat.cast_nonneg d) hη0
  have hK : ∀ a c, |(S * Q) a c| ≤ 1 + d * η := fun a c => by
    have h1 := abs_add_le ((S * Q) a c - Q a c) (Q a c)
    rw [sub_add_cancel] at h1
    linarith [hdiff a c, hQ1 a c]
  have hQK : ∀ a c, |Q a c| ≤ 1 + d * η := fun a c => by linarith [hQ1 a c]
  have := abs_mul_mul_transpose_sub_le (P := S * Q) (P' := Q) (A := A x) hK hQK hdiff (hA x) a c
  rw [flattenedCoefficient, hP]
  exact this

/-- The slopes of `ψ` on the chart ball `B_ε(0)` are at most `H ε^γ` (`∇ψ(0) = 0`). -/
theorem IsC1HolderChartBall.abs_shearSlope_le (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε)
    (hH0 : 0 ≤ H) (hD : fderiv ℝ ψ 0 = 0) (k : Fin d) :
    ∀ p ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε,
      |shearSlope i ψ k p| ≤ H * ε ^ (α : ℝ) := by
  have hHol := h.2.2.2.2.1
  rw [coordsExcept_mulVec_zero'] at hHol
  have hnf : ∀ q ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε,
      ‖fderiv ℝ ψ q‖ ≤ H * ε ^ (α : ℝ) := fun q hq => by
    refine (norm_fderiv_le_of_holder_fderiv (Metric.mem_ball_self
      (lt_of_le_of_lt (norm_nonneg _) (mem_ball_zero_iff.1 hq))) hq hHol hD).trans ?_
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
      (mem_ball_zero_iff.1 hq).le α.2) hH0
  exact fun p hp => abs_shearSlope_le_of_norm_fderiv_le hnf k p hp

/-! ## (3.127): the gradient of the transformed boundary data -/

/-- **(3.127)**: for a chart ball centred at `0 ∈ ∂U` with `∇ψ(0) = 0`, `g` differentiable on
`B_ρ` with `∇g(0) = 0` and `|∇g(x) − ∇g(0)| ≤ H_g |x|^γ` on `B_ρ`, `r ≤ ρ` and `Ψ(y) ∈ B_r`:
`|∇(g ∘ Ψ)(y)| ≤ √(2(1 + d (H ε^γ)²)) H_g r^γ`. -/
theorem euclideanNorm_gradient_comp_chartUnflatten_le
    (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε) (hH0 : 0 ≤ H) (hD : fderiv ℝ ψ 0 = 0)
    {g : Vec d → ℝ} {Hg : ℝ} (hHg : 0 ≤ Hg) (hg0 : gradient g 0 = 0)
    (hgd : ∀ x ∈ ball (0 : Vec d) ρ, DifferentiableAt ℝ g x)
    (hgH : ∀ x ∈ ball (0 : Vec d) ρ,
      euclideanNorm (gradient g x - gradient g 0) ≤ Hg * euclideanNorm x ^ (α : ℝ))
    {r : ℝ} (hr : r ≤ ρ) {y : Vec d} (hy : chartUnflatten Q i ψ y ∈ ball (0 : Vec d) r) :
    euclideanNorm (gradient (fun z => g (chartUnflatten Q i ψ z)) y) ≤
      Real.sqrt (2 * (1 + d * (H * ε ^ (α : ℝ)) ^ 2)) * (Hg * r ^ (α : ℝ)) := by
  set x := chartUnflatten Q i ψ y with hx
  have hxρ : x ∈ ball (0 : Vec d) ρ := ball_subset_ball' hr hy
  have hxr : euclideanNorm x < r := by
    have : euclideanNorm (x - 0) < r := hy
    rwa [sub_zero] at this
  have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans hxr.le
  -- the horizontal coordinates of `y` lie in the chart ball `B_ε(0)`
  have hy' : coordsExcept i y ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε := by
    have h1 : coordsExcept i (Q *ᵥ x) ∈ Metric.ball (coordsExcept i (Q *ᵥ (0 : Vec d))) ε :=
      h.2.2.1 hxρ
    rw [coordsExcept_mulVec_zero', hx, coordsExcept_mulVec_chartUnflatten h.2.1] at h1
    exact h1
  have hψd : DifferentiableAt ℝ ψ (coordsExcept i y) := by
    have := h.differentiableOn
    rw [coordsExcept_mulVec_zero'] at this
    exact this.differentiableAt (Metric.isOpen_ball.mem_nhds hy')
  have hΨ := hasFDerivAt_chartUnflatten Q hψd
  rw [gradient_comp_of_hasFDerivAt (hgd x hxρ) hΨ]
  have hM : ∀ k, |shearSlope i ψ k (coordsExcept i y)| ≤ H * ε ^ (α : ℝ) := fun k =>
    h.abs_shearSlope_le hH0 hD k _ hy'
  have hsq := euclideanSq_chartUnflattenJacobian_transpose_mulVec_le h.2.1 hM (gradient g x)
  -- the gradient of `g` at `Ψ(y)`
  have hgx : euclideanNorm (gradient g x) ≤ Hg * r ^ (α : ℝ) := by
    have h1 := hgH x hxρ
    rw [hg0, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Real.sqrt_nonneg _) hxr.le α.2) hHg)
  have hB0 : 0 ≤ Hg * r ^ (α : ℝ) := mul_nonneg hHg (Real.rpow_nonneg hr0 _)
  have hgsq : euclideanSq (gradient g x) ≤ (Hg * r ^ (α : ℝ)) ^ 2 := by
    have e : euclideanSq (gradient g x) = euclideanNorm (gradient g x) ^ 2 :=
      (Real.sq_sqrt (euclideanSq_nonneg_flat _)).symm
    rw [e]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hgx 2
  have hc0 : 0 ≤ 2 * (1 + d * (H * ε ^ (α : ℝ)) ^ 2) := by positivity
  unfold euclideanNorm
  calc Real.sqrt (euclideanSq ((Qᵀ * shearMatrix i ψ y)ᵀ *ᵥ gradient g x))
      ≤ Real.sqrt (2 * (1 + d * (H * ε ^ (α : ℝ)) ^ 2) * (Hg * r ^ (α : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt (hsq.trans (mul_le_mul_of_nonneg_left hgsq hc0))
    _ = _ := by rw [Real.sqrt_mul hc0, Real.sqrt_sq hB0]

/-! ## The `H¹` change of variables and the flattened equation -/

/-- **The flattened equation** (proof of Lemma 3.29, Step 2): if `−∇·(A∇u) = 0` in `B_r ∩ U`
(`r ≤ ρ`) with `∇u = G`, then `ũ = u ∘ Ψ` has weak gradient `G̃ = DΨᵀ (G ∘ Ψ)` on
`Φ(B_r ∩ U) = Ψ⁻¹(B_r) ∩ {y_i > 0}` and `−∇·(b∇ũ) = 0` there, `b = flattenedCoefficient Q i ψ A`. -/
theorem IsC1HolderChartBall.flattened_equation (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε)
    (hUo : IsOpen U) {r : ℝ} (hr : r ≤ ρ) {A : Vec d → Mat d} {u : Vec d → ℝ}
    {G : Vec d → Vec d} (hu : HasWeakGradient (ball 0 r ∩ U) u G)
    (hdiv : HasWeakDivergence (ball 0 r ∩ U) (fun x => A x *ᵥ G x) (fun _ => 0)) :
    HasWeakGradient (chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) r ∩ {y | 0 < y i})
        (fun y => u (chartUnflatten Q i ψ y))
        (fun y => (chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ G (chartUnflatten Q i ψ y)) ∧
      HasWeakDivergence (chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) r ∩ {y | 0 < y i})
        (fun y => flattenedCoefficient Q i ψ A y *ᵥ
          ((chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ G (chartUnflatten Q i ψ y))) (fun _ => 0) := by
  have hW : IsOpen (Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε) := Metric.isOpen_ball
  have hψ : ContDiffOn ℝ 1 ψ (Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε) := by
    have := h.2.2.2.1.1
    rw [coordsExcept_mulVec_zero'] at this
    exact_mod_cast this
  have hV : IsOpen (ball (0 : Vec d) r ∩ U) := (isOpen_ball_vitali 0 r).inter hUo
  have hVW : ball (0 : Vec d) r ∩ U ⊆ chartDomain Q i (Metric.ball 0 ε) := fun x hx => by
    have h1 : coordsExcept i (Q *ᵥ x) ∈ Metric.ball (coordsExcept i (Q *ᵥ (0 : Vec d))) ε :=
      h.2.2.1 (ball_subset_ball' hr hx.1)
    rw [coordsExcept_mulVec_zero'] at h1
    exact h1
  rw [← h.preimage_chartUnflatten_ball_inter hr]
  refine ⟨?_, ?_⟩
  · exact hu.comp_chartUnflatten h.2.1 hW hψ hV hVW
  · exact hdiv.comp_chartUnflatten_mulVec h.2.1 hW hψ hV hVW

/-- **The `H¹` change of variables** on the chart ball: `u ∈ L²(B_r ∩ U)` gives
`ũ = u ∘ Ψ ∈ L²(Φ(B_r ∩ U))` (`Ψ` preserves volume). -/
theorem IsC1HolderChartBall.memLp_comp_chartUnflatten (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε)
    (hUo : IsOpen U) {r : ℝ} (hr : r ≤ ρ) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (ball 0 r ∩ U))) :
    MemLp (fun y => u (chartUnflatten Q i ψ y)) 2
      (volume.restrict (chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) r ∩ {y | 0 < y i})) := by
  have hψd : DifferentiableOn ℝ ψ (Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε) := by
    have := h.differentiableOn
    rwa [coordsExcept_mulVec_zero'] at this
  have hV : MeasurableSet (ball (0 : Vec d) r ∩ U) :=
    ((isOpen_ball_vitali 0 r).inter hUo).measurableSet
  have hVW : ball (0 : Vec d) r ∩ U ⊆ chartDomain Q i (Metric.ball 0 ε) := fun x hx => by
    have h1 : coordsExcept i (Q *ᵥ x) ∈ Metric.ball (coordsExcept i (Q *ᵥ (0 : Vec d))) ε :=
      h.2.2.1 (ball_subset_ball' hr hx.1)
    rw [coordsExcept_mulVec_zero'] at h1
    exact h1
  rw [← h.preimage_chartUnflatten_ball_inter hr]
  have hmap := map_restrict_preimage_chartUnflatten h.2.1 Metric.isOpen_ball hψd hV hVW
  have hm := aemeasurable_chartUnflatten h.2.1 Metric.isOpen_ball hψd hV hVW
  rw [← hmap] at hu
  exact hu.comp_of_map hm

/-- **The `H¹` change of variables** on the chart ball: `u ∈ H¹(B_r ∩ U)` with gradient `G`
gives `ũ = u ∘ Ψ ∈ H¹(Φ(B_r ∩ U))` with gradient `DΨᵀ (G ∘ Ψ)` (`Ψ` preserves volume and
`DΨ` is bounded, the slopes of `ψ` being at most `H ε^γ`). -/
theorem IsC1HolderChartBall.H1_comp_chartUnflatten (h : IsC1HolderChartBall U α H 0 ρ Q i ψ ε)
    (hH0 : 0 ≤ H) (hD : fderiv ℝ ψ 0 = 0) (hUo : IsOpen U) {r : ℝ} (hr : r ≤ ρ)
    {u : Vec d → ℝ} {G : Vec d → Vec d} (hu : H1 (ball 0 r ∩ U) u G) :
    H1 (chartUnflatten Q i ψ ⁻¹' ball (0 : Vec d) r ∩ {y | 0 < y i})
      (fun y => u (chartUnflatten Q i ψ y))
      (fun y => (chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ G (chartUnflatten Q i ψ y)) := by
  have hW : IsOpen (Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε) := Metric.isOpen_ball
  have hψ : ContDiffOn ℝ 1 ψ (Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε) := by
    have := h.2.2.2.1.1
    rw [coordsExcept_mulVec_zero'] at this
    exact_mod_cast this
  have hψd : DifferentiableOn ℝ ψ (Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε) :=
    hψ.differentiableOn one_ne_zero
  set V := ball (0 : Vec d) r ∩ U with hVdef
  have hVo : IsOpen V := (isOpen_ball_vitali 0 r).inter hUo
  have hVW : V ⊆ chartDomain Q i (Metric.ball 0 ε) := fun x hx => by
    have h1 : coordsExcept i (Q *ᵥ x) ∈ Metric.ball (coordsExcept i (Q *ᵥ (0 : Vec d))) ε :=
      h.2.2.1 (ball_subset_ball' hr hx.1)
    rw [coordsExcept_mulVec_zero'] at h1
    exact h1
  set Ψ := chartUnflatten Q i ψ with hΨdef
  rw [← h.preimage_chartUnflatten_ball_inter hr]
  set O := Ψ ⁻¹' V with hOdef
  have hOflat : O ⊆ chartFlatDomain i (Metric.ball 0 ε) := preimage_chartUnflatten_subset h.2.1 hVW
  have hOm : MeasurableSet O :=
    (isOpen_preimage_chartUnflatten h.2.1 hW hψ.continuousOn hVo hVW).measurableSet
  have hmap : Measure.map Ψ (volume.restrict O) = volume.restrict V :=
    map_restrict_preimage_chartUnflatten h.2.1 hW hψd hVo.measurableSet hVW
  have hΨm : AEMeasurable Ψ (volume.restrict O) :=
    aemeasurable_chartUnflatten h.2.1 hW hψd hVo.measurableSet hVW
  obtain ⟨hu1, hu2, hu3⟩ := hu
  have hmemu : MemLp (fun y => u (Ψ y)) 2 (volume.restrict O) := by
    have h' := hu1
    rw [← hmap] at h'
    exact h'.comp_of_map hΨm
  have hmemG' : MemLp (fun y => G (Ψ y)) 2 (volume.restrict O) := by
    have h' := hu2
    rw [← hmap] at h'
    exact h'.comp_of_map hΨm
  set M := H * ε ^ (α : ℝ) with hMdef
  have hM := h.abs_shearSlope_le hH0 hD
  set w : Vec d → Vec d := fun y => Q *ᵥ G (Ψ y) with hwdef
  have hw : MemLp w 2 (volume.restrict O) :=
    (Matrix.toLin' Q).toContinuousLinearMap.comp_memLp' hmemG'
  set s : Vec d → Vec d := fun y k => shearSlope i ψ k (coordsExcept i y) with hsdef
  have hcW : ∀ k, ContinuousOn (shearSlope i ψ k) (Metric.ball 0 ε) := fun k =>
    (hψ.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const
  have hs : AEStronglyMeasurable s (volume.restrict O) :=
    (continuousOn_pi.2 fun k => ((hcW k).comp (continuous_coordsExcept i).continuousOn
      fun _ hy => hy).mono hOflat).aestronglyMeasurable hOm
  have hG : (fun y => (chartUnflattenJacobian Q i ψ y)ᵀ *ᵥ G (Ψ y)) =
      fun y => w y + w y i • s y := funext fun y => by
    funext k
    simp only [hwdef, hsdef, chartUnflattenJacobian, Matrix.transpose_mul,
      Matrix.transpose_transpose, ← Matrix.mulVec_mulVec, shearMatrix_transpose_mulVec_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨hmemu, ?_, hu3.comp_chartUnflatten h.2.1 hW hψ hVo hVW⟩
  rw [hG]
  refine hw.add (MemLp.of_le_mul (c := M) (MemLp.eval hw i)
    ((MemLp.eval hw i).aestronglyMeasurable.smul hs)
    (ae_restrict_of_forall_mem hOm fun y hy => ?_))
  have hy' : coordsExcept i y ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε := hOflat hy
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM i _ hy')
  rw [norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_right ((pi_norm_le_iff_of_nonneg hM0).2 fun k => ?_)
    (norm_nonneg _)
  rw [Real.norm_eq_abs]
  exact hM k _ hy'

end QSH
