import QuantitativeStochasticHomogenization.AppB.C11Flattening

/-!
# The `C^{1,γ}` chart at a boundary point (proof of Lemma 3.29, Step 1)

Armstrong–Kuusi–Mourrat, proof of Lemma 3.29, Step 1 (AKM 7506-7530): "By the assumption that `U`
is a `C^{1,γ}`-domain, we can find `r_0` small enough so that the boundary of `U` is the graph
`x_d = ψ(x')` ... The new coordinate system is given by `y = Φ(x) = (x', x_d − ψ(x'))` ...
Moreover,
`sup_{x ∈ B_r ∩ U} |Φ(x) − x| ⩽ sup_{x ∈ B_r ∩ U} |ψ(x)| ⩽ r^{1+γ} [∇ψ]_{C^{0,γ}}`   (3.124)
and
`sup_{x ∈ B_r ∩ U} |∇Φ(x) − Id| ⩽ sup_{x ∈ B_r ∩ U} |∇ψ(x)| ⩽ r^γ [∇ψ]_{C^{0,γ}}`,   (3.125)
again by the fact that `ψ(0) = 0` and `∇ψ(0) = 0`."

The chart of Definition B.1 (`IsCkAlphaDomain`) is `(Q, i, γ)` with `Q` orthogonal; the flattening
map is `Φ(x) = Qx − γ((Qx)') e_i` (`chartFlatten`, AppB/C11Flattening.lean, written for any `C¹`
graph function), whose derivative is `DΦ(x) = S(Qx) Q` with the shear matrix
`S = shearMatrix i (−γ)` (`hasFDerivAt_chartFlatten`). The book's chart is the case `Q = Id`,
`i = d`.

* `IsC1HolderChartBall`: a Euclidean ball `B_ρ(x)` on which `U` is the region above the graph of
  `γ`, with `γ` `C^{1,γ}` on a ball of horizontal coordinates and `[∇γ]_{C^{0,γ}} ≤ H`;
  `exists_c1HolderChartBall`: one at every boundary point of a `C^{1,γ}` domain;
  `IsC1HolderChartBall.apply_eq`: the boundary point lies on the graph, so `γ(0) = 0` at `0 ∈ ∂U`.
* `abs_sub_le_of_holder_fderiv`: `|γ(q) − γ(p)| ≤ H |q − p|^{1+γ}` when `∇γ(p) = 0`.
* (3.124) `IsC1HolderChartBall.euclideanNorm_chartFlatten_sub_le`:
  `|Φ(x) − Qx| ≤ H r^{1+γ}` on `B_r`, and (3.125) `IsC1HolderChartBall.abs_shearMatrix_sub_one_le`:
  every entry of `S(Qx) − Id` is at most `H r^γ` on `B_r`; both when the chart is centered at
  `0 ∈ ∂U` with `∇γ(0) = 0`.

The normalization `∇γ(0) = 0` (the book's "the normal vector to `∂U` at the origin is `e_d`") is a
hypothesis here; a chart with it, from a rotation and the implicit function theorem, is
`exists_c1HolderChartBall_fderiv_eq_zero` (Ch03/Sec05/BoundaryChartNormal.lean).
-/

open Set
open scoped Matrix NNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary facts on the Euclidean norm -/

private theorem bc_isOpen_ball (z : Vec d) (r : ℝ) : IsOpen (ball z r) := by
  have hc : Continuous fun y : Vec d => euclideanNorm (y - z) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  exact isOpen_lt hc continuous_const

private theorem bc_abs_apply_le (v : Vec d) (j : Fin d) : |v j| ≤ euclideanNorm v := by
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun k => v k * v k) (fun k _ => mul_self_nonneg (v k))
    (Finset.mem_univ j)

private theorem bc_norm_le_euclideanNorm (v : Vec d) : ‖v‖ ≤ euclideanNorm v :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => by
    rw [Real.norm_eq_abs]; exact bc_abs_apply_le v j

private theorem bc_norm_coordsExcept_le (i : Fin d) (v : Vec d) :
    ‖coordsExcept i v‖ ≤ euclideanNorm v :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => by
    rw [Real.norm_eq_abs]; exact bc_abs_apply_le v j.1

private theorem bc_euclideanNorm_mulVec {Q : Mat d} (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (v : Vec d) : euclideanNorm (Q *ᵥ v) = euclideanNorm v := by
  unfold euclideanNorm euclideanSq dot
  congr 1
  change (Q *ᵥ v) ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ v
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
    (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ, Matrix.vecMul_one]

private theorem bc_euclideanNorm_smul_single (t : ℝ) (i : Fin d) :
    euclideanNorm (t • (Pi.single i 1 : Vec d)) = |t| := by
  have h : euclideanSq (t • (Pi.single i 1 : Vec d)) = t ^ 2 := by
    simp [euclideanSq, dot, Pi.single_apply, sq]
  rw [euclideanNorm, h, Real.sqrt_sq_eq_abs]

/-! ## Hölder bounds for a function with a vanishing derivative at a point -/

section Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `C^{0,α}` bound of `∇γ` from `C^{1,α}` regularity (Definition B.1's `IsCkAlphaOn 1 α`). -/
theorem exists_holder_fderiv_of_isCkAlphaOn {γ : E → ℝ} {W : Set E} {α : ℝ≥0}
    (hγ : IsCkAlphaOn 1 α γ W) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ a ∈ W, ∀ b ∈ W,
      ‖fderiv ℝ γ a - fderiv ℝ γ b‖ ≤ H * ‖a - b‖ ^ (α : ℝ) := by
  obtain ⟨-, C, hC⟩ := hγ
  refine ⟨C, C.2, fun a ha b hb => ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have h1 := (iteratedFDeriv ℝ 1 γ a - iteratedFDeriv ℝ 1 γ b).le_opNorm (fun _ => v)
  have h2 : ‖iteratedFDeriv ℝ 1 γ a - iteratedFDeriv ℝ 1 γ b‖ ≤ C * ‖a - b‖ ^ (α : ℝ) := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact hC.dist_le ha hb
  simp only [sub_apply, iteratedFDeriv_one_apply, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_one] at h1
  rw [sub_apply]
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))

/-- `|∇γ(q)| ≤ H |q − p|^α` when `∇γ(p) = 0`. -/
theorem norm_fderiv_le_of_holder_fderiv {γ : E → ℝ} {W : Set E} {α H : ℝ} {p q : E}
    (hp : p ∈ W) (hq : q ∈ W)
    (hH : ∀ a ∈ W, ∀ b ∈ W, ‖fderiv ℝ γ a - fderiv ℝ γ b‖ ≤ H * ‖a - b‖ ^ α)
    (h0 : fderiv ℝ γ p = 0) : ‖fderiv ℝ γ q‖ ≤ H * ‖q - p‖ ^ α := by
  simpa [h0] using hH q hq p hp

/-- **The Taylor bound behind (3.124)**: if `γ` is differentiable on the ball `B_ε(p)`,
`[∇γ]_{C^{0,α}(B_ε(p))} ≤ H` and `∇γ(p) = 0`, then `|γ(q) − γ(p)| ≤ H |q − p|^{1+α}` (mean value
inequality on the segment `[p, q]`, on which `|∇γ| ≤ H |q − p|^α`). -/
theorem abs_sub_le_of_holder_fderiv {γ : E → ℝ} {p q : E} {ε α H : ℝ} (hα : 0 ≤ α)
    (hH0 : 0 ≤ H) (hq : q ∈ Metric.ball p ε) (hd : DifferentiableOn ℝ γ (Metric.ball p ε))
    (hH : ∀ a ∈ Metric.ball p ε, ∀ b ∈ Metric.ball p ε,
      ‖fderiv ℝ γ a - fderiv ℝ γ b‖ ≤ H * ‖a - b‖ ^ α)
    (h0 : fderiv ℝ γ p = 0) : |γ q - γ p| ≤ H * ‖q - p‖ ^ (1 + α) := by
  have hε : 0 < ε := lt_of_le_of_lt dist_nonneg hq
  have hp : p ∈ Metric.ball p ε := Metric.mem_ball_self hε
  have hs : segment ℝ p q ⊆ Metric.ball p ε := (convex_ball p ε).segment_subset hp hq
  have hbound : ∀ x ∈ segment ℝ p q, ‖fderiv ℝ γ x‖ ≤ H * ‖q - p‖ ^ α := fun x hx => by
    refine (norm_fderiv_le_of_holder_fderiv hp (hs hx) hH h0).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) ?_ hα) hH0
    have hx' : x ∈ Metric.closedBall p (dist q p) :=
      (convex_closedBall p (dist q p)).segment_subset (Metric.mem_closedBall_self dist_nonneg)
        (Metric.mem_closedBall.2 le_rfl) hx
    rw [Metric.mem_closedBall, dist_eq_norm, dist_eq_norm] at hx'
    exact hx'
  have h := (convex_segment p q).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => hd.differentiableAt (Metric.isOpen_ball.mem_nhds (hs hx))) hbound
    (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  rw [Real.norm_eq_abs] at h
  rw [Real.rpow_add' (norm_nonneg _) (by linarith), Real.rpow_one]
  calc |γ q - γ p| ≤ H * ‖q - p‖ ^ α * ‖q - p‖ := h
    _ = H * (‖q - p‖ * ‖q - p‖ ^ α) := by ring

end Holder

/-! ## Chart balls -/

/-- **A `C^{1,α}` chart ball with Hölder constant `H`.** On the Euclidean ball `B_ρ(x)` the set
`U` is the region `{γ(y') < (Qy)_i}` (`y'` the coordinates of `Qy` other than `i`, `Q`
orthogonal); the horizontal coordinates of the ball lie in the ball `B_ε(p)`, `p = (Qx)'`, on
which `γ` is `C^{1,α}` with `‖∇γ(a) − ∇γ(b)‖ ≤ H |a − b|^α`. -/
def IsC1HolderChartBall (U : Set (Vec d)) (α : ℝ≥0) (H : ℝ) (x : Vec d) (ρ : ℝ) (Q : Mat d)
    (i : Fin d) (γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ) (ε : ℝ) : Prop :=
  0 < ρ ∧ Q ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
    MapsTo (fun y => coordsExcept i (Q *ᵥ y)) (ball x ρ)
      (Metric.ball (coordsExcept i (Q *ᵥ x)) ε) ∧
    IsCkAlphaOn 1 α γ (Metric.ball (coordsExcept i (Q *ᵥ x)) ε) ∧
    (∀ a ∈ Metric.ball (coordsExcept i (Q *ᵥ x)) ε, ∀ b ∈ Metric.ball (coordsExcept i (Q *ᵥ x)) ε,
      ‖fderiv ℝ γ a - fderiv ℝ γ b‖ ≤ H * ‖a - b‖ ^ (α : ℝ)) ∧
    U ∩ ball x ρ = {y ∈ ball x ρ | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i}

/-- **A `C^{1,α}` chart ball at every boundary point** of a `C^{1,α}` domain (Definition B.1): the
chart neighborhood is cut down to a Euclidean ball whose horizontal coordinates lie in a ball
inside the chart's open set. -/
theorem exists_c1HolderChartBall {α : ℝ≥0} {U : Set (Vec d)} (hU : IsCkAlphaDomain 1 α U)
    {x : Vec d} (hx : x ∈ frontier U) :
    ∃ (H ρ ε : ℝ) (Q : Mat d) (i : Fin d) (γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ),
      0 ≤ H ∧ IsC1HolderChartBall U α H x ρ Q i γ ε := by
  obtain ⟨N, hNo, hxN, Q, hQ, i, γ, W, hWo, hNW, hγ, hUN⟩ := hU.2.2 x hx
  obtain ⟨H, hH0, hH⟩ := exists_holder_fderiv_of_isCkAlphaOn hγ
  have hpW : coordsExcept i (Q *ᵥ x) ∈ W := hNW hxN
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hWo _ hpW
  have hQc : Continuous fun y : Vec d => coordsExcept i (Q *ᵥ y) :=
    (continuous_coordsExcept i).comp (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.1 (hNo.inter (Metric.isOpen_ball.preimage hQc)) x
    ⟨hxN, Metric.mem_ball_self hε⟩
  have hsub : ball x ρ ⊆ Metric.ball x ρ := fun y hy => by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (bc_norm_le_euclideanNorm _).trans_lt hy
  refine ⟨H, ρ, ε, Q, i, γ, hH0, hρ, hQ, fun y hy => (hρsub (hsub hy)).2,
    ⟨hγ.1.mono hεW, hγ.2.imp fun _ hC a ha b hb => hC a (hεW ha) b (hεW hb)⟩,
    fun a ha b hb => hH a (hεW ha) b (hεW hb), ?_⟩
  ext y
  constructor
  · rintro ⟨hyU, hyb⟩
    exact ⟨hyb, (hUN.subset ⟨hyU, (hρsub (hsub hyb)).1⟩).2⟩
  · rintro ⟨hyb, hlt⟩
    exact ⟨(hUN.superset ⟨(hρsub (hsub hyb)).1, hlt⟩).1, hyb⟩

section ChartBall

variable {U : Set (Vec d)} {α : ℝ≥0} {H : ℝ} {x : Vec d} {ρ ε : ℝ} {Q : Mat d} {i : Fin d}
  {γ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}

theorem IsC1HolderChartBall.differentiableOn (h : IsC1HolderChartBall U α H x ρ Q i γ ε) :
    DifferentiableOn ℝ γ (Metric.ball (coordsExcept i (Q *ᵥ x)) ε) :=
  h.2.2.2.1.1.differentiableOn one_ne_zero

/-- **The center lies on the graph**: at a boundary point `x` of an open `U`, `γ((Qx)') = (Qx)_i`;
at `x = 0` this is `γ(0) = 0`. -/
theorem IsC1HolderChartBall.apply_eq (h : IsC1HolderChartBall U α H x ρ Q i γ ε)
    (hUo : IsOpen U) (hx : x ∈ frontier U) : γ (coordsExcept i (Q *ᵥ x)) = (Q *ᵥ x) i := by
  have hfr := frontier_inter_eq_graph_of_continuousOn hUo (bc_isOpen_ball x ρ) h.2.1
    h.differentiableOn.continuousOn h.2.2.1 h.2.2.2.2.2
  have hxb : x ∈ ball x ρ := by
    show euclideanNorm (x - x) < ρ
    simpa [euclideanNorm, euclideanSq, dot] using h.1
  have hmem : x ∈ frontier U ∩ ball x ρ := ⟨hx, hxb⟩
  rw [hfr] at hmem
  exact hmem.2.symm

private theorem coordsExcept_mulVec_zero (i : Fin d) (Q : Mat d) :
    coordsExcept i (Q *ᵥ (0 : Vec d)) = 0 := by
  rw [Matrix.mulVec_zero]
  rfl

/-- **(3.124)**: for a chart ball centered at `0 ∈ ∂U` with `∇γ(0) = 0`, for every `r ≤ ρ` and
`y ∈ B_r`, `|Φ(y) − Qy| = |γ((Qy)')| ≤ H r^{1+α}`. -/
theorem IsC1HolderChartBall.euclideanNorm_chartFlatten_sub_le
    (h : IsC1HolderChartBall U α H 0 ρ Q i γ ε) (hH0 : 0 ≤ H) (hUo : IsOpen U)
    (h0 : (0 : Vec d) ∈ frontier U) (hD : fderiv ℝ γ 0 = 0) {r : ℝ} (hr : r ≤ ρ) {y : Vec d}
    (hy : y ∈ ball 0 r) :
    euclideanNorm (chartFlatten Q i γ y - Q *ᵥ y) ≤ H * r ^ (1 + (α : ℝ)) := by
  have hz0 := coordsExcept_mulVec_zero i Q
  have hγ0 : γ 0 = 0 := by
    have := h.apply_eq hUo h0
    rwa [hz0, Matrix.mulVec_zero] at this
  have hyρ : y ∈ ball 0 ρ := lt_of_lt_of_le hy hr
  have hz : coordsExcept i (Q *ᵥ y) ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε := by
    have := h.2.2.1 hyρ
    rwa [hz0] at this
  have hnz : ‖coordsExcept i (Q *ᵥ y)‖ ≤ r := by
    refine (bc_norm_coordsExcept_le i _).trans ?_
    rw [bc_euclideanNorm_mulVec h.2.1]
    have : euclideanNorm (y - 0) < r := hy
    rw [sub_zero] at this
    exact this.le
  have hdiff : chartFlatten Q i γ y - Q *ᵥ y =
      (-γ (coordsExcept i (Q *ᵥ y))) • (Pi.single i 1 : Vec d) := by
    simp only [chartFlatten, chartShear]
    abel
  have hD' : fderiv ℝ γ (0 : {k : Fin d // k ≠ i} → ℝ) = 0 := hD
  have hdo := h.differentiableOn
  have hHo := h.2.2.2.2.1
  rw [hz0] at hdo hHo
  have hT := abs_sub_le_of_holder_fderiv (α := (α : ℝ)) α.2 hH0 hz hdo hHo hD'
  rw [hγ0, sub_zero, sub_zero] at hT
  rw [hdiff, bc_euclideanNorm_smul_single, abs_neg]
  refine hT.trans (mul_le_mul_of_nonneg_left ?_ hH0)
  exact Real.rpow_le_rpow (norm_nonneg _) hnz (by positivity)

/-- **(3.125)**: for a chart ball centered at `0 ∈ ∂U` with `∇γ(0) = 0`, for every `r ≤ ρ` and
`y ∈ B_r`, every entry of `S(Qy) − Id` is at most `H r^α`, where `S = shearMatrix i (−γ)` and
`DΦ(y) = S(Qy) Q` (`hasFDerivAt_chartFlatten`). -/
theorem IsC1HolderChartBall.abs_shearMatrix_sub_one_le
    (h : IsC1HolderChartBall U α H 0 ρ Q i γ ε) (hH0 : 0 ≤ H) (hD : fderiv ℝ γ 0 = 0) {r : ℝ}
    (hr : r ≤ ρ) {y : Vec d} (hy : y ∈ ball 0 r) (a b : Fin d) :
    |shearMatrix i (fun z => -γ z) (Q *ᵥ y) a b - (1 : Mat d) a b| ≤ H * r ^ (α : ℝ) := by
  have hz0 := coordsExcept_mulVec_zero i Q
  have hyρ : y ∈ ball 0 ρ := lt_of_lt_of_le hy hr
  set z := coordsExcept i (Q *ᵥ y) with hzdef
  have hz : z ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε := by
    have := h.2.2.1 hyρ
    rwa [hz0] at this
  have hnz : ‖z‖ ≤ r := by
    refine (bc_norm_coordsExcept_le i _).trans ?_
    rw [bc_euclideanNorm_mulVec h.2.1]
    have : euclideanNorm (y - 0) < r := hy
    rw [sub_zero] at this
    exact this.le
  have hp : (0 : {k : Fin d // k ≠ i} → ℝ) ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε :=
    Metric.mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  have hDz : ‖fderiv ℝ γ z‖ ≤ H * r ^ (α : ℝ) := by
    have hH := h.2.2.2.2.1
    rw [hz0] at hH
    refine (norm_fderiv_le_of_holder_fderiv hp hz hH hD).trans ?_
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hnz (by positivity)) hH0
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hnz
  have hHr : 0 ≤ H * r ^ (α : ℝ) := mul_nonneg hH0 (Real.rpow_nonneg hr0 _)
  set v : {k : Fin d // k ≠ i} → ℝ := coordsExcept i (Pi.single b 1)
  have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    simp only [v, coordsExcept, Pi.single_apply]
    split_ifs <;> simp
  have hℓ : |fderiv ℝ (fun z => -γ z) z v| ≤ H * r ^ (α : ℝ) := by
    change |fderiv ℝ (-γ) z v| ≤ _
    rw [fderiv_neg, neg_apply, abs_neg, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ γ z v‖ ≤ ‖fderiv ℝ γ z‖ * ‖v‖ := (fderiv ℝ γ z).le_opNorm v
      _ ≤ (H * r ^ (α : ℝ)) * 1 := mul_le_mul hDz hv (norm_nonneg _) hHr
      _ = H * r ^ (α : ℝ) := mul_one _
  by_cases ha : a = i
  · subst ha
    simpa [shearMatrix, shearMatrixOf, v, z] using hℓ
  · simp [shearMatrix, shearMatrixOf, ha]
    exact hHr

end ChartBall

end QSH
