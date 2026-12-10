import QuantitativeStochasticHomogenization.AppB.SteinExtensionConvexL2

/-!
# Proposition B.14 on convex domains: the derivatives of Stein's operator outside `Ū`

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.14 (AKM 28493-28505), the extension theorem.
Filled gap: AKM 28493-28505 gives no proof and cites Stein, Chapter VI.5. Plan row X4, the step
after `AppB/SteinExtensionConvexL2.lean`: the first derivatives of the operator outside `Ū`, for a
`C¹` function `g` with bounded derivative (the smooth functions of the density step).

Outside `Ū` the distance `δ` is differentiable with `Dδ(x) h = n(x) · h`
(`AppB/ConvexDistance.lean`), so the sample map `x ↦ c_λ(x) + ρ(x) w` is differentiable with the
derivative `Dc_λ(x) + w ⊗ Dρ(x)`, where

  `Dc_λ(x) h = h - λ (2/r) (δ(x) h + (Dδ(x) h) (x - a))`,  `Dρ(x) = Dδ(x) / (2d + 2)`.

* `hasFDerivAt_steinCenter`, `hasFDerivAt_steinRadius`, `hasFDerivAt_steinSample`.
* `steinAvgW`: the average `A^ψ_λ g(x) = ∫ ψ(w) g(c_λ(x) + ρ(x) w) dw` against a continuous
  compactly supported weight `ψ` (`ψ = φ` gives `steinAvg`; `ψ = φ w_k` enters the second
  derivatives).
* `hasFDerivAt_steinAvgW`: differentiation under the integral,
  `D A^ψ_λ g(x) = ∫ ψ(w) Dg(c_λ(x) + ρ(x) w) ∘ (Dc_λ(x) + w ⊗ Dρ(x)) dw`.
* `hasFDerivAt_steinRaw`: the derivative of `2 A_1 g - A_2 g`.
* `norm_fderiv_steinAvg_le`: on `T = {x ∉ Ū, δ(x) ≤ r/8}`, `‖D A_λ g(x)‖ ≤ K A_λ |Dg|(x)`, with
  `K` depending on `d, r, R₀` only.
* `exists_lintegral_steinRegion_sq_fderiv_steinRaw_le`: the `H¹` bound outside `Ū`,
  `∫_T ‖D(2 A_1 g - A_2 g)‖² ≤ C ∫_U ‖Dg‖²`, by the kernel bound of
  `AppB/SteinExtensionConvexL2.lean` applied to `|Dg|²`.

The difference of the two averages, the term of the second derivatives that multiplies
`∇²δ = O(1/δ)` together with `λ` (it cancels through `∑ c_λ λ = 0`, a segment in the convex `U`):
* `abs_steinSample_sub_le`: `|h(c_1 + ρ w) - h(c_2 + ρ w)| ≤ |c_1 - c_2| ∫_1^2 |Dh(c_μ + ρ w)| dμ`,
  `|c_1 - c_2| = (2/r) δ(x) |x - a|` (the samples `c_μ + ρ w`, `μ ∈ [1, 2]`, lie in `U`).
* `sq_steinAvg_sub_div_le`: on `T`, `((A_1 h - A_2 h)/δ)² ≤ κ² ∫ φ(w) ∫_1^2 |Dh(c_μ + ρ w)|²`
  (Jensen in `w` and in `μ`).
* `exists_lintegral_steinRegion_sq_steinAvg_sub_div_le`: `∫_T ((A_1 h - A_2 h)/δ)² ≤ C ∫_U |Dh|²`
  (Tonelli in `μ` and the kernel bound of each `A_μ`).
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The derivative of the sample map -/

/-- The derivative of the sample center:
`Dc_λ(x) = I - (λ (2/r) δ(x)) I - (λ (2/r) Dδ(x)) ⊗ (x - a)`. -/
def steinCenterDeriv (U : Set (Vec d)) (a : Vec d) (r lam : ℝ) (x : Vec d) : Vec d →L[ℝ] Vec d :=
  ContinuousLinearMap.id ℝ (Vec d) -
    ((lam * (2 / r) * euclideanInfDist U x) • ContinuousLinearMap.id ℝ (Vec d) +
      ((lam * (2 / r)) • fderiv ℝ (euclideanInfDist U) x).smulRight (x - a))

/-- The derivative of the sample `c_λ(x) + ρ(x) w` in `x`. -/
def steinSampleDeriv (U : Set (Vec d)) (a : Vec d) (r lam : ℝ) (x w : Vec d) :
    Vec d →L[ℝ] Vec d :=
  steinCenterDeriv U a r lam x +
    (((2 : ℝ) * d + 2)⁻¹ • fderiv ℝ (euclideanInfDist U) x).smulRight w

variable {U : Set (Vec d)} {a : Vec d} {r : ℝ}

theorem hasFDerivAt_steinCenter (hU : Convex ℝ U) (hne : U.Nonempty) (lam : ℝ) {x : Vec d}
    (hx : x ∉ closure U) :
    HasFDerivAt (steinCenter U a r lam) (steinCenterDeriv U a r lam x) x := by
  have hδ : HasFDerivAt (euclideanInfDist U) (fderiv ℝ (euclideanInfDist U) x) x :=
    (differentiableAt_euclideanInfDist hU hne hx).hasFDerivAt
  have h1 : HasFDerivAt (fun y => lam * (2 / r) * euclideanInfDist U y)
      ((lam * (2 / r)) • fderiv ℝ (euclideanInfDist U) x) x := hδ.const_mul _
  have h2 : HasFDerivAt (fun y : Vec d => y - a) (ContinuousLinearMap.id ℝ (Vec d)) x :=
    (hasFDerivAt_id x).sub_const a
  exact (hasFDerivAt_id x).sub (h1.smul h2)

theorem hasFDerivAt_steinRadius (hU : Convex ℝ U) (hne : U.Nonempty) {x : Vec d}
    (hx : x ∉ closure U) :
    HasFDerivAt (steinRadius U) (((2 : ℝ) * d + 2)⁻¹ • fderiv ℝ (euclideanInfDist U) x) x := by
  have h := ((differentiableAt_euclideanInfDist hU hne hx).hasFDerivAt).const_mul
    (((2 : ℝ) * d + 2)⁻¹)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  show euclideanInfDist U y / (2 * d + 2) = _
  rw [div_eq_inv_mul]

theorem hasFDerivAt_steinSample (hU : Convex ℝ U) (hne : U.Nonempty) (lam : ℝ) (w : Vec d)
    {x : Vec d} (hx : x ∉ closure U) :
    HasFDerivAt (fun y => steinCenter U a r lam y + steinRadius U y • w)
      (steinSampleDeriv U a r lam x w) x :=
  (hasFDerivAt_steinCenter hU hne lam hx).add ((hasFDerivAt_steinRadius hU hne hx).smul_const w)

theorem norm_fderiv_euclideanInfDist_le (U : Set (Vec d)) (x : Vec d) :
    ‖fderiv ℝ (euclideanInfDist U) x‖ ≤ Real.sqrt d :=
  norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_euclideanInfDist U)

theorem norm_steinCenterDeriv_le (U : Set (Vec d)) (a : Vec d) (r lam : ℝ) (x : Vec d) :
    ‖steinCenterDeriv U a r lam x‖ ≤
      1 + |lam * (2 / r)| * (euclideanInfDist U x + Real.sqrt d * ‖x - a‖) := by
  have hδ := norm_fderiv_euclideanInfDist_le U x
  have h0 := euclideanInfDist_nonneg U x
  have hid : ‖ContinuousLinearMap.id ℝ (Vec d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  unfold steinCenterDeriv
  refine (norm_sub_le _ _).trans ?_
  refine add_le_add hid ((norm_add_le _ _).trans ?_)
  rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  have hxa := norm_nonneg (x - a)
  have hl := abs_nonneg (lam * (2 / r))
  calc |lam * (2 / r)| * euclideanInfDist U x * ‖ContinuousLinearMap.id ℝ (Vec d)‖ +
        |lam * (2 / r)| * ‖fderiv ℝ (euclideanInfDist U) x‖ * ‖x - a‖
      ≤ |lam * (2 / r)| * euclideanInfDist U x * 1 + |lam * (2 / r)| * Real.sqrt d * ‖x - a‖ := by
        gcongr
    _ = |lam * (2 / r)| * (euclideanInfDist U x + Real.sqrt d * ‖x - a‖) := by ring

theorem norm_steinSampleDeriv_le (U : Set (Vec d)) (a : Vec d) (r lam : ℝ) (x w : Vec d) :
    ‖steinSampleDeriv U a r lam x w‖ ≤ ‖steinCenterDeriv U a r lam x‖ + Real.sqrt d * ‖w‖ := by
  unfold steinSampleDeriv
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul]
  have hδ := norm_fderiv_euclideanInfDist_le U x
  have hc : ‖((2 : ℝ) * d + 2)⁻¹‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
  have hw := norm_nonneg w
  calc ‖((2 : ℝ) * d + 2)⁻¹‖ * ‖fderiv ℝ (euclideanInfDist U) x‖ * ‖w‖
      ≤ 1 * Real.sqrt d * ‖w‖ := by gcongr
    _ = Real.sqrt d * ‖w‖ := by ring

/-! ## Differentiation under the integral -/

/-- The average against a weight `ψ`: `A^ψ_λ g(x) = ∫ ψ(w) g(c_λ(x) + ρ(x) w) dw`. -/
def steinAvgW (U : Set (Vec d)) (a : Vec d) (r lam : ℝ) (ψ g : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ w, ψ w * g (steinCenter U a r lam x + steinRadius U x • w)

theorem steinAvgW_steinBump (lam : ℝ) (g : Vec d → ℝ) :
    steinAvgW U a r lam (steinBump d) g = steinAvg U a r lam g := rfl

/-- **Differentiation of `A^ψ_λ g` outside `Ū`**, for `g ∈ C¹` with bounded derivative and a
continuous compactly supported weight `ψ`:
`D A^ψ_λ g(x) = ∫ ψ(w) Dg(c_λ(x) + ρ(x) w) ∘ (Dc_λ(x) + w ⊗ Dρ(x)) dw`. -/
theorem hasFDerivAt_steinAvgW (hU : Convex ℝ U) (hne : U.Nonempty) (lam : ℝ) {ψ : Vec d → ℝ}
    (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g)
    {M : ℝ} (hgM : ∀ y, ‖fderiv ℝ g y‖ ≤ M) {x : Vec d} (hx : x ∉ closure U) :
    HasFDerivAt (steinAvgW U a r lam ψ g)
      (∫ w, ψ w • (fderiv ℝ g (steinCenter U a r lam x + steinRadius U x • w)).comp
        (steinSampleDeriv U a r lam x w)) x := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 (isOpen_compl_closure U) x hx
  set s := Metric.ball x (min ε 1) with hs
  have hsU : ∀ y ∈ s, y ∉ closure U := fun y hy =>
    hεU (Metric.ball_subset_ball (min_le_left _ _) hy)
  have hsx : ∀ y ∈ s, ‖y - x‖ ≤ 1 := fun y hy => by
    have := Metric.mem_ball.1 hy
    rw [dist_eq_norm] at this
    exact this.le.trans (min_le_right _ _)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hgM 0)
  set K1 : ℝ := 1 + |lam * (2 / r)| *
    (euclideanInfDist U x + Real.sqrt d + Real.sqrt d * (‖x - a‖ + 1)) with hK1
  have hK1s : ∀ y ∈ s, ‖steinCenterDeriv U a r lam y‖ ≤ K1 := fun y hy => by
    refine (norm_steinCenterDeriv_le U a r lam y).trans ?_
    have hδy : euclideanInfDist U y ≤ euclideanInfDist U x + Real.sqrt d := by
      have h := (lipschitzWith_euclideanInfDist U).dist_le_mul y x
      rw [Real.dist_eq, dist_eq_norm] at h
      have h' : Real.sqrt d * ‖y - x‖ ≤ Real.sqrt d :=
        mul_le_of_le_one_right (Real.sqrt_nonneg _) (hsx y hy)
      have := (abs_le.1 h).2
      change _ ≤ Real.sqrt d * _ at h
      linarith [(abs_le.1 h).2]
    have hya : ‖y - a‖ ≤ ‖x - a‖ + 1 := by
      have e : y - a = (y - x) + (x - a) := by abel
      rw [e]
      linarith [norm_add_le (y - x) (x - a), hsx y hy]
    have hsd := Real.sqrt_nonneg (d : ℝ)
    rw [hK1]
    have hin : euclideanInfDist U y + Real.sqrt d * ‖y - a‖ ≤
        euclideanInfDist U x + Real.sqrt d + Real.sqrt d * (‖x - a‖ + 1) :=
      add_le_add hδy (mul_le_mul_of_nonneg_left hya hsd)
    linarith [mul_le_mul_of_nonneg_left hin (abs_nonneg (lam * (2 / r)))]
  -- the integrand and its derivative
  set S : Vec d → Vec d → Vec d := fun y w => steinCenter U a r lam y + steinRadius U y • w
    with hS
  have hSc : ∀ y, Continuous (S y) := fun y => by fun_prop
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hgc : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  set F' : Vec d → Vec d → Vec d →L[ℝ] ℝ := fun y w =>
    ψ w • (fderiv ℝ g (S y w)).comp (steinSampleDeriv U a r lam y w) with hF'
  have hDc : ∀ y, Continuous fun w => steinSampleDeriv U a r lam y w := fun y => by
    unfold steinSampleDeriv
    exact continuous_const.add
      ((ContinuousLinearMap.smulRightL ℝ (Vec d) (Vec d)
        (((2 : ℝ) * d + 2)⁻¹ • fderiv ℝ (euclideanInfDist U) y)).continuous)
  have hF'c : Continuous (F' x) :=
    hψ.smul ((hgc.comp (hSc x)).clm_comp (hDc x))
  set bound : Vec d → ℝ := fun w => |ψ w| * (M * (K1 + Real.sqrt d * ‖w‖)) with hbound
  have hbi : Integrable bound := by
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
    exact hψs.abs.mul_right
  have hbF : ∀ w, ∀ y ∈ s, ‖F' y w‖ ≤ bound w := fun w y hy => by
    simp only [hF', hbound]
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul (hgM _) ((norm_steinSampleDeriv_le U a r lam y w).trans ?_) (norm_nonneg _)
      hM0
    linarith [hK1s y hy]
  have hdiff : ∀ w, ∀ y ∈ s, HasFDerivAt (fun z => ψ w * g (S z w)) (F' y w) y := fun w y hy => by
    have h := ((hgd (S y w)).hasFDerivAt.comp y
      (hasFDerivAt_steinSample (a := a) (r := r) hU hne lam w (hsU y hy))).const_mul (ψ w)
    exact h
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun z w => ψ w * g (S z w)) (F' := F') (x₀ := x) (bound := bound)
    (Metric.ball_mem_nhds x (lt_min hε one_pos))
    (Eventually.of_forall fun z => (hψ.mul (hg.continuous.comp (hSc z))).aestronglyMeasurable)
    ((hψ.mul (hg.continuous.comp (hSc x))).integrable_of_hasCompactSupport hψs.mul_right)
    hF'c.aestronglyMeasurable (ae_of_all _ fun w y hy => hbF w y hy) hbi
    (ae_of_all _ fun w y hy => hdiff w y hy)
  exact hmain

/-- **The derivative of Stein's combination** `2 A_1 g - A_2 g` outside `Ū`. -/
theorem hasFDerivAt_steinRaw (hU : Convex ℝ U) (hne : U.Nonempty) {g : Vec d → ℝ}
    (hg : ContDiff ℝ 1 g) {M : ℝ} (hgM : ∀ y, ‖fderiv ℝ g y‖ ≤ M) {x : Vec d}
    (hx : x ∉ closure U) :
    HasFDerivAt (steinRaw U a r g)
      ((2 : ℝ) • (∫ w, steinBump d w • (fderiv ℝ g (steinCenter U a r 1 x +
          steinRadius U x • w)).comp (steinSampleDeriv U a r 1 x w)) -
        ∫ w, steinBump d w • (fderiv ℝ g (steinCenter U a r 2 x +
          steinRadius U x • w)).comp (steinSampleDeriv U a r 2 x w)) x := by
  have h1 := hasFDerivAt_steinAvgW (a := a) (r := r) hU hne 1 continuous_steinBump
    hasCompactSupport_steinBump hg hgM hx
  have h2 := hasFDerivAt_steinAvgW (a := a) (r := r) hU hne 2 continuous_steinBump
    hasCompactSupport_steinBump hg hgM hx
  exact (h1.const_mul 2).sub h2

/-! ## The bound of the first derivatives on `T` -/

/-- The constant of the first derivatives on `T`: `‖Dc_λ‖ + √d ≤ steinDerivConst d r R₀`. -/
def steinDerivConst (d : ℕ) (r R₀ : ℝ) : ℝ :=
  1 + 4 / r * (r / 8 + Real.sqrt d * (r / 8 + R₀)) + Real.sqrt d

private theorem norm_le_euclideanNorm_sd (v : Vec d) : ‖v‖ ≤ euclideanNorm v := by
  refine (pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg v)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  unfold euclideanNorm
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have := Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)
  simpa [euclideanSq, dot, pow_two] using this

/-- On `T`, for `λ ∈ [1, 2]` and `‖w‖ ≤ 1`, `‖Dc_λ(x) + w ⊗ Dρ(x)‖ ≤ K`. -/
theorem norm_steinSampleDeriv_le_steinDerivConst (hU : Convex ℝ U) (hne : U.Nonempty)
    (hr : 0 < r) {R₀ : ℝ} (hR : U ⊆ ball a R₀) {x : Vec d} (hδ : euclideanInfDist U x ≤ r / 8)
    {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2) {w : Vec d} (hw : ‖w‖ ≤ 1) :
    ‖steinSampleDeriv U a r lam x w‖ ≤ steinDerivConst d r R₀ := by
  refine (norm_steinSampleDeriv_le U a r lam x w).trans ?_
  have hsd := Real.sqrt_nonneg (d : ℝ)
  have hxa : ‖x - a‖ ≤ r / 8 + R₀ :=
    (norm_le_euclideanNorm_sd _).trans ((euclideanNorm_sub_le_steinDist hU hne hR x).trans
      (by linarith))
  have hl : |lam * (2 / r)| ≤ 4 / r := by
    rw [abs_of_nonneg (mul_nonneg h0 (div_nonneg two_pos.le hr.le))]
    rw [show (4 : ℝ) / r = 2 * (2 / r) by ring]
    exact mul_le_mul_of_nonneg_right h2 (div_nonneg two_pos.le hr.le)
  have hδ0 := euclideanInfDist_nonneg U x
  have hc := norm_steinCenterDeriv_le U a r lam x
  have h4 : 0 ≤ 4 / r := div_nonneg (by norm_num) hr.le
  have hin : euclideanInfDist U x + Real.sqrt d * ‖x - a‖ ≤ r / 8 + Real.sqrt d * (r / 8 + R₀) :=
    add_le_add hδ (mul_le_mul_of_nonneg_left hxa hsd)
  have hpos : 0 ≤ euclideanInfDist U x + Real.sqrt d * ‖x - a‖ :=
    add_nonneg hδ0 (mul_nonneg hsd (norm_nonneg _))
  have h5 : |lam * (2 / r)| * (euclideanInfDist U x + Real.sqrt d * ‖x - a‖) ≤
      4 / r * (r / 8 + Real.sqrt d * (r / 8 + R₀)) :=
    mul_le_mul hl hin hpos h4
  have h6 : Real.sqrt d * ‖w‖ ≤ Real.sqrt d := mul_le_of_le_one_right hsd hw
  unfold steinDerivConst
  linarith

/-- **The first derivatives of `A_λ g` on `T`**: `‖D A_λ g(x)‖ ≤ K A_λ |Dg|(x)`. -/
theorem norm_fderiv_steinAvg_le (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r) {R₀ : ℝ}
    (hR : U ⊆ ball a R₀) {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ}
    (hgM : ∀ y, ‖fderiv ℝ g y‖ ≤ M) {x : Vec d} (hx : x ∉ closure U)
    (hδ : euclideanInfDist U x ≤ r / 8) {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2) :
    ‖fderiv ℝ (steinAvg U a r lam g) x‖ ≤
      steinDerivConst d r R₀ * steinAvg U a r lam (fun y => ‖fderiv ℝ g y‖) x := by
  have hD := hasFDerivAt_steinAvgW (a := a) (r := r) hU hne lam continuous_steinBump
    hasCompactSupport_steinBump hg hgM hx
  rw [← steinAvgW_steinBump, hD.fderiv]
  have hgc : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hSc : Continuous fun w : Vec d => steinCenter U a r lam x + steinRadius U x • w := by
    fun_prop
  have hi : Integrable fun w => steinBump d w *
      (steinDerivConst d r R₀ * ‖fderiv ℝ g (steinCenter U a r lam x + steinRadius U x • w)‖) :=
    Continuous.integrable_of_hasCompactSupport
      (continuous_steinBump.mul (continuous_const.mul (hgc.comp hSc).norm))
      hasCompactSupport_steinBump.mul_right
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun w => ?_)).trans (le_of_eq ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (steinBump_nonneg w)]
    by_cases hw : steinBump d w = 0
    · rw [hw, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (steinBump_nonneg w)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_steinSampleDeriv_le_steinDerivConst hU hne hr hR hδ
      h0 h2 (norm_lt_one_of_steinBump_ne_zero hw).le) (norm_nonneg _)
  · rw [steinAvg, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun w => by ring)

/-- **The `H¹` bound of Stein's combination outside `Ū`**: for `g ∈ C¹` with bounded derivative,
`∫_T ‖D(2 A_1 g - A_2 g)‖² ≤ C ∫_U ‖Dg‖²`. -/
theorem exists_lintegral_steinRegion_sq_fderiv_steinRaw_le (hU : Convex ℝ U) (hUo : IsOpen U)
    (hne : U.Nonempty) (hr : 0 < r) (ha : ball a r ⊆ U) {R₀ : ℝ} (hR : U ⊆ ball a R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Vec d → ℝ, ContDiff ℝ 1 g → ∀ M : ℝ, (∀ y, ‖fderiv ℝ g y‖ ≤ M) →
      ∫⁻ x in steinRegion U r, ENNReal.ofReal (‖fderiv ℝ (steinRaw U a r g) x‖ ^ 2) ≤
        ENNReal.ofReal C * ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ g y‖ ^ 2) := by
  obtain ⟨C, hC, hK⟩ := exists_lintegral_steinRegion_sq_steinAvg_le hU hUo hne hr ha hR
  set K := steinDerivConst d r R₀ with hKdef
  refine ⟨10 * K ^ 2 * C, by positivity, fun g hg M hgM => ?_⟩
  have hgm : Measurable fun y => ‖fderiv ℝ g y‖ :=
    (hg.continuous_fderiv one_ne_zero).norm.measurable
  set I : ℝ → Vec d → ℝ := fun lam => steinAvg U a r lam (fun y => ‖fderiv ℝ g y‖) with hI
  have hpt : ∀ x ∈ steinRegion U r, ENNReal.ofReal (‖fderiv ℝ (steinRaw U a r g) x‖ ^ 2) ≤
      ENNReal.ofReal (8 * K ^ 2) * ENNReal.ofReal (I 1 x ^ 2) +
        ENNReal.ofReal (2 * K ^ 2) * ENNReal.ofReal (I 2 x ^ 2) := fun x hx => by
    obtain ⟨hxU, hδ⟩ := hx
    have hD1 := (hasFDerivAt_steinAvgW (a := a) (r := r) hU hne 1 continuous_steinBump
      hasCompactSupport_steinBump hg hgM hxU)
    have hD2 := (hasFDerivAt_steinAvgW (a := a) (r := r) hU hne 2 continuous_steinBump
      hasCompactSupport_steinBump hg hgM hxU)
    have hraw : fderiv ℝ (steinRaw U a r g) x =
        (2 : ℝ) • fderiv ℝ (steinAvg U a r 1 g) x - fderiv ℝ (steinAvg U a r 2 g) x := by
      rw [← steinAvgW_steinBump, ← steinAvgW_steinBump, hD1.fderiv, hD2.fderiv]
      exact ((hD1.const_mul 2).sub hD2).fderiv
    have b1 := norm_fderiv_steinAvg_le (a := a) hU hne hr hR hg hgM hxU hδ zero_le_one
      one_le_two
    have b2 := norm_fderiv_steinAvg_le (a := a) hU hne hr hR hg hgM hxU hδ zero_le_two le_rfl
    have hI1 : 0 ≤ I 1 x := integral_nonneg fun w => mul_nonneg (steinBump_nonneg w)
      (norm_nonneg _)
    have hI2 : 0 ≤ I 2 x := integral_nonneg fun w => mul_nonneg (steinBump_nonneg w)
      (norm_nonneg _)
    have hn : ‖fderiv ℝ (steinRaw U a r g) x‖ ≤ K * (2 * I 1 x + I 2 x) := by
      rw [hraw]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_two]
      nlinarith [b1, b2]
    have hsq : ‖fderiv ℝ (steinRaw U a r g) x‖ ^ 2 ≤
        8 * K ^ 2 * I 1 x ^ 2 + 2 * K ^ 2 * I 2 x ^ 2 := by
      have h0 : 0 ≤ ‖fderiv ℝ (steinRaw U a r g) x‖ := norm_nonneg _
      have := pow_le_pow_left₀ h0 hn 2
      nlinarith [sq_nonneg (2 * I 1 x - I 2 x), sq_nonneg K]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc ∫⁻ x in steinRegion U r, ENNReal.ofReal (‖fderiv ℝ (steinRaw U a r g) x‖ ^ 2)
      ≤ ∫⁻ x in steinRegion U r, (ENNReal.ofReal (8 * K ^ 2) * ENNReal.ofReal (I 1 x ^ 2) +
          ENNReal.ofReal (2 * K ^ 2) * ENNReal.ofReal (I 2 x ^ 2)) :=
        setLIntegral_mono' (measurableSet_steinRegion U r) hpt
    _ ≤ ENNReal.ofReal (8 * K ^ 2) * (ENNReal.ofReal C *
          ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ g y‖ ^ 2)) +
        ENNReal.ofReal (2 * K ^ 2) * (ENNReal.ofReal C *
          ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ g y‖ ^ 2)) := by
        have hm1 : Measurable fun x => ENNReal.ofReal (8 * K ^ 2) * ENNReal.ofReal (I 1 x ^ 2) :=
          (((measurable_steinAvg U a r 1 hgm).pow_const 2).ennreal_ofReal).const_mul _
        rw [lintegral_add_left hm1]
        refine add_le_add ?_ ?_
        · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (hK 1 le_rfl one_le_two _ hgm) _
        · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul_right (hK 2 one_le_two le_rfl _ hgm) _
    _ = ENNReal.ofReal (10 * K ^ 2 * C) * ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ g y‖ ^ 2) := by
        rw [← mul_assoc, ← mul_assoc, ← add_mul, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        congr 2
        ring

/-! ## The difference of the two averages: a segment of samples in `U` -/

/-- The sample center moves linearly in `λ`, with velocity `-(2/r) δ(x) (x - a)`. -/
theorem hasDerivAt_steinCenter_lam (U : Set (Vec d)) (a : Vec d) (r : ℝ) (x : Vec d) (mu : ℝ) :
    HasDerivAt (fun lam => steinCenter U a r lam x)
      (-(((2 / r) * euclideanInfDist U x) • (x - a))) mu := by
  have h : HasDerivAt (fun lam : ℝ => lam * (2 / r) * euclideanInfDist U x)
      ((2 / r) * euclideanInfDist U x) mu :=
    (hasDerivAt_mul_const ((2 / r) * euclideanInfDist U x)).congr_of_eventuallyEq
      (Eventually.of_forall fun lam => mul_assoc _ _ _)
  exact (h.smul_const (x - a)).const_sub x

/-- **The segment of samples**:
`|h(c_1 + ρ w) - h(c_2 + ρ w)| ≤ |c_1 - c_2| ∫_1^2 |Dh(c_μ + ρ w)| dμ`,
with `|c_1 - c_2| = (2/r) δ(x) |x - a|`. -/
theorem abs_steinSample_sub_le (hr : 0 < r) {h : Vec d → ℝ} (hh : ContDiff ℝ 1 h) (x w : Vec d) :
    |h (steinCenter U a r 1 x + steinRadius U x • w) -
        h (steinCenter U a r 2 x + steinRadius U x • w)| ≤
      (2 / r * euclideanInfDist U x * ‖x - a‖) *
        ∫ mu in (1 : ℝ)..2, ‖fderiv ℝ h (steinCenter U a r mu x + steinRadius U x • w)‖ := by
  set v : Vec d := -(((2 / r) * euclideanInfDist U x) • (x - a)) with hv
  have hgd : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hgc : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have hγc : Continuous fun mu : ℝ => steinCenter U a r mu x + steinRadius U x • w := by
    unfold steinCenter
    fun_prop
  have hderiv : ∀ mu ∈ uIcc (1 : ℝ) 2,
      HasDerivAt (fun mu => h (steinCenter U a r mu x + steinRadius U x • w))
        (fderiv ℝ h (steinCenter U a r mu x + steinRadius U x • w) v) mu := fun mu _ =>
    (hgd _).hasFDerivAt.comp_hasDerivAt mu ((hasDerivAt_steinCenter_lam U a r x mu).add_const _)
  have hint : IntervalIntegrable
      (fun mu => fderiv ℝ h (steinCenter U a r mu x + steinRadius U x • w) v) volume 1 2 :=
    ((hgc.comp hγc).clm_apply continuous_const).intervalIntegrable _ _
  have key : h (steinCenter U a r 2 x + steinRadius U x • w) -
      h (steinCenter U a r 1 x + steinRadius U x • w) =
      ∫ mu in (1 : ℝ)..2, fderiv ℝ h (steinCenter U a r mu x + steinRadius U x • w) v := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hvn : ‖v‖ = 2 / r * euclideanInfDist U x * ‖x - a‖ := by
    rw [hv, norm_neg, norm_smul, Real.norm_of_nonneg
      (mul_nonneg (div_nonneg two_pos.le hr.le) (euclideanInfDist_nonneg U x))]
  rw [abs_sub_comm, key, ← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le one_le_two
    (ae_of_all _ fun mu _ => ?_) ?_
  · rw [← hvn, mul_comm]
    exact ContinuousLinearMap.le_opNorm _ _
  · exact (continuous_const.mul (hgc.comp hγc).norm).intervalIntegrable _ _

private theorem sq_intervalIntegral_le_sd {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ mu in (1 : ℝ)..2, f mu) ^ 2 ≤ ∫ mu in (1 : ℝ)..2, f mu ^ 2 := by
  set m := ∫ mu in (1 : ℝ)..2, f mu with hm
  have h0 : 0 ≤ ∫ mu in (1 : ℝ)..2, (f mu - m) ^ 2 :=
    intervalIntegral.integral_nonneg one_le_two fun mu _ => sq_nonneg _
  have i1 : IntervalIntegrable (fun mu => f mu ^ 2) volume 1 2 :=
    (hf.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun mu => 2 * m * f mu) volume 1 2 :=
    (continuous_const.mul hf).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun mu => f mu ^ 2 - 2 * m * f mu) volume 1 2 := i1.sub i2
  have e : ∫ mu in (1 : ℝ)..2, (f mu - m) ^ 2 =
      ∫ mu in (1 : ℝ)..2, ((f mu ^ 2 - 2 * m * f mu) + m ^ 2) :=
    intervalIntegral.integral_congr fun mu _ => by ring
  rw [e, intervalIntegral.integral_add i3 intervalIntegrable_const,
    intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, ← hm] at h0
  norm_num at h0
  nlinarith

/-- `|A_1 h - A_2 h| ≤ (2/r) δ(x) |x - a| ∫ φ(w) ∫_1^2 |Dh(c_μ + ρ w)| dμ dw`. -/
theorem abs_steinAvg_sub_le (hr : 0 < r) {h : Vec d → ℝ} (hh : ContDiff ℝ 1 h) (x : Vec d) :
    |steinAvg U a r 1 h x - steinAvg U a r 2 h x| ≤
      (2 / r * euclideanInfDist U x * ‖x - a‖) * ∫ w, steinBump d w *
        ∫ mu in (1 : ℝ)..2, ‖fderiv ℝ h (steinCenter U a r mu x + steinRadius U x • w)‖ := by
  have hgc : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have hSc : Continuous fun p : Vec d × ℝ => steinCenter U a r p.2 x + steinRadius U x • p.1 := by
    unfold steinCenter
    fun_prop
  have hGc : Continuous fun w : Vec d =>
      ∫ mu in (1 : ℝ)..2, ‖fderiv ℝ h (steinCenter U a r mu x + steinRadius U x • w)‖ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun w mu => ‖fderiv ℝ h (steinCenter U a r mu x + steinRadius U x • w)‖)
      (hgc.comp hSc).norm 1 2
  have hS1 : Continuous fun w : Vec d => steinCenter U a r 1 x + steinRadius U x • w := by
    fun_prop
  have hS2 : Continuous fun w : Vec d => steinCenter U a r 2 x + steinRadius U x • w := by
    fun_prop
  have hi1 : Integrable fun w => steinBump d w * h (steinCenter U a r 1 x + steinRadius U x • w) :=
    (continuous_steinBump.mul (hh.continuous.comp hS1)).integrable_of_hasCompactSupport
      hasCompactSupport_steinBump.mul_right
  have hi2 : Integrable fun w => steinBump d w * h (steinCenter U a r 2 x + steinRadius U x • w) :=
    (continuous_steinBump.mul (hh.continuous.comp hS2)).integrable_of_hasCompactSupport
      hasCompactSupport_steinBump.mul_right
  have hbi : Integrable fun w => (2 / r * euclideanInfDist U x * ‖x - a‖) * (steinBump d w *
      ∫ mu in (1 : ℝ)..2, ‖fderiv ℝ h (steinCenter U a r mu x + steinRadius U x • w)‖) :=
    (continuous_const.mul (continuous_steinBump.mul hGc)).integrable_of_hasCompactSupport
      (hasCompactSupport_steinBump.mul_right.mul_left)
  rw [steinAvg, steinAvg, ← integral_sub hi1 hi2, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hbi (ae_of_all _ fun w => ?_)
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (steinBump_nonneg w), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (abs_steinSample_sub_le (U := U) (a := a) hr hh x w)
    (steinBump_nonneg w)

/-- Jensen in `w` and in `μ`. -/
theorem sq_integral_steinBump_intervalIntegral_le {h : Vec d → ℝ} (hh : ContDiff ℝ 1 h)
    (lamc : ℝ → Vec d) (ρ : ℝ) (hc : Continuous lamc) :
    (∫ w, steinBump d w * ∫ mu in (1 : ℝ)..2, ‖fderiv ℝ h (lamc mu + ρ • w)‖) ^ 2 ≤
      ∫ w, steinBump d w * ∫ mu in (1 : ℝ)..2, ‖fderiv ℝ h (lamc mu + ρ • w)‖ ^ 2 := by
  have hgc : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have hp : Continuous fun p : Vec d × ℝ => lamc p.2 + ρ • p.1 := by fun_prop
  have hfc : Continuous fun p : Vec d × ℝ => ‖fderiv ℝ h (lamc p.2 + ρ • p.1)‖ :=
    (hgc.comp hp).norm
  have hGc : Continuous fun w : Vec d => ∫ mu in (1 : ℝ)..2, ‖fderiv ℝ h (lamc mu + ρ • w)‖ :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun w mu => ‖fderiv ℝ h (lamc mu + ρ • w)‖) hfc 1 2
  have hfc2 : Continuous fun p : Vec d × ℝ => ‖fderiv ℝ h (lamc p.2 + ρ • p.1)‖ ^ 2 := hfc.pow 2
  have hJc : Continuous fun w : Vec d => ∫ mu in (1 : ℝ)..2, ‖fderiv ℝ h (lamc mu + ρ • w)‖ ^ 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun w mu => ‖fderiv ℝ h (lamc mu + ρ • w)‖ ^ 2) hfc2 1 2
  have hiG : Integrable fun w => steinBump d w *
      (∫ mu in (1 : ℝ)..2, ‖fderiv ℝ h (lamc mu + ρ • w)‖) ^ 2 :=
    (continuous_steinBump.mul (hGc.pow 2)).integrable_of_hasCompactSupport
      hasCompactSupport_steinBump.mul_right
  have hiJ : Integrable fun w => steinBump d w *
      ∫ mu in (1 : ℝ)..2, ‖fderiv ℝ h (lamc mu + ρ • w)‖ ^ 2 :=
    (continuous_steinBump.mul hJc).integrable_of_hasCompactSupport
      hasCompactSupport_steinBump.mul_right
  refine (sq_integral_steinBump_mul_le hiG).trans (integral_mono hiG hiJ fun w => ?_)
  exact mul_le_mul_of_nonneg_left
    (sq_intervalIntegral_le_sd (hfc.comp (continuous_const.prodMk continuous_id)))
    (steinBump_nonneg w)

/-- **The pointwise bound of the difference**: on `T`,
`((A_1 h - A_2 h)/δ)² ≤ κ² ∫ φ(w) ∫_1^2 |Dh(c_μ + ρ w)|² dμ dw`, `κ = (2/r)(r/8 + R₀)`. -/
theorem sq_steinAvg_sub_div_le (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r) {R₀ : ℝ}
    (hR : U ⊆ ball a R₀) {h : Vec d → ℝ} (hh : ContDiff ℝ 1 h) {x : Vec d}
    (hxU : x ∉ closure U) (hδ : euclideanInfDist U x ≤ r / 8) :
    ((steinAvg U a r 1 h x - steinAvg U a r 2 h x) / euclideanInfDist U x) ^ 2 ≤
      (2 / r * (r / 8 + R₀)) ^ 2 * ∫ w, steinBump d w *
        ∫ mu in (1 : ℝ)..2, ‖fderiv ℝ h (steinCenter U a r mu x + steinRadius U x • w)‖ ^ 2 := by
  have hδ0 : 0 < euclideanInfDist U x := (euclideanInfDist_pos_iff hne).2 hxU
  have hQ := abs_steinAvg_sub_le (U := U) (a := a) hr hh x
  have hJen := sq_integral_steinBump_intervalIntegral_le hh
    (fun mu => steinCenter U a r mu x) (steinRadius U x)
    (by unfold steinCenter; fun_prop)
  generalize hI : (∫ w, steinBump d w *
    ∫ mu in (1 : ℝ)..2, ‖fderiv ℝ h (steinCenter U a r mu x + steinRadius U x • w)‖) = I at hQ hJen
  generalize hJ : (∫ w, steinBump d w *
    ∫ mu in (1 : ℝ)..2, ‖fderiv ℝ h (steinCenter U a r mu x + steinRadius U x • w)‖ ^ 2) = J
    at hJen ⊢
  generalize hD : steinAvg U a r 1 h x - steinAvg U a r 2 h x = D at hQ ⊢
  have hr2 : 0 ≤ 2 / r := div_nonneg two_pos.le hr.le
  have hxa : ‖x - a‖ ≤ r / 8 + R₀ :=
    (norm_le_euclideanNorm_sd _).trans ((euclideanNorm_sub_le_steinDist hU hne hR x).trans
      (by linarith))
  generalize hκ : 2 / r * (r / 8 + R₀) = κ
  have hkκ : 2 / r * euclideanInfDist U x * ‖x - a‖ ≤ κ * euclideanInfDist U x := by
    rw [← hκ]
    calc 2 / r * euclideanInfDist U x * ‖x - a‖ = 2 / r * ‖x - a‖ * euclideanInfDist U x := by
          ring
      _ ≤ 2 / r * (r / 8 + R₀) * euclideanInfDist U x :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxa hr2) hδ0.le
  generalize hδ' : euclideanInfDist U x = δ at hkκ hQ hδ0 ⊢
  generalize hk : 2 / r * δ * ‖x - a‖ = k at hkκ hQ
  have hk0 : 0 ≤ k := hk ▸ mul_nonneg (mul_nonneg hr2 hδ0.le) (norm_nonneg _)
  have hD2 : D ^ 2 ≤ (k * I) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hQ 2
  have hk2 : k ^ 2 ≤ (κ * δ) ^ 2 := pow_le_pow_left₀ hk0 hkκ 2
  have hJ0 : 0 ≤ J := (sq_nonneg I).trans hJen
  rw [div_pow, div_le_iff₀ (pow_pos hδ0 2)]
  calc D ^ 2 ≤ k ^ 2 * I ^ 2 := by rw [← mul_pow]; exact hD2
    _ ≤ (κ * δ) ^ 2 * J := mul_le_mul hk2 hJen (sq_nonneg _) (sq_nonneg _)
    _ = κ ^ 2 * J * δ ^ 2 := by ring

/-- The bound of `sq_steinAvg_sub_div_le` in `ℝ≥0∞`, with the integral in `μ` outside. -/
theorem ofReal_sq_steinAvg_sub_div_le (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r)
    {R₀ : ℝ} (hR : U ⊆ ball a R₀) {h : Vec d → ℝ} (hh : ContDiff ℝ 1 h) {x : Vec d}
    (hxU : x ∉ closure U) (hδ : euclideanInfDist U x ≤ r / 8) :
    ENNReal.ofReal (((steinAvg U a r 1 h x - steinAvg U a r 2 h x) / euclideanInfDist U x) ^ 2) ≤
      ENNReal.ofReal ((2 / r * (r / 8 + R₀)) ^ 2) * ∫⁻ mu in Ioc (1 : ℝ) 2, ∫⁻ w,
        ENNReal.ofReal (steinBump d w) * ENNReal.ofReal
          (‖fderiv ℝ h (steinCenter U a r mu x + steinRadius U x • w)‖ ^ 2) := by
  have hgc : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have hSc : Continuous fun p : Vec d × ℝ => steinCenter U a r p.2 x + steinRadius U x • p.1 := by
    unfold steinCenter
    fun_prop
  have hfc : Continuous fun p : Vec d × ℝ =>
      ‖fderiv ℝ h (steinCenter U a r p.2 x + steinRadius U x • p.1)‖ ^ 2 :=
    (hgc.comp hSc).norm.pow 2
  have hJc : Continuous fun w : Vec d =>
      ∫ mu in (1 : ℝ)..2, ‖fderiv ℝ h (steinCenter U a r mu x + steinRadius U x • w)‖ ^ 2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun w mu => ‖fderiv ℝ h (steinCenter U a r mu x + steinRadius U x • w)‖ ^ 2) hfc 1 2
  refine (ENNReal.ofReal_le_ofReal (sq_steinAvg_sub_div_le hU hne hr hR hh hxU hδ)).trans
    (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  have hiJ : Integrable fun w : Vec d => steinBump d w *
      ∫ mu in (1 : ℝ)..2, ‖fderiv ℝ h (steinCenter U a r mu x + steinRadius U x • w)‖ ^ 2 :=
    (continuous_steinBump.mul hJc).integrable_of_hasCompactSupport
      hasCompactSupport_steinBump.mul_right
  have hnn : 0 ≤ᵐ[volume] fun w : Vec d => steinBump d w *
      ∫ mu in (1 : ℝ)..2, ‖fderiv ℝ h (steinCenter U a r mu x + steinRadius U x • w)‖ ^ 2 :=
    ae_of_all _ fun w => mul_nonneg (steinBump_nonneg w)
      (intervalIntegral.integral_nonneg one_le_two fun _ _ => sq_nonneg _)
  rw [ofReal_integral_eq_lintegral_ofReal hiJ hnn]
  have hJw : ∀ w : Vec d, ENNReal.ofReal (steinBump d w *
      ∫ mu in (1 : ℝ)..2, ‖fderiv ℝ h (steinCenter U a r mu x + steinRadius U x • w)‖ ^ 2) =
      ∫⁻ mu in Ioc (1 : ℝ) 2, ENNReal.ofReal (steinBump d w) * ENNReal.ofReal
        (‖fderiv ℝ h (steinCenter U a r mu x + steinRadius U x • w)‖ ^ 2) := fun w => by
    have hγ : Continuous fun mu : ℝ => steinCenter U a r mu x + steinRadius U x • w := by
      unfold steinCenter
      fun_prop
    have hcw : Continuous fun mu : ℝ =>
        ‖fderiv ℝ h (steinCenter U a r mu x + steinRadius U x • w)‖ ^ 2 :=
      (hgc.comp hγ).norm.pow 2
    rw [ENNReal.ofReal_mul (steinBump_nonneg w), intervalIntegral.integral_of_le one_le_two,
      ofReal_integral_eq_lintegral_ofReal (hcw.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_of_all _ fun _ => sq_nonneg _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_congr hJw]
  refine lintegral_lintegral_swap ?_
  exact ((continuous_steinBump.measurable.ennreal_ofReal.comp measurable_fst).mul
    ((hgc.comp hSc).norm.pow 2).measurable.ennreal_ofReal).aemeasurable

/-- **The difference of the two averages divided by `δ`, in `L²(T)`**: for `h ∈ C¹`,
`∫_T ((A_1 h - A_2 h)/δ)² ≤ C ∫_U |Dh|²`. Pointwise, `A_1 h - A_2 h` is an average of differences
of `h` along the segments `μ ↦ c_μ(x) + ρ(x) w`, `μ ∈ [1, 2]`, of length `(2/r) δ(x) |x - a|`
(`abs_steinSample_sub_le`); by Jensen in `w` and in `μ` and by Tonelli in `μ`, the kernel bound
of each `A_μ` gives the claim. -/
theorem exists_lintegral_steinRegion_sq_steinAvg_sub_div_le (hU : Convex ℝ U) (hUo : IsOpen U)
    (hne : U.Nonempty) (hr : 0 < r) (ha : ball a r ⊆ U) {R₀ : ℝ} (hR : U ⊆ ball a R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Vec d → ℝ, ContDiff ℝ 1 h →
      ∫⁻ x in steinRegion U r, ENNReal.ofReal
          (((steinAvg U a r 1 h x - steinAvg U a r 2 h x) / euclideanInfDist U x) ^ 2) ≤
        ENNReal.ofReal C * ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ h y‖ ^ 2) := by
  obtain ⟨C, hC, hK⟩ := exists_lintegral_steinRegion_bump_le hU hUo hne hr ha hR
  refine ⟨(2 / r * (r / 8 + R₀)) ^ 2 * C, by positivity, fun h hh => ?_⟩
  have hgc : Continuous (fderiv ℝ h) := hh.continuous_fderiv one_ne_zero
  have hFm : Measurable fun y => ENNReal.ofReal (‖fderiv ℝ h y‖ ^ 2) :=
    ((hgc.norm.pow 2).measurable).ennreal_ofReal
  have hjoint : Continuous fun q : (Vec d × ℝ) × Vec d =>
      steinCenter U a r q.1.2 q.1.1 + steinRadius U q.1.1 • q.2 := by
    have hδc := continuous_euclideanInfDist U
    unfold steinCenter steinRadius
    fun_prop
  have hpm : Measurable fun p : (Vec d × ℝ) × Vec d => ENNReal.ofReal (steinBump d p.2) *
      ENNReal.ofReal
        (‖fderiv ℝ h (steinCenter U a r p.1.2 p.1.1 + steinRadius U p.1.1 • p.2)‖ ^ 2) :=
    (continuous_steinBump.measurable.ennreal_ofReal.comp measurable_snd).mul
      (hFm.comp hjoint.measurable)
  have hGm : Measurable fun q : Vec d × ℝ => ∫⁻ w, ENNReal.ofReal (steinBump d w) *
      ENNReal.ofReal (‖fderiv ℝ h (steinCenter U a r q.2 q.1 + steinRadius U q.1 • w)‖ ^ 2) :=
    hpm.lintegral_prod_right'
  have hT := measurableSet_steinRegion U r
  calc ∫⁻ x in steinRegion U r, ENNReal.ofReal
        (((steinAvg U a r 1 h x - steinAvg U a r 2 h x) / euclideanInfDist U x) ^ 2)
      ≤ ∫⁻ x in steinRegion U r, ENNReal.ofReal ((2 / r * (r / 8 + R₀)) ^ 2) *
          ∫⁻ mu in Ioc (1 : ℝ) 2, ∫⁻ w, ENNReal.ofReal (steinBump d w) * ENNReal.ofReal
            (‖fderiv ℝ h (steinCenter U a r mu x + steinRadius U x • w)‖ ^ 2) :=
        setLIntegral_mono' hT fun x hx => ofReal_sq_steinAvg_sub_div_le hU hne hr hR hh hx.1 hx.2
    _ = ENNReal.ofReal ((2 / r * (r / 8 + R₀)) ^ 2) * ∫⁻ mu in Ioc (1 : ℝ) 2,
          ∫⁻ x in steinRegion U r, ∫⁻ w, ENNReal.ofReal (steinBump d w) * ENNReal.ofReal
            (‖fderiv ℝ h (steinCenter U a r mu x + steinRadius U x • w)‖ ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_lintegral_swap hGm.aemeasurable
    _ ≤ ENNReal.ofReal ((2 / r * (r / 8 + R₀)) ^ 2) * ∫⁻ _mu in Ioc (1 : ℝ) 2,
          ENNReal.ofReal C * ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ h y‖ ^ 2) := by
        refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun mu hmu => ?_) _
        exact hK mu hmu.1.le hmu.2 _ hFm
    _ = ENNReal.ofReal ((2 / r * (r / 8 + R₀)) ^ 2 * C) *
          ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ h y‖ ^ 2) := by
        rw [setLIntegral_const, Real.volume_Ioc, ENNReal.ofReal_mul (sq_nonneg _)]
        norm_num
        ring

end QSH
