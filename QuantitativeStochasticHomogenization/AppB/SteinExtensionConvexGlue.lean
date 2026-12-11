import QuantitativeStochasticHomogenization.AppB.SteinExtensionConvexHessian

/-!
# Proposition B.14 on convex domains: Stein's extension across `∂U`

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.14 (AKM 28487-28505: citation of Stein;
statement), the extension theorem. Filled gap: the book gives no proof and cites Stein, Chapter VI.
The construction versus Stein's weight `ψ`: see the Filled gap note of
`AppB/SteinExtensionConvex.lean`. Plan row X4, the step after
`AppB/SteinExtensionConvexHessian.lean`: the extension of a smooth `u` across `∂U`. Here
`u ∈ C²(ℝ^d)` with `‖Du‖ ≤ M₁` and `‖D²u‖ ≤ M`, and `κ = steinLipConst`.

* `abs_sub_le_of_forall_eventually`: local Lipschitz bounds `|f z - f x| ≤ (L + ε) ‖z - x‖` at every
  point give `|f y - f x| ≤ L ‖y - x‖` (continuous induction along segments). This is the step
  from the local bounds below to a global Lipschitz bound of the gradient.
* `norm_steinSample_sub_le`: for `x₀ ∈ Ū` the samples of `x` lie within `κ ‖x - x₀‖` of `x₀`, since
  `δ(x) ≤ |x - x₀|`. Hence `abs_steinAvgW_le_of_bound` and `abs_steinAvgW_sub_le`: an average is
  controlled by the values of the function near `x₀`.
* `abs_steinRaw_sub_le`: Taylor's bound
  `|(2 A_1 - A_2) u(x) - u(x₀) - Du(x₀)(x - x₀)| ≤ 3 M κ² ‖x - x₀‖²`, because affine functions are
  reproduced (`steinRaw_affine`).
* `abs_steinNormalCoeff_le`: `|P(x)| ≤ c_P M κ ‖x - x₀‖`. Then `abs_fderiv_steinRaw_apply_sub_le`:
  the gradient of `2 A_1 u - A_2 u` at `x ∉ Ū` is within `c M κ ‖x - x₀‖` of `Du(x₀)`.
* `steinGlue u` (`u` on `Ū`, `2 A_1 u - A_2 u` outside) is differentiable everywhere, with
  derivative `steinGlueDeriv u` (`hasFDerivAt_steinGlue`).
* `abs_steinGlueDeriv_sub_le_of_mem`: that derivative is Lipschitz at the points of `Ū`.

Audit ra180, item 3 (the identification of the second derivatives almost everywhere): closed in
`AppB/SteinExtensionConvexH2.lean` (`ae_abs_lineDeriv_steinExtDeriv_le`).
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Local Lipschitz bounds give a global one -/

/-- **Local to global Lipschitz bounds**: a continuous `f` such that for every `x` and `ε > 0`,
`|f z - f x| ≤ (L + ε) ‖z - x‖` for `z` near `x`, satisfies `|f y - f x| ≤ L ‖y - x‖`
(continuous induction along the segment `[x, y]`). -/
theorem abs_sub_le_of_forall_eventually {f : Vec d → ℝ} (hf : Continuous f) {L : ℝ}
    (h : ∀ x, ∀ ε > 0, ∀ᶠ z in 𝓝 x, |f z - f x| ≤ (L + ε) * ‖z - x‖) (x y : Vec d) :
    |f y - f x| ≤ L * ‖y - x‖ := by
  set γ : ℝ → Vec d := fun t => x + t • (y - x) with hγ
  have hγc : Continuous γ := by fun_prop
  have hγd : ∀ s t : ℝ, ‖γ s - γ t‖ = |s - t| * ‖y - x‖ := fun s t => by
    simp only [hγ]
    rw [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have key : ∀ ε > 0, |f y - f x| ≤ (L + ε) * ‖y - x‖ := by
    intro ε hε
    set S := {t : ℝ | |f (γ t) - f x| ≤ (L + ε) * ‖y - x‖ * t} with hS
    have hSc : IsClosed (S ∩ Icc 0 1) :=
      (isClosed_le ((hf.comp hγc).sub continuous_const).abs
        (continuous_const.mul continuous_id)).inter isClosed_Icc
    have h0 : (0 : ℝ) ∈ S := by
      show |f (γ 0) - f x| ≤ (L + ε) * ‖y - x‖ * 0
      simp [hγ]
    have h1 : (1 : ℝ) ∈ S := by
      refine hSc.mem_of_ge_of_forall_exists_gt h0 zero_le_one fun t ht => ?_
      have htS : |f (γ t) - f x| ≤ (L + ε) * ‖y - x‖ * t := ht.1
      have hev : ∀ᶠ s in 𝓝 t, |f (γ s) - f (γ t)| ≤ (L + ε) * ‖γ s - γ t‖ :=
        (hγc.tendsto t).eventually (h (γ t) ε hε)
      obtain ⟨s, hs1, hs2⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT ht.2.2)).exists
      refine ⟨s, ?_, hs2⟩
      show |f (γ s) - f x| ≤ (L + ε) * ‖y - x‖ * s
      rw [hγd, abs_of_pos (sub_pos.2 hs2.1)] at hs1
      calc |f (γ s) - f x| ≤ |f (γ s) - f (γ t)| + |f (γ t) - f x| := abs_sub_le _ _ _
        _ ≤ (L + ε) * ((s - t) * ‖y - x‖) + (L + ε) * ‖y - x‖ * t := add_le_add hs1 htS
        _ = (L + ε) * ‖y - x‖ * s := by ring
    have h1' : |f (γ 1) - f x| ≤ (L + ε) * ‖y - x‖ * 1 := h1
    have e : γ 1 = y := by simp [hγ]
    rwa [e, mul_one] at h1'
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hn := norm_nonneg (y - x)
  have h1 := key (ε / (‖y - x‖ + 1)) (by positivity)
  have h2 : ε / (‖y - x‖ + 1) * ‖y - x‖ ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [add_mul] at h1
  linarith

/-! ## Averages near a point of `Ū` -/

/-- The constant of `norm_steinSample_sub_le`. -/
def steinLipConst (d : ℕ) (r R₀ : ℝ) : ℝ := 1 + Real.sqrt d * (4 / r * (r / 8 + R₀) + 1)

variable {U : Set (Vec d)} {a : Vec d} {r : ℝ}

private theorem norm_le_euclideanNorm_gl (v : Vec d) : ‖v‖ ≤ euclideanNorm v := by
  refine (pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg v)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  unfold euclideanNorm
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have := Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)
  simpa [euclideanSq, dot, pow_two] using this

private theorem euclideanNorm_le_sqrt_mul_norm_gl (v : Vec d) :
    euclideanNorm v ≤ Real.sqrt d * ‖v‖ := by
  unfold euclideanNorm
  rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (Nat.cast_nonneg d)]
  refine Real.sqrt_le_sqrt ?_
  have h : ∀ j ∈ Finset.univ, v j * v j ≤ ‖v‖ ^ 2 := fun j _ => by
    have hj : |v j| ≤ ‖v‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm v j
    calc v j * v j = |v j| ^ 2 := by rw [sq_abs, pow_two]
      _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hj 2
  have := Finset.sum_le_sum h
  simpa [euclideanSq, dot] using this

theorem steinLipConst_nonneg (hr : 0 < r) {R₀ : ℝ} (hR₀ : 0 ≤ r / 8 + R₀) :
    0 ≤ steinLipConst d r R₀ := by
  unfold steinLipConst
  positivity

/-- **The samples stay near a point of `Ū`**: for `x₀ ∈ Ū`, `δ(x) ≤ r/8`, `λ ∈ [0, 2]` and
`‖w‖ ≤ 1`, `‖c_λ(x) + ρ(x) w - x₀‖ ≤ κ ‖x - x₀‖`, since `δ(x) ≤ |x - x₀| ≤ √d ‖x - x₀‖`. -/
theorem norm_steinSample_sub_le (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r) {R₀ : ℝ}
    (hR : U ⊆ ball a R₀) {x x₀ : Vec d} (hx₀ : x₀ ∈ closure U)
    (hδ : euclideanInfDist U x ≤ r / 8) {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2) {w : Vec d}
    (hw : ‖w‖ ≤ 1) :
    ‖steinCenter U a r lam x + steinRadius U x • w - x₀‖ ≤
      steinLipConst d r R₀ * ‖x - x₀‖ := by
  have hδ0 := euclideanInfDist_nonneg U x
  have hsd := Real.sqrt_nonneg (d : ℝ)
  have hxa : ‖x - a‖ ≤ r / 8 + R₀ :=
    (norm_le_euclideanNorm_gl _).trans ((euclideanNorm_sub_le_steinDist hU hne hR x).trans
      (by linarith))
  have hδx : euclideanInfDist U x ≤ Real.sqrt d * ‖x - x₀‖ :=
    (euclideanInfDist_le x hx₀).trans (euclideanNorm_le_sqrt_mul_norm_gl _)
  have hρ : steinRadius U x ≤ euclideanInfDist U x := by
    unfold steinRadius
    exact div_le_self hδ0 (by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith)
  have hρ0 : 0 ≤ steinRadius U x := by
    unfold steinRadius
    positivity
  have e : steinCenter U a r lam x + steinRadius U x • w - x₀ =
      (x - x₀) - (lam * (2 / r) * euclideanInfDist U x) • (x - a) + steinRadius U x • w := by
    unfold steinCenter
    abel
  have ht : lam * (2 / r) * euclideanInfDist U x ≤ 4 / r * euclideanInfDist U x := by
    have : lam * (2 / r) ≤ 4 / r := by
      rw [show (4 : ℝ) / r = 2 * (2 / r) by ring]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    exact mul_le_mul_of_nonneg_right this hδ0
  rw [e]
  calc ‖(x - x₀) - (lam * (2 / r) * euclideanInfDist U x) • (x - a) + steinRadius U x • w‖
      ≤ ‖x - x₀‖ + (4 / r * euclideanInfDist U x) * (r / 8 + R₀) + euclideanInfDist U x := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add le_rfl ?_)) ?_)
        · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul ht hxa (norm_nonneg _) (by positivity)
        · rw [norm_smul, Real.norm_of_nonneg hρ0]
          exact (mul_le_of_le_one_right hρ0 hw).trans hρ
    _ = ‖x - x₀‖ + euclideanInfDist U x * (4 / r * (r / 8 + R₀) + 1) := by ring
    _ ≤ ‖x - x₀‖ + Real.sqrt d * ‖x - x₀‖ * (4 / r * (r / 8 + R₀) + 1) := by
        have : 0 ≤ 4 / r * (r / 8 + R₀) + 1 := by
          have := (norm_nonneg _).trans hxa
          positivity
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hδx this)
    _ = steinLipConst d r R₀ * ‖x - x₀‖ := by
        unfold steinLipConst
        ring

/-- **A bound on the samples bounds the average**: if `|g| ≤ B` on the ball
`‖y - x₀‖ ≤ κ ‖x - x₀‖` and `|ψ| ≤ φ`, then `|A^ψ_λ g(x)| ≤ B`. -/
theorem abs_steinAvgW_le_of_bound (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r) {R₀ : ℝ}
    (hR : U ⊆ ball a R₀) {ψ : Vec d → ℝ} (hψφ : ∀ w, |ψ w| ≤ steinBump d w) {g : Vec d → ℝ}
    {B : ℝ} {x x₀ : Vec d} (hx₀ : x₀ ∈ closure U) (hδ : euclideanInfDist U x ≤ r / 8)
    {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2)
    (hg : ∀ y, ‖y - x₀‖ ≤ steinLipConst d r R₀ * ‖x - x₀‖ → |g y| ≤ B) :
    |steinAvgW U a r lam ψ g x| ≤ B := by
  have hxa : ‖x - a‖ ≤ r / 8 + R₀ :=
    (norm_le_euclideanNorm_gl _).trans ((euclideanNorm_sub_le_steinDist hU hne hR x).trans
      (by linarith [euclideanInfDist_nonneg U x]))
  have hκ := steinLipConst_nonneg (d := d) hr ((norm_nonneg _).trans hxa)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hg x₀ (by simpa using mul_nonneg hκ (norm_nonneg _)))
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_steinBump.mul_const B)
    (ae_of_all _ fun w => ?_)).trans_eq (by rw [integral_mul_const, integral_steinBump, one_mul])
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hw : steinBump d w = 0
  · have : ψ w = 0 := abs_nonpos_iff.1 (hw ▸ hψφ w)
    simp [this, hw]
  exact mul_le_mul (hψφ w) (hg _ (norm_steinSample_sub_le hU hne hr hR hx₀ hδ h0 h2
    (norm_lt_one_of_steinBump_ne_zero hw).le)) (abs_nonneg _) (steinBump_nonneg w)

private theorem integrable_steinAvgW_gl {ψ g : Vec d → ℝ} (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) (hg : Continuous g) (c : Vec d) (ρ : ℝ) :
    Integrable fun w => ψ w * g (c + ρ • w) :=
  (hψ.mul (hg.comp (by fun_prop))).integrable_of_hasCompactSupport hψs.mul_right

/-- `A^ψ_λ(g - b) = A^ψ_λ g - (∫ ψ) b`. -/
theorem steinAvgW_sub_const {ψ g : Vec d → ℝ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hg : Continuous g) (lam b : ℝ) (x : Vec d) :
    steinAvgW U a r lam ψ (fun y => g y - b) x = steinAvgW U a r lam ψ g x - (∫ w, ψ w) * b := by
  unfold steinAvgW
  rw [← integral_mul_const, ← integral_sub (integrable_steinAvgW_gl hψ hψs hg _ _)
    ((hψ.integrable_of_hasCompactSupport hψs).mul_const b)]
  exact integral_congr_ae (ae_of_all _ fun w => by ring)

/-- `A_λ(g - h) = A_λ g - A_λ h` for continuous `g`, `h`. -/
theorem steinAvg_sub {g h : Vec d → ℝ} (hg : Continuous g) (hh : Continuous h) (lam : ℝ)
    (x : Vec d) :
    steinAvg U a r lam (fun y => g y - h y) x =
      steinAvg U a r lam g x - steinAvg U a r lam h x := by
  unfold steinAvg
  rw [← integral_sub (integrable_steinAvgW_gl continuous_steinBump hasCompactSupport_steinBump
    hg _ _) (integrable_steinAvgW_gl continuous_steinBump hasCompactSupport_steinBump hh _ _)]
  exact integral_congr_ae (ae_of_all _ fun w => by ring)

/-- **Averages of a function Lipschitz at `x₀`**: if `|h(y) - h(x₀)| ≤ M ‖y - x₀‖` and
`|ψ| ≤ φ`, then `|A^ψ_λ h(x) - (∫ ψ) h(x₀)| ≤ M κ ‖x - x₀‖`. -/
theorem abs_steinAvgW_sub_le (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r) {R₀ : ℝ}
    (hR : U ⊆ ball a R₀) {ψ : Vec d → ℝ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hψφ : ∀ w, |ψ w| ≤ steinBump d w) {h : Vec d → ℝ} (hh : Continuous h) {M : ℝ}
    (hM0 : 0 ≤ M) {x x₀ : Vec d} (hM : ∀ y, |h y - h x₀| ≤ M * ‖y - x₀‖)
    (hx₀ : x₀ ∈ closure U) (hδ : euclideanInfDist U x ≤ r / 8) {lam : ℝ} (h0 : 0 ≤ lam)
    (h2 : lam ≤ 2) :
    |steinAvgW U a r lam ψ h x - (∫ w, ψ w) * h x₀| ≤
      M * (steinLipConst d r R₀ * ‖x - x₀‖) := by
  rw [← steinAvgW_sub_const hψ hψs hh]
  exact abs_steinAvgW_le_of_bound hU hne hr hR hψφ hx₀ hδ h0 h2 fun y hy =>
    (hM y).trans (mul_le_mul_of_nonneg_left hy hM0)

theorem abs_steinBump_le_self (w : Vec d) : |steinBump d w| ≤ steinBump d w :=
  (abs_of_nonneg (steinBump_nonneg w)).le

theorem abs_steinBump_mul_apply_le (k : Fin d) (w : Vec d) :
    |steinBump d w * w k| ≤ steinBump d w := by
  rw [abs_mul, abs_of_nonneg (steinBump_nonneg w)]
  by_cases hw : steinBump d w = 0
  · simp [hw]
  refine mul_le_of_le_one_right (steinBump_nonneg w) ?_
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm w k).trans (norm_lt_one_of_steinBump_ne_zero hw).le

/-! ## Taylor's bound for `2 A_1 u - A_2 u` at a point of `Ū` -/

/-- `‖Du(y) - Du(x)‖ ≤ M ‖y - x‖` when `‖D²u‖ ≤ M`. -/
theorem norm_fderiv_sub_le {u : Vec d → ℝ} (hu : ContDiff ℝ 2 u) {M : ℝ}
    (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M) (x y : Vec d) :
    ‖fderiv ℝ u y - fderiv ℝ u x‖ ≤ M * ‖y - x‖ :=
  convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hu.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z)
    (fun z _ => hM z) (mem_univ x) (mem_univ y)

/-- **Taylor's bound**: `|u(y) - u(x) - Du(x)(y - x)| ≤ M ‖y - x‖²` when `‖D²u‖ ≤ M`. -/
theorem abs_sub_sub_fderiv_le {u : Vec d → ℝ} (hu : ContDiff ℝ 2 u) {M : ℝ}
    (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M) (x y : Vec d) :
    |u y - u x - fderiv ℝ u x (y - x)| ≤ M * ‖y - x‖ ^ 2 := by
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  set g : Vec d → ℝ := fun z => u z - fderiv ℝ u x z with hg
  have hgd : ∀ z, HasFDerivAt g (fderiv ℝ u z - fderiv ℝ u x) z := fun z =>
    (hd z).hasFDerivAt.sub (fderiv ℝ u x).hasFDerivAt
  have hb : ∀ z ∈ Metric.closedBall x ‖y - x‖, ‖fderiv ℝ g z‖ ≤ M * ‖y - x‖ := fun z hz => by
    rw [(hgd z).fderiv]
    refine (norm_fderiv_sub_le hu hM x z).trans ?_
    have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ ‖fderiv ℝ (fderiv ℝ u) x‖).trans (hM x)
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    exact mul_le_mul_of_nonneg_left hz hM0
  have := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hgd z).differentiableAt) hb (Metric.mem_closedBall_self (norm_nonneg _))
    (by rw [Metric.mem_closedBall, dist_eq_norm])
  rw [Real.norm_eq_abs] at this
  have e : g y - g x = u y - u x - fderiv ℝ u x (y - x) := by
    simp only [hg, map_sub]
    ring
  rw [← e]
  calc |g y - g x| ≤ M * ‖y - x‖ * ‖y - x‖ := this
    _ = M * ‖y - x‖ ^ 2 := by ring

private theorem clm_apply_eq_dot_gl (L : Vec d →L[ℝ] ℝ) (v : Vec d) :
    L v = dot (fun k => L (unitVector k)) v := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum, dot]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : (Pi.single k (v k) : Vec d) = v k • unitVector k := by
    ext j
    by_cases hj : j = k
    · subst hj
      simp [unitVector]
    · simp [unitVector, hj]
  rw [e, map_smul, smul_eq_mul, mul_comm]

/-- **Taylor's bound for Stein's combination at a point of `Ū`**: for `u ∈ C²` with
`‖D²u‖ ≤ M`, `x₀ ∈ Ū` and `δ(x) ≤ r/8`,
`|(2 A_1 - A_2) u(x) - u(x₀) - Du(x₀)(x - x₀)| ≤ 3 M κ² ‖x - x₀‖²` (affine functions are
reproduced, `steinRaw_affine`). -/
theorem abs_steinRaw_sub_le (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r) {R₀ : ℝ}
    (hR : U ⊆ ball a R₀) {u : Vec d → ℝ} (hu : ContDiff ℝ 2 u) {M : ℝ}
    (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M) {x x₀ : Vec d} (hx₀ : x₀ ∈ closure U)
    (hδ : euclideanInfDist U x ≤ r / 8) :
    |steinRaw U a r u x - u x₀ - fderiv ℝ u x₀ (x - x₀)| ≤
      3 * (M * (steinLipConst d r R₀ * ‖x - x₀‖) ^ 2) := by
  set β : Vec d := fun k => fderiv ℝ u x₀ (unitVector k) with hβ
  set c : ℝ := u x₀ - dot β x₀ with hc
  have hℓ : ∀ y, c + dot β y = u x₀ + fderiv ℝ u x₀ (y - x₀) := fun y => by
    rw [clm_apply_eq_dot_gl (fderiv ℝ u x₀) (y - x₀), hc]
    simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  have huc : Continuous u := hu.continuous
  have hℓc : Continuous fun y => c + dot β y := by
    unfold dot
    fun_prop
  set g : Vec d → ℝ := fun y => u y - (c + dot β y) with hg
  have hgb : ∀ y, ‖y - x₀‖ ≤ steinLipConst d r R₀ * ‖x - x₀‖ →
      |g y| ≤ M * (steinLipConst d r R₀ * ‖x - x₀‖) ^ 2 := fun y hy => by
    have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ ‖fderiv ℝ (fderiv ℝ u) x₀‖).trans (hM x₀)
    rw [hg]
    simp only
    rw [hℓ y, ← sub_sub]
    exact (abs_sub_sub_fderiv_le hu hM x₀ y).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) hM0)
  have hA : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 2 →
      |steinAvg U a r lam g x| ≤ M * (steinLipConst d r R₀ * ‖x - x₀‖) ^ 2 := fun lam h0 h2 =>
    abs_steinAvgW_le_of_bound hU hne hr hR abs_steinBump_le_self hx₀ hδ h0 h2 hgb
  have hAs : ∀ lam : ℝ, steinAvg U a r lam g x =
      steinAvg U a r lam u x - (c + dot β (steinCenter U a r lam x)) := fun lam => by
    rw [hg, steinAvg_sub huc hℓc, steinAvg_affine]
  have hraw : steinRaw U a r u x - u x₀ - fderiv ℝ u x₀ (x - x₀) =
      2 * steinAvg U a r 1 g x - steinAvg U a r 2 g x := by
    have h1 := steinRaw_affine (U := U) (a := a) (r := r) c β x
    rw [steinRaw, steinAvg_affine, steinAvg_affine] at h1
    rw [hAs 1, hAs 2, steinRaw]
    have hx := hℓ x
    linarith
  rw [hraw]
  have h1 := hA 1 zero_le_one one_le_two
  have h2 := hA 2 zero_le_two le_rfl
  calc |2 * steinAvg U a r 1 g x - steinAvg U a r 2 g x|
      ≤ 2 * |steinAvg U a r 1 g x| + |steinAvg U a r 2 g x| := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_two]
    _ ≤ _ := by linarith

/-! ## The gradient near a point of `Ū` -/

private theorem norm_unitVector_le_gl (i : Fin d) : ‖(unitVector i : Vec d)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    by_cases hj : j = i
    · subst hj
      simp [unitVector]
    · simp [unitVector, hj]

/-- `|∂_v u(y) - ∂_v u(x₀)| ≤ M ‖y - x₀‖` for `‖v‖ ≤ 1` when `‖D²u‖ ≤ M`. -/
theorem abs_fderiv_apply_sub_le {u : Vec d → ℝ} (hu : ContDiff ℝ 2 u) {M : ℝ}
    (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M) {v : Vec d} (hv : ‖v‖ ≤ 1) (x₀ y : Vec d) :
    |fderiv ℝ u y v - fderiv ℝ u x₀ v| ≤ M * ‖y - x₀‖ := by
  rw [← Real.norm_eq_abs, ← sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans (norm_fderiv_sub_le hu hM x₀ y)

/-- The constant of `abs_steinNormalCoeff_le`. -/
def steinNormalConst (d : ℕ) (r R₀ : ℝ) : ℝ := d * (2 * (4 / r * (r / 8 + R₀)) + 3)

/-- **`P` vanishes to first order at `∂U`**: `|P(x)| ≤ c_P M κ ‖x - x₀‖` for `x₀ ∈ Ū`, since
`(A_1 - A_2)(∂_k u)` and the moments `B^k_λ(∂_k u)` (`∫ φ w_k = 0`) do. -/
theorem abs_steinNormalCoeff_le (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r) {R₀ : ℝ}
    (hR : U ⊆ ball a R₀) {u : Vec d → ℝ} (hu : ContDiff ℝ 2 u) {M : ℝ}
    (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M) {x x₀ : Vec d} (hx₀ : x₀ ∈ closure U)
    (hδ : euclideanInfDist U x ≤ r / 8) :
    |steinNormalCoeff U a r u x| ≤
      steinNormalConst d r R₀ * (M * (steinLipConst d r R₀ * ‖x - x₀‖)) := by
  have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ ‖fderiv ℝ (fderiv ℝ u) x‖).trans (hM x)
  have hxa : ‖x - a‖ ≤ r / 8 + R₀ :=
    (norm_le_euclideanNorm_gl _).trans ((euclideanNorm_sub_le_steinDist hU hne hR x).trans
      (by linarith [euclideanInfDist_nonneg U x]))
  have hR1 : 0 ≤ r / 8 + R₀ := (norm_nonneg _).trans hxa
  set E := M * (steinLipConst d r R₀ * ‖x - x₀‖) with hE
  have hE0 : 0 ≤ E := mul_nonneg hM0 (mul_nonneg (steinLipConst_nonneg hr hR1) (norm_nonneg _))
  set h : Fin d → Vec d → ℝ := fun k y => fderiv ℝ u y (unitVector k) with hhdef
  have hhc : ∀ k, Continuous (h k) := fun k =>
    (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hk : ∀ k y, |h k y - h k x₀| ≤ M * ‖y - x₀‖ := fun k y =>
    abs_fderiv_apply_sub_le hu hM (norm_unitVector_le_gl k) x₀ y
  have hA : ∀ k (lam : ℝ), 0 ≤ lam → lam ≤ 2 →
      |steinAvg U a r lam (h k) x - h k x₀| ≤ E := fun k lam h0 h2 => by
    have := abs_steinAvgW_sub_le (a := a) hU hne hr hR continuous_steinBump
      hasCompactSupport_steinBump abs_steinBump_le_self (hhc k) hM0 (hk k) hx₀ hδ h0 h2
    rw [integral_steinBump, one_mul] at this
    exact this
  have hB : ∀ k (lam : ℝ), 0 ≤ lam → lam ≤ 2 →
      |steinMoment U a r lam k (h k) x| ≤ E := fun k lam h0 h2 => by
    have := abs_steinAvgW_sub_le (a := a) (ψ := fun w => steinBump d w * w k) hU hne hr hR
      (continuous_steinBump.mul (continuous_apply k)) hasCompactSupport_steinBump.mul_right
      (abs_steinBump_mul_apply_le k) (hhc k) hM0 (hk k) hx₀ hδ h0 h2
    rw [integral_steinBump_mul_apply, zero_mul, sub_zero] at this
    exact this
  have hD : ∀ k, |steinAvg U a r 1 (h k) x - steinAvg U a r 2 (h k) x| ≤ 2 * E := fun k =>
    (abs_sub_le _ (h k x₀) _).trans (by
      rw [abs_sub_comm (h k x₀)]
      linarith [hA k 1 zero_le_one one_le_two, hA k 2 zero_le_two le_rfl])
  have t1 : |∑ k, (x - a) k * (steinAvg U a r 1 (h k) x - steinAvg U a r 2 (h k) x)| ≤
      d * ((r / 8 + R₀) * (2 * E)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    rw [abs_mul]
    refine mul_le_mul ?_ (hD k) (abs_nonneg _) hR1
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (x - a) k).trans hxa
  have t2 : |∑ k, (2 * steinMoment U a r 1 k (h k) x - steinMoment U a r 2 k (h k) x)| ≤
      d * (3 * E) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_two]
    linarith [hB k 1 zero_le_one one_le_two, hB k 2 zero_le_two le_rfl]
  have hq0 : 0 ≤ ((2 : ℝ) * d + 2)⁻¹ := by positivity
  have hq1 : ((2 : ℝ) * d + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    linarith)
  have h4 : 0 ≤ 4 / r := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  unfold steinNormalCoeff
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg h4, abs_of_nonneg hq0]
  have p1 := mul_le_mul_of_nonneg_left t1 h4
  have p2 : ((2 : ℝ) * d + 2)⁻¹ *
      |∑ k, (2 * steinMoment U a r 1 k (h k) x - steinMoment U a r 2 k (h k) x)| ≤ d * (3 * E) :=
    (mul_le_of_le_one_left (abs_nonneg _) hq1).trans t2
  unfold steinNormalConst
  nlinarith [mul_nonneg hd0 hE0]

/-- The constant of `abs_fderiv_steinRaw_apply_sub_le`. -/
def steinGlueConst (d : ℕ) (r R₀ : ℝ) : ℝ := 4 + Real.sqrt d * steinNormalConst d r R₀

/-- **The gradient of `2 A_1 u - A_2 u` near a point of `Ū`**: for `x ∉ Ū`, `x₀ ∈ Ū`,
`δ(x) ≤ r/8` and `‖v‖ ≤ 1`, `|∂_v(2 A_1 u - A_2 u)(x) - ∂_v u(x₀)| ≤ c M κ ‖x - x₀‖`. -/
theorem abs_fderiv_steinRaw_apply_sub_le (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r)
    {R₀ : ℝ} (hR : U ⊆ ball a R₀) {u : Vec d → ℝ} (hu : ContDiff ℝ 2 u) {M₁ M : ℝ}
    (hM₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁) (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M)
    {x x₀ : Vec d} (hx : x ∉ closure U) (hx₀ : x₀ ∈ closure U)
    (hδ : euclideanInfDist U x ≤ r / 8) {v : Vec d} (hv : ‖v‖ ≤ 1) :
    |fderiv ℝ (steinRaw U a r u) x v - fderiv ℝ u x₀ v| ≤
      steinGlueConst d r R₀ * (M * (steinLipConst d r R₀ * ‖x - x₀‖)) := by
  have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ ‖fderiv ℝ (fderiv ℝ u) x‖).trans (hM x)
  have hxa : ‖x - a‖ ≤ r / 8 + R₀ :=
    (norm_le_euclideanNorm_gl _).trans ((euclideanNorm_sub_le_steinDist hU hne hR x).trans
      (by linarith [euclideanInfDist_nonneg U x]))
  have hR1 : 0 ≤ r / 8 + R₀ := (norm_nonneg _).trans hxa
  set E := M * (steinLipConst d r R₀ * ‖x - x₀‖) with hE
  have hE0 : 0 ≤ E := mul_nonneg hM0 (mul_nonneg (steinLipConst_nonneg hr hR1) (norm_nonneg _))
  set h : Vec d → ℝ := fun y => fderiv ℝ u y v with hhdef
  have hhc : Continuous h := (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hA : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 2 → |steinAvg U a r lam h x - h x₀| ≤ E :=
    fun lam h0 h2 => by
      have := abs_steinAvgW_sub_le (a := a) hU hne hr hR continuous_steinBump
        hasCompactSupport_steinBump abs_steinBump_le_self hhc hM0
        (fun y => abs_fderiv_apply_sub_le hu hM hv x₀ y) hx₀ hδ h0 h2
      rw [integral_steinBump, one_mul] at this
      exact this
  have a1 := hA 1 zero_le_one one_le_two
  have a2 := hA 2 zero_le_two le_rfl
  have hP := abs_steinNormalCoeff_le (a := a) hU hne hr hR hu hM hx₀ hδ
  rw [fderiv_steinRaw_apply hU hne (hu.of_le (by norm_num)) hM₁ hx v]
  have hδ0 := euclideanInfDist_nonneg U x
  have t0 : 0 ≤ 4 / r * euclideanInfDist U x := by positivity
  have t1 : 4 / r * euclideanInfDist U x ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]
    linarith
  have he : |fderiv ℝ (euclideanInfDist U) x v| ≤ Real.sqrt d := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ v).trans
      ((mul_le_mul (norm_fderiv_euclideanInfDist_le U x) hv (norm_nonneg v)
        (Real.sqrt_nonneg _)).trans_eq (mul_one _))
  have q1 : |4 / r * euclideanInfDist U x * (steinAvg U a r 1 h x - steinAvg U a r 2 h x)| ≤
      1 / 2 * (2 * E) := by
    rw [abs_mul, abs_of_nonneg t0]
    refine mul_le_mul t1 ((abs_sub_le _ (h x₀) _).trans ?_) (abs_nonneg _) (by norm_num)
    rw [abs_sub_comm (h x₀)]
    linarith
  have q2 : |fderiv ℝ (euclideanInfDist U) x v * steinNormalCoeff U a r u x| ≤
      Real.sqrt d * (steinNormalConst d r R₀ * E) := by
    rw [abs_mul]
    exact mul_le_mul he hP (abs_nonneg _) (Real.sqrt_nonneg _)
  have e : 2 * steinAvg U a r 1 h x - steinAvg U a r 2 h x -
      4 / r * euclideanInfDist U x * (steinAvg U a r 1 h x - steinAvg U a r 2 h x) +
      fderiv ℝ (euclideanInfDist U) x v * steinNormalCoeff U a r u x - h x₀ =
      (2 * (steinAvg U a r 1 h x - h x₀) - (steinAvg U a r 2 h x - h x₀)) -
      4 / r * euclideanInfDist U x * (steinAvg U a r 1 h x - steinAvg U a r 2 h x) +
      fderiv ℝ (euclideanInfDist U) x v * steinNormalCoeff U a r u x := by ring
  show |2 * steinAvg U a r 1 h x - steinAvg U a r 2 h x -
      4 / r * euclideanInfDist U x * (steinAvg U a r 1 h x - steinAvg U a r 2 h x) +
      fderiv ℝ (euclideanInfDist U) x v * steinNormalCoeff U a r u x - h x₀| ≤ _
  rw [e]
  have q0 : |2 * (steinAvg U a r 1 h x - h x₀) - (steinAvg U a r 2 h x - h x₀)| ≤ 3 * E := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_two]
    linarith
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add q0 q1)) q2).trans ?_)
  unfold steinGlueConst
  nlinarith [mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hE0]

/-! ## The glued function -/

open Classical in
/-- `u` on `Ū` and `2 A_1 u - A_2 u` outside. -/
def steinGlue (U : Set (Vec d)) (a : Vec d) (r : ℝ) (u : Vec d → ℝ) (x : Vec d) : ℝ :=
  if x ∈ closure U then u x else steinRaw U a r u x

open Classical in
/-- The derivative of `steinGlue`: `Du` on `Ū` and `D(2 A_1 u - A_2 u)` outside. -/
def steinGlueDeriv (U : Set (Vec d)) (a : Vec d) (r : ℝ) (u : Vec d → ℝ) (x : Vec d) :
    Vec d →L[ℝ] ℝ :=
  if x ∈ closure U then fderiv ℝ u x else fderiv ℝ (steinRaw U a r u) x

/-- **Differentiability at points of `Ū`**, by the two Taylor bounds
(`abs_sub_sub_fderiv_le`, `abs_steinRaw_sub_le`). -/
theorem hasFDerivAt_steinGlue_of_mem (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r)
    {R₀ : ℝ} (hR : U ⊆ ball a R₀) {u : Vec d → ℝ} (hu : ContDiff ℝ 2 u) {M : ℝ}
    (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M) {x₀ : Vec d} (hx₀ : x₀ ∈ closure U) :
    HasFDerivAt (steinGlue U a r u) (fderiv ℝ u x₀) x₀ := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ ‖fderiv ℝ (fderiv ℝ u) x₀‖).trans (hM x₀)
  have hR0 : 0 ≤ R₀ := by
    obtain ⟨y, hy⟩ := hne
    exact (euclideanNorm_nonneg _).trans (hR hy).le
  set κ := steinLipConst d r R₀ with hκ
  have hκ0 : 0 ≤ κ := steinLipConst_nonneg hr (by positivity)
  set C := M + 3 * (M * κ ^ 2) with hC
  have hC0 : 0 ≤ C := by positivity
  have hsd := Real.sqrt_nonneg (d : ℝ)
  set ρ₀ := min (r / 8 / (Real.sqrt d + 1)) (c / (C + 1)) with hρ₀
  have hρ0 : 0 < ρ₀ := lt_min (by positivity) (by positivity)
  filter_upwards [Metric.closedBall_mem_nhds x₀ hρ0] with z hz
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hz1 : ‖z - x₀‖ ≤ r / 8 / (Real.sqrt d + 1) := hz.trans (min_le_left _ _)
  have hz2 : ‖z - x₀‖ ≤ c / (C + 1) := hz.trans (min_le_right _ _)
  have hδz : euclideanInfDist U z ≤ r / 8 := by
    refine (euclideanInfDist_le z hx₀).trans ((euclideanNorm_le_sqrt_mul_norm_gl _).trans ?_)
    rw [le_div_iff₀ (by positivity)] at hz1
    nlinarith [norm_nonneg (z - x₀)]
  have hW0 : steinGlue U a r u x₀ = u x₀ := by simp [steinGlue, hx₀]
  have hq : |steinGlue U a r u z - u x₀ - fderiv ℝ u x₀ (z - x₀)| ≤ C * ‖z - x₀‖ ^ 2 := by
    by_cases hz' : z ∈ closure U
    · rw [show steinGlue U a r u z = u z by simp [steinGlue, hz']]
      refine (abs_sub_sub_fderiv_le hu hM x₀ z).trans ?_
      exact mul_le_mul_of_nonneg_right (by rw [hC]; nlinarith [sq_nonneg κ]) (sq_nonneg _)
    · rw [show steinGlue U a r u z = steinRaw U a r u z by simp [steinGlue, hz']]
      refine (abs_steinRaw_sub_le hU hne hr hR hu hM hx₀ hδz).trans ?_
      have e : 3 * (M * (κ * ‖z - x₀‖) ^ 2) = 3 * (M * κ ^ 2) * ‖z - x₀‖ ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (sq_nonneg _)
  rw [hW0, Real.norm_eq_abs]
  have hn := norm_nonneg (z - x₀)
  have hCz : C * ‖z - x₀‖ ≤ c := by
    calc C * ‖z - x₀‖ ≤ C * (c / (C + 1)) := mul_le_mul_of_nonneg_left hz2 hC0
      _ ≤ c := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
  calc |steinGlue U a r u z - u x₀ - fderiv ℝ u x₀ (z - x₀)| ≤ C * ‖z - x₀‖ ^ 2 := hq
    _ = (C * ‖z - x₀‖) * ‖z - x₀‖ := by ring
    _ ≤ c * ‖z - x₀‖ := mul_le_mul_of_nonneg_right hCz hn

/-- **Differentiability outside `Ū`**. -/
theorem hasFDerivAt_steinGlue_of_notMem (hU : Convex ℝ U) (hne : U.Nonempty)
    {u : Vec d → ℝ} (hu : ContDiff ℝ 1 u) {M₁ : ℝ} (hM₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁) {x : Vec d}
    (hx : x ∉ closure U) :
    HasFDerivAt (steinGlue U a r u) (fderiv ℝ (steinRaw U a r u) x) x :=
  (hasFDerivAt_steinRaw (a := a) (r := r) hU hne hu hM₁ hx).differentiableAt.hasFDerivAt
    |>.congr_of_eventuallyEq (Filter.eventually_of_mem ((isOpen_compl_closure U).mem_nhds hx)
      fun y hy => by simp [steinGlue, show y ∉ closure U from hy])

/-- **`steinGlue u` is differentiable everywhere**, with derivative `steinGlueDeriv u`. -/
theorem hasFDerivAt_steinGlue (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r) {R₀ : ℝ}
    (hR : U ⊆ ball a R₀) {u : Vec d → ℝ} (hu : ContDiff ℝ 2 u) {M₁ M : ℝ}
    (hM₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁) (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M) (x : Vec d) :
    HasFDerivAt (steinGlue U a r u) (steinGlueDeriv U a r u x) x := by
  by_cases hx : x ∈ closure U
  · rw [show steinGlueDeriv U a r u x = fderiv ℝ u x by simp [steinGlueDeriv, hx]]
    exact hasFDerivAt_steinGlue_of_mem hU hne hr hR hu hM hx
  · rw [show steinGlueDeriv U a r u x = fderiv ℝ (steinRaw U a r u) x by
      simp [steinGlueDeriv, hx]]
    exact hasFDerivAt_steinGlue_of_notMem hU hne (hu.of_le (by norm_num)) hM₁ hx

/-- **The derivative of `steinGlue` is Lipschitz at points of `Ū`**: for `x₀ ∈ Ū`, `‖v‖ ≤ 1`
and `z` with `√d ‖z - x₀‖ ≤ r/8`,
`|DW(z) v - DW(x₀) v| ≤ (1 + c κ) M ‖z - x₀‖` (`norm_fderiv_sub_le` on `Ū`,
`abs_fderiv_steinRaw_apply_sub_le` outside). -/
theorem abs_steinGlueDeriv_sub_le_of_mem (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r)
    {R₀ : ℝ} (hR : U ⊆ ball a R₀) {u : Vec d → ℝ} (hu : ContDiff ℝ 2 u) {M₁ M : ℝ}
    (hM₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁) (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M)
    {x₀ z : Vec d} (hx₀ : x₀ ∈ closure U) (hz : Real.sqrt d * ‖z - x₀‖ ≤ r / 8)
    {v : Vec d} (hv : ‖v‖ ≤ 1) :
    |steinGlueDeriv U a r u z v - steinGlueDeriv U a r u x₀ v| ≤
      (1 + steinGlueConst d r R₀ * steinLipConst d r R₀) * M * ‖z - x₀‖ := by
  have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ ‖fderiv ℝ (fderiv ℝ u) x₀‖).trans (hM x₀)
  have hR0 : 0 ≤ R₀ := by
    obtain ⟨y, hy⟩ := hne
    exact (euclideanNorm_nonneg _).trans (hR hy).le
  have hκ0 : 0 ≤ steinLipConst d r R₀ := steinLipConst_nonneg hr (by positivity)
  have hc0 : 0 ≤ steinGlueConst d r R₀ := by
    unfold steinGlueConst steinNormalConst
    positivity
  have hn := norm_nonneg (z - x₀)
  rw [show steinGlueDeriv U a r u x₀ = fderiv ℝ u x₀ by simp [steinGlueDeriv, hx₀]]
  by_cases hz' : z ∈ closure U
  · rw [show steinGlueDeriv U a r u z = fderiv ℝ u z by simp [steinGlueDeriv, hz']]
    refine (abs_fderiv_apply_sub_le hu hM hv x₀ z).trans ?_
    have : M ≤ (1 + steinGlueConst d r R₀ * steinLipConst d r R₀) * M := by
      nlinarith [mul_nonneg (mul_nonneg hc0 hκ0) hM0]
    exact mul_le_mul_of_nonneg_right this hn
  · rw [show steinGlueDeriv U a r u z = fderiv ℝ (steinRaw U a r u) z by
      simp [steinGlueDeriv, hz']]
    have hδz : euclideanInfDist U z ≤ r / 8 :=
      ((euclideanInfDist_le z hx₀).trans (euclideanNorm_le_sqrt_mul_norm_gl _)).trans hz
    refine (abs_fderiv_steinRaw_apply_sub_le hU hne hr hR hu hM₁ hM hz' hx₀ hδz hv).trans ?_
    nlinarith [mul_nonneg hM0 hn, mul_nonneg (mul_nonneg hc0 hκ0) (mul_nonneg hM0 hn)]

end QSH
