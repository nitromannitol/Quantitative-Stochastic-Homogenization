import QuantitativeStochasticHomogenization.AppB.SteinExtensionConvexSecond

/-!
# Proposition B.14 on convex domains: the second derivatives of the extension outside `Ū`

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.14 (AKM 28487-28505: citation of Stein;
statement), the extension theorem. Filled gap: the book gives no proof and cites Stein, Chapter VI.
The construction versus Stein's weight `ψ`: see the Filled gap note of
`AppB/SteinExtensionConvex.lean`. Plan row X4, the step after
`AppB/SteinExtensionConvexSecond.lean`.

By `fderiv_steinRaw_apply`, outside `Ū` the derivative of `2 A_1 u - A_2 u` in a direction `v` is
`G_v = T_v + (Dδ v) P`, where `T_v = steinTangent (∂_v u)` and `P = steinNormalCoeff u` are
differentiable outside `Ū` (`norm_fderiv_steinTangent_le`, `norm_fderiv_steinNormalCoeff_le`;
`u ∈ C²` with bounded `Du`, `D²u`), while `Dδ = n · ` is only Lipschitz at scale `δ`
(`abs_fderiv_euclideanInfDist_sub_le`):
`|Dδ(y) v - Dδ(x) v| ≤ (2 d √d / δ(x)) ‖v‖ ‖y - x‖`. Hence at every point `x ∈ T` where `G_v` is
differentiable, `‖DG_v(x)‖ ≤ ‖DT_v(x)‖ + |Dδ(x) v| ‖DP(x)‖ + (2 d √d / δ(x)) ‖v‖ |P(x)|`
(`norm_le_of_hasFDerivAt_add_mul`). The first two terms are bounded by the averages
`A_λ ‖D(∂u)‖` and the differences `(A_1 - A_2)(∂u)/δ`, the last by `|P|/δ`
(`norm_le_steinHessConst_mul_steinHessBound`), and all of them lie in `L²(T)` with norm
`≤ C ‖D²u‖_{L²(U)}` (`exists_lintegral_steinRegion_sq_steinHessBound_le`). That `G_v` is
differentiable almost everywhere (it is locally Lipschitz outside `Ū`) is left to the step across
`∂U`, which needs the same Lipschitz bound.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The terms of `∂_w u = h` that bound the derivatives below:
`A_1 ‖Dh‖ + A_2 ‖Dh‖ + |A_1 h - A_2 h| / δ`. -/
def steinBlock (U : Set (Vec d)) (a : Vec d) (r : ℝ) (h : Vec d → ℝ) (x : Vec d) : ℝ :=
  steinAvg U a r 1 (fun y => ‖fderiv ℝ h y‖) x + steinAvg U a r 2 (fun y => ‖fderiv ℝ h y‖) x +
    |steinAvg U a r 1 h x - steinAvg U a r 2 h x| / euclideanInfDist U x

/-- The part of `D(2 A_1 u - A_2 u) v` without the factor `Dδ v`, for `h = ∂_v u`:
`(2 A_1 - A_2) h - (4/r) δ (A_1 - A_2) h`. -/
def steinTangent (U : Set (Vec d)) (a : Vec d) (r : ℝ) (h : Vec d → ℝ) (y : Vec d) : ℝ :=
  2 * steinAvg U a r 1 h y - steinAvg U a r 2 h y -
    4 / r * euclideanInfDist U y * (steinAvg U a r 1 h y - steinAvg U a r 2 h y)

/-- The bound of the second derivatives of `2 A_1 u - A_2 u` in the direction `v` at `x ∉ Ū`. -/
def steinHessBound (U : Set (Vec d)) (a : Vec d) (r : ℝ) (u : Vec d → ℝ) (v x : Vec d) : ℝ :=
  steinBlock U a r (fun y => fderiv ℝ u y v) x +
    ∑ k, steinBlock U a r (fun y => fderiv ℝ u y (unitVector k)) x +
    |steinNormalCoeff U a r u x| / euclideanInfDist U x

/-- The constant of `norm_le_steinHessConst_mul_steinHessBound`. -/
def steinHessConst (d : ℕ) (r R₀ : ℝ) : ℝ :=
  3 * steinDerivConst d r R₀ + Real.sqrt d +
    Real.sqrt d * (4 / r * (r / 8 + R₀) * steinDerivConst d r R₀ +
      2 * steinDerivConst d r R₀ + 1 / 2) + 2 * d * Real.sqrt d

variable {U : Set (Vec d)} {a : Vec d} {r : ℝ}

/-! ## Preliminaries -/

theorem steinAvg_nonneg (lam : ℝ) {g : Vec d → ℝ} (hg : ∀ y, 0 ≤ g y) (x : Vec d) :
    0 ≤ steinAvg U a r lam g x :=
  integral_nonneg fun w => mul_nonneg (steinBump_nonneg w) (hg _)

theorem steinBlock_nonneg (h : Vec d → ℝ) (x : Vec d) : 0 ≤ steinBlock U a r h x :=
  add_nonneg (add_nonneg (steinAvg_nonneg 1 (fun _ => norm_nonneg _) x)
    (steinAvg_nonneg 2 (fun _ => norm_nonneg _) x))
    (div_nonneg (abs_nonneg _) (euclideanInfDist_nonneg U x))

private theorem norm_le_euclideanNorm_hs (v : Vec d) : ‖v‖ ≤ euclideanNorm v := by
  refine (pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg v)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  unfold euclideanNorm
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have := Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)
  simpa [euclideanSq, dot, pow_two] using this

private theorem euclideanNorm_le_sqrt_mul_norm_hs (v : Vec d) :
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

private theorem abs_dot_le_hs (w v : Vec d) : |dot w v| ≤ d * euclideanNorm w * ‖v‖ := by
  unfold dot
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ i ∈ Finset.univ, |w i * v i| ≤ euclideanNorm w * ‖v‖ := fun i _ => by
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (euclideanNorm_nonneg w)
    · rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm w i).trans (norm_le_euclideanNorm_hs w)
    · rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm v i
  refine (Finset.sum_le_sum h).trans_eq ?_
  simp [mul_assoc]

/-- **`Dδ v` is Lipschitz at scale `δ`** outside `Ū`. -/
theorem abs_fderiv_euclideanInfDist_sub_le (hU : Convex ℝ U) (hne : U.Nonempty) {x y : Vec d}
    (hx : x ∉ closure U) (hy : y ∉ closure U) (v : Vec d) :
    |fderiv ℝ (euclideanInfDist U) y v - fderiv ℝ (euclideanInfDist U) x v| ≤
      2 * d * Real.sqrt d / euclideanInfDist U x * ‖v‖ * ‖y - x‖ := by
  have hpos := (euclideanInfDist_pos_iff hne).2 hx
  rw [fderiv_euclideanInfDist_apply hU hne hx, fderiv_euclideanInfDist_apply hU hne hy]
  have e : dot (convexNormal U y) v - dot (convexNormal U x) v =
      -dot (convexNormal U x - convexNormal U y) v := by
    simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [e, abs_neg]
  have h1 := euclideanNorm_convexNormal_sub_le hU hne hx y
  have h2 : euclideanNorm (x - y) ≤ Real.sqrt d * ‖y - x‖ := by
    rw [norm_sub_rev]
    exact euclideanNorm_le_sqrt_mul_norm_hs _
  have h3 : euclideanNorm (convexNormal U x - convexNormal U y) ≤
      2 / euclideanInfDist U x * (Real.sqrt d * ‖y - x‖) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (div_nonneg zero_le_two hpos.le))
  calc |dot (convexNormal U x - convexNormal U y) v|
      ≤ d * euclideanNorm (convexNormal U x - convexNormal U y) * ‖v‖ := abs_dot_le_hs _ _
    _ ≤ d * (2 / euclideanInfDist U x * (Real.sqrt d * ‖y - x‖)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg d))
          (norm_nonneg v)
    _ = _ := by ring

/-- **The derivative of `T + e P` when `e` is only Lipschitz at `x`**: if `F = T + e P` near
`x`, `T` and `P` are differentiable at `x`, `|e(y) - e(x)| ≤ c ‖y - x‖` near `x` and `F` has the
derivative `L` at `x`, then `‖L‖ ≤ ‖DT(x)‖ + |e(x)| ‖DP(x)‖ + c |P(x)|`. -/
theorem norm_le_of_hasFDerivAt_add_mul {F T P e : Vec d → ℝ} {x : Vec d}
    {L : Vec d →L[ℝ] ℝ} (hF : HasFDerivAt F L x) (hT : DifferentiableAt ℝ T x)
    (hP : DifferentiableAt ℝ P x) (hFe : F =ᶠ[𝓝 x] fun y => T y + e y * P y) {c : ℝ}
    (hc : 0 ≤ c) (he : ∀ᶠ y in 𝓝 x, |e y - e x| ≤ c * ‖y - x‖) :
    ‖L‖ ≤ ‖fderiv ℝ T x‖ + |e x| * ‖fderiv ℝ P x‖ + c * |P x| := by
  have hf : HasFDerivAt (fun y => F y - T y - e x * P y)
      (L - fderiv ℝ T x - e x • fderiv ℝ P x) x :=
    (hF.sub hT.hasFDerivAt).sub (hP.hasFDerivAt.const_mul (e x))
  have hfx : F x - T x - e x * P x = 0 := by
    rw [hFe.eq_of_nhds]
    ring
  have key : ‖L - fderiv ℝ T x - e x • fderiv ℝ P x‖ ≤ c * |P x| := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hε' : 0 < ε / (c + 1) := div_pos hε (by linarith)
    have hPe : ∀ᶠ y in 𝓝 x, |P y| ≤ |P x| + ε / (c + 1) :=
      ((continuous_abs.continuousAt.comp hP.continuousAt).eventually
        (Iio_mem_nhds (lt_add_of_pos_right (|P x|) hε'))).mono fun y hy => le_of_lt hy
    refine (hf.le_of_lip' (C := c * (|P x| + ε / (c + 1))) (by positivity) ?_).trans ?_
    · filter_upwards [hFe, he, hPe] with y hy1 hy2 hy3
      rw [hfx, sub_zero, hy1, Real.norm_eq_abs]
      have e1 : T y + e y * P y - T y - e x * P y = (e y - e x) * P y := by ring
      rw [e1, abs_mul]
      calc |e y - e x| * |P y| ≤ c * ‖y - x‖ * (|P x| + ε / (c + 1)) :=
            mul_le_mul hy2 hy3 (abs_nonneg _) (by positivity)
        _ = c * (|P x| + ε / (c + 1)) * ‖y - x‖ := by ring
    · have h1 : c * (ε / (c + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith
      nlinarith
  calc ‖L‖ = ‖(L - fderiv ℝ T x - e x • fderiv ℝ P x) + fderiv ℝ T x + e x • fderiv ℝ P x‖ := by
        congr 1
        abel
    _ ≤ ‖L - fderiv ℝ T x - e x • fderiv ℝ P x‖ + ‖fderiv ℝ T x‖ + ‖e x • fderiv ℝ P x‖ :=
        norm_add₃_le
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs]
      linarith

/-! ## The derivatives of `T_v` and `P` -/

theorem steinDerivConst_nonneg (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r) {R₀ : ℝ}
    (hR : U ⊆ ball a R₀) {x : Vec d} (hδ : euclideanInfDist U x ≤ r / 8) :
    0 ≤ steinDerivConst d r R₀ :=
  (norm_nonneg _).trans (norm_steinSampleDeriv_le_steinDerivConst (a := a) (lam := 0) (w := 0)
    hU hne hr hR hδ le_rfl zero_le_two (by simp))

/-- `‖D B^k_λ g‖ ≤ K A_λ ‖Dg‖` on `T`, as for `A_λ g` (`|φ(w) w_k| ≤ φ(w)`). -/
theorem norm_fderiv_steinMoment_le (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r) {R₀ : ℝ}
    (hR : U ⊆ ball a R₀) {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ}
    (hgM : ∀ y, ‖fderiv ℝ g y‖ ≤ M) {x : Vec d} (hx : x ∉ closure U)
    (hδ : euclideanInfDist U x ≤ r / 8) {lam : ℝ} (h0 : 0 ≤ lam) (h2 : lam ≤ 2) (k : Fin d) :
    HasFDerivAt (steinMoment U a r lam k g) (fderiv ℝ (steinMoment U a r lam k g) x) x ∧
    ‖fderiv ℝ (steinMoment U a r lam k g) x‖ ≤
      steinDerivConst d r R₀ * steinAvg U a r lam (fun y => ‖fderiv ℝ g y‖) x := by
  have hψ : Continuous fun w : Vec d => steinBump d w * w k :=
    continuous_steinBump.mul (continuous_apply k)
  have hD := hasFDerivAt_steinAvgW (a := a) (r := r) hU hne lam hψ
    hasCompactSupport_steinBump.mul_right hg hgM hx
  have hM : steinMoment U a r lam k g = steinAvgW U a r lam (fun w => steinBump d w * w k) g :=
    rfl
  refine ⟨hM ▸ hD.differentiableAt.hasFDerivAt, ?_⟩
  rw [hM, hD.fderiv]
  have hgc : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hSc : Continuous fun w : Vec d => steinCenter U a r lam x + steinRadius U x • w := by
    fun_prop
  have hi : Integrable fun w => steinBump d w *
      (steinDerivConst d r R₀ * ‖fderiv ℝ g (steinCenter U a r lam x + steinRadius U x • w)‖) :=
    Continuous.integrable_of_hasCompactSupport
      (continuous_steinBump.mul (continuous_const.mul (hgc.comp hSc).norm))
      hasCompactSupport_steinBump.mul_right
  refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun w => ?_)).trans (le_of_eq ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    by_cases hw : steinBump d w = 0
    · simp [hw]
    have hw1 := (norm_lt_one_of_steinBump_ne_zero hw).le
    have hk : |steinBump d w * w k| ≤ steinBump d w := by
      rw [abs_mul, abs_of_nonneg (steinBump_nonneg w)]
      refine mul_le_of_le_one_right (steinBump_nonneg w) ?_
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm w k).trans hw1
    refine mul_le_mul hk ?_ (norm_nonneg _) (steinBump_nonneg w)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_steinSampleDeriv_le_steinDerivConst hU hne hr hR hδ
      h0 h2 hw1) (norm_nonneg _)
  · rw [steinAvg, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun w => by ring)

theorem hasFDerivAt_steinAvg_fderiv (hU : Convex ℝ U) (hne : U.Nonempty) (lam : ℝ)
    {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) {M : ℝ} (hgM : ∀ y, ‖fderiv ℝ g y‖ ≤ M) {x : Vec d}
    (hx : x ∉ closure U) :
    HasFDerivAt (steinAvg U a r lam g) (fderiv ℝ (steinAvg U a r lam g) x) x :=
  (hasFDerivAt_steinAvgW (a := a) (r := r) hU hne lam continuous_steinBump
    hasCompactSupport_steinBump hg hgM hx).differentiableAt.hasFDerivAt

/-- **The derivative of `T_v`** on `T`, for `h = ∂_v u`:
`‖DT_v‖ ≤ (3K + √d) (A_1 ‖Dh‖ + A_2 ‖Dh‖ + |A_1 h - A_2 h|/δ)`. -/
theorem norm_fderiv_steinTangent_le (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r)
    {R₀ : ℝ} (hR : U ⊆ ball a R₀) {h : Vec d → ℝ} (hh : ContDiff ℝ 1 h) {M : ℝ}
    (hhM : ∀ y, ‖fderiv ℝ h y‖ ≤ M) {x : Vec d} (hx : x ∈ steinRegion U r) :
    DifferentiableAt ℝ (steinTangent U a r h) x ∧
      ‖fderiv ℝ (steinTangent U a r h) x‖ ≤
        (3 * steinDerivConst d r R₀ + Real.sqrt d) * steinBlock U a r h x := by
  obtain ⟨hxU, hδ⟩ := hx
  have hpos := (euclideanInfDist_pos_iff hne).2 hxU
  have hA1 := hasFDerivAt_steinAvg_fderiv (a := a) (r := r) hU hne 1 hh hhM hxU
  have hA2 := hasFDerivAt_steinAvg_fderiv (a := a) (r := r) hU hne 2 hh hhM hxU
  have hd := (differentiableAt_euclideanInfDist hU hne hxU).hasFDerivAt
  have hT : HasFDerivAt (steinTangent U a r h) _ x :=
    ((hA1.const_mul 2).sub hA2).sub ((hd.const_mul (4 / r)).mul (hA1.sub hA2))
  refine ⟨hT.differentiableAt, ?_⟩
  rw [hT.fderiv]
  set K := steinDerivConst d r R₀ with hKdef
  have hK := steinDerivConst_nonneg (a := a) hU hne hr hR hδ
  set D1 := fderiv ℝ (steinAvg U a r 1 h) x
  set D2 := fderiv ℝ (steinAvg U a r 2 h) x
  set X1 := steinAvg U a r 1 (fun y => ‖fderiv ℝ h y‖) x with hX1
  set X2 := steinAvg U a r 2 (fun y => ‖fderiv ℝ h y‖) x with hX2
  set δ := euclideanInfDist U x with hδdef
  set Δ := steinAvg U a r 1 h x - steinAvg U a r 2 h x with hΔ
  have n1 : ‖D1‖ ≤ K * X1 := norm_fderiv_steinAvg_le hU hne hr hR hh hhM hxU hδ zero_le_one
    one_le_two
  have n2 : ‖D2‖ ≤ K * X2 := norm_fderiv_steinAvg_le hU hne hr hR hh hhM hxU hδ zero_le_two
    le_rfl
  have nδ := norm_fderiv_euclideanInfDist_le U x
  have hX1n : 0 ≤ X1 := steinAvg_nonneg 1 (fun _ => norm_nonneg _) x
  have hX2n : 0 ≤ X2 := steinAvg_nonneg 2 (fun _ => norm_nonneg _) x
  have hsd := Real.sqrt_nonneg (d : ℝ)
  have t0 : 0 ≤ 4 / r * δ := by positivity
  have t1 : 4 / r * δ ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]
    linarith
  have hY : 0 ≤ |Δ| / δ := div_nonneg (abs_nonneg _) hpos.le
  have e1 : ‖(2 : ℝ) • D1 - D2‖ ≤ 2 * ‖D1‖ + ‖D2‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_two]
  have e2 : ‖(4 / r * δ) • (D1 - D2)‖ ≤ 4 / r * δ * (‖D1‖ + ‖D2‖) := by
    rw [norm_smul, Real.norm_of_nonneg t0]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) t0
  have e3 : ‖Δ • ((4 / r) • fderiv ℝ (euclideanInfDist U) x)‖ ≤ |Δ| * (4 / r * Real.sqrt d) := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left nδ (by positivity)) (abs_nonneg _)
  have p1 : 4 / r * δ * (‖D1‖ + ‖D2‖) ≤ 1 / 2 * (K * X1 + K * X2) :=
    mul_le_mul t1 (add_le_add n1 n2) (by positivity) (by norm_num)
  have p2 : |Δ| * (4 / r * Real.sqrt d) ≤ 1 / 2 * (|Δ| / δ * Real.sqrt d) := by
    have e : |Δ| * (4 / r * Real.sqrt d) = 4 / r * δ * (|Δ| / δ * Real.sqrt d) := by
      field_simp [hpos.ne']
    rw [e]
    exact mul_le_mul_of_nonneg_right t1 (mul_nonneg hY hsd)
  calc ‖(2 : ℝ) • D1 - D2 - ((4 / r * δ) • (D1 - D2) +
        Δ • ((4 / r) • fderiv ℝ (euclideanInfDist U) x))‖
      ≤ ‖(2 : ℝ) • D1 - D2‖ + (‖(4 / r * δ) • (D1 - D2)‖ +
          ‖Δ • ((4 / r) • fderiv ℝ (euclideanInfDist U) x)‖) :=
        (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ (3 * K + Real.sqrt d) * (X1 + X2 + |Δ| / δ) := by
        nlinarith [mul_nonneg hK hX1n, mul_nonneg hK hX2n, mul_nonneg hK hY,
          mul_nonneg hsd hX1n, mul_nonneg hsd hX2n]

private theorem norm_fderiv_mul_le_hs {f g : Vec d → ℝ} {x : Vec d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    ‖fderiv ℝ (fun y => f y * g y) x‖ ≤ |f x| * ‖fderiv ℝ g x‖ + |g x| * ‖fderiv ℝ f x‖ := by
  rw [fderiv_fun_mul hf hg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]

private theorem coord_hs (a : Vec d) (k : Fin d) (x : Vec d) :
    DifferentiableAt ℝ (fun y : Vec d => (y - a) k) x ∧
      ‖fderiv ℝ (fun y : Vec d => (y - a) k) x‖ ≤ 1 := by
  have hd : HasFDerivAt (fun y : Vec d => (y - a) k) _ x :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) k).hasFDerivAt
      (x := x)).sub_const (a k)
  refine ⟨hd.differentiableAt, ?_⟩
  refine hd.differentiableAt.hasFDerivAt.le_of_lip' zero_le_one
    (Eventually.of_forall fun y => ?_)
  have e : (y - a) k - (x - a) k = (y - x) k := by simp
  rw [one_mul, e]
  exact norm_le_pi_norm (y - x) k

/-- **The derivative of `P`** on `T`:
`‖DP‖ ≤ ((4/r)(r/8 + R₀) K + 2K + 1/2) ∑_k (A_1‖D∂_k u‖ + A_2‖D∂_k u‖ + |(A_1 - A_2)∂_k u|/δ)`. -/
theorem norm_fderiv_steinNormalCoeff_le (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r)
    {R₀ : ℝ} (hR : U ⊆ ball a R₀) {u : Vec d → ℝ} (hu : ContDiff ℝ 2 u) {M : ℝ}
    (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M) {x : Vec d} (hx : x ∈ steinRegion U r) :
    DifferentiableAt ℝ (steinNormalCoeff U a r u) x ∧
      ‖fderiv ℝ (steinNormalCoeff U a r u) x‖ ≤
        (4 / r * (r / 8 + R₀) * steinDerivConst d r R₀ + 2 * steinDerivConst d r R₀ + 1 / 2) *
          ∑ k, steinBlock U a r (fun y => fderiv ℝ u y (unitVector k)) x := by
  obtain ⟨hxU, hδ⟩ := hx
  have hpos := (euclideanInfDist_pos_iff hne).2 hxU
  set K := steinDerivConst d r R₀ with hKdef
  have hK : 0 ≤ K := steinDerivConst_nonneg (a := a) hU hne hr hR hδ
  have hxa : ‖x - a‖ ≤ r / 8 + R₀ :=
    (norm_le_euclideanNorm_hs _).trans ((euclideanNorm_sub_le_steinDist hU hne hR x).trans
      (by linarith))
  have hR1 : 0 ≤ r / 8 + R₀ := (norm_nonneg _).trans hxa
  set h : Fin d → Vec d → ℝ := fun k y => fderiv ℝ u y (unitVector k) with hhdef
  have hh : ∀ k, ContDiff ℝ 1 (h k) := fun k => contDiff_fderiv_apply hu _
  have hhM : ∀ k y, ‖fderiv ℝ (h k) y‖ ≤ M * ‖unitVector k‖ := fun k y =>
    (norm_fderiv_fderiv_apply_le hu _ y).trans
      (mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _))
  set S : Fin d → Vec d → ℝ := fun k y =>
    (y - a) k * (steinAvg U a r 1 (h k) y - steinAvg U a r 2 (h k) y) with hS
  set Bd : Fin d → (Vec d →L[ℝ] ℝ) := fun k =>
    (2 : ℝ) • fderiv ℝ (steinMoment U a r 1 k (h k)) x -
      fderiv ℝ (steinMoment U a r 2 k (h k)) x with hBd
  set q : ℝ := ((2 : ℝ) * d + 2)⁻¹ with hq
  have hA1 := fun k => hasFDerivAt_steinAvg_fderiv (a := a) (r := r) hU hne 1 (hh k) (hhM k) hxU
  have hA2 := fun k => hasFDerivAt_steinAvg_fderiv (a := a) (r := r) hU hne 2 (hh k) (hhM k) hxU
  have hB1 := fun k => norm_fderiv_steinMoment_le (a := a) hU hne hr hR (hh k) (hhM k) hxU hδ
    zero_le_one one_le_two k
  have hB2 := fun k => norm_fderiv_steinMoment_le (a := a) hU hne hr hR (hh k) (hhM k) hxU hδ
    zero_le_two le_rfl k
  have hSd : ∀ k, DifferentiableAt ℝ (S k) x := fun k =>
    (coord_hs a k x).1.mul ((hA1 k).differentiableAt.sub (hA2 k).differentiableAt)
  have hBdd : ∀ k, HasFDerivAt (fun y => 2 * steinMoment U a r 1 k (h k) y -
      steinMoment U a r 2 k (h k) y) (Bd k) x := fun k =>
    ((hB1 k).1.const_mul 2).sub (hB2 k).1
  have hP : HasFDerivAt (steinNormalCoeff U a r u)
      ((-(4 / r)) • ∑ k, fderiv ℝ (S k) x + q • ∑ k, Bd k) x :=
    ((HasFDerivAt.fun_sum fun k _ => (hSd k).hasFDerivAt).const_mul _).add
      ((HasFDerivAt.fun_sum fun k _ => hBdd k).const_mul _)
  refine ⟨hP.differentiableAt, ?_⟩
  rw [hP.fderiv]
  have h4 : 0 ≤ 4 / r := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (by
    have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
    linarith)
  have t1 : 4 / r * euclideanInfDist U x ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr]
    linarith
  have per : ∀ k, 4 / r * ‖fderiv ℝ (S k) x‖ + q * ‖Bd k‖ ≤
      (4 / r * (r / 8 + R₀) * K + 2 * K + 1 / 2) * steinBlock U a r (h k) x := by
    intro k
    set X1 := steinAvg U a r 1 (fun y => ‖fderiv ℝ (h k) y‖) x with hX1
    set X2 := steinAvg U a r 2 (fun y => ‖fderiv ℝ (h k) y‖) x with hX2
    set Δ := steinAvg U a r 1 (h k) x - steinAvg U a r 2 (h k) x with hΔ
    set Y := |Δ| / euclideanInfDist U x with hYdef
    have hblk : steinBlock U a r (h k) x = X1 + X2 + Y := rfl
    have hX1n : 0 ≤ X1 := steinAvg_nonneg 1 (fun _ => norm_nonneg _) x
    have hX2n : 0 ≤ X2 := steinAvg_nonneg 2 (fun _ => norm_nonneg _) x
    have hY : 0 ≤ Y := div_nonneg (abs_nonneg _) hpos.le
    have n1 : ‖fderiv ℝ (steinAvg U a r 1 (h k)) x‖ ≤ K * X1 :=
      norm_fderiv_steinAvg_le hU hne hr hR (hh k) (hhM k) hxU hδ zero_le_one one_le_two
    have n2 : ‖fderiv ℝ (steinAvg U a r 2 (h k)) x‖ ≤ K * X2 :=
      norm_fderiv_steinAvg_le hU hne hr hR (hh k) (hhM k) hxU hδ zero_le_two le_rfl
    have hak : |(x - a) k| ≤ r / 8 + R₀ := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (x - a) k).trans hxa
    have hS1 : ‖fderiv ℝ (S k) x‖ ≤ (r / 8 + R₀) * (K * X1 + K * X2) + |Δ| := by
      have := norm_fderiv_mul_le_hs (coord_hs a k x).1
        ((hA1 k).differentiableAt.sub (hA2 k).differentiableAt)
      rw [((hA1 k).sub (hA2 k)).fderiv] at this
      refine this.trans (add_le_add ?_ ?_)
      · exact mul_le_mul hak ((norm_sub_le _ _).trans (add_le_add n1 n2)) (norm_nonneg _) hR1
      · exact mul_le_of_le_one_right (abs_nonneg _) (coord_hs a k x).2
    have hM1 : ‖Bd k‖ ≤ 2 * (K * X1) + K * X2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_two]
      exact add_le_add (mul_le_mul_of_nonneg_left (hB1 k).2 two_pos.le) (hB2 k).2
    have hΔY : 4 / r * |Δ| ≤ 1 / 2 * Y := by
      have e : 4 / r * |Δ| = 4 / r * euclideanInfDist U x * Y := by
        rw [hYdef]
        field_simp [hpos.ne']
      rw [e]
      exact mul_le_mul_of_nonneg_right t1 hY
    have q1 : q * ‖Bd k‖ ≤ 2 * (K * X1) + K * X2 :=
      (mul_le_of_le_one_left (norm_nonneg _) hq1).trans hM1
    have s1 : 4 / r * ‖fderiv ℝ (S k) x‖ ≤
        4 / r * ((r / 8 + R₀) * (K * X1 + K * X2)) + 1 / 2 * Y := by
      have := mul_le_mul_of_nonneg_left hS1 h4
      rw [mul_add] at this
      linarith
    rw [hblk]
    nlinarith [mul_nonneg hK hX2n, mul_nonneg (mul_nonneg (mul_nonneg h4 hR1) hK) hY,
      mul_nonneg hK hY]
  calc ‖(-(4 / r)) • ∑ k, fderiv ℝ (S k) x + q • ∑ k, Bd k‖
      ≤ 4 / r * ∑ k, ‖fderiv ℝ (S k) x‖ + q * ∑ k, ‖Bd k‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, norm_neg, Real.norm_of_nonneg h4]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) h4
        · rw [norm_smul, Real.norm_of_nonneg hq0]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hq0
    _ = ∑ k, (4 / r * ‖fderiv ℝ (S k) x‖ + q * ‖Bd k‖) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ ∑ k, (4 / r * (r / 8 + R₀) * K + 2 * K + 1 / 2) * steinBlock U a r (h k) x :=
        Finset.sum_le_sum fun k _ => per k
    _ = _ := (Finset.mul_sum _ _ _).symm

/-! ## The second derivatives outside `Ū` -/

/-- **The second derivatives of `2 A_1 u - A_2 u` outside `Ū`**: for `u ∈ C²` with bounded first
and second derivatives, `‖v‖ ≤ 1` and `x ∈ T`, if `∂_v(2 A_1 u - A_2 u)` has the derivative `L`
at `x`, then `‖L‖ ≤ C (‖D∂_v u‖-terms + ∑_k ‖D∂_k u‖-terms + |P(x)|/δ(x))`. -/
theorem norm_le_steinHessConst_mul_steinHessBound (hU : Convex ℝ U) (hne : U.Nonempty)
    (hr : 0 < r) {R₀ : ℝ} (hR : U ⊆ ball a R₀) {u : Vec d → ℝ} (hu : ContDiff ℝ 2 u)
    {M₁ M₂ : ℝ} (hM₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁) (hM₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M₂)
    {v : Vec d} (hv : ‖v‖ ≤ 1) {x : Vec d} (hx : x ∈ steinRegion U r) {L : Vec d →L[ℝ] ℝ}
    (hL : HasFDerivAt (fun y => fderiv ℝ (steinRaw U a r u) y v) L x) :
    ‖L‖ ≤ steinHessConst d r R₀ * steinHessBound U a r u v x := by
  have hxU := hx.1
  have hδ := hx.2
  have hpos := (euclideanInfDist_pos_iff hne).2 hxU
  have hK := steinDerivConst_nonneg (a := a) hU hne hr hR hδ
  have hsd := Real.sqrt_nonneg (d : ℝ)
  have hxa : ‖x - a‖ ≤ r / 8 + R₀ :=
    (norm_le_euclideanNorm_hs _).trans ((euclideanNorm_sub_le_steinDist hU hne hR x).trans
      (by linarith))
  have hR1 : 0 ≤ r / 8 + R₀ := (norm_nonneg _).trans hxa
  have hhv : ContDiff ℝ 1 (fun y => fderiv ℝ u y v) := contDiff_fderiv_apply hu v
  have hhvM : ∀ y, ‖fderiv ℝ (fun y => fderiv ℝ u y v) y‖ ≤ M₂ * ‖v‖ := fun y =>
    (norm_fderiv_fderiv_apply_le hu v y).trans
      (mul_le_mul_of_nonneg_right (hM₂ y) (norm_nonneg _))
  obtain ⟨hTd, hTn⟩ := norm_fderiv_steinTangent_le (a := a) hU hne hr hR hhv hhvM hx
  obtain ⟨hPd, hPn⟩ := norm_fderiv_steinNormalCoeff_le (a := a) hU hne hr hR hu hM₂ hx
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hopen : ∀ᶠ y in 𝓝 x, y ∉ closure U := isClosed_closure.isOpen_compl.mem_nhds hxU
  have hFe : (fun y => fderiv ℝ (steinRaw U a r u) y v) =ᶠ[𝓝 x] fun y =>
      steinTangent U a r (fun y => fderiv ℝ u y v) y +
        fderiv ℝ (euclideanInfDist U) y v * steinNormalCoeff U a r u y :=
    hopen.mono fun y hy => fderiv_steinRaw_apply hU hne hu1 hM₁ hy v
  have hc : 0 ≤ 2 * d * Real.sqrt d / euclideanInfDist U x * ‖v‖ :=
    mul_nonneg (div_nonneg (by positivity) hpos.le) (norm_nonneg v)
  have he : ∀ᶠ y in 𝓝 x, |fderiv ℝ (euclideanInfDist U) y v - fderiv ℝ (euclideanInfDist U) x v| ≤
      2 * d * Real.sqrt d / euclideanInfDist U x * ‖v‖ * ‖y - x‖ :=
    hopen.mono fun y hy => abs_fderiv_euclideanInfDist_sub_le hU hne hxU hy v
  have hmain := norm_le_of_hasFDerivAt_add_mul hL hTd hPd hFe hc he
  set K := steinDerivConst d r R₀ with hKdef
  set c2 := 4 / r * (r / 8 + R₀) * K + 2 * K + 1 / 2 with hc2
  have hc2n : 0 ≤ c2 := by positivity
  set Bv := steinBlock U a r (fun y => fderiv ℝ u y v) x with hBvdef
  set S := ∑ k, steinBlock U a r (fun y => fderiv ℝ u y (unitVector k)) x with hSdef
  set Q := |steinNormalCoeff U a r u x| / euclideanInfDist U x with hQdef
  have hBv : 0 ≤ Bv := steinBlock_nonneg _ x
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => steinBlock_nonneg _ x
  have hQ : 0 ≤ Q := div_nonneg (abs_nonneg _) hpos.le
  have hbound : steinHessBound U a r u v x = Bv + S + Q := rfl
  have hex : |fderiv ℝ (euclideanInfDist U) x v| ≤ Real.sqrt d := by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ v).trans
      ((mul_le_mul (norm_fderiv_euclideanInfDist_le U x) hv (norm_nonneg v) hsd).trans_eq
        (mul_one _))
  have t2 : |fderiv ℝ (euclideanInfDist U) x v| * ‖fderiv ℝ (steinNormalCoeff U a r u) x‖ ≤
      Real.sqrt d * (c2 * S) := mul_le_mul hex hPn (norm_nonneg _) hsd
  have h2d : 0 ≤ 2 * (d : ℝ) * Real.sqrt d := by positivity
  have t3 : 2 * d * Real.sqrt d / euclideanInfDist U x * ‖v‖ * |steinNormalCoeff U a r u x| ≤
      2 * d * Real.sqrt d * Q := by
    have e : 2 * d * Real.sqrt d / euclideanInfDist U x * ‖v‖ * |steinNormalCoeff U a r u x| =
        2 * d * Real.sqrt d * Q * ‖v‖ := by
      rw [hQdef]
      ring
    rw [e]
    exact mul_le_of_le_one_right (mul_nonneg h2d hQ) hv
  have hC : steinHessConst d r R₀ = 3 * K + Real.sqrt d + Real.sqrt d * c2 +
      2 * d * Real.sqrt d := rfl
  have hC1 : 0 ≤ 3 * K + Real.sqrt d := by positivity
  have hC2 : 0 ≤ Real.sqrt d * c2 := mul_nonneg hsd hc2n
  rw [hbound, hC]
  calc ‖L‖ ≤ (3 * K + Real.sqrt d) * Bv + Real.sqrt d * (c2 * S) + 2 * d * Real.sqrt d * Q := by
        linarith
    _ ≤ (3 * K + Real.sqrt d + Real.sqrt d * c2 + 2 * d * Real.sqrt d) * (Bv + S + Q) := by
        nlinarith [mul_nonneg hC1 hS, mul_nonneg hC1 hQ, mul_nonneg hC2 hBv, mul_nonneg hC2 hQ,
          mul_nonneg h2d hBv, mul_nonneg h2d hS]

/-! ## The bound in `L²(T)` -/

private theorem norm_unitVector_le_hs (i : Fin d) : ‖(unitVector i : Vec d)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    by_cases hj : j = i
    · subst hj
      simp [unitVector]
    · simp [unitVector, hj]

theorem measurable_steinBlock {h : Vec d → ℝ} (hh : ContDiff ℝ 1 h) :
    Measurable (steinBlock U a r h) := by
  have hDn : Measurable fun y => ‖fderiv ℝ h y‖ :=
    (hh.continuous_fderiv one_ne_zero).norm.measurable
  have hδm : Measurable (euclideanInfDist U) :=
    (lipschitzWith_euclideanInfDist U).continuous.measurable
  have h1 : Measurable (steinAvg U a r 1 (fun y => ‖fderiv ℝ h y‖)) :=
    measurable_steinAvgW U a r 1 continuous_steinBump hDn
  have h2 : Measurable (steinAvg U a r 2 (fun y => ‖fderiv ℝ h y‖)) :=
    measurable_steinAvgW U a r 2 continuous_steinBump hDn
  have h3 : Measurable (steinAvg U a r 1 h) :=
    measurable_steinAvgW U a r 1 continuous_steinBump hh.continuous.measurable
  have h4 : Measurable (steinAvg U a r 2 h) :=
    measurable_steinAvgW U a r 2 continuous_steinBump hh.continuous.measurable
  exact (h1.add h2).add ((continuous_abs.measurable.comp (h3.sub h4)).div hδm)

private theorem sq_add3_le_hs (p s q : ℝ) :
    (p + s + q) ^ 2 ≤ 3 * p ^ 2 + 3 * s ^ 2 + 3 * q ^ 2 := by
  nlinarith [sq_nonneg (p - s), sq_nonneg (p - q), sq_nonneg (s - q)]

/-- **The terms of `∂_w u` in `L²(T)`**, `‖w‖ ≤ 1`:
`∫_T (A_1‖D∂_w u‖ + A_2‖D∂_w u‖ + |(A_1 - A_2)∂_w u|/δ)² ≤ C ∫_U ‖D²u‖²`. -/
theorem exists_lintegral_steinRegion_sq_steinBlock_le (hU : Convex ℝ U) (hUo : IsOpen U)
    (hne : U.Nonempty) (hr : 0 < r) (ha : ball a r ⊆ U) {R₀ : ℝ} (hR : U ⊆ ball a R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Vec d → ℝ, ContDiff ℝ 2 u → ∀ w : Vec d, ‖w‖ ≤ 1 →
      ∫⁻ x in steinRegion U r, ENNReal.ofReal
          (steinBlock U a r (fun y => fderiv ℝ u y w) x ^ 2) ≤
        ENNReal.ofReal C * ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ (fderiv ℝ u) y‖ ^ 2) := by
  obtain ⟨CA, hCA, hA⟩ := exists_lintegral_steinRegion_sq_steinAvg_le (a := a) hU hUo hne hr ha hR
  obtain ⟨CY, hCY, hY⟩ :=
    exists_lintegral_steinRegion_sq_steinAvg_sub_div_le (a := a) hU hUo hne hr ha hR
  refine ⟨3 * (2 * CA + CY), by positivity, fun u hu w hw => ?_⟩
  set h : Vec d → ℝ := fun y => fderiv ℝ u y w with hhdef
  have hh : ContDiff ℝ 1 h := contDiff_fderiv_apply hu w
  have hDn : Measurable fun y => ‖fderiv ℝ h y‖ :=
    (hh.continuous_fderiv one_ne_zero).norm.measurable
  set I := ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ (fderiv ℝ u) y‖ ^ 2) with hI
  have hJ : ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ h y‖ ^ 2) ≤ I := by
    refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
    have := (norm_fderiv_fderiv_apply_le hu w y).trans
      (mul_le_of_le_one_right (by positivity) hw)
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hJA : ∀ lam : ℝ, 1 ≤ lam → lam ≤ 2 → ∫⁻ x in steinRegion U r,
      ENNReal.ofReal (steinAvg U a r lam (fun y => ‖fderiv ℝ h y‖) x ^ 2) ≤
        ENNReal.ofReal CA * I := fun lam h1 h2 =>
    (hA lam h1 h2 _ hDn).trans (by gcongr)
  have hJY : ∫⁻ x in steinRegion U r, ENNReal.ofReal
      (((steinAvg U a r 1 h x - steinAvg U a r 2 h x) / euclideanInfDist U x) ^ 2) ≤
        ENNReal.ofReal CY * I := (hY h hh).trans (by gcongr)
  have m1 : Measurable fun x =>
      ENNReal.ofReal (steinAvg U a r 1 (fun y => ‖fderiv ℝ h y‖) x ^ 2) :=
    ((measurable_steinAvgW U a r 1 continuous_steinBump hDn).pow_const 2).ennreal_ofReal
  have m2 : Measurable fun x =>
      ENNReal.ofReal (steinAvg U a r 2 (fun y => ‖fderiv ℝ h y‖) x ^ 2) :=
    ((measurable_steinAvgW U a r 2 continuous_steinBump hDn).pow_const 2).ennreal_ofReal
  have hpt : ∀ x, ENNReal.ofReal (steinBlock U a r h x ^ 2) ≤
      ENNReal.ofReal 3 * ENNReal.ofReal (steinAvg U a r 1 (fun y => ‖fderiv ℝ h y‖) x ^ 2) +
        ENNReal.ofReal 3 * ENNReal.ofReal (steinAvg U a r 2 (fun y => ‖fderiv ℝ h y‖) x ^ 2) +
        ENNReal.ofReal 3 * ENNReal.ofReal
          (((steinAvg U a r 1 h x - steinAvg U a r 2 h x) / euclideanInfDist U x) ^ 2) := by
    intro x
    have hX1 : 0 ≤ steinAvg U a r 1 (fun y => ‖fderiv ℝ h y‖) x :=
      steinAvg_nonneg 1 (fun _ => norm_nonneg _) x
    have hX2 : 0 ≤ steinAvg U a r 2 (fun y => ‖fderiv ℝ h y‖) x :=
      steinAvg_nonneg 2 (fun _ => norm_nonneg _) x
    have hYe : (|steinAvg U a r 1 h x - steinAvg U a r 2 h x| / euclideanInfDist U x) ^ 2 =
        ((steinAvg U a r 1 h x - steinAvg U a r 2 h x) / euclideanInfDist U x) ^ 2 := by
      rw [← abs_of_nonneg (euclideanInfDist_nonneg U x), ← abs_div, sq_abs,
        abs_of_nonneg (euclideanInfDist_nonneg U x)]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hYe]
    exact sq_add3_le_hs _ _ _
  refine (lintegral_mono hpt).trans ?_
  have mm1 : Measurable fun x => ENNReal.ofReal 3 *
      ENNReal.ofReal (steinAvg U a r 1 (fun y => ‖fderiv ℝ h y‖) x ^ 2) := measurable_const.mul m1
  have mm : Measurable fun x => ENNReal.ofReal 3 *
      ENNReal.ofReal (steinAvg U a r 1 (fun y => ‖fderiv ℝ h y‖) x ^ 2) + ENNReal.ofReal 3 *
      ENNReal.ofReal (steinAvg U a r 2 (fun y => ‖fderiv ℝ h y‖) x ^ 2) :=
    mm1.add (measurable_const.mul m2)
  rw [lintegral_add_left mm, lintegral_add_left mm1, lintegral_const_mul _ m1,
    lintegral_const_mul _ m2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc _
      ≤ ENNReal.ofReal 3 * (ENNReal.ofReal CA * I) + ENNReal.ofReal 3 * (ENNReal.ofReal CA * I) +
          ENNReal.ofReal 3 * (ENNReal.ofReal CY * I) := by
        gcongr
        · exact hJA 1 le_rfl one_le_two
        · exact hJA 2 one_le_two le_rfl
    _ = ENNReal.ofReal (3 * (2 * CA + CY)) * I := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) hCY,
          ENNReal.ofReal_mul (by norm_num)]
        simp only [ENNReal.ofReal_ofNat]
        ring

/-- **The bound of the second derivatives in `L²(T)`**: for `u ∈ C²` and `‖v‖ ≤ 1`,
`∫_T (steinHessBound u v)² ≤ C ∫_U ‖D²u‖²`. -/
theorem exists_lintegral_steinRegion_sq_steinHessBound_le (hU : Convex ℝ U) (hUo : IsOpen U)
    (hne : U.Nonempty) (hr : 0 < r) (ha : ball a r ⊆ U) {R₀ : ℝ} (hR : U ⊆ ball a R₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Vec d → ℝ, ContDiff ℝ 2 u → ∀ v : Vec d, ‖v‖ ≤ 1 →
      ∫⁻ x in steinRegion U r, ENNReal.ofReal (steinHessBound U a r u v x ^ 2) ≤
        ENNReal.ofReal C * ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ (fderiv ℝ u) y‖ ^ 2) := by
  obtain ⟨CB, hCB, hB⟩ := exists_lintegral_steinRegion_sq_steinBlock_le (a := a) hU hUo hne hr ha hR
  obtain ⟨CP, hCP, hP⟩ :=
    exists_lintegral_steinRegion_sq_steinNormalCoeff_div_le (a := a) hU hUo hne hr ha hR
  refine ⟨3 * (CB + d * (d * CB) + CP), by positivity, fun u hu v hv => ?_⟩
  set I := ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ (fderiv ℝ u) y‖ ^ 2) with hI
  set B : Fin d → Vec d → ℝ := fun k => steinBlock U a r (fun y => fderiv ℝ u y (unitVector k))
    with hBdef
  have hsplit : ∀ x, steinHessBound U a r u v x = steinBlock U a r (fun y => fderiv ℝ u y v) x +
      ∑ k, B k x + |steinNormalCoeff U a r u x| / euclideanInfDist U x := fun x => rfl
  have hBk : ∀ k : Fin d, ∫⁻ x in steinRegion U r, ENNReal.ofReal (B k x ^ 2) ≤
      ENNReal.ofReal CB * I := fun k => hB u hu _ (norm_unitVector_le_hs k)
  have hB0 : ∀ k x, 0 ≤ B k x := fun k x => steinBlock_nonneg _ x
  have mB : ∀ k, Measurable fun x => ENNReal.ofReal (B k x ^ 2) := fun k =>
    ((measurable_steinBlock (contDiff_fderiv_apply hu _)).pow_const 2).ennreal_ofReal
  have mv : Measurable fun x =>
      ENNReal.ofReal (steinBlock U a r (fun y => fderiv ℝ u y v) x ^ 2) :=
    ((measurable_steinBlock (contDiff_fderiv_apply hu v)).pow_const 2).ennreal_ofReal
  have mS : Measurable fun x => ∑ k, ENNReal.ofReal (B k x ^ 2) :=
    Finset.measurable_sum _ fun k _ => mB k
  clear_value B
  have hpt : ∀ x, ENNReal.ofReal (steinHessBound U a r u v x ^ 2) ≤
      ENNReal.ofReal 3 * ENNReal.ofReal (steinBlock U a r (fun y => fderiv ℝ u y v) x ^ 2) +
        ENNReal.ofReal (3 * d) * ∑ k, ENNReal.ofReal (B k x ^ 2) +
        ENNReal.ofReal 3 *
          ENNReal.ofReal ((steinNormalCoeff U a r u x / euclideanInfDist U x) ^ 2) := by
    intro x
    have hBv : 0 ≤ steinBlock U a r (fun y => fderiv ℝ u y v) x := steinBlock_nonneg _ x
    have hS : 0 ≤ ∑ k, B k x := Finset.sum_nonneg fun k _ => hB0 k x
    have hQ : 0 ≤ |steinNormalCoeff U a r u x| / euclideanInfDist U x :=
      div_nonneg (abs_nonneg _) (euclideanInfDist_nonneg U x)
    have hQe : (|steinNormalCoeff U a r u x| / euclideanInfDist U x) ^ 2 =
        (steinNormalCoeff U a r u x / euclideanInfDist U x) ^ 2 := by
      rw [← abs_of_nonneg (euclideanInfDist_nonneg U x), ← abs_div, sq_abs,
        abs_of_nonneg (euclideanInfDist_nonneg U x)]
    have hSS : (∑ k, B k x) ^ 2 ≤ d * ∑ k, B k x ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun k => B k x)
      rwa [Finset.card_univ, Fintype.card_fin] at this
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => sq_nonneg _),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hQe]
    rw [hsplit]
    have h3 := sq_add3_le_hs (steinBlock U a r (fun y => fderiv ℝ u y v) x) (∑ k, B k x)
      (|steinNormalCoeff U a r u x| / euclideanInfDist U x)
    nlinarith
  refine (lintegral_mono hpt).trans ?_
  have mm1 : Measurable fun x => ENNReal.ofReal 3 *
      ENNReal.ofReal (steinBlock U a r (fun y => fderiv ℝ u y v) x ^ 2) := measurable_const.mul mv
  have mm : Measurable fun x => ENNReal.ofReal 3 *
      ENNReal.ofReal (steinBlock U a r (fun y => fderiv ℝ u y v) x ^ 2) +
      ENNReal.ofReal (3 * d) * ∑ k, ENNReal.ofReal (B k x ^ 2) :=
    mm1.add (measurable_const.mul mS)
  rw [lintegral_add_left mm, lintegral_add_left mm1, lintegral_const_mul _ mv,
    lintegral_const_mul _ mS, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ fun k _ => mB k]
  calc _
      ≤ ENNReal.ofReal 3 * (ENNReal.ofReal CB * I) +
          ENNReal.ofReal (3 * d) * ∑ _k : Fin d, ENNReal.ofReal CB * I +
          ENNReal.ofReal 3 * (ENNReal.ofReal CP * I) := by
        gcongr with k
        · exact hB u hu v hv
        · exact hBk k
        · exact hP u hu
    _ = ENNReal.ofReal (3 * (CB + d * (d * CB) + CP)) * I := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_add (by positivity) hCP, ENNReal.ofReal_add hCB (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
        ring

end QSH
