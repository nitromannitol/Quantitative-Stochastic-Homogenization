import QuantitativeStochasticHomogenization.AppB.TheoremB9K
import QuantitativeStochasticHomogenization.AppB.TheoremB10

/-!
# Theorem B.10 for every `k`: Morrey's inequality in `W^{k,p}`

Armstrong–Kuusi–Mourrat, Appendix B, Theorem B.10: for `k ≥ 1` and `p ∈ [1, ∞]` with `d < kp`
there is `C(k, p, d)` such that, for every ball `B_r(z)` and `v ∈ W^{k,p}(B_r(z))`,
`inf_{w ∈ P_{k-1}} ‖v - w‖_{L^∞(B_r(z))} ≤ C r^k ‖∇^k v‖_{L̲^p(B_r(z))}` (B.8), `w = 0` may be taken
if `v ∈ W^{k,p}_0(B_r(z))`, and `‖v‖_{L^∞(ℝ^d)} ≤ C ‖v‖_{W^{k,p}(ℝ^d)}` for `v ∈ W^{k,p}(ℝ^d)`
(B.9). The case `k = 1` is `theorem_B_10_one`.

The book prints no proof (AKM 28266, "They can be found in [96]"). The proof here is by induction
on `k`. Call `p` a Morrey exponent if `d < p`, or `d = p = 1`. For a Morrey exponent every
`f ∈ W^{1,p}(B_r)` satisfies `‖f - (f)_{B_r}‖_{L^∞(B_r)} ≤ C r ‖∇f‖_{L̲^p(B_r)}`
(`exists_morrey_average`; for `d = p = 1` this is the fundamental theorem of calculus on a line,
`ae_abs_sub_integralAverage_le_one`) and `‖f‖_{L^∞(B_r)} ≤ C r ‖∇f‖_{L̲^p(B_r)}` on `W^{1,p}_0(B_r)`
(`exists_morrey_zero`). One step from order `k + 1` to order `k`:
- for a Morrey exponent, subtracting the polynomial whose derivatives of order `k` are the
  averages of those of `v`, `v - P ∈ W^{k,∞}(B_r)` (`morrey_step`, `morrey_zero_step`);
- otherwise `p ≤ d`, and with `p' = p` if `p < d`, `p' = d - 1/2` if `p = d ≥ 2`, the exponent
  `p₁ = dp'/(d - p')` of `appB_poincare_step` and `appB_zero_step` satisfies `d < k p₁`.
(B.9) on `ℝ^d` follows from the inhomogeneous bound `‖v‖_{L^∞(B)} ≤ C ‖v‖_{W^{k,p}(B)}` on the balls
`B = B_{√d}(z)`, proved by the same induction (`exists_eLpNorm_top_le_wkpMeanNorm_ball`), since
these balls cover `ℝ^d`.
-/

open MeasureTheory Filter MvPolynomial
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### Morrey's inequality for `p = d = 1` -/

/-- On a line: for `u ∈ C¹` and `x, y` in a convex set `K ⊆ ℝ¹`, `|u(y) - u(x)| ≤ ∫_K |Du|`. -/
theorem ofReal_abs_sub_le_lintegral_fderiv_one {u : Vec 1 → ℝ} (hu : ContDiff ℝ 1 u)
    {K : Set (Vec 1)} (hK : MeasurableSet K) (hKc : Convex ℝ K) {x y : Vec 1} (hx : x ∈ K)
    (hy : y ∈ K) :
    ENNReal.ofReal |u y - u x| ≤ ∫⁻ z in K, ‖fderiv ℝ u z‖ₑ := by
  set e : ℝ → Vec 1 := ⇑(MeasurableEquiv.funUnique (Fin 1) ℝ).symm with he
  have hes : e = fun s _ => s := rfl
  have hee : ∀ w : Vec 1, e (w 0) = w := fun w => funext fun i => by
    rw [hes, Subsingleton.elim i 0]
  have hde : ∀ s, HasDerivAt e (fun _ => (1 : ℝ)) s := fun s => by
    rw [hes]
    exact hasDerivAt_pi.2 fun _ => hasDerivAt_id s
  have hD : ∀ s, HasDerivAt (u ∘ e) (fderiv ℝ u (e s) (fun _ => 1)) s := fun s =>
    ((hu.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s (hde s)
  have hcont : Continuous fun s => fderiv ℝ u (e s) (fun _ => (1 : ℝ)) := by
    have : Continuous e := by rw [hes]; exact continuous_pi fun _ => continuous_id
    exact ((hu.continuous_fderiv one_ne_zero).comp this).clm_apply continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hD s)
    (hcont.intervalIntegrable (x 0) (y 0))
  simp only [Function.comp_apply, hee] at hftc
  have hconv : Convex ℝ (e ⁻¹' K) := hKc.is_linear_preimage ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hsub : Set.uIoc (x 0) (y 0) ⊆ e ⁻¹' K := by
    refine Set.uIoc_subset_uIcc.trans ?_
    rw [← segment_eq_uIcc]
    exact hconv.segment_subset (by simpa [hee] using hx) (by simpa [hee] using hy)
  have hme : MeasurePreserving e volume volume := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have h1 : ‖(fun _ => (1 : ℝ) : Vec 1)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => by simp
  calc ENNReal.ofReal |u y - u x|
      = ‖∫ s in Set.uIoc (x 0) (y 0), fderiv ℝ u (e s) (fun _ => 1)‖ₑ := by
        rw [← hftc, ← Real.enorm_eq_ofReal_abs, ← enorm_norm,
          intervalIntegral.norm_integral_eq_norm_integral_uIoc, enorm_norm]
    _ ≤ ∫⁻ s in Set.uIoc (x 0) (y 0), ‖fderiv ℝ u (e s) (fun _ => 1)‖ₑ :=
        enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ s in e ⁻¹' K, ‖fderiv ℝ u (e s)‖ₑ := by
        refine (lintegral_mono fun s => ?_).trans (lintegral_mono_set hsub)
        rw [← ofReal_norm, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_of_le_one_right (norm_nonneg _) h1))
    _ = ∫⁻ z in K, ‖fderiv ℝ u z‖ₑ :=
        hme.setLIntegral_comp_preimage hK (hu.continuous_fderiv one_ne_zero).enorm.measurable

/-- If `|f(x) - f(y)| ≤ A` for every `y ∈ U`, then `|f(x) - (f)_U| ≤ A`. -/
theorem abs_sub_integralAverage_le_of_forall {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {f : Vec d → ℝ} (hf : IntegrableOn f U) {x : Vec d} {A : ℝ}
    (h : ∀ y ∈ U, |f x - f y| ≤ A) : |f x - PDE.integralAverage U f| ≤ A := by
  have hm : 0 < (volume U).toReal := ENNReal.toReal_pos hU0 hUt
  have hr : volume.real U = (volume U).toReal := rfl
  have e : f x - PDE.integralAverage U f = (volume U).toReal⁻¹ * ∫ y in U, (f x - f y) := by
    rw [PDE.integralAverage, integral_sub (μ := volume.restrict U) (f := fun _ => f x) (g := f)
      (integrableOn_const hUt) hf, setIntegral_const,
      smul_eq_mul, hr]
    field_simp
  have hI := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := U)
    (f := fun y => f x - f y) (lt_top_iff_ne_top.2 hUt)
    (fun y hy => by rw [Real.norm_eq_abs]; exact h y hy)
  rw [Real.norm_eq_abs, hr] at hI
  rw [e, abs_mul, abs_of_pos (inv_pos.2 hm)]
  calc (volume U).toReal⁻¹ * |∫ y in U, (f x - f y)|
      ≤ (volume U).toReal⁻¹ * (A * (volume U).toReal) := by gcongr
    _ = A := by field_simp

/-- `∫_U |Df| ≤ |U| ‖∇f‖_{L̲^1(U)}` for `f ∈ C¹(ℝ¹)`. -/
theorem lintegral_enorm_fderiv_le_one {U : Set (Vec 1)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {f : Vec 1 → ℝ}
    (hm : AEStronglyMeasurable (fun y => PDE.vecEuclideanNorm (PDE.classicalGradient f y))
      (volume.restrict U)) :
    ∫⁻ y in U, ‖fderiv ℝ f y‖ₑ ≤
      volume U * PDE.eLpMeanNormOn U 1
        (fun y => PDE.vecEuclideanNorm (PDE.classicalGradient f y)) := by
  rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn (lt_top_iff_ne_top.2 hUt), div_one,
    ENNReal.toReal_one, ENNReal.rpow_one, ← mul_assoc, ENNReal.mul_inv_cancel hU0 hUt, one_mul,
    PDE.eLpNormOn, eLpNorm_one_eq_lintegral_enorm hm]
  refine lintegral_mono fun y => ?_
  have h := norm_fderiv_le_sqrt_mul f y
  simp only [Nat.cast_one, Real.sqrt_one, one_mul] at h
  rw [← ofReal_norm, Real.enorm_of_nonneg (PDE.vecEuclideanNorm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h

/-- Morrey's inequality for `p = d = 1`: almost every `x ∈ B_r(z) ⊆ ℝ¹` satisfies
`|u(x) - (u)_{B_r(z)}| ≤ |B_r(z)| ‖∇u‖_{L̲^1(B_r(z))}` for `u ∈ W^{1,1}(B_r(z))` (the smooth convex
approximants of `ae_abs_sub_integralAverage_le_of_convex` with the bound on a line). -/
theorem ae_abs_sub_integralAverage_le_one (z : Vec 1) {r : ℝ} (hr : 0 < r) {u : Vec 1 → ℝ}
    {G : Vec 1 → Vec 1} (hu : IsW1p (ball z r) 1 u G) :
    ∀ᵐ x ∂(volume.restrict (ball z r)), |u x - PDE.integralAverage (ball z r) u| ≤
      (volume (ball z r)).toReal *
        (PDE.eLpMeanNormOn (ball z r) 1 (fun y => PDE.vecEuclideanNorm (G y))).toReal := by
  have hU := isOpenBoundedConvexDomain_ball_of_pos z hr
  have hU0 : volume (ball z r) ≠ 0 := (volume_ball_pos_of_pos z hr).ne'
  have hUt := volume_ball_ne_top_of_pos z hr
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU.1 z (center_mem_ball z hr)
  have hr2 : 0 < ε / 2 := half_pos hε
  have hball : Metric.closedBall z (ε / 2) ⊆ ball z r :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hεU
  set w := hu.toW1pFunction with hw
  set ψ : ℕ → PDE.W1pFunction (ball z r) 1 := fun n =>
    PDE.W1pFunction.convexApproxSmoothW1p hU le_rfl w z hr2 n with hψ
  have hlp := PDE.W1pFunction.tendsto_convexApproxSmoothW1p_toFun_eLpNorm_sub hU le_rfl
    ENNReal.one_ne_top w hball hr2
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hlp).exists_seq_tendsto_ae
  have havg := PDE.W1pFunction.tendsto_convexApproxSmoothW1p_integralAverage hU le_rfl
    ENNReal.one_ne_top w hball hr2 (pos_iff_ne_zero.2 hU0)
  have hgrad := PDE.W1pFunction.tendsto_convexApproxSmoothW1p_grad_euclidean_eLpMeanNorm hU
    le_rfl ENNReal.one_ne_top w hball hr2 (pos_iff_ne_zero.2 hU0)
  have hfin : PDE.eLpMeanNormOn (ball z r) 1 (fun y => PDE.vecEuclideanNorm (w.grad y)) ≠ ⊤ :=
    eLpMeanNormOn_ne_top_of_memLp hU0 hUt hu.memLp_euclideanNorm
  have hbound : ∀ n, ∀ x ∈ ball z r,
      |(ψ n).toFun x - PDE.integralAverage (ball z r) (ψ n).toFun| ≤ (volume (ball z r)).toReal *
        (PDE.eLpMeanNormOn (ball z r) 1 (fun y => PDE.vecEuclideanNorm ((ψ n).grad y))).toReal := by
    intro n x hx
    set f := (ψ n).toFun with hf
    have hfs : ContDiff ℝ 1 f :=
      (PDE.W1pFunction.contDiff_convexApproxSmoothW1p_toFun hU le_rfl w z hr2 n).of_le
        (by exact_mod_cast le_top)
    have hGm : MemLp (fun y => PDE.vecEuclideanNorm ((ψ n).grad y)) 1
        (volume.restrict (ball z r)) :=
      PDE.GradMemLpOn.memLp_vecEuclideanNorm (ψ n).gradMemLp
    have hMfin : PDE.eLpMeanNormOn (ball z r) 1
        (fun y => PDE.vecEuclideanNorm ((ψ n).grad y)) ≠ ⊤ :=
      eLpMeanNormOn_ne_top_of_memLp hU0 hUt hGm
    have hD : ∫⁻ y in ball z r, ‖fderiv ℝ f y‖ₑ ≤ volume (ball z r) *
        PDE.eLpMeanNormOn (ball z r) 1 (fun y => PDE.vecEuclideanNorm ((ψ n).grad y)) :=
      lintegral_enorm_fderiv_le_one hU0 hUt hGm.aestronglyMeasurable
    refine abs_sub_integralAverage_le_of_forall hU0 hUt
      (memLp_one_iff_integrable.1 (ψ n).memLp) fun y hy => ?_
    have h1 := ofReal_abs_sub_le_lintegral_fderiv_one hfs hU.1.measurableSet hU.2.2 hy hx
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hUt, ENNReal.ofReal_toReal hMfin]
    exact h1.trans hD
  filter_upwards [hae, ae_restrict_mem hU.1.measurableSet] with x hx hxU
  exact le_of_tendsto_of_tendsto' ((hx.sub (havg.comp hns.tendsto_atTop)).abs)
    (tendsto_const_nhds.mul ((ENNReal.tendsto_toReal hfin).comp
      (hgrad.comp hns.tendsto_atTop))) fun k => hbound (ns k) x hxU

/-- A test function in `B_r(z) ⊆ ℝ¹` satisfies `|φ(x)| ≤ ∫_{B_r(z)} |Dφ|`: compare with a zero of
`φ` in `B_{2r}(z)`. -/
theorem ofReal_abs_le_of_isSpatialTest_ball_one (z : Vec 1) {r : ℝ} (hr : 0 < r)
    {φ : Vec 1 → ℝ} (hφ : IsSpatialTest (ball z r) φ) (x : Vec 1) :
    ENNReal.ofReal |φ x| ≤ ∫⁻ y in ball z r, ‖fderiv ℝ φ y‖ₑ := by
  have hr2 : 0 < 2 * r := by positivity
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by exact_mod_cast le_top)
  have hBK : ball z r ⊆ ball z (2 * r) := fun y hy => by
    have : euclideanNorm (y - z) < r := hy
    show euclideanNorm (y - z) < 2 * r
    linarith
  have h0 : ∀ y, y ∉ ball z r → φ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hφ.2.2 h)
  by_cases hxK : x ∈ ball z (2 * r)
  swap
  · rw [h0 x fun h => hxK (hBK h), abs_zero, ENNReal.ofReal_zero]
    exact zero_le
  set y : Vec 1 := z + (3 * r / 2) • PDE.basisVec 0 with hy
  have hyz : euclideanNorm (y - z) = 3 * r / 2 := by
    rw [hy, add_sub_cancel_left, euclideanNorm_eq_vecEuclideanNorm, PDE.vecEuclideanNorm_smul,
      PDE.vecEuclideanNorm_basisVec, mul_one, abs_of_pos (by positivity)]
  have hyK : y ∈ ball z (2 * r) := by
    show euclideanNorm (y - z) < 2 * r
    rw [hyz]
    linarith
  have hyB : y ∉ ball z r := by
    intro h
    have : euclideanNorm (y - z) < r := h
    rw [hyz] at this
    linarith
  have hK := isOpenBoundedConvexDomain_ball_of_pos z hr2
  have h1 := ofReal_abs_sub_le_lintegral_fderiv_one hφ1 hK.1.measurableSet hK.2.2 hyK hxK
  rw [h0 y hyB, sub_zero] at h1
  have hsupp : Function.support (fun y => ‖fderiv ℝ φ y‖ₑ) ⊆ ball z r := fun y hy => by
    by_contra hyr
    exact hy (show ‖fderiv ℝ φ y‖ₑ = 0 by
      rw [← ofReal_norm, fderiv_of_notMem_tsupport ℝ fun h => hyr (hφ.2.2 h), norm_zero,
        ENNReal.ofReal_zero])
  rwa [setLIntegral_eq_of_support_subset (hsupp.trans hBK),
    ← setLIntegral_eq_of_support_subset hsupp] at h1

/-- The zero-boundary bound passes from test functions to `W^{1,p}_0(U)`: if
`|φ| ≤ c ‖∇φ‖_{L̲^p(U)}` for every test function in `U`, then `‖v‖_{L^∞(U)} ≤ c ‖∇v‖_{L̲^p(U)}` for
`v ∈ W^{1,p}_0(U)` (as in `eLpNorm_top_ball_le_of_isW01p`). -/
theorem eLpNorm_top_le_of_isW01p_of_test {U : Set (Vec d)} (hB0 : volume U ≠ 0)
    (hBt : volume U ≠ ⊤) {p : ℝ} (hp : 1 ≤ p) {c : ℝ} (hc0 : 0 ≤ c)
    (htest : ∀ φ : Vec d → ℝ, IsSpatialTest U φ → ∀ x, |φ x| ≤ c *
      (PDE.eLpMeanNormOn U (ENNReal.ofReal p) (fun y => euclideanNorm (gradient φ y))).toReal)
    {v : Vec d → ℝ} {g : Vec d → Vec d} (hv : IsW01p U (ENNReal.ofReal p) v g) :
    eLpNorm v ⊤ (volume.restrict U) ≤
      ENNReal.ofReal c * PDE.eLpMeanNormOn U (ENNReal.ofReal p) (fun x => euclideanNorm (g x)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  obtain ⟨φ, hφ, hlim⟩ := hv.2
  set μ := volume.restrict U with hμ
  have hval : Tendsto (fun n => eLpNorm (φ n - v) (ENNReal.ofReal p) μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      (fun n => eLpNorm_le_w1pNorm U _ (fun x => φ n x - v x) (fun x => gradient (φ n) x - g x))
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (by simpa using hp0) hval).exists_seq_tendsto_ae
  set A := PDE.eLpMeanNormOn U (ENNReal.ofReal p) (fun x => euclideanNorm (g x)) with hA
  have hAfin : A ≠ ⊤ := eLpMeanNormOn_ne_top_of_memLp hB0 hBt hv.1.memLp_euclideanNorm
  set E : ℕ → ℝ≥0∞ := fun n =>
    PDE.eLpMeanNormOn U (ENNReal.ofReal p) (fun x => euclideanNorm (gradient (φ n) x - g x))
    with hE
  have hgm : AEStronglyMeasurable g μ := hv.1.2.1.aestronglyMeasurable
  have hEle : ∀ n, E n ≤ (volume U)⁻¹ ^ (1 / ENNReal.ofReal p).toReal *
      w1pNorm U (ENNReal.ofReal p) (fun x => φ n x - v x) (fun x => gradient (φ n) x - g x) := by
    intro n
    show PDE.eLpMeanNormOn U (ENNReal.ofReal p)
      (fun x => euclideanNorm (gradient (φ n) x - g x)) ≤ _
    rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn (lt_top_iff_ne_top.2 hBt)]
    refine mul_le_mul' le_rfl ?_
    have hm : AEStronglyMeasurable (fun x => gradient (φ n) x - g x) μ :=
      (continuous_gradient_of_contDiff
        ((hφ n).1.of_le (by exact_mod_cast le_top))).aestronglyMeasurable.sub hgm
    exact (eLpNorm_euclideanNorm_le_sum hp1 hm).trans le_add_self
  have hEt : Tendsto E atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := (volume U)⁻¹ ^ (1 / ENNReal.ofReal p).toReal) hlim
      (Or.inr (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.inv_ne_top.2 hB0)))
    rw [mul_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) hEle
  have hbound : ∀ n x, E n ≠ ⊤ → |φ n x| ≤ c * (A.toReal + (E n).toReal) := by
    intro n x hEn
    have hφ1 : ContDiff ℝ 1 (φ n) := (hφ n).1.of_le (by exact_mod_cast le_top)
    have h1 := htest (φ n) (hφ n) x
    have hN : PDE.eLpMeanNormOn U (ENNReal.ofReal p) (fun y => euclideanNorm (gradient (φ n) y)) ≤
        A + E n := by
      change eLpNorm _ _ (PDE.normalizedVolumeOn U) ≤
        eLpNorm _ _ (PDE.normalizedVolumeOn U) + eLpNorm _ _ (PDE.normalizedVolumeOn U)
      refine le_trans ?_ (eLpNorm_add_le hp1)
      refine eLpNorm_mono_real (PDE.continuous_vecEuclideanNorm.comp
        (continuous_gradient_of_contDiff hφ1)).aestronglyMeasurable fun y => ?_
      rw [Real.norm_of_nonneg (show 0 ≤ euclideanNorm (gradient (φ n) y) from Real.sqrt_nonneg _),
        Pi.add_apply]
      have := PDE.vecEuclideanNorm_add_le (g y) (gradient (φ n) y - g y)
      rwa [add_sub_cancel] at this
    have hN' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hAfin, hEn⟩) hN
    rw [ENNReal.toReal_add hAfin hEn] at hN'
    exact h1.trans (mul_le_mul_of_nonneg_left hN' hc0)
  have hEv : ∀ᶠ k in atTop, E (ns k) ≠ ⊤ :=
    (hEt.comp hns.tendsto_atTop).eventually (gt_mem_nhds zero_lt_one) |>.mono
      fun k hk => ne_top_of_lt hk
  have hlimE : Tendsto (fun k => c * (A.toReal + (E (ns k)).toReal)) atTop
      (𝓝 (c * (A.toReal + 0))) := by
    refine tendsto_const_nhds.mul (tendsto_const_nhds.add ?_)
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hEt.comp hns.tendsto_atTop)
    rw [ENNReal.toReal_zero] at this
    exact this
  rw [add_zero] at hlimE
  have hvb : ∀ᵐ x ∂μ, ‖v x‖ ≤ c * A.toReal := by
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs]
    exact le_of_tendsto_of_tendsto hx.abs hlimE (hEv.mono fun k hk => hbound (ns k) x hk)
  rw [eLpNorm_exponent_top hv.1.1.aestronglyMeasurable]
  refine (eLpNormEssSup_le_of_ae_bound hvb).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul hc0, ENNReal.ofReal_toReal hAfin]

/-! ### Morrey exponents: `d < p`, or `d = p = 1` -/

/-- On a set of finite measure, the normalized `L^∞` norm is the `L^∞` norm on it. -/
theorem eLpMeanNormOn_top_eq {U : Set (Vec d)} (hUt : volume U ≠ ⊤) {E : Type*}
    [NormedAddCommGroup E] (f : Vec d → E) :
    PDE.eLpMeanNormOn U ⊤ f = eLpNorm f ⊤ (volume.restrict U) := by
  rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn (lt_top_iff_ne_top.2 hUt)]
  simp [PDE.eLpNormOn]

/-- For a Morrey exponent `p`, `‖f - (f)_{B_r}‖_{L^∞(B_r)} ≤ C r ‖∇f‖_{L̲^p(B_r)}` for
`f ∈ W^{1,p}(B_r(z))`. -/
private theorem exists_morrey_average (hd : 0 < d) {p : ℝ≥0∞}
    (hM : (d : ℝ≥0∞) < p ∨ (d = 1 ∧ p = 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r → ∀ (f : Vec d → ℝ) (G : Vec d → Vec d),
      IsW1p (ball z r) p f G →
        eLpNorm (fun x => f x - PDE.integralAverage (ball z r) f) ⊤
            (volume.restrict (ball z r)) ≤
          ENNReal.ofReal (C * r) *
            PDE.eLpMeanNormOn (ball z r) p (fun x => euclideanNorm (G x)) := by
  rcases hM with hdp | ⟨rfl, rfl⟩
  · by_cases hpt : p = ⊤
    · subst hpt
      have hdq : (d : ℝ) < d + 1 := by linarith
      have hc : 0 < 1 - (d : ℝ) / (d + 1) := by
        have : (d : ℝ) / (d + 1) < 1 := (div_lt_one (by positivity)).2 hdq
        linarith
      refine ⟨2 * Real.sqrt d / (1 - d / (d + 1)), div_pos (by positivity) hc,
        fun z r hr f G hf => ?_⟩
      have hBt := volume_ball_ne_top_of_pos z hr
      exact (eLpNorm_top_sub_integralAverage_ball_le hd hdq z hr (hf.of_top hBt)).trans
        (mul_le_mul' le_rfl (eLpMeanNormOn_le_eLpMeanNormOn_top
          (volume_ball_pos_of_pos z hr).ne' hBt _ _))
    · obtain ⟨q, rfl⟩ : ∃ q : ℝ, p = ENNReal.ofReal q :=
        ⟨p.toReal, (ENNReal.ofReal_toReal hpt).symm⟩
      have hdq : (d : ℝ) < q := by
        have h := ENNReal.toReal_strict_mono hpt hdp
        rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal] at h
        by_contra hq
        rw [ENNReal.ofReal_of_nonpos (by linarith)] at hdp
        exact absurd hdp (not_lt.2 zero_le)
      have hc : 0 < 1 - (d : ℝ) / q := by
        have : (d : ℝ) / q < 1 := (div_lt_one ((Nat.cast_pos.2 hd).trans hdq)).2 hdq
        linarith
      exact ⟨2 * Real.sqrt d / (1 - d / q), div_pos (by positivity) hc,
        fun z r hr f G hf => eLpNorm_top_sub_integralAverage_ball_le hd hdq z hr hf⟩
  · refine ⟨2, two_pos, fun z r hr f G hf => ?_⟩
    have hae := ae_abs_sub_integralAverage_le_one z hr hf
    have hUt := volume_ball_ne_top_of_pos z hr
    have : IsFiniteMeasure (volume.restrict (ball z r)) := isFiniteMeasure_restrict.2 hUt
    have hfin : PDE.eLpMeanNormOn (ball z r) 1 (fun x => euclideanNorm (G x)) ≠ ⊤ :=
      eLpMeanNormOn_ne_top_of_memLp (volume_ball_pos_of_pos z hr).ne' hUt hf.memLp_euclideanNorm
    have hvol : (volume (ball z r)).toReal ≤ 2 * r := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (volume_ball_le z hr)
      rwa [ENNReal.toReal_ofReal (by positivity), pow_one] at this
    rw [eLpNorm_exponent_top (f := fun x => f x - PDE.integralAverage (ball z r) f)
      (hf.1.sub (memLp_const _)).aestronglyMeasurable]
    refine (eLpNormEssSup_le_of_ae_bound (C := 2 * r *
      (PDE.eLpMeanNormOn (ball z r) 1 (fun x => euclideanNorm (G x))).toReal) ?_).trans
      (le_of_eq ?_)
    · filter_upwards [hae] with x hx
      rw [Real.norm_eq_abs]
      exact hx.trans (mul_le_mul_of_nonneg_right hvol ENNReal.toReal_nonneg)
    · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hfin]

/-- For a Morrey exponent, `W^{1,p}(B_r(z)) ⊂ L^∞(B_r(z))`. -/
theorem IsW1p.memLp_top_of_morrey (hd : 0 < d) {p : ℝ≥0∞}
    (hM : (d : ℝ≥0∞) < p ∨ (d = 1 ∧ p = 1)) {z : Vec d} {r : ℝ} (hr : 0 < r)
    {f : Vec d → ℝ} {G : Vec d → Vec d} (hf : IsW1p (ball z r) p f G) :
    MemLp f ⊤ (volume.restrict (ball z r)) := by
  obtain ⟨C, -, hC⟩ := exists_morrey_average hd hM
  have hU0 := (volume_ball_pos_of_pos z hr).ne'
  have hUt := volume_ball_ne_top_of_pos z hr
  have : IsFiniteMeasure (volume.restrict (ball z r)) := isFiniteMeasure_restrict.2 hUt
  have hfin : PDE.eLpMeanNormOn (ball z r) p (fun x => euclideanNorm (G x)) ≠ ⊤ :=
    eLpMeanNormOn_ne_top_of_memLp hU0 hUt hf.memLp_euclideanNorm
  have h1 : MemLp (fun x => f x - PDE.integralAverage (ball z r) f) ⊤
      (volume.restrict (ball z r)) :=
    (hC z r hr f G hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top)
  have e : f = (fun x => f x - PDE.integralAverage (ball z r) f) +
      fun _ => PDE.integralAverage (ball z r) f := by
    funext x
    simp
  rw [e]
  exact h1.add (memLp_const _)

/-- For a Morrey exponent, `‖f‖_{L^∞(B_r)} ≤ C r ‖∇f‖_{L̲^p(B_r)}` for `f ∈ W^{1,p}_0(B_r(z))`. -/
private theorem exists_morrey_zero (hd : 0 < d) {p : ℝ≥0∞}
    (hM : (d : ℝ≥0∞) < p ∨ (d = 1 ∧ p = 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r → ∀ (f : Vec d → ℝ) (G : Vec d → Vec d),
      IsW01p (ball z r) p f G →
        eLpNorm f ⊤ (volume.restrict (ball z r)) ≤
          ENNReal.ofReal (C * r) *
            PDE.eLpMeanNormOn (ball z r) p (fun x => euclideanNorm (G x)) := by
  rcases hM with hdp | ⟨rfl, rfl⟩
  · obtain ⟨C, hC, hball, -⟩ := theorem_B_10_one hd p hdp
    exact ⟨C, hC, fun z r hr f G hf => (hball z r hr f G).2 hf⟩
  · refine ⟨2, two_pos, fun z r hr f G hf => ?_⟩
    have hU0 := (volume_ball_pos_of_pos z hr).ne'
    have hUt := volume_ball_ne_top_of_pos z hr
    have hvol : volume (ball z r) ≤ ENNReal.ofReal (2 * r) := by
      simpa using volume_ball_le z hr
    have htest : ∀ φ : Vec 1 → ℝ, IsSpatialTest (ball z r) φ → ∀ x, |φ x| ≤ 2 * r *
        (PDE.eLpMeanNormOn (ball z r) (ENNReal.ofReal 1)
          (fun y => euclideanNorm (gradient φ y))).toReal := by
      intro φ hφ x
      have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by exact_mod_cast le_top)
      have hgc : Continuous fun y => PDE.vecEuclideanNorm (PDE.classicalGradient φ y) :=
        PDE.continuous_vecEuclideanNorm.comp (continuous_gradient_of_contDiff hφ1)
      have hm : MemLp (fun y => PDE.vecEuclideanNorm (PDE.classicalGradient φ y)) 1
          (volume.restrict (ball z r)) :=
        memLp_restrict_of_continuous_of_isBounded hgc (isBounded_ball z r) 1
      have hfin := eLpMeanNormOn_ne_top_of_memLp hU0 hUt hm
      have h1 := (ofReal_abs_le_of_isSpatialTest_ball_one z hr hφ x).trans
        ((lintegral_enorm_fderiv_le_one hU0 hUt hm.aestronglyMeasurable).trans
          (mul_le_mul' hvol le_rfl))
      rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
      rw [ENNReal.ofReal_one]
      exact h1
    have hf' : IsW01p (ball z r) (ENNReal.ofReal 1) f G := by rwa [ENNReal.ofReal_one]
    have h := eLpNorm_top_le_of_isW01p_of_test hU0 hUt le_rfl (by positivity) htest hf'
    rwa [ENNReal.ofReal_one] at h

/-- One step for (B.8) with a Morrey exponent: for `v ∈ W^{k+1,p}(B_r)` and the polynomial `P` of
degree `≤ k` with `∂^l P = (∂^l v)_{B_r}`, `|l| = k`, `v - P ∈ W^{k,∞}(B_r)` and
`‖∇^k (v - P)‖_{L^∞} ≤ d^k C r ‖∇^{k+1} v‖_{L̲^p}`. -/
private theorem morrey_step (hd : 0 < d) {p : ℝ≥0∞} (hM : (d : ℝ≥0∞) < p ∨ (d = 1 ∧ p = 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (z : Vec d) (r : ℝ), 0 < r →
      ∀ (v : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ),
      IsWkp (ball z r) p (k + 1) v g →
        ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ k ∧
          IsWkp (ball z r) ⊤ k (fun x => v x - eval x P)
            (fun l x => g l x - eval x (listPderiv l P)) ∧
          PDE.eLpMeanNormOn (ball z r) ⊤
              (kGradNorm k fun l x => g l x - eval x (listPderiv l P)) ≤
            ENNReal.ofReal ((d : ℝ) ^ k * C * r) *
              PDE.eLpMeanNormOn (ball z r) p (kGradNorm (k + 1) g) := by
  obtain ⟨CA, hCA, hA⟩ := exists_morrey_average hd hM
  refine ⟨CA, hCA, fun k z r hr v g hv => ?_⟩
  obtain ⟨P, hPdeg, hPl⟩ := (hv.mono_order (Nat.le_succ k)).exists_polynomial_correction
    (isOpen_ball z r)
  have hw := hv.sub_eval (isBounded_ball z r) P
  have hUt := volume_ball_ne_top_of_pos z hr
  set h : List (Fin d) → Vec d → ℝ := fun l x => g l x - eval x (listPderiv l P) with hh
  have htop : ∀ w : Fin k → Fin d,
      PDE.eLpMeanNormOn (ball z r) ⊤ (h (List.ofFn w)) ≤
        ENNReal.ofReal (CA * r) * PDE.eLpMeanNormOn (ball z r) p (kGradNorm (k + 1) g) := by
    intro w
    have hlen : (List.ofFn w).length = k := List.length_ofFn
    have e : h (List.ofFn w) = fun x =>
        g (List.ofFn w) x - PDE.integralAverage (ball z r) (g (List.ofFn w)) := by
      funext x
      simp only [hh, hPl _ hlen, eval_C]
    rw [e, eLpMeanNormOn_top_eq hUt]
    refine (hA z r hr _ _ (hv.isW1p (l := List.ofFn w) (by omega))).trans
      (mul_le_mul' le_rfl ?_)
    have hG := (hv.isW1p (l := List.ofFn w) (by omega)).2.1.aestronglyMeasurable
    refine eLpNorm_mono_real
      ((PDE.continuous_vecEuclideanNorm.comp_aestronglyMeasurable hG).smul_measure _) fun x => ?_
    rw [Real.norm_of_nonneg (show 0 ≤ euclideanNorm _ from Real.sqrt_nonneg _)]
    simpa only [hlen] using euclideanNorm_cons_le_kGradNorm g (List.ofFn w) x
  refine ⟨P, hPdeg, ⟨hw.nil, fun l hl => (hw.isW1p (by omega)).memLp_top_of_morrey hd hM hr,
    fun l i hl => hw.weak l i (by omega)⟩, ?_⟩
  calc PDE.eLpMeanNormOn (ball z r) ⊤ (kGradNorm k h)
      ≤ PDE.eLpMeanNormOn (ball z r) ⊤ (fun x => ∑ w : Fin k → Fin d, |h (List.ofFn w) x|) := by
        refine eLpNorm_mono_real ((aestronglyMeasurable_kGradNorm fun w =>
          (hw.memLp (List.ofFn w) (by simp)).aestronglyMeasurable).smul_measure _) fun x => ?_
        rw [Real.norm_of_nonneg (show 0 ≤ kGradNorm k h x from Real.sqrt_nonneg _)]
        exact kGradNorm_le_sum_abs k h x
    _ ≤ ∑ w : Fin k → Fin d, PDE.eLpMeanNormOn (ball z r) ⊤ (h (List.ofFn w)) :=
        appB_eLpMeanNormOn_sum_abs_le le_top _ fun w _ =>
          (hw.memLp (List.ofFn w) (by simp)).aestronglyMeasurable
    _ ≤ ∑ _w : Fin k → Fin d, ENNReal.ofReal (CA * r) *
          PDE.eLpMeanNormOn (ball z r) p (kGradNorm (k + 1) g) :=
        Finset.sum_le_sum fun w _ => htop w
    _ = ENNReal.ofReal ((d : ℝ) ^ k * CA * r) *
          PDE.eLpMeanNormOn (ball z r) p (kGradNorm (k + 1) g) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, ← mul_assoc]
        simp only [Fintype.card_fin]
        congr 1
        rw [mul_assoc ((d : ℝ) ^ k), ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ k),
          ENNReal.ofReal_pow (Nat.cast_nonneg d), ENNReal.ofReal_natCast, Nat.cast_pow]

/-- One step for the zero-boundary case with a Morrey exponent: `W^{k+1,p}_0(B_r) ⊂ W^{k,∞}_0(B_r)`
and `‖∇^k v‖_{L^∞} ≤ d^k C r ‖∇^{k+1} v‖_{L̲^p}`. -/
private theorem morrey_zero_step (hd : 0 < d) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hM : (d : ℝ≥0∞) < p ∨ (d = 1 ∧ p = 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (z : Vec d) (r : ℝ), 0 < r →
      ∀ (v : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ),
      IsW0kp (ball z r) p (k + 1) v g →
        IsW0kp (ball z r) ⊤ k v g ∧
          PDE.eLpMeanNormOn (ball z r) ⊤ (kGradNorm k g) ≤
            ENNReal.ofReal ((d : ℝ) ^ k * C * r) *
              PDE.eLpMeanNormOn (ball z r) p (kGradNorm (k + 1) g) := by
  obtain ⟨C0, hC0, hS⟩ := exists_morrey_zero hd hM
  refine ⟨C0, hC0, fun k z r hr v g hv => ⟨?_, ?_⟩⟩
  · have hU0 := (volume_ball_pos_of_pos z hr).ne'
    have hUt := volume_ball_ne_top_of_pos z hr
    have h01 : ∀ l : List (Fin d), l.length ≤ k →
        IsW01p (ball z r) p (g l) (fun x i => g (i :: l) x) :=
      fun l hl => hv.isW01p hl
    obtain ⟨hw, φ, hφ, hlim⟩ := hv
    refine ⟨⟨hw.nil, fun l hl => (hw.isW1p (by omega)).memLp_top_of_morrey hd hM hr,
      fun l i hl => hw.weak l i (by omega)⟩, φ, hφ, ?_⟩
    set D : ℕ → List (Fin d) → Vec d → ℝ := fun n l x => listDerivative l (φ n) x - g l x
    set K : ℝ≥0∞ := ENNReal.ofReal (C0 * r) * (volume (ball z r))⁻¹ ^ (1 / p).toReal
    have hK : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (ENNReal.inv_ne_top.2 hU0))
    have hterm : ∀ n (l : List (Fin d)), l.length ≤ k →
        eLpNorm (D n l) ⊤ (volume.restrict (ball z r)) ≤
          K * w1pNorm (ball z r) p (D n l) (fun x i => D n (i :: l) x) := by
      intro n l hl
      have hT := (h01 l hl).test_sub (isBounded_ball z r) (isSpatialTest_listDerivative (hφ n) l)
      refine (hS z r hr _ _ hT).trans ?_
      rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn (lt_top_iff_ne_top.2 hUt),
        ← mul_assoc]
      exact mul_le_mul' le_rfl (hT.1.eLpNorm_euclideanNorm_le_w1pNorm hp1)
    have hb : ∀ n, wkpNorm (ball z r) ⊤ k (D n) ≤ K * (2 * wkpNorm (ball z r) p (k + 1) (D n)) := by
      intro n
      calc wkpNorm (ball z r) ⊤ k (D n)
          ≤ ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d, K *
              w1pNorm (ball z r) p (D n (List.ofFn w)) (fun x i => D n (i :: List.ofFn w) x) :=
            Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun w _ =>
              hterm n _ (by simpa [Nat.lt_succ_iff] using hj)
        _ = K * ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d,
              w1pNorm (ball z r) p (D n (List.ofFn w)) (fun x i => D n (i :: List.ofFn w) x) := by
            simp only [Finset.mul_sum]
        _ ≤ K * (2 * wkpNorm (ball z r) p (k + 1) (D n)) :=
            mul_le_mul' le_rfl (sum_w1pNorm_le_wkpNorm _ _ _ _)
    have h2 : Tendsto (fun n => K * (2 * wkpNorm (ball z r) p (k + 1) (D n))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul
        (ENNReal.Tendsto.const_mul hlim (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))) (Or.inr hK)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n => zero_le) hb
  · have hUt := volume_ball_ne_top_of_pos z hr
    have hw := hv.1
    have htop : ∀ w : Fin k → Fin d,
        PDE.eLpMeanNormOn (ball z r) ⊤ (g (List.ofFn w)) ≤
          ENNReal.ofReal (C0 * r) * PDE.eLpMeanNormOn (ball z r) p (kGradNorm (k + 1) g) := by
      intro w
      have hlen : (List.ofFn w).length = k := List.length_ofFn
      rw [eLpMeanNormOn_top_eq hUt]
      refine (hS z r hr _ _ (hv.isW01p hlen.le)).trans (mul_le_mul' le_rfl ?_)
      have hG := (hw.isW1p (l := List.ofFn w) (by omega)).2.1.aestronglyMeasurable
      refine eLpNorm_mono_real
        ((PDE.continuous_vecEuclideanNorm.comp_aestronglyMeasurable hG).smul_measure _)
        fun x => ?_
      rw [Real.norm_of_nonneg (show 0 ≤ euclideanNorm _ from Real.sqrt_nonneg _)]
      simpa only [hlen] using euclideanNorm_cons_le_kGradNorm g (List.ofFn w) x
    calc PDE.eLpMeanNormOn (ball z r) ⊤ (kGradNorm k g)
        ≤ PDE.eLpMeanNormOn (ball z r) ⊤
            (fun x => ∑ w : Fin k → Fin d, |g (List.ofFn w) x|) := by
          refine eLpNorm_mono_real ((aestronglyMeasurable_kGradNorm fun w =>
            (hw.memLp (List.ofFn w) (by simp)).aestronglyMeasurable).smul_measure _) fun x => ?_
          rw [Real.norm_of_nonneg (show 0 ≤ kGradNorm k g x from Real.sqrt_nonneg _)]
          exact kGradNorm_le_sum_abs k g x
      _ ≤ ∑ w : Fin k → Fin d, PDE.eLpMeanNormOn (ball z r) ⊤ (g (List.ofFn w)) :=
          appB_eLpMeanNormOn_sum_abs_le le_top _ fun w _ =>
            (hw.memLp (List.ofFn w) (by simp)).aestronglyMeasurable
      _ ≤ ∑ _w : Fin k → Fin d, ENNReal.ofReal (C0 * r) *
            PDE.eLpMeanNormOn (ball z r) p (kGradNorm (k + 1) g) :=
          Finset.sum_le_sum fun w _ => htop w
      _ = ENNReal.ofReal ((d : ℝ) ^ k * C0 * r) *
            PDE.eLpMeanNormOn (ball z r) p (kGradNorm (k + 1) g) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, ← mul_assoc]
          simp only [Fintype.card_fin]
          congr 1
          rw [mul_assoc ((d : ℝ) ^ k), ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ k),
            ENNReal.ofReal_pow (Nat.cast_nonneg d), ENNReal.ofReal_natCast, Nat.cast_pow]

/-! ### Lowering the exponent on a ball -/

/-- `W^{k,p}(U) ⊂ W^{k,q}(U)` for `q ≤ p` and `|U| < ∞`. -/
theorem IsWkp.mono_exponent {U : Set (Vec d)} (hUt : volume U ≠ ⊤) {p q : ℝ≥0∞} (hqp : q ≤ p)
    {k : ℕ} {v : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ} (hv : IsWkp U p k v g) :
    IsWkp U q k v g := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUt
  exact ⟨hv.nil, fun l hl => (hv.memLp l hl).mono_exponent hqp, hv.weak⟩

/-- `‖f‖_{L̲^q(U)} ≤ ‖f‖_{L̲^p(U)}` for `q ≤ p` and `0 < |U| < ∞`. -/
theorem eLpMeanNormOn_le_eLpMeanNormOn_of_le {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤)
    {p q : ℝ≥0∞} (hqp : q ≤ p) {E : Type*} [NormedAddCommGroup E] (f : Vec d → E) :
    PDE.eLpMeanNormOn U q f ≤ PDE.eLpMeanNormOn U p f := by
  have : IsProbabilityMeasure (PDE.normalizedVolumeOn U) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (pos_iff_ne_zero.2 hU0)
      (lt_top_iff_ne_top.2 hUt)
  exact eLpNorm_le_eLpNorm_of_exponent_le hqp

/-- `W^{k,p}_0(U) ⊂ W^{k,q}_0(U)` for `0 < q ≤ p < ∞` and `|U| < ∞`. -/
theorem IsW0kp.mono_exponent {U : Set (Vec d)} (hUt : volume U ≠ ⊤) {p q : ℝ≥0∞} (hq0 : 0 < q)
    (hqp : q ≤ p) (hpt : p ≠ ⊤) {k : ℕ} {v : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (hv : IsW0kp U p k v g) : IsW0kp U q k v g := by
  obtain ⟨hw, φ, hφ, hlim⟩ := hv
  refine ⟨hw.mono_exponent hUt hqp, φ, hφ, ?_⟩
  have hqt : q ≠ ⊤ := ne_top_of_le_ne_top hpt hqp
  have hq0' : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hqt
  have hs : 0 ≤ 1 / q.toReal - 1 / p.toReal :=
    sub_nonneg.2 (one_div_le_one_div_of_le hq0' (ENNReal.toReal_mono hpt hqp))
  set c : ℝ≥0∞ := volume U ^ (1 / q.toReal - 1 / p.toReal) with hc
  have hct : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hs hUt
  set D : ℕ → List (Fin d) → Vec d → ℝ := fun n l x => listDerivative l (φ n) x - g l x
  have hb : ∀ n, wkpNorm U q k (D n) ≤ c * wkpNorm U p k (D n) := fun n => by
    simp only [wkpNorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun w _ => ?_
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (μ := volume.restrict U)
      (f := D n (List.ofFn w)) hqp hq0
    rwa [Measure.restrict_apply_univ, mul_comm] at h
  have h2 : Tendsto (fun n => c * wkpNorm U p k (D n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hlim (Or.inr hct)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun n => zero_le) hb

/-- Outside the Morrey exponents, `d < (k + 1) p` with `1 ≤ p` leaves room for an exponent
`p' ∈ [1, d)` with `p' ≤ p` and `d < (k + 1) p'`: `p' = p` if `p < d`, `p' = d - 1/2` if `p = d`. -/
private theorem exists_lower_exponent (k : ℕ) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hkp : (d : ℝ≥0∞) < (k + 1 : ℕ) * p) (hM : ¬((d : ℝ≥0∞) < p ∨ (d = 1 ∧ p = 1))) :
    ∃ p' : ℝ, 1 ≤ p' ∧ p' < d ∧ ENNReal.ofReal p' ≤ p ∧ (d : ℝ) < (k + 1 : ℕ) * p' := by
  have hpd : p ≤ d := not_lt.1 fun h => hM (Or.inl h)
  have hpt : p ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top d) hpd
  have hp0 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp1
  have hp0d : p.toReal ≤ d := by simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top d) hpd
  have hkp' : (d : ℝ) < (k + 1 : ℕ) * p.toReal := by
    have := ENNReal.toReal_strict_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hpt) hkp
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at this
    exact_mod_cast this
  rcases hp0d.lt_or_eq with hlt | heq
  · exact ⟨p.toReal, hp0, hlt, by rw [ENNReal.ofReal_toReal hpt], hkp'⟩
  · have hd2 : (2 : ℝ) ≤ d := by
      have hd1 : 1 ≤ d := by exact_mod_cast (show (1 : ℝ) ≤ d by linarith)
      rcases Nat.lt_or_ge d 2 with h | h
      · exfalso
        have h1 : d = 1 := by omega
        refine hM (Or.inr ⟨h1, ?_⟩)
        rw [← ENNReal.ofReal_toReal hpt, heq, h1]
        simp
      · exact_mod_cast h
    rw [heq] at hkp'
    have hk : (1 : ℝ) ≤ k := by
      push_cast at hkp'
      have hk0 : (0 : ℝ) < k := by nlinarith
      exact_mod_cast (show 1 ≤ k by exact_mod_cast hk0)
    refine ⟨d - 1 / 2, by linarith, by linarith, ?_, ?_⟩
    · rw [← ENNReal.ofReal_toReal hpt, heq]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · push_cast
      nlinarith

/-- The exponent `p₁ = dp'/(d - p')` of one Sobolev step from `p' ∈ [1, d)` with
`d < (k + 1) p'`: `1 ≤ p₁` and `d < k p₁`. -/
private theorem sobolevConjugate_exponent_step (k : ℕ) {p' : ℝ} (hp1 : 1 ≤ p') (hpd : p' < d)
    (hkp : (d : ℝ) < (k + 1 : ℕ) * p') :
    1 ≤ ENNReal.ofReal (d * p' / (d - p')) ∧
      (d : ℝ≥0∞) < k * ENNReal.ofReal (d * p' / (d - p')) := by
  have hd0 : (0 : ℝ) < d := by linarith
  constructor
  · rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  · have h : (d : ℝ) < k * (d * p' / (d - p')) := by
      rw [mul_div_assoc', lt_div_iff₀ (by linarith)]
      push_cast at hkp
      nlinarith
    rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_natCast k,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (Nat.cast_nonneg d) h)).2 h

/-- One step of the induction for (B.8): from order `k + 1` at `p` to order `k` at an exponent
`q ≥ 1` with `d < k q`, subtracting a polynomial of degree `≤ k`. -/
private theorem exists_ball_step (hd : 0 < d) (k : ℕ) (hk : 1 ≤ k) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hkp : (d : ℝ≥0∞) < (k + 1 : ℕ) * p) :
    ∃ q : ℝ≥0∞, 1 ≤ q ∧ (d : ℝ≥0∞) < k * q ∧ ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ (v : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ), IsWkp (ball z r) p (k + 1) v g →
        ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ k ∧
          IsWkp (ball z r) q k (fun x => v x - eval x P)
            (fun l x => g l x - eval x (listPderiv l P)) ∧
          PDE.eLpMeanNormOn (ball z r) q
              (kGradNorm k fun l x => g l x - eval x (listPderiv l P)) ≤
            ENNReal.ofReal (C * r) * PDE.eLpMeanNormOn (ball z r) p (kGradNorm (k + 1) g) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hM : (d : ℝ≥0∞) < p ∨ (d = 1 ∧ p = 1)
  · obtain ⟨C, hC, hS⟩ := morrey_step hd hM
    refine ⟨⊤, le_top, ?_, (d : ℝ) ^ k * C, by positivity, fun z r hr v g hv => hS k z r hr v g hv⟩
    rw [ENNReal.mul_top (by exact_mod_cast (by omega : k ≠ 0))]
    exact ENNReal.natCast_lt_top d
  · obtain ⟨p', hp'1, hp'd, hp'p, hkp'⟩ := exists_lower_exponent k hp1 hkp hM
    obtain ⟨hq1, hkq⟩ := sobolevConjugate_exponent_step k hp'1 hp'd hkp'
    obtain ⟨C, hC, hS⟩ := appB_poincare_step p' hp'1 hp'd
    refine ⟨_, hq1, hkq, (d : ℝ) ^ k * C, by positivity, fun z r hr v g hv => ?_⟩
    have hBt := volume_ball_ne_top_of_pos z hr
    have hB0 := (volume_ball_pos_of_pos z hr).ne'
    obtain ⟨P, hP, hw, hn⟩ := hS k z r hr v g (hv.mono_exponent hBt hp'p)
    exact ⟨P, hP, hw,
      hn.trans (mul_le_mul' le_rfl (eLpMeanNormOn_le_eLpMeanNormOn_of_le hB0 hBt hp'p _))⟩

/-- One step of the induction for the zero-boundary case: from order `k + 1` at `p` to order `k`
at an exponent `q ≥ 1` with `d < k q`. -/
private theorem exists_ball_zero_step (hd : 0 < d) (k : ℕ) (hk : 1 ≤ k) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hkp : (d : ℝ≥0∞) < (k + 1 : ℕ) * p) :
    ∃ q : ℝ≥0∞, 1 ≤ q ∧ (d : ℝ≥0∞) < k * q ∧ ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ (v : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ), IsW0kp (ball z r) p (k + 1) v g →
        IsW0kp (ball z r) q k v g ∧
          PDE.eLpMeanNormOn (ball z r) q (kGradNorm k g) ≤
            ENNReal.ofReal (C * r) * PDE.eLpMeanNormOn (ball z r) p (kGradNorm (k + 1) g) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hM : (d : ℝ≥0∞) < p ∨ (d = 1 ∧ p = 1)
  · obtain ⟨C, hC, hS⟩ := morrey_zero_step hd hp1 hM
    refine ⟨⊤, le_top, ?_, (d : ℝ) ^ k * C, by positivity, fun z r hr v g hv => hS k z r hr v g hv⟩
    rw [ENNReal.mul_top (by exact_mod_cast (by omega : k ≠ 0))]
    exact ENNReal.natCast_lt_top d
  · obtain ⟨p', hp'1, hp'd, hp'p, hkp'⟩ := exists_lower_exponent k hp1 hkp hM
    obtain ⟨hq1, hkq⟩ := sobolevConjugate_exponent_step k hp'1 hp'd hkp'
    obtain ⟨C, hC, hS⟩ := appB_zero_step p' hp'1 hp'd
    have hpt : p ≠ ⊤ := by
      rintro rfl
      exact hM (Or.inl (ENNReal.natCast_lt_top d))
    refine ⟨_, hq1, hkq, (d : ℝ) ^ k * C, by positivity, fun z r hr v g hv => ?_⟩
    have hBt := volume_ball_ne_top_of_pos z hr
    have hB0 := (volume_ball_pos_of_pos z hr).ne'
    have hv' := hv.mono_exponent hBt (ENNReal.ofReal_pos.2 (by linarith)) hp'p hpt
    exact ⟨hv'.lift_exponent hp'1 hp'd hr, (hS k z r hr v g hv').trans
      (mul_le_mul' le_rfl (eLpMeanNormOn_le_eLpMeanNormOn_of_le hB0 hBt hp'p _))⟩

/-! ### (B.8) and the zero-boundary case for every `k` -/

/-- **(B.8) for every `k`**: for `p ∈ [1, ∞]` with `d < kp` there is `C(k, p, d)` with
`inf_{w ∈ P_{k-1}} ‖v - w‖_{L^∞(B_r(z))} ≤ C r^k ‖∇^k v‖_{L̲^p(B_r(z))}`. -/
theorem theorem_B_10_ball (hd : 0 < d) (k : ℕ) (hk : 1 ≤ k) (p : ℝ≥0∞) (hp1 : 1 ≤ p)
    (hp : (d : ℝ≥0∞) < k * p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ (v : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ), IsWkp (ball z r) p k v g →
        ⨅ P : {P : MvPolynomial (Fin d) ℝ // P.totalDegree ≤ k - 1},
          eLpNorm (fun x => v x - MvPolynomial.eval x P.1) ⊤ (volume.restrict (ball z r)) ≤
          ENNReal.ofReal (C * r ^ k) * PDE.eLpMeanNormOn (ball z r) p (kGradNorm k g) := by
  induction k, hk using Nat.le_induction generalizing p with
  | base =>
    obtain ⟨C, hC, hball, -⟩ := theorem_B_10_one hd p (by simpa using hp)
    refine ⟨C, hC, fun z r hr v g hv => ?_⟩
    obtain ⟨hnil, hw⟩ := isWkp_one_iff.1 hv
    have h1 := (hball z r hr v _).1 hw
    have e : kGradNorm 1 g = fun x => euclideanNorm (fun i => g [i] x) :=
      funext (kGradNorm_one g)
    simp only [pow_one, e]
    refine le_trans (le_iInf fun w => ?_) h1
    exact iInf_le_of_le ⟨MvPolynomial.C w, by simp⟩ (by simp)
  | succ k hk ih =>
    obtain ⟨q, hq1, hkq, C₁, hC₁, hstep⟩ := exists_ball_step hd k hk hp1 hp
    obtain ⟨C₂, hC₂, hS⟩ := ih q hq1 hkq
    refine ⟨C₂ * C₁, by positivity, fun z r hr v g hv => ?_⟩
    obtain ⟨P₀, hP₀, hw, hn⟩ := hstep z r hr v g hv
    have hI := hS z r hr _ _ hw
    calc ⨅ P : {P : MvPolynomial (Fin d) ℝ // P.totalDegree ≤ k + 1 - 1},
          eLpNorm (fun x => v x - MvPolynomial.eval x P.1) ⊤ (volume.restrict (ball z r))
        ≤ ⨅ Q : {Q : MvPolynomial (Fin d) ℝ // Q.totalDegree ≤ k - 1},
          eLpNorm (fun x => (v x - eval x P₀) - MvPolynomial.eval x Q.1) ⊤
            (volume.restrict (ball z r)) := by
          refine le_iInf fun Q => iInf_le_of_le ⟨P₀ + Q.1, ?_⟩ (le_of_eq ?_)
          · refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;> omega
          · congr 1
            funext x
            simp only [map_add]
            ring
      _ ≤ ENNReal.ofReal (C₂ * r ^ k) * (ENNReal.ofReal (C₁ * r) *
            PDE.eLpMeanNormOn (ball z r) p (kGradNorm (k + 1) g)) :=
          hI.trans (mul_le_mul' le_rfl hn)
      _ = ENNReal.ofReal (C₂ * C₁ * r ^ (k + 1)) *
            PDE.eLpMeanNormOn (ball z r) p (kGradNorm (k + 1) g) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring

/-- **The zero-boundary part of Theorem B.10 for every `k`**: for `p ∈ [1, ∞]` with `d < kp`,
`‖v‖_{L^∞(B_r(z))} ≤ C r^k ‖∇^k v‖_{L̲^p(B_r(z))}` for `v ∈ W^{k,p}_0(B_r(z))`. -/
theorem theorem_B_10_zero (hd : 0 < d) (k : ℕ) (hk : 1 ≤ k) (p : ℝ≥0∞) (hp1 : 1 ≤ p)
    (hp : (d : ℝ≥0∞) < k * p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (r : ℝ), 0 < r →
      ∀ (v : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ), IsW0kp (ball z r) p k v g →
        eLpNorm v ⊤ (volume.restrict (ball z r)) ≤
          ENNReal.ofReal (C * r ^ k) * PDE.eLpMeanNormOn (ball z r) p (kGradNorm k g) := by
  induction k, hk using Nat.le_induction generalizing p with
  | base =>
    obtain ⟨C, hC, hball, -⟩ := theorem_B_10_one hd p (by simpa using hp)
    refine ⟨C, hC, fun z r hr v g hv => ?_⟩
    have h01 := IsW0kp.isW01p (k := 0) hv (l := []) le_rfl
    rw [hv.1.nil] at h01
    have e : kGradNorm 1 g = fun x => euclideanNorm (fun i => g [i] x) :=
      funext (kGradNorm_one g)
    simp only [pow_one, e]
    exact (hball z r hr v _).2 h01
  | succ k hk ih =>
    obtain ⟨q, hq1, hkq, C₁, hC₁, hstep⟩ := exists_ball_zero_step hd k hk hp1 hp
    obtain ⟨C₂, hC₂, hS⟩ := ih q hq1 hkq
    refine ⟨C₂ * C₁, by positivity, fun z r hr v g hv => ?_⟩
    obtain ⟨hw, hn⟩ := hstep z r hr v g hv
    calc eLpNorm v ⊤ (volume.restrict (ball z r))
        ≤ ENNReal.ofReal (C₂ * r ^ k) * (ENNReal.ofReal (C₁ * r) *
            PDE.eLpMeanNormOn (ball z r) p (kGradNorm (k + 1) g)) :=
          (hS z r hr v g hw).trans (mul_le_mul' le_rfl hn)
      _ = ENNReal.ofReal (C₂ * C₁ * r ^ (k + 1)) *
            PDE.eLpMeanNormOn (ball z r) p (kGradNorm (k + 1) g) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring

/-! ### (B.9) on `ℝ^d` -/

/-- `Σ_{|l| ≤ k} ‖g l‖_{L̲^p(U)}`: the norm (B.1) with volume-normalized norms. -/
def wkpMeanNorm (U : Set (Vec d)) (p : ℝ≥0∞) (k : ℕ) (g : List (Fin d) → Vec d → ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d, PDE.eLpMeanNormOn U p (g (List.ofFn w))

/-- `wkpMeanNorm U p k g` is monotone in the order `k`. -/
theorem wkpMeanNorm_mono_order (U : Set (Vec d)) (p : ℝ≥0∞) (g : List (Fin d) → Vec d → ℝ)
    {k k' : ℕ} (hk : k ≤ k') : wkpMeanNorm U p k g ≤ wkpMeanNorm U p k' g :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))

/-- `wkpMeanNorm U q k g ≤ wkpMeanNorm U p k g` for `q ≤ p` and `0 < |U| < ∞`. -/
theorem wkpMeanNorm_mono_exponent {U : Set (Vec d)} (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤)
    {p q : ℝ≥0∞} (hqp : q ≤ p) (k : ℕ) (g : List (Fin d) → Vec d → ℝ) :
    wkpMeanNorm U q k g ≤ wkpMeanNorm U p k g :=
  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    eLpMeanNormOn_le_eLpMeanNormOn_of_le hU0 hUt hqp _

/-- `wkpMeanNorm U p 1 g = ‖g []‖_{L̲^p(U)} + Σ_i ‖g [i]‖_{L̲^p(U)}`. -/
theorem wkpMeanNorm_one (U : Set (Vec d)) (p : ℝ≥0∞) (g : List (Fin d) → Vec d → ℝ) :
    wkpMeanNorm U p 1 g =
      PDE.eLpMeanNormOn U p (g []) + ∑ i : Fin d, PDE.eLpMeanNormOn U p (g [i]) := by
  rw [wkpMeanNorm, Finset.sum_range_succ, Finset.sum_range_one]
  congr 1
  · simp
  · exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ fun w => by
      simp [List.ofFn_succ]

/-- `Σ_{|l| ≤ k} (a l + Σ_i a (i :: l)) ≤ 2 Σ_{|l| ≤ k+1} a l`. -/
private theorem sum_add_sum_cons_le (k : ℕ) (a : List (Fin d) → ℝ≥0∞) :
    ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d,
        (a (List.ofFn w) + ∑ i : Fin d, a (i :: List.ofFn w)) ≤
      2 * ∑ j ∈ Finset.range (k + 1 + 1), ∑ w : Fin j → Fin d, a (List.ofFn w) := by
  have h1 : ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d, a (List.ofFn w) ≤
      ∑ j ∈ Finset.range (k + 1 + 1), ∑ w : Fin j → Fin d, a (List.ofFn w) :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.le_succ _))
  have h2 : ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d, ∑ i : Fin d, a (i :: List.ofFn w) ≤
      ∑ j ∈ Finset.range (k + 1 + 1), ∑ w : Fin j → Fin d, a (List.ofFn w) := by
    simp_rw [appB_sum_sum_cons_ofFn a]
    rw [Finset.sum_range_succ' _ (k + 1)]
    exact le_self_add
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_add_distrib, Finset.sum_add_distrib, two_mul]
  exact add_le_add h1 h2

/-- `‖|G|‖_{L̲^q(U)} ≤ Σ_i ‖G_i‖_{L̲^q(U)}`, `q ≥ 1`. -/
theorem eLpMeanNormOn_euclideanNorm_le_sum {U : Set (Vec d)} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {G : Vec d → Vec d} (hG : AEStronglyMeasurable G (volume.restrict U)) :
    PDE.eLpMeanNormOn U q (fun x => euclideanNorm (G x)) ≤
      ∑ i : Fin d, PDE.eLpMeanNormOn U q (fun x => G x i) := by
  refine le_trans ?_ (appB_eLpMeanNormOn_sum_abs_le hq Finset.univ fun i _ =>
    (continuous_apply i).comp_aestronglyMeasurable hG)
  refine eLpNorm_mono_real
    ((PDE.continuous_vecEuclideanNorm.comp_aestronglyMeasurable hG).smul_measure _) fun x => ?_
  rw [Real.norm_of_nonneg (show 0 ≤ euclideanNorm (G x) from Real.sqrt_nonneg _)]
  exact PDE.vecEuclideanNorm_le_sum_abs (G x)

/-- A constant has normalized `L^q` norm at most its absolute value. -/
private theorem eLpMeanNormOn_const_le {U : Set (Vec d)} (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤)
    (q : ℝ≥0∞) (a : ℝ) : PDE.eLpMeanNormOn U q (fun _ => a) ≤ ‖a‖ₑ := by
  refine (eLpMeanNormOn_le_eLpMeanNormOn_of_le hU0 hUt le_top _).trans ?_
  rw [PDE.eLpMeanNormOn, eLpNorm_exponent_top aestronglyMeasurable_const]
  exact eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ fun _ => le_rfl)

/-- For a Morrey exponent and `k ≥ 1`, `‖v‖_{L^∞(B)} ≤ C Σ_{|l| ≤ k} ‖∂^l v‖_{L̲^p(B)}` on the balls
`B = B_{√d}(z)`: `‖v - (v)_B‖_{L^∞(B)} ≤ C √d ‖∇v‖_{L̲^p(B)}` and `|(v)_B| ≤ ‖v‖_{L̲^p(B)}`. -/
private theorem exists_morrey_local (hd : 0 < d) {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (hM : (d : ℝ≥0∞) < p ∨ (d = 1 ∧ p = 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 1 ≤ k → ∀ (z : Vec d) (v : Vec d → ℝ)
      (g : List (Fin d) → Vec d → ℝ), IsWkp (ball z (Real.sqrt d)) p k v g →
        eLpNorm v ⊤ (volume.restrict (ball z (Real.sqrt d))) ≤
          ENNReal.ofReal C * wkpMeanNorm (ball z (Real.sqrt d)) p k g := by
  obtain ⟨CA, hCA, hA⟩ := exists_morrey_average hd hM
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  refine ⟨CA * Real.sqrt d + 1, by positivity, fun k hk z v g hv => ?_⟩
  have hB0 := (volume_ball_pos_of_pos z hs).ne'
  have hBt := volume_ball_ne_top_of_pos z hs
  have : IsFiniteMeasure (volume.restrict (ball z (Real.sqrt d))) := isFiniteMeasure_restrict.2 hBt
  have hv1 : IsW1p (ball z (Real.sqrt d)) p v (fun x i => g [i] x) := by
    have h := hv.isW1p (l := []) (by simp only [List.length_nil]; omega)
    rwa [hv.nil] at h
  set a := PDE.integralAverage (ball z (Real.sqrt d)) v with ha
  have hgrad := eLpMeanNormOn_euclideanNorm_le_sum hp1 hv1.2.1.aestronglyMeasurable
  have havg : ‖a‖ₑ ≤ PDE.eLpMeanNormOn (ball z (Real.sqrt d)) p (g []) := by
    rw [Real.enorm_eq_ofReal_abs, hv.nil]
    exact (ENNReal.ofReal_le_ofReal (abs_integralAverage_le hB0 hBt hp1 hv1.1)).trans
      ENNReal.ofReal_toReal_le
  have hconst : eLpNorm (fun _ => a) ⊤ (volume.restrict (ball z (Real.sqrt d))) ≤ ‖a‖ₑ := by
    rw [eLpNorm_exponent_top aestronglyMeasurable_const]
    exact eLpNormEssSup_le_of_ae_enorm_bound (ae_of_all _ fun _ => le_rfl)
  set X := ∑ i : Fin d, PDE.eLpMeanNormOn (ball z (Real.sqrt d)) p (g [i])
  set Y := PDE.eLpMeanNormOn (ball z (Real.sqrt d)) p (g [])
  calc eLpNorm v ⊤ (volume.restrict (ball z (Real.sqrt d)))
      = eLpNorm ((fun x => v x - a) + fun _ => a) ⊤ (volume.restrict (ball z (Real.sqrt d))) := by
        congr 1
        funext x
        simp
    _ ≤ eLpNorm (fun x => v x - a) ⊤ (volume.restrict (ball z (Real.sqrt d))) +
          eLpNorm (fun _ => a) ⊤ (volume.restrict (ball z (Real.sqrt d))) := eLpNorm_add_le le_top
    _ ≤ ENNReal.ofReal (CA * Real.sqrt d) * X + Y :=
        add_le_add ((hA z _ hs v _ hv1).trans (mul_le_mul' le_rfl hgrad)) (hconst.trans havg)
    _ ≤ (ENNReal.ofReal (CA * Real.sqrt d) + 1) * (Y + X) := by
        rw [add_mul, one_mul]
        exact add_le_add (mul_le_mul' le_rfl le_add_self) le_self_add
    _ = ENNReal.ofReal (CA * Real.sqrt d + 1) * wkpMeanNorm (ball z (Real.sqrt d)) p 1 g := by
        rw [wkpMeanNorm_one, ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal (CA * Real.sqrt d + 1) * wkpMeanNorm (ball z (Real.sqrt d)) p k g :=
        mul_le_mul' le_rfl (wkpMeanNorm_mono_order _ _ _ hk)

/-- One step on `B = B_{√d}(z)`: `W^{k+1,p}(B) ⊂ W^{k,p₁}(B)`, `p₁ = dp/(d - p)`, with
`Σ_{|l| ≤ k} ‖∂^l v‖_{L̲^{p₁}(B)} ≤ C Σ_{|l| ≤ k+1} ‖∂^l v‖_{L̲^p(B)}` (Sobolev–Poincaré with the
average, `exists_mean_poincare_one`, and `|(f)_B| ≤ ‖f‖_{L̲^p(B)}`). -/
private theorem lift_exponent_local (p : ℝ) (hp : 1 ≤ p) (hpd : p < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (z : Vec d) (v : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ),
      IsWkp (ball z (Real.sqrt d)) (ENNReal.ofReal p) (k + 1) v g →
        IsWkp (ball z (Real.sqrt d)) (ENNReal.ofReal (d * p / (d - p))) k v g ∧
          wkpMeanNorm (ball z (Real.sqrt d)) (ENNReal.ofReal (d * p / (d - p))) k g ≤
            ENNReal.ofReal C * wkpMeanNorm (ball z (Real.sqrt d)) (ENNReal.ofReal p) (k + 1) g := by
  obtain ⟨CA, hCA, hA⟩ := exists_mean_poincare_one p hp hpd
  have hd0 : (0 : ℝ) < d := by linarith
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  refine ⟨2 * (CA * Real.sqrt d + 1), by positivity, fun k z v g hv => ?_⟩
  have hB0 := (volume_ball_pos_of_pos z hs).ne'
  have hBt := volume_ball_ne_top_of_pos z hs
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hq1 : 1 ≤ ENNReal.ofReal (d * p / (d - p)) := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  set B := ball z (Real.sqrt d) with hB
  set q := ENNReal.ofReal (d * p / (d - p)) with hq
  have hterm : ∀ l : List (Fin d), l.length ≤ k →
      PDE.eLpMeanNormOn B q (g l) ≤ ENNReal.ofReal (CA * Real.sqrt d + 1) *
        (PDE.eLpMeanNormOn B (ENNReal.ofReal p) (g l) +
          ∑ i : Fin d, PDE.eLpMeanNormOn B (ENNReal.ofReal p) (g (i :: l))) := by
    intro l hl
    have hw := hv.isW1p (l := l) (by omega)
    set a := PDE.integralAverage B (g l) with ha
    have h1 := hA z _ hs _ _ hw
    have h2 := eLpMeanNormOn_euclideanNorm_le_sum hp1 hw.2.1.aestronglyMeasurable
    have h3 : PDE.eLpMeanNormOn B q (fun _ => a) ≤
        PDE.eLpMeanNormOn B (ENNReal.ofReal p) (g l) := by
      refine (eLpMeanNormOn_const_le hB0 hBt q a).trans ?_
      rw [Real.enorm_eq_ofReal_abs]
      exact (ENNReal.ofReal_le_ofReal (abs_integralAverage_le hB0 hBt hp1 hw.1)).trans
        ENNReal.ofReal_toReal_le
    have hsplit : PDE.eLpMeanNormOn B q (g l) ≤
        PDE.eLpMeanNormOn B q (fun x => g l x - a) + PDE.eLpMeanNormOn B q (fun _ => a) := by
      calc PDE.eLpMeanNormOn B q (g l)
          = PDE.eLpMeanNormOn B q ((fun x => g l x - a) + fun _ => a) := by
            congr 1
            funext x
            simp
        _ ≤ _ := eLpNorm_add_le hq1
    calc PDE.eLpMeanNormOn B q (g l)
        ≤ ENNReal.ofReal (CA * Real.sqrt d) *
            ∑ i : Fin d, PDE.eLpMeanNormOn B (ENNReal.ofReal p) (g (i :: l)) +
          PDE.eLpMeanNormOn B (ENNReal.ofReal p) (g l) :=
          hsplit.trans (add_le_add (h1.trans (mul_le_mul' le_rfl h2)) h3)
      _ ≤ (ENNReal.ofReal (CA * Real.sqrt d) + 1) *
            (PDE.eLpMeanNormOn B (ENNReal.ofReal p) (g l) +
              ∑ i : Fin d, PDE.eLpMeanNormOn B (ENNReal.ofReal p) (g (i :: l))) := by
          rw [add_mul, one_mul]
          exact add_le_add (mul_le_mul' le_rfl le_add_self) le_self_add
      _ = _ := by rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one]
  refine ⟨⟨hv.nil, fun l hl => (hv.isW1p (by omega)).memLp_sobolevConjugate hp hpd hs,
    fun l i hl => hv.weak l i (by omega)⟩, ?_⟩
  calc wkpMeanNorm B q k g
      ≤ ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d,
          ENNReal.ofReal (CA * Real.sqrt d + 1) *
            (PDE.eLpMeanNormOn B (ENNReal.ofReal p) (g (List.ofFn w)) +
              ∑ i : Fin d, PDE.eLpMeanNormOn B (ENNReal.ofReal p) (g (i :: List.ofFn w))) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun w _ =>
          hterm _ (by simpa [Nat.lt_succ_iff] using hj)
    _ = ENNReal.ofReal (CA * Real.sqrt d + 1) * ∑ j ∈ Finset.range (k + 1), ∑ w : Fin j → Fin d,
          (PDE.eLpMeanNormOn B (ENNReal.ofReal p) (g (List.ofFn w)) +
            ∑ i : Fin d, PDE.eLpMeanNormOn B (ENNReal.ofReal p) (g (i :: List.ofFn w))) := by
        simp only [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (CA * Real.sqrt d + 1) *
          (2 * wkpMeanNorm B (ENNReal.ofReal p) (k + 1) g) :=
        mul_le_mul' le_rfl (sum_add_sum_cons_le k fun l => PDE.eLpMeanNormOn B _ (g l))
    _ = ENNReal.ofReal (2 * (CA * Real.sqrt d + 1)) *
          wkpMeanNorm B (ENNReal.ofReal p) (k + 1) g := by
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ← mul_assoc,
          mul_comm (2 : ℝ≥0∞)]

/-- The inhomogeneous bound on the balls `B = B_{√d}(z)`: for `p ∈ [1, ∞]` with `d < kp`,
`‖v‖_{L^∞(B)} ≤ C Σ_{|l| ≤ k} ‖∂^l v‖_{L̲^p(B)}`, by induction on `k`. -/
theorem exists_eLpNorm_top_le_wkpMeanNorm_ball (hd : 0 < d) (k : ℕ) (hk : 1 ≤ k) (p : ℝ≥0∞)
    (hp1 : 1 ≤ p) (hp : (d : ℝ≥0∞) < k * p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (v : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ),
      IsWkp (ball z (Real.sqrt d)) p k v g →
        eLpNorm v ⊤ (volume.restrict (ball z (Real.sqrt d))) ≤
          ENNReal.ofReal C * wkpMeanNorm (ball z (Real.sqrt d)) p k g := by
  induction k, hk using Nat.le_induction generalizing p with
  | base =>
    obtain ⟨C, hC, hS⟩ := exists_morrey_local hd hp1 (Or.inl (by simpa using hp))
    exact ⟨C, hC, fun z v g hv => hS 1 le_rfl z v g hv⟩
  | succ k hk ih =>
    by_cases hM : (d : ℝ≥0∞) < p ∨ (d = 1 ∧ p = 1)
    · obtain ⟨C, hC, hS⟩ := exists_morrey_local hd hp1 hM
      exact ⟨C, hC, fun z v g hv => hS (k + 1) (by omega) z v g hv⟩
    · obtain ⟨p', hp'1, hp'd, hp'p, hkp'⟩ := exists_lower_exponent k hp1 hp hM
      obtain ⟨hq1, hkq⟩ := sobolevConjugate_exponent_step k hp'1 hp'd hkp'
      obtain ⟨C₁, hC₁, hL⟩ := lift_exponent_local p' hp'1 hp'd
      obtain ⟨C₂, hC₂, hS⟩ := ih _ hq1 hkq
      have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
      refine ⟨C₂ * C₁, by positivity, fun z v g hv => ?_⟩
      have hBt := volume_ball_ne_top_of_pos z hs
      have hB0 := (volume_ball_pos_of_pos z hs).ne'
      obtain ⟨hv1, hn⟩ := hL k z v g (hv.mono_exponent hBt hp'p)
      calc eLpNorm v ⊤ (volume.restrict (ball z (Real.sqrt d)))
          ≤ ENNReal.ofReal C₂ * (ENNReal.ofReal C₁ *
              wkpMeanNorm (ball z (Real.sqrt d)) p (k + 1) g) :=
            (hS z v g hv1).trans (mul_le_mul' le_rfl (hn.trans (mul_le_mul' le_rfl
              (wkpMeanNorm_mono_exponent hB0 hBt hp'p _ _))))
        _ = ENNReal.ofReal (C₂ * C₁) * wkpMeanNorm (ball z (Real.sqrt d)) p (k + 1) g := by
            rw [ENNReal.ofReal_mul hC₂.le, mul_assoc]

/-- **(B.9) for every `k`**: for `p ∈ [1, ∞]` with `d < kp`,
`‖v‖_{L^∞(ℝ^d)} ≤ C ‖v‖_{W^{k,p}(ℝ^d)}`; the balls `B_{√d}(z)`, `z ∈ ℤ^d`, cover `ℝ^d` and have
volume at least `1`. -/
theorem eLpNorm_top_le_wkpNorm_univ (hd : 0 < d) (k : ℕ) (hk : 1 ≤ k) (p : ℝ≥0∞) (hp1 : 1 ≤ p)
    (hp : (d : ℝ≥0∞) < k * p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ),
      IsWkp Set.univ p k v g → eLpNorm v ⊤ volume ≤ ENNReal.ofReal C * wkpNorm Set.univ p k g := by
  obtain ⟨C, hC, hS⟩ := exists_eLpNorm_top_le_wkpMeanNorm_ball hd k hk p hp1 hp
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  refine ⟨C, hC, fun v g hv => ?_⟩
  have hvm : AEStronglyMeasurable v volume := by
    have h := (hv.memLp [] (by simp)).aestronglyMeasurable
    rwa [Measure.restrict_univ, hv.nil] at h
  have hball : ∀ z : LatticeIndex d,
      ∀ᵐ x ∂(volume.restrict (ball (latticeShift z) (Real.sqrt d))),
        ‖v x‖ₑ ≤ ENNReal.ofReal C * wkpNorm Set.univ p k g := by
    intro z
    have hB1 := one_le_volume_ball_sqrt hd (latticeShift z)
    have hBt := volume_ball_ne_top_of_pos (latticeShift z) hs
    have hvB : IsWkp (ball (latticeShift z) (Real.sqrt d)) p k v g :=
      ⟨hv.nil, fun l hl => (hv.memLp l hl).mono_measure
        (Measure.restrict_mono (Set.subset_univ _) le_rfl),
        fun l i hl => ((hv.isW1p hl).2.2.mono (Set.subset_univ _)) i⟩
    have hle : wkpMeanNorm (ball (latticeShift z) (Real.sqrt d)) p k g ≤
        wkpNorm Set.univ p k g :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
        rw [Measure.restrict_univ]
        exact eLpMeanNormOn_le_eLpNorm hB1 hBt p _
    have h := (hS _ v g hvB).trans (mul_le_mul' le_rfl hle)
    rw [eLpNorm_exponent_top hvm.restrict] at h
    filter_upwards [enorm_ae_le_eLpNormEssSup v
      (volume.restrict (ball (latticeShift z) (Real.sqrt d)))] with x hx
    exact hx.trans h
  have hall : ∀ᵐ x ∂volume, ∀ z : LatticeIndex d,
      x ∈ ball (latticeShift z) (Real.sqrt d) →
        ‖v x‖ₑ ≤ ENNReal.ofReal C * wkpNorm Set.univ p k g :=
    ae_all_iff.2 fun z =>
      (ae_restrict_iff' (isOpenBoundedConvexDomain_ball_of_pos _ hs).1.measurableSet).1 (hball z)
  have hvb : ∀ᵐ x ∂volume, ‖v x‖ₑ ≤ ENNReal.ofReal C * wkpNorm Set.univ p k g := by
    filter_upwards [hall] with x hx
    obtain ⟨z, hz⟩ := exists_mem_ball_latticeShift hd x
    exact hx z hz
  rw [eLpNorm_exponent_top hvm]
  exact eLpNormEssSup_le_of_ae_enorm_bound hvb

/-- **Theorem B.10** (Morrey's inequality), every `k ≥ 1`, `p ∈ (d/k, ∞]`: (B.8) on balls
`B_r(z)`, its zero-boundary form, and (B.9).

Filled gap (AKM 28266, cited from [96]): induction on `k` from `theorem_B_10_one`. For a Morrey
exponent (`d < p`, or `d = p = 1`, where Morrey's inequality is the fundamental theorem of calculus
on a line) the derivatives of order `k - 1`, corrected by the polynomial whose derivatives of
order `k - 1` are their averages, are bounded in `L^∞`; otherwise the exponent is lowered to
`p' ∈ [1, d)` with `d < kp'` and Theorem B.9's step `p' ↦ dp'/(d - p')` is applied. (B.9) on `ℝ^d`
comes from the inhomogeneous bound on the balls `B_{√d}(z)`, `z ∈ ℤ^d`, by the same induction. -/
theorem theorem_B_10 (hd : 0 < d) (k : ℕ) (hk : 1 ≤ k) (p : ℝ≥0∞) (hp1 : 1 ≤ p)
    (hp : (d : ℝ≥0∞) < k * p) :
    ∃ C : ℝ, 0 < C ∧
      (∀ (z : Vec d) (r : ℝ), 0 < r → ∀ (v : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ),
        (IsWkp (ball z r) p k v g →
          ⨅ P : {P : MvPolynomial (Fin d) ℝ // P.totalDegree ≤ k - 1},
            eLpNorm (fun x => v x - MvPolynomial.eval x P.1) ⊤ (volume.restrict (ball z r)) ≤
            ENNReal.ofReal (C * r ^ k) * PDE.eLpMeanNormOn (ball z r) p (kGradNorm k g)) ∧
        (IsW0kp (ball z r) p k v g →
          eLpNorm v ⊤ (volume.restrict (ball z r)) ≤
            ENNReal.ofReal (C * r ^ k) * PDE.eLpMeanNormOn (ball z r) p (kGradNorm k g))) ∧
      ∀ (v : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ), IsWkp Set.univ p k v g →
        eLpNorm v ⊤ volume ≤ ENNReal.ofReal C * wkpNorm Set.univ p k g := by
  obtain ⟨C₁, hC₁, h₁⟩ := theorem_B_10_ball hd k hk p hp1 hp
  obtain ⟨C₂, hC₂, h₂⟩ := theorem_B_10_zero hd k hk p hp1 hp
  obtain ⟨C₃, hC₃, h₃⟩ := eLpNorm_top_le_wkpNorm_univ hd k hk p hp1 hp
  refine ⟨max C₁ (max C₂ C₃), lt_max_of_lt_left hC₁,
    fun z r hr v g => ⟨fun hv => ?_, fun hv => ?_⟩, fun v g hv => ?_⟩
  · refine (h₁ z r hr v g hv).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr.le k)
  · refine (h₂ z r hr v g hv).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) (pow_nonneg hr.le k)
  · exact (h₃ v g hv).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      (le_max_of_le_right (le_max_right _ _))) le_rfl)

end QSH
