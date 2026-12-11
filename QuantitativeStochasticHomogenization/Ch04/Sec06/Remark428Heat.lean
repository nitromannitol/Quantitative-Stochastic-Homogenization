import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectorHeatCalculus
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatGradientWindow
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatVarianceDerivative
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianL2

/-!
# Remark 4.28, (4.169): the heat-flow identity on a time window

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Remark 4.28, AKM.txt 12104–12116: the proof of (4.169) starts from the identity

  `(φ ∗ Φ_r)(0) − (φ ∗ f_r)(0) = −∫_0^∞ ∫∫ (∇f_r − ∇Φ_r)(y) Φ(t, x − y) ∇φ(x) dx dy dt`,

"as in the proof of Proposition 4.27" (the heat-flow identity of (4.148), AKM.txt 11662–11690).
This file proves its piece on a window `t ∈ [t₁, t₂]`, `0 < t₁`, for a potential `φ` with the
heat calculus of a corrector (`HeatCalculusData φ G`, `G = ∇φ`) and a function `g` in `L¹` with
weak gradient `Dg` in `L¹` (in Remark 4.28, `g = f_r(x − ·) − Φ_{x,r}`):

  `∫ g (φ ∗ Φ(t₁) − φ ∗ Φ(t₂)) = ∫_{t₁}^{t₂} ∫ Dg · (Φ(t) ∗ ∇φ) dt`
  (`integral_mul_heatSmooth_sub_eq`).

Deterministic, every dimension `d`. Filled gap (E-4.28-f): the print takes the identity for
granted; it is justified here in three steps.

* Time derivative: `Φ(t₂, w) − Φ(t₁, w) = ∫_{t₁}^{t₂} ∂_tΦ(t, w) dt` with `∂_tΦ = ΔΦ`, Fubini in
  `(y, t)`, and one weak integration by parts of `φ` against the Gaussian test `∂_jΦ(t, z − ·)`:
  `(φ ∗ Φ(t₂))(z) − (φ ∗ Φ(t₁))(z) = ∫_{t₁}^{t₂} ∑_j (∂_jΦ(t) ∗ ∂_jφ)(z) dt`
  (`heatSmooth_sub_eq_integral`).
* For each `t`: Fubini in `(z, y)` and one weak integration by parts of `g` against the Gaussian
  test `Φ(t, · − y)`: `∫ g (∂_jΦ(t) ∗ ∂_jφ) = −∫ ∂_jg (Φ(t) ∗ ∂_jφ)`
  (`integral_mul_heatGradConv_eq`).
* Fubini in `(z, t)`.

The integrability hypotheses are those of the two Fubini steps: `|g| (Φ(2t₂) ∗ |∂_jφ|)` and
`|∂_jg| (Φ(2t₂) ∗ |∂_jφ|)` integrable. On `[t₁, t₂]` every kernel `Φ(t)`, `∂_jΦ(t)`, `∂_tΦ(t)` is
dominated by a constant times `Φ(2t₂)` (`euclideanHeatKernel_le_window`, `abs_heatGrad_le_window`,
`abs_kernelTimeDeriv_le_window`).
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

namespace Remark428

variable {d : ℕ}

/-! ## Kernels on a time window -/

/-- `Φ(t, w) ≤ (2t₂/t₁)^{d/2} Φ(2t₂, w)` for `t ∈ [t₁, t₂]`. -/
theorem euclideanHeatKernel_le_window {t₁ t₂ t : ℝ} (ht₁ : 0 < t₁) (ht : t ∈ Icc t₁ t₂)
    (w : Vec d) :
    euclideanHeatKernel t w ≤
      (2 * t₂ / t₁) ^ ((d : ℝ) / 2) * euclideanHeatKernel (2 * t₂) w := by
  have ht0 : 0 < t := ht₁.trans_le ht.1
  have ht₂ : 0 < t₂ := ht0.trans_le ht.2
  have h := euclideanHeatKernel_le_mul (d := d) ht0 (by linarith [ht.2] : t ≤ 2 * t₂) w
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (euclideanHeatKernel_nonneg (by linarith) _))
  exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (by linarith) ht₁ ht.1)
    (by positivity)

theorem measurable_kernelTimeDeriv :
    Measurable (fun p : ℝ × Vec d => kernelTimeDeriv p.1 p.2) := by
  have h : Measurable fun p : ℝ × Vec d => ∑ j, heatFactor p.1 (p.2 j) :=
    Finset.measurable_sum _ fun j _ => by unfold heatFactor; fun_prop
  exact h.mul measurable_euclideanHeatKernel_uncurry

/-- **The heat equation in time**: `Φ(t₂, w) − Φ(t₁, w) = ∫_{t₁}^{t₂} ∂_tΦ(t, w) dt`. -/
theorem euclideanHeatKernel_sub_eq_integral {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h : t₁ ≤ t₂)
    (w : Vec d) :
    euclideanHeatKernel t₂ w - euclideanHeatKernel t₁ w =
      ∫ t in Ioc t₁ t₂, kernelTimeDeriv t w := by
  rw [← intervalIntegral.integral_of_le h]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun τ => euclideanHeatKernel τ w)
    (fun t ht => ?_) ?_).symm
  · rw [uIcc_of_le h] at ht
    exact hasDerivAt_euclideanHeatKernel_time (ht₁.trans_le ht.1) w
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h]
    have hm : Measurable fun t => kernelTimeDeriv t w := by
      have h2 := (measurable_kernelTimeDeriv (d := d)).comp (measurable_prodMk_right (y := w))
      exact h2
    refine (integrable_const ((d : ℝ) * windowHessianConst d t₁ t₂ *
      euclideanHeatKernel (2 * t₂) w)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs]
    exact abs_kernelTimeDeriv_le_window ht₁ ⟨ht.1.le, ht.2⟩ w

/-- `∂_l(K(z − ·))(y) = −(∂_l K)(z − y)` (as `coordinateDerivative_comp_sub_left` of
Ch09/Sec01/Lemma98Kernel, not imported here). -/
private theorem coordinateDerivative_comp_sub_left {K : Vec d → ℝ} (hK : Differentiable ℝ K)
    (z : Vec d) (l : Fin d) (y : Vec d) :
    coordinateDerivative l (fun y => K (z - y)) y = -coordinateDerivative l K (z - y) := by
  have h : HasFDerivAt (fun y => K (z - y))
      ((fderiv ℝ K (z - y)).comp (-ContinuousLinearMap.id ℝ (Vec d))) y :=
    (hK (z - y)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_sub z)
  unfold coordinateDerivative
  rw [h.fderiv]
  simp

/-- `∂_l(K(· − y))(z) = (∂_l K)(z − y)`. -/
theorem coordinateDerivative_comp_sub_right {K : Vec d → ℝ} (hK : Differentiable ℝ K)
    (y : Vec d) (l : Fin d) (z : Vec d) :
    coordinateDerivative l (fun z => K (z - y)) z = coordinateDerivative l K (z - y) := by
  have h : HasFDerivAt (fun z => K (z - y)) (fderiv ℝ K (z - y)) z :=
    (hasFDerivAt_comp_sub y).mpr ((hK (z - y)).hasFDerivAt)
  unfold coordinateDerivative
  rw [h.fderiv]

/-! ## The time derivative of `φ ∗ Φ(t)` -/

variable {φ : Vec d → ℝ} {G : Vec d → Vec d}

/-- **One integration by parts of the potential**:
`∫ ∂_j∂_jΦ(t, z − y) φ(y) dy = ∫ ∂_jΦ(t, z − y) ∂_jφ(y) dy`, the weak derivative of `φ` tested
against the Gaussian test `∂_jΦ(t, z − ·)`. -/
theorem integral_coordLaplacian_mul_eq (H : HeatCalculusData φ G) {t : ℝ} (ht : 0 < t)
    (j : Fin d) (z : Vec d) :
    ∫ y, coordinateDerivative j (coordinateDerivative j (euclideanHeatKernel t)) (z - y) * φ y =
      heatGradConv t j (fun y => G y j) z := by
  set Kj := coordinateDerivative j (euclideanHeatKernel (d := d) t) with hKj
  have hKs : ContDiff ℝ ∞ Kj := contDiff_coordinateDerivative (contDiff_euclideanHeatKernel t) j
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (fun y => Kj (z - y)) :=
    hKs.comp (contDiff_const.sub contDiff_id)
  have hψd : ∀ l y, coordinateDerivative l (fun y => Kj (z - y)) y =
      -coordinateDerivative l Kj (z - y) := fun l y =>
    coordinateDerivative_comp_sub_left (hKs.differentiable (by simp)) z l y
  have h2t : (0 : ℝ) < 2 * t := by positivity
  have hψb : ∀ y, |Kj (z - y)| ≤ ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt t)) *
      euclideanHeatKernel (2 * t) (z - y) := fun y => abs_heatGrad_le ht j (z - y)
  have hψg : ∀ y, euclideanNorm (gradient (fun y => Kj (z - y)) y) ≤
      (Real.sqrt d * windowHessianConst d t t) * euclideanHeatKernel (2 * t) (z - y) := by
    intro y
    rw [mul_assoc]
    refine euclideanNorm_le_sqrt_mul_of_abs_le fun l => ?_
    show |coordinateDerivative l (fun y => Kj (z - y)) y| ≤ _
    rw [hψd, abs_neg]
    exact abs_heatHessian_le_window ht ⟨le_rfl, le_rfl⟩ j l (z - y)
  have hweak := (H.weak_gradient j).integral_mul_coordinateDerivative_eq hψ h2t hψb hψg
    (H.integrable_abs h2t z) (H.integrable_grad _ h2t z j)
  rw [heatGradConv]
  calc ∫ y, coordinateDerivative j Kj (z - y) * φ y
      = -∫ y, φ y * coordinateDerivative j (fun y => Kj (z - y)) y := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [hψd]
        ring
    _ = ∫ y, Kj (z - y) * G y j := by
        rw [hweak, neg_neg]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        ring

/-- `∫ ∂_tΦ(t, z − y) φ(y) dy = ∑_j (∂_jΦ(t) ∗ ∂_jφ)(z)`: `∂_tΦ = ΔΦ` and
`integral_coordLaplacian_mul_eq`. -/
theorem integral_kernelTimeDeriv_mul_eq (H : HeatCalculusData φ G) {t : ℝ} (ht : 0 < t)
    (z : Vec d) :
    ∫ y, kernelTimeDeriv t (z - y) * φ y = ∑ j, heatGradConv t j (fun y => G y j) z := by
  have hint : ∀ j ∈ Finset.univ, Integrable (fun y => coordinateDerivative j
      (coordinateDerivative j (euclideanHeatKernel (d := d) t)) (z - y) * φ y) := by
    intro j _
    have hc : Continuous (coordinateDerivative j
        (coordinateDerivative j (euclideanHeatKernel (d := d) t))) :=
      (contDiff_coordinateDerivative
        (contDiff_coordinateDerivative (contDiff_euclideanHeatKernel t) j) j).continuous
    refine ((H.integrable_abs (by positivity : (0 : ℝ) < 2 * t) z).const_mul
      (windowHessianConst d t t)).mono'
      ((hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        H.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_heatHessian_le_window ht ⟨le_rfl, le_rfl⟩ j j _)
      (abs_nonneg _)
  simp_rw [← coordLaplacian_euclideanHeatKernel ht, coordLaplacian, Finset.sum_mul]
  rw [integral_finsetSum _ hint]
  exact Finset.sum_congr rfl fun j _ => integral_coordLaplacian_mul_eq H ht j z

/-- `Φ(s, z − ·) φ` is integrable. -/
theorem integrable_heatKernel_sub_mul (H : HeatCalculusData φ G) {s : ℝ}
    (hs : 0 < s) (z : Vec d) : Integrable (fun y => euclideanHeatKernel s (z - y) * φ y) := by
  refine (H.integrable_abs hs z).mono' (((continuous_euclideanHeatKernel s).comp
    (continuous_const.sub continuous_id)).aestronglyMeasurable.mul H.aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg hs.le _)]

/-- **The time increment of `φ ∗ Φ(t)`** (`∂_t(φ ∗ Φ(t)) = div(Φ(t) ∗ ∇φ)`, integrated):
`(φ ∗ Φ(t₂))(z) − (φ ∗ Φ(t₁))(z) = ∫_{t₁}^{t₂} ∑_j (∂_jΦ(t) ∗ ∂_jφ)(z) dt`. -/
theorem heatSmooth_sub_eq_integral (H : HeatCalculusData φ G) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁)
    (h : t₁ ≤ t₂) (z : Vec d) :
    heatSmooth t₂ φ z - heatSmooth t₁ φ z =
      ∫ t in Ioc t₁ t₂, ∑ j, heatGradConv t j (fun y => G y j) z := by
  have ht₂ : 0 < t₂ := ht₁.trans_le h
  set F : Vec d × ℝ → ℝ := fun p => kernelTimeDeriv p.2 (z - p.1) * φ p.1 with hF
  have hFi : Integrable F (volume.prod (volume.restrict (Ioc t₁ t₂))) := by
    have hm : AEStronglyMeasurable F (volume.prod (volume.restrict (Ioc t₁ t₂))) :=
      (measurable_kernelTimeDeriv.comp (measurable_snd.prodMk
        (measurable_const.sub measurable_fst))).aestronglyMeasurable.mul
        (H.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    refine (((H.integrable_abs (by positivity : (0 : ℝ) < 2 * t₂) z).const_mul
      ((d : ℝ) * windowHessianConst d t₁ t₂)).mul_prod (integrable_const (1 : ℝ))).mono' hm ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp
    rw [Real.norm_eq_abs, hF, abs_mul, mul_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_kernelTimeDeriv_le_window ht₁ ⟨hp.1.le, hp.2⟩ _)
      (abs_nonneg _)
  rw [heatSmooth_eq_integral_sub, heatSmooth_eq_integral_sub,
    ← integral_sub (integrable_heatKernel_sub_mul H ht₂ z)
      (integrable_heatKernel_sub_mul H ht₁ z)]
  calc ∫ y, (euclideanHeatKernel t₂ (z - y) * φ y - euclideanHeatKernel t₁ (z - y) * φ y)
      = ∫ y, ∫ t in Ioc t₁ t₂, F (y, t) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [hF]
        rw [integral_mul_const, ← euclideanHeatKernel_sub_eq_integral ht₁ h]
        ring
    _ = ∫ t in Ioc t₁ t₂, ∫ y, F (y, t) := integral_integral_swap (f := fun y t => F (y, t)) hFi
    _ = _ := setIntegral_congr_fun measurableSet_Ioc fun t ht =>
        integral_kernelTimeDeriv_mul_eq H (ht₁.trans ht.1) z

/-! ## Bounds and measurability of the convolutions with `∇φ` -/

/-- `|(∂_jΦ(t) ∗ ∂_jφ)(z)| ≤ c(t₁, t₂) (Φ(2t₂) ∗ |∂_jφ|)(z)` for `t ∈ [t₁, t₂]`. -/
theorem abs_heatGradConv_le (H : HeatCalculusData φ G) {t₁ t₂ t : ℝ} (ht₁ : 0 < t₁)
    (ht : t ∈ Icc t₁ t₂) (j : Fin d) (z : Vec d) :
    |heatGradConv t j (fun y => G y j) z| ≤
      windowGradConst d t₁ t₂ * ∫ y, euclideanHeatKernel (2 * t₂) (z - y) * |G y j| := by
  have h2 : (0 : ℝ) < 2 * t₂ := by linarith [ht₁.trans_le (ht.1.trans ht.2)]
  rw [heatGradConv, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) ((H.integrable_grad _ h2 z j).const_mul _)
    (Eventually.of_forall fun y => ?_))
  show |_ * G y j| ≤ windowGradConst d t₁ t₂ * (euclideanHeatKernel (2 * t₂) (z - y) * |G y j|)
  rw [abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (abs_heatGrad_le_window ht₁ ht j _) (abs_nonneg _)

/-- `|(Φ(t) ∗ ∂_jφ)(z)| ≤ (2t₂/t₁)^{d/2} (Φ(2t₂) ∗ |∂_jφ|)(z)` for `t ∈ [t₁, t₂]`. -/
theorem abs_heatSmooth_grad_le (H : HeatCalculusData φ G) {t₁ t₂ t : ℝ} (ht₁ : 0 < t₁)
    (ht : t ∈ Icc t₁ t₂) (j : Fin d) (z : Vec d) :
    |heatSmooth t (fun y => G y j) z| ≤
      (2 * t₂ / t₁) ^ ((d : ℝ) / 2) * ∫ y, euclideanHeatKernel (2 * t₂) (z - y) * |G y j| := by
  have ht0 : 0 < t := ht₁.trans_le ht.1
  have h2 : (0 : ℝ) < 2 * t₂ := by linarith [ht0.trans_le ht.2]
  rw [heatSmooth_eq_integral_sub, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) ((H.integrable_grad _ h2 z j).const_mul _)
    (Eventually.of_forall fun y => ?_))
  show |_ * G y j| ≤
    (2 * t₂ / t₁) ^ ((d : ℝ) / 2) * (euclideanHeatKernel (2 * t₂) (z - y) * |G y j|)
  rw [abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg ht0.le _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (euclideanHeatKernel_le_window ht₁ ht _) (abs_nonneg _)

/-- `(t, z) ↦ (∂_jΦ(t) ∗ ∂_jφ)(z)` is strongly measurable (through a measurable version of
`∂_jφ`). -/
theorem stronglyMeasurable_heatGradConv (H : HeatCalculusData φ G) (j : Fin d) :
    StronglyMeasurable (fun p : ℝ × Vec d => heatGradConv p.1 j (fun y => G y j) p.2) := by
  have hGm := H.aestronglyMeasurable_grad j
  convert stronglyMeasurable_heatGradKernelConv j hGm.stronglyMeasurable_mk.measurable using 1
  funext p
  rw [heatGradConv_eq_kernel]
  refine integral_congr_ae ?_
  filter_upwards [hGm.ae_eq_mk] with y hy
  rw [hy]

/-! ## The `g` side -/

/-- `Φ(s, x − ·)|u|` is integrable for `u ∈ L¹` (`Φ(s) ≤ (4πs)^{−d/2}`). -/
theorem integrable_heatKernel_mul_abs_of_integrable {u : Vec d → ℝ} (hu : Integrable u)
    {s : ℝ} (hs : 0 < s) (x : Vec d) :
    Integrable (fun y => euclideanHeatKernel s (x - y) * |u y|) := by
  refine (hu.abs.const_mul ((4 * Real.pi * s) ^ (-(d : ℝ) / 2))).mono'
    (((continuous_euclideanHeatKernel s).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hu.abs.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (euclideanHeatKernel_nonneg hs.le _)]
  exact mul_le_mul_of_nonneg_right (euclideanHeatKernel_le_prefactor hs _) (abs_nonneg _)

/-- **One integration by parts of `g`** against the Gaussian test `Φ(t, · − y)`:
`∫ g(z) ∂_jΦ(t, z − y) dz = −∫ ∂_jg(z) Φ(t, z − y) dz`. -/
theorem integral_mul_heatGrad_eq {g : Vec d → ℝ} {Dg : Vec d → Vec d}
    (hgw : HasWeakGradient univ g Dg) (hg : Integrable g)
    (hDg : ∀ j, Integrable (fun z => Dg z j)) {t : ℝ} (ht : 0 < t) (j : Fin d) (y : Vec d) :
    ∫ z, g z * coordinateDerivative j (euclideanHeatKernel t) (z - y) =
      -∫ z, Dg z j * euclideanHeatKernel t (z - y) := by
  set K := euclideanHeatKernel (d := d) t with hKdef
  have hKd : Differentiable ℝ K := (contDiff_euclideanHeatKernel t).differentiable (by simp)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (fun z => K (z - y)) :=
    (contDiff_euclideanHeatKernel_top _).comp (contDiff_id.sub contDiff_const)
  have hsym : ∀ (s : ℝ) (v v' : Vec d),
      euclideanHeatKernel s (v - v') = euclideanHeatKernel s (v' - v) := fun s v v' => by
    rw [show v - v' = -(v' - v) by abel, euclideanHeatKernel_neg]
  have h2t : (0 : ℝ) < 2 * t := by positivity
  have hψb : ∀ z, |K (z - y)| ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * euclideanHeatKernel (2 * t) (y - z) := by
    intro z
    rw [abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _), hsym t z y]
    have h := euclideanHeatKernel_le_mul (d := d) ht (by linarith : t ≤ 2 * t) (y - z)
    rwa [show 2 * t / t = 2 by field_simp] at h
  have hψg : ∀ z, euclideanNorm (gradient (fun z => K (z - y)) z) ≤
      Real.sqrt d * ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt t)) *
        euclideanHeatKernel (2 * t) (y - z) := by
    intro z
    rw [mul_assoc]
    refine euclideanNorm_le_sqrt_mul_of_abs_le fun l => ?_
    show |coordinateDerivative l (fun z => K (z - y)) z| ≤ _
    rw [coordinateDerivative_comp_sub_right hKd y l z, hsym (2 * t) y z]
    exact abs_heatGrad_le ht l (z - y)
  have hweak := (hgw j).integral_mul_coordinateDerivative_eq hψ h2t hψb hψg
    (integrable_heatKernel_mul_abs_of_integrable hg h2t y)
    (integrable_heatKernel_mul_abs_of_integrable (hDg j) h2t y)
  simp_rw [coordinateDerivative_comp_sub_right hKd y j] at hweak
  exact hweak

/-- **The two integrations by parts at a fixed time** `t ∈ [t₁, t₂]`, with Fubini in `(z, y)`:
`∫ g (∂_jΦ(t) ∗ ∂_jφ) = −∫ ∂_jg (Φ(t) ∗ ∂_jφ)`. -/
theorem integral_mul_heatGradConv_eq (H : HeatCalculusData φ G) {g : Vec d → ℝ}
    {Dg : Vec d → Vec d} (hgw : HasWeakGradient univ g Dg) (hg : Integrable g)
    (hDg : ∀ j, Integrable (fun z => Dg z j)) {t₁ t₂ t : ℝ} (ht₁ : 0 < t₁)
    (ht : t ∈ Icc t₁ t₂) (j : Fin d)
    (h1 : Integrable (fun z => |g z| * ∫ y, euclideanHeatKernel (2 * t₂) (z - y) * |G y j|))
    (h2 : Integrable (fun z => |Dg z j| * ∫ y, euclideanHeatKernel (2 * t₂) (z - y) * |G y j|)) :
    ∫ z, g z * heatGradConv t j (fun y => G y j) z =
      -∫ z, Dg z j * heatSmooth t (fun y => G y j) z := by
  have ht0 : 0 < t := ht₁.trans_le ht.1
  have h2t₂ : (0 : ℝ) < 2 * t₂ := by linarith [ht0.trans_le ht.2]
  set Kj := coordinateDerivative j (euclideanHeatKernel (d := d) t) with hKj
  have hKjc : Continuous Kj :=
    (contDiff_coordinateDerivative (contDiff_euclideanHeatKernel t) j).continuous
  have hΦc := continuous_euclideanHeatKernel (d := d) t
  have hGm := H.aestronglyMeasurable_grad j
  set cK := windowGradConst d t₁ t₂
  set cΦ := (2 * t₂ / t₁) ^ ((d : ℝ) / 2)
  set W : Vec d → Vec d → ℝ := fun z y => euclideanHeatKernel (2 * t₂) (z - y) * |G y j|
  have hW : ∀ z, Integrable (W z) := fun z => H.integrable_grad _ h2t₂ z j
  have hb₁ : ∀ z y, |Kj (z - y) * G y j| ≤ cK * W z y := by
    intro z y
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_heatGrad_le_window ht₁ ht j _) (abs_nonneg _)
  have hb₂ : ∀ z y, |euclideanHeatKernel t (z - y) * G y j| ≤ cΦ * W z y := by
    intro z y
    rw [abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg ht0.le _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (euclideanHeatKernel_le_window ht₁ ht _) (abs_nonneg _)
  have hs₁ : ∀ z, Integrable (fun y => Kj (z - y) * G y j) := fun z =>
    ((hW z).const_mul cK).mono'
      ((hKjc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hGm)
      (Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hb₁ z y))
  have hs₂ : ∀ z, Integrable (fun y => euclideanHeatKernel t (z - y) * G y j) := fun z =>
    ((hW z).const_mul cΦ).mono'
      ((hΦc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hGm)
      (Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hb₂ z y))
  set P₁ : Vec d × Vec d → ℝ := fun p => g p.1 * (Kj (p.1 - p.2) * G p.2 j) with hP₁
  set P₂ : Vec d × Vec d → ℝ := fun p =>
    Dg p.1 j * (euclideanHeatKernel t (p.1 - p.2) * G p.2 j) with hP₂
  have hGm2 : AEStronglyMeasurable (fun p : Vec d × Vec d => G p.2 j) (volume.prod volume) :=
    hGm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hm₁ : AEStronglyMeasurable P₁ (volume.prod volume) :=
    (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      ((hKjc.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul hGm2)
  have hm₂ : AEStronglyMeasurable P₂ (volume.prod volume) :=
    ((hDg j).aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      ((hΦc.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul hGm2)
  have hP₁i : Integrable P₁ (volume.prod volume) := by
    refine (integrable_prod_iff hm₁).mpr
      ⟨Eventually.of_forall fun z => (hs₁ z).const_mul (g z), ?_⟩
    refine (h1.const_mul cK).mono' hm₁.norm.integral_prod_right'
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc ∫ y, ‖P₁ (z, y)‖ = |g z| * ∫ y, |Kj (z - y) * G y j| := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun y => by
            simp only [hP₁, Real.norm_eq_abs, abs_mul])
      _ ≤ |g z| * ∫ y, cK * W z y := mul_le_mul_of_nonneg_left
          (integral_mono (hs₁ z).abs ((hW z).const_mul cK) fun y => hb₁ z y) (abs_nonneg _)
      _ = cK * (|g z| * ∫ y, W z y) := by rw [integral_const_mul]; ring
  have hP₂i : Integrable P₂ (volume.prod volume) := by
    refine (integrable_prod_iff hm₂).mpr
      ⟨Eventually.of_forall fun z => (hs₂ z).const_mul (Dg z j), ?_⟩
    refine (h2.const_mul cΦ).mono' hm₂.norm.integral_prod_right'
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc ∫ y, ‖P₂ (z, y)‖ = |Dg z j| * ∫ y, |euclideanHeatKernel t (z - y) * G y j| := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun y => by
            simp only [hP₂, Real.norm_eq_abs, abs_mul])
      _ ≤ |Dg z j| * ∫ y, cΦ * W z y := mul_le_mul_of_nonneg_left
          (integral_mono (hs₂ z).abs ((hW z).const_mul cΦ) fun y => hb₂ z y) (abs_nonneg _)
      _ = cΦ * (|Dg z j| * ∫ y, W z y) := by rw [integral_const_mul]; ring
  calc ∫ z, g z * heatGradConv t j (fun y => G y j) z
      = ∫ z, ∫ y, P₁ (z, y) := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [heatGradConv, ← integral_const_mul]
    _ = ∫ y, ∫ z, P₁ (z, y) := integral_integral_swap (f := fun z y => P₁ (z, y)) hP₁i
    _ = ∫ y, G y j * -∫ z, Dg z j * euclideanHeatKernel t (z - y) := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [← integral_mul_heatGrad_eq hgw hg hDg ht0 j y, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [hP₁, hKj]
        ring
    _ = -∫ y, ∫ z, P₂ (z, y) := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [mul_neg, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        simp only [hP₂]
        ring
    _ = -∫ z, ∫ y, P₂ (z, y) := by
        rw [integral_integral_swap (f := fun z y => P₂ (z, y)) hP₂i]
    _ = -∫ z, Dg z j * heatSmooth t (fun y => G y j) z := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [heatSmooth_eq_integral_sub, ← integral_const_mul]

/-! ## The identity on a time window -/

/-- **The heat-flow identity of Remark 4.28 on a time window** (Filled gap (E-4.28-f): the
print, AKM.txt 12104–12116, takes the identity for granted). For a potential `φ` with the heat
calculus of a corrector (`G = ∇φ`), `g ∈ L¹` with weak gradient `Dg ∈ L¹`, and `0 < t₁ ≤ t₂`,
if `|g| (Φ(2t₂) ∗ |∂_jφ|)` and `|∂_jg| (Φ(2t₂) ∗ |∂_jφ|)` are integrable for every `j`, then
`g (φ ∗ Φ(t₁) − φ ∗ Φ(t₂))` is integrable and

  `∫ g (φ ∗ Φ(t₁) − φ ∗ Φ(t₂)) = ∫_{t₁}^{t₂} ∫ ∑_j ∂_jg (Φ(t) ∗ ∂_jφ) dt`. -/
theorem integral_mul_heatSmooth_sub_eq (H : HeatCalculusData φ G) {g : Vec d → ℝ}
    {Dg : Vec d → Vec d} (hgw : HasWeakGradient univ g Dg) (hg : Integrable g)
    (hDg : ∀ j, Integrable (fun z => Dg z j)) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (h : t₁ ≤ t₂)
    (h1 : ∀ j, Integrable
      (fun z => |g z| * ∫ y, euclideanHeatKernel (2 * t₂) (z - y) * |G y j|))
    (h2 : ∀ j, Integrable
      (fun z => |Dg z j| * ∫ y, euclideanHeatKernel (2 * t₂) (z - y) * |G y j|)) :
    Integrable (fun z => g z * (heatSmooth t₁ φ z - heatSmooth t₂ φ z)) ∧
      ∫ z, g z * (heatSmooth t₁ φ z - heatSmooth t₂ φ z) =
        ∫ t in t₁..t₂, ∫ z, ∑ j, Dg z j * heatSmooth t (fun y => G y j) z := by
  set cK := windowGradConst d t₁ t₂
  set B : Vec d → ℝ := fun z => ∑ j, ∫ y, euclideanHeatKernel (2 * t₂) (z - y) * |G y j|
    with hB
  have hA : ∀ t ∈ Icc t₁ t₂, ∀ z,
      |∑ j, heatGradConv t j (fun y => G y j) z| ≤ cK * B z := by
    intro t ht z
    rw [hB, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => abs_heatGradConv_le H ht₁ ht j z)
  have hgB : Integrable (fun z => |g z| * B z) := by
    simp only [hB, Finset.mul_sum]
    exact integrable_finsetSum _ fun j _ => h1 j
  have hAm : Measurable (fun p : ℝ × Vec d => ∑ j, heatGradConv p.1 j (fun y => G y j) p.2) :=
    Finset.measurable_sum _ fun j _ => (stronglyMeasurable_heatGradConv H j).measurable
  set Q : Vec d × ℝ → ℝ := fun p => g p.1 * ∑ j, heatGradConv p.2 j (fun y => G y j) p.1
    with hQ
  have hQi : Integrable Q (volume.prod (volume.restrict (Ioc t₁ t₂))) := by
    have hm : AEStronglyMeasurable Q (volume.prod (volume.restrict (Ioc t₁ t₂))) :=
      (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
        (hAm.comp measurable_swap).aestronglyMeasurable
    refine ((hgB.const_mul cK).mul_prod (integrable_const (1 : ℝ))).mono' hm ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp
    rw [Real.norm_eq_abs, hQ, abs_mul, mul_one]
    calc |g p.1| * |∑ j, heatGradConv p.2 j (fun y => G y j) p.1|
        ≤ |g p.1| * (cK * B p.1) :=
          mul_le_mul_of_nonneg_left (hA p.2 ⟨hp.1.le, hp.2⟩ p.1) (abs_nonneg _)
      _ = cK * (|g p.1| * B p.1) := by ring
  have hdiff : ∀ z, g z * (heatSmooth t₁ φ z - heatSmooth t₂ φ z) =
      -∫ t in Ioc t₁ t₂, Q (z, t) := by
    intro z
    rw [show heatSmooth t₁ φ z - heatSmooth t₂ φ z =
      -(heatSmooth t₂ φ z - heatSmooth t₁ φ z) by ring, heatSmooth_sub_eq_integral H ht₁ h z]
    show g z * -∫ t in Ioc t₁ t₂, _ =
      -∫ t in Ioc t₁ t₂, g z * ∑ j, heatGradConv t j (fun y => G y j) z
    rw [integral_const_mul]
    ring
  refine ⟨hQi.integral_prod_left.neg.congr (Eventually.of_forall fun z => (hdiff z).symm), ?_⟩
  rw [intervalIntegral.integral_of_le h]
  calc ∫ z, g z * (heatSmooth t₁ φ z - heatSmooth t₂ φ z)
      = -∫ z, ∫ t in Ioc t₁ t₂, Q (z, t) := by
        rw [← integral_neg]
        exact integral_congr_ae (Eventually.of_forall hdiff)
    _ = -∫ t in Ioc t₁ t₂, ∫ z, Q (z, t) := by
        rw [integral_integral_swap (f := fun z t => Q (z, t)) hQi]
    _ = ∫ t in Ioc t₁ t₂, ∫ z, ∑ j, Dg z j * heatSmooth t (fun y => G y j) z := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
        have ht' : t ∈ Icc t₁ t₂ := ⟨ht.1.le, ht.2⟩
        have ht0 : 0 < t := ht₁.trans ht.1
        have hi₁ : ∀ j ∈ Finset.univ,
            Integrable (fun z => g z * heatGradConv t j (fun y => G y j) z) := by
          intro j _
          refine ((h1 j).const_mul cK).mono' (hg.aestronglyMeasurable.mul
            ((stronglyMeasurable_heatGradConv H j).measurable.comp
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
            (Eventually.of_forall fun z => ?_)
          rw [Real.norm_eq_abs, abs_mul, mul_left_comm]
          exact mul_le_mul_of_nonneg_left (abs_heatGradConv_le H ht₁ ht' j z) (abs_nonneg _)
        have hi₂ : ∀ j ∈ Finset.univ,
            Integrable (fun z => Dg z j * heatSmooth t (fun y => G y j) z) := by
          intro j _
          refine ((h2 j).const_mul ((2 * t₂ / t₁) ^ ((d : ℝ) / 2))).mono'
            ((hDg j).aestronglyMeasurable.mul
              (H.continuous_heatSmooth_grad ht0 j).aestronglyMeasurable)
            (Eventually.of_forall fun z => ?_)
          rw [Real.norm_eq_abs, abs_mul, mul_left_comm]
          exact mul_le_mul_of_nonneg_left (abs_heatSmooth_grad_le H ht₁ ht' j z) (abs_nonneg _)
        show -∫ z, g z * ∑ j, heatGradConv t j (fun y => G y j) z = _
        simp_rw [Finset.mul_sum]
        rw [integral_finsetSum _ hi₁, integral_finsetSum _ hi₂, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by
          rw [integral_mul_heatGradConv_eq H hgw hg hDg ht₁ ht' j (h1 j) (h2 j), neg_neg]

end Remark428

end QSH
