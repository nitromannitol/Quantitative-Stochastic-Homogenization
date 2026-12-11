import QuantitativeStochasticHomogenization.Ch04.Opening
import QuantitativeStochasticHomogenization.Front.Notation
import QuantitativeStochasticHomogenization.Ch06.Sec01.KernelConvolutionHessian
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatGradientConvolution
import QuantitativeStochasticHomogenization.Ch03.Sec04.HeatConvolutionMeasurability
import Homogenization.Sobolev.Foundations.DifferenceQuotient
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# The time-truncated heat Hessian on smooth functions

Moved from einstein-relation-lean c97689e `EinsteinFull/Homogenization/HeatHessianSmoothL2.lean`.

For `0 < ε₁ ≤ ε₂` and a smooth compactly supported `ψ`, the time-truncated heat Hessian
`∫_{ε₁}^{ε₂} ∂ⱼ∂ᵢΦ_t * ψ dt` of the heat formula (6.7) in Armstrong, Kuusi and Mourrat,
*Quantitative Stochastic Homogenization and Large-Scale Regularity*, is the convolution of
`∂ⱼ∂ᵢψ` with the time-integrated kernel `κ = ∫_{ε₁}^{ε₂} Φ_t dt`, and its trace is
`Φ_{ε₂} * ψ - Φ_{ε₁} * ψ` by the heat equation. Each entry is bounded in `L²` by Plancherel's
formula, as in (6.12): on the Fourier side the entry is `−4π² ξᵢξⱼ κ̂ ψ̂` and the trace is
`−4π² |ξ|² κ̂ ψ̂`, so the entry is `∂ᵢ∂ⱼG` applied to the trace, with Fourier multiplier
`ξᵢξⱼ/|ξ|²` bounded by one, and
`‖∫_{ε₁}^{ε₂} ∂ⱼ∂ᵢΦ_t * ψ dt‖₂ ≤ ‖Φ_{ε₂} * ψ - Φ_{ε₁} * ψ‖₂`
(`integral_heatHessianWindow_sq_le_of_smooth`). The identity
`∑ᵢⱼ ‖∫_{ε₁}^{ε₂} ∂ⱼ∂ᵢΦ_t * ψ dt‖₂² = ‖Φ_{ε₂} * ψ - Φ_{ε₁} * ψ‖₂²` is also recorded.
-/

open MeasureTheory Set

open scoped ENNReal

namespace QSH

variable {d : ℕ}

/-- The heat semigroup `Φ_t * f`. -/
noncomputable def heatConv (t : ℝ) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ y, euclideanHeatKernel t (x - y) * f y

/-- Convolution with the mixed Hessian `∂ⱼ∂ᵢΦ_t`, in the form of the heat formula (6.7). -/
noncomputable def heatHessianConv (t : ℝ) (i j : Fin d) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ y, coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel t)) (x - y) * f y

/-- The time-truncated heat Hessian `∫_{ε₁}^{ε₂} ∂ⱼ∂ᵢΦ_t * f dt`. -/
noncomputable def heatHessianWindow (ε₁ ε₂ : ℝ) (i j : Fin d) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ t in Icc ε₁ ε₂, heatHessianConv t i j f x

/-- The time-integrated heat kernel `∫_{ε₁}^{ε₂} Φ_t dt`. -/
noncomputable def heatWindowKernel (ε₁ ε₂ : ℝ) (z : Vec d) : ℝ :=
  ∫ t in Icc ε₁ ε₂, euclideanHeatKernel t z

theorem contDiff_coordinateDerivative_top {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (i : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative i f) :=
  ((contDiff_infty_iff_fderiv.mp hf).2).clm_apply contDiff_const

theorem integrable_mul_of_hasCompactSupport_right {A B : Vec d → ℝ} (hA : Continuous A)
    (hB : Continuous B) (hBc : HasCompactSupport B) :
    Integrable (fun x => A x * B x) volume :=
  (hA.mul hB).integrable_of_hasCompactSupport hBc.mul_left

theorem integrable_mul_of_hasCompactSupport_left {A B : Vec d → ℝ} (hA : Continuous A)
    (hAc : HasCompactSupport A) (hB : Continuous B) :
    Integrable (fun x => A x * B x) volume :=
  (hA.mul hB).integrable_of_hasCompactSupport hAc.mul_right

theorem measurable_heatWindowKernel (ε₁ ε₂ : ℝ) :
    Measurable (heatWindowKernel (d := d) ε₁ ε₂) :=
  (measurable_euclideanHeatKernel_joint (d := d)).stronglyMeasurable.integral_prod_left.measurable

theorem lintegral_enorm_heatWindowKernel_le {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) :
    ∫⁻ z : Vec d, ‖heatWindowKernel ε₁ ε₂ z‖ₑ ≤ ENNReal.ofReal (ε₂ - ε₁) := by
  have hjoint : Measurable (Function.uncurry fun (t : ℝ) (z : Vec d) =>
      ‖euclideanHeatKernel t z‖ₑ) :=
    (measurable_euclideanHeatKernel_joint (d := d)).enorm
  calc ∫⁻ z : Vec d, ‖heatWindowKernel ε₁ ε₂ z‖ₑ
      ≤ ∫⁻ z : Vec d, ∫⁻ t in Icc ε₁ ε₂, ‖euclideanHeatKernel t z‖ₑ :=
        lintegral_mono fun z => enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ t in Icc ε₁ ε₂, ∫⁻ z : Vec d, ‖euclideanHeatKernel t z‖ₑ :=
        lintegral_lintegral_swap (hjoint.comp measurable_swap).aemeasurable
    _ = ∫⁻ _t in Icc ε₁ ε₂, 1 := by
        refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        exact lintegral_enorm_euclideanHeatKernel (lt_of_lt_of_le hε₁ ht.1)
    _ = ENNReal.ofReal (ε₂ - ε₁) := by
        rw [setLIntegral_const, Real.volume_Icc, one_mul]

theorem lintegral_enorm_heatWindowKernel_ne_top {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) :
    ∫⁻ z : Vec d, ‖heatWindowKernel ε₁ ε₂ z‖ₑ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lintegral_enorm_heatWindowKernel_le hε₁)

theorem euclideanHeatKernel_le_of_le {ε t : ℝ} (hε : 0 < ε) (ht : ε ≤ t) (z : Vec d) :
    euclideanHeatKernel t z ≤ (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) := by
  have ht0 : 0 < t := lt_of_lt_of_le hε ht
  unfold euclideanHeatKernel
  have hexp : Real.exp (-euclideanSq z / (4 * t)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ euclideanSq z := by
      unfold euclideanSq dot
      exact Finset.sum_nonneg fun l _ => mul_self_nonneg (z l)
    have : 0 < 4 * t := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) this.le
  calc (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-euclideanSq z / (4 * t))
      ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ (4 * Real.pi * ε) ^ (-(d : ℝ) / 2) := by
        rw [mul_one]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_pos])
          (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)

/-- **Fubini for the time window**: averaging heat smoothings over the window is convolution
with the time-integrated kernel. -/
theorem setIntegral_heatConv_eq_kconv {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) {F : Vec d → ℝ}
    (hF : Continuous F) (hFc : HasCompactSupport F) (x : Vec d) :
    ∫ t in Icc ε₁ ε₂, heatConv t F x = kconv (heatWindowKernel ε₁ ε₂) F x := by
  rw [kconv_apply]
  set C := (4 * Real.pi * ε₁) ^ (-(d : ℝ) / 2) with hC
  have hFi : Integrable F volume := hF.integrable_of_hasCompactSupport hFc
  have hmeas : Measurable (Function.uncurry fun (t : ℝ) (y : Vec d) =>
      euclideanHeatKernel t (x - y) * F y) :=
    ((measurable_euclideanHeatKernel_joint (d := d)).comp
      (measurable_fst.prodMk (measurable_const.sub measurable_snd))).mul
      (hF.measurable.comp measurable_snd)
  have hint : Integrable (Function.uncurry fun (t : ℝ) (y : Vec d) =>
      euclideanHeatKernel t (x - y) * F y) ((volume.restrict (Icc ε₁ ε₂)).prod volume) := by
    have hdom : Integrable (fun p : ℝ × Vec d => C * |F p.2|)
        ((volume.restrict (Icc ε₁ ε₂)).prod volume) := by
      have h1 : Integrable (fun _ : ℝ => C) (volume.restrict (Icc ε₁ ε₂)) := by
        have : IsFiniteMeasure (volume.restrict (Icc ε₁ ε₂)) := by
          rw [isFiniteMeasure_restrict]
          exact (Real.volume_Icc (a := ε₁) (b := ε₂)).symm ▸ ENNReal.ofReal_ne_top
        exact integrable_const C
      exact h1.mul_prod hFi.abs
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    have hprod : (volume.restrict (Icc ε₁ ε₂)).prod (volume : Measure (Vec d)) =
        ((volume : Measure ℝ).prod (volume : Measure (Vec d))).restrict (Icc ε₁ ε₂ ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hprod]
    filter_upwards [ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)] with p hp
    simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
    have ht : ε₁ ≤ p.1 := hp.1.1
    rw [abs_of_nonneg (euclideanHeatKernel_nonneg (by linarith) _)]
    exact mul_le_mul_of_nonneg_right (euclideanHeatKernel_le_of_le hε₁ ht _) (abs_nonneg _)
  rw [show (fun t => heatConv t F x) = fun t => ∫ y, euclideanHeatKernel t (x - y) * F y from rfl,
    integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [heatWindowKernel]
  rw [integral_mul_const]

/-- Two integrations by parts move the heat-kernel Hessian onto a smooth compactly supported
function. -/
theorem heatHessianConv_eq_heatConv {t : ℝ} (ht : 0 < t) (i j : Fin d) {ψ : Vec d → ℝ}
    (hψ : IsSmoothCompact ψ) (x : Vec d) :
    heatHessianConv t i j ψ x =
      heatConv t (coordinateDerivative j (coordinateDerivative i ψ)) x := by
  set h : Vec d → ℝ := fun w => euclideanHeatKernel t (x - w) with hh
  have hhs : ContDiff ℝ (⊤ : ℕ∞) h :=
    (contDiff_euclideanHeatKernel_top t).comp (contDiff_const.sub contDiff_id)
  have hih : ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative i h) := contDiff_coordinateDerivative_top hhs i
  have hjψ := hψ.coordinateDerivative j
  have hijψ := hjψ.coordinateDerivative i
  have heven : ∀ y, coordinateDerivative j (coordinateDerivative i (euclideanHeatKernel t))
      (x - y) = coordinateDerivative j (coordinateDerivative i h) y := by
    intro y
    rw [hh, centeredHeatKernel_secondDerivative t i j y x, heatHessian_eq ht,
      show y - x = -(x - y) by abel]
    simp only [euclideanHeatKernel_neg, Pi.neg_apply, neg_mul_neg]
  have hdiff : ∀ {g : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) g → Differentiable ℝ g := fun hg =>
    hg.differentiable (by simp)
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := ψ) (g := coordinateDerivative i h) (v := unitVector j)
    (integrable_mul_of_hasCompactSupport_left hjψ.1.continuous hjψ.2 hih.continuous)
    (integrable_mul_of_hasCompactSupport_left hψ.1.continuous hψ.2
      (contDiff_coordinateDerivative_top hih j).continuous)
    (integrable_mul_of_hasCompactSupport_left hψ.1.continuous hψ.2 hih.continuous)
    (fun y _ => hdiff hψ.1 y) (fun y _ => hdiff hih y)
  have h2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := coordinateDerivative j ψ) (g := h) (v := unitVector i)
    (integrable_mul_of_hasCompactSupport_left hijψ.1.continuous hijψ.2 hhs.continuous)
    (integrable_mul_of_hasCompactSupport_left hjψ.1.continuous hjψ.2 hih.continuous)
    (integrable_mul_of_hasCompactSupport_left hjψ.1.continuous hjψ.2 hhs.continuous)
    (fun y _ => hdiff hjψ.1 y) (fun y _ => hdiff hhs y)
  change ∫ y, ψ y * coordinateDerivative j (coordinateDerivative i h) y =
    -∫ y, coordinateDerivative j ψ y * coordinateDerivative i h y at h1
  change ∫ y, coordinateDerivative j ψ y * coordinateDerivative i h y =
    -∫ y, coordinateDerivative i (coordinateDerivative j ψ) y * h y at h2
  unfold heatHessianConv heatConv
  simp_rw [heven]
  rw [coordinateDerivative_comm_top hψ.1 j i]
  calc ∫ y, coordinateDerivative j (coordinateDerivative i h) y * ψ y
      = ∫ y, ψ y * coordinateDerivative j (coordinateDerivative i h) y := by
        simp_rw [mul_comm]
    _ = ∫ y, h y * coordinateDerivative i (coordinateDerivative j ψ) y := by
        rw [h1, h2, neg_neg]
        simp_rw [mul_comm]

theorem heatHessianWindow_eq_kconv {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (i j : Fin d) {ψ : Vec d → ℝ}
    (hψ : IsSmoothCompact ψ) :
    heatHessianWindow ε₁ ε₂ i j ψ =
      kconv (heatWindowKernel ε₁ ε₂) (coordinateDerivative j (coordinateDerivative i ψ)) := by
  funext x
  have hD := (hψ.coordinateDerivative i).coordinateDerivative j
  rw [heatHessianWindow, ← setIntegral_heatConv_eq_kconv hε₁ hD.1.continuous hD.2 x]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht =>
    heatHessianConv_eq_heatConv (lt_of_lt_of_le hε₁ ht.1) i j hψ x

theorem heatConv_eq_heatKernelConvolution {t : ℝ} (ht : 0 < t) (F : Vec d → ℝ) (x : Vec d) :
    heatConv t F x = heatKernelConvolution t F x := by
  simp only [heatConv, heatKernelConvolution, ht.ne', ↓reduceIte]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [mul_comm, show x - y = -(y - x) by abel, euclideanHeatKernel_neg]

/-- **The heat equation in the time window**: the trace of the time-truncated heat Hessian is
`Φ_{ε₂} * ψ - Φ_{ε₁} * ψ`. -/
theorem sum_kconv_laplacian {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) {ψ : Vec d → ℝ}
    (hψ : IsSmoothCompact ψ) (x : Vec d) :
    ∑ i, kconv (heatWindowKernel ε₁ ε₂) (coordinateDerivative i (coordinateDerivative i ψ)) x =
      heatConv ε₂ ψ x - heatConv ε₁ ψ x := by
  have hD : ∀ i, IsSmoothCompact (coordinateDerivative i (coordinateDerivative i ψ)) :=
    fun i => (hψ.coordinateDerivative i).coordinateDerivative i
  have hψ2 : ContDiff ℝ 2 ψ := hψ.1.of_le (by norm_cast)
  have hlap : coordLaplacianFderiv ψ =
      fun y => ∑ i, coordinateDerivative i (coordinateDerivative i ψ) y :=
    rfl
  have hsum : ∑ i, kconv (heatWindowKernel ε₁ ε₂)
      (coordinateDerivative i (coordinateDerivative i ψ)) x =
      kconv (heatWindowKernel ε₁ ε₂) (coordLaplacianFderiv ψ) x := by
    simp_rw [kconv_apply, hlap, Finset.mul_sum]
    have hκint : Integrable (heatWindowKernel (d := d) ε₁ ε₂) volume :=
      ⟨(measurable_heatWindowKernel ε₁ ε₂).aestronglyMeasurable,
        (lintegral_enorm_heatWindowKernel_ne_top hε₁).lt_top⟩
    rw [integral_finsetSum _ fun i _ => ?_]
    simpa only [smul_eq_mul] using
      (hκint.comp_sub_left x).locallyIntegrable.integrable_smul_right_of_hasCompactSupport
        (hD i).1.continuous (hD i).2
  rw [hsum, ← setIntegral_heatConv_eq_kconv hε₁ (continuous_coordLaplacian hψ2)
    (hasCompactSupport_coordLaplacianFderiv hψ.2) x]
  have hcont := continuousOn_heatKernelConvolution (continuous_coordLaplacian hψ2)
    (hasCompactSupport_coordLaplacianFderiv hψ.2) x
  have hii : ∀ T, 0 ≤ T → IntervalIntegrable
      (fun t => heatKernelConvolution t (coordLaplacianFderiv ψ) x) volume 0 T := fun T hT =>
    (hcont.mono (show uIcc 0 T ⊆ Ici 0 by
      rw [uIcc_of_le hT]; exact fun _ hx => hx.1)).intervalIntegrable
  have h₂ := heatKernelConvolution_sub_initial hψ2 hψ.2 x (le_of_lt (lt_of_lt_of_le hε₁ hε))
  have h₁ := heatKernelConvolution_sub_initial hψ2 hψ.2 x hε₁.le
  rw [heatConv_eq_heatKernelConvolution (lt_of_lt_of_le hε₁ hε),
    heatConv_eq_heatKernelConvolution hε₁,
    show heatKernelConvolution ε₂ ψ x - heatKernelConvolution ε₁ ψ x =
      (heatKernelConvolution ε₂ ψ x - ψ x) - (heatKernelConvolution ε₁ ψ x - ψ x) by ring,
    h₂, h₁, intervalIntegral.integral_interval_sub_left (hii _ (by linarith)) (hii _ hε₁.le),
    intervalIntegral.integral_of_le hε, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun t ht =>
    heatConv_eq_heatKernelConvolution (lt_of_lt_of_le hε₁ ht.1) _ x

theorem memLp_heatHessianWindow {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (i j : Fin d) {ψ : Vec d → ℝ}
    (hψ : IsSmoothCompact ψ) : MemLp (heatHessianWindow ε₁ ε₂ i j ψ) 2 volume := by
  rw [heatHessianWindow_eq_kconv hε₁ i j hψ]
  exact memLp_kconv (measurable_heatWindowKernel ε₁ ε₂)
    (lintegral_enorm_heatWindowKernel_ne_top hε₁)
    ((hψ.coordinateDerivative i).coordinateDerivative j)

theorem memLp_heatConv {t : ℝ} (ht : 0 < t) {f : Vec d → ℝ} (hf : Measurable f)
    (hf2 : MemLp f 2 volume) : MemLp (heatConv t f) 2 volume := by
  have h := memLp_kernel (measurable_euclideanHeatKernel (d := d) t)
    (by rw [lintegral_enorm_euclideanHeatKernel ht]; exact ENNReal.one_ne_top) hf hf2
  exact h

section Plancherel

/-! ### Plancherel's formula and the Fourier side of (6.12) -/

open FourierTransform Complex

open scoped ContDiff Convolution

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Plancherel's formula** for a continuous integrable function with integrable Fourier
transform, from Parseval's identity and Fourier inversion. -/
theorem integral_norm_sq_fourier_of_integrable {u : V → ℂ} (hc : Continuous u)
    (hu : Integrable u) (hFu : Integrable (𝓕 u)) :
    ∫ ξ, ‖𝓕 u ξ‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
  have h := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ)
    (L := innerₗ V) Real.continuous_fourierChar continuous_inner hu hFu
  have hinv : 𝓕⁻ (𝓕 u) = u := hc.fourierInv_fourier_eq hu hFu
  rw [flip_innerₗ] at h
  change ∫ ξ, innerSL ℂ (𝓕 u ξ) (𝓕 u ξ) = ∫ x, innerSL ℂ (u x) (𝓕⁻ (𝓕 u) x) at h
  rw [hinv] at h
  simp only [innerSL_apply_apply, inner_self_eq_norm_sq_to_K] at h
  simp only [← RCLike.ofReal_pow, integral_ofReal] at h
  exact_mod_cast h

/-- The Fourier transform is bounded by the `L¹` norm. -/
theorem norm_fourier_le_integral_norm (v : V → ℂ) (ξ : V) : ‖𝓕 v ξ‖ ≤ ∫ x, ‖v x‖ := by
  rw [Real.fourier_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp_rw [Circle.norm_smul]

/-- A pointwise bound of Fourier transforms gives the bound of `L²` norms, by Plancherel. -/
theorem integral_norm_sq_le_of_norm_fourier_le {u v : V → ℂ} (hcu : Continuous u)
    (hu : Integrable u) (hFu : Integrable (𝓕 u)) (hcv : Continuous v) (hv : Integrable v)
    (hFv : Integrable (𝓕 v)) (hle : ∀ ξ, ‖𝓕 u ξ‖ ≤ ‖𝓕 v ξ‖) :
    ∫ x, ‖u x‖ ^ 2 ≤ ∫ x, ‖v x‖ ^ 2 := by
  rw [← integral_norm_sq_fourier_of_integrable hcu hu hFu,
    ← integral_norm_sq_fourier_of_integrable hcv hv hFv]
  have hFv2 : Integrable (fun ξ => ‖𝓕 v ξ‖ ^ 2) := by
    refine (hFv.norm.const_mul (∫ x, ‖v x‖)).mono' (hFv.aestronglyMeasurable.norm.pow 2)
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
    exact mul_le_mul_of_nonneg_right (norm_fourier_le_integral_norm v ξ) (norm_nonneg _)
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity) hFv2
    (Filter.Eventually.of_forall fun ξ => pow_le_pow_left₀ (norm_nonneg _) (hle ξ) 2)

/-- The Fourier transform of a directional derivative is the multiplier `2πi⟪ξ, m⟫`. -/
theorem fourier_fderiv_apply {f : V → ℂ} (hf : Integrable f) (hd : Differentiable ℝ f)
    (hf' : Integrable (fderiv ℝ f)) (m ξ : V) :
    𝓕 (fun x => fderiv ℝ f x m) ξ = (2 * Real.pi * I * (inner ℝ ξ m : ℝ)) * 𝓕 f ξ := by
  have h := congrFun (Real.fourier_fderiv hf hd hf') ξ
  have hi : Integrable (fun x => 𝐞 (-inner ℝ x ξ) • fderiv ℝ f x) :=
    (Real.fourierIntegral_convergent_iff ξ).2 hf'
  have happ : 𝓕 (fun x => fderiv ℝ f x m) ξ = 𝓕 (fderiv ℝ f) ξ m := by
    rw [Real.fourier_eq, Real.fourier_eq, ContinuousLinearMap.integral_apply hi]
    rfl
  rw [happ, h, VectorFourier.fourierSMulRight_apply]
  have hin : ((innerSL ℝ) ξ) m = inner ℝ ξ m := rfl
  simp only [neg_apply, smul_eq_mul, Complex.real_smul]
  push_cast
  rw [hin]
  ring

/-- The Fourier transform of a finite sum. -/
theorem fourier_finsetSum {ι : Type*} (s : Finset ι) {f : ι → V → ℂ}
    (hf : ∀ k ∈ s, Integrable (f k)) (ξ : V) :
    𝓕 (fun x => ∑ k ∈ s, f k x) ξ = ∑ k ∈ s, 𝓕 (f k) ξ := by
  simp only [Real.fourier_eq, Finset.smul_sum]
  exact integral_finsetSum s fun k hk => (Real.fourierIntegral_convergent_iff ξ).2 (hf k hk)

end General

/-- The square integral on `Vec d` as a square integral on the Euclidean space. -/
theorem integral_sq_eq_integral_norm_sq_ofLp (W : Vec d → ℝ) :
    ∫ x, W x ^ 2 = ∫ y : EuclideanSpace ℝ (Fin d), ‖((W (WithLp.ofLp y) : ℝ) : ℂ)‖ ^ 2 := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
    (fun x : Fin d → ℝ => W x ^ 2)
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact h.symm

/-- Integrability transfers to the Euclidean space. -/
theorem integrable_ofReal_comp_ofLp {g : Vec d → ℝ} (hg : Integrable g) :
    Integrable (fun y : EuclideanSpace ℝ (Fin d) => ((g (WithLp.ofLp y) : ℝ) : ℂ)) := by
  have h :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)).2 hg
  exact h.ofReal

/-- The convolution on `Vec d` as a convolution on the Euclidean space. -/
theorem ofReal_kconv_ofLp (κ φ : Vec d → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ((kconv κ φ (WithLp.ofLp y) : ℝ) : ℂ) =
      ((fun z : EuclideanSpace ℝ (Fin d) => ((κ (WithLp.ofLp z) : ℝ) : ℂ))
        ⋆[ContinuousLinearMap.mul ℂ ℂ] fun z => ((φ (WithLp.ofLp z) : ℝ) : ℂ)) y := by
  rw [kconv, convolution_def, convolution_def]
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp'
    (fun t : Fin d → ℝ => (ContinuousLinearMap.lsmul ℝ ℝ) (κ t) (φ (WithLp.ofLp y - t)))
  rw [← h, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ContinuousLinearMap.mul_apply',
    Complex.ofReal_mul, WithLp.ofLp_sub]
  rfl

/-- The coordinate derivative on `Vec d` as a directional derivative on the Euclidean space. -/
theorem ofReal_coordinateDerivative_ofLp {h : Vec d → ℝ} (hh : Differentiable ℝ h) (i : Fin d) :
    (fun y : EuclideanSpace ℝ (Fin d) => ((coordinateDerivative i h (WithLp.ofLp y) : ℝ) : ℂ)) =
      fun y => fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) => ((h (WithLp.ofLp z) : ℝ) : ℂ)) y
        (EuclideanSpace.single i 1) := by
  funext y
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) => ((h (WithLp.ofLp z) : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((fderiv ℝ h (WithLp.ofLp y)).comp
        (L : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)))) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y ((hh (WithLp.ofLp y)).hasFDerivAt.comp y L.hasFDerivAt)
  rw [h1.fderiv]
  simp only [coordinateDerivative, unitVector, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply]
  rfl

/-- Smoothness transfers to the Euclidean space. -/
theorem contDiff_ofReal_comp_ofLp {g : Vec d → ℝ} (hg : IsSmoothCompact g) :
    ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin d) => ((g (WithLp.ofLp y) : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp
    (hg.1.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).contDiff)

/-- Compact support transfers to the Euclidean space. -/
theorem hasCompactSupport_ofReal_comp_ofLp {g : Vec d → ℝ} (hg : IsSmoothCompact g) :
    HasCompactSupport (fun y : EuclideanSpace ℝ (Fin d) => ((g (WithLp.ofLp y) : ℝ) : ℂ)) :=
  (hg.2.comp_homeomorph
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toHomeomorph).comp_left
    Complex.ofReal_zero

/-- A smooth compactly supported function has an integrable Fourier transform. -/
theorem integrable_fourier_ofReal_comp_ofLp {g : Vec d → ℝ} (hg : IsSmoothCompact g) :
    Integrable (𝓕 (fun y : EuclideanSpace ℝ (Fin d) => ((g (WithLp.ofLp y) : ℝ) : ℂ))) :=
  (𝓕 ((hasCompactSupport_ofReal_comp_ofLp hg).toSchwartzMap
    (contDiff_ofReal_comp_ofLp hg))).integrable

/-- The Fourier transform of a coordinate derivative. -/
theorem fourier_ofReal_coordinateDerivative_ofLp {g : Vec d → ℝ} (hg : IsSmoothCompact g)
    (i : Fin d) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun y : EuclideanSpace ℝ (Fin d) => ((coordinateDerivative i g (WithLp.ofLp y) : ℝ) : ℂ)) ξ =
      (2 * Real.pi * I * (inner ℝ ξ (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin d)) : ℝ)) *
        𝓕 (fun y : EuclideanSpace ℝ (Fin d) => ((g (WithLp.ofLp y) : ℝ) : ℂ)) ξ := by
  have hs := contDiff_ofReal_comp_ofLp hg
  have hc := hasCompactSupport_ofReal_comp_ofLp hg
  rw [ofReal_coordinateDerivative_ofLp (hg.1.differentiable (by simp)) i]
  exact fourier_fderiv_apply (hs.continuous.integrable_of_hasCompactSupport hc)
    (hs.differentiable (by simp))
    ((hs.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hc.fderiv (𝕜 := ℝ))) _ ξ

/-- **(6.12) for the time-truncated heat Hessian**, by Plancherel's formula. On the Fourier side
the window is `−4π² ξᵢξⱼ κ̂ ψ̂` and the difference of heat smoothings is `−4π² |ξ|² κ̂ ψ̂`
(`κ = ∫_{ε₁}^{ε₂} Φ_t dt`), so the window is `∂ᵢ∂ⱼG` applied to that difference, with the
Fourier multiplier `ξᵢξⱼ/|ξ|²` of `∂ᵢ∂ⱼG` bounded by one. -/
theorem integral_heatHessianWindow_sq_le_of_smooth {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂)
    (i j : Fin d) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    ∫ x, heatHessianWindow ε₁ ε₂ i j ψ x ^ 2 ≤ ∫ x, (heatConv ε₂ ψ x - heatConv ε₁ ψ x) ^ 2 := by
  have hκ : Integrable (heatWindowKernel (d := d) ε₁ ε₂) :=
    ⟨(measurable_heatWindowKernel ε₁ ε₂).aestronglyMeasurable,
      (lintegral_enorm_heatWindowKernel_ne_top hε₁).lt_top⟩
  set κ := heatWindowKernel (d := d) ε₁ ε₂ with hκdef
  set φ : Fin d → Fin d → Vec d → ℝ := fun a b =>
    coordinateDerivative b (coordinateDerivative a ψ) with hφ
  have hφs : ∀ a b, IsSmoothCompact (φ a b) := fun a b =>
    (hψ.coordinateDerivative a).coordinateDerivative b
  have hφi : ∀ a b, Integrable (φ a b) := fun a b =>
    (hφs a b).1.continuous.integrable_of_hasCompactSupport (hφs a b).2
  have hW : heatHessianWindow ε₁ ε₂ i j ψ = kconv κ (φ i j) := heatHessianWindow_eq_kconv hε₁ i j hψ
  have hD : ∀ x, heatConv ε₂ ψ x - heatConv ε₁ ψ x = ∑ k, kconv κ (φ k k) x := fun x =>
    (sum_kconv_laplacian hε₁ hε hψ x).symm
  let P : (Vec d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ := fun g y => ((g (WithLp.ofLp y) : ℝ) : ℂ)
  have hKi : Integrable (P κ) := integrable_ofReal_comp_ofLp hκ
  have hΦi : ∀ a b, Integrable (P (φ a b)) := fun a b => integrable_ofReal_comp_ofLp (hφi a b)
  have hFconv : ∀ a b, 𝓕 (P (kconv κ (φ a b))) = fun ξ => 𝓕 (P κ) ξ * 𝓕 (P (φ a b)) ξ := by
    intro a b
    have h : P (kconv κ (φ a b)) = (P κ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (P (φ a b)) :=
      funext fun y => ofReal_kconv_ofLp κ (φ a b) y
    rw [h]
    exact funext fun ξ => Real.fourier_mul_convolution_eq hKi (hΦi a b) ξ
  have hcont : ∀ a b, Continuous (P (kconv κ (φ a b))) := fun a b =>
    Complex.continuous_ofReal.comp (((HasCompactSupport.continuous_convolution_right
      (ContinuousLinearMap.lsmul ℝ ℝ) (hφs a b).2 hκ.locallyIntegrable (hφs a b).1.continuous :
        Continuous (kconv κ (φ a b)))).comp (PiLp.continuous_ofLp 2 _))
  have hint : ∀ a b, Integrable (P (kconv κ (φ a b))) := fun a b =>
    integrable_ofReal_comp_ofLp (hκ.integrable_convolution _ (hφi a b))
  have hFKc : Continuous (𝓕 (P κ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hKi
  have hFint : ∀ a b, Integrable (𝓕 (P (kconv κ (φ a b)))) := by
    intro a b
    rw [hFconv a b]
    exact (integrable_fourier_ofReal_comp_ofLp (hφs a b)).bdd_mul hFKc.aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_fourier_le_integral_norm (P κ)))
  have hFφ : ∀ a b ξ, 𝓕 (P (φ a b)) ξ = (2 * Real.pi * I *
      (inner ℝ ξ (EuclideanSpace.single b 1 : EuclideanSpace ℝ (Fin d)) : ℝ)) *
        ((2 * Real.pi * I *
            (inner ℝ ξ (EuclideanSpace.single a 1 : EuclideanSpace ℝ (Fin d)) : ℝ)) *
          𝓕 (P ψ) ξ) := by
    intro a b ξ
    rw [show P (φ a b) = fun y => ((coordinateDerivative b (coordinateDerivative a ψ)
      (WithLp.ofLp y) : ℝ) : ℂ) from rfl,
      fourier_ofReal_coordinateDerivative_ofLp (hψ.coordinateDerivative a) b ξ,
      fourier_ofReal_coordinateDerivative_ofLp hψ a ξ]
  have key : ∀ (a b : ℝ) (A B : ℂ), A * ((2 * Real.pi * I * b) * ((2 * Real.pi * I * a) * B)) =
      ((-(4 * Real.pi ^ 2 * (a * b)) : ℝ) : ℂ) * (A * B) := by
    intro a b A B
    push_cast
    linear_combination (4 * (Real.pi : ℂ) ^ 2 * a * b * A * B) * I_mul_I
  rw [hW, integral_sq_eq_integral_norm_sq_ofLp (kconv κ (φ i j))]
  simp_rw [hD]
  rw [integral_sq_eq_integral_norm_sq_ofLp (fun x => ∑ k, kconv κ (φ k k) x)]
  simp only [Complex.ofReal_sum]
  refine integral_norm_sq_le_of_norm_fourier_le (u := P (kconv κ (φ i j)))
    (v := fun y => ∑ k, P (kconv κ (φ k k)) y) (hcont i j) (hint i j) (hFint i j)
    (continuous_finsetSum _ fun k _ => hcont k k) (integrable_finsetSum _ fun k _ => hint k k)
    ?_ ?_
  · rw [funext (fourier_finsetSum Finset.univ (fun k _ => hint k k))]
    exact integrable_finsetSum _ fun k _ => hFint k k
  · intro ξ
    rw [fourier_finsetSum Finset.univ (fun k _ => hint k k)]
    simp only [hFconv, hFφ, key]
    rw [← Finset.sum_mul, ← Complex.ofReal_sum]
    simp only [norm_mul, Complex.norm_real]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    set r : Fin d → ℝ := fun a =>
      inner ℝ ξ (EuclideanSpace.single a 1 : EuclideanSpace ℝ (Fin d)) with hr
    have hsq : ∀ k, r k ^ 2 ≤ ∑ l, r l ^ 2 := fun k =>
      Finset.single_le_sum (f := fun l => r l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ k)
    have hab : |r i * r j| ≤ ∑ l, r l ^ 2 := by
      rw [abs_mul]
      nlinarith [hsq i, hsq j, abs_nonneg (r i), abs_nonneg (r j), sq_abs (r i), sq_abs (r j),
        sq_nonneg (|r i| - |r j|)]
    have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
    have hS : ∑ k, -(4 * Real.pi ^ 2 * (r k * r k)) = -(4 * Real.pi ^ 2 * ∑ l, r l ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      simp only [sq]
    rw [hS, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_neg, abs_mul (4 * Real.pi ^ 2),
      abs_mul (4 * Real.pi ^ 2), abs_of_pos hpi,
      abs_of_nonneg (Finset.sum_nonneg fun l _ => sq_nonneg (r l))]
    exact mul_le_mul_of_nonneg_left hab hpi.le

end Plancherel

/-- **The `L²` identity for the time-truncated heat Hessian** on smooth compactly supported
functions. -/
theorem sum_integral_heatHessianWindow_sq {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂)
    {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    ∑ i, ∑ j, ∫ x, heatHessianWindow ε₁ ε₂ i j ψ x ^ 2 =
      ∫ x, (heatConv ε₂ ψ x - heatConv ε₁ ψ x) ^ 2 := by
  simp_rw [heatHessianWindow_eq_kconv hε₁ _ _ hψ]
  rw [Finset.sum_comm, sum_integral_kconv_sq (measurable_heatWindowKernel ε₁ ε₂)
    (lintegral_enorm_heatWindowKernel_ne_top hε₁) hψ]
  simp_rw [sum_kconv_laplacian hε₁ hε hψ]

/-- Each entry of the time-truncated heat Hessian of a smooth compactly supported function is
bounded in `L²` by the difference of its heat smoothings at the two ends of the window, by
Plancherel's formula as in (6.12) (`integral_heatHessianWindow_sq_le_of_smooth`). -/
theorem eLpNorm_heatHessianWindow_le_of_smooth {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂)
    (i j : Fin d) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    eLpNorm (heatHessianWindow ε₁ ε₂ i j ψ) 2 volume ≤
      eLpNorm (fun x => heatConv ε₂ ψ x - heatConv ε₁ ψ x) 2 volume := by
  have hm := memLp_heatHessianWindow (ε₂ := ε₂) hε₁ i j hψ
  have hψm := hψ.1.continuous.measurable
  have hdiff : MemLp (fun x => heatConv ε₂ ψ x - heatConv ε₁ ψ x) 2 volume :=
    (memLp_heatConv (lt_of_lt_of_le hε₁ hε) hψm hψ.memLp).sub (memLp_heatConv hε₁ hψm hψ.memLp)
  have hsq := integral_heatHessianWindow_sq_le_of_smooth hε₁ hε i j hψ
  rw [← _root_.Homogenization.toReal_eLpNorm_two_sq_eq_integral_sq hm,
    ← _root_.Homogenization.toReal_eLpNorm_two_sq_eq_integral_sq hdiff] at hsq
  rw [← ENNReal.ofReal_toReal hm.eLpNorm_ne_top, ← ENNReal.ofReal_toReal hdiff.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    two_ne_zero |>.mp hsq)

end QSH
