import QuantitativeStochasticHomogenization.Ch04.Sec03.HeatIdentityDeterministic
import QuantitativeStochasticHomogenization.Ch05.Sec04.HeatConvolutionLipschitz
import QuantitativeStochasticHomogenization.Ch04.Sec01.GramSpace
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianL2

/-!
# Lemma 4.14: the equation step of (4.46)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 4.14. In the proof of (4.46), for `u ∈ A₁` and `ψ ∈ H¹_c(ℝ^d)`,
`∫ ∇ψ(x) · ∫_{Φ_{x,r}} a∇u dx = ∫ ∇(ψ ∗ Φ_r) · a∇u = 0` by the equation, which is legitimate
because `ψ ∗ Φ_r` decays like a Gaussian and `a∇u` is integrable against every Gaussian.

The proof follows the book:
* the weak gradient of `ψ` vanishes outside the support of `ψ`, so it is integrable
  (`HasWeakGradient.ae_eq_zero_of_notMem_tsupport`);
* `η = ψ ∗ Φ_r` is smooth (`contDiff_heat_convolution_of_hasCompactSupport`) and its gradient is
  `∇ψ ∗ Φ_r`, by moving the derivative onto `ψ` with the Gaussian test `x ↦ Φ(r², y - x)`
  (`coordinateDerivative_heat_convolution_eq_of_hasWeakGradient`);
* `η` and `∇η` are dominated by a Gaussian of variance `4r²`
  (`abs_integral_euclideanHeatKernel_mul_le_of_bounded`);
* Fubini exchanges the two integrals, and `∫ a∇u · ∇η = 0` by
  `HasWeakDivergence.integral_dot_gradient_eq_zero_of_gaussian`.
-/

open MeasureTheory Filter
open scoped Topology ContDiff Convolution

noncomputable section

namespace QSH

section Helpers

variable {d : ℕ}

/-- `|x₀ - y|² ≤ 2|y - x|² + 2|x - x₀|²`. -/
theorem euclideanSq_sub_le_two_mul_add_two_mul (x₀ x y : Vec d) :
    euclideanSq (x₀ - y) ≤ 2 * euclideanSq (y - x) + 2 * euclideanSq (x - x₀) := by
  unfold euclideanSq dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (y i - x i - (x i - x₀ i))]

/-- **A Gaussian centred in a bounded set** is dominated by the Gaussian of twice the variance
centred at a fixed point: `Φ(t, y - x) ≤ C Φ(2t, x₀ - y)` when `|x - x₀|² ≤ M`. -/
theorem exists_euclideanHeatKernel_sub_le_of_euclideanSq_le {t : ℝ} (ht : 0 < t) (x₀ : Vec d)
    (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Vec d, euclideanSq (x - x₀) ≤ M →
      euclideanHeatKernel t (y - x) ≤ C * euclideanHeatKernel (2 * t) (x₀ - y) := by
  have hA : 0 < (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := by positivity
  have hB : 0 < (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) := by positivity
  refine ⟨(4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (M / (4 * t)) /
    (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2), by positivity, fun x y hx => ?_⟩
  have hsq := euclideanSq_sub_le_two_mul_add_two_mul x₀ x y
  unfold euclideanHeatKernel
  have hexp : Real.exp (-euclideanSq (y - x) / (4 * t)) ≤
      Real.exp (M / (4 * t)) * Real.exp (-euclideanSq (x₀ - y) / (4 * (2 * t))) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : -euclideanSq (y - x) / (4 * t) - (M / (4 * t) + -euclideanSq (x₀ - y) / (4 * (2 * t)))
        = (euclideanSq (x₀ - y) - 2 * euclideanSq (y - x) - 2 * M) / (8 * t) := by
      ring
    have h2 : (euclideanSq (x₀ - y) - 2 * euclideanSq (y - x) - 2 * M) / (8 * t) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  calc (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-euclideanSq (y - x) / (4 * t))
      ≤ (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
          (Real.exp (M / (4 * t)) * Real.exp (-euclideanSq (x₀ - y) / (4 * (2 * t)))) :=
        mul_le_mul_of_nonneg_left hexp hA.le
    _ = _ := by
        rw [div_mul_eq_mul_div, eq_div_iff hB.ne']
        ring

/-- `Φ(2t, z) ≤ 2^{d/2} Φ(4t, z)`. -/
private theorem euclideanHeatKernel_two_mul_le_four_mul_self {t : ℝ} (ht : 0 < t) (z : Vec d) :
    euclideanHeatKernel (2 * t) z ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * euclideanHeatKernel (2 * (2 * t)) z := by
  have h := euclideanHeatKernel_le_mul (d := d) (by positivity : 0 < 2 * t)
    (by linarith : 2 * t ≤ 2 * (2 * t)) z
  rwa [mul_div_assoc, div_self (ne_of_gt (by positivity : (0 : ℝ) < 2 * t)), mul_one] at h

/-- `Φ(t, x - y) = Φ(t, y - x)`. -/
theorem euclideanHeatKernel_sub_swap (t : ℝ) (x y : Vec d) :
    euclideanHeatKernel t (x - y) = euclideanHeatKernel t (y - x) := by
  rw [← neg_sub y x, euclideanHeatKernel_neg]

/-- A Gaussian times an integrable function is integrable. -/
theorem integrable_euclideanHeatKernel_sub_mul_abs {t : ℝ} (ht : 0 < t) (y : Vec d)
    {f : Vec d → ℝ} (hf : Integrable f) :
    Integrable (fun x => euclideanHeatKernel t (y - x) * |f x|) := by
  refine (hf.abs.const_mul ((4 * Real.pi * t) ^ (-(d : ℝ) / 2))).mono'
    (((continuous_euclideanHeatKernel t).comp (continuous_const.sub continuous_id)
      ).aestronglyMeasurable.mul hf.abs.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _)]
  exact mul_le_mul_of_nonneg_right (euclideanHeatKernel_le_of_le ht le_rfl _) (abs_nonneg _)

/-- A square-integrable function vanishing a.e. outside a compact set is integrable. -/
theorem integrable_of_memLp_two_of_ae_eq_zero_off_compact {f : Vec d → ℝ} {K : Set (Vec d)}
    (hK : IsCompact K) (hf : MemLp f 2 volume) (h0 : ∀ᵐ x, x ∉ K → f x = 0) :
    Integrable f := by
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact IntegrableOn.integrable_of_ae_notMem_eq_zero
    (MemLp.integrable (by norm_num) (hf.restrict K)) h0

/-- **The weak gradient vanishes outside the support**: `g = 0` a.e. on the open set where
`ψ = 0` identically. -/
theorem HasWeakGradient.ae_eq_zero_of_notMem_tsupport {ψ : Vec d → ℝ} {g : Vec d → Vec d}
    (h : HasWeakGradient Set.univ ψ g) (i : Fin d) :
    ∀ᵐ x, x ∉ tsupport ψ → g x i = 0 := by
  have hU : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
  have key := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun x => g x i)
    ((locallyIntegrableOn_univ.mp (h i).2.1).locallyIntegrableOn _) ?_
  · filter_upwards [key] with x hx hxs using hx hxs
  · intro φ hφ hφc hφU
    have e := (h i).2.2 φ ⟨hφ, hφc, Set.subset_univ _⟩
    simp only [Measure.restrict_univ] at e
    have h0 : ∀ x, ψ x * coordinateDerivative i φ x = 0 := by
      intro x
      by_cases hx : x ∈ tsupport ψ
      · have hxφ : x ∉ tsupport φ := fun hxφ => hφU hxφ hx
        have hfd : fderiv ℝ φ x = 0 :=
          Function.notMem_support.mp fun hs => hxφ (support_fderiv_subset ℝ hs)
        simp [coordinateDerivative, hfd]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    simp only [h0, integral_zero] at e
    have e2 : ∫ x, g x i * φ x = 0 := by linarith
    simpa [smul_eq_mul, mul_comm] using e2

/-- **The heat convolution of a compactly supported function is smooth.** Near each point it
agrees with the convolution against the compactly supported kernel `χ Φ(t, ·)`. -/
theorem contDiff_heat_convolution_of_hasCompactSupport (t : ℝ) {ψ : Vec d → ℝ}
    (hψ : LocallyIntegrable ψ volume) (hψc : HasCompactSupport ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => ∫ x, euclideanHeatKernel t (y - x) * ψ x) := by
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall 0
  rw [contDiff_iff_contDiffAt]
  intro y₀
  set R' : ℝ := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  let χ : ContDiffBump (0 : Vec d) :=
    ⟨‖y₀‖ + R' + 2, ‖y₀‖ + R' + 3, by positivity, by linarith⟩
  let K : Vec d → ℝ := fun z => χ z * euclideanHeatKernel t z
  have hKc : HasCompactSupport K := χ.hasCompactSupport.mul_right
  have hKs : ContDiff ℝ (⊤ : ℕ∞) K := χ.contDiff.mul (contDiff_euclideanHeatKernel t)
  have hconv : ContDiff ℝ (⊤ : ℕ∞) (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K) :=
    hKc.contDiff_convolution_right _ hψ hKs
  refine (hconv.contDiffAt (x := y₀)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds y₀ one_pos] with y hy
  rw [convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, K]
  by_cases hx : x ∈ tsupport ψ
  · have hxR : ‖x‖ ≤ R' := by
      have := hR hx
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    have hyy : ‖y‖ < ‖y₀‖ + 1 := by
      have h1 : ‖y - y₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hy
      linarith [norm_le_insert' y y₀]
    have hmem : y - x ∈ Metric.closedBall (0 : Vec d) χ.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖y - x‖ ≤ ‖y₀‖ + R' + 2
      linarith [norm_sub_le y x]
    rw [χ.one_of_mem_closedBall hmem]
    ring
  · rw [image_eq_zero_of_notMem_tsupport hx]
    ring

/-- **The gradient of `ψ ∗ Φ_t` is `∇ψ ∗ Φ_t`**: the derivative falls on the Gaussian, and the
weak gradient of `ψ` against the Gaussian test `x ↦ Φ(t, y - x)` moves it back onto `ψ`. -/
theorem coordinateDerivative_heat_convolution_eq_of_hasWeakGradient {t : ℝ} (ht : 0 < t)
    {ψ : Vec d → ℝ} {g : Vec d → Vec d} (hψ : Integrable ψ)
    (hg : ∀ j, Integrable (fun x => g x j)) (hψg : HasWeakGradient Set.univ ψ g)
    (j : Fin d) (y : Vec d) :
    coordinateDerivative j (fun y => ∫ x, euclideanHeatKernel t (y - x) * ψ x) y =
      ∫ x, euclideanHeatKernel t (y - x) * g x j := by
  have hid := congrFun (foldr_integral_comp_sub_heatKernel ht hψ [j]) y
  change coordinateDerivative j (fun y => ∫ x, euclideanHeatKernel t (y - x) * ψ x) y =
    ∫ x, coordinateDerivative j (euclideanHeatKernel t) (y - x) * ψ x at hid
  rw [hid]
  have hTs : ContDiff ℝ (⊤ : ℕ∞) (fun x => euclideanHeatKernel t (y - x)) :=
    (contDiff_euclideanHeatKernel t).comp (contDiff_const.sub contDiff_id)
  have hTd : ∀ k x, coordinateDerivative k (fun x => euclideanHeatKernel t (y - x)) x =
      -coordinateDerivative k (euclideanHeatKernel t) (y - x) := by
    intro k x
    have hK : HasFDerivAt (euclideanHeatKernel (d := d) t)
        (fderiv ℝ (euclideanHeatKernel t) (y - x)) (y - x) :=
      ((contDiff_euclideanHeatKernel t).differentiable (by simp) (y - x)).hasFDerivAt
    have h2 : HasFDerivAt (fun x => euclideanHeatKernel t (y - x))
        ((fderiv ℝ (euclideanHeatKernel t) (y - x)).comp (-ContinuousLinearMap.id ℝ (Vec d))) x :=
      hK.comp x ((hasFDerivAt_id x).const_sub y)
    unfold coordinateDerivative
    rw [h2.fderiv]
    simp
  set A : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt t) with hA
  have hTb : ∀ x, |euclideanHeatKernel t (y - x)| ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * euclideanHeatKernel (2 * t) (y - x) := by
    intro x
    rw [abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _)]
    have h := euclideanHeatKernel_le_mul (d := d) ht (by linarith : t ≤ 2 * t) (y - x)
    rwa [mul_div_assoc, div_self ht.ne', mul_one] at h
  have hTg : ∀ x, euclideanNorm (gradient (fun x => euclideanHeatKernel t (y - x)) x) ≤
      ((d : ℝ) * A) * euclideanHeatKernel (2 * t) (y - x) := by
    intro x
    refine (euclideanNorm_le_sum_abs _).trans ?_
    calc ∑ k, |gradient (fun x => euclideanHeatKernel t (y - x)) x k|
        ≤ ∑ _k : Fin d, A * euclideanHeatKernel (2 * t) (y - x) := by
          refine Finset.sum_le_sum fun k _ => ?_
          change |coordinateDerivative k (fun x => euclideanHeatKernel t (y - x)) x| ≤ _
          rw [hTd, abs_neg]
          exact abs_heatGrad_le ht k (y - x)
      _ = ((d : ℝ) * A) * euclideanHeatKernel (2 * t) (y - x) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have key := (hψg j).integral_mul_coordinateDerivative_eq hTs (x₀ := y)
    (by positivity : 0 < 2 * t) hTb hTg
    (integrable_euclideanHeatKernel_sub_mul_abs (by positivity) y hψ)
    (integrable_euclideanHeatKernel_sub_mul_abs (by positivity) y (hg j))
  simp only [hTd, mul_neg, integral_neg, neg_inj] at key
  calc ∫ x, coordinateDerivative j (euclideanHeatKernel t) (y - x) * ψ x
      = ∫ x, ψ x * coordinateDerivative j (euclideanHeatKernel t) (y - x) := by
        congr 1; funext x; ring
    _ = ∫ x, g x j * euclideanHeatKernel t (y - x) := key
    _ = ∫ x, euclideanHeatKernel t (y - x) * g x j := by
        congr 1; funext x; ring

/-- **Gaussian domination of a heat convolution** of an integrable function vanishing outside a
set on which `|x - x₀|² ≤ M`. -/
theorem abs_integral_euclideanHeatKernel_mul_le_of_bounded {t C M : ℝ} (ht : 0 < t)
    {x₀ : Vec d} {K : Set (Vec d)}
    (hC : ∀ x y : Vec d, euclideanSq (x - x₀) ≤ M →
      euclideanHeatKernel t (y - x) ≤ C * euclideanHeatKernel (2 * t) (x₀ - y))
    (hK : ∀ x ∈ K, euclideanSq (x - x₀) ≤ M)
    {f : Vec d → ℝ} (hf : Integrable f) (hf0 : ∀ᵐ x, x ∉ K → f x = 0) (y : Vec d) :
    |∫ x, euclideanHeatKernel t (y - x) * f x| ≤
      (C * ∫ x, |f x|) * euclideanHeatKernel (2 * t) (x₀ - y) := by
  rw [← Real.norm_eq_abs]
  calc ‖∫ x, euclideanHeatKernel t (y - x) * f x‖
      ≤ ∫ x, C * euclideanHeatKernel (2 * t) (x₀ - y) * |f x| := by
        refine norm_integral_le_of_norm_le (hf.abs.const_mul _) ?_
        filter_upwards [hf0] with x hx
        by_cases h : x ∈ K
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _)]
          exact mul_le_mul_of_nonneg_right (hC x y (hK x h)) (abs_nonneg _)
        · simp [hx h]
    _ = (C * ∫ x, |f x|) * euclideanHeatKernel (2 * t) (x₀ - y) := by
        rw [integral_const_mul]
        ring

end Helpers

section Flux

variable {d : ℕ} {Λ : ℝ} {a : CoefficientField d Λ}

/-- **The flux of `u ∈ A₁` is integrable against every Gaussian**, from the Gaussian energy of
`∇u` and `|a∇u|² ≤ Λ² |∇u|²`. -/
theorem HarmonicA1.integrable_euclideanHeatKernel_mul_abs_flux (u : HarmonicA1 a)
    (hE : ∀ (z : Vec d) (r : ℝ), 0 < r →
      Integrable (fun y => heatKernel z r y * euclideanSq (u.grad y)))
    {s : ℝ} (hs : 0 < s) (x₀ : Vec d) (k : Fin d) :
    Integrable (fun y => euclideanHeatKernel s (x₀ - y) * |(a y).mulVec (u.grad y) k|) := by
  have hs' : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hgm : AEMeasurable u.grad volume := aemeasurable_pi_iff.mpr fun i =>
    (locallyIntegrableOn_univ.mp (u.weak_gradient i).2.1).aestronglyMeasurable.aemeasurable
  have hK : Integrable (fun y => heatKernel x₀ (Real.sqrt s) y) := integrable_heatKernel x₀ hs'
  have hsq : Integrable (fun y => heatKernel x₀ (Real.sqrt s) y *
      euclideanSq ((a y).mulVec (u.grad y))) :=
    integrable_mask_mul_euclideanSq_mulVec a (heatKernel_nonneg x₀ _) hK hgm (hE x₀ _ hs')
  have hm : AEStronglyMeasurable (fun y => (a y).mulVec (u.grad y) k) volume :=
    (aemeasurable_pi_iff.mp (aemeasurable_mulVec a hgm) k).aestronglyMeasurable
  have hΦ : ∀ y, euclideanHeatKernel s (x₀ - y) = heatKernel x₀ (Real.sqrt s) y := by
    intro y
    rw [heatKernel, Real.sq_sqrt hs.le, euclideanHeatKernel_sub_swap]
  refine ((hK.add hsq).div_const 2).mono'
    (((continuous_euclideanHeatKernel s).comp (continuous_const.sub continuous_id)
      ).aestronglyMeasurable.mul (continuous_abs.comp_aestronglyMeasurable hm))
    (Eventually.of_forall fun y => ?_)
  set v := (a y).mulVec (u.grad y)
  have hk : v k * v k ≤ euclideanSq v := by
    unfold euclideanSq dot
    exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  have hv : |v k| ≤ (1 + euclideanSq v) / 2 := by
    nlinarith [abs_mul_abs_self (v k), sq_nonneg (|v k| - 1)]
  have h0 := heatKernel_nonneg x₀ (Real.sqrt s) y
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_abs, hΦ, abs_of_nonneg h0]
  calc heatKernel x₀ (Real.sqrt s) y * |v k|
      ≤ heatKernel x₀ (Real.sqrt s) y * ((1 + euclideanSq v) / 2) :=
        mul_le_mul_of_nonneg_left hv h0
    _ = _ := by ring

end Flux

/-- **The equation step of (4.46)**: for `u ∈ A₁` with Gaussian-integrable energy and
`ψ ∈ H¹_c(ℝ^d)` with weak gradient `g`, `∫ ∇ψ(x) · ∫_{Φ_{x,r}} a∇u dx = 0`. -/
theorem HarmonicA1.integral_dot_heat_average_flux_eq_zero {d : ℕ} {Λ : ℝ}
    {a : CoefficientField d Λ}
    (u : HarmonicA1 a)
    (hE : ∀ (z : Vec d) (r : ℝ), 0 < r →
      Integrable (fun y => heatKernel z r y * euclideanSq (u.grad y)))
    {r : ℝ} (hr : 0 < r) {ψ : Vec d → ℝ} {g : Vec d → Vec d}
    (hψ : MemLp ψ 2 volume) (hg : ∀ i, MemLp (fun x => g x i) 2 volume)
    (hψg : HasWeakGradient Set.univ ψ g) (hψc : HasCompactSupport ψ) :
    Integrable (fun x => dot (g x) (∫ y, heatKernel x r y • (a y).mulVec (u.grad y))) ∧
    ∫ x, dot (g x) (∫ y, heatKernel x r y • (a y).mulVec (u.grad y)) = 0 := by
  set F : Vec d → Vec d := fun y => (a y).mulVec (u.grad y) with hFdef
  set t : ℝ := r ^ 2 with htdef
  have ht : 0 < t := by positivity
  have hKc : IsCompact (tsupport ψ) := hψc
  -- the weak gradient vanishes outside the support; `ψ` and `g` are integrable
  have hg0 : ∀ j, ∀ᵐ x, x ∉ tsupport ψ → g x j = 0 := hψg.ae_eq_zero_of_notMem_tsupport
  have hψi : Integrable ψ := integrable_of_memLp_two_of_ae_eq_zero_off_compact hKc hψ
    (Eventually.of_forall fun x hx => image_eq_zero_of_notMem_tsupport hx)
  have hgi : ∀ j, Integrable (fun x => g x j) := fun j =>
    integrable_of_memLp_two_of_ae_eq_zero_off_compact hKc (hg j) (hg0 j)
  obtain ⟨M, hM⟩ : ∃ M, ∀ x ∈ tsupport ψ, euclideanSq (x - 0) ≤ M := by
    have hcont : Continuous (fun x : Vec d => euclideanSq (x - 0)) := by
      unfold euclideanSq dot
      fun_prop
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hcont.continuousOn
    exact ⟨M, fun x hx => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM x hx)⟩
  obtain ⟨C, hC0, hC⟩ := exists_euclideanHeatKernel_sub_le_of_euclideanSq_le ht (0 : Vec d) M
  -- the flux against Gaussians
  have hFk : ∀ {s : ℝ}, 0 < s → ∀ (x₀ : Vec d) (k : Fin d),
      Integrable (fun y => euclideanHeatKernel s (x₀ - y) * |F y k|) := fun hs x₀ k =>
    u.integrable_euclideanHeatKernel_mul_abs_flux hE hs x₀ k
  have hgm : AEMeasurable u.grad volume := aemeasurable_pi_iff.mpr fun i =>
    (locallyIntegrableOn_univ.mp (u.weak_gradient i).2.1).aestronglyMeasurable.aemeasurable
  have hFm : ∀ k, AEStronglyMeasurable (fun y => F y k) volume := fun k =>
    (aemeasurable_pi_iff.mp (aemeasurable_mulVec a hgm) k).aestronglyMeasurable
  have hΦc : Continuous (fun p : Vec d × Vec d => euclideanHeatKernel t (p.2 - p.1)) :=
    (continuous_euclideanHeatKernel t).comp (continuous_snd.sub continuous_fst)
  have hFx : ∀ (x : Vec d) (k : Fin d),
      Integrable (fun y => euclideanHeatKernel t (y - x) * F y k) := by
    intro x k
    refine (hFk ht x k).mono'
      (((continuous_euclideanHeatKernel t).comp (continuous_id.sub continuous_const)
        ).aestronglyMeasurable.mul (hFm k)) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _),
      euclideanHeatKernel_sub_swap t y x]
  -- integrability on the product
  have hprod : ∀ j, Integrable (Function.uncurry fun x y =>
      g x j * (euclideanHeatKernel t (y - x) * F y j)) (volume.prod volume) := by
    intro j
    have hae := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Vec d)))
      (ν := (volume : Measure (Vec d)))).ae (hg0 j)
    refine ((((hgi j).abs.mul_prod (hFk (by positivity : 0 < 2 * t) 0 j))).const_mul C).mono'
      ((hgi j).aestronglyMeasurable.comp_fst.mul
        (hΦc.aestronglyMeasurable.mul (hFm j).comp_snd)) ?_
    filter_upwards [hae] with p hp
    show |g p.1 j * (euclideanHeatKernel t (p.2 - p.1) * F p.2 j)| ≤
      C * (|g p.1 j| * (euclideanHeatKernel (2 * t) (0 - p.2) * |F p.2 j|))
    by_cases h : p.1 ∈ tsupport ψ
    · have hb := hC p.1 p.2 (hM p.1 h)
      rw [abs_mul, abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _)]
      have h1 : 0 ≤ |g p.1 j| := abs_nonneg _
      have h2 : 0 ≤ |F p.2 j| := abs_nonneg _
      calc |g p.1 j| * (euclideanHeatKernel t (p.2 - p.1) * |F p.2 j|)
          ≤ |g p.1 j| * ((C * euclideanHeatKernel (2 * t) (0 - p.2)) * |F p.2 j|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb h2) h1
        _ = C * (|g p.1 j| * (euclideanHeatKernel (2 * t) (0 - p.2) * |F p.2 j|)) := by ring
    · simp [hp h]
  -- the inner integral, componentwise
  have hinner : ∀ x, dot (g x) (∫ y, heatKernel x r y • F y) =
      ∑ j, ∫ y, g x j * (euclideanHeatKernel t (y - x) * F y j) := by
    intro x
    unfold dot
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_integral (f := fun y => heatKernel x r y • F y) (fun k => hFx x k),
      integral_const_mul]
    rfl
  have hint_j : ∀ j, Integrable (fun x => ∫ y, g x j * (euclideanHeatKernel t (y - x) * F y j)) :=
    fun j => (hprod j).integral_prod_left
  have hint : Integrable (fun x => dot (g x) (∫ y, heatKernel x r y • F y)) := by
    simp only [hinner]
    exact integrable_finsetSum _ fun j _ => hint_j j
  refine ⟨hint, ?_⟩
  -- the smoothed test `η = ψ ∗ Φ_r` and its gradient
  set η : Vec d → ℝ := fun y => ∫ x, euclideanHeatKernel t (y - x) * ψ x with hηdef
  have hη : ContDiff ℝ (⊤ : ℕ∞) η :=
    contDiff_heat_convolution_of_hasCompactSupport t hψi.locallyIntegrable hψc
  have hgrad : ∀ y j, gradient η y j = ∫ x, euclideanHeatKernel t (y - x) * g x j :=
    fun y j => coordinateDerivative_heat_convolution_eq_of_hasWeakGradient ht hψi hgi hψg j y
  have hdom := euclideanHeatKernel_two_mul_le_four_mul_self (d := d) ht
  have hηb : ∀ y, |η y| ≤ ((C * ∫ x, |ψ x|) * (2 : ℝ) ^ ((d : ℝ) / 2)) *
      euclideanHeatKernel (2 * (2 * t)) (0 - y) := by
    intro y
    refine (abs_integral_euclideanHeatKernel_mul_le_of_bounded ht hC hM hψi
      (Eventually.of_forall fun x hx => image_eq_zero_of_notMem_tsupport hx) y).trans ?_
    exact (mul_le_mul_of_nonneg_left (hdom _)
      (mul_nonneg hC0 (integral_nonneg fun _ => abs_nonneg _))).trans_eq (by ring)
  have hηg : ∀ y, euclideanNorm (gradient η y) ≤
      ((C * ∑ j, ∫ x, |g x j|) * (2 : ℝ) ^ ((d : ℝ) / 2)) *
        euclideanHeatKernel (2 * (2 * t)) (0 - y) := by
    intro y
    refine (euclideanNorm_le_sum_abs _).trans ?_
    calc ∑ j, |gradient η y j|
        ≤ ∑ j, (C * ∫ x, |g x j|) * euclideanHeatKernel (2 * t) (0 - y) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [hgrad]
          exact abs_integral_euclideanHeatKernel_mul_le_of_bounded ht hC hM (hgi j) (hg0 j) y
      _ = (C * ∑ j, ∫ x, |g x j|) * euclideanHeatKernel (2 * t) (0 - y) := by
          rw [← Finset.sum_mul, Finset.mul_sum]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hdom _) (mul_nonneg hC0
            (Finset.sum_nonneg fun j _ => integral_nonneg fun _ => abs_nonneg _))).trans_eq (by ring)
  -- `∫ a∇u · ∇η = 0` by the equation
  have heq : ∫ y, dot (F y) (gradient η y) = 0 :=
    u.harmonic.integral_dot_gradient_eq_zero_of_gaussian hη (x₀ := 0)
      (by positivity : 0 < 2 * (2 * t)) hηb hηg (fun k => hFk (by positivity) 0 k)
  -- Fubini
  have hint_j' : ∀ j, Integrable (fun y => ∫ x, g x j * (euclideanHeatKernel t (y - x) * F y j)) :=
    fun j => (hprod j).integral_prod_right
  have hswap : ∀ j, ∫ x, ∫ y, g x j * (euclideanHeatKernel t (y - x) * F y j) =
      ∫ y, F y j * gradient η y j := by
    intro j
    rw [integral_integral_swap (hprod j)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hgrad, ← integral_const_mul]
    congr 1
    funext x
    ring
  calc ∫ x, dot (g x) (∫ y, heatKernel x r y • F y)
      = ∫ x, ∑ j, ∫ y, g x j * (euclideanHeatKernel t (y - x) * F y j) :=
        integral_congr_ae (Eventually.of_forall hinner)
    _ = ∑ j, ∫ x, ∫ y, g x j * (euclideanHeatKernel t (y - x) * F y j) :=
        integral_finsetSum _ fun j _ => hint_j j
    _ = ∑ j, ∫ y, F y j * gradient η y j := Finset.sum_congr rfl fun j _ => hswap j
    _ = ∫ y, ∑ j, F y j * gradient η y j := by
        refine (integral_finsetSum _ fun j _ => ?_).symm
        refine (hint_j' j).congr (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [hgrad, ← integral_const_mul]
        congr 1
        funext x
        ring
    _ = ∫ y, dot (F y) (gradient η y) := rfl
    _ = 0 := heq

end QSH
