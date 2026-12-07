import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma419
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorMeasurability
import QuantitativeStochasticHomogenization.Ch04.Sec03.HeatIdentitySublinear
import QuantitativeStochasticHomogenization.Ch04.Sec03.HeatIdentityGaussianTests
import QuantitativeStochasticHomogenization.Ch04.Sec01.Proposition43
import QuantitativeStochasticHomogenization.Ch04.Opening.Theorem41
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatVarianceWeakGradient

/-!
# Heat-convolution calculus for the corrector potential

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 4.1, Step 2 ((4.131)-(4.136)): the calculus of `φ_e ∗ Φ(t)` used there.

* Growth (`Corrector.ae_heatCalculus`): almost surely the potential `φ = φ_e` is in `L²(Ψ_R)` for
  every `R > 0` (the sublinearity of the corrector gives `∫_{B_R} φ² ≤ C R^{d+2}` for large `R`,
  and the weight `Ψ_R` is summed over the shells `n ≤ |x| < n + 1`), `Φ_{x,r} φ` and
  `Φ_{x,r} ∇φ` are integrable (the energy bound comes from the Caccioppoli inequality for the
  element `e·x + φ_e` of `A₁`), and `∂_j(Φ(t) ∗ φ) = Φ(t) ∗ ∂_jφ` for `t > 0`: Lemma 4.19 gives
  `∂_j(Φ(t) ∗ φ)` as the kernel integral `∫ ∂_jΦ(t, x - y) φ(y) dy`, and the weak derivative of
  `φ` is tested against the Gaussian `Φ(t, x - ·)`.
* (4.133) (`Corrector.ae_abs_heatAverage_sub_le`):
  `|φ ∗ Φ_R(y) - φ ∗ Φ_R(x)| ≤ |y - x| ∫₀¹ |∇φ ∗ Φ_R(ty + (1 - t)x)| dt`, by the fundamental
  theorem of calculus on the segment.
* Measurability (`Corrector.aemeasurable_heatAverage_sub`,
  `Corrector.aemeasurable_ballOscillation`):
  `a ↦ (φ_e ∗ Φ_r)(x) - (φ_e ∗ Φ_R)(y)` and `a ↦ ⨍_{B_r} |φ_e - (φ_e ∗ Φ_r)(0)|²` are
  almost everywhere measurable, although the potential is not a measurable function of `a`. Route:
  for `0 < t₀ < t`, the semigroup property and the segment formula give
  `(φ ∗ Φ(t))(x) - (φ ∗ Φ(t₀))(0) = ∫ Φ(t - t₀, x - w) ∫₀¹ (∇φ ∗ Φ(t₀))(τw)·w dτ dw`, a jointly
  measurable function of `(a, x)` built from `∇φ_e` alone; the first quantity is a difference of
  two such terms, and the second is the limit of `⨍_{B_r} |φ ∗ Φ(s) - (φ ∗ Φ_r)(0)|²` as `s → 0`
  (`φ ∗ Φ(s) → φ` in `L²(B_r)`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The weight `Ψ_R` under polynomial growth -/

/-- The integral against `Ψ_R` is bounded by the sum over the balls `B_{n+1}` of the maximal value
`R^{-d} e^{-n/R}` of `Ψ_R` on the shell `n ≤ |x| < n + 1`. -/
theorem lintegral_expMask_mul_le_tsum {R : ℝ} (hR : 0 < R) {F : Vec d → ℝ≥0∞}
    (hF : AEMeasurable F volume) :
    ∫⁻ x, ENNReal.ofReal (expMask d R x) * F x ≤
      ∑' n : ℕ, ENNReal.ofReal (R ^ (-(d : ℝ)) * Real.exp (-(n : ℝ) / R)) *
        ∫⁻ x in ball 0 ((n : ℝ) + 1), F x := by
  set c : ℕ → ℝ := fun n => R ^ (-(d : ℝ)) * Real.exp (-(n : ℝ) / R) with hc
  calc ∫⁻ x, ENNReal.ofReal (expMask d R x) * F x
      ≤ ∫⁻ x, ∑' n : ℕ, (ball (0 : Vec d) ((n : ℝ) + 1)).indicator
          (fun x => ENNReal.ofReal (c n) * F x) x := by
        refine lintegral_mono fun x => ?_
        set n := ⌊euclideanNorm x⌋₊ with hn
        have h0 := euclideanNorm_nonneg' x
        have hn1 : (n : ℝ) ≤ euclideanNorm x := Nat.floor_le h0
        have hn2 : euclideanNorm x < (n : ℝ) + 1 := Nat.lt_floor_add_one _
        have hmem : x ∈ ball (0 : Vec d) ((n : ℝ) + 1) := by
          show euclideanNorm (x - 0) < _
          rwa [sub_zero]
        have hk : expMask d R x ≤ c n := by
          unfold expMask
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.rpow_nonneg hR.le _)
          exact div_le_div_of_nonneg_right (neg_le_neg hn1) hR.le
        refine le_trans ?_ (ENNReal.le_tsum n)
        rw [Set.indicator_of_mem hmem]
        gcongr
    _ = ∑' n : ℕ, ∫⁻ x, (ball (0 : Vec d) ((n : ℝ) + 1)).indicator
          (fun x => ENNReal.ofReal (c n) * F x) x :=
        lintegral_tsum fun n => (hF.const_mul _).indicator (measurableSet_ball_zero _)
    _ = _ := by
        refine tsum_congr fun n => ?_
        rw [lintegral_indicator (measurableSet_ball_zero _), lintegral_const_mul'' _ hF.restrict]

/-- `∑ₙ (n + 1)^k e^{-n/R} < ∞`. -/
theorem summable_pow_mul_exp_neg_div {R : ℝ} (hR : 0 < R) (k : ℕ) (K : ℝ) :
    Summable fun n : ℕ => K * (((n : ℝ) + 1) ^ k * Real.exp (-(1 / R) * n)) := by
  have hr : 0 < 1 / R := by positivity
  have h := Real.summable_pow_mul_exp_neg_nat_mul k hr
  have h1 := (summable_nat_add_iff 1).mpr h
  have h2 := h1.mul_right (Real.exp (1 / R))
  refine (h2.congr fun n => ?_).mul_left K
  push_cast
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **Polynomial growth gives `L²(Ψ_R)`**: if `∫_{B_ρ} f² ≤ M ρ^{d+2}` for `ρ ≥ R₀`, then
`∫ Ψ_R f² < ∞` for every `R > 0`. -/
theorem lintegral_expMask_mul_sq_lt_top_of_growth {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume) {M R₀ : ℝ} (hM : 0 ≤ M) (hR₀ : 0 < R₀)
    (hball : ∀ ρ : ℝ, R₀ ≤ ρ →
      ∫⁻ y in ball 0 ρ, ‖f y‖ₑ ^ 2 ≤ ENNReal.ofReal (M * ρ ^ (d + 2)))
    {R : ℝ} (hR : 0 < R) :
    ∫⁻ y, ENNReal.ofReal (expMask d R y * f y ^ 2) < ⊤ := by
  have hF : AEMeasurable (fun y => ‖f y‖ₑ ^ 2) volume := hf.enorm.pow_const 2
  have hpt : ∀ y, ENNReal.ofReal (expMask d R y * f y ^ 2) =
      ENNReal.ofReal (expMask d R y) * ‖f y‖ₑ ^ 2 := by
    intro y
    rw [ENNReal.ofReal_mul (expMask_pos hR y).le, Real.enorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp_rw [hpt]
  refine (lintegral_expMask_mul_le_tsum hR hF).trans_lt ?_
  set A := M * (R₀ + 1) ^ (d + 2) with hA
  have hA0 : 0 ≤ A := by positivity
  have hterm : ∀ n : ℕ, ENNReal.ofReal (R ^ (-(d : ℝ)) * Real.exp (-(n : ℝ) / R)) *
      ∫⁻ y in ball 0 ((n : ℝ) + 1), ‖f y‖ₑ ^ 2 ≤
      ENNReal.ofReal (R ^ (-(d : ℝ)) * A *
        (((n : ℝ) + 1) ^ (d + 2) * Real.exp (-(1 / R) * n))) := by
    intro n
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    set ρ := max ((n : ℝ) + 1) R₀ with hρ
    have hsub : ball (0 : Vec d) ((n : ℝ) + 1) ⊆ ball 0 ρ := fun y hy => by
      show euclideanNorm (y - 0) < ρ
      exact lt_of_lt_of_le (show euclideanNorm (y - 0) < (n : ℝ) + 1 from hy) (le_max_left _ _)
    have h1 : ∫⁻ y in ball 0 ((n : ℝ) + 1), ‖f y‖ₑ ^ 2 ≤ ENNReal.ofReal (M * ρ ^ (d + 2)) :=
      (lintegral_mono_set hsub).trans (hball ρ (le_max_right _ _))
    have hρ0 : 0 ≤ ρ := le_trans (by linarith) (le_max_left _ _)
    have hρle : ρ ≤ ((n : ℝ) + 1) * (R₀ + 1) := max_le (by nlinarith) (by nlinarith)
    have h2 : M * ρ ^ (d + 2) ≤ A * ((n : ℝ) + 1) ^ (d + 2) := by
      calc M * ρ ^ (d + 2) ≤ M * (((n : ℝ) + 1) * (R₀ + 1)) ^ (d + 2) := by gcongr
        _ = _ := by rw [hA, mul_pow]; ring
    calc _ ≤ ENNReal.ofReal (R ^ (-(d : ℝ)) * Real.exp (-(n : ℝ) / R)) *
          ENNReal.ofReal (A * ((n : ℝ) + 1) ^ (d + 2)) := by
          gcongr
          exact h1.trans (ENNReal.ofReal_le_ofReal h2)
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show -(1 / R) * (n : ℝ) = -(n : ℝ) / R by ring]
          ring
  have hsum := summable_pow_mul_exp_neg_div hR (d + 2) (R ^ (-(d : ℝ)) * A)
  calc _ ≤ ∑' n : ℕ, ENNReal.ofReal (R ^ (-(d : ℝ)) * A *
        (((n : ℝ) + 1) ^ (d + 2) * Real.exp (-(1 / R) * n))) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' n : ℕ, R ^ (-(d : ℝ)) * A *
        (((n : ℝ) + 1) ^ (d + 2) * Real.exp (-(1 / R) * n))) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

/-- **Growth of a sublinear function**: if `R⁻¹ ‖f - (f)_{B_R}‖_{L̲²(B_R)} → 0`, then
`∫_{B_R} f² ≤ |B_1| R^{d+2}` for all large `R`. -/
theorem exists_lintegral_ball_sq_le_of_sublinear {f : Vec d → ℝ}
    (hloc : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball 0 R)))
    (hsub : Tendsto (fun R : ℝ => R⁻¹ * Real.sqrt (⨍ x in ball 0 R,
      (f x - ⨍ y in ball 0 R, f y) ^ 2)) atTop (𝓝 0)) :
    ∃ M R₀ : ℝ, 0 ≤ M ∧ 0 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
      ∫⁻ y in ball 0 R, ‖f y‖ₑ ^ 2 ≤ ENNReal.ofReal (M * R ^ (d + 2)) := by
  have hun := sublinear_uncentered_of_centered f hloc hsub
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp (hun.eventually (Iic_mem_nhds one_pos))
  refine ⟨1 ^ 2 * volume.real (ball (0 : Vec d) 1), max R₁ 1, by positivity,
    lt_of_lt_of_le one_pos (le_max_right _ _), fun R hR => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hR)
  exact lintegral_ball_sq_le_of_rms hR0 (hloc R hR0) (hR₁ R ((le_max_left _ _).trans hR))

/-- A function in `L²(B_R)` for every `R` is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_of_memLp_ball {f : Vec d → ℝ}
    (hloc : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball 0 R))) :
    AEStronglyMeasurable f volume := by
  have hU : (Set.univ : Set (Vec d)) = ⋃ n : ℕ, ball (0 : Vec d) ((n : ℝ) + 1) := by
    refine (Set.eq_univ_of_forall fun y => ?_).symm
    obtain ⟨n, hn⟩ := exists_nat_gt (euclideanNorm y)
    exact Set.mem_iUnion.mpr ⟨n, show euclideanNorm (y - 0) < (n : ℝ) + 1 by
      rw [sub_zero]; linarith⟩
  rw [← Measure.restrict_univ (μ := volume), hU, aestronglyMeasurable_iUnion_iff]
  exact fun n => (hloc _ (by positivity)).aestronglyMeasurable

/-! ## The derivative of the heat extension -/

/-- **`∂_j(Φ(t) ∗ f) = Φ(t) ∗ ∂_j f`** for `f ∈ L²(Ψ_R)` with weak derivative `g` integrable
against the Gaussians `Φ(2t, x - ·)`: Lemma 4.19 gives the left side as
`∫ ∂_jΦ(t, x - y) f(y) dy`, and the weak derivative is tested against `Φ(t, x - ·)`. -/
theorem coordinateDerivative_heatSmooth_eq_heatSmooth {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    {f g : Vec d → ℝ} {j : Fin d} (hw : HasWeakPartialDerivative Set.univ j f g)
    (hfin : ∫⁻ y, ENNReal.ofReal (expMask d R y * f y ^ 2) < ⊤)
    (hgi : ∀ x, Integrable (fun y => euclideanHeatKernel (2 * t) (x - y) * |g y|))
    (x : Vec d) :
    coordinateDerivative j (heatSmooth t f) x = heatSmooth t g x := by
  have hfm : AEStronglyMeasurable f volume :=
    (locallyIntegrableOn_univ.mp hw.1).aestronglyMeasurable
  set K := euclideanHeatKernel (d := d) t with hKdef
  have hK : ContDiff ℝ ∞ K := contDiff_euclideanHeatKernel t
  have hψ : ContDiff ℝ (⊤ : ℕ∞) (fun y => K (y - x)) :=
    (contDiff_euclideanHeatKernel_top _).comp (contDiff_id.sub contDiff_const)
  have hsym : ∀ (s : ℝ) (v v' : Vec d),
      euclideanHeatKernel s (v - v') = euclideanHeatKernel s (v' - v) := fun s v v' => by
    rw [show v - v' = -(v' - v) by abel, euclideanHeatKernel_neg]
  have hψd : ∀ (l : Fin d) (y : Vec d),
      coordinateDerivative l (fun y => K (y - x)) y = -coordinateDerivative l K (x - y) := by
    intro l y
    have h1 : HasFDerivAt (fun y => K (y - x)) (fderiv ℝ K (y - x)) y :=
      (hasFDerivAt_comp_sub x).mpr (((hK.differentiable (by simp)) (y - x)).hasFDerivAt)
    have h2 : coordinateDerivative l (fun y => K (y - x)) y =
        coordinateDerivative l K (y - x) := by
      unfold coordinateDerivative
      exact congrArg (fun L : Vec d →L[ℝ] ℝ => L (unitVector l)) h1.fderiv
    rw [h2, hKdef, heatGrad_eq, show y - x = -(x - y) by abel]
    simp only [heatGradKernel, euclideanHeatKernel_neg, Pi.neg_apply]
    ring
  have h2t : (0 : ℝ) < 2 * t := by positivity
  have hψb : ∀ y, |K (y - x)| ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * euclideanHeatKernel (2 * t) (x - y) := by
    intro y
    rw [abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _), hsym t y x]
    have h := euclideanHeatKernel_le_mul (d := d) ht (by linarith : t ≤ 2 * t) (x - y)
    rwa [show 2 * t / t = 2 by field_simp] at h
  have hψg : ∀ y, euclideanNorm (gradient (fun y => K (y - x)) y) ≤
      Real.sqrt d * ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 / Real.sqrt t)) *
        euclideanHeatKernel (2 * t) (x - y) := by
    intro y
    rw [mul_assoc]
    refine euclideanNorm_le_sqrt_mul_of_abs_le fun l => ?_
    show |coordinateDerivative l (fun y => K (y - x)) y| ≤ _
    rw [hψd, abs_neg]
    exact abs_heatGrad_le ht l (x - y)
  have hfi := integrable_euclideanHeatKernel_sub_mul_abs_of_expMask h2t hR hfm hfin x
  have hweak := hw.integral_mul_coordinateDerivative_eq hψ h2t hψb hψg hfi (hgi x)
  rw [coordinateDerivative_heatSmooth_eq_integral ht hR hfm hfin j x,
    heatSmooth_eq_integral_sub]
  calc ∫ y, coordinateDerivative j (euclideanHeatKernel t) (x - y) * f y
      = -∫ y, f y * coordinateDerivative j (fun y => K (y - x)) y := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [hψd]
        ring
    _ = ∫ y, g y * K (y - x) := by rw [hweak, neg_neg]
    _ = ∫ y, euclideanHeatKernel t (x - y) * g y := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [hKdef, hsym t y x]
        ring

/-! ## The segment formula -/

/-- `L v = ∇f · v` for the derivative `L` of `f`. -/
theorem fderiv_apply_eq_dot_gradient (F : Vec d → ℝ) (p v : Vec d) :
    fderiv ℝ F p v = dot (gradient F p) v := by
  rw [fderiv_apply_eq_sum]
  unfold dot gradient
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **The fundamental theorem of calculus on a segment**: for `F` differentiable with continuous
gradient, `F(y) - F(x) = ∫₀¹ ∇F(ty + (1 - t)x)·(y - x) dt`. -/
theorem sub_eq_integral_segment {F : Vec d → ℝ} (hF : Differentiable ℝ F)
    (hG : Continuous (gradient F)) (x y : Vec d) :
    F y - F x = ∫ t in (0 : ℝ)..1, dot (gradient F (t • y + (1 - t) • x)) (y - x) := by
  set γ : ℝ → Vec d := fun t => t • y + (1 - t) • x with hγ
  have hγe : γ = fun t => x + t • (y - x) := by
    funext t
    rw [hγ]
    simp only [sub_smul, one_smul, smul_sub]
    abel
  have hγd : ∀ t, HasDerivAt γ (y - x) t := by
    intro t
    rw [hγe]
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hγc : Continuous γ := by rw [hγ]; fun_prop
  have hD : ∀ t, HasDerivAt (fun t => F (γ t)) (dot (gradient F (γ t)) (y - x)) t := by
    intro t
    have h := (hF (γ t)).hasFDerivAt.comp_hasDerivAt t (hγd t)
    rw [← fderiv_apply_eq_dot_gradient]
    exact h
  have hcont : Continuous fun t => dot (gradient F (γ t)) (y - x) := by
    unfold dot
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp (hG.comp hγc)).mul continuous_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t)
    (hcont.intervalIntegrable 0 1)
  rw [hFTC]
  simp [hγ]

/-- **(4.133), deterministic form**: `|F(y) - F(x)| ≤ |y - x| ∫₀¹ |∇F(ty + (1 - t)x)| dt`. -/
theorem abs_sub_le_integral_segment {F : Vec d → ℝ} (hF : Differentiable ℝ F)
    (hG : Continuous (gradient F)) (x y : Vec d) :
    |F y - F x| ≤
      euclideanNorm (y - x) *
        ∫ t in (0 : ℝ)..1, euclideanNorm (gradient F (t • y + (1 - t) • x)) := by
  have hγc : Continuous fun t : ℝ => t • y + (1 - t) • x := by fun_prop
  have hcn : Continuous fun t : ℝ => euclideanNorm (gradient F (t • y + (1 - t) • x)) :=
    continuous_euclideanNorm.comp (hG.comp hγc)
  have hcd : Continuous fun t : ℝ => dot (gradient F (t • y + (1 - t) • x)) (y - x) := by
    unfold dot
    exact continuous_finsetSum _ fun k _ =>
      ((continuous_apply k).comp (hG.comp hγc)).mul continuous_const
  rw [sub_eq_integral_segment hF hG x y, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  refine intervalIntegral.integral_mono_on zero_le_one (hcd.abs.intervalIntegrable 0 1)
    ((continuous_const.mul hcn).intervalIntegrable 0 1) fun t _ => ?_
  rw [mul_comm]
  exact BaseExponent.abs_dot_le _ _

/-! ## Potentials with the growth of a corrector -/

/-- **The hypotheses of the heat calculus** for a potential `f` with weak gradient `g`: `f` is in
`L²(B_R)` and in `L²(Ψ_R)` for every `R > 0`, and the components of `g` are integrable against
every Gaussian `Φ(s, x - ·)`. -/
structure HeatCalculusData (f : Vec d → ℝ) (g : Vec d → Vec d) : Prop where
  weak_gradient : HasWeakGradient Set.univ f g
  memLp_ball : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball 0 R))
  lintegral_expMask_lt_top : ∀ R : ℝ, 0 < R →
    ∫⁻ y, ENNReal.ofReal (expMask d R y * f y ^ 2) < ⊤
  integrable_grad : ∀ s : ℝ, 0 < s → ∀ (x : Vec d) (j : Fin d),
    Integrable (fun y => euclideanHeatKernel s (x - y) * |g y j|)

/-- `∫ Φ_{x,r} f = (Φ(r²) ∗ f)(x)`. -/
theorem integral_heatKernel_mul_eq_heatSmooth (x : Vec d) (r : ℝ) (f : Vec d → ℝ) :
    ∫ y, heatKernel x r y * f y = heatSmooth (r ^ 2) f x := by
  rw [heatSmooth_eq_integral_sub]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [heatKernel]
  rw [show y - x = -(x - y) by abel, euclideanHeatKernel_neg]

namespace HeatCalculusData

variable {f : Vec d → ℝ} {g : Vec d → Vec d}

theorem aestronglyMeasurable (H : HeatCalculusData f g) : AEStronglyMeasurable f volume :=
  aestronglyMeasurable_of_memLp_ball H.memLp_ball

theorem aestronglyMeasurable_grad (H : HeatCalculusData f g) (j : Fin d) :
    AEStronglyMeasurable (fun y => g y j) volume :=
  (locallyIntegrableOn_univ.mp (H.weak_gradient j).2.1).aestronglyMeasurable

/-- `Φ(s, x - ·) |f|` is integrable. -/
theorem integrable_abs (H : HeatCalculusData f g) {s : ℝ} (hs : 0 < s) (x : Vec d) :
    Integrable (fun y => euclideanHeatKernel s (x - y) * |f y|) :=
  integrable_euclideanHeatKernel_sub_mul_abs_of_expMask hs one_pos H.aestronglyMeasurable
    (H.lintegral_expMask_lt_top 1 one_pos) x

/-- `∂_j(Φ(t) ∗ f) = Φ(t) ∗ ∂_j f` for `t > 0`. -/
theorem coordinateDerivative_heatSmooth (H : HeatCalculusData f g) {t : ℝ} (ht : 0 < t)
    (j : Fin d) (x : Vec d) :
    coordinateDerivative j (heatSmooth t f) x = heatSmooth t (fun y => g y j) x :=
  coordinateDerivative_heatSmooth_eq_heatSmooth ht one_pos (H.weak_gradient j)
    (H.lintegral_expMask_lt_top 1 one_pos) (fun x => H.integrable_grad _ (by positivity) x j) x

theorem differentiable_heatSmooth (H : HeatCalculusData f g) {t : ℝ} (ht : 0 < t) :
    Differentiable ℝ (heatSmooth t f) :=
  QSH.differentiable_heatSmooth ht one_pos H.aestronglyMeasurable
    (H.lintegral_expMask_lt_top 1 one_pos)

theorem gradient_heatSmooth (H : HeatCalculusData f g) {t : ℝ} (ht : 0 < t) :
    gradient (heatSmooth t f) = fun p j => heatSmooth t (fun y => g y j) p := by
  funext p j
  exact H.coordinateDerivative_heatSmooth ht j p

theorem continuous_heatSmooth_grad (H : HeatCalculusData f g) {t : ℝ} (ht : 0 < t)
    (j : Fin d) : Continuous (heatSmooth t (fun y => g y j)) := by
  rw [show heatSmooth t (fun y => g y j) = fun p => ∫ y, euclideanHeatKernel t (p - y) * g y j from
    funext (heatSmooth_eq_integral_sub t _)]
  exact continuous_iff_continuousAt.mpr fun p =>
    (hasFDerivAt_heat_convolution_of_gaussian ht (H.aestronglyMeasurable_grad j)
      (H.integrable_grad _ (by positivity) p j)).1.continuousAt

theorem continuous_gradient_heatSmooth (H : HeatCalculusData f g) {t : ℝ} (ht : 0 < t) :
    Continuous (gradient (heatSmooth t f)) := by
  rw [H.gradient_heatSmooth ht]
  exact continuous_pi fun j => H.continuous_heatSmooth_grad ht j

/-- `Φ_{x,r} f` is integrable. -/
theorem integrable_heatKernel_mul (H : HeatCalculusData f g) (x : Vec d) {r : ℝ} (hr : 0 < r) :
    Integrable (fun y => heatKernel x r y * f y) :=
  (integrable_euclideanHeatKernel_sub_mul (t := r ^ 2) (by positivity) one_pos
    H.aestronglyMeasurable
    (H.lintegral_expMask_lt_top 1 one_pos) x).congr (Eventually.of_forall fun y => by
      simp only [heatKernel]
      rw [show y - x = -(x - y) by abel, euclideanHeatKernel_neg])

/-- `Φ_{x,r} g` is integrable. -/
theorem integrable_heatKernel_smul_grad (H : HeatCalculusData f g) (x : Vec d) {r : ℝ}
    (hr : 0 < r) : Integrable (fun y => heatKernel x r y • g y) := by
  refine integrable_pi_iff.mpr fun j => ?_
  refine (H.integrable_grad (r ^ 2) (by positivity) x j).mono'
    ((measurable_heatKernel x r).aestronglyMeasurable.mul (H.aestronglyMeasurable_grad j))
    (Eventually.of_forall fun y => ?_)
  rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (heatKernel_nonneg x r y)]
  simp only [heatKernel]
  rw [show y - x = -(x - y) by abel, euclideanHeatKernel_neg]

/-- `∇(f ∗ Φ_r)(p) = ∫ Φ_{p,r} g`. -/
theorem gradient_heatAverage (H : HeatCalculusData f g) {r : ℝ} (hr : 0 < r) (p : Vec d) :
    gradient (heatSmooth (r ^ 2) f) p = ∫ z, heatKernel p r z • g z := by
  have hint : ∀ j, Integrable (fun z => (heatKernel p r z • g z) j) := fun j =>
    integrable_pi_iff.mp (H.integrable_heatKernel_smul_grad p hr) j
  funext j
  rw [H.gradient_heatSmooth (by positivity), eval_integral hint j]
  show heatSmooth (r ^ 2) (fun y => g y j) p = _
  rw [← integral_heatKernel_mul_eq_heatSmooth]
  rfl

/-- **(4.133)**: `|f ∗ Φ_R(y) - f ∗ Φ_R(x)| ≤ |y - x| ∫₀¹ |∇f ∗ Φ_R(ty + (1 - t)x)| dt`. -/
theorem abs_heatAverage_sub_le (H : HeatCalculusData f g) {R : ℝ} (hR : 0 < R) (x y : Vec d) :
    |(∫ z, heatKernel y R z * f z) - ∫ z, heatKernel x R z * f z| ≤
      euclideanNorm (y - x) * ∫ t in (0 : ℝ)..1,
        euclideanNorm (∫ z, heatKernel (t • y + (1 - t) • x) R z • g z) := by
  have hR2 : (0 : ℝ) < R ^ 2 := by positivity
  rw [integral_heatKernel_mul_eq_heatSmooth, integral_heatKernel_mul_eq_heatSmooth]
  have h := abs_sub_le_integral_segment (H.differentiable_heatSmooth hR2)
    (H.continuous_gradient_heatSmooth hR2) x y
  simpa only [H.gradient_heatAverage hR] using h

end HeatCalculusData

/-- **A sublinear corrector satisfies the hypotheses of the heat calculus**: the growth
`∫_{B_R} u² ≤ C R^{d+2}` gives `u ∈ L²(Ψ_R)`, and the element `e·x + u` of `A₁`
(`exists_harmonicA1_of_corrector`) has a Gaussian-integrable energy by the Caccioppoli
inequality (`HarmonicA1.integrable_heatKernel_mul_euclideanSq_grad`). -/
theorem heatCalculusData_of_corrector {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    (e : Vec d) {u : Vec d → ℝ} {g : Vec d → Vec d} (hw : HasWeakGradient Set.univ u g)
    (hloc : ∀ R : ℝ, 0 < R → MemLp u 2 (volume.restrict (ball 0 R)) ∧
      MemLp g 2 (volume.restrict (ball 0 R)))
    (hharm : HasWeakDivergence Set.univ (fun x => (a x).mulVec (e + g x)) (fun _ => 0))
    (hsub : Tendsto (fun R : ℝ => R⁻¹ * Real.sqrt (⨍ x in ball 0 R,
      (u x - ⨍ y in ball 0 R, u y ∂volume) ^ 2 ∂volume)) atTop (𝓝 0)) :
    HeatCalculusData u g := by
  have hum := aestronglyMeasurable_of_memLp_ball fun R hR => (hloc R hR).1
  obtain ⟨M, R₀, hM, hR₀, hball⟩ :=
    exists_lintegral_ball_sq_le_of_sublinear (fun R hR => (hloc R hR).1) hsub
  obtain ⟨w, -, hwg⟩ := exists_harmonicA1_of_corrector a e hw hloc hharm hsub
  refine ⟨hw, fun R hR => (hloc R hR).1,
    fun R hR => lintegral_expMask_mul_sq_lt_top_of_growth hum hM hR₀ hball hR, ?_⟩
  intro s hs x j
  have hgm : AEStronglyMeasurable (fun y => g y j) volume :=
    (locallyIntegrableOn_univ.mp (hw j).2.1).aestronglyMeasurable
  have hE := w.integrable_heatKernel_mul_euclideanSq_grad hΛ x (Real.sqrt_pos.mpr hs)
  rw [hwg] at hE
  simp only [heatKernel, Real.sq_sqrt hs.le] at hE
  have hcm : AEStronglyMeasurable (fun y => (e + g y) j) volume :=
    aestronglyMeasurable_const.add hgm
  have h2 : Integrable (fun y => euclideanHeatKernel s (y - x) * ((e + g y) j) ^ 2) := by
    refine hE.mono' (((continuous_euclideanHeatKernel s).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable.mul (hcm.pow 2))
      (Eventually.of_forall fun y => ?_)
    have hK0 := euclideanHeatKernel_nonneg (d := d) hs.le (y - x)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK0 (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    rw [euclideanSq_eq_euclideanNorm_sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_component_le_euclideanNorm _ j) 2
  have h1 := integrable_heatKernel_mul_abs_of_sq hs hcm h2
  refine (h1.add ((integrable_euclideanHeatKernel_sub hs x).mul_const |e j|)).mono'
    (((continuous_euclideanHeatKernel s).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      (continuous_abs.comp_aestronglyMeasurable hgm))
    (Eventually.of_forall fun y => ?_)
  have hK0 := euclideanHeatKernel_nonneg (d := d) hs.le (x - y)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK0 (abs_nonneg _))]
  have hle : |g y j| ≤ |(e + g y) j| + |e j| := by
    have h : g y j = (e + g y) j + -(e j) := by rw [Pi.add_apply]; ring
    rw [h]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  calc euclideanHeatKernel s (x - y) * |g y j|
      ≤ euclideanHeatKernel s (x - y) * (|(e + g y) j| + |e j|) :=
        mul_le_mul_of_nonneg_left hle hK0
    _ = _ := by simp only [Pi.add_apply]; ring

/-- Almost surely, the corrector potential `φ_e` and its gradient satisfy the hypotheses of the
heat calculus. -/
theorem Corrector.ae_heatCalculusData {Λ : ℝ} (hΛ : 1 ≤ Λ) {P : Measure (CoefficientField d Λ)}
    {e : Vec d} (φ : Corrector P e) :
    ∀ᵐ a ∂P, HeatCalculusData (φ.potential a) (φ.grad a) := by
  filter_upwards [φ.weak_gradient, φ.locally_square_integrable, φ.harmonic, φ.sublinear]
    with a h1 h2 h3 h4
  exact heatCalculusData_of_corrector hΛ a e h1 h2 h3 h4

/-- **The heat calculus of the corrector potential** (proof of Theorem 4.1, Step 2): almost
surely, `φ_e ∈ L²(Ψ_R)` for every `R > 0`, `Φ_{x,r} φ_e` and `Φ_{x,r} ∇φ_e` are integrable, and
`∂_j(Φ(t) ∗ φ_e) = Φ(t) ∗ ∂_jφ_e` for `t > 0`. -/
theorem Corrector.ae_heatCalculus {Λ : ℝ} (hΛ : 1 ≤ Λ) {P : Measure (CoefficientField d Λ)}
    {e : Vec d} (φ : Corrector P e) :
    ∀ᵐ a ∂P, (∀ R : ℝ, 0 < R →
        ∫⁻ y, ENNReal.ofReal (expMask d R y * φ.potential a y ^ 2) < ⊤) ∧
      (∀ (x : Vec d) (r : ℝ), 0 < r → Integrable (fun y => heatKernel x r y * φ.potential a y)) ∧
      (∀ (x : Vec d) (r : ℝ), 0 < r → Integrable (fun y => heatKernel x r y • φ.grad a y)) ∧
      ∀ t : ℝ, 0 < t → ∀ (j : Fin d) (x : Vec d),
        coordinateDerivative j (heatSmooth t (φ.potential a)) x =
          heatSmooth t (fun y => φ.grad a y j) x := by
  filter_upwards [φ.ae_heatCalculusData hΛ] with a H
  exact ⟨H.lintegral_expMask_lt_top, fun x r hr => H.integrable_heatKernel_mul x hr,
    fun x r hr => H.integrable_heatKernel_smul_grad x hr,
    fun t ht j x => H.coordinateDerivative_heatSmooth ht j x⟩

/-- **(4.133) for the corrector**: almost surely, for every `R > 0` and `x, y`,
`|φ_e ∗ Φ_R(y) - φ_e ∗ Φ_R(x)| ≤ |y - x| ∫₀¹ |∇φ_e ∗ Φ_R(ty + (1 - t)x)| dt`. -/
theorem Corrector.ae_abs_heatAverage_sub_le {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {P : Measure (CoefficientField d Λ)} {e : Vec d} (φ : Corrector P e) :
    ∀ᵐ a ∂P, ∀ R : ℝ, 0 < R → ∀ x y : Vec d,
      |(∫ z, heatKernel y R z * φ.potential a z) - ∫ z, heatKernel x R z * φ.potential a z| ≤
        euclideanNorm (y - x) * ∫ t in (0 : ℝ)..1,
          euclideanNorm (∫ z, heatKernel (t • y + (1 - t) • x) R z • φ.grad a z) := by
  filter_upwards [φ.ae_heatCalculusData hΛ] with a H R hR x y
  exact H.abs_heatAverage_sub_le hR x y

/-! ## The semigroup property and the increment formula -/

/-- **The semigroup property** for `f` integrable against every Gaussian:
`(Φ(s + t) ∗ f)(x) = ∫ Φ(s, x - w) (Φ(t) ∗ f)(w) dw`, the integrand being integrable. -/
theorem heatSmooth_add_eq_integral {f : Vec d → ℝ} (hfm : AEStronglyMeasurable f volume)
    (hfi : ∀ s : ℝ, 0 < s → ∀ x : Vec d,
      Integrable (fun y => euclideanHeatKernel s (x - y) * |f y|))
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : Vec d) :
    Integrable (fun w => euclideanHeatKernel s (x - w) * heatSmooth t f w) ∧
      heatSmooth (s + t) f x = ∫ w, euclideanHeatKernel s (x - w) * heatSmooth t f w := by
  set H : Vec d × Vec d → ℝ := fun p =>
    euclideanHeatKernel s (x - p.1) * (euclideanHeatKernel t (p.1 - p.2) * f p.2) with hH
  have hc1 : Continuous fun p : Vec d × Vec d => euclideanHeatKernel s (x - p.1) :=
    (continuous_euclideanHeatKernel s).comp (continuous_const.sub continuous_fst)
  have hc2 : Continuous fun p : Vec d × Vec d => euclideanHeatKernel t (p.1 - p.2) :=
    (continuous_euclideanHeatKernel t).comp (continuous_fst.sub continuous_snd)
  have hfm2 : AEStronglyMeasurable (fun p : Vec d × Vec d => f p.2) (volume.prod volume) :=
    hfm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hHm : AEStronglyMeasurable H (volume.prod volume) :=
    hc1.aestronglyMeasurable.mul (hc2.aestronglyMeasurable.mul hfm2)
  have hnorm : ∀ z, ∫ w, ‖H (w, z)‖ = euclideanHeatKernel (s + t) (x - z) * |f z| := by
    intro z
    have hpt : ∀ w, ‖H (w, z)‖ =
        euclideanHeatKernel s (x - w) * euclideanHeatKernel t (w - z) * |f z| := by
      intro w
      simp only [hH, Real.norm_eq_abs, abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg hs.le _),
        abs_of_nonneg (euclideanHeatKernel_nonneg ht.le _)]
      ring
    simp only [hpt]
    rw [integral_mul_const, integral_euclideanHeatKernel_mul hs ht x z]
  have hHi : Integrable H (volume.prod volume) := by
    refine (integrable_prod_iff' hHm).mpr ⟨Eventually.of_forall fun z => ?_, ?_⟩
    · have hcz : Continuous fun w : Vec d => H (w, z) := by
        show Continuous fun w : Vec d =>
          euclideanHeatKernel s (x - w) * (euclideanHeatKernel t (w - z) * f z)
        exact ((continuous_euclideanHeatKernel s).comp (continuous_const.sub continuous_id)).mul
          (((continuous_euclideanHeatKernel t).comp (continuous_id.sub continuous_const)).mul
            continuous_const)
      refine ((integrable_euclideanHeatKernel_sub hs x).mul_const
        ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * |f z|)).mono' hcz.aestronglyMeasurable
        (Eventually.of_forall fun w => ?_)
      have hK0 := euclideanHeatKernel_nonneg (d := d) hs.le (x - w)
      simp only [hH, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0,
        abs_of_nonneg (euclideanHeatKernel_nonneg ht.le (w - z))]
      calc euclideanHeatKernel s (x - w) * (euclideanHeatKernel t (w - z) * |f z|)
          ≤ euclideanHeatKernel s (x - w) * ((4 * Real.pi * t) ^ (-(d : ℝ) / 2) * |f z|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (euclideanHeatKernel_le_prefactor ht _) (abs_nonneg _)) hK0
        _ = _ := by ring
    · simp only [hnorm]
      exact hfi (s + t) (by positivity) x
  have hrow : ∀ w, euclideanHeatKernel s (x - w) * heatSmooth t f w = ∫ z, H (w, z) := by
    intro w
    rw [heatSmooth_eq_integral_sub, ← integral_const_mul]
  refine ⟨(hHi.integral_prod_left).congr (Eventually.of_forall fun w => (hrow w).symm), ?_⟩
  simp only [hrow]
  rw [integral_integral_swap (f := fun w z => H (w, z)) hHi, heatSmooth_eq_integral_sub]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hcol : ∀ w, H (w, z) =
      euclideanHeatKernel s (x - w) * euclideanHeatKernel t (w - z) * f z := fun w => by
    simp only [hH]
    ring
  simp only [hcol]
  rw [integral_mul_const, integral_euclideanHeatKernel_mul hs ht x z]

/-- **The increment of the heat extension through the gradient alone**:
`∫ Φ(t - t₀, x - w) ∫₀¹ (Φ(t₀) ∗ g)(τw)·w dτ dw`; for `0 < t₀ < t` it equals
`(f ∗ Φ(t))(x) - (f ∗ Φ(t₀))(0)` (`HeatCalculusData.heatSmooth_sub_heatSmooth_eq`). -/
def gradHeatIncrement (g : Vec d → Vec d) (t₀ t : ℝ) (x : Vec d) : ℝ :=
  ∫ w, euclideanHeatKernel (t - t₀) (x - w) *
    ∫ τ in (0 : ℝ)..1, ∑ j, (∫ y, euclideanHeatKernel t₀ (τ • w - y) * g y j) * w j

theorem HeatCalculusData.heatSmooth_sub_heatSmooth_eq {f : Vec d → ℝ} {g : Vec d → Vec d}
    (H : HeatCalculusData f g) {t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : t₀ < t) (x : Vec d) :
    heatSmooth t f x - heatSmooth t₀ f 0 = gradHeatIncrement g t₀ t x := by
  have hs : 0 < t - t₀ := sub_pos.mpr ht
  obtain ⟨hint, hsg⟩ := heatSmooth_add_eq_integral H.aestronglyMeasurable
    (fun s hs x => H.integrable_abs hs x) hs ht₀ x
  rw [sub_add_cancel] at hsg
  have hseg : ∀ w, heatSmooth t₀ f w - heatSmooth t₀ f 0 = ∫ τ in (0 : ℝ)..1,
      ∑ j, (∫ y, euclideanHeatKernel t₀ (τ • w - y) * g y j) * w j := by
    intro w
    rw [sub_eq_integral_segment (H.differentiable_heatSmooth ht₀)
      (H.continuous_gradient_heatSmooth ht₀) 0 w, H.gradient_heatSmooth ht₀]
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp only [smul_zero, add_zero, sub_zero, dot, heatSmooth_eq_integral_sub]
  have hK := integrable_euclideanHeatKernel_sub hs x
  calc heatSmooth t f x - heatSmooth t₀ f 0
      = (∫ w, euclideanHeatKernel (t - t₀) (x - w) * heatSmooth t₀ f w) -
          (∫ w, euclideanHeatKernel (t - t₀) (x - w)) * heatSmooth t₀ f 0 := by
        rw [← hsg, integral_euclideanHeatKernel_sub hs x, one_mul]
    _ = ∫ w, euclideanHeatKernel (t - t₀) (x - w) *
          (heatSmooth t₀ f w - heatSmooth t₀ f 0) := by
        rw [← integral_mul_const, ← integral_sub hint (hK.mul_const _)]
        congr 1
        funext w
        ring
    _ = gradHeatIncrement g t₀ t x := by
        unfold gradHeatIncrement
        simp only [hseg]

/-- **Joint measurability of the increment**: if `(ω, y) ↦ G ω y` is measurable, so is
`(ω, x) ↦ gradHeatIncrement (G ω) t₀ t x`. -/
theorem measurable_gradHeatIncrement {Ω : Type*} [MeasurableSpace Ω] {G : Ω → Vec d → Vec d}
    (hG : Measurable (fun p : Ω × Vec d => G p.1 p.2)) (t₀ t : ℝ) :
    Measurable (fun p : Ω × Vec d => gradHeatIncrement (G p.1) t₀ t p.2) := by
  have hK : ∀ s : ℝ, Measurable (euclideanHeatKernel (d := d) s) := fun s =>
    (continuous_euclideanHeatKernel s).measurable
  have h1 : ∀ j : Fin d, Measurable (fun q : (Ω × ℝ) × Vec d =>
      ∫ y, euclideanHeatKernel t₀ (q.1.2 • q.2 - y) * G q.1.1 y j) := by
    intro j
    have hpt : Measurable fun a : ((Ω × ℝ) × Vec d) × Vec d => a.1.1.2 • a.1.2 - a.2 :=
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).smul
        (measurable_snd.comp measurable_fst)).sub measurable_snd
    have hpr : Measurable fun a : ((Ω × ℝ) × Vec d) × Vec d => (a.1.1.1, a.2) :=
      (measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd
    have hGa : Measurable fun a : ((Ω × ℝ) × Vec d) × Vec d => G a.1.1.1 a.2 := hG.comp hpr
    have hGj : Measurable fun a : ((Ω × ℝ) × Vec d) × Vec d => G a.1.1.1 a.2 j :=
      (measurable_pi_apply j).comp hGa
    have hKa : Measurable fun a : ((Ω × ℝ) × Vec d) × Vec d =>
        euclideanHeatKernel t₀ (a.1.1.2 • a.1.2 - a.2) := (hK t₀).comp hpt
    have hm : StronglyMeasurable (Function.uncurry fun (q : (Ω × ℝ) × Vec d) (y : Vec d) =>
        euclideanHeatKernel t₀ (q.1.2 • q.2 - y) * G q.1.1 y j) :=
      (hKa.mul hGj).stronglyMeasurable
    exact (hm.integral_prod_right (ν := volume)).measurable
  have h2 : Measurable (fun q : Ω × Vec d => ∫ τ in (0 : ℝ)..1,
      ∑ j, (∫ y, euclideanHeatKernel t₀ (τ • q.2 - y) * G q.1 y j) * q.2 j) := by
    have hpr : Measurable fun a : (Ω × Vec d) × ℝ => ((a.1.1, a.2), a.1.2) :=
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)
    have hj : ∀ j : Fin d, Measurable fun a : (Ω × Vec d) × ℝ =>
        (∫ y, euclideanHeatKernel t₀ (a.2 • a.1.2 - y) * G a.1.1 y j) * a.1.2 j := fun j =>
      ((h1 j).comp hpr).mul ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst))
    have hm : StronglyMeasurable (Function.uncurry fun (q : Ω × Vec d) (τ : ℝ) =>
        ∑ j, (∫ y, euclideanHeatKernel t₀ (τ • q.2 - y) * G q.1 y j) * q.2 j) :=
      (Finset.measurable_sum _ fun j _ => hj j).stronglyMeasurable
    have h := (hm.integral_prod_right (ν := volume.restrict (Ioc (0 : ℝ) 1))).measurable
    simpa only [intervalIntegral.integral_of_le zero_le_one] using h
  have hpr : Measurable fun a : (Ω × Vec d) × Vec d => (a.1.1, a.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hsub : Measurable fun a : (Ω × Vec d) × Vec d => a.1.2 - a.2 :=
    (measurable_snd.comp measurable_fst).sub measurable_snd
  have hKa : Measurable fun a : (Ω × Vec d) × Vec d => euclideanHeatKernel (t - t₀) (a.1.2 - a.2) :=
    (hK (t - t₀)).comp hsub
  have h2c := h2.comp hpr
  have h2a : Measurable fun a : (Ω × Vec d) × Vec d => ∫ τ in (0 : ℝ)..1,
      ∑ j, (∫ y, euclideanHeatKernel t₀ (τ • a.2 - y) * G a.1.1 y j) * a.2 j := by
    exact h2c
  have hm : StronglyMeasurable (Function.uncurry fun (p : Ω × Vec d) (w : Vec d) =>
      euclideanHeatKernel (t - t₀) (p.2 - w) * ∫ τ in (0 : ℝ)..1,
        ∑ j, (∫ y, euclideanHeatKernel t₀ (τ • w - y) * G p.1 y j) * w j) :=
    (hKa.mul h2a).stronglyMeasurable
  unfold gradHeatIncrement
  exact (hm.integral_prod_right (ν := volume)).measurable

/-- **Measurability (N1), the difference of heat averages**: for `r, R > 0` and `x, y`,
`a ↦ (φ_e ∗ Φ_r)(x) - (φ_e ∗ Φ_R)(y)` is almost everywhere measurable: almost surely it equals
a difference of two increments `gradHeatIncrement (∇φ_e)`, a measurable function of `a`. -/
theorem Corrector.aemeasurable_heatAverage_sub {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {P : Measure (CoefficientField d Λ)} {e : Vec d} (φ : Corrector P e) (x y : Vec d)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    AEMeasurable (fun a => (∫ z, heatKernel x r z * φ.potential a z) -
      ∫ z, heatKernel y R z * φ.potential a z) P := by
  set t₀ := min (r ^ 2) (R ^ 2) / 2 with ht₀
  have hr2 : 0 < r ^ 2 := by positivity
  have hR2 : 0 < R ^ 2 := by positivity
  have hm0 : 0 < min (r ^ 2) (R ^ 2) := lt_min hr2 hR2
  have ht₀0 : 0 < t₀ := by positivity
  have hr' : t₀ < r ^ 2 := by linarith [min_le_left (r ^ 2) (R ^ 2)]
  have hR' : t₀ < R ^ 2 := by linarith [min_le_right (r ^ 2) (R ^ 2)]
  have hM := measurable_gradHeatIncrement φ.measurable_grad t₀
  have hx : Measurable fun a : CoefficientField d Λ => (a, x) :=
    measurable_id.prodMk measurable_const
  have hy : Measurable fun a : CoefficientField d Λ => (a, y) :=
    measurable_id.prodMk measurable_const
  have h1 := (hM (r ^ 2)).comp hx
  have h2 := (hM (R ^ 2)).comp hy
  have h12 := (h1.sub h2).aemeasurable (μ := P)
  refine h12.congr ?_
  filter_upwards [φ.ae_heatCalculusData hΛ] with a H
  show gradHeatIncrement (φ.grad a) t₀ (r ^ 2) x - gradHeatIncrement (φ.grad a) t₀ (R ^ 2) y = _
  simp only [integral_heatKernel_mul_eq_heatSmooth]
  rw [← H.heatSmooth_sub_heatSmooth_eq ht₀0 hr' x, ← H.heatSmooth_sub_heatSmooth_eq ht₀0 hR' y]
  ring

/-! ## The oscillation on a ball -/

/-- If `u n → v` in `L²(μ)`, then `∫ (u n)² → ∫ v²`. -/
theorem tendsto_integral_sq_of_tendsto_eLpNorm_sub {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : ℕ → α → ℝ} {v : α → ℝ} (hu : ∀ n, MemLp (u n) 2 μ) (hv : MemLp v 2 μ)
    (h : Tendsto (fun n => eLpNorm (u n - v) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, u n x ^ 2 ∂μ) atTop (𝓝 (∫ x, v x ^ 2 ∂μ)) := by
  have hsq : ∀ {w : α → ℝ} (hw : MemLp w 2 μ), ∫ x, w x ^ 2 ∂μ = ‖hw.toLp w‖ ^ 2 := by
    intro w hw
    rw [Lp.norm_toLp, eLpNorm_two_eq_sqrt_integral hw, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]
  have e1 : (fun n => ∫ x, u n x ^ 2 ∂μ) = fun n => ‖(hu n).toLp (u n)‖ ^ 2 :=
    funext fun n => hsq (hu n)
  rw [e1, hsq hv]
  refine (tendsto_norm.comp ?_).pow 2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he : ∀ n, ‖(hu n).toLp (u n) - hv.toLp v‖ = (eLpNorm (u n - v) 2 μ).toReal := fun n => by
    rw [← MemLp.toLp_sub, Lp.norm_toLp]
  simp only [he]
  rw [← ENNReal.toReal_zero]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

namespace HeatCalculusData

variable {f : Vec d → ℝ} {g : Vec d → Vec d}

/-- `Φ(σ) ∗ f` is bounded on `B_ρ`, hence in `L²(B_ρ)`. -/
theorem memLp_heatSmooth_ball (H : HeatCalculusData f g) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : 0 < ρ) :
    MemLp (heatSmooth σ f) 2 (volume.restrict (ball 0 ρ)) := by
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) ρ)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top hρ)
  refine MemLp.of_bound (H.differentiable_heatSmooth hσ).continuous.aestronglyMeasurable
    ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (ρ ^ 2 / (4 * σ)) *
      ∫ y, euclideanHeatKernel (2 * σ) (0 - y) * |f y|) ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball_zero ρ)] with x hx
  have hx' : euclideanSq x ≤ ρ ^ 2 := by
    have h : euclideanNorm (x - 0) < ρ := hx
    rw [sub_zero] at h
    rw [euclideanSq_eq_euclideanNorm_sq]
    exact pow_le_pow_left₀ (euclideanNorm_nonneg' x) h.le 2
  rw [heatSmooth_eq_integral_sub, Real.norm_eq_abs, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun y => abs_nonneg _) ((H.integrable_abs (by positivity) 0).const_mul _)
    (Eventually.of_forall fun y => ?_))
  dsimp only
  rw [abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg hσ.le _)]
  have h := euclideanHeatKernel_add_le hσ (0 - y) x
  rw [show (0 : Vec d) - y + x = x - y by abel] at h
  have hexp : Real.exp (euclideanSq x / (4 * σ)) ≤ Real.exp (ρ ^ 2 / (4 * σ)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hx' (by positivity))
  calc euclideanHeatKernel σ (x - y) * |f y|
      ≤ ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (euclideanSq x / (4 * σ)) *
          euclideanHeatKernel (2 * σ) (0 - y)) * |f y| :=
        mul_le_mul_of_nonneg_right h (abs_nonneg _)
    _ ≤ ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (ρ ^ 2 / (4 * σ)) *
          euclideanHeatKernel (2 * σ) (0 - y)) * |f y| := by
        gcongr
        exact euclideanHeatKernel_nonneg (by positivity) _
    _ = _ := by ring

/-- **`Φ(s) ∗ f → f` in `L²(B_ρ)` as `s → 0`**: the part of `f` in `B_{ρ+1}` is in `L²`, where
the heat semigroup is continuous at time zero (`tendsto_eLpNorm_heatConv_sub`), and the part
outside `B_{ρ+1}` contributes at most `C e^{-1/(8s)}` to `Φ(s) ∗ f` on `B_ρ`. -/
theorem tendsto_eLpNorm_heatSmooth_sub (H : HeatCalculusData f g) {ρ : ℝ} (hρ : 0 < ρ)
    {s : ℕ → ℝ} (hs0 : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => heatSmooth (s n) f x - f x) 2
      (volume.restrict (ball 0 ρ))) atTop (𝓝 0) := by
  set B := ball (0 : Vec d) ρ with hB
  set B' := ball (0 : Vec d) (ρ + 1) with hB'
  have hfm := H.aestronglyMeasurable
  set f' := hfm.mk f with hf'
  have hf'm : StronglyMeasurable f' := hfm.stronglyMeasurable_mk
  have hff' : f =ᵐ[volume] f' := hfm.ae_eq_mk
  set χ := B'.indicator f' with hχ
  have hχm : Measurable χ := hf'm.measurable.indicator (measurableSet_ball_zero _)
  have hχL : MemLp χ 2 volume := (memLp_indicator_iff_restrict (measurableSet_ball_zero _)).mpr
    ((H.memLp_ball (ρ + 1) (by positivity)).ae_eq (ae_restrict_of_ae hff'))
  have hsw : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs (Eventually.of_forall hs0)
  have hA := (tendsto_eLpNorm_heatConv_sub hχm hχL).comp hsw
  have hf'i : ∀ σ : ℝ, 0 < σ → ∀ x : Vec d,
      Integrable (fun y => euclideanHeatKernel σ (x - y) * |f' y|) := fun σ hσ x =>
    (H.integrable_abs hσ x).congr (by filter_upwards [hff'] with y hy; rw [hy])
  have hχle : ∀ y, |χ y| ≤ |f' y| := fun y => by
    rw [hχ]
    by_cases hy : y ∈ B' <;> simp [hy]
  have hfinχ : ∫⁻ y, ENNReal.ofReal (expMask d 1 y * χ y ^ 2) < ⊤ := by
    refine lt_of_le_of_lt ?_ (H.lintegral_expMask_lt_top 1 one_pos)
    calc ∫⁻ y, ENNReal.ofReal (expMask d 1 y * χ y ^ 2)
        ≤ ∫⁻ y, ENNReal.ofReal (expMask d 1 y * f' y ^ 2) := by
          refine lintegral_mono fun y => ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left ?_ (expMask_pos one_pos y).le)
          rw [← sq_abs, ← sq_abs (f' y)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hχle y) 2
      _ = ∫⁻ y, ENNReal.ofReal (expMask d 1 y * f y ^ 2) :=
          lintegral_congr_ae (by filter_upwards [hff'] with y hy; rw [hy])
  have hconvχ : ∀ σ : ℝ, 0 < σ → Continuous (heatConv σ χ) := fun σ hσ => by
    rw [show heatConv σ χ = heatSmooth σ χ from
      funext fun x => (heatSmooth_eq_integral_sub σ χ x).symm]
    exact (QSH.differentiable_heatSmooth hσ one_pos hχm.aestronglyMeasurable hfinχ).continuous
  set C₁ : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) * (d.factorial : ℝ) * (8 / 1 ^ 2) ^ d *
    (8 * Real.pi) ^ ((d : ℝ) / 2) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set c₂ : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * C₁ *
    ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (ρ ^ 2 / 8)) with hc₂
  set K : ℝ := c₂ * ∫ y, euclideanHeatKernel 4 (0 - y) * |f' y| with hK
  -- the contribution of `f` outside `B_{ρ+1}`
  have htail : ∀ σ : ℝ, 0 < σ → σ ≤ 1 / 2 → ∀ x ∈ B,
      |heatSmooth σ f x - heatConv σ χ x| ≤ Real.exp (-1 / (8 * σ)) * K := by
    intro σ hσ hσ2 x hx
    have hx' : euclideanNorm x < ρ := by
      have h : euclideanNorm (x - 0) < ρ := hx
      rwa [sub_zero] at h
    have hKc : Continuous fun y : Vec d => euclideanHeatKernel σ (x - y) :=
      (continuous_euclideanHeatKernel σ).comp (continuous_const.sub continuous_id)
    have hfi' : Integrable (fun y => euclideanHeatKernel σ (x - y) * f' y) :=
      (hf'i σ hσ x).mono' (hKc.aestronglyMeasurable.mul hf'm.aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg hσ.le _)])
    have hχi : Integrable (fun y => euclideanHeatKernel σ (x - y) * χ y) :=
      (hf'i σ hσ x).mono' (hKc.aestronglyMeasurable.mul hχm.aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (euclideanHeatKernel_nonneg hσ.le _)]
          exact mul_le_mul_of_nonneg_left (hχle y) (euclideanHeatKernel_nonneg hσ.le _))
    have heq : heatSmooth σ f x - heatConv σ χ x =
        ∫ y, euclideanHeatKernel σ (x - y) * (f' y - χ y) := by
      have h1 : heatSmooth σ f x = ∫ y, euclideanHeatKernel σ (x - y) * f' y := by
        rw [heatSmooth_eq_integral_sub]
        exact integral_congr_ae (by filter_upwards [hff'] with y hy; rw [hy])
      rw [h1]
      unfold heatConv
      rw [← integral_sub hfi' hχi]
      congr 1
      funext y
      ring
    have hbd : ∀ y, ‖euclideanHeatKernel σ (x - y) * (f' y - χ y)‖ ≤
        Real.exp (-1 / (8 * σ)) * c₂ * (euclideanHeatKernel 4 (0 - y) * |f' y|) := by
      intro y
      by_cases hy : y ∈ B'
      · have h0 : f' y - χ y = 0 := by rw [hχ, Set.indicator_of_mem hy, sub_self]
        rw [h0, mul_zero, norm_zero]
        have := euclideanHeatKernel_nonneg (d := d) (by norm_num : (0 : ℝ) ≤ 4) (0 - y)
        positivity
      · have hχy : χ y = 0 := by rw [hχ, Set.indicator_of_notMem hy]
        rw [hχy, sub_zero, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (euclideanHeatKernel_nonneg hσ.le _)]
        have hy' : ρ + 1 ≤ euclideanNorm y := by
          have h : ¬ euclideanNorm (y - 0) < ρ + 1 := hy
          rw [sub_zero] at h
          exact not_lt.mp h
        have hxy : 1 ≤ euclideanNorm (x - y) := by
          have h := euclideanNorm_add_le (y - x) x
          rw [sub_add_cancel, euclideanNorm_sub_comm_weight] at h
          linarith
        have hsq : 1 ≤ euclideanSq (x - y) := by
          rw [euclideanSq_eq_euclideanNorm_sq]
          nlinarith
        have h2σ : 0 < 2 * σ := by positivity
        have e1 : euclideanHeatKernel σ (x - y) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) *
            Real.exp (-1 / (8 * σ)) * euclideanHeatKernel (2 * σ) (x - y) := by
          rw [euclideanHeatKernel_eq_two_mul hσ (x - y)]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)))
            (by positivity)) (euclideanHeatKernel_nonneg h2σ.le _)
        have e2 : euclideanHeatKernel (2 * σ) (x - y) ≤ C₁ * euclideanHeatKernel 2 (x - y) :=
          euclideanHeatKernel_le_mul_two_of_le h2σ (by linarith) one_pos hxy
        have e3 : euclideanHeatKernel 2 (x - y) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) *
            Real.exp (ρ ^ 2 / 8) * euclideanHeatKernel 4 (0 - y) := by
          have h := euclideanHeatKernel_add_le (t := 2) two_pos (0 - y) x
          rw [show (0 : Vec d) - y + x = x - y by abel,
            show (2 : ℝ) * 2 = 4 by norm_num, show (4 : ℝ) * 2 = 8 by norm_num] at h
          refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by norm_num))) (by positivity))
            (euclideanHeatKernel_nonneg (by norm_num) _))
          rw [euclideanSq_eq_euclideanNorm_sq]
          exact pow_le_pow_left₀ (euclideanNorm_nonneg' x) hx'.le 2
        have hall : euclideanHeatKernel σ (x - y) ≤
            Real.exp (-1 / (8 * σ)) * c₂ * euclideanHeatKernel 4 (0 - y) := by
          have hp : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-1 / (8 * σ)) := by positivity
          calc euclideanHeatKernel σ (x - y)
              ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-1 / (8 * σ)) *
                  euclideanHeatKernel (2 * σ) (x - y) := e1
            _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-1 / (8 * σ)) *
                  (C₁ * ((2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (ρ ^ 2 / 8) *
                    euclideanHeatKernel 4 (0 - y))) :=
                mul_le_mul_of_nonneg_left (e2.trans (mul_le_mul_of_nonneg_left e3 hC₁0)) hp
            _ = _ := by rw [hc₂]; ring
        calc euclideanHeatKernel σ (x - y) * |f' y|
            ≤ (Real.exp (-1 / (8 * σ)) * c₂ * euclideanHeatKernel 4 (0 - y)) * |f' y| :=
              mul_le_mul_of_nonneg_right hall (abs_nonneg _)
          _ = _ := by ring
    have hbi : Integrable (fun y => Real.exp (-1 / (8 * σ)) * c₂ *
        (euclideanHeatKernel 4 (0 - y) * |f' y|)) := (hf'i 4 (by norm_num) 0).const_mul _
    rw [heq, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hbi (Eventually.of_forall hbd)).trans_eq ?_
    rw [integral_const_mul, hK]
    ring
  -- the bound on `B_ρ`
  have hVfin : volume B ≠ ⊤ := volume_ball_ne_top hρ
  set V := volume B ^ ((2 : ℝ≥0∞).toReal⁻¹) with hV
  have hVtop : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hVfin
  have hbound : ∀ n, s n ≤ 1 / 2 →
      eLpNorm (fun x => heatSmooth (s n) f x - f x) 2 (volume.restrict B) ≤
        eLpNorm (fun x => heatConv (s n) χ x - χ x) 2 volume +
          V * ENNReal.ofReal (Real.exp (-1 / (8 * s n)) * K) := by
    intro n hn
    have hσ := hs0 n
    have hT : AEStronglyMeasurable (fun x => heatSmooth (s n) f x - heatConv (s n) χ x)
        (volume.restrict B) :=
      ((H.differentiable_heatSmooth hσ).continuous.sub (hconvχ _ hσ)).aestronglyMeasurable
    have hae : (fun x => heatSmooth (s n) f x - f x) =ᵐ[volume.restrict B]
        (fun x => heatConv (s n) χ x - χ x) +
          (fun x => heatSmooth (s n) f x - heatConv (s n) χ x) := by
      filter_upwards [ae_restrict_mem (measurableSet_ball_zero ρ), ae_restrict_of_ae hff']
        with x hx hfx
      have hxB' : x ∈ B' := by
        show euclideanNorm (x - 0) < ρ + 1
        have h : euclideanNorm (x - 0) < ρ := hx
        linarith
      rw [Pi.add_apply, hχ, Set.indicator_of_mem hxB', hfx]
      ring
    rw [eLpNorm_congr_ae hae]
    refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_)
    · exact eLpNorm_mono_measure _ Measure.restrict_le_self
    · have h := eLpNorm_le_of_ae_bound (p := 2) hT
        (C := Real.exp (-1 / (8 * s n)) * K) (by
          filter_upwards [ae_restrict_mem (measurableSet_ball_zero ρ)] with x hx
          rw [Real.norm_eq_abs]
          exact htail (s n) hσ hn x hx)
      rwa [Measure.restrict_apply_univ] at h
  have hexp : Tendsto (fun n => Real.exp (-1 / (8 * s n))) atTop (𝓝 0) := by
    have h8 : Tendsto (fun n => 8 * s n) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n => ?_)
      · simpa using hs.const_mul 8
      · have := hs0 n
        show (0 : ℝ) < 8 * s n
        positivity
    refine (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_inv_nhdsGT_zero.comp h8))).congr fun n => ?_
    simp only [Function.comp_apply, neg_div, one_div]
  have hupper : Tendsto (fun n => eLpNorm (fun x => heatConv (s n) χ x - χ x) 2 volume +
      V * ENNReal.ofReal (Real.exp (-1 / (8 * s n)) * K)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => ENNReal.ofReal (Real.exp (-1 / (8 * s n)) * K)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hexp.mul_const K)
    have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr hVtop)
    simpa using hA.add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [hs.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  exact hbound n hn

end HeatCalculusData

/-- **Measurability (N1), the oscillation on a ball**: for `r > 0`,
`a ↦ ⨍_{B_r} (φ_e - (φ_e ∗ Φ_r)(0))²` is almost everywhere measurable. Almost surely it is the
limit of `⨍_{B_r} (φ_e ∗ Φ(sₙ) - (φ_e ∗ Φ_r)(0))²`, `sₙ = r²/(n + 2) → 0` (`L²(B_r)`
convergence), and these are measurable functions of `a` through the increments
`gradHeatIncrement (∇φ_e)`. -/
theorem Corrector.aemeasurable_ballOscillation {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {P : Measure (CoefficientField d Λ)} {e : Vec d} (φ : Corrector P e) {r : ℝ} (hr : 0 < r) :
    AEMeasurable (fun a => ⨍ x in ball (0 : Vec d) r,
      (φ.potential a x - ∫ y, heatKernel 0 r y * φ.potential a y) ^ 2) P := by
  set s : ℕ → ℝ := fun n => r ^ 2 / ((n : ℝ) + 2) with hs
  have hr2 : 0 < r ^ 2 := by positivity
  have hs0 : ∀ n, 0 < s n := fun n => by
    show 0 < r ^ 2 / ((n : ℝ) + 2)
    positivity
  have hsle : ∀ n, s n ≤ r ^ 2 := fun n => div_le_self hr2.le (by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith)
  have hst : Tendsto s atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  set M : ℕ → CoefficientField d Λ × Vec d → ℝ := fun n p =>
    gradHeatIncrement (φ.grad p.1) (s n / 2) (s n) p.2 -
      gradHeatIncrement (φ.grad p.1) (s n / 2) (r ^ 2) 0 with hM
  have h0 : Measurable fun p : CoefficientField d Λ × Vec d => (p.1, (0 : Vec d)) :=
    measurable_fst.prodMk measurable_const
  have hMm : ∀ n, Measurable (M n) := by
    intro n
    have h1 : Measurable fun p : CoefficientField d Λ × Vec d =>
        gradHeatIncrement (φ.grad p.1) (s n / 2) (s n) p.2 :=
      measurable_gradHeatIncrement φ.measurable_grad (s n / 2) (s n)
    have h2 : Measurable fun p : CoefficientField d Λ × Vec d =>
        gradHeatIncrement (φ.grad p.1) (s n / 2) (r ^ 2) p.2 :=
      measurable_gradHeatIncrement φ.measurable_grad (s n / 2) (r ^ 2)
    have h2' := h2.comp h0
    have h12 := h1.sub h2'
    exact h12
  have hQm : ∀ n, Measurable (fun a => ⨍ x in ball (0 : Vec d) r, M n (a, x) ^ 2) := by
    intro n
    have hm : StronglyMeasurable (Function.uncurry fun (a : CoefficientField d Λ) (x : Vec d) =>
        M n (a, x) ^ 2) := ((hMm n).pow_const 2).stronglyMeasurable
    have e : (fun a => ⨍ x in ball (0 : Vec d) r, M n (a, x) ^ 2) = fun a =>
        (volume.real (ball (0 : Vec d) r))⁻¹ • ∫ x in ball (0 : Vec d) r, M n (a, x) ^ 2 := by
      funext a
      rw [setAverage_eq]
    rw [e]
    exact (hm.integral_prod_right (ν := volume.restrict (ball (0 : Vec d) r))).measurable.const_smul
      (volume.real (ball (0 : Vec d) r))⁻¹
  refine aemeasurable_of_tendsto_metrizable_ae' (fun n => (hQm n).aemeasurable) ?_
  filter_upwards [φ.ae_heatCalculusData hΛ] with a H
  set c := ∫ y, heatKernel 0 r y * φ.potential a y with hc
  have hMeq : ∀ n x, M n (a, x) = heatSmooth (s n) (φ.potential a) x - c := by
    intro n x
    have h1 : 0 < s n / 2 := by linarith [hs0 n]
    have h2 : s n / 2 < s n := by linarith [hs0 n]
    have h3 : s n / 2 < r ^ 2 := by linarith [hs0 n, hsle n]
    simp only [hM]
    rw [← H.heatSmooth_sub_heatSmooth_eq h1 h2 x, ← H.heatSmooth_sub_heatSmooth_eq h1 h3 0, hc,
      integral_heatKernel_mul_eq_heatSmooth]
    ring
  simp only [hMeq, setAverage_eq]
  refine Tendsto.const_smul ?_ _
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top hr)
  refine tendsto_integral_sq_of_tendsto_eLpNorm_sub
    (fun n => (H.memLp_heatSmooth_ball (hs0 n) hr).sub (memLp_const c))
    ((H.memLp_ball r hr).sub (memLp_const c)) ?_
  refine (H.tendsto_eLpNorm_heatSmooth_sub hr hs0 hst).congr fun n => ?_
  congr 1
  funext x
  simp only [Pi.sub_apply]
  ring

end QSH

end
