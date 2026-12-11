import QuantitativeStochasticHomogenization.Ch05.Sec05.GaussianTailEquation

/-!
# Theorem 5.32: the near and far parts of the Green kernel

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.32, (5.140) for `F_m` (AKM 15134-15137). Filled gap: (AKM 15134-15137) the
arguments apply to `F_m` with Gaussian tails.

With the fixed cutoff `ζ = WhiteNoise.unitCutoffBump d` (`ζ = 1` on `‖z‖ ≤ 1`, `ζ = 0` on
`‖z‖ ≥ 2`), a kernel `K` splits as `K = ζK + (1 - ζ)K` (`nearKernel`, `farKernel`). For `K`
smooth away from the origin, `(1 - ζ)K` is smooth, and the convolution
`x ↦ ∫ f(y) M(x - y) dy` of an integrable `f` with a smooth `M` with bounded derivative is
differentiable with the derivative on `M` (`hasFDerivAt_integral_mul_sub`).
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The near part `ζK` of a kernel. -/
def nearKernel (K : Vec d → ℝ) (z : Vec d) : ℝ := WhiteNoise.unitCutoffBump d z * K z

/-- The far part `(1 - ζ)K` of a kernel. -/
def farKernel (K : Vec d → ℝ) (z : Vec d) : ℝ := (1 - WhiteNoise.unitCutoffBump d z) * K z

theorem nearKernel_add_farKernel (K : Vec d → ℝ) (z : Vec d) :
    nearKernel K z + farKernel K z = K z := by
  unfold nearKernel farKernel
  ring

theorem unitCutoffBump_eq_one {z : Vec d} (hz : ‖z‖ ≤ 1) : WhiteNoise.unitCutoffBump d z = 1 :=
  (WhiteNoise.unitCutoffBump d).one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hz)

theorem unitCutoffBump_eq_zero {z : Vec d} (hz : 2 ≤ ‖z‖) : WhiteNoise.unitCutoffBump d z = 0 :=
  (WhiteNoise.unitCutoffBump d).zero_of_le_dist (by
    rw [dist_zero_right]
    exact hz)

theorem farKernel_eq_zero (K : Vec d → ℝ) {z : Vec d} (hz : ‖z‖ ≤ 1) : farKernel K z = 0 := by
  rw [farKernel, unitCutoffBump_eq_one hz, sub_self, zero_mul]

theorem nearKernel_eq_zero (K : Vec d → ℝ) {z : Vec d} (hz : 2 ≤ ‖z‖) : nearKernel K z = 0 := by
  rw [nearKernel, unitCutoffBump_eq_zero hz, zero_mul]

theorem farKernel_eq (K : Vec d → ℝ) {z : Vec d} (hz : 2 ≤ ‖z‖) : farKernel K z = K z := by
  rw [farKernel, unitCutoffBump_eq_zero hz, sub_zero, one_mul]

theorem abs_farKernel_le (K : Vec d → ℝ) (z : Vec d) : |farKernel K z| ≤ |K z| := by
  have h0 := (WhiteNoise.unitCutoffBump d).nonneg (x := z)
  have h1 := (WhiteNoise.unitCutoffBump d).le_one (x := z)
  rw [farKernel, abs_mul, abs_of_nonneg (by linarith)]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

theorem abs_nearKernel_le (K : Vec d → ℝ) (z : Vec d) : |nearKernel K z| ≤ |K z| := by
  have h0 := (WhiteNoise.unitCutoffBump d).nonneg (x := z)
  have h1 := (WhiteNoise.unitCutoffBump d).le_one (x := z)
  rw [nearKernel, abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_left (abs_nonneg _) h1

theorem IsRieszBounded.farKernel {K : Vec d → ℝ} (hK : IsRieszBounded K)
    (hm : Continuous (WhiteNoise.unitCutoffBump d : Vec d → ℝ)) :
    IsRieszBounded (QSH.farKernel K) := by
  obtain ⟨C, hC, hb⟩ := hK.2
  exact ⟨(continuous_const.sub hm).aestronglyMeasurable.mul hK.1, C, hC,
    hb.mono fun z hz => (abs_farKernel_le K z).trans hz⟩

theorem IsRieszBounded.nearKernel {K : Vec d → ℝ} (hK : IsRieszBounded K)
    (hm : Continuous (WhiteNoise.unitCutoffBump d : Vec d → ℝ)) :
    IsRieszBounded (QSH.nearKernel K) := by
  obtain ⟨C, hC, hb⟩ := hK.2
  exact ⟨hm.aestronglyMeasurable.mul hK.1, C, hC,
    hb.mono fun z hz => (abs_nearKernel_le K z).trans hz⟩

/-- `(1 - ζ)K` is smooth when `K` is smooth away from the origin. -/
theorem contDiff_farKernel {K : Vec d → ℝ} (hK : ContDiffOn ℝ ∞ K {0}ᶜ) :
    ContDiff ℝ ∞ (farKernel K) := by
  have hζ : ContDiff ℝ ∞ (WhiteNoise.unitCutoffBump d : Vec d → ℝ) :=
    (WhiteNoise.unitCutoffBump d).contDiff
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : ‖z‖ < 1
  · have h : farKernel K =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
      exact farKernel_eq_zero K (le_of_lt hw)
    exact contDiffAt_const.congr_of_eventuallyEq h
  · have hz0 : z ≠ 0 := fun h => hz (by rw [h, norm_zero]; exact one_pos)
    exact (contDiffAt_const.sub hζ.contDiffAt).mul
      (hK.contDiffAt (isOpen_compl_singleton.mem_nhds hz0))

/-- The convolution in the form `∫ M(y) f(x - y) dy = ∫ f(y) M(x - y) dy`. -/
theorem kernelConv_eq_integral_mul_sub (M f : Vec d → ℝ) (x : Vec d) :
    kernelConv M f x = ∫ y, f y * M (x - y) := by
  have h := integral_sub_left_eq_self (fun y => f y * M (x - y)) (volume : Measure (Vec d)) x
  simp only [sub_sub_cancel] at h
  rw [kernelConv, ← h]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

/-- **Differentiation under the integral, the derivative on the kernel**: for `f` integrable and
`M` of class `C¹` with `M` and `DM` bounded, `x ↦ ∫ f(y) M(x - y) dy` has derivative
`∫ f(y) DM(x₀ - y) dy`. -/
theorem hasFDerivAt_integral_mul_sub {M : Vec d → ℝ} (hM : ContDiff ℝ 1 M) {A B : ℝ}
    (hMb : ∀ z, |M z| ≤ A) (hDM : ∀ z, ‖fderiv ℝ M z‖ ≤ B) {f : Vec d → ℝ} (hf : Integrable f)
    (x₀ : Vec d) :
    HasFDerivAt (fun x => ∫ y, f y * M (x - y)) (∫ y, f y • fderiv ℝ M (x₀ - y)) x₀ := by
  have hMc : Continuous M := hM.continuous
  have hDMc : Continuous (fderiv ℝ M) := hM.continuous_fderiv one_ne_zero
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := fun x y => f y * M (x - y)) (F' := fun x y => f y • fderiv ℝ M (x - y))
    (bound := fun y => |f y| * B) (Metric.ball_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x =>
      hf.1.mul (hMc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine (hf.norm.mul_const A).mono'
      (hf.1.mul (hMc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hMb _) (abs_nonneg _)
  · exact hf.1.smul (hDMc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun y x _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hDM _) (abs_nonneg _)
  · exact hf.abs.mul_const B
  · refine Eventually.of_forall fun y x _ => ?_
    have h1 : HasFDerivAt (fun x => M (x - y)) (fderiv ℝ M (x - y)) x :=
      ((hM.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
    simpa using h1.const_mul (f y)

/-- `∂ₖ ∫ f(y) M(· - y) dy = ∫ f(y) ∂ₖM(· - y) dy`. -/
theorem coordinateDerivative_integral_mul_sub {M : Vec d → ℝ} (hM : ContDiff ℝ 1 M) {A B : ℝ}
    (hMb : ∀ z, |M z| ≤ A) (hDM : ∀ z, ‖fderiv ℝ M z‖ ≤ B) {f : Vec d → ℝ} (hf : Integrable f)
    (k : Fin d) (x : Vec d) :
    coordinateDerivative k (fun x => ∫ y, f y * M (x - y)) x =
      ∫ y, f y * coordinateDerivative k M (x - y) := by
  have hDMc : Continuous (fderiv ℝ M) := hM.continuous_fderiv one_ne_zero
  have hint : Integrable fun y => f y • fderiv ℝ M (x - y) := by
    refine (hf.abs.mul_const B).mono'
      (hf.1.smul (hDMc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hDM _) (abs_nonneg _)
  unfold coordinateDerivative
  rw [(hasFDerivAt_integral_mul_sub hM hMb hDM hf x).fderiv,
    ContinuousLinearMap.integral_apply hint]
  rfl

end QSH
