import QuantitativeStochasticHomogenization.Ch05.Sec05.GaussianTail

/-!
# Theorem 5.32: convolution of a Riesz-bounded kernel with a function of Gaussian decay

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.32 (AKM 15134-15137). Filled gap: (AKM 15134-15137) the arguments apply to
`F_m` with Gaussian tails. The potential `u = ∫ ∇Γ_ā(x - y)·F(y) dy` of (5.139) is, after the
change of variables `y ↦ x - y`, a sum of convolutions `x ↦ ∫ K(y) g(x - y) dy` of kernels with
`|K(z)| ≤ C|z|^{1-d}` and functions `g` of Gaussian decay. For such `g` the derivatives fall on
`g` (`coordinateDerivative_kernelConv`) and the convolution is smooth (`contDiff_kernelConv`).
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary Gaussian inequalities -/

theorem euclideanSq_add_le_gt (a b : Vec d) :
    euclideanSq (a + b) ≤ 2 * euclideanSq a + 2 * euclideanSq b := by
  unfold euclideanSq dot
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (a i - b i)]

theorem euclideanSq_sub_comm_gt (x y : Vec d) : euclideanSq (x - y) = euclideanSq (y - x) := by
  unfold euclideanSq dot
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

theorem continuous_exp_neg_euclideanSq_sub (x₀ : Vec d) (C : ℝ) :
    Continuous fun z : Vec d => Real.exp (-euclideanSq (x₀ - z) / C) :=
  ((continuous_euclideanSq_gt.comp (continuous_const.sub continuous_id)).neg.div_const C).rexp

/-- **Gaussian shift**: for `|x - x₀|² ≤ δ`, `e^{-|x - y|²/C} ≤ e^{δ/C} e^{-|x₀ - y|²/(2C)}`. -/
theorem exp_neg_euclideanSq_sub_le {C δ : ℝ} (hC : 0 < C) {x x₀ y : Vec d}
    (hx : euclideanSq (x - x₀) ≤ δ) :
    Real.exp (-euclideanSq (x - y) / C) ≤
      Real.exp (δ / C) * Real.exp (-euclideanSq (x₀ - y) / (2 * C)) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h := euclideanSq_add_le_gt (x₀ - x) (x - y)
  rw [show x₀ - x + (x - y) = x₀ - y by abel, euclideanSq_sub_comm_gt x₀ x] at h
  have e1 : -euclideanSq (x - y) / C = (-2 * euclideanSq (x - y)) / (2 * C) := by
    field_simp
  have e2 : δ / C + -euclideanSq (x₀ - y) / (2 * C) = (2 * δ - euclideanSq (x₀ - y)) / (2 * C) := by
    field_simp
    ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- `Dg(z) v = Σₖ vₖ ∂ₖ g(z)`. -/
theorem fderiv_apply_eq_sum_gt (g : Vec d → ℝ) (z v : Vec d) :
    fderiv ℝ g z v = ∑ k, v k * coordinateDerivative k g z := by
  have hv : v = ∑ k, v k • unitVector k := by
    funext i
    simp [unitVector, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, coordinateDerivative]

/-! ## Riesz-bounded kernels -/

/-- `K` is a.e. strongly measurable and `|K(z)| ≤ C |z|^{1-d}` almost everywhere. -/
def IsRieszBounded (K : Vec d → ℝ) : Prop :=
  AEStronglyMeasurable K volume ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ z ∂(volume : Measure (Vec d)), |K z| ≤ C * PDE.rieszKernelOne d z

/-- `|z|^{1-d} e^{-|x₀ - z|²/C}` is integrable: near the origin by the local integrability of the
Riesz kernel, and away from it because `|z|^{1-d} ≤ 1`. -/
theorem integrable_rieszKernelOne_mul_exp (hd : 0 < d) {C : ℝ} (hC : 0 < C) (x₀ : Vec d) :
    Integrable fun z : Vec d =>
      PDE.rieszKernelOne d z * Real.exp (-euclideanSq (x₀ - z) / C) := by
  have h1 : IntegrableOn (PDE.rieszKernelOne d) (PDE.euclideanBall (0 : Vec d) 1) :=
    PDE.integrableOn_euclideanBall_rieszKernelOne hd one_pos
  have hB : MeasurableSet (PDE.euclideanBall (0 : Vec d) 1) :=
    (PDE.isOpen_euclideanBall _ _).measurableSet
  have h2 : Integrable fun z : Vec d => Real.exp (-euclideanSq (x₀ - z) / C) :=
    (integrable_exp_neg_euclideanSq_div_gt (d := d) hC).comp_sub_left x₀
  have hR0 : ∀ z : Vec d, 0 ≤ PDE.rieszKernelOne d z := fun z => PDE.rieszKernelOne_nonneg z
  refine ((h1.integrable_indicator hB).add h2).mono'
    ((PDE.measurable_rieszKernelOne.mul
      (continuous_exp_neg_euclideanSq_sub x₀ C).measurable).aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  have he0 : 0 < Real.exp (-euclideanSq (x₀ - z) / C) := Real.exp_pos _
  have he1 : Real.exp (-euclideanSq (x₀ - z) / C) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div, neg_nonpos]
    exact div_nonneg (euclideanSq_nonneg_gt _) hC.le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hR0 z) he0.le), Pi.add_apply]
  by_cases hz : z ∈ PDE.euclideanBall (0 : Vec d) 1
  · rw [Set.indicator_of_mem hz]
    nlinarith [hR0 z]
  · rw [Set.indicator_of_notMem hz, zero_add]
    have hz1 : 1 ≤ PDE.vecEuclideanNorm z := by
      by_contra h
      exact hz ((PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt one_pos).2
        (by simpa using lt_of_not_ge h))
    have hR1 : PDE.rieszKernelOne d z ≤ 1 := by
      unfold PDE.rieszKernelOne
      refine Real.rpow_le_one_of_one_le_of_nonpos hz1 ?_
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    nlinarith

/-- The convolution `x ↦ ∫ K(y) g(x - y) dy`. -/
def kernelConv (K g : Vec d → ℝ) (x : Vec d) : ℝ := ∫ y, K y * g (x - y)

section KernelConv

variable {K : Vec d → ℝ} (hd : 0 < d) (hK : IsRieszBounded K)
include hd hK

/-- `|K(y)| B e^{-|x₀ - y|²/C}` is integrable. -/
theorem integrable_abs_kernel_mul_exp {B C : ℝ} (hC : 0 < C) (x₀ : Vec d) :
    Integrable fun y => |K y| * (B * Real.exp (-euclideanSq (x₀ - y) / C)) := by
  obtain ⟨CK, hCK, hKb⟩ := hK.2
  have hI := ((integrable_rieszKernelOne_mul_exp hd hC x₀).const_mul (CK * |B|))
  refine hI.mono' (hK.1.norm.mul
    ((continuous_exp_neg_euclideanSq_sub x₀ C).const_mul B).aestronglyMeasurable) ?_
  filter_upwards [hKb] with y hy
  rw [norm_mul, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have he := (Real.exp_pos (-euclideanSq (x₀ - y) / C)).le
  calc |K y| * (|B| * Real.exp (-euclideanSq (x₀ - y) / C))
      ≤ CK * PDE.rieszKernelOne d y * (|B| * Real.exp (-euclideanSq (x₀ - y) / C)) :=
        mul_le_mul_of_nonneg_right hy (by positivity)
    _ = _ := by ring

theorem integrable_kernel_mul_sub {g : Vec d → ℝ} (hg : HasGaussianDecay g) (x : Vec d) :
    Integrable fun y => K y * g (x - y) := by
  obtain ⟨C, hC, hb⟩ := hg.exists_abs_le
  refine (integrable_abs_kernel_mul_exp hd hK (B := C) hC x).mono'
    (hK.1.mul (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hb (x - y)) (abs_nonneg _)

omit hd hK in
/-- A Gaussian bound for `‖Dg‖`, from the bounds of the first coordinate derivatives. -/
private theorem exists_norm_fderiv_le {g : Vec d → ℝ} (hg : HasGaussianDecay g) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, ‖fderiv ℝ g z‖ ≤ C * Real.exp (-euclideanSq z / C) := by
  have h := fun k : Fin d => hg.2 [k]
  choose C hC hb using h
  refine ⟨∑ k, C k + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ => (hC k).le) one_pos,
    fun z => (norm_clm_le_sum_coordinate _).trans ?_⟩
  have hle : ∀ k, C k ≤ ∑ j, C j + 1 := fun k => by
    linarith [Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_univ k)]
  calc ∑ k, |fderiv ℝ g z (unitVector k)| ≤ ∑ k, C k * Real.exp (-euclideanSq z / (∑ j, C j + 1)) :=
        Finset.sum_le_sum fun k _ => (by simpa [coordinateDerivative] using hb k z :
          |fderiv ℝ g z (unitVector k)| ≤ _).trans
          (mul_le_mul_of_nonneg_left (exp_neg_euclideanSq_div_mono (hC k) (hle k) z) (hC k).le)
    _ ≤ (∑ k, C k + 1) * Real.exp (-euclideanSq z / (∑ j, C j + 1)) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- **Differentiation under the integral**, the derivative falling on `g`. -/
theorem hasFDerivAt_kernelConv {g : Vec d → ℝ} (hg : HasGaussianDecay g) (x₀ : Vec d) :
    HasFDerivAt (kernelConv K g) (∫ y, K y • fderiv ℝ g (x₀ - y)) x₀ := by
  obtain ⟨C, hC, hb⟩ := exists_norm_fderiv_le hg
  have hg1 : ContDiff ℝ 1 g := hg.1.of_le (by simp)
  have hgd : Continuous (fderiv ℝ g) := hg1.continuous_fderiv one_ne_zero
  have hshift : ∀ x ∈ Metric.ball x₀ 1, ∀ y,
      ‖fderiv ℝ g (x - y)‖ ≤ C * Real.exp ((d : ℝ) / C) *
        Real.exp (-euclideanSq (x₀ - y) / (2 * C)) := by
    intro x hx y
    have hδ : euclideanSq (x - x₀) ≤ d := by
      refine (euclideanSq_le_card_mul_norm_sq _).trans ?_
      have : ‖x - x₀‖ < 1 := by rwa [← dist_eq_norm]
      have h0 := norm_nonneg (x - x₀)
      have : ‖x - x₀‖ ^ 2 ≤ 1 := by nlinarith
      nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    refine (hb (x - y)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (exp_neg_euclideanSq_sub_le hC hδ) hC.le
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := fun x y => K y * g (x - y)) (F' := fun x y => K y • fderiv ℝ g (x - y))
    (bound := fun y => |K y| * (C * Real.exp ((d : ℝ) / C) *
      Real.exp (-euclideanSq (x₀ - y) / (2 * C))))
    (Metric.ball_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun x =>
      hK.1.mul (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact integrable_kernel_mul_sub hd hK hg x₀
  · exact hK.1.smul (hgd.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine Eventually.of_forall fun y x hx => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hshift x hx y) (abs_nonneg _)
  · exact integrable_abs_kernel_mul_exp hd hK (by positivity) x₀
  · refine Eventually.of_forall fun y x _ => ?_
    have h1 : HasFDerivAt (fun x => g (x - y)) (fderiv ℝ g (x - y)) x :=
      ((hg1.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
    simpa using h1.const_mul (K y)

/-- **`∂ₖ (K ∗ g) = K ∗ ∂ₖ g`.** -/
theorem coordinateDerivative_kernelConv {g : Vec d → ℝ} (hg : HasGaussianDecay g) (k : Fin d) :
    coordinateDerivative k (kernelConv K g) = kernelConv K (coordinateDerivative k g) := by
  funext x₀
  obtain ⟨C, hC, hb⟩ := exists_norm_fderiv_le hg
  have hgd : Continuous (fderiv ℝ g) := (hg.1.of_le (by simp) : ContDiff ℝ 1 g).continuous_fderiv
    one_ne_zero
  have hint : Integrable fun y => K y • fderiv ℝ g (x₀ - y) := by
    refine (integrable_abs_kernel_mul_exp hd hK (B := C) hC x₀).mono'
      (hK.1.smul (hgd.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((hb (x₀ - y)).trans (le_of_eq ?_)) (abs_nonneg _)
    rw [euclideanSq_sub_comm_gt]
  unfold coordinateDerivative
  rw [(hasFDerivAt_kernelConv hd hK hg x₀).fderiv, ContinuousLinearMap.integral_apply hint]
  rfl

/-- `D(K ∗ g)(x) = Σₖ (K ∗ ∂ₖ g)(x) dxₖ`. -/
theorem fderiv_kernelConv_eq {g : Vec d → ℝ} (hg : HasGaussianDecay g) (x : Vec d) :
    fderiv ℝ (kernelConv K g) x = ∑ k, kernelConv K (coordinateDerivative k g) x •
      (ContinuousLinearMap.proj k : Vec d →L[ℝ] ℝ) := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [fderiv_apply_eq_sum_gt]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coordinateDerivative_kernelConv hd hK hg k, mul_comm]

/-- **`K ∗ g` is smooth** for `g` of Gaussian decay: by induction on the order, since
`D(K ∗ g) = Σₖ (K ∗ ∂ₖ g) dxₖ` and every `∂ₖ g` has Gaussian decay. -/
theorem contDiff_kernelConv {g : Vec d → ℝ} (hg : HasGaussianDecay g) :
    ContDiff ℝ ∞ (kernelConv K g) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing g with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x =>
      (hasFDerivAt_kernelConv hd hK hg x).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun x => ∑ k, kernelConv K (coordinateDerivative k g) x •
      (ContinuousLinearMap.proj k : Vec d →L[ℝ] ℝ), ?_, fun x => ?_⟩
    · exact ContDiff.sum fun k _ => (ih (hg.coordinateDerivative k)).smul contDiff_const
    · show HasFDerivAt (kernelConv K g) (∑ k, kernelConv K (coordinateDerivative k g) x •
        (ContinuousLinearMap.proj k : Vec d →L[ℝ] ℝ)) x
      rw [← fderiv_kernelConv_eq hd hK hg x]
      exact (hasFDerivAt_kernelConv hd hK hg x).differentiableAt.hasFDerivAt

end KernelConv

end QSH
