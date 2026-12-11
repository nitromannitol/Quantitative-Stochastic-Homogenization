import QuantitativeStochasticHomogenization.Ch05.Sec05.GaussianTailMoment

/-!
# Theorem 5.32: decay of the potential of a field with Gaussian tails, (5.140) for `F_m`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.32 (AKM 15134-15137): "the decomposition (5.139) with `F` replaced by `F_m`,
and the estimate (5.140), remain valid". Filled gap: (AKM 15134-15137) the arguments apply to
`F_m` with Gaussian tails.

For `F` with Gaussian tails and `u = u^ā_F`, with `|·|` the Euclidean norm:
* `|u(x)| ≤ C|x|^{1-d}` and `|∂ₖu(x)| ≤ C|x|^{-d}` for large `|x|`;
* if `∫ F = 0`, (5.140): `|u(x)| ≤ C|x|^{-d}` and `|∂ₖu(x)| ≤ C|x|^{-d-1}`.
Write `∂ᵢΓ_ā = ζ∂ᵢΓ_ā + (1-ζ)∂ᵢΓ_ā`. The near part of `u(x)` and `∂ₖu(x)` only sees `F` and `∂ₖF`
on `B_{2(d+1)}(x)`, where they are `O(e^{-|x|²/(4C)})`. The far part is
`∫ Fᵢ(y) Lᵢ(x - y) dy`, where `Lᵢ` is `(1-ζ)∂ᵢΓ_ā` or `∂ₖ((1-ζ)∂ᵢΓ_ā)`: a smooth bounded kernel,
homogeneous of degree `1 - d` or `-d` for `|z| ≥ 3(d+1)`. The monopole and dipole bounds
(`exists_abs_integral_mul_sub_le`, `exists_abs_integral_mul_sub_le_of_integral_eq_zero`) apply.
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology Nat

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A continuous function with `|L(z)| ≤ B|z|^β` for `|z| ≥ ρ₀` (`β ≤ 0`, `ρ₀ ≥ 1`) is bounded. -/
theorem exists_abs_le_of_continuous_of_decay {L : Vec d → ℝ} (hL : Continuous L) {B β ρ₀ : ℝ}
    (hB : 0 ≤ B) (hβ : β ≤ 0) (hρ₀ : 1 ≤ ρ₀)
    (hLb : ∀ z, ρ₀ ≤ euclideanNorm z → |L z| ≤ B * euclideanNorm z ^ β) :
    ∃ A : ℝ, ∀ z, |L z| ≤ A := by
  obtain ⟨A₀, hA₀⟩ := (isCompact_closedBall (0 : Vec d) ρ₀).exists_bound_of_continuousOn
    hL.continuousOn
  refine ⟨max A₀ B, fun z => ?_⟩
  by_cases hz : ρ₀ ≤ euclideanNorm z
  · refine (hLb z hz).trans ((mul_le_of_le_one_right hB ?_).trans (le_max_right _ _))
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hβ
  · have hz' : z ∈ Metric.closedBall (0 : Vec d) ρ₀ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_euclideanNorm z).trans (le_of_lt (lt_of_not_ge hz))
    exact ((Real.norm_eq_abs _).symm.le.trans (hA₀ z hz')).trans (le_max_left _ _)

/-- `‖z‖ ≥ |z|/(d + 1)`, so `|z| ≥ 3(d + 1)` gives `‖z‖ ≥ 3`. -/
theorem three_le_norm_of_le_euclideanNorm {z : Vec d}
    (hz : 3 * ((d : ℝ) + 1) ≤ euclideanNorm z) : 3 ≤ ‖z‖ := by
  have h := WhiteNoise.euclideanNorm_le_succ_mul_norm z
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  by_contra hlt
  have : ((d : ℝ) + 1) * ‖z‖ < ((d : ℝ) + 1) * 3 :=
    mul_lt_mul_of_pos_left (lt_of_not_ge hlt) hd1
  linarith

/-- The far kernel agrees with `K` near every `z` with `|z| ≥ 3(d + 1)`. -/
theorem farKernel_eventuallyEq (K : Vec d → ℝ) {z : Vec d}
    (hz : 3 * ((d : ℝ) + 1) ≤ euclideanNorm z) : farKernel K =ᶠ[𝓝 z] K := by
  have h3 := three_le_norm_of_le_euclideanNorm hz
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
    (show (2 : ℝ) < ‖z‖ by linarith)] with w hw
  exact farKernel_eq K (le_of_lt hw)

theorem euclideanNorm_zero_gt : euclideanNorm (0 : Vec d) = 0 := by
  unfold euclideanNorm euclideanSq dot
  simp

theorem ne_zero_of_le_euclideanNorm {z : Vec d} {ρ : ℝ} (hρ : 0 < ρ) (hz : ρ ≤ euclideanNorm z) :
    z ≠ 0 := by
  rintro rfl
  rw [euclideanNorm_zero_gt] at hz
  linarith

/-! ### Kernels homogeneous far from the origin -/

/-- `L` is smooth and agrees, near every `z` with `|z| ≥ 3(d + 1)`, with a kernel homogeneous of
degree `α`. -/
def IsFarHomogeneous (L : Vec d → ℝ) (α : ℝ) : Prop :=
  ContDiff ℝ ∞ L ∧ ∃ K : Vec d → ℝ, WhiteNoise.IsHomogeneousKernel K α ∧
    ∀ z : Vec d, 3 * ((d : ℝ) + 1) ≤ euclideanNorm z → L =ᶠ[𝓝 z] K

theorem isFarHomogeneous_farKernel {K : Vec d → ℝ} {α : ℝ}
    (hK : WhiteNoise.IsHomogeneousKernel K α) : IsFarHomogeneous (farKernel K) α :=
  ⟨contDiff_farKernel hK.1, K, hK, fun _ hz => farKernel_eventuallyEq K hz⟩

theorem IsFarHomogeneous.coordDeriv {L : Vec d → ℝ} {α : ℝ} (hL : IsFarHomogeneous L α)
    (k : Fin d) : IsFarHomogeneous (coordinateDerivative k L) (α - 1) := by
  obtain ⟨hc, K, hK, hLK⟩ := hL
  refine ⟨contDiff_coordinateDerivative hc k, coordinateDerivative k K,
    hK.coordinateDerivative k, fun z hz => ?_⟩
  filter_upwards [(hLK z hz).eventuallyEq_nhds] with y hy
  show fderiv ℝ L y (unitVector k) = fderiv ℝ K y (unitVector k)
  rw [hy.fderiv_eq]

private theorem three_succ_pos : (0 : ℝ) < 3 * ((d : ℝ) + 1) := by positivity

private theorem one_le_three_succ : (1 : ℝ) ≤ 3 * ((d : ℝ) + 1) := by
  have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  linarith

/-- The bounds of a kernel homogeneous far from the origin: bounded with bounded derivative,
`|L(z)| ≤ B|z|^α` and `‖DL(z)‖ ≤ B|z|^{α-1}` for `|z| ≥ 3(d + 1)`. -/
theorem IsFarHomogeneous.bounds {L : Vec d → ℝ} {α : ℝ} (hL : IsFarHomogeneous L α)
    (hα : α ≤ 0) :
    ∃ A B : ℝ, 0 ≤ B ∧ (∀ z, |L z| ≤ A) ∧ (∀ z, ‖fderiv ℝ L z‖ ≤ A) ∧
      (∀ z, 3 * ((d : ℝ) + 1) ≤ euclideanNorm z → |L z| ≤ B * euclideanNorm z ^ α) ∧
      (∀ z, 3 * ((d : ℝ) + 1) ≤ euclideanNorm z →
        DifferentiableAt ℝ L z ∧ ‖fderiv ℝ L z‖ ≤ B * euclideanNorm z ^ (α - 1)) := by
  obtain ⟨hc, K, hK, hLK⟩ := hL
  obtain ⟨B₀, hB₀, hb₀⟩ := WhiteNoise.exists_abs_le_rpow_of_homogeneous hK.1.continuousOn hK.2
  have hj := fun j : Fin d => WhiteNoise.exists_abs_le_rpow_of_homogeneous
    (hK.coordinateDerivative j).1.continuousOn (hK.coordinateDerivative j).2
  choose Bj hBj hbj using hj
  set B : ℝ := B₀ + ∑ j, Bj j with hBdef
  have hBj0 : 0 ≤ ∑ j, Bj j := Finset.sum_nonneg fun j _ => hBj j
  have hB : 0 ≤ B := add_nonneg hB₀ hBj0
  have hval : ∀ z, 3 * ((d : ℝ) + 1) ≤ euclideanNorm z → |L z| ≤ B * euclideanNorm z ^ α := by
    intro z hz
    have hz0 := ne_zero_of_le_euclideanNorm three_succ_pos hz
    rw [(hLK z hz).eq_of_nhds]
    refine (hb₀ z hz0).trans (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
  have hder : ∀ z, 3 * ((d : ℝ) + 1) ≤ euclideanNorm z →
      DifferentiableAt ℝ L z ∧ ‖fderiv ℝ L z‖ ≤ B * euclideanNorm z ^ (α - 1) := by
    intro z hz
    have hz0 := ne_zero_of_le_euclideanNorm three_succ_pos hz
    have hp : 0 ≤ euclideanNorm z ^ (α - 1) := Real.rpow_nonneg (Real.sqrt_nonneg _) _
    refine ⟨(hc.differentiable (by simp)) z, ?_⟩
    rw [(hLK z hz).fderiv_eq]
    refine (norm_clm_le_sum_coordinate _).trans ?_
    calc ∑ j, |fderiv ℝ K z (unitVector j)| ≤ ∑ j, Bj j * euclideanNorm z ^ (α - 1) :=
          Finset.sum_le_sum fun j _ => hbj j z hz0
      _ = (∑ j, Bj j) * euclideanNorm z ^ (α - 1) := by rw [Finset.sum_mul]
      _ ≤ B * euclideanNorm z ^ (α - 1) := mul_le_mul_of_nonneg_right (by linarith) hp
  obtain ⟨A₁, hA₁⟩ := exists_abs_le_of_continuous_of_decay hc.continuous hB hα
    one_le_three_succ hval
  have hDc : Continuous fun z => ‖fderiv ℝ L z‖ := (hc.continuous_fderiv (by simp)).norm
  obtain ⟨A₂, hA₂⟩ := exists_abs_le_of_continuous_of_decay (β := α - 1) hDc hB (by linarith)
    one_le_three_succ fun z hz => by simp only [abs_norm]; exact (hder z hz).2
  refine ⟨max A₁ A₂, B, hB, fun z => (hA₁ z).trans (le_max_left _ _),
    fun z => ?_, hval, hder⟩
  have := hA₂ z
  simp only [abs_norm] at this
  exact this.trans (le_max_right _ _)

/-- **Far part, monopole**: `|∫ f(y) L(x - y) dy| ≤ C'|x|^α` for `|x| ≥ 6(d + 1)`. -/
theorem IsFarHomogeneous.exists_abs_integral_le {L : Vec d → ℝ} {α : ℝ}
    (hL : IsFarHomogeneous L α) (hα : α ≤ 0) (hαd : -(2 * ((d : ℝ) + 1)) ≤ α)
    {f : Vec d → ℝ} {C : ℝ} (hC : 0 < C) (hf : ∀ y, |f y| ≤ C * Real.exp (-euclideanSq y / C)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x : Vec d, 6 * ((d : ℝ) + 1) ≤ euclideanNorm x →
      |∫ y, f y * L (x - y)| ≤ C' * euclideanNorm x ^ α := by
  obtain ⟨A, B, hB, hLA, -, hLb, -⟩ := hL.bounds hα
  obtain ⟨C', hC', h⟩ := exists_abs_integral_mul_sub_le hB hα hαd one_le_three_succ hLA hLb hC hf
  exact ⟨C', hC', fun x hx => h x (by linarith)⟩

/-- **Far part, dipole**: for `∫ f = 0`, `|∫ f(y) L(x - y) dy| ≤ C'|x|^{α-1}` for
`|x| ≥ 6(d + 1)`. -/
theorem IsFarHomogeneous.exists_abs_integral_le_of_integral_eq_zero {L : Vec d → ℝ} {α : ℝ}
    (hL : IsFarHomogeneous L α) (hα : α ≤ 0) (hαd : -(2 * ((d : ℝ) + 1)) ≤ α - 1)
    {f : Vec d → ℝ} (hfc : Continuous f) {C : ℝ} (hC : 0 < C)
    (hf : ∀ y, |f y| ≤ C * Real.exp (-euclideanSq y / C)) (hmean : ∫ y, f y = 0) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x : Vec d, 6 * ((d : ℝ) + 1) ≤ euclideanNorm x →
      |∫ y, f y * L (x - y)| ≤ C' * euclideanNorm x ^ (α - 1) := by
  obtain ⟨A, B, hB, hLA, -, -, hLd⟩ := hL.bounds hα
  obtain ⟨C', hC', h⟩ := exists_abs_integral_mul_sub_le_of_integral_eq_zero hL.1.continuous hB hα
    hαd one_le_three_succ hLA hLd hfc hC hf hmean
  exact ⟨C', hC', fun x hx => h x (by linarith)⟩

/-- **Near part**: `ζK` vanishes off `‖y‖ < 2`, so for `|x| ≥ 4(d + 1)` the convolution of `ζK`
with a function of Gaussian decay is `O(e^{-|x|²/(8C)}) = O(|x|^β)`. -/
theorem exists_abs_kernelConv_nearKernel_le (hd : 0 < d) {K : Vec d → ℝ} (hK : IsRieszBounded K)
    {β : ℝ} (hβ : -(2 * ((d : ℝ) + 1)) ≤ β) {g : Vec d → ℝ} {C : ℝ} (hC : 0 < C)
    (hg : ∀ y, |g y| ≤ C * Real.exp (-euclideanSq y / C)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ x : Vec d, 4 * ((d : ℝ) + 1) ≤ euclideanNorm x →
      |kernelConv (nearKernel K) g x| ≤ C' * euclideanNorm x ^ β := by
  have hN := hK.nearKernel (WhiteNoise.unitCutoffBump d).continuous
  set B : ℝ := Real.exp (4 * ((d : ℝ) + 1) ^ 2) with hBdef
  have hI := integrable_abs_kernel_mul_exp hd hN (B := B) one_pos (0 : Vec d)
  set I : ℝ := ∫ y, |nearKernel K y| * (B * Real.exp (-euclideanSq (0 - y) / 1)) with hIdef
  have hI0 : 0 ≤ I := integral_nonneg fun y => by positivity
  set c : ℝ := C * ((d + 1)! * (8 * C) ^ (d + 1)) with hc
  refine ⟨I * c, by positivity, fun x hx => ?_⟩
  have hx1 : 1 ≤ euclideanNorm x := by linarith
  have hpt : ∀ y, ‖nearKernel K y * g (x - y)‖ ≤
      |nearKernel K y| * (B * Real.exp (-euclideanSq (0 - y) / 1)) *
        (C * Real.exp (-(euclideanNorm x ^ 2 / (8 * C)))) := by
    intro y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hy0 : nearKernel K y = 0
    · rw [hy0, abs_zero, zero_mul, zero_mul, zero_mul]
    have hy2 : ‖y‖ < 2 := by
      by_contra h
      exact hy0 (nearKernel_eq_zero K (le_of_not_gt h))
    have hyE : euclideanNorm y < 2 * ((d : ℝ) + 1) := by
      have := WhiteNoise.euclideanNorm_le_succ_mul_norm y
      nlinarith [norm_nonneg y]
    have hyE0 : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
    -- `1 ≤ B e^{-|y|²}`
    have h1 : 1 ≤ B * Real.exp (-euclideanSq (0 - y) / 1) := by
      rw [hBdef, ← Real.exp_add, Real.one_le_exp_iff, euclideanSq_sub_comm_gt,
        sub_zero, ← euclideanNorm_sq_eq_gt, div_one]
      nlinarith
    -- `|g(x - y)| ≤ C e^{-|x|²/(8C)}`
    have h2 : |g (x - y)| ≤ C * Real.exp (-(euclideanNorm x ^ 2 / (8 * C))) := by
      refine (hg _).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
      rw [Real.exp_le_exp, neg_div, neg_le_neg_iff, ← euclideanNorm_sq_eq_gt]
      have hxy : euclideanNorm x / 2 ≤ euclideanNorm (x - y) := by
        linarith [euclideanNorm_sub_ge_gt x y]
      have hsq : (euclideanNorm x / 2) ^ 2 ≤ euclideanNorm (x - y) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) zero_le_two) hxy 2
      rw [div_le_div_iff₀ (by positivity) hC]
      nlinarith [mul_le_mul_of_nonneg_left hsq hC.le, sq_nonneg (euclideanNorm x)]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |g (x - y)| ≤ 1 * (C * Real.exp (-(euclideanNorm x ^ 2 / (8 * C)))) := by
          rw [one_mul]; exact h2
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hp := exp_neg_sq_div_le_rpow (d := d) hC hx1 hβ
  unfold kernelConv
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hI.mul_const _) (Eventually.of_forall hpt)).trans ?_
  rw [integral_mul_const, ← hIdef]
  calc I * (C * Real.exp (-(euclideanNorm x ^ 2 / (8 * C))))
      ≤ I * (C * ((d + 1)! * (8 * C) ^ (d + 1) * euclideanNorm x ^ β)) := by gcongr
    _ = I * c * euclideanNorm x ^ β := by rw [hc]; ring

/-- Bounds `C|x|^β` on `|x| ≥ 6(d + 1)` for the near and far parts give one for `Σᵢ (Nᵢ + Fᵢ)`. -/
theorem exists_abs_sum_add_le {β : ℝ} {N Fa : Fin d → Vec d → ℝ}
    (hn : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec d, 6 * ((d : ℝ) + 1) ≤ euclideanNorm x →
      |N i x| ≤ C * euclideanNorm x ^ β)
    (hf : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec d, 6 * ((d : ℝ) + 1) ≤ euclideanNorm x →
      |Fa i x| ≤ C * euclideanNorm x ^ β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec d, 6 * ((d : ℝ) + 1) ≤ euclideanNorm x →
      |∑ i, (N i x + Fa i x)| ≤ C * euclideanNorm x ^ β := by
  choose Cn hCn hbn using hn
  choose Cf hCf hbf using hf
  refine ⟨∑ i, (Cn i + Cf i), Finset.sum_nonneg fun i _ => add_nonneg (hCn i) (hCf i),
    fun x hx => ?_⟩
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hbn i x hx) (hbf i x hx))

section Potential

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))
include hd hsym ha

theorem isFarHomogeneous_farKernel_greenGradientKernel (i : Fin d) :
    IsFarHomogeneous (farKernel (WhiteNoise.greenGradientKernel a i)) ((1 : ℝ) - d) :=
  isFarHomogeneous_farKernel (WhiteNoise.isHomogeneousKernel_greenGradientKernel hd hsym ha i)

/-- `u_F = Σᵢ (ζ∂ᵢΓ_ā ∗ Fᵢ + (1 - ζ)∂ᵢΓ_ā ∗ Fᵢ)`. -/
theorem constantCoefficientPotential_eq_near_add_far {F : Vec d → Vec d}
    (hF : HasGaussianTail F) :
    WhiteNoise.constantCoefficientPotential a F = fun x => ∑ i,
      (kernelConv (nearKernel (WhiteNoise.greenGradientKernel a i)) (fun y => F y i) x +
        kernelConv (farKernel (WhiteNoise.greenGradientKernel a i)) (fun y => F y i) x) := by
  rw [constantCoefficientPotential_eq_sum_kernelConv hd hsym ha hF]
  funext x
  refine Finset.sum_congr rfl fun i _ => ?_
  have hG := isRieszBounded_greenGradientKernel hd hsym ha i
  have hc := (WhiteNoise.unitCutoffBump d).continuous
  have h1 := integrable_kernel_mul_sub hd (hG.nearKernel hc) (hF i) x
  have h2 := integrable_kernel_mul_sub hd (hG.farKernel hc) (hF i) x
  simp only [kernelConv]
  rw [← integral_add h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [← add_mul, nearKernel_add_farKernel]

/-- `∂ₖu_F(x) = Σᵢ (ζ∂ᵢΓ_ā ∗ ∂ₖFᵢ(x) + ∫ Fᵢ(y) ∂ₖ((1 - ζ)∂ᵢΓ_ā)(x - y) dy)`: the derivative falls
on `F` in the near part and on the kernel in the far part. -/
theorem coordinateDerivative_constantCoefficientPotential_eq_near_add_far {F : Vec d → Vec d}
    (hF : HasGaussianTail F) (k : Fin d) (x : Vec d) :
    coordinateDerivative k (WhiteNoise.constantCoefficientPotential a F) x = ∑ i,
      (kernelConv (nearKernel (WhiteNoise.greenGradientKernel a i))
          (coordinateDerivative k fun y => F y i) x +
        ∫ y, F y i * coordinateDerivative k (farKernel (WhiteNoise.greenGradientKernel a i))
          (x - y)) := by
  have hc := (WhiteNoise.unitCutoffBump d).continuous
  have hα : (1 : ℝ) - d ≤ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hN := fun i => (isRieszBounded_greenGradientKernel hd hsym ha i).nearKernel hc
  have hR := fun i => (isRieszBounded_greenGradientKernel hd hsym ha i).farKernel hc
  rw [constantCoefficientPotential_eq_near_add_far hd hsym ha hF,
    coordinateDerivative_finsetSum _ (fun i _ =>
      (contDiff_kernelConv hd (hN i) (hF i)).add (contDiff_kernelConv hd (hR i) (hF i))) k]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hL := isFarHomogeneous_farKernel_greenGradientKernel hd hsym ha i
  obtain ⟨A, B, -, hLA, hDA, -, -⟩ := hL.bounds hα
  have hL1 : ContDiff ℝ 1 (farKernel (WhiteNoise.greenGradientKernel a i)) := hL.1.of_le (by simp)
  have hfar : kernelConv (farKernel (WhiteNoise.greenGradientKernel a i)) (fun y => F y i) =
      fun x => ∫ y, F y i * farKernel (WhiteNoise.greenGradientKernel a i) (x - y) :=
    funext fun x => kernelConv_eq_integral_mul_sub _ _ x
  have hdN : DifferentiableAt ℝ
      (kernelConv (nearKernel (WhiteNoise.greenGradientKernel a i)) (fun y => F y i)) x :=
    (contDiff_kernelConv hd (hN i) (hF i)).differentiable (by simp) x
  have hdF : DifferentiableAt ℝ
      (kernelConv (farKernel (WhiteNoise.greenGradientKernel a i)) (fun y => F y i)) x := by
    rw [hfar]
    exact (hasFDerivAt_integral_mul_sub hL1 hLA hDA (hF i).integrable x).differentiableAt
  show fderiv ℝ
      (kernelConv (nearKernel (WhiteNoise.greenGradientKernel a i)) (fun y => F y i) +
        kernelConv (farKernel (WhiteNoise.greenGradientKernel a i)) (fun y => F y i)) x
      (unitVector k) = _
  rw [fderiv_add hdN hdF, add_apply]
  congr 1
  · change coordinateDerivative k
      (kernelConv (nearKernel (WhiteNoise.greenGradientKernel a i)) (fun y => F y i)) x = _
    rw [coordinateDerivative_kernelConv hd (hN i) (hF i) k]
  · change coordinateDerivative k
      (kernelConv (farKernel (WhiteNoise.greenGradientKernel a i)) (fun y => F y i)) x = _
    rw [hfar]
    exact coordinateDerivative_integral_mul_sub hL1 hLA hDA (hF i).integrable k x

private theorem near_bound {F : Vec d → Vec d} (hF : HasGaussianTail F) {β : ℝ}
    (hβ : -(2 * ((d : ℝ) + 1)) ≤ β) (l : List (Fin d)) (i : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec d, 6 * ((d : ℝ) + 1) ≤ euclideanNorm x →
      |kernelConv (nearKernel (WhiteNoise.greenGradientKernel a i))
        (l.foldr coordinateDerivative fun y => F y i) x| ≤ C * euclideanNorm x ^ β := by
  obtain ⟨C, hC, hb⟩ := ((hF i).foldr l).exists_abs_le
  obtain ⟨C', hC', h⟩ := exists_abs_kernelConv_nearKernel_le hd
    (isRieszBounded_greenGradientKernel hd hsym ha i) hβ hC hb
  exact ⟨C', hC', fun x hx => h x (by linarith)⟩

/-- **Decay of `u_F` and `∇u_F`** for `F` with Gaussian tails: `|u_F(x)| ≤ C|x|^{1-d}` and
`|∂ₖu_F(x)| ≤ C|x|^{-d}` for `|x| ≥ 6(d + 1)`. -/
theorem exists_abs_constantCoefficientPotential_le_of_hasGaussianTail {F : Vec d → Vec d}
    (hF : HasGaussianTail F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec d, 6 * ((d : ℝ) + 1) ≤ euclideanNorm x →
      |WhiteNoise.constantCoefficientPotential a F x| ≤ C * euclideanNorm x ^ ((1 : ℝ) - d) ∧
        ∀ k : Fin d, |coordinateDerivative k (WhiteNoise.constantCoefficientPotential a F) x| ≤
          C * euclideanNorm x ^ (-(d : ℝ)) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hα : (1 : ℝ) - d ≤ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have e : (1 : ℝ) - d - 1 = -(d : ℝ) := by ring
  obtain ⟨C₀, hC₀, h₀⟩ := exists_abs_sum_add_le (β := (1 : ℝ) - d)
    (N := fun i x => kernelConv (nearKernel (WhiteNoise.greenGradientKernel a i))
      (fun y => F y i) x)
    (Fa := fun i x => kernelConv (farKernel (WhiteNoise.greenGradientKernel a i))
      (fun y => F y i) x)
    (fun i => near_bound hd hsym ha hF (by linarith) [] i) fun i => by
      obtain ⟨C, hC, hb⟩ := (hF i).exists_abs_le
      obtain ⟨C', hC', h⟩ := (isFarHomogeneous_farKernel_greenGradientKernel hd hsym ha i)
        |>.exists_abs_integral_le hα (by linarith) hC hb
      exact ⟨C', hC', fun x hx => by rw [kernelConv_eq_integral_mul_sub]; exact h x hx⟩
  have hk : ∀ k : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec d, 6 * ((d : ℝ) + 1) ≤ euclideanNorm x →
      |coordinateDerivative k (WhiteNoise.constantCoefficientPotential a F) x| ≤
        C * euclideanNorm x ^ (-(d : ℝ)) := by
    intro k
    obtain ⟨C, hC, h⟩ := exists_abs_sum_add_le (β := -(d : ℝ))
      (N := fun i x => kernelConv (nearKernel (WhiteNoise.greenGradientKernel a i))
        (coordinateDerivative k fun y => F y i) x)
      (Fa := fun i x => ∫ y, F y i *
        coordinateDerivative k (farKernel (WhiteNoise.greenGradientKernel a i)) (x - y))
      (fun i => near_bound hd hsym ha hF (by linarith) [k] i) fun i => by
        obtain ⟨C, hC, hb⟩ := (hF i).exists_abs_le
        obtain ⟨C', hC', h⟩ := ((isFarHomogeneous_farKernel_greenGradientKernel hd hsym ha i)
          |>.coordDeriv k).exists_abs_integral_le (by linarith) (by linarith) hC hb
        rw [e] at h
        exact ⟨C', hC', h⟩
    exact ⟨C, hC, fun x hx => by
      rw [coordinateDerivative_constantCoefficientPotential_eq_near_add_far hd hsym ha hF k x]
      exact h x hx⟩
  choose Ck hCk hbk using hk
  refine ⟨C₀ + ∑ k, Ck k, add_nonneg hC₀ (Finset.sum_nonneg fun k _ => hCk k),
    fun x hx => ⟨?_, fun k => ?_⟩⟩
  · rw [constantCoefficientPotential_eq_near_add_far hd hsym ha hF]
    refine (h₀ x hx).trans (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hCk k]
  · refine (hbk k x hx).trans (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
    linarith [Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hCk j) (Finset.mem_univ k)]

/-- **(5.140)** for `F` with Gaussian tails and `∫ F = 0`: `|u_F(x)| ≤ C|x|^{-d}` and
`|∂ₖu_F(x)| ≤ C|x|^{-d-1}` for `|x| ≥ 6(d + 1)`. Filled gap: (AKM 15134-15137) the estimate
(5.140) remains valid for `F_m` with Gaussian tails. -/
theorem exists_abs_constantCoefficientPotential_le_of_hasGaussianTail_of_integral_eq_zero
    {F : Vec d → Vec d} (hF : HasGaussianTail F) (hmean : ∀ i, ∫ y, F y i = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec d, 6 * ((d : ℝ) + 1) ≤ euclideanNorm x →
      |WhiteNoise.constantCoefficientPotential a F x| ≤ C * euclideanNorm x ^ (-(d : ℝ)) ∧
        ∀ k : Fin d, |coordinateDerivative k (WhiteNoise.constantCoefficientPotential a F) x| ≤
          C * euclideanNorm x ^ (-(d : ℝ) - 1) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hα : (1 : ℝ) - d ≤ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have e : (1 : ℝ) - d - 1 = -(d : ℝ) := by ring
  have e' : (1 : ℝ) - d - 1 - 1 = -(d : ℝ) - 1 := by ring
  obtain ⟨C₀, hC₀, h₀⟩ := exists_abs_sum_add_le (β := -(d : ℝ))
    (N := fun i x => kernelConv (nearKernel (WhiteNoise.greenGradientKernel a i))
      (fun y => F y i) x)
    (Fa := fun i x => kernelConv (farKernel (WhiteNoise.greenGradientKernel a i))
      (fun y => F y i) x)
    (fun i => near_bound hd hsym ha hF (by linarith) [] i) fun i => by
      obtain ⟨C, hC, hb⟩ := (hF i).exists_abs_le
      obtain ⟨C', hC', h⟩ := (isFarHomogeneous_farKernel_greenGradientKernel hd hsym ha i)
        |>.exists_abs_integral_le_of_integral_eq_zero hα (by linarith) (hF i).continuous hC hb
          (hmean i)
      rw [e] at h
      exact ⟨C', hC', fun x hx => by rw [kernelConv_eq_integral_mul_sub]; exact h x hx⟩
  have hk : ∀ k : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Vec d, 6 * ((d : ℝ) + 1) ≤ euclideanNorm x →
      |coordinateDerivative k (WhiteNoise.constantCoefficientPotential a F) x| ≤
        C * euclideanNorm x ^ (-(d : ℝ) - 1) := by
    intro k
    obtain ⟨C, hC, h⟩ := exists_abs_sum_add_le (β := -(d : ℝ) - 1)
      (N := fun i x => kernelConv (nearKernel (WhiteNoise.greenGradientKernel a i))
        (coordinateDerivative k fun y => F y i) x)
      (Fa := fun i x => ∫ y, F y i *
        coordinateDerivative k (farKernel (WhiteNoise.greenGradientKernel a i)) (x - y))
      (fun i => near_bound hd hsym ha hF (by linarith) [k] i) fun i => by
        obtain ⟨C, hC, hb⟩ := (hF i).exists_abs_le
        obtain ⟨C', hC', h⟩ := ((isFarHomogeneous_farKernel_greenGradientKernel hd hsym ha i)
          |>.coordDeriv k).exists_abs_integral_le_of_integral_eq_zero (by linarith)
            (by linarith) (hF i).continuous hC hb (hmean i)
        rw [e'] at h
        exact ⟨C', hC', h⟩
    exact ⟨C, hC, fun x hx => by
      rw [coordinateDerivative_constantCoefficientPotential_eq_near_add_far hd hsym ha hF k x]
      exact h x hx⟩
  choose Ck hCk hbk using hk
  refine ⟨C₀ + ∑ k, Ck k, add_nonneg hC₀ (Finset.sum_nonneg fun k _ => hCk k),
    fun x hx => ⟨?_, fun k => ?_⟩⟩
  · rw [constantCoefficientPotential_eq_near_add_far hd hsym ha hF]
    refine (h₀ x hx).trans (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hCk k]
  · refine (hbk k x hx).trans (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
    linarith [Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hCk j) (Finset.mem_univ k)]

end Potential

end QSH
