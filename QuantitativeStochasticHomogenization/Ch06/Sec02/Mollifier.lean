import QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch06.Sec01.KernelConvolutionHessian

/-!
# The standard mollifier of (0.22) and its rescalings

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 6.2, (0.22)-(0.23).

The mollifier `ζ = standardMollifier` is smooth, nonnegative, even, has integral one and its
support is contained in the closed Euclidean unit ball. The rescaled mollifier
`ζ_ε = scaledMollifier ε` (`ε > 0`) has the same properties with the ball of radius `ε`, and

* `ζ_ε ≤ C ε^{-d}`, `|∂_k ζ_ε| ≤ C ε^{-d-1}` with `C` depending only on `d`;
* `∫ ∂_k ζ_ε = 0` and `∫ |∂_k ζ_ε| = ε^{-1} ∫ |∂_k ζ|`;
* `∂_k ζ_ε (x) = ε^{-d-1} (∂_k ζ)(x / ε)`.

The geometry of the support is stated for the Euclidean norm `euclideanNorm`; the sup-norm
statement, which is what the compactness arguments use, is a corollary.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {ε : ℝ}

/-! ## Euclidean helpers -/

private theorem mollifier_euclideanSq_eq (x : Vec d) : euclideanSq x = ∑ i, x i ^ 2 := by
  simp [euclideanSq, dot, sq]

private theorem mollifier_euclideanSq_nonneg (x : Vec d) : 0 ≤ euclideanSq x := by
  rw [mollifier_euclideanSq_eq]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

private theorem mollifier_euclideanSq_smul (c : ℝ) (x : Vec d) :
    euclideanSq (c • x) = c ^ 2 * euclideanSq x := by
  simp only [mollifier_euclideanSq_eq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private theorem mollifier_euclideanSq_neg (x : Vec d) : euclideanSq (-x) = euclideanSq x := by
  simp only [mollifier_euclideanSq_eq, Pi.neg_apply, neg_sq]

/-- Homogeneity of the Euclidean norm. -/
theorem mollifier_euclideanNorm_smul (c : ℝ) (x : Vec d) :
    euclideanNorm (c • x) = |c| * euclideanNorm x := by
  unfold euclideanNorm
  rw [mollifier_euclideanSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

private theorem mollifier_contDiff_euclideanSq :
    ContDiff ℝ (⊤ : ℕ∞) (euclideanSq : Vec d → ℝ) := by
  have h : (euclideanSq : Vec d → ℝ) = fun x => ∑ i, x i ^ 2 := funext mollifier_euclideanSq_eq
  rw [h]
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2

/-- Continuity of the Euclidean norm. -/
theorem mollifier_continuous_euclideanNorm : Continuous (euclideanNorm : Vec d → ℝ) :=
  Real.continuous_sqrt.comp mollifier_contDiff_euclideanSq.continuous

private theorem mollifier_euclideanNorm_lt_iff {r : ℝ} (hr : 0 < r) (x : Vec d) :
    euclideanNorm x < r ↔ euclideanSq x < r ^ 2 := Real.sqrt_lt' hr

/-- The sup norm is bounded by the Euclidean norm. -/
theorem mollifier_norm_le_euclideanNorm (x : Vec d) : ‖x‖ ≤ euclideanNorm x := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  rw [mollifier_euclideanSq_eq]
  exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)

private theorem mollifier_norm_unitVector_le (k : Fin d) : ‖(unitVector k : Vec d)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases h : i = k
  · subst h
    simp [unitVector]
  · simp [unitVector, h]

/-- A function vanishing outside the Euclidean ball of radius `r` has compact support. -/
private theorem mollifier_hasCompactSupport {f : Vec d → ℝ} {r : ℝ}
    (h : ∀ x, r ≤ euclideanNorm x → f x = 0) : HasCompactSupport f := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) r) fun x hx => h x ?_
  by_contra hlt
  apply hx
  rw [mem_closedBall_zero_iff]
  exact (mollifier_norm_le_euclideanNorm x).trans (not_le.1 hlt).le

/-- A function vanishing outside the Euclidean ball of radius `r` has topological support in the
closed Euclidean ball of radius `r`. -/
private theorem mollifier_tsupport_subset {f : Vec d → ℝ} {r : ℝ}
    (h : ∀ x, r ≤ euclideanNorm x → f x = 0) :
    tsupport f ⊆ {x | euclideanNorm x ≤ r} := by
  refine closure_minimal (fun x hx => ?_) (isClosed_le mollifier_continuous_euclideanNorm
    continuous_const)
  by_contra hlt
  exact hx (h x (not_le.1 hlt).le)

/-! ## The unnormalized profile -/

theorem contDiff_standardMollifierProfile :
    ContDiff ℝ (⊤ : ℕ∞) (standardMollifierProfile : Vec d → ℝ) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub mollifier_contDiff_euclideanSq)

theorem standardMollifierProfile_nonneg (x : Vec d) : 0 ≤ standardMollifierProfile x :=
  expNegInvGlue.nonneg _

private theorem mollifier_expNegInvGlue_le_one (x : ℝ) : expNegInvGlue x ≤ 1 := by
  unfold expNegInvGlue
  split_ifs with h
  · exact zero_le_one
  · rw [Real.exp_le_one_iff]
    exact neg_nonpos.2 (inv_nonneg.2 (not_le.1 h).le)

theorem standardMollifierProfile_le_one (x : Vec d) : standardMollifierProfile x ≤ 1 :=
  mollifier_expNegInvGlue_le_one _

theorem standardMollifierProfile_pos_iff (x : Vec d) :
    0 < standardMollifierProfile x ↔ euclideanNorm x < 1 := by
  rw [mollifier_euclideanNorm_lt_iff one_pos, one_pow]
  unfold standardMollifierProfile
  constructor
  · intro hp
    by_contra hc
    have h0 := expNegInvGlue.zero_of_nonpos (x := 1 - euclideanSq x)
      (by linarith [not_lt.1 hc])
    linarith
  · intro hx
    exact expNegInvGlue.pos_of_pos (by linarith)

theorem standardMollifierProfile_eq_zero_of_one_le {x : Vec d} (hx : 1 ≤ euclideanNorm x) :
    standardMollifierProfile x = 0 := by
  by_contra h
  have hpos : 0 < standardMollifierProfile x :=
    lt_of_le_of_ne (standardMollifierProfile_nonneg x) (Ne.symm h)
  exact absurd ((standardMollifierProfile_pos_iff x).1 hpos) (not_lt.2 hx)

private theorem mollifier_isOpen_originBall : IsOpen (originBall d 1) :=
  isOpen_lt mollifier_continuous_euclideanNorm continuous_const

private theorem mollifier_zero_mem_originBall : (0 : Vec d) ∈ originBall d 1 := by
  show euclideanNorm (0 : Vec d) < 1
  simp [euclideanNorm, euclideanSq, dot]

theorem support_standardMollifierProfile :
    Function.support (standardMollifierProfile : Vec d → ℝ) = originBall d 1 := by
  ext x
  rw [Function.mem_support]
  change _ ↔ euclideanNorm x < 1
  rw [← standardMollifierProfile_pos_iff]
  exact ⟨fun h => lt_of_le_of_ne (standardMollifierProfile_nonneg x) (Ne.symm h),
    fun h => h.ne'⟩

theorem hasCompactSupport_standardMollifierProfile :
    HasCompactSupport (standardMollifierProfile : Vec d → ℝ) :=
  mollifier_hasCompactSupport fun _ hx => standardMollifierProfile_eq_zero_of_one_le hx

theorem integrable_standardMollifierProfile :
    Integrable (standardMollifierProfile : Vec d → ℝ) :=
  contDiff_standardMollifierProfile.continuous.integrable_of_hasCompactSupport
    hasCompactSupport_standardMollifierProfile

/-- The normalizing constant of the standard mollifier is positive. -/
theorem integral_standardMollifierProfile_pos :
    0 < ∫ y : Vec d, standardMollifierProfile y := by
  rw [integral_pos_iff_support_of_nonneg (fun x => standardMollifierProfile_nonneg x)
    integrable_standardMollifierProfile, support_standardMollifierProfile]
  exact mollifier_isOpen_originBall.measure_pos volume ⟨0, mollifier_zero_mem_originBall⟩

/-! ## The standard mollifier `ζ` -/

theorem contDiff_standardMollifier : ContDiff ℝ (⊤ : ℕ∞) (standardMollifier : Vec d → ℝ) :=
  contDiff_const.mul contDiff_standardMollifierProfile

theorem standardMollifier_nonneg (x : Vec d) : 0 ≤ standardMollifier x :=
  mul_nonneg (inv_nonneg.2 integral_standardMollifierProfile_pos.le)
    (standardMollifierProfile_nonneg x)

theorem standardMollifier_le (x : Vec d) :
    standardMollifier x ≤ (∫ y : Vec d, standardMollifierProfile y)⁻¹ :=
  mul_le_of_le_one_right (inv_nonneg.2 integral_standardMollifierProfile_pos.le)
    (standardMollifierProfile_le_one x)

theorem standardMollifier_eq_zero_of_one_le {x : Vec d} (hx : 1 ≤ euclideanNorm x) :
    standardMollifier x = 0 := by
  unfold standardMollifier
  rw [standardMollifierProfile_eq_zero_of_one_le hx, mul_zero]

theorem standardMollifier_pos_iff (x : Vec d) :
    0 < standardMollifier x ↔ euclideanNorm x < 1 := by
  unfold standardMollifier
  rw [← standardMollifierProfile_pos_iff]
  exact ⟨fun h => by
      by_contra hc
      have h0 : standardMollifierProfile x = 0 :=
        le_antisymm (not_lt.1 hc) (standardMollifierProfile_nonneg x)
      rw [h0, mul_zero] at h
      exact lt_irrefl _ h,
    fun h => mul_pos (inv_pos.2 integral_standardMollifierProfile_pos) h⟩

theorem standardMollifier_neg (x : Vec d) : standardMollifier (-x) = standardMollifier x := by
  unfold standardMollifier standardMollifierProfile
  rw [mollifier_euclideanSq_neg]

theorem hasCompactSupport_standardMollifier :
    HasCompactSupport (standardMollifier : Vec d → ℝ) :=
  mollifier_hasCompactSupport fun _ hx => standardMollifier_eq_zero_of_one_le hx

/-- `tsupport ζ ⊆ closedBall 0 1`, for the Euclidean norm. -/
theorem tsupport_standardMollifier_subset :
    tsupport (standardMollifier : Vec d → ℝ) ⊆ {x | euclideanNorm x ≤ 1} :=
  mollifier_tsupport_subset fun _ hx => standardMollifier_eq_zero_of_one_le hx

theorem integrable_standardMollifier : Integrable (standardMollifier : Vec d → ℝ) :=
  contDiff_standardMollifier.continuous.integrable_of_hasCompactSupport
    hasCompactSupport_standardMollifier

/-- The standard mollifier has integral one. -/
theorem integral_standardMollifier : ∫ x : Vec d, standardMollifier x = 1 := by
  unfold standardMollifier
  rw [integral_const_mul, inv_mul_cancel₀ integral_standardMollifierProfile_pos.ne']

theorem isSmoothCompact_standardMollifier : IsSmoothCompact (standardMollifier : Vec d → ℝ) :=
  ⟨contDiff_standardMollifier, hasCompactSupport_standardMollifier⟩

/-! ## The rescaled mollifier `ζ_ε` -/

private theorem mollifier_integral_comp_inv_smul (hε : 0 < ε) (f : Vec d → ℝ) :
    ∫ x : Vec d, f (ε⁻¹ • x) = ε ^ d * ∫ x : Vec d, f x := by
  have h := Measure.integral_comp_smul (volume : Measure (Vec d)) f ε⁻¹
  rw [Module.finrank_fin_fun, inv_pow, inv_inv, abs_of_pos (pow_pos hε d), smul_eq_mul] at h
  exact h

theorem contDiff_scaledMollifier : ContDiff ℝ (⊤ : ℕ∞) (scaledMollifier ε : Vec d → ℝ) := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec d => ε⁻¹ • x) := contDiff_id.const_smul ε⁻¹
  exact contDiff_const.mul (contDiff_standardMollifier.comp hs)

theorem scaledMollifier_nonneg (hε : 0 < ε) (x : Vec d) : 0 ≤ scaledMollifier ε x :=
  mul_nonneg (inv_nonneg.2 (pow_nonneg hε.le d)) (standardMollifier_nonneg _)

theorem scaledMollifier_eq_zero_of_le {x : Vec d} (hε : 0 < ε) (hx : ε ≤ euclideanNorm x) :
    scaledMollifier ε x = 0 := by
  unfold scaledMollifier
  rw [standardMollifier_eq_zero_of_one_le, mul_zero]
  rw [mollifier_euclideanNorm_smul, abs_of_pos (inv_pos.2 hε), inv_mul_eq_div,
    le_div_iff₀ hε]
  linarith

theorem scaledMollifier_pos_iff (hε : 0 < ε) (x : Vec d) :
    0 < scaledMollifier ε x ↔ euclideanNorm x < ε := by
  unfold scaledMollifier
  rw [mul_pos_iff_of_pos_left (inv_pos.2 (pow_pos hε d)), standardMollifier_pos_iff,
    mollifier_euclideanNorm_smul, abs_of_pos (inv_pos.2 hε), inv_mul_eq_div, div_lt_iff₀ hε,
    one_mul]

theorem scaledMollifier_neg (x : Vec d) : scaledMollifier ε (-x) = scaledMollifier ε x := by
  unfold scaledMollifier
  rw [smul_neg, standardMollifier_neg]

/-- `ζ_ε (x - y) = 0` if `y` is at Euclidean distance at least `ε` from `x`. -/
theorem scaledMollifier_sub_eq_zero_of_le (hε : 0 < ε) {x y : Vec d}
    (h : ε ≤ euclideanNorm (y - x)) : scaledMollifier ε (x - y) = 0 := by
  rw [← neg_sub, scaledMollifier_neg]
  exact scaledMollifier_eq_zero_of_le hε h

theorem hasCompactSupport_scaledMollifier (hε : 0 < ε) :
    HasCompactSupport (scaledMollifier ε : Vec d → ℝ) :=
  mollifier_hasCompactSupport fun _ hx => scaledMollifier_eq_zero_of_le hε hx

/-- `tsupport ζ_ε ⊆ closedBall 0 ε`, for the Euclidean norm. -/
theorem tsupport_scaledMollifier_subset (hε : 0 < ε) :
    tsupport (scaledMollifier ε : Vec d → ℝ) ⊆ {x | euclideanNorm x ≤ ε} :=
  mollifier_tsupport_subset fun _ hx => scaledMollifier_eq_zero_of_le hε hx

/-- `tsupport ζ_ε ⊆ closedBall 0 ε`, for the sup norm (the metric ball of `Vec d`). -/
theorem tsupport_scaledMollifier_subset_closedBall (hε : 0 < ε) :
    tsupport (scaledMollifier ε : Vec d → ℝ) ⊆ Metric.closedBall 0 ε := fun x hx => by
  rw [mem_closedBall_zero_iff]
  exact (mollifier_norm_le_euclideanNorm x).trans (tsupport_scaledMollifier_subset hε hx)

theorem integrable_scaledMollifier (hε : 0 < ε) : Integrable (scaledMollifier ε : Vec d → ℝ) :=
  contDiff_scaledMollifier.continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_scaledMollifier hε)

theorem isSmoothCompact_scaledMollifier (hε : 0 < ε) :
    IsSmoothCompact (scaledMollifier ε : Vec d → ℝ) :=
  ⟨contDiff_scaledMollifier, hasCompactSupport_scaledMollifier hε⟩

/-- The rescaled mollifier has integral one. -/
theorem integral_scaledMollifier (hε : 0 < ε) : ∫ x : Vec d, scaledMollifier ε x = 1 := by
  unfold scaledMollifier
  rw [integral_const_mul, mollifier_integral_comp_inv_smul hε, integral_standardMollifier,
    mul_one, inv_mul_cancel₀ (pow_pos hε d).ne']

/-- `∫ ζ_ε (x - y) dy = 1`. -/
theorem integral_scaledMollifier_sub (hε : 0 < ε) (x : Vec d) :
    ∫ y : Vec d, scaledMollifier ε (x - y) = 1 := by
  rw [integral_sub_left_eq_self (fun y => scaledMollifier ε y) volume x, integral_scaledMollifier hε]

theorem integrable_scaledMollifier_sub (hε : 0 < ε) (x : Vec d) :
    Integrable (fun y : Vec d => scaledMollifier ε (x - y)) :=
  (integrable_scaledMollifier hε).comp_sub_left x

/-- **The bound** `ζ_ε ≤ C ε^{-d}` with the explicit constant `(∫ ζ-profile)⁻¹`. -/
theorem scaledMollifier_le (hε : 0 < ε) (x : Vec d) :
    scaledMollifier ε x ≤ (∫ y : Vec d, standardMollifierProfile y)⁻¹ * (ε ^ d)⁻¹ := by
  unfold scaledMollifier
  rw [mul_comm ((∫ y : Vec d, standardMollifierProfile y)⁻¹)]
  exact mul_le_mul_of_nonneg_left (standardMollifier_le _) (inv_nonneg.2 (pow_nonneg hε.le d))

/-- **The bound** `|ζ_ε| ≤ C ε^{-d}`, with `C = C(d)`. -/
theorem exists_abs_scaledMollifier_le :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ x : Vec d, |scaledMollifier ε x| ≤ C * (ε ^ d)⁻¹ :=
  ⟨(∫ y : Vec d, standardMollifierProfile y)⁻¹,
    inv_pos.2 integral_standardMollifierProfile_pos, fun _ hε x => by
      rw [abs_of_nonneg (scaledMollifier_nonneg hε x)]
      exact scaledMollifier_le hε x⟩

/-! ## The gradient of `ζ_ε` -/

/-- `∂_k ζ_ε (x) = ε^{-d-1} (∂_k ζ)(x / ε)`. -/
theorem coordinateDerivative_scaledMollifier (k : Fin d) (x : Vec d) :
    coordinateDerivative k (scaledMollifier ε) x =
      (ε ^ d)⁻¹ * ε⁻¹ * coordinateDerivative k standardMollifier (ε⁻¹ • x) := by
  have hζ : Differentiable ℝ (standardMollifier : Vec d → ℝ) :=
    contDiff_standardMollifier.differentiable (by simp)
  have h1 : HasFDerivAt (fun x : Vec d => standardMollifier (ε⁻¹ • x))
      ((fderiv ℝ standardMollifier (ε⁻¹ • x)).comp
        (ε⁻¹ • ContinuousLinearMap.id ℝ (Vec d))) x :=
    (hζ _).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul ε⁻¹)
  have h2 := h1.const_mul (ε ^ d)⁻¹
  have e : scaledMollifier ε =
      fun x : Vec d => (ε ^ d)⁻¹ * standardMollifier (ε⁻¹ • x) := rfl
  unfold coordinateDerivative
  rw [e, h2.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  ring

/-- **The bound** `|∂_k ζ_ε| ≤ C ε^{-d-1}`, with `C = C(d)`. -/
theorem exists_abs_coordinateDerivative_scaledMollifier_le :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ (k : Fin d) (x : Vec d),
      |coordinateDerivative k (scaledMollifier ε) x| ≤ C * (ε ^ d)⁻¹ * ε⁻¹ := by
  have hc : Continuous (fderiv ℝ (standardMollifier : Vec d → ℝ)) :=
    contDiff_standardMollifier.continuous_fderiv (by simp)
  have hcs : HasCompactSupport (fderiv ℝ (standardMollifier : Vec d → ℝ)) :=
    HasCompactSupport.fderiv ℝ hasCompactSupport_standardMollifier
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hcs
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M + 1, by linarith, fun ε hε k x => ?_⟩
  have hb : |coordinateDerivative k (standardMollifier : Vec d → ℝ) (ε⁻¹ • x)| ≤ M := by
    unfold coordinateDerivative
    rw [← Real.norm_eq_abs]
    calc ‖fderiv ℝ standardMollifier (ε⁻¹ • x) (unitVector k)‖
        ≤ ‖fderiv ℝ standardMollifier (ε⁻¹ • x)‖ * ‖(unitVector k : Vec d)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ M * 1 := mul_le_mul (hM _) (mollifier_norm_unitVector_le k) (norm_nonneg _) hM0
      _ = M := mul_one M
  rw [coordinateDerivative_scaledMollifier, abs_mul, abs_of_nonneg
    (mul_nonneg (inv_nonneg.2 (pow_nonneg hε.le d)) (inv_nonneg.2 hε.le))]
  have hpos : 0 ≤ (ε ^ d)⁻¹ * ε⁻¹ := mul_nonneg (inv_nonneg.2 (pow_nonneg hε.le d))
    (inv_nonneg.2 hε.le)
  calc (ε ^ d)⁻¹ * ε⁻¹ * |coordinateDerivative k standardMollifier (ε⁻¹ • x)|
      ≤ (ε ^ d)⁻¹ * ε⁻¹ * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hpos
    _ = (M + 1) * (ε ^ d)⁻¹ * ε⁻¹ := by ring

/-- `∂_k ζ_ε` vanishes outside the open Euclidean ball of radius `ε`. -/
theorem coordinateDerivative_scaledMollifier_eq_zero_of_le (hε : 0 < ε) {z : Vec d}
    (h : ε ≤ euclideanNorm z) (k : Fin d) : coordinateDerivative k (scaledMollifier ε) z = 0 := by
  have hmin : IsLocalMin (scaledMollifier ε : Vec d → ℝ) z :=
    Filter.Eventually.of_forall fun y => by
      rw [scaledMollifier_eq_zero_of_le hε h]
      exact scaledMollifier_nonneg hε y
  simp [coordinateDerivative, hmin.fderiv_eq_zero]

/-- `∂_k ζ_ε (x - y) = 0` if `y` is at Euclidean distance at least `ε` from `x`. -/
theorem coordinateDerivative_scaledMollifier_sub_eq_zero_of_le (hε : 0 < ε) {x y : Vec d}
    (h : ε ≤ euclideanNorm (y - x)) (k : Fin d) :
    coordinateDerivative k (scaledMollifier ε) (x - y) = 0 := by
  apply coordinateDerivative_scaledMollifier_eq_zero_of_le hε _ k
  have e : x - y = (-1 : ℝ) • (y - x) := by simp
  rw [e, mollifier_euclideanNorm_smul]
  simpa using h

theorem isSmoothCompact_coordinateDerivative_scaledMollifier (hε : 0 < ε) (k : Fin d) :
    IsSmoothCompact (coordinateDerivative k (scaledMollifier ε) : Vec d → ℝ) :=
  (isSmoothCompact_scaledMollifier hε).coordinateDerivative k

theorem integrable_coordinateDerivative_scaledMollifier (hε : 0 < ε) (k : Fin d) :
    Integrable (coordinateDerivative k (scaledMollifier ε) : Vec d → ℝ) :=
  (isSmoothCompact_coordinateDerivative_scaledMollifier hε k).1.continuous.integrable_of_hasCompactSupport
    (isSmoothCompact_coordinateDerivative_scaledMollifier hε k).2

/-- A smooth compactly supported function has coordinate derivatives of integral zero. -/
theorem integral_coordinateDerivative_eq_zero_of_isSmoothCompact {f : Vec d → ℝ} (hf : IsSmoothCompact f)
    (k : Fin d) : ∫ x, coordinateDerivative k f x = 0 := by
  have hdf : Integrable (coordinateDerivative k f) :=
    (hf.coordinateDerivative k).1.continuous.integrable_of_hasCompactSupport
      (hf.coordinateDerivative k).2
  have hdf' : Integrable (fun x => fderiv ℝ f x (unitVector k)) := hdf
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Vec d => (1 : ℝ)) (g := f) (v := unitVector k)
    (by simp) (by simpa using hdf') (by simpa using hf.1.continuous.integrable_of_hasCompactSupport hf.2)
    (fun _ _ => differentiableAt_const _) (fun x _ => (hf.1.differentiable (by simp)) x)
  simpa [coordinateDerivative] using h

/-- **`∫ ∂_k ζ_ε = 0`.** -/
theorem integral_coordinateDerivative_scaledMollifier (hε : 0 < ε) (k : Fin d) :
    ∫ x : Vec d, coordinateDerivative k (scaledMollifier ε) x = 0 :=
  integral_coordinateDerivative_eq_zero_of_isSmoothCompact (isSmoothCompact_scaledMollifier hε) k

/-- **Scaling of the `L¹` norm of `∂_k ζ_ε`:** `∫ |∂_k ζ_ε| = ε^{-1} ∫ |∂_k ζ|`. -/
theorem integral_abs_coordinateDerivative_scaledMollifier (hε : 0 < ε) (k : Fin d) :
    ∫ x : Vec d, |coordinateDerivative k (scaledMollifier ε) x| =
      ε⁻¹ * ∫ x : Vec d, |coordinateDerivative k standardMollifier x| := by
  have hc : 0 ≤ (ε ^ d)⁻¹ * ε⁻¹ :=
    mul_nonneg (inv_nonneg.2 (pow_nonneg hε.le d)) (inv_nonneg.2 hε.le)
  have h : ∀ x : Vec d, |coordinateDerivative k (scaledMollifier ε) x| =
      (ε ^ d)⁻¹ * ε⁻¹ * |coordinateDerivative k standardMollifier (ε⁻¹ • x)| := fun x => by
    rw [coordinateDerivative_scaledMollifier, abs_mul, abs_of_nonneg hc]
  simp_rw [h]
  rw [integral_const_mul, mollifier_integral_comp_inv_smul hε
    (fun y => |coordinateDerivative k standardMollifier y|)]
  have : (ε ^ d)⁻¹ * ε⁻¹ * (ε ^ d * ∫ x : Vec d, |coordinateDerivative k standardMollifier x|) =
      ε⁻¹ * ∫ x : Vec d, |coordinateDerivative k standardMollifier x| := by
    field_simp [(pow_pos hε d).ne']
  exact this

/-- **The `L¹` bound** `∫ |∂_k ζ_ε| ≤ C ε^{-1}`, with `C = C(d)`. -/
theorem exists_integral_abs_coordinateDerivative_scaledMollifier_le :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ k : Fin d,
      ∫ x : Vec d, |coordinateDerivative k (scaledMollifier ε) x| ≤ C * ε⁻¹ := by
  have hI : ∀ k : Fin d, 0 ≤ ∫ x : Vec d, |coordinateDerivative k standardMollifier x| :=
    fun k => integral_nonneg fun x => abs_nonneg _
  refine ⟨1 + ∑ k : Fin d, ∫ x : Vec d, |coordinateDerivative k standardMollifier x|,
    by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hI k], fun ε hε k => ?_⟩
  rw [integral_abs_coordinateDerivative_scaledMollifier hε, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 hε.le)
  have := Finset.single_le_sum (f := fun k : Fin d =>
    ∫ x : Vec d, |coordinateDerivative k standardMollifier x|) (fun k _ => hI k)
    (Finset.mem_univ k)
  linarith

end QSH
