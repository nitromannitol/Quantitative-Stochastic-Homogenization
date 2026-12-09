import QuantitativeStochasticHomogenization.Ch08.Sec06.Statements
import QuantitativeStochasticHomogenization.Ch09.HomogenizedKernel

/-!
# Section 8.6: the homogenized heat kernel `P̄` and its derivative bounds

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
(8.45)–(8.46) (AKM.txt 19869–19881) and the Gaussian bound on the derivatives of `P̄` in the
proof of Lemma 8.24 (AKM.txt 20942–20953):

"On the other hand, there exists `C(α, d, Λ) < ∞` such that
`max_{k ∈ {1,2,3}} t^k |∇^kP̄(t, x − y)|² exp(α|x − y|²/(2t)) ⩽ C t^{-d} exp(−(Λ⁻¹ − α)|x − y|²/(4t))`."

The calculus of `P̄ = homogenizedHeatKernel A` is in `Ch09/HomogenizedKernel.lean` (smoothness
`contDiff_homogenizedHeatKernel`, mass one `integral_homogenizedHeatKernel`, the heat equation
(8.46) `hasDerivAt_homogenizedHeatKernel_heat`, the first and second derivatives, and the
Gaussian bounds of `P̄`, `∇P̄`, `∇²P̄`, `∂ₜP̄`, `∂ₜ∇P̄`). Added here:

* the same bounds written with the envelope `gaussianDecay α t x = t^{-d/2} exp(-α|x|²/(4t))` of
  Section 8.6 (`mul_gaussianDecay_eq`, `exists_homogenizedHeatKernel_le_gaussianDecay`, ...);
* the third derivatives `∂_i∂_j∂_kP̄` (`coordinateDerivative_three_homogenizedHeatKernel`);
* the coordinate bounds `t^{k/2}|∂^kP̄(t, x)| ⩽ C gaussianDecay α t x`, `k = 1, 2, 3`, for
  `α ∈ (0, Λ⁻¹)`;
* the printed display, coordinatewise, for `α ∈ [0, Λ⁻¹)`
  (`exists_derivatives_homogenizedHeatKernel_weighted_sq_le`).

The matrix `A` is symmetric with `|ξ|² ⩽ ξ·Aξ ⩽ Λ|ξ|²` (`HomogenizedMatrixBounds A Λ`), as `ā`.
-/

open MeasureTheory Set Filter
open scoped Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The envelope -/

private theorem euclideanSq_nonneg_g2 (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem euclideanNorm_sq_g2 (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x :=
  Real.sq_sqrt (euclideanSq_nonneg_g2 x)

/-- The bounds of `Ch09/HomogenizedKernel.lean` in the notation `gaussianDecay` of Section 8.6. -/
theorem mul_gaussianDecay_eq (C α t : ℝ) (x : Vec d) :
    C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq x / (4 * t)) =
      C * gaussianDecay α t x := by
  rw [gaussianDecay, neg_mul]
  ring

theorem gaussianDecay_nonneg {α t : ℝ} (ht : 0 < t) (x : Vec d) : 0 ≤ gaussianDecay α t x :=
  mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le

/-- **`0 ⩽ P̄(t, x) ⩽ C t^{-d/2} exp(-α|x|²/(4t))`**, `α ∈ (0, Λ⁻¹)`. -/
theorem exists_homogenizedHeatKernel_le_gaussianDecay {A : Mat d} (hsymm : A.transpose = A)
    {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      0 ≤ homogenizedHeatKernel A t x ∧ homogenizedHeatKernel A t x ≤ C * gaussianDecay α t x := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  obtain ⟨C, hC, hb⟩ := exists_homogenizedHeatKernel_le hsymm hA hα
  exact ⟨C, hC, fun t ht x =>
    ⟨homogenizedHeatKernel_nonneg (by linarith [one_le_det_of_frame hlam hdet]) ht x,
      (hb t ht x).trans_eq (mul_gaussianDecay_eq C α t x)⟩⟩

/-- **`√t |∇P̄(t, x)| ⩽ C t^{-d/2} exp(-α|x|²/(4t))`**, `α ∈ (0, Λ⁻¹)`. -/
theorem exists_gradient_homogenizedHeatKernel_le_gaussianDecay {A : Mat d}
    (hsymm : A.transpose = A) {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      Real.sqrt t * euclideanNorm (gradient (homogenizedHeatKernel A t) x) ≤
        C * gaussianDecay α t x := by
  obtain ⟨C, hC, hb⟩ := exists_gradient_homogenizedHeatKernel_le hsymm hA hα
  exact ⟨C, hC, fun t ht x => (hb t ht x).trans_eq (mul_gaussianDecay_eq C α t x)⟩

/-- **`t |∇²P̄(t, x)| ⩽ C t^{-d/2} exp(-α|x|²/(4t))`**, `α ∈ (0, Λ⁻¹)`. -/
theorem exists_hessianNorm_homogenizedHeatKernel_le_gaussianDecay {A : Mat d}
    (hsymm : A.transpose = A) {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      t * hessianNorm (homogenizedHeatKernel A t) x ≤ C * gaussianDecay α t x := by
  obtain ⟨C, hC, hb⟩ := exists_hessianNorm_homogenizedHeatKernel_le hsymm hA hα
  exact ⟨C, hC, fun t ht x => (hb t ht x).trans_eq (mul_gaussianDecay_eq C α t x)⟩

/-- **`t |∂ₜP̄(t, x)| ⩽ C t^{-d/2} exp(-α|x|²/(4t))`**, `α ∈ (0, Λ⁻¹)`. -/
theorem exists_deriv_time_homogenizedHeatKernel_le_gaussianDecay {A : Mat d}
    (hsymm : A.transpose = A) {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      t * |deriv (fun τ => homogenizedHeatKernel A τ x) t| ≤ C * gaussianDecay α t x := by
  obtain ⟨C, hC, hb⟩ := exists_deriv_time_homogenizedHeatKernel_le hsymm hA hα
  exact ⟨C, hC, fun t ht x => (hb t ht x).trans_eq (mul_gaussianDecay_eq C α t x)⟩

/-- **`t^{3/2} |∂ₜ∂_iP̄(t, x)| ⩽ C t^{-d/2} exp(-α|x|²/(4t))`**, `α ∈ (0, Λ⁻¹)`. -/
theorem exists_deriv_time_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay
    {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : Vec d, ∀ i : Fin d,
      t * Real.sqrt t *
          |deriv (fun τ => coordinateDerivative i (homogenizedHeatKernel A τ) x) t| ≤
        C * gaussianDecay α t x := by
  obtain ⟨C, hC, hb⟩ :=
    exists_deriv_time_coordinateDerivative_homogenizedHeatKernel_le hsymm hA hα
  exact ⟨C, hC, fun t ht x i => (hb t ht x i).trans_eq (mul_gaussianDecay_eq C α t x)⟩

/-! ## The third derivatives -/

private theorem coordinateDerivative_eq_of_line_g2 {f : Vec d → ℝ} {x : Vec d} {i : Fin d}
    {D : ℝ} (hf : DifferentiableAt ℝ f x)
    (h : HasDerivAt (fun s : ℝ => f (x + s • unitVector i)) D 0) :
    coordinateDerivative i f x = D := by
  have hl : HasDerivAt (fun s : ℝ => x + s • unitVector i) (unitVector i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVector i)).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • unitVector i) := by
    rw [zero_smul, add_zero]
    exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (0 : ℝ) hl).unique h

private theorem hasDerivAt_mulVec_apply_g2 (B : Mat d) {γ : ℝ → Vec d} {v : Vec d} {s : ℝ}
    (hγ : HasDerivAt γ v s) (a : Fin d) :
    HasDerivAt (fun r => (B *ᵥ γ r) a) ((B *ᵥ v) a) s := by
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun b _ => ((hasDerivAt_pi.1 hγ) b).const_mul (B a b)

private theorem mulVec_unitVector_apply_g2 (B : Mat d) (i j : Fin d) :
    (B *ᵥ unitVector i) j = B j i := by
  simp [unitVector, Matrix.mulVec, dotProduct, Pi.single_apply]

private theorem inv_apply_symm_g2 {A : Mat d} (hsymm : A.transpose = A) (i j : Fin d) :
    A⁻¹ j i = A⁻¹ i j := by
  rw [← Matrix.transpose_apply (A⁻¹) i j, Matrix.transpose_nonsing_inv, hsymm]

/-- **`∂_i∂_j∂_kP̄`**: with `b = A⁻¹x` and `M = A⁻¹`,
`∂_i∂_j∂_kP̄ = P̄(-b_ib_jb_k/(8t³) + (b_iM_{jk} + b_jM_{ik} + b_kM_{ij})/(4t²))`. -/
theorem coordinateDerivative_three_homogenizedHeatKernel {A : Mat d} (hsymm : A.transpose = A)
    (t : ℝ) (x : Vec d) (i j k : Fin d) :
    coordinateDerivative i
        (coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel A t))) x =
      homogenizedHeatKernel A t x *
        (-((A⁻¹ *ᵥ x) i * (A⁻¹ *ᵥ x) j * (A⁻¹ *ᵥ x) k) / (8 * t ^ 3) +
          ((A⁻¹ *ᵥ x) i * A⁻¹ j k + (A⁻¹ *ᵥ x) j * A⁻¹ i k + (A⁻¹ *ᵥ x) k * A⁻¹ i j) /
            (4 * t ^ 2)) := by
  have hfun : coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel A t)) =
      fun y => homogenizedHeatKernel A t y *
        ((A⁻¹ *ᵥ y) j * (A⁻¹ *ᵥ y) k / (4 * t ^ 2) - A⁻¹ j k / (2 * t)) :=
    funext fun y => coordinateDerivative_two_homogenizedHeatKernel hsymm t y j k
  rw [hfun]
  have h2 : DifferentiableAt ℝ (fun y : Vec d =>
      (A⁻¹ *ᵥ y) j * (A⁻¹ *ᵥ y) k / (4 * t ^ 2) - A⁻¹ j k / (2 * t)) x := by
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hdiff : DifferentiableAt ℝ (fun y => homogenizedHeatKernel A t y *
      ((A⁻¹ *ᵥ y) j * (A⁻¹ *ᵥ y) k / (4 * t ^ 2) - A⁻¹ j k / (2 * t))) x :=
    ((contDiff_homogenizedHeatKernel A t).differentiable (by simp) x).mul h2
  refine coordinateDerivative_eq_of_line_g2 hdiff ?_
  have hl : HasDerivAt (fun s : ℝ => x + s • unitVector i) (unitVector i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (unitVector i)).const_add x
  have hL := (((hasDerivAt_mulVec_apply_g2 A⁻¹ hl j).mul
    (hasDerivAt_mulVec_apply_g2 A⁻¹ hl k)).div_const (4 * t ^ 2)).sub_const (A⁻¹ j k / (2 * t))
  have h := (hasDerivAt_homogenizedHeatKernel_line hsymm t x i).mul hL
  convert h using 1
  simp only [zero_smul, add_zero, mulVec_unitVector_apply_g2, Pi.mul_apply]
  rw [inv_apply_symm_g2 hsymm i j, inv_apply_symm_g2 hsymm i k]
  ring

/-! ## The coordinate bounds `t^{k/2}|∂^kP̄| ⩽ C gaussianDecay`, `k = 1, 2, 3` -/

/-- `P̄(t, x)(1 + r + r²) ⩽ C gaussianDecay α t x`, `r = |x|²/t`. -/
private theorem exists_poly_le_gaussianDecay {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      homogenizedHeatKernel A t x * (1 + euclideanSq x / t + (euclideanSq x / t) ^ 2) ≤
        C * gaussianDecay α t x := by
  obtain ⟨C, hC, hb⟩ := exists_poly_mul_homogenizedHeatKernel_le hsymm hA hα
    (c₀ := 1) (c₁ := 1) (c₂ := 1) zero_le_one zero_le_one zero_le_one
  refine ⟨C, hC, fun t ht x => ?_⟩
  have h := hb t ht x
  simp only [one_mul] at h
  exact h.trans_eq (mul_gaussianDecay_eq C α t x)

/-- The data used in the coordinate bounds: the frame bounds `|(A⁻¹x)_i| ⩽ |x|`,
`|(A⁻¹)_{ij}| ⩽ 1` and `P̄ ⩾ 0`. -/
private theorem frame_data_g2 {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) :
    (∀ x : Vec d, ∀ i, |(A⁻¹ *ᵥ x) i| ≤ euclideanNorm x) ∧ (∀ i j, |A⁻¹ i j| ≤ 1) ∧
      ∀ t : ℝ, 0 < t → ∀ x : Vec d, 0 ≤ homogenizedHeatKernel A t x := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  exact ⟨fun x i => abs_inv_mulVec_apply_le hQ hlam hinv x i,
    fun i j => abs_inv_apply_le_one hQ hlam hinv i j,
    fun t ht x => homogenizedHeatKernel_nonneg (by linarith [one_le_det_of_frame hlam hdet]) ht x⟩

/-- **`√t |∂_iP̄(t, x)| ⩽ C gaussianDecay α t x`**, `α ∈ (0, Λ⁻¹)`. -/
theorem exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay {A : Mat d}
    (hsymm : A.transpose = A) {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : Vec d, ∀ i : Fin d,
      Real.sqrt t * |coordinateDerivative i (homogenizedHeatKernel A t) x| ≤
        C * gaussianDecay α t x := by
  obtain ⟨hbx, -, hP⟩ := frame_data_g2 hsymm hA
  obtain ⟨C, hC, hb⟩ := exists_poly_le_gaussianDecay hsymm hA hα
  refine ⟨C, hC, fun t ht x i => le_trans ?_ (hb t ht x)⟩
  have hp := hP t ht x
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ s ^ 2 = t := ⟨√t, Real.sqrt_pos.2 ht, Real.sq_sqrt ht.le⟩
  rw [coordinateDerivative_homogenizedHeatKernel hsymm, Real.sqrt_sq hs.le, abs_mul,
    abs_of_nonneg hp, ← euclideanNorm_sq_g2 x]
  set p := homogenizedHeatKernel A (s ^ 2) x
  set n := euclideanNorm x
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hbi := hbx x i
  calc s * (p * |-(A⁻¹ *ᵥ x) i / (2 * s ^ 2)|)
      = p * (|(A⁻¹ *ᵥ x) i| / (2 * s)) := by
        rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * s ^ 2)]
        field_simp
    _ ≤ p * (n / (2 * s)) := by gcongr
    _ ≤ p * (1 + n ^ 2 / s ^ 2 + (n ^ 2 / s ^ 2) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hp
        have hu : n / (2 * s) = (n / s) / 2 := by field_simp
        rw [hu, ← div_pow]
        have hu0 : 0 ≤ n / s := div_nonneg hn hs.le
        nlinarith [sq_nonneg (n / s - 1), sq_nonneg (n / s), pow_nonneg (sq_nonneg (n / s)) 2]

/-- **`t |∂_i∂_jP̄(t, x)| ⩽ C gaussianDecay α t x`**, `α ∈ (0, Λ⁻¹)`. -/
theorem exists_coordinateDerivative_two_homogenizedHeatKernel_le_gaussianDecay {A : Mat d}
    (hsymm : A.transpose = A) {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : Vec d, ∀ i j : Fin d,
      t * |coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel A t)) x| ≤
        C * gaussianDecay α t x := by
  obtain ⟨hbx, hM, hP⟩ := frame_data_g2 hsymm hA
  obtain ⟨C, hC, hb⟩ := exists_poly_le_gaussianDecay hsymm hA hα
  refine ⟨C, hC, fun t ht x i j => le_trans ?_ (hb t ht x)⟩
  have hp := hP t ht x
  rw [coordinateDerivative_two_homogenizedHeatKernel hsymm, abs_mul, abs_of_nonneg hp,
    ← euclideanNorm_sq_g2 x]
  set p := homogenizedHeatKernel A t x
  set n := euclideanNorm x
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have h2 : |(A⁻¹ *ᵥ x) i * (A⁻¹ *ᵥ x) j / (4 * t ^ 2) - A⁻¹ i j / (2 * t)| ≤
      n ^ 2 / (4 * t ^ 2) + 1 / (2 * t) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * t ^ 2), sq n]
      gcongr
      · exact hbx x i
      · exact hbx x j
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * t)]
      gcongr
      exact hM i j
  calc t * (p * |(A⁻¹ *ᵥ x) i * (A⁻¹ *ᵥ x) j / (4 * t ^ 2) - A⁻¹ i j / (2 * t)|)
      ≤ t * (p * (n ^ 2 / (4 * t ^ 2) + 1 / (2 * t))) := by gcongr
    _ = p * (1 / 2 + 1 / 4 * (n ^ 2 / t)) := by
        field_simp
        ring
    _ ≤ p * (1 + n ^ 2 / t + (n ^ 2 / t) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hp
        have : 0 ≤ n ^ 2 / t := by positivity
        nlinarith [sq_nonneg (n ^ 2 / t)]

/-- **`t^{3/2} |∂_i∂_j∂_kP̄(t, x)| ⩽ C gaussianDecay α t x`**, `α ∈ (0, Λ⁻¹)`. -/
theorem exists_coordinateDerivative_three_homogenizedHeatKernel_le_gaussianDecay {A : Mat d}
    (hsymm : A.transpose = A) {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : Vec d, ∀ i j k : Fin d,
      t * Real.sqrt t * |coordinateDerivative i
          (coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel A t))) x| ≤
        C * gaussianDecay α t x := by
  obtain ⟨hbx, hM, hP⟩ := frame_data_g2 hsymm hA
  obtain ⟨C, hC, hb⟩ := exists_poly_le_gaussianDecay hsymm hA hα
  refine ⟨C, hC, fun t ht x i j k => le_trans ?_ (hb t ht x)⟩
  have hp := hP t ht x
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ s ^ 2 = t := ⟨√t, Real.sqrt_pos.2 ht, Real.sq_sqrt ht.le⟩
  rw [coordinateDerivative_three_homogenizedHeatKernel hsymm, Real.sqrt_sq hs.le, abs_mul,
    abs_of_nonneg hp, ← euclideanNorm_sq_g2 x]
  set p := homogenizedHeatKernel A (s ^ 2) x
  set n := euclideanNorm x
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hbm : ∀ a b c : Fin d, |(A⁻¹ *ᵥ x) a * A⁻¹ b c| ≤ n := fun a b c => by
    rw [abs_mul]
    calc |(A⁻¹ *ᵥ x) a| * |A⁻¹ b c| ≤ n * 1 :=
          mul_le_mul (hbx x a) (hM b c) (abs_nonneg _) hn
      _ = n := mul_one n
  have h3 : |-((A⁻¹ *ᵥ x) i * (A⁻¹ *ᵥ x) j * (A⁻¹ *ᵥ x) k) / (8 * (s ^ 2) ^ 3) +
        ((A⁻¹ *ᵥ x) i * A⁻¹ j k + (A⁻¹ *ᵥ x) j * A⁻¹ i k + (A⁻¹ *ᵥ x) k * A⁻¹ i j) /
          (4 * (s ^ 2) ^ 2)| ≤
      n * n * n / (8 * (s ^ 2) ^ 3) + (n + n + n) / (4 * (s ^ 2) ^ 2) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 8 * (s ^ 2) ^ 3), abs_mul,
        abs_mul]
      gcongr
      · exact hbx x i
      · exact hbx x j
      · exact hbx x k
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * (s ^ 2) ^ 2)]
      gcongr
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
        (add_le_add (add_le_add (hbm i j k) (hbm j i k)) (hbm k i j))
  calc s ^ 2 * s * (p * |-((A⁻¹ *ᵥ x) i * (A⁻¹ *ᵥ x) j * (A⁻¹ *ᵥ x) k) / (8 * (s ^ 2) ^ 3) +
        ((A⁻¹ *ᵥ x) i * A⁻¹ j k + (A⁻¹ *ᵥ x) j * A⁻¹ i k + (A⁻¹ *ᵥ x) k * A⁻¹ i j) /
          (4 * (s ^ 2) ^ 2)|)
      ≤ s ^ 2 * s * (p * (n * n * n / (8 * (s ^ 2) ^ 3) + (n + n + n) / (4 * (s ^ 2) ^ 2))) := by
        gcongr
    _ = p * ((n / s) ^ 3 / 8 + 3 / 4 * (n / s)) := by
        field_simp
        ring
    _ ≤ p * (1 + n ^ 2 / s ^ 2 + (n ^ 2 / s ^ 2) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hp
        rw [← div_pow]
        have hu0 : 0 ≤ n / s := div_nonneg hn hs.le
        nlinarith [sq_nonneg (n / s - 1), sq_nonneg (n / s), sq_nonneg ((n / s) ^ 2 - n / s),
          pow_nonneg hu0 3, pow_nonneg hu0 4]

/-! ## The printed display (proof of Lemma 8.24) -/

/-- The squared, weighted form of a bound by `gaussianDecay α' t x` with `α' = (Λ⁻¹ + α)/2`:
`M² exp(α|x|²/(2t)) ⩽ C² t^{-d} exp(-(Λ⁻¹ − α)|x|²/(4t))`. -/
private theorem sq_mul_exp_le_of_le_gaussianDecay {Λ α M C t : ℝ} (ht : 0 < t) (x : Vec d)
    (hM0 : 0 ≤ M) (hM : M ≤ C * gaussianDecay ((Λ⁻¹ + α) / 2) t x) :
    M ^ 2 * Real.exp (α * euclideanSq x / (2 * t)) ≤
      C ^ 2 * t ^ (-(d : ℝ)) * Real.exp (-((Λ⁻¹ - α) * euclideanSq x) / (4 * t)) := by
  have e1 : (t ^ (-(d : ℝ) / 2)) ^ 2 = t ^ (-(d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (-((Λ⁻¹ + α) / 2 * euclideanSq x) / (4 * t)) ^ 2 *
      Real.exp (α * euclideanSq x / (2 * t)) =
        Real.exp (-((Λ⁻¹ - α) * euclideanSq x) / (4 * t)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  calc M ^ 2 * Real.exp (α * euclideanSq x / (2 * t))
      ≤ (C * gaussianDecay ((Λ⁻¹ + α) / 2) t x) ^ 2 * Real.exp (α * euclideanSq x / (2 * t)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM0 hM 2) (Real.exp_pos _).le
    _ = C ^ 2 * (t ^ (-(d : ℝ) / 2)) ^ 2 *
          (Real.exp (-((Λ⁻¹ + α) / 2 * euclideanSq x) / (4 * t)) ^ 2 *
            Real.exp (α * euclideanSq x / (2 * t))) := by
        rw [gaussianDecay]
        ring
    _ = C ^ 2 * t ^ (-(d : ℝ)) * Real.exp (-((Λ⁻¹ - α) * euclideanSq x) / (4 * t)) := by
        rw [e1, e2]

/-- **The bound on the derivatives of `P̄` in the proof of Lemma 8.24**, AKM.txt 20942–20953,
coordinatewise: for `α ∈ [0, Λ⁻¹)` there is `C(α, d, Λ)` with, for `k = 1, 2, 3`,
`t^k |∂^kP̄(t, x)|² exp(α|x|²/(2t)) ⩽ C t^{-d} exp(-(Λ⁻¹ − α)|x|²/(4t))`
(the book writes it at `x − y`). -/
theorem exists_derivatives_homogenizedHeatKernel_weighted_sq_le {A : Mat d}
    (hsymm : A.transpose = A) {Λ : ℝ} (hA : HomogenizedMatrixBounds A Λ) {α : ℝ}
    (hα : α ∈ Ico (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ x : Vec d, ∀ i j k : Fin d,
      t * coordinateDerivative i (homogenizedHeatKernel A t) x ^ 2 *
          Real.exp (α * euclideanSq x / (2 * t)) ≤
        C * t ^ (-(d : ℝ)) * Real.exp (-((Λ⁻¹ - α) * euclideanSq x) / (4 * t)) ∧
      t ^ 2 * coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel A t)) x ^ 2 *
          Real.exp (α * euclideanSq x / (2 * t)) ≤
        C * t ^ (-(d : ℝ)) * Real.exp (-((Λ⁻¹ - α) * euclideanSq x) / (4 * t)) ∧
      t ^ 3 * coordinateDerivative i (coordinateDerivative j
            (coordinateDerivative k (homogenizedHeatKernel A t))) x ^ 2 *
          Real.exp (α * euclideanSq x / (2 * t)) ≤
        C * t ^ (-(d : ℝ)) * Real.exp (-((Λ⁻¹ - α) * euclideanSq x) / (4 * t)) := by
  have hα' : (Λ⁻¹ + α) / 2 ∈ Ioo (0 : ℝ) Λ⁻¹ :=
    ⟨by linarith [hα.1, hα.2], by linarith [hα.2]⟩
  obtain ⟨C₁, hC₁, h₁⟩ :=
    exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay hsymm hA hα'
  obtain ⟨C₂, hC₂, h₂⟩ :=
    exists_coordinateDerivative_two_homogenizedHeatKernel_le_gaussianDecay hsymm hA hα'
  obtain ⟨C₃, hC₃, h₃⟩ :=
    exists_coordinateDerivative_three_homogenizedHeatKernel_le_gaussianDecay hsymm hA hα'
  refine ⟨C₁ ^ 2 + C₂ ^ 2 + C₃ ^ 2, by positivity, fun t ht x i j k => ?_⟩
  have hR : 0 ≤ t ^ (-(d : ℝ)) * Real.exp (-((Λ⁻¹ - α) * euclideanSq x) / (4 * t)) :=
    mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
  have hst := Real.sq_sqrt ht.le
  have key : ∀ (M c : ℝ), 0 ≤ M → M ≤ c * gaussianDecay ((Λ⁻¹ + α) / 2) t x → c ^ 2 ≤
      C₁ ^ 2 + C₂ ^ 2 + C₃ ^ 2 →
      M ^ 2 * Real.exp (α * euclideanSq x / (2 * t)) ≤
        (C₁ ^ 2 + C₂ ^ 2 + C₃ ^ 2) * t ^ (-(d : ℝ)) *
          Real.exp (-((Λ⁻¹ - α) * euclideanSq x) / (4 * t)) := by
    intro M c hM0 hM hc
    refine (sq_mul_exp_le_of_le_gaussianDecay ht x hM0 hM).trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hc hR
  refine ⟨?_, ?_, ?_⟩
  · have e : t * coordinateDerivative i (homogenizedHeatKernel A t) x ^ 2 =
        (Real.sqrt t * |coordinateDerivative i (homogenizedHeatKernel A t) x|) ^ 2 := by
      rw [mul_pow, hst, sq_abs]
    rw [e]
    exact key _ C₁ (by positivity) (h₁ t ht x i) (by nlinarith [sq_nonneg C₂, sq_nonneg C₃])
  · have e : t ^ 2 * coordinateDerivative i
          (coordinateDerivative j (homogenizedHeatKernel A t)) x ^ 2 =
        (t * |coordinateDerivative i
          (coordinateDerivative j (homogenizedHeatKernel A t)) x|) ^ 2 := by
      rw [mul_pow, sq_abs]
    rw [e]
    exact key _ C₂ (by positivity) (h₂ t ht x i j) (by nlinarith [sq_nonneg C₁, sq_nonneg C₃])
  · have e : t ^ 3 * coordinateDerivative i (coordinateDerivative j
          (coordinateDerivative k (homogenizedHeatKernel A t))) x ^ 2 =
        (t * Real.sqrt t * |coordinateDerivative i (coordinateDerivative j
          (coordinateDerivative k (homogenizedHeatKernel A t))) x|) ^ 2 := by
      rw [mul_pow, mul_pow, hst, sq_abs]
      ring
    rw [e]
    exact key _ C₃ (by positivity) (h₃ t ht x i j k) (by nlinarith [sq_nonneg C₁, sq_nonneg C₂])

end QSH
