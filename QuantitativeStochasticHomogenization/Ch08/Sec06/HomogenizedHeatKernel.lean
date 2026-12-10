import QuantitativeStochasticHomogenization.Ch08.Sec06.Statements
import QuantitativeStochasticHomogenization.Ch09.HomogenizedKernel

/-!
# Section 8.6: the homogenized heat kernel `P̄` and its derivative bounds

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
(8.45)–(8.46) (AKM.txt 19869–19881) and the Gaussian bound on the derivatives of `P̄` in the
proof of Lemma 8.24 (AKM.txt 20942–20953):

"On the other hand, there exists `C(α, d, Λ) < ∞` such that
`max_{k ∈ {1,2,3}} t^k |∇^kP̄(t, x − y)|² exp(α|x − y|²/(2t))
⩽ C t^{-d} exp(−(Λ⁻¹ − α)|x − y|²/(4t))`."

The calculus of `P̄ = homogenizedHeatKernel A` is in `Ch09/HomogenizedKernel.lean` (smoothness
`contDiff_homogenizedHeatKernel`, mass one `integral_homogenizedHeatKernel`, the heat equation
(8.46) `hasDerivAt_homogenizedHeatKernel_heat`, the first and second derivatives, and the
Gaussian bounds of `P̄`, `∇P̄`, `∇²P̄`, `∂ₜP̄`, `∂ₜ∇P̄`). Added here:

* the same bounds written with the envelope `gaussianDecay α t x = t^{-d/2} exp(-α|x|²/(4t))` of
  Section 8.6 (`exists_homogenizedHeatKernel_le_gaussianDecay`, ...), with a constant chosen
  before the matrix: `C(α, d, Λ)` as printed, `∃ C, ∀ A, ...`. The Gaussian absorption
  `(|x|²/t)^m P̄ ⩽ (4π)^{-d/2} m!/ε^m · t^{-d/2} exp(-α|x|²/(4t))`, `ε = (Λ⁻¹ - α)/4`
  (`pow_mul_homogenizedHeatKernel_le_gaussianDecay`), is the proof of `Ch09`'s
  `exists_pow_mul_homogenizedHeatKernel_le` with its explicit constant;
* the third derivatives `∂_i∂_j∂_kP̄` (`coordinateDerivative_three_homogenizedHeatKernel`);
* the coordinate bounds `t^{k/2}|∂^kP̄(t, x)| ⩽ C gaussianDecay α t x`, `k = 1, 2, 3`, for
  `α ∈ (0, Λ⁻¹)`, `C(α, d, Λ)`;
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

/-! ## The Gaussian bound with a polynomial weight, with a constant independent of the matrix

The bounds of `Ch09/HomogenizedKernel.lean` choose their constant after the matrix `A`. Their
proofs give the explicit constant `(4π)^{-d/2} m!/ε^m`, `ε = (Λ⁻¹ - α)/4`, which depends on
`(d, Λ, α, m)` only; it is restated here, so that the constants of this module are chosen
before `A`, as in the print ("`C(α, d, Λ)`") and in the statements of Section 8.6. -/

private theorem euclideanNorm_smul_g2 (c : ℝ) (v : Vec d) :
    euclideanNorm (c • v) = |c| * euclideanNorm v := by
  unfold euclideanNorm euclideanSq dot
  have h : ∑ i, (c • v) i * (c • v) i = c ^ 2 * ∑ i, v i * v i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- `r^m e^{-εr} ⩽ m!/ε^m`. -/
private theorem pow_mul_exp_neg_le_g2 (m : ℕ) {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) :
    r ^ m * Real.exp (-(ε * r)) ≤ m.factorial / ε ^ m := by
  have h := Real.pow_div_factorial_le_exp (ε * r) (mul_nonneg hε.le hr) m
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  rw [div_le_iff₀ hf, mul_pow] at h
  rw [le_div_iff₀ (by positivity)]
  calc r ^ m * Real.exp (-(ε * r)) * ε ^ m = (ε ^ m * r ^ m) * Real.exp (-(ε * r)) := by ring
    _ ≤ (Real.exp (ε * r) * m.factorial) * Real.exp (-(ε * r)) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = m.factorial := by
        rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          mul_one]

/-- The constant `(4π)^{-d/2} m!/ε^m`, `ε = (Λ⁻¹ - α)/4`. -/
def gaussianWeightConst (d : ℕ) (Λ α : ℝ) (m : ℕ) : ℝ :=
  (4 * Real.pi) ^ (-(d : ℝ) / 2) * (m.factorial / ((Λ⁻¹ - α) / 4) ^ m)

/-- The constant `c₀K₀ + c₁K₁ + c₂K₂`, `K_m = gaussianWeightConst d Λ α m`. -/
def gaussianPolyConst (d : ℕ) (Λ α c₀ c₁ c₂ : ℝ) : ℝ :=
  c₀ * gaussianWeightConst d Λ α 0 + c₁ * gaussianWeightConst d Λ α 1 +
    c₂ * gaussianWeightConst d Λ α 2

theorem gaussianWeightConst_nonneg {Λ α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) (m : ℕ) :
    0 ≤ gaussianWeightConst d Λ α m := by
  have hε : 0 < (Λ⁻¹ - α) / 4 := by linarith [hα.2]
  unfold gaussianWeightConst
  positivity

theorem gaussianPolyConst_nonneg {Λ α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) {c₀ c₁ c₂ : ℝ}
    (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) : 0 ≤ gaussianPolyConst d Λ α c₀ c₁ c₂ := by
  have := gaussianWeightConst_nonneg (d := d) hα
  unfold gaussianPolyConst
  have := this 0
  have := gaussianWeightConst_nonneg (d := d) hα 1
  have := gaussianWeightConst_nonneg (d := d) hα 2
  positivity

/-- **The Gaussian bound with a polynomial weight, uniform in the matrix** (the proof of
`exists_pow_mul_homogenizedHeatKernel_le` with its explicit constant): for `α ∈ (0, Λ⁻¹)`,
`(|x|²/t)^m P̄(t, x) ⩽ gaussianWeightConst d Λ α m · t^{-d/2} exp(-α|x|²/(4t))`. -/
theorem pow_mul_homogenizedHeatKernel_le_gaussianDecay {Λ α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹)
    (m : ℕ) {A : Mat d} (hsymm : A.transpose = A) (hA : HomogenizedMatrixBounds A Λ) {t : ℝ}
    (ht : 0 < t) (x : Vec d) :
    (euclideanSq x / t) ^ m * homogenizedHeatKernel A t x ≤
      gaussianWeightConst d Λ α m * gaussianDecay α t x := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  set ε := (Λ⁻¹ - α) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith [hα.2]
  have hdet1 := one_le_det_of_frame hlam hdet
  have hr0 : 0 ≤ euclideanSq x / t := div_nonneg (euclideanSq_nonneg_g2 x) ht.le
  have hP : homogenizedHeatKernel A t x ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) *
      (Real.exp (-α * euclideanSq x / (4 * t)) * Real.exp (-(ε * (euclideanSq x / t)))) := by
    unfold homogenizedHeatKernel
    have hd1 : A.det ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hdet1 (by norm_num)
    have hq := (homogenizedKernel_frame_bounds hQ hlam hinv x).1
    rw [← Real.exp_add, Real.mul_rpow (by positivity) ht.le]
    have he : -α * euclideanSq x / (4 * t) + -(ε * (euclideanSq x / t)) =
        -(euclideanSq x / Λ) / (4 * t) := by
      rw [hε]
      field_simp
      ring
    rw [he]
    calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * A.det ^ (-(1 / 2 : ℝ)) *
          Real.exp (-dot x (A⁻¹ *ᵥ x) / (4 * t))
        ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * 1 *
          Real.exp (-dot x (A⁻¹ *ᵥ x) / (4 * t)) := by gcongr
      _ ≤ _ := by
          rw [mul_one]
          gcongr
  calc (euclideanSq x / t) ^ m * homogenizedHeatKernel A t x
      ≤ (euclideanSq x / t) ^ m * ((4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) *
          (Real.exp (-α * euclideanSq x / (4 * t)) *
            Real.exp (-(ε * (euclideanSq x / t))))) :=
        mul_le_mul_of_nonneg_left hP (pow_nonneg hr0 m)
    _ = (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) *
          Real.exp (-α * euclideanSq x / (4 * t)) *
          ((euclideanSq x / t) ^ m * Real.exp (-(ε * (euclideanSq x / t)))) := by ring
    _ ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) *
          Real.exp (-α * euclideanSq x / (4 * t)) * (m.factorial / ε ^ m) :=
        mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le_g2 m hε0 hr0) (by positivity)
    _ = gaussianWeightConst d Λ α m * gaussianDecay α t x := by
        rw [gaussianWeightConst, gaussianDecay, ← hε]
        simp only [neg_mul]
        ring

/-- **The Gaussian bound with a quadratic weight, uniform in the matrix**:
`P̄(t, x)(c₀ + c₁r + c₂r²) ⩽ gaussianPolyConst d Λ α c₀ c₁ c₂ · gaussianDecay α t x`,
`r = |x|²/t`. -/
theorem poly_mul_homogenizedHeatKernel_le_gaussianDecay {Λ α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹)
    {A : Mat d} (hsymm : A.transpose = A) (hA : HomogenizedMatrixBounds A Λ) {t : ℝ}
    (ht : 0 < t) (x : Vec d) {c₀ c₁ c₂ : ℝ} (h₀ : 0 ≤ c₀) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) :
    homogenizedHeatKernel A t x *
        (c₀ + c₁ * (euclideanSq x / t) + c₂ * (euclideanSq x / t) ^ 2) ≤
      gaussianPolyConst d Λ α c₀ c₁ c₂ * gaussianDecay α t x := by
  have e0 := pow_mul_homogenizedHeatKernel_le_gaussianDecay hα 0 hsymm hA ht x
  have e1 := pow_mul_homogenizedHeatKernel_le_gaussianDecay hα 1 hsymm hA ht x
  have e2 := pow_mul_homogenizedHeatKernel_le_gaussianDecay hα 2 hsymm hA ht x
  rw [pow_zero, one_mul] at e0
  rw [pow_one] at e1
  calc homogenizedHeatKernel A t x *
        (c₀ + c₁ * (euclideanSq x / t) + c₂ * (euclideanSq x / t) ^ 2)
      = c₀ * homogenizedHeatKernel A t x +
          c₁ * ((euclideanSq x / t) * homogenizedHeatKernel A t x) +
          c₂ * ((euclideanSq x / t) ^ 2 * homogenizedHeatKernel A t x) := by ring
    _ ≤ c₀ * (gaussianWeightConst d Λ α 0 * gaussianDecay α t x) +
          c₁ * (gaussianWeightConst d Λ α 1 * gaussianDecay α t x) +
          c₂ * (gaussianWeightConst d Λ α 2 * gaussianDecay α t x) := by gcongr
    _ = gaussianPolyConst d Λ α c₀ c₁ c₂ * gaussianDecay α t x := by
        unfold gaussianPolyConst
        ring

/-! ## The bounds of `P̄`, `∇P̄`, `∇²P̄`, `∂ₜP̄`, `∂ₜ∇P̄` with a constant independent of `A`

The pointwise steps are those of the corresponding theorems of `Ch09/HomogenizedKernel.lean`. -/

/-- **`0 ⩽ P̄(t, x) ⩽ C t^{-d/2} exp(-α|x|²/(4t))`**, `α ∈ (0, Λ⁻¹)`, `C(α, d, Λ)`. -/
theorem exists_homogenizedHeatKernel_le_gaussianDecay {Λ α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ t : ℝ, 0 < t → ∀ x : Vec d,
        0 ≤ homogenizedHeatKernel A t x ∧
          homogenizedHeatKernel A t x ≤ C * gaussianDecay α t x := by
  refine ⟨gaussianWeightConst d Λ α 0, gaussianWeightConst_nonneg hα 0,
    fun A hsymm hA t ht x => ⟨?_, ?_⟩⟩
  · obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
    exact homogenizedHeatKernel_nonneg (by linarith [one_le_det_of_frame hlam hdet]) ht x
  · simpa using pow_mul_homogenizedHeatKernel_le_gaussianDecay hα 0 hsymm hA ht x

/-- **`√t |∇P̄(t, x)| ⩽ C t^{-d/2} exp(-α|x|²/(4t))`**, `α ∈ (0, Λ⁻¹)`, `C(α, d, Λ)`. -/
theorem exists_gradient_homogenizedHeatKernel_le_gaussianDecay {Λ α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ t : ℝ, 0 < t → ∀ x : Vec d,
        Real.sqrt t * euclideanNorm (gradient (homogenizedHeatKernel A t) x) ≤
          C * gaussianDecay α t x := by
  refine ⟨gaussianPolyConst d Λ α (1 / 4) (1 / 4) 0,
    gaussianPolyConst_nonneg hα (by norm_num) (by norm_num) le_rfl,
    fun A hsymm hA t ht x => le_trans ?_ (poly_mul_homogenizedHeatKernel_le_gaussianDecay hα
      hsymm hA ht x (by norm_num) (by norm_num) le_rfl)⟩
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ s ^ 2 = t := ⟨√t, Real.sqrt_pos.2 ht, Real.sq_sqrt ht.le⟩
  have hp := homogenizedHeatKernel_nonneg (by linarith [one_le_det_of_frame hlam hdet]) ht x
  have hv : euclideanNorm (A⁻¹ *ᵥ x) ≤ euclideanNorm x :=
    Real.sqrt_le_sqrt (homogenizedKernel_frame_bounds hQ hlam hinv x).2.2
  rw [gradient_homogenizedHeatKernel hsymm, euclideanNorm_smul_g2, Real.sqrt_sq hs.le,
    ← euclideanNorm_sq_g2 x, abs_div, abs_neg, abs_of_nonneg hp,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * s ^ 2)]
  set p := homogenizedHeatKernel A (s ^ 2) x
  set n := euclideanNorm x
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  calc s * (p / (2 * s ^ 2) * euclideanNorm (A⁻¹ *ᵥ x)) ≤ s * (p / (2 * s ^ 2) * n) := by
        gcongr
    _ = p * (2 * s * n) / (4 * s ^ 2) := by field_simp; ring
    _ ≤ p * (s ^ 2 + n ^ 2) / (4 * s ^ 2) := by
        gcongr
        nlinarith [sq_nonneg (s - n)]
    _ = p * (1 / 4 + 1 / 4 * (n ^ 2 / s ^ 2) + 0 * (n ^ 2 / s ^ 2) ^ 2) := by
        field_simp
        ring

/-- **`t |∇²P̄(t, x)| ⩽ C t^{-d/2} exp(-α|x|²/(4t))`**, `α ∈ (0, Λ⁻¹)`, `C(α, d, Λ)`. -/
theorem exists_hessianNorm_homogenizedHeatKernel_le_gaussianDecay {Λ α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ t : ℝ, 0 < t → ∀ x : Vec d,
        t * hessianNorm (homogenizedHeatKernel A t) x ≤ C * gaussianDecay α t x := by
  refine ⟨gaussianPolyConst d Λ α (d / 2) (d / 4) 0,
    gaussianPolyConst_nonneg hα (by positivity) (by positivity) le_rfl,
    fun A hsymm hA t ht x => le_trans ?_ (poly_mul_homogenizedHeatKernel_le_gaussianDecay hα
      hsymm hA ht x (by positivity) (by positivity) le_rfl)⟩
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hp := homogenizedHeatKernel_nonneg (by linarith [one_le_det_of_frame hlam hdet]) ht x
  set p := homogenizedHeatKernel A t x
  have hn2 := euclideanNorm_sq_g2 x
  set n := euclideanNorm x
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hM : ∀ i j, |coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel A t)) x|
      ≤ p * (n ^ 2 / (4 * t ^ 2) + 1 / (2 * t)) := by
    intro i j
    rw [coordinateDerivative_two_homogenizedHeatKernel hsymm, abs_mul, abs_of_nonneg hp]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) hp
    · rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * t ^ 2), sq n]
      gcongr
      · exact abs_inv_mulVec_apply_le hQ hlam hinv x i
      · exact abs_inv_mulVec_apply_le hQ hlam hinv x j
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * t)]
      gcongr
      exact abs_inv_apply_le_one hQ hlam hinv i j
  calc t * hessianNorm (homogenizedHeatKernel A t) x
      ≤ t * (d * (p * (n ^ 2 / (4 * t ^ 2) + 1 / (2 * t)))) :=
        mul_le_mul_of_nonneg_left (hessianNorm_le_of_abs_le (by positivity) hM) ht.le
    _ = p * (d / 2 + d / 4 * (euclideanSq x / t) + 0 * (euclideanSq x / t) ^ 2) := by
        rw [← hn2]
        field_simp
        ring

/-- **`t |∂ₜP̄(t, x)| ⩽ C t^{-d/2} exp(-α|x|²/(4t))`**, `α ∈ (0, Λ⁻¹)`, `C(α, d, Λ)`. -/
theorem exists_deriv_time_homogenizedHeatKernel_le_gaussianDecay {Λ α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ t : ℝ, 0 < t → ∀ x : Vec d,
        t * |deriv (fun τ => homogenizedHeatKernel A τ x) t| ≤ C * gaussianDecay α t x := by
  refine ⟨gaussianPolyConst d Λ α (d / 2) (1 / 4) 0,
    gaussianPolyConst_nonneg hα (by positivity) (by norm_num) le_rfl,
    fun A hsymm hA t ht x => le_trans ?_ (poly_mul_homogenizedHeatKernel_le_gaussianDecay hα
      hsymm hA ht x (by positivity) (by norm_num) le_rfl)⟩
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hp := homogenizedHeatKernel_nonneg (by linarith [one_le_det_of_frame hlam hdet]) ht x
  have hΛ : 0 < Λ := inv_pos.mp (hα.1.trans hα.2)
  obtain ⟨hq0, hq1, -⟩ := homogenizedKernel_frame_bounds hQ hlam hinv x
  have hq : 0 ≤ dot x (A⁻¹ *ᵥ x) :=
    (div_nonneg (euclideanSq_nonneg_g2 x) hΛ.le).trans hq0
  rw [(hasDerivAt_homogenizedHeatKernel_time A ht x).deriv, abs_mul, abs_of_nonneg hp]
  set p := homogenizedHeatKernel A t x
  have h1 : |-(d : ℝ) / (2 * t) + dot x (A⁻¹ *ᵥ x) / (4 * t ^ 2)| ≤
      d / (2 * t) + euclideanSq x / (4 * t ^ 2) := by
    refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [abs_div, abs_neg, Nat.abs_cast, abs_of_pos (by positivity : (0 : ℝ) < 2 * t)]
    · rw [abs_of_nonneg (div_nonneg hq (by positivity))]
      exact div_le_div_of_nonneg_right hq1 (by positivity)
  calc t * (p * |-(d : ℝ) / (2 * t) + dot x (A⁻¹ *ᵥ x) / (4 * t ^ 2)|)
      ≤ t * (p * (d / (2 * t) + euclideanSq x / (4 * t ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hp) ht.le
    _ = p * (d / 2 + 1 / 4 * (euclideanSq x / t) + 0 * (euclideanSq x / t) ^ 2) := by
        field_simp
        ring

/-- **`t^{3/2} |∂ₜ∂_iP̄(t, x)| ⩽ C t^{-d/2} exp(-α|x|²/(4t))`**, `α ∈ (0, Λ⁻¹)`,
`C(α, d, Λ)`. -/
theorem exists_deriv_time_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay
    {Λ α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ t : ℝ, 0 < t → ∀ x : Vec d, ∀ i : Fin d,
        t * Real.sqrt t *
            |deriv (fun τ => coordinateDerivative i (homogenizedHeatKernel A τ) x) t| ≤
          C * gaussianDecay α t x := by
  have hc0 : 0 ≤ (d : ℝ) / 4 + 1 / 2 := by positivity
  refine ⟨gaussianPolyConst d Λ α (((d : ℝ) / 4 + 1 / 2) / 2) (((d : ℝ) / 4 + 1 / 2) / 2 + 1 / 16)
      (1 / 16), gaussianPolyConst_nonneg hα (by positivity) (by positivity) (by norm_num),
    fun A hsymm hA t ht x i => le_trans ?_ (poly_mul_homogenizedHeatKernel_le_gaussianDecay hα
      hsymm hA ht x (by positivity) (by positivity) (by norm_num))⟩
  set c : ℝ := d / 4 + 1 / 2 with hc
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hp := homogenizedHeatKernel_nonneg (by linarith [one_le_det_of_frame hlam hdet]) ht x
  have hΛ : 0 < Λ := inv_pos.mp (hα.1.trans hα.2)
  obtain ⟨hq0, hq1, -⟩ := homogenizedKernel_frame_bounds hQ hlam hinv x
  have hq : 0 ≤ dot x (A⁻¹ *ᵥ x) :=
    (div_nonneg (euclideanSq_nonneg_g2 x) hΛ.le).trans hq0
  have ha := abs_inv_mulVec_apply_le hQ hlam hinv x i
  rw [(hasDerivAt_coordinateDerivative_homogenizedHeatKernel_time hsymm ht x i).deriv]
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ s ^ 2 = t := ⟨√t, Real.sqrt_pos.2 ht, Real.sq_sqrt ht.le⟩
  rw [Real.sqrt_sq hs.le, ← euclideanNorm_sq_g2 x]
  rw [← euclideanNorm_sq_g2 x] at hq1
  set p := homogenizedHeatKernel A (s ^ 2) x
  set n := euclideanNorm x
  set a := (A⁻¹ *ᵥ x) i
  set q := dot x (A⁻¹ *ᵥ x)
  have hn : 0 ≤ n := Real.sqrt_nonneg _
  have hD : |p * (-(d : ℝ) / (2 * s ^ 2) + q / (4 * (s ^ 2) ^ 2)) * (-a / (2 * s ^ 2)) +
      p * (a / (2 * (s ^ 2) ^ 2))| ≤
      p * (d / (2 * s ^ 2) + n ^ 2 / (4 * s ^ 4)) * (n / (2 * s ^ 2)) + p * (n / (2 * s ^ 4)) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_nonneg hp]
      have hX : |-(d : ℝ) / (2 * s ^ 2) + q / (4 * (s ^ 2) ^ 2)| ≤
          d / (2 * s ^ 2) + n ^ 2 / (4 * s ^ 4) := by
        refine (abs_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
        · rw [abs_div, abs_neg, Nat.abs_cast, abs_of_pos (by positivity : (0 : ℝ) < 2 * s ^ 2)]
        · rw [abs_of_nonneg (div_nonneg hq (by positivity)), show (s ^ 2) ^ 2 = s ^ 4 by ring]
          exact div_le_div_of_nonneg_right hq1 (by positivity)
      have hY : |-a / (2 * s ^ 2)| ≤ n / (2 * s ^ 2) := by
        rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * s ^ 2)]
        exact div_le_div_of_nonneg_right ha (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hX hp) hY (abs_nonneg _)
        (mul_nonneg hp (by positivity))
    · rw [abs_mul, abs_of_nonneg hp, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * (s ^ 2) ^ 2), show (s ^ 2) ^ 2 = s ^ 4 by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ha (by positivity)) hp
  calc s ^ 2 * s * |p * (-(d : ℝ) / (2 * s ^ 2) + q / (4 * (s ^ 2) ^ 2)) * (-a / (2 * s ^ 2)) +
        p * (a / (2 * (s ^ 2) ^ 2))|
      ≤ s ^ 2 * s * (p * (d / (2 * s ^ 2) + n ^ 2 / (4 * s ^ 4)) * (n / (2 * s ^ 2)) +
          p * (n / (2 * s ^ 4))) := mul_le_mul_of_nonneg_left hD (by positivity)
    _ = p * (n * (8 * c * s ^ 2 + n ^ 2)) / (8 * s ^ 3) := by
        rw [hc]
        field_simp
        ring
    _ ≤ p * (c / 2 * s ^ 4 + (c / 2 + 1 / 16) * n ^ 2 * s ^ 2 + 1 / 16 * n ^ 4) / s ^ 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have key : n * (8 * c * s ^ 2 + n ^ 2) * s ≤
            8 * (c / 2 * s ^ 4 + (c / 2 + 1 / 16) * n ^ 2 * s ^ 2 + 1 / 16 * n ^ 4) := by
          nlinarith [mul_nonneg hc0 (mul_nonneg (sq_nonneg s) (sq_nonneg (s - n))),
            mul_nonneg (sq_nonneg n) (sq_nonneg (n - s))]
        calc p * (n * (8 * c * s ^ 2 + n ^ 2)) * s ^ 4
            = (p * s ^ 3) * (n * (8 * c * s ^ 2 + n ^ 2) * s) := by ring
          _ ≤ (p * s ^ 3) * (8 * (c / 2 * s ^ 4 + (c / 2 + 1 / 16) * n ^ 2 * s ^ 2 +
              1 / 16 * n ^ 4)) := mul_le_mul_of_nonneg_left key (mul_nonneg hp (by positivity))
          _ = _ := by ring
    _ = p * (c / 2 + (c / 2 + 1 / 16) * (n ^ 2 / s ^ 2) + 1 / 16 * (n ^ 2 / s ^ 2) ^ 2) := by
        field_simp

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

/-- `P̄(t, x)(1 + r + r²) ⩽ C gaussianDecay α t x`, `r = |x|²/t`, `C` independent of `A`. -/
private theorem poly_one_le_g2 {Λ α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) {A : Mat d}
    (hsymm : A.transpose = A) (hA : HomogenizedMatrixBounds A Λ) {t : ℝ} (ht : 0 < t)
    (x : Vec d) :
    homogenizedHeatKernel A t x * (1 + euclideanSq x / t + (euclideanSq x / t) ^ 2) ≤
      gaussianPolyConst d Λ α 1 1 1 * gaussianDecay α t x := by
  simpa only [one_mul] using poly_mul_homogenizedHeatKernel_le_gaussianDecay hα hsymm hA ht x
    zero_le_one zero_le_one zero_le_one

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
theorem exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay {Λ α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ t : ℝ, 0 < t → ∀ x : Vec d, ∀ i : Fin d,
      Real.sqrt t * |coordinateDerivative i (homogenizedHeatKernel A t) x| ≤
        C * gaussianDecay α t x := by
  refine ⟨gaussianPolyConst d Λ α 1 1 1, gaussianPolyConst_nonneg hα zero_le_one zero_le_one
    zero_le_one, fun A hsymm hA t ht x i => le_trans ?_ (poly_one_le_g2 hα hsymm hA ht x)⟩
  obtain ⟨hbx, -, hP⟩ := frame_data_g2 hsymm hA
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
theorem exists_coordinateDerivative_two_homogenizedHeatKernel_le_gaussianDecay {Λ α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ t : ℝ, 0 < t → ∀ x : Vec d, ∀ i j : Fin d,
      t * |coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel A t)) x| ≤
        C * gaussianDecay α t x := by
  refine ⟨gaussianPolyConst d Λ α 1 1 1, gaussianPolyConst_nonneg hα zero_le_one zero_le_one
    zero_le_one, fun A hsymm hA t ht x i j => le_trans ?_ (poly_one_le_g2 hα hsymm hA ht x)⟩
  obtain ⟨hbx, hM, hP⟩ := frame_data_g2 hsymm hA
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
theorem exists_coordinateDerivative_three_homogenizedHeatKernel_le_gaussianDecay {Λ α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ t : ℝ, 0 < t → ∀ x : Vec d, ∀ i j k : Fin d,
      t * Real.sqrt t * |coordinateDerivative i
          (coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel A t))) x| ≤
        C * gaussianDecay α t x := by
  refine ⟨gaussianPolyConst d Λ α 1 1 1, gaussianPolyConst_nonneg hα zero_le_one zero_le_one
    zero_le_one, fun A hsymm hA t ht x i j k => le_trans ?_ (poly_one_le_g2 hα hsymm hA ht x)⟩
  obtain ⟨hbx, hM, hP⟩ := frame_data_g2 hsymm hA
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
theorem exists_derivatives_homogenizedHeatKernel_weighted_sq_le {Λ α : ℝ}
    (hα : α ∈ Ico (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ t : ℝ, 0 < t → ∀ x : Vec d, ∀ i j k : Fin d,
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
    exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay (d := d) hα'
  obtain ⟨C₂, hC₂, h₂⟩ :=
    exists_coordinateDerivative_two_homogenizedHeatKernel_le_gaussianDecay (d := d) hα'
  obtain ⟨C₃, hC₃, h₃⟩ :=
    exists_coordinateDerivative_three_homogenizedHeatKernel_le_gaussianDecay (d := d) hα'
  refine ⟨C₁ ^ 2 + C₂ ^ 2 + C₃ ^ 2, by positivity, fun A hsymm hA t ht x i j k => ?_⟩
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
    exact key _ C₁ (by positivity) (h₁ A hsymm hA t ht x i)
      (by nlinarith [sq_nonneg C₂, sq_nonneg C₃])
  · have e : t ^ 2 * coordinateDerivative i
          (coordinateDerivative j (homogenizedHeatKernel A t)) x ^ 2 =
        (t * |coordinateDerivative i
          (coordinateDerivative j (homogenizedHeatKernel A t)) x|) ^ 2 := by
      rw [mul_pow, sq_abs]
    rw [e]
    exact key _ C₂ (by positivity) (h₂ A hsymm hA t ht x i j)
      (by nlinarith [sq_nonneg C₁, sq_nonneg C₃])
  · have e : t ^ 3 * coordinateDerivative i (coordinateDerivative j
          (coordinateDerivative k (homogenizedHeatKernel A t))) x ^ 2 =
        (t * Real.sqrt t * |coordinateDerivative i (coordinateDerivative j
          (coordinateDerivative k (homogenizedHeatKernel A t))) x|) ^ 2 := by
      rw [mul_pow, mul_pow, hst, sq_abs]
      ring
    rw [e]
    exact key _ C₃ (by positivity) (h₃ A hsymm hA t ht x i j k)
      (by nlinarith [sq_nonneg C₁, sq_nonneg C₂])

end QSH
