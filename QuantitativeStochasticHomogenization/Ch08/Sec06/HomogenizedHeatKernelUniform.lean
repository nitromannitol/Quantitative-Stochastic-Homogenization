import QuantitativeStochasticHomogenization.Ch08.Sec06.HomogenizedHeatKernel

/-!
# Section 8.6: the derivative bounds of `P̄` with a constant uniform in the matrix

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Lemma 8.24 (AKM.txt 20942–20953):

"there exists `C(α, d, Λ) < ∞` such that
`max_{k ∈ {1,2,3}} t^k |∇^kP̄(t, x − y)|² exp(α|x − y|²/(2t)) ⩽ C t^{-d} exp(−(Λ⁻¹ − α)|x − y|²/(4t))`."

The constant depends on `(α, d, Λ)` only, not on the matrix `ā`. The proofs of
`Ch09/HomogenizedKernel.lean` (`exists_pow_mul_homogenizedHeatKernel_le`) and of
`Ch08/Sec06/HomogenizedHeatKernel.lean` already produce such a constant
(`(4π)^{-d/2} m!/ε^m` with `ε = (Λ⁻¹ − α)/4`) but state it after the matrix; here the same
proofs are written with the constant chosen before the matrix:

* `pow_mul_homogenizedHeatKernel_le_uniform`: `(|x|²/t)^m P̄ ⩽ C_m t^{-d/2} exp(-α|x|²/(4t))`;
* `exists_poly_le_gaussianDecay_uniform` and the coordinate bounds
  `exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay_uniform` (and `_two`,
  `_three`);
* the printed display, `exists_derivatives_homogenizedHeatKernel_weighted_sq_le_uniform`.
-/

open MeasureTheory Set Filter
open scoped Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem euclideanSq_nonneg_unif (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem euclideanNorm_sq_unif (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x :=
  Real.sq_sqrt (euclideanSq_nonneg_unif x)

private theorem pow_mul_exp_neg_le_unif (m : ℕ) {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) :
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

/-- **The Gaussian bound with a polynomial weight, explicit constant**: for `α ∈ (0, Λ⁻¹)`,
`m ∈ ℕ` and `ε = (Λ⁻¹ − α)/4`,
`(|x|²/t)^m P̄(t, x) ≤ (4π)^{-d/2} (m!/ε^m) t^{-d/2} exp(-α|x|²/(4t))`
(the proof of `exists_pow_mul_homogenizedHeatKernel_le`). -/
theorem pow_mul_homogenizedHeatKernel_le_uniform {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (m : ℕ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) {t : ℝ}
    (ht : 0 < t) (x : Vec d) :
    (euclideanSq x / t) ^ m * homogenizedHeatKernel A t x ≤
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * (m.factorial / ((Λ⁻¹ - α) / 4) ^ m) *
        t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq x / (4 * t)) := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  have hΛ : 0 < Λ := inv_pos.mp (hα.1.trans hα.2)
  set ε := (Λ⁻¹ - α) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith [hα.2]
  have hdet1 := one_le_det_of_frame hlam hdet
  have hr0 : 0 ≤ euclideanSq x / t := div_nonneg (euclideanSq_nonneg_unif x) ht.le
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
        mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le_unif m hε0 hr0) (by positivity)
    _ = _ := by ring

/-- `P̄(t, x)(1 + r + r²) ⩽ C gaussianDecay α t x`, `r = |x|²/t`, with `C` uniform in `A`. -/
theorem exists_poly_le_gaussianDecay_uniform {Λ α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ t : ℝ, 0 < t → ∀ x : Vec d,
        homogenizedHeatKernel A t x * (1 + euclideanSq x / t + (euclideanSq x / t) ^ 2) ≤
          C * gaussianDecay α t x := by
  have hε : 0 < (Λ⁻¹ - α) / 4 := by linarith [hα.2]
  have hK : ∀ m : ℕ, 0 ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * (m.factorial / ((Λ⁻¹ - α) / 4) ^ m) :=
    fun m => mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hε.le m))
  refine ⟨(4 * Real.pi) ^ (-(d : ℝ) / 2) * ((0 : ℕ).factorial / ((Λ⁻¹ - α) / 4) ^ 0) +
    (4 * Real.pi) ^ (-(d : ℝ) / 2) * ((1 : ℕ).factorial / ((Λ⁻¹ - α) / 4) ^ 1) +
    (4 * Real.pi) ^ (-(d : ℝ) / 2) * ((2 : ℕ).factorial / ((Λ⁻¹ - α) / 4) ^ 2),
    add_nonneg (add_nonneg (hK 0) (hK 1)) (hK 2), fun A hsymm hA t ht x => ?_⟩
  have e0 := pow_mul_homogenizedHeatKernel_le_uniform hsymm hA 0 hα ht x
  have e1 := pow_mul_homogenizedHeatKernel_le_uniform hsymm hA 1 hα ht x
  have e2 := pow_mul_homogenizedHeatKernel_le_uniform hsymm hA 2 hα ht x
  rw [pow_zero, one_mul] at e0
  rw [pow_one] at e1
  rw [← mul_gaussianDecay_eq]
  calc homogenizedHeatKernel A t x * (1 + euclideanSq x / t + (euclideanSq x / t) ^ 2)
      = homogenizedHeatKernel A t x + (euclideanSq x / t) * homogenizedHeatKernel A t x +
          (euclideanSq x / t) ^ 2 * homogenizedHeatKernel A t x := by ring
    _ ≤ _ := add_le_add (add_le_add e0 e1) e2
    _ = _ := by ring

/-- The frame data: `|(A⁻¹x)_i| ⩽ |x|`, `|(A⁻¹)_{ij}| ⩽ 1` and `P̄ ⩾ 0`. -/
private theorem frame_data_unif {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) :
    (∀ x : Vec d, ∀ i, |(A⁻¹ *ᵥ x) i| ≤ euclideanNorm x) ∧ (∀ i j, |A⁻¹ i j| ≤ 1) ∧
      ∀ t : ℝ, 0 < t → ∀ x : Vec d, 0 ≤ homogenizedHeatKernel A t x := by
  obtain ⟨Q, lam, hQ, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsymm hA
  exact ⟨fun x i => abs_inv_mulVec_apply_le hQ hlam hinv x i,
    fun i j => abs_inv_apply_le_one hQ hlam hinv i j,
    fun t ht x => homogenizedHeatKernel_nonneg (by linarith [one_le_det_of_frame hlam hdet]) ht x⟩

/-- **`√t |∂_iP̄(t, x)| ⩽ C gaussianDecay α t x`**, `α ∈ (0, Λ⁻¹)`, `C` uniform in `A`. -/
theorem exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay_uniform {Λ α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ t : ℝ, 0 < t → ∀ x : Vec d, ∀ i : Fin d,
        Real.sqrt t * |coordinateDerivative i (homogenizedHeatKernel A t) x| ≤
          C * gaussianDecay α t x := by
  obtain ⟨C, hC, hb⟩ := exists_poly_le_gaussianDecay_uniform (d := d) hα
  refine ⟨C, hC, fun A hsymm hA t ht x i => ?_⟩
  obtain ⟨hbx, -, hP⟩ := frame_data_unif hsymm hA
  refine le_trans ?_ (hb A hsymm hA t ht x)
  have hp := hP t ht x
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ s ^ 2 = t := ⟨√t, Real.sqrt_pos.2 ht, Real.sq_sqrt ht.le⟩
  rw [coordinateDerivative_homogenizedHeatKernel hsymm, Real.sqrt_sq hs.le, abs_mul,
    abs_of_nonneg hp, ← euclideanNorm_sq_unif x]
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

/-- **`t |∂_i∂_jP̄(t, x)| ⩽ C gaussianDecay α t x`**, `α ∈ (0, Λ⁻¹)`, `C` uniform in `A`. -/
theorem exists_coordinateDerivative_two_homogenizedHeatKernel_le_gaussianDecay_uniform {Λ α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ t : ℝ, 0 < t → ∀ x : Vec d, ∀ i j : Fin d,
        t * |coordinateDerivative i (coordinateDerivative j (homogenizedHeatKernel A t)) x| ≤
          C * gaussianDecay α t x := by
  obtain ⟨C, hC, hb⟩ := exists_poly_le_gaussianDecay_uniform (d := d) hα
  refine ⟨C, hC, fun A hsymm hA t ht x i j => ?_⟩
  obtain ⟨hbx, hM, hP⟩ := frame_data_unif hsymm hA
  refine le_trans ?_ (hb A hsymm hA t ht x)
  have hp := hP t ht x
  rw [coordinateDerivative_two_homogenizedHeatKernel hsymm, abs_mul, abs_of_nonneg hp,
    ← euclideanNorm_sq_unif x]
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

/-- **`t^{3/2} |∂_i∂_j∂_kP̄(t, x)| ⩽ C gaussianDecay α t x`**, `α ∈ (0, Λ⁻¹)`, `C` uniform
in `A`. -/
theorem exists_coordinateDerivative_three_homogenizedHeatKernel_le_gaussianDecay_uniform
    {Λ α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ t : ℝ, 0 < t → ∀ x : Vec d, ∀ i j k : Fin d,
        t * Real.sqrt t * |coordinateDerivative i
            (coordinateDerivative j (coordinateDerivative k (homogenizedHeatKernel A t))) x| ≤
          C * gaussianDecay α t x := by
  obtain ⟨C, hC, hb⟩ := exists_poly_le_gaussianDecay_uniform (d := d) hα
  refine ⟨C, hC, fun A hsymm hA t ht x i j k => ?_⟩
  obtain ⟨hbx, hM, hP⟩ := frame_data_unif hsymm hA
  refine le_trans ?_ (hb A hsymm hA t ht x)
  have hp := hP t ht x
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 < s ∧ s ^ 2 = t := ⟨√t, Real.sqrt_pos.2 ht, Real.sq_sqrt ht.le⟩
  rw [coordinateDerivative_three_homogenizedHeatKernel hsymm, Real.sqrt_sq hs.le, abs_mul,
    abs_of_nonneg hp, ← euclideanNorm_sq_unif x]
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

/-- The squared, weighted form of a bound by `gaussianDecay α' t x` with `α' = (Λ⁻¹ + α)/2`:
`M² exp(α|x|²/(2t)) ⩽ C² t^{-d} exp(-(Λ⁻¹ − α)|x|²/(4t))`. -/
private theorem sq_mul_exp_le_of_le_gaussianDecay_unif {Λ α M C t : ℝ} (ht : 0 < t) (x : Vec d)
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

/-- **The bound on the derivatives of `P̄` in the proof of Lemma 8.24, with `C(α, d, Λ)` uniform
in the matrix**, AKM.txt 20942–20953, coordinatewise: for `α ∈ [0, Λ⁻¹)` and `k = 1, 2, 3`,
`t^k |∂^kP̄(t, x)|² exp(α|x|²/(2t)) ⩽ C t^{-d} exp(-(Λ⁻¹ − α)|x|²/(4t))`. -/
theorem exists_derivatives_homogenizedHeatKernel_weighted_sq_le_uniform {Λ α : ℝ}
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
    exists_coordinateDerivative_homogenizedHeatKernel_le_gaussianDecay_uniform (d := d) hα'
  obtain ⟨C₂, hC₂, h₂⟩ :=
    exists_coordinateDerivative_two_homogenizedHeatKernel_le_gaussianDecay_uniform (d := d) hα'
  obtain ⟨C₃, hC₃, h₃⟩ :=
    exists_coordinateDerivative_three_homogenizedHeatKernel_le_gaussianDecay_uniform (d := d) hα'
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
    refine (sq_mul_exp_le_of_le_gaussianDecay_unif ht x hM0 hM).trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hc hR
  refine ⟨?_, ?_, ?_⟩
  · have e : t * coordinateDerivative i (homogenizedHeatKernel A t) x ^ 2 =
        (Real.sqrt t * |coordinateDerivative i (homogenizedHeatKernel A t) x|) ^ 2 := by
      rw [mul_pow, hst, sq_abs]
    rw [e]
    exact key _ C₁ (by positivity) (h₁ A hsymm hA t ht x i) (by nlinarith [sq_nonneg C₂, sq_nonneg C₃])
  · have e : t ^ 2 * coordinateDerivative i
          (coordinateDerivative j (homogenizedHeatKernel A t)) x ^ 2 =
        (t * |coordinateDerivative i
          (coordinateDerivative j (homogenizedHeatKernel A t)) x|) ^ 2 := by
      rw [mul_pow, sq_abs]
    rw [e]
    exact key _ C₂ (by positivity) (h₂ A hsymm hA t ht x i j) (by nlinarith [sq_nonneg C₁, sq_nonneg C₃])
  · have e : t ^ 3 * coordinateDerivative i (coordinateDerivative j
          (coordinateDerivative k (homogenizedHeatKernel A t))) x ^ 2 =
        (t * Real.sqrt t * |coordinateDerivative i (coordinateDerivative j
          (coordinateDerivative k (homogenizedHeatKernel A t))) x|) ^ 2 := by
      rw [mul_pow, mul_pow, hst, sq_abs]
      ring
    rw [e]
    exact key _ C₃ (by positivity) (h₃ A hsymm hA t ht x i j k) (by nlinarith [sq_nonneg C₁, sq_nonneg C₂])

end QSH
