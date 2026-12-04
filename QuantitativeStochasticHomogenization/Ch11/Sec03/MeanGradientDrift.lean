import QuantitativeStochasticHomogenization.Ch11.Sec03.TauStarScales

/-!
# The drift of the mean gradients across scales

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.3, Lemma 11.6, (11.49). The means `E ∇μ*(□ₖ, q)` move by at most
`√(2 τₖ*(q))` from one scale to the next. Their weighted squared distances to the mean at scale
`n` are therefore bounded by the weighted sum of the defects:

* `sum_three_pow_mul_euclideanSq_integral_gradient_muStar_sub_le`:
  `∑_{k ≤ n + 1} 3^k |E ∇μ*(□ₖ, q) - E ∇μ*(□ₙ, q)|² ≤ C ∑_{j ≤ n} 3^j τⱼ*(q)`;
* `sum_three_pow_mul_euclideanSq_integral_gradient_muStar_gradient_coarseLagrangian_sub_le`: the
  case `q = D L̄ₙ(p)`, where the mean at scale `n` is `p`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-- `3^k 3^{(j - k)/2} = 3^j (3^{-1/2})^{j - k}` for `k ≤ j`. -/
private theorem three_pow_mul_three_rpow_half {k j : ℕ} (h : k ≤ j) :
    (3 : ℝ) ^ k * (3 : ℝ) ^ (1 / 2 * ((j : ℝ) - k)) =
      (3 : ℝ) ^ j * ((3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (j - k) := by
  have h1 : (3 : ℝ) ^ (1 / 2 * ((j : ℝ) - k)) =
      (3 : ℝ) ^ (j - k) * ((3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (j - k) := by
    rw [← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast, ← Real.rpow_add (by norm_num),
      Nat.cast_sub h]
    congr 1
    ring
  rw [h1, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h]

/-- The weighted sum `∑_{k ≤ n} 3^k ∑_{j ∈ [k, n)} 3^{(j - k)/2} bⱼ` is bounded by
`(1 - 3^{-1/2})⁻¹ ∑_{j < n} 3^j bⱼ`. -/
private theorem sum_three_pow_mul_sum_Ico_le (b : ℕ → ℝ) (hb : ∀ j, 0 ≤ b j) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k *
        ∑ j ∈ Finset.Ico k n, (3 : ℝ) ^ (1 / 2 * ((j : ℝ) - k)) * b j ≤
      (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * ∑ j ∈ Finset.range n, (3 : ℝ) ^ j * b j := by
  have hr0 : 0 ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hr1 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.range n) (s' := fun j => Finset.range (j + 1))
    (fun k j => by simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  refine Finset.sum_le_sum fun j _ => ?_
  have e : ∀ k ∈ Finset.range (j + 1), (3 : ℝ) ^ k * ((3 : ℝ) ^ (1 / 2 * ((j : ℝ) - k)) * b j) =
      ((3 : ℝ) ^ j * b j) * ((3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (j - k) := by
    intro k hk
    rw [← mul_assoc, three_pow_mul_three_rpow_half (by simpa [Nat.lt_succ_iff] using hk)]
    ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  have hsum : ∑ k ∈ Finset.range (j + 1), ((3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ (j - k) ≤
      (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ := by
    have := Finset.sum_range_reflect (fun i => ((3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ i) (j + 1)
    simp only [Nat.add_sub_cancel] at this
    rw [this, Finset.range_eq_Ico]
    simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := j + 1) hr0 hr1
  calc _ ≤ ((3 : ℝ) ^ j * b j) * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (by positivity) (hb j))
    _ = _ := mul_comm _ _

/-- **The drift of the mean gradients across scales.** The weighted squared distances of the
means `E ∇μ*(□ₖ, q)`, `k ≤ n + 1`, to the mean at scale `n` are bounded by a constant times
`∑_{j ≤ n} 3^j τⱼ*(q)`. -/
theorem sum_three_pow_mul_euclideanSq_integral_gradient_muStar_sub_le [NeZero d]
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) (n : ℕ) (q : Vec d) :
    ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k *
        euclideanSq ((fun i => ∫ L, gradient (L.muStar (triadicCube d k)) q i ∂P) -
          fun i => ∫ L, gradient (L.muStar (triadicCube d n)) q i ∂P) ≤
      (6 + 2 * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) *
        ∑ j ∈ Finset.range (n + 1), (3 : ℝ) ^ j * tauStar P j q := by
  set a : ℕ → Vec d := fun j => fun i => ∫ L, gradient (L.muStar (triadicCube d j)) q i ∂P
    with ha
  set c : ℝ := (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ with hc
  have hc0 : 0 ≤ c := inv_nonneg.2 (by
    have : (3 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    linarith)
  have hτ : ∀ j, 0 ≤ 2 * tauStar P j q := fun j => by
    have := tauStar_nonneg hP j q
    linarith
  have hstep : ∀ j, euclideanNorm (a (j + 1) - a j) ^ 2 ≤ 2 * tauStar P j q := fun j => by
    rw [← euclideanSq_eq_euclideanNorm_sq]
    exact euclideanSq_integral_gradient_muStar_succ_sub_le hP j q
  have hk : ∀ k ∈ Finset.range (n + 1), euclideanSq (a k - a n) ≤
      c * ∑ j ∈ Finset.Ico k n, (3 : ℝ) ^ (1 / 2 * ((j : ℝ) - k)) * (2 * tauStar P j q) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [euclideanSq_sub_comm, euclideanSq_eq_euclideanNorm_sq]
    have h1 := pow_le_pow_left₀ (euclideanNorm_nonneg _) (euclideanNorm_sub_le_sum_Ico a hkn) 2
    have h2 := sq_sum_Ico_le_sum_three_rpow_mul_sq (half_pos one_pos) (fun i => euclideanNorm
      (a (i + 1) - a i)) k n
    refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) hc0))
    exact mul_le_mul_of_nonneg_left (hstep j) (by positivity)
  have hmain : ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k * euclideanSq (a k - a n) ≤
      c * (c * ∑ j ∈ Finset.range n, (3 : ℝ) ^ j * (2 * tauStar P j q)) := by
    calc _ ≤ ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k * (c * ∑ j ∈ Finset.Ico k n,
            (3 : ℝ) ^ (1 / 2 * ((j : ℝ) - k)) * (2 * tauStar P j q)) :=
          Finset.sum_le_sum fun k hk' => mul_le_mul_of_nonneg_left (hk k hk') (by positivity)
      _ = c * ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k * ∑ j ∈ Finset.Ico k n,
            (3 : ℝ) ^ (1 / 2 * ((j : ℝ) - k)) * (2 * tauStar P j q) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (sum_three_pow_mul_sum_Ico_le (fun j => 2 * tauStar P j q) hτ n) hc0
  have hlast : (3 : ℝ) ^ (n + 1) * euclideanSq (a (n + 1) - a n) ≤
      6 * ((3 : ℝ) ^ n * tauStar P n q) := by
    have := mul_le_mul_of_nonneg_left (euclideanSq_integral_gradient_muStar_succ_sub_le hP n q)
      (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ (n + 1))
    rw [pow_succ] at this ⊢
    linarith
  have hS : 0 ≤ ∑ j ∈ Finset.range n, (3 : ℝ) ^ j * tauStar P j q :=
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (tauStar_nonneg hP j q)
  have hT : 0 ≤ (3 : ℝ) ^ n * tauStar P n q :=
    mul_nonneg (by positivity) (tauStar_nonneg hP n q)
  have e2 : ∑ j ∈ Finset.range n, (3 : ℝ) ^ j * (2 * tauStar P j q) =
      2 * ∑ j ∈ Finset.range n, (3 : ℝ) ^ j * tauStar P j q := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e2] at hmain
  rw [Finset.sum_range_succ _ (n + 1),
    Finset.sum_range_succ (fun j => (3 : ℝ) ^ j * tauStar P j q) n]
  have hcc : 0 ≤ c * c := mul_nonneg hc0 hc0
  nlinarith [mul_nonneg hcc hT, mul_nonneg hcc hS]

/-- The drift of the mean gradients across scales, at `q = D L̄ₙ(p)`, where the mean at scale `n`
is `p`. -/
theorem sum_three_pow_mul_euclideanSq_integral_gradient_muStar_gradient_coarseLagrangian_sub_le
    [NeZero d] {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) (n : ℕ)
    (p : Vec d) :
    ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k *
        euclideanSq ((fun i => ∫ L, gradient (L.muStar (triadicCube d k))
          (gradient (coarseLagrangian P (triadicCube d n)) p) i ∂P) - p) ≤
      (6 + 2 * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ * (1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) *
        ∑ j ∈ Finset.range (n + 1), (3 : ℝ) ^ j *
          tauStar P j (gradient (coarseLagrangian P (triadicCube d n)) p) := by
  have := sum_three_pow_mul_euclideanSq_integral_gradient_muStar_sub_le hP n
    (gradient (coarseLagrangian P (triadicCube d n)) p)
  rwa [integral_gradient_muStar_gradient_coarseLagrangian hP n p] at this

end QSH
