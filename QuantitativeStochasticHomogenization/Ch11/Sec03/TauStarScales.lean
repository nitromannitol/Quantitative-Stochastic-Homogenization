import QuantitativeStochasticHomogenization.Ch11.Sec03.CoarseLagrangianScales

/-!
# Comparison of the weighted sums of `τₘ*` along the coarse gradients

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.3, Lemma 11.6. Write `qₘ = D L̄_{□ₘ}(p)`. In (11.49) the right side is
evaluated at `τₘ*(qₘ)`, while the multiscale argument produces `τₘ*(qₙ)`. This file proves that
the second weighted sum is bounded by a constant times the first, a step the book leaves
implicit:

* `sq_sum_Ico_le_sum_three_rpow_mul_sq`: the Cauchy–Schwarz inequality
  `(∑_{i ∈ [m, n)} bᵢ)² ≤ (1 - 3^{-ε})⁻¹ ∑_{i ∈ [m, n)} 3^{ε(i - m)} bᵢ²`;
* `exists_sum_tauStar_gradient_coarseLagrangian_le`: for `κ > 0` there is `C`, depending only on
  `κ` and `Λ`, with
  `∑_{m ≤ n} 3^{-κ(n - m)} τₘ*(qₙ) ≤ C ∑_{m ≤ n} 3^{-κ(n - m)} τₘ*(qₘ)`. It follows from
  `τₘ*(qₙ) ≤ 2 τₘ*(qₘ) + |qₙ - qₘ|²`, the telescoping bound
  `|qₙ - qₘ| ≤ ∑_{i ∈ [m, n)} |qᵢ₊₁ - qᵢ|` with `|qᵢ₊₁ - qᵢ|² ≤ 2 Λ⁴ τᵢ*(qᵢ)`, and the
  inequality above with `ε = κ / 2`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

private theorem three_rpow_mul_sub_natCast (c : ℝ) {m i : ℕ} (h : m ≤ i) :
    (3 : ℝ) ^ (c * ((i : ℝ) - m)) = ((3 : ℝ) ^ c) ^ (i - m) := by
  rw [← Real.rpow_mul_natCast (by norm_num), Nat.cast_sub h]

private theorem three_rpow_sq (a : ℝ) : ((3 : ℝ) ^ a) ^ 2 = (3 : ℝ) ^ (2 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num [mul_comm]

private theorem sum_range_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ (1 - r)⁻¹ := by
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hr0 hr1
  rw [Finset.range_eq_Ico]
  simpa using this

private theorem sum_Ico_pow_sub_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (m n : ℕ) :
    ∑ i ∈ Finset.Ico m n, r ^ (i - m) ≤ (1 - r)⁻¹ := by
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]
  exact sum_range_pow_le hr0 hr1 _

private theorem sum_range_succ_pow_sub_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (i : ℕ) :
    ∑ m ∈ Finset.range (i + 1), r ^ (i - m) ≤ (1 - r)⁻¹ := by
  have := Finset.sum_range_reflect (fun j => r ^ j) (i + 1)
  simp only [Nat.add_sub_cancel] at this
  rw [this]
  exact sum_range_pow_le hr0 hr1 _

/-- A geometric Cauchy–Schwarz inequality:
`(∑_{i ∈ [m, n)} bᵢ)² ≤ (1 - 3^{-ε})⁻¹ ∑_{i ∈ [m, n)} 3^{ε(i - m)} bᵢ²`. -/
theorem sq_sum_Ico_le_sum_three_rpow_mul_sq {ε : ℝ} (hε : 0 < ε) (b : ℕ → ℝ) (m n : ℕ) :
    (∑ i ∈ Finset.Ico m n, b i) ^ 2 ≤
      (1 - (3 : ℝ) ^ (-ε))⁻¹ * ∑ i ∈ Finset.Ico m n, (3 : ℝ) ^ (ε * ((i : ℝ) - m)) * b i ^ 2 := by
  have hr0 : 0 ≤ (3 : ℝ) ^ (-ε) := by positivity
  have hr1 : (3 : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hb : ∀ i : ℕ, b i = (3 : ℝ) ^ (-(ε * ((i : ℝ) - m) / 2)) *
      ((3 : ℝ) ^ (ε * ((i : ℝ) - m) / 2) * b i) := fun i => by
    rw [← mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, one_mul]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico m n)
    (fun i : ℕ => (3 : ℝ) ^ (-(ε * ((i : ℝ) - m) / 2)))
    (fun i : ℕ => (3 : ℝ) ^ (ε * ((i : ℝ) - m) / 2) * b i)
  rw [Finset.sum_congr rfl fun i _ => (hb i).symm] at hCS
  refine hCS.trans (mul_le_mul ?_ ?_ (Finset.sum_nonneg fun i _ => by positivity) (by positivity))
  · refine le_trans (le_of_eq ?_) (sum_Ico_pow_sub_le hr0 hr1 m n)
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [three_rpow_sq, ← three_rpow_mul_sub_natCast _ (Finset.mem_Ico.1 hi).1]
    congr 1
    ring
  · refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    rw [mul_pow, three_rpow_sq]
    congr 2
    ring

private theorem sum_sum_Ico_le {κ : ℝ} (hκ : 0 < κ) (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) *
        ∑ i ∈ Finset.Ico m n, (3 : ℝ) ^ (κ / 2 * ((i : ℝ) - m)) * a i ≤
      (1 - (3 : ℝ) ^ (-(κ / 2)))⁻¹ *
        ∑ i ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - i))) * a i := by
  have hr0 : 0 ≤ (3 : ℝ) ^ (-(κ / 2)) := by positivity
  have hr1 : (3 : ℝ) ^ (-(κ / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.range n) (s' := fun i => Finset.range (i + 1))
    (fun m i => by simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  have hterm : ∀ i ∈ Finset.range n, ∑ m ∈ Finset.range (i + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) *
      ((3 : ℝ) ^ (κ / 2 * ((i : ℝ) - m)) * a i) ≤
      (1 - (3 : ℝ) ^ (-(κ / 2)))⁻¹ * ((3 : ℝ) ^ (-(κ * ((n : ℝ) - i))) * a i) := by
    intro i _
    have e : ∀ m ∈ Finset.range (i + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) *
        ((3 : ℝ) ^ (κ / 2 * ((i : ℝ) - m)) * a i) =
        ((3 : ℝ) ^ (-(κ * ((n : ℝ) - i))) * a i) * ((3 : ℝ) ^ (-(κ / 2))) ^ (i - m) := by
      intro m hm
      have hmi : m ≤ i := by simpa [Nat.lt_succ_iff] using hm
      rw [← three_rpow_mul_sub_natCast _ hmi]
      calc _ = ((3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * (3 : ℝ) ^ (κ / 2 * ((i : ℝ) - m))) * a i := by
              ring
        _ = ((3 : ℝ) ^ (-(κ * ((n : ℝ) - i))) * (3 : ℝ) ^ (-(κ / 2) * ((i : ℝ) - m))) * a i := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 2
              ring
        _ = _ := by ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
    have hnn : 0 ≤ (3 : ℝ) ^ (-(κ * ((n : ℝ) - i))) * a i := mul_nonneg (by positivity) (ha i)
    calc _ ≤ ((3 : ℝ) ^ (-(κ * ((n : ℝ) - i))) * a i) * (1 - (3 : ℝ) ^ (-(κ / 2)))⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_range_succ_pow_sub_le hr0 hr1 i) hnn
      _ = _ := mul_comm _ _
  calc _ ≤ ∑ i ∈ Finset.range n, (1 - (3 : ℝ) ^ (-(κ / 2)))⁻¹ *
          ((3 : ℝ) ^ (-(κ * ((n : ℝ) - i))) * a i) := Finset.sum_le_sum hterm
    _ ≤ ∑ i ∈ Finset.range (n + 1), (1 - (3 : ℝ) ^ (-(κ / 2)))⁻¹ *
          ((3 : ℝ) ^ (-(κ * ((n : ℝ) - i))) * a i) := by
        rw [Finset.sum_range_succ]
        have : 0 ≤ (1 - (3 : ℝ) ^ (-(κ / 2)))⁻¹ *
            ((3 : ℝ) ^ (-(κ * ((n : ℝ) - n))) * a n) :=
          mul_nonneg (inv_nonneg.2 (by linarith)) (mul_nonneg (by positivity) (ha n))
        linarith

/-- The triangle inequality along a telescoping sum:
`|qₙ - qₘ| ≤ ∑_{i ∈ [m, n)} |qᵢ₊₁ - qᵢ|`. -/
private theorem euclideanNorm_sub_le_sum_Ico (q : ℕ → Vec d) {m n : ℕ} (h : m ≤ n) :
    euclideanNorm (q n - q m) ≤ ∑ i ∈ Finset.Ico m n, euclideanNorm (q (i + 1) - q i) := by
  induction n, h using Nat.le_induction with
  | base => simp [euclideanNorm, euclideanSq, dot]
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn]
    have h := euclideanNorm_add_le (q (n + 1) - q n) (q n - q m)
    rw [sub_add_sub_cancel] at h
    linarith

/-- For `κ > 0`, the weighted sum `∑_{m ≤ n} 3^{-κ(n - m)} τₘ*(D L̄_{□ₙ}(p))` is bounded by a
constant, depending only on `κ` and `Λ`, times
`∑_{m ≤ n} 3^{-κ(n - m)} τₘ*(D L̄_{□ₘ}(p))`. -/
theorem exists_sum_tauStar_gradient_coarseLagrangian_le [NeZero d] {κ : ℝ} (hκ : 0 < κ) (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℝ, ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ (n : ℕ) (p : Vec d),
        ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) *
            tauStar P m (gradient (coarseLagrangian P (triadicCube d n)) p) ≤
          C * ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) *
            tauStar P m (gradient (coarseLagrangian P (triadicCube d m)) p) := by
  have hr1 : (3 : ℝ) ^ (-(κ / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hM : 0 ≤ (1 - (3 : ℝ) ^ (-(κ / 2)))⁻¹ := inv_nonneg.2 (by linarith)
  refine ⟨2 + 2 * Λ ^ 4 * ((1 - (3 : ℝ) ^ (-(κ / 2)))⁻¹ * (1 - (3 : ℝ) ^ (-(κ / 2)))⁻¹),
    by positivity, ?_⟩
  intro K P hP n p
  set M := (1 - (3 : ℝ) ^ (-(κ / 2)))⁻¹ with hMdef
  set q : ℕ → Vec d := fun i => gradient (coarseLagrangian P (triadicCube d i)) p with hq
  set a : ℕ → ℝ := fun i => tauStar P i (q i) with ha_def
  have ha : ∀ i, 0 ≤ a i := fun i => tauStar_nonneg hP i (q i)
  have hstep : ∀ i, euclideanNorm (q (i + 1) - q i) ^ 2 ≤ 2 * Λ ^ 4 * a i := fun i => by
    rw [← euclideanSq_eq_euclideanNorm_sq]
    exact euclideanSq_gradient_coarseLagrangian_succ_sub_le hP i p
  have hm : ∀ m ∈ Finset.range (n + 1), tauStar P m (q n) ≤ 2 * a m +
      2 * Λ ^ 4 * M * ∑ i ∈ Finset.Ico m n, (3 : ℝ) ^ (κ / 2 * ((i : ℝ) - m)) * a i := by
    intro m hmn
    have hmn : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hmn)
    have h1 := tauStar_le_two_mul_add hP m (q m) (q n)
    rw [euclideanSq_eq_euclideanNorm_sq] at h1
    have h2 : euclideanNorm (q n - q m) ^ 2 ≤
        (∑ i ∈ Finset.Ico m n, euclideanNorm (q (i + 1) - q i)) ^ 2 :=
      pow_le_pow_left₀ (euclideanNorm_nonneg _) (euclideanNorm_sub_le_sum_Ico q hmn) 2
    have h3 := sq_sum_Ico_le_sum_three_rpow_mul_sq (half_pos hκ)
      (fun i => euclideanNorm (q (i + 1) - q i)) m n
    have h4 : ∑ i ∈ Finset.Ico m n, (3 : ℝ) ^ (κ / 2 * ((i : ℝ) - m)) *
          euclideanNorm (q (i + 1) - q i) ^ 2 ≤
        2 * Λ ^ 4 * ∑ i ∈ Finset.Ico m n, (3 : ℝ) ^ (κ / 2 * ((i : ℝ) - m)) * a i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left (hstep i) (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^
        (κ / 2 * ((i : ℝ) - m)))
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hM
    have : a m = tauStar P m (q m) := rfl
    nlinarith
  have hex := sum_sum_Ico_le hκ a ha n
  have hc : 0 ≤ 2 * Λ ^ 4 * M := by positivity
  calc _ ≤ ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) *
          (2 * a m + 2 * Λ ^ 4 * M *
            ∑ i ∈ Finset.Ico m n, (3 : ℝ) ^ (κ / 2 * ((i : ℝ) - m)) * a i) :=
        Finset.sum_le_sum fun m hmem => mul_le_mul_of_nonneg_left (hm m hmem) (by positivity)
    _ = 2 * ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * a m +
          2 * Λ ^ 4 * M * ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) *
            ∑ i ∈ Finset.Ico m n, (3 : ℝ) ^ (κ / 2 * ((i : ℝ) - m)) * a i := by
        rw [Finset.mul_sum (a := 2), Finset.mul_sum (a := 2 * Λ ^ 4 * M),
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => by ring
    _ ≤ 2 * ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * a m +
          2 * Λ ^ 4 * M * (M * ∑ m ∈ Finset.range (n + 1),
            (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * a m) := by gcongr
    _ = _ := by ring

end QSH
