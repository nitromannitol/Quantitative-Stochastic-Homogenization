import QuantitativeStochasticHomogenization.Ch11.Sec03.MaximizerScaleBounds

/-!
# The weighted sum over scales of the variances of the mean gradients

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.3, Lemma 11.6, (11.49): the variances `σ_k² = var ∇μ*(□ₖ, q)` summed with the weights
`3^k` over `k ≤ n + 1` are bounded by `3^n` times the right-hand side of (11.43). This is
`exists_sum_three_pow_mul_vecVariance_gradient_muStar_le`.

The proof inserts the bound of Lemma 11.5 (`lemma_11_5`) for `σ_k²` with `k ≤ n`, the exponent
being decreased to `κ < 1` so that `3^k 3^{-κ (k - m)}` is geometric of ratio `3^{1-κ} > 1`, which
is summed from the top scale by `sum_three_pow_mul_le_of_step`; the top scale `k = n + 1` is
handled by `vecVariance_gradient_muStar_succ_le_two_mul`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-- A weighted sum over scales whose terms grow at least geometrically with ratio `t` where
`3 t > 1` is bounded by a constant times its top term. -/
private theorem sum_three_pow_mul_le_of_step {t : ℝ} (ht : 1 < 3 * t) {B : ℕ → ℝ}
    (hB : ∀ k, 0 ≤ B k) (hstep : ∀ k, t * B k ≤ B (k + 1)) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k * B k ≤ (3 * t / (3 * t - 1)) * 3 ^ n * B n := by
  set c : ℝ := 3 * t / (3 * t - 1) with hcdef
  have h0 : 0 < 3 * t - 1 := by linarith
  have hc : c * (3 * t - 1) = 3 * t := by rw [hcdef]; field_simp
  have hc1 : 1 ≤ c := by
    rw [hcdef, le_div_iff₀ h0]
    linarith
  have ht0 : 0 < t := by linarith
  induction n with
  | zero => simpa using le_mul_of_one_le_left (hB 0) hc1
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have e : (c - 1) * 3 ^ (n + 1) * (t * B n) = c * 3 ^ n * B n := by
      have : (c - 1) * (3 * t) = c := by linarith
      rw [pow_succ]
      linear_combination (3 ^ n * B n) * this
    have key : c * 3 ^ n * B n ≤ (c - 1) * 3 ^ (n + 1) * B (n + 1) := by
      rw [← e]
      exact mul_le_mul_of_nonneg_left (hstep n) (by have := hc1; positivity)
    have : (c - 1) * 3 ^ (n + 1) * B (n + 1) + 3 ^ (n + 1) * B (n + 1) =
        c * 3 ^ (n + 1) * B (n + 1) := by ring
    linarith

/-- **The weighted sum over scales of the variances of the mean gradients** (Lemma 11.6,
(11.49)): for some `κ ∈ (0, 1]`, the sum `Σ_{k ≤ n + 1} 3^k var ∇μ*(□ₖ, q)` is bounded by
`C 3^n` times `(K + |q|)² 3^{-κ n} + Σ_{m ≤ n} 3^{-κ (n - m)} τₘ*(q)`. -/
theorem exists_sum_three_pow_mul_vecVariance_gradient_muStar_le [NeZero d] :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ Λ : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ (n : ℕ) (q : Vec d),
        ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k *
            vecVariance P (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d k)) q) ≤
          C * (3 : ℝ) ^ n * ((K + euclideanNorm q) ^ 2 * (3 : ℝ) ^ (-(κ * n)) +
            ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * tauStar P m q) := by
  obtain ⟨κ₅, hκ₅, h5⟩ := lemma_11_5 (d := d)
  set κ : ℝ := min κ₅ (1 / 2) with hκdef
  have hκ0 : 0 < κ := lt_min hκ₅ (by norm_num)
  have hκ5 : κ ≤ κ₅ := min_le_left _ _
  have hκ2 : κ ≤ 1 / 2 := min_le_right _ _
  set t : ℝ := (3 : ℝ) ^ (-κ) with htdef
  have ht3 : 1 < 3 * t := by
    have h1 : (1 : ℝ) < (3 : ℝ) ^ (1 + -κ) := Real.one_lt_rpow (by norm_num) (by linarith)
    rwa [Real.rpow_add (by norm_num), Real.rpow_one] at h1
  have ht0 : 0 < t := by positivity
  have hpow : ∀ j : ℕ, (3 : ℝ) ^ (-(κ * j)) = t ^ j := fun j => by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hpow' : ∀ k m : ℕ, m ≤ k → (3 : ℝ) ^ (-(κ * ((k : ℝ) - m))) = t ^ (k - m) :=
    fun k m hmk => by rw [← hpow (k - m), Nat.cast_sub hmk]
  refine ⟨κ, hκ0, hκ2.trans (by norm_num), fun Λ => ?_⟩
  obtain ⟨C₅, hC₅, h5'⟩ := h5 Λ
  set c : ℝ := 3 * t / (3 * t - 1) with hcdef
  have hc0 : 0 ≤ c := div_nonneg (by linarith) (by linarith)
  refine ⟨C₅ * c + 6 * C₅ + 12, by positivity, ?_⟩
  intro K hK P hP n q
  have : IsProbabilityMeasure P := hP.1
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  set T : ℝ := (K + euclideanNorm q) ^ 2 with hT
  set τ : ℕ → ℝ := fun m => tauStar P m q with hτ
  set V : ℕ → ℝ := fun k => vecVariance P
    (fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d k)) q) with hV
  set W : ℕ → ℝ := fun k => T * t ^ k + ∑ m ∈ Finset.range (k + 1), t ^ (k - m) * τ m with hW
  have hτ0 : ∀ m, 0 ≤ τ m := fun m => tauStar_nonneg hP m q
  have hT0 : 0 ≤ T := sq_nonneg _
  have hW0 : ∀ k, 0 ≤ W k := fun k =>
    add_nonneg (mul_nonneg hT0 (pow_nonneg ht0.le _))
      (Finset.sum_nonneg fun m _ => mul_nonneg (pow_nonneg ht0.le _) (hτ0 m))
  have hWstep : ∀ k, t * W k ≤ W (k + 1) := fun k => by
    simp only [hW]
    rw [Finset.sum_range_succ _ (k + 1), mul_add, Finset.mul_sum, pow_succ]
    have : ∑ m ∈ Finset.range (k + 1), t * (t ^ (k - m) * τ m) =
        ∑ m ∈ Finset.range (k + 1), t ^ (k + 1 - m) * τ m :=
      Finset.sum_congr rfl fun m hm => by
        have : k + 1 - m = (k - m) + 1 := by have := Finset.mem_range.mp hm; omega
        rw [this, pow_succ]
        ring
    rw [this]
    have h2 : 0 ≤ t ^ (k + 1 - (k + 1)) * τ (k + 1) := mul_nonneg (pow_nonneg ht0.le _) (hτ0 _)
    nlinarith [mul_comm t (T * t ^ k)]
  have hVle : ∀ k, V k ≤ C₅ * W k := fun k => by
    choose u g hmax using fun (k : ℕ) (L : Lagrangian d Λ K) =>
      L.exists_isMaximizer (isOpen_triadicCube k) (isBounded_triadicCube k)
        (convex_triadicCube k) (triadicCube_nonempty k) q
    have hfun : (fun L i => ⨍ x in triadicCube d k, g k L x i) =
        fun L : Lagrangian d Λ K => gradient (L.muStar (triadicCube d k)) q := by
      funext L
      exact ((hmax k L).gradient_muStar (isOpen_triadicCube k) (isBounded_triadicCube k)
        (convex_triadicCube k) (triadicCube_nonempty k)).symm
    have h := (h5' K hK P hP q k (u k) (g k) (hmax k)).2
    rw [hfun] at h
    refine h.trans ?_
    have h1 : (3 : ℝ) ^ (-(κ₅ * k)) ≤ t ^ k := by
      rw [← hpow k]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    have h2 : ∑ m ∈ Finset.range (k + 1), (3 : ℝ) ^ (-(κ₅ * ((k : ℝ) - m))) * tauStar P m q ≤
        ∑ m ∈ Finset.range (k + 1), t ^ (k - m) * τ m :=
      Finset.sum_le_sum fun m hm => by
        have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [← hpow' k m hmk]
        refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
          (hτ0 m)
        have : (0 : ℝ) ≤ (k : ℝ) - m := sub_nonneg.mpr (Nat.cast_le.mpr hmk)
        nlinarith
    simp only [hW]
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hC₅ hT0),
      mul_le_mul_of_nonneg_left h2 hC₅]
  have hτW : τ n ≤ W n := by
    have : t ^ (n - n) * τ n ≤ ∑ m ∈ Finset.range (n + 1), t ^ (n - m) * τ m :=
      Finset.single_le_sum (f := fun m => t ^ (n - m) * τ m)
        (fun m _ => mul_nonneg (pow_nonneg ht0.le _) (hτ0 m)) (Finset.self_mem_range_succ n)
    have h1 : 0 ≤ T * t ^ n := mul_nonneg hT0 (pow_nonneg ht0.le _)
    simp only [hW]
    simp at this
    linarith
  have hsum := sum_three_pow_mul_le_of_step ht3 hW0 hWstep n
  have hlow : ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k * V k ≤
      C₅ * (c * 3 ^ n * W n) := by
    calc ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k * V k
        ≤ ∑ k ∈ Finset.range (n + 1), C₅ * ((3 : ℝ) ^ k * W k) :=
          Finset.sum_le_sum fun k _ => by
            have := mul_le_mul_of_nonneg_left (hVle k) (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) k)
            linarith
      _ = C₅ * ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ k * W k := by rw [Finset.mul_sum]
      _ ≤ C₅ * (c * 3 ^ n * W n) := mul_le_mul_of_nonneg_left hsum hC₅
  have htop : (3 : ℝ) ^ (n + 1) * V (n + 1) ≤ 3 ^ n * W n * (6 * C₅ + 12) := by
    have h1 := vecVariance_gradient_muStar_succ_le_two_mul hP n q
    have h3 : (0 : ℝ) ≤ 3 ^ n := by positivity
    have h4 : V (n + 1) ≤ 2 * (C₅ * W n) + 4 * W n := by
      have : V (n + 1) ≤ 2 * V n + 4 * τ n := h1
      linarith [hVle n]
    have := mul_le_mul_of_nonneg_left h4 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (n + 1))
    rw [pow_succ] at this ⊢
    nlinarith
  have hgoal : (C₅ * c + 6 * C₅ + 12) * (3 : ℝ) ^ n *
      (T * (3 : ℝ) ^ (-(κ * n)) +
        ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * tauStar P m q) =
      (C₅ * c + 6 * C₅ + 12) * (3 ^ n * W n) := by
    have : ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * tauStar P m q =
        ∑ m ∈ Finset.range (n + 1), t ^ (n - m) * τ m :=
      Finset.sum_congr rfl fun m hm => by
        rw [hpow' n m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
    rw [this, hpow n]
    simp only [hW]
    ring
  rw [Finset.sum_range_succ, hgoal]
  nlinarith
