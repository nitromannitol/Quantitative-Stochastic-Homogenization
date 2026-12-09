import QuantitativeStochasticHomogenization.Ch02.Sec02.Proposition211Iteration2

/-!
# The iteration in the proof of Proposition 2.11, continued: (2.56)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 2.2, proof of Proposition 2.11, AKM 4733-4758: the iteration of (2.61),
`F̃_n ≤ θ^n F̃_0 + C Σ_{k=0}^n θ^k 3^{-κ(n-k)/2}` (`propIter_iterate`), the bound
`Σ_{k=0}^n θ^k 3^{-κ(n-k)/2} ≤ C n (θ ∨ 3^{-κ/2})^n ≤ C θ'^n` with `θ'` closer to `1`
(`propIter_sum_pow_le`, `nat_succ_mul_pow_le`), `F̃_0 = F_0 ≤ C`, hence `F̃_n ≤ C θ'^n`, and with
`θ' = 3^{-α}` the estimate (2.56) `E_n ≤ C 3^{-nα}` (`estimate_2_56`), through `E_n ≤ 2^d F_n`
(2.58) and `F_n ≤ F̃_n` (AKM 4672-4673).
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Real sequences -/

/-- The iteration of `X_{n+1} ≤ θ X_n + C ρ^n` (AKM 4733-4740):
`X_n ≤ θ^n X_0 + (C/ρ) Σ_{k=0}^n θ^k ρ^{n-k}`. -/
theorem propIter_iterate {θ C ρ : ℝ} (hθ : 0 ≤ θ) (hρ : 0 < ρ) (hC : 0 ≤ C) (X : ℕ → ℝ)
    (h : ∀ n, X (n + 1) ≤ θ * X n + C * ρ ^ n) (n : ℕ) :
    X n ≤ θ ^ n * X 0 + C / ρ * ∑ k ∈ Finset.range (n + 1), θ ^ k * ρ ^ (n - k) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    simp only [Nat.sub_self, pow_zero, one_mul, mul_one]
    linarith [div_nonneg hC hρ.le]
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_add_right, pow_zero, one_mul, Nat.sub_zero]
    have e : ∑ k ∈ Finset.range (n + 1), θ ^ (k + 1) * ρ ^ (n - k) =
        θ * ∑ k ∈ Finset.range (n + 1), θ ^ k * ρ ^ (n - k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have e2 : C / ρ * ρ ^ (n + 1) = C * ρ ^ n := by
      calc C / ρ * ρ ^ (n + 1) = C * ρ ^ n * (ρ / ρ) := by ring
        _ = C * ρ ^ n := by rw [div_self hρ.ne', mul_one]
    have hih := mul_le_mul_of_nonneg_left ih hθ
    rw [e, pow_succ]
    nlinarith [h n, hih, e2]

/-- `Σ_{k=0}^n θ^k ρ^{n-k} ≤ (n + 1) (θ ∨ ρ)^n` (AKM 4747). -/
theorem propIter_sum_pow_le {θ ρ : ℝ} (hθ : 0 ≤ θ) (hρ : 0 ≤ ρ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), θ ^ k * ρ ^ (n - k) ≤ ((n : ℝ) + 1) * max θ ρ ^ n := by
  calc ∑ k ∈ Finset.range (n + 1), θ ^ k * ρ ^ (n - k) ≤
        ∑ _k ∈ Finset.range (n + 1), max θ ρ ^ n := Finset.sum_le_sum fun k hk => by
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          calc θ ^ k * ρ ^ (n - k) ≤ max θ ρ ^ k * max θ ρ ^ (n - k) :=
                mul_le_mul (pow_le_pow_left₀ hθ (le_max_left θ ρ) k)
                  (pow_le_pow_left₀ hρ (le_max_right θ ρ) (n - k)) (pow_nonneg hρ _)
                  (pow_nonneg (hθ.trans (le_max_left θ ρ)) k)
            _ = max θ ρ ^ n := by rw [← pow_add, Nat.add_sub_cancel' hkn]
    _ = ((n : ℝ) + 1) * max θ ρ ^ n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- `(n + 1) r^n ≤ Σ_{k=0}^n r^k ≤ 1/(1 - r)` for `0 ≤ r < 1` (fill: the constant of AKM 4747). -/
theorem nat_succ_mul_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ((n : ℝ) + 1) * r ^ n ≤ 1 / (1 - r) := by
  calc ((n : ℝ) + 1) * r ^ n = ∑ _k ∈ Finset.range (n + 1), r ^ n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    _ ≤ ∑ k ∈ Finset.range (n + 1), r ^ k := Finset.sum_le_sum fun k hk =>
        pow_le_pow_of_le_one hr0 hr1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    _ ≤ 1 / (1 - r) := propIter_geom_sum_le hr0 hr1 _

/-- `F_n ≤ s^n Σ_{m≤n} q^m F_m` for `q s = 1` and `F ≥ 0`: the term `m = n`. -/
theorem propIter_le_tilde {q s : ℝ} (hqs : q * s = 1) (hs0 : 0 ≤ s) (hq0 : 0 ≤ q) (F : ℕ → ℝ)
    (hF0 : ∀ m, 0 ≤ F m) (n : ℕ) :
    F n ≤ s ^ n * ∑ m ∈ Finset.range (n + 1), q ^ m * F m := by
  rw [Finset.sum_range_succ, mul_add]
  have e : s ^ n * (q ^ n * F n) = F n := by
    calc s ^ n * (q ^ n * F n) = (q * s) ^ n * F n := by ring
      _ = F n := by rw [hqs, one_pow, one_mul]
  rw [e]
  have := mul_nonneg (pow_nonneg hs0 n)
    (Finset.sum_nonneg fun m (_ : m ∈ Finset.range n) => mul_nonneg (pow_nonneg hq0 m) (hF0 m))
  linarith

/-! ## `F_n ≤ F̃_n` and `F̃_0 = F_0` -/

/-- `F_n ≤ F̃_n` (AKM 4672-4673). -/
theorem propIterF_le_propIterFTilde [NeZero d] (P : Measure (CoefficientField d Λ)) (κ : ℝ)
    (n : ℕ) : propIterF P n ≤ propIterFTilde P κ n := by
  unfold propIterFTilde
  simp only [three_rpow_half_mul_nat, three_rpow_neg_half_mul_nat]
  exact propIter_le_tilde (three_rpow_half_mul_three_rpow_neg_half κ)
    (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by norm_num) _)
    (fun m => propIterF P m) (fun m => propIterF_nonneg P m) n

theorem propIterFTilde_zero (P : Measure (CoefficientField d Λ)) (κ : ℝ) :
    propIterFTilde P κ 0 = propIterF P 0 := by
  simp [propIterFTilde]

/-! ## (2.56) -/

/-- ROUTE DEVIATION (erratum E-2.56-alpha, approved 2026-12-09): AKM 4757 takes
`α := log 3/|log θ|` "so that `θ = 3^{-α}`"; the printed quotient is inverted, and here
`α := |log θ'|/log 3`, so that `θ' = 3^{-α}` as the text says.

**(2.56)** (AKM 4733-4758): there is `κ(d) > 0` and, for every `Λ ≥ 1`, there are `α(d, Λ) > 0`
and `C(d, Λ) < ∞` such that `F̃_n ≤ C 3^{-nα}`, `F_n ≤ C 3^{-nα}` and `E_n ≤ C 3^{-nα}` for every
law satisfying (0.10)–(0.11) and every `n`. The iteration of (2.61) gives
`F̃_n ≤ θ^n F̃_0 + C Σ_{k=0}^n θ^k 3^{-κ(n-k)/2}`; with `μ = θ ∨ 3^{-κ/2}` the sum is at most
`(n + 1) μ^n ≤ C θ'^n` for `θ' = (1 + μ)/2` ("making θ closer to 1"); `F̃_0 = F_0 ≤ C`; so
`F̃_n ≤ C θ'^n`. AKM 4757 takes "`α := log 3/|log θ|` so that `θ = 3^{-α}`"; the quotient as printed
is inverted, and the stated property `θ' = 3^{-α}` is used: `α = |log θ'|/log 3`. Then
`E_n ≤ 2^d F_n` (2.58) and `F_n ≤ F̃_n`. -/
theorem estimate_2_56 [NeZero d] :
    ∃ κ : ℝ, 0 < κ ∧ ∀ Λ : ℝ, 1 ≤ Λ → ∃ α C : ℝ, 0 < α ∧ 0 ≤ C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ n : ℕ,
        propIterFTilde P κ n ≤ C * (3 : ℝ) ^ (-((n : ℝ) * α)) ∧
        propIterF P n ≤ C * (3 : ℝ) ^ (-((n : ℝ) * α)) ∧
        propIterE P n ≤ C * (3 : ℝ) ^ (-((n : ℝ) * α)) := by
  obtain ⟨κ, hκ, h261⟩ := propIterFTilde_succ_le (d := d)
  refine ⟨κ, hκ, fun Λ hΛ => ?_⟩
  obtain ⟨θ, C, hθ1, hθ2, hC, hit⟩ := h261 Λ hΛ
  have hθ0 : 0 ≤ θ := by linarith
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = (3 : ℝ) ^ (-(κ / 2)) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρdef]; exact Real.rpow_pos_of_pos (by norm_num) _
  have hρ1 : ρ < 1 := by
    rw [hρdef]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨μ, hμdef⟩ : ∃ μ : ℝ, μ = max θ ρ := ⟨_, rfl⟩
  have hμ1 : μ < 1 := by rw [hμdef]; exact max_lt hθ2 hρ1
  have hθμ : θ ≤ μ := by rw [hμdef]; exact le_max_left θ ρ
  have hμ0 : 0 ≤ μ := hθ0.trans hθμ
  obtain ⟨θ', hθ'def⟩ : ∃ θ' : ℝ, θ' = (1 + μ) / 2 := ⟨_, rfl⟩
  have hθ'0 : 0 < θ' := by rw [hθ'def]; linarith
  have hθ'1 : θ' < 1 := by rw [hθ'def]; linarith
  have hμθ' : μ < θ' := by rw [hθ'def]; linarith
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = μ / θ' := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrdef]; exact div_nonneg hμ0 hθ'0.le
  have hr1 : r < 1 := by rw [hrdef]; exact (div_lt_one hθ'0).mpr hμθ'
  have hμr : μ = r * θ' := by rw [hrdef, div_mul_cancel₀ _ hθ'0.ne']
  obtain ⟨C₀, hC₀def⟩ : ∃ C₀ : ℝ, C₀ = d * (2 * Λ + 6) := ⟨_, rfl⟩
  have hC₀ : 0 ≤ C₀ := by rw [hC₀def]; exact mul_nonneg (Nat.cast_nonneg d) (by linarith)
  have hCρ : 0 ≤ C / ρ := div_nonneg hC hρ0.le
  have hr' : 0 ≤ 1 / (1 - r) := div_nonneg zero_le_one (by linarith)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = C₀ + C / ρ * (1 / (1 - r)) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; exact add_nonneg hC₀ (mul_nonneg hCρ hr')
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlθ : Real.log θ' < 0 := Real.log_neg hθ'0 hθ'1
  obtain ⟨α, hαdef⟩ : ∃ α : ℝ, α = -Real.log θ' / Real.log 3 := ⟨_, rfl⟩
  have hα : 0 < α := by rw [hαdef]; exact div_pos (by linarith) hl3
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  refine ⟨α, 2 ^ d * K, hα, mul_nonneg (by positivity) hK, fun P hP n => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  -- `3^{-nα} = θ'^n`
  have e3 : (3 : ℝ) ^ (-((n : ℝ) * α)) = θ' ^ n := by
    have el : Real.log 3 * -((n : ℝ) * α) = n * Real.log θ' := by
      calc Real.log 3 * -((n : ℝ) * α) = n * Real.log θ' * (Real.log 3 / Real.log 3) := by
            rw [hαdef]; ring
        _ = n * Real.log θ' := by rw [div_self hl3.ne', mul_one]
    rw [Real.rpow_def_of_pos (by norm_num), el, Real.exp_nat_mul, Real.exp_log hθ'0]
  -- the iteration of (2.61)
  have hX : ∀ m : ℕ, propIterFTilde P κ (m + 1) ≤ θ * propIterFTilde P κ m + C * ρ ^ m :=
    fun m => by
      have h := hit P hP m
      rwa [three_rpow_neg_half_mul_nat, ← hρdef] at h
  have hiter := propIter_iterate hθ0 hρ0 hC (fun m => propIterFTilde P κ m) hX n
  have hsum := propIter_sum_pow_le hθ0 hρ0.le n
  rw [← hμdef] at hsum
  have hμn : ((n : ℝ) + 1) * μ ^ n ≤ 1 / (1 - r) * θ' ^ n := by
    calc ((n : ℝ) + 1) * μ ^ n = ((n : ℝ) + 1) * r ^ n * θ' ^ n := by rw [hμr, mul_pow]; ring
      _ ≤ 1 / (1 - r) * θ' ^ n :=
          mul_le_mul_of_nonneg_right (nat_succ_mul_pow_le hr0 hr1 n) (pow_nonneg hθ'0.le n)
  have hθn : θ ^ n ≤ θ' ^ n := pow_le_pow_left₀ hθ0 (hθμ.trans hμθ'.le) n
  have hF0 : propIterFTilde P κ 0 ≤ C₀ := by
    rw [propIterFTilde_zero, hC₀def]; exact propIterF_le_const hΛ 0
  have hF00 := propIterFTilde_nonneg P κ 0
  have h1 : θ ^ n * propIterFTilde P κ 0 ≤ θ' ^ n * C₀ :=
    mul_le_mul hθn hF0 hF00 (pow_nonneg hθ'0.le n)
  have h2 : C / ρ * ∑ k ∈ Finset.range (n + 1), θ ^ k * ρ ^ (n - k) ≤
      C / ρ * (1 / (1 - r) * θ' ^ n) :=
    mul_le_mul_of_nonneg_left (hsum.trans hμn) hCρ
  have hT : propIterFTilde P κ n ≤ K * θ' ^ n := by
    rw [hKdef]
    linarith [hiter, h1, h2]
  have hFF := propIterF_le_propIterFTilde P κ n
  have hE := (propIterE_le_and_propIterF_le (P := P) hΛ n).1
  have hKθ : 0 ≤ K * θ' ^ n := mul_nonneg hK (pow_nonneg hθ'0.le n)
  have h2K := mul_le_mul_of_nonneg_right h2d hKθ
  rw [e3]
  refine ⟨by linarith [hT, h2K], by linarith [hFF, hT, h2K], ?_⟩
  have h2F := mul_le_mul_of_nonneg_left (hFF.trans hT) (by positivity : (0 : ℝ) ≤ 2 ^ d)
  linarith [hE, h2F]

end QSH
