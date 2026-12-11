import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma910Step2Dyadic

/-!
# Lemma 9.10, Step 2: the powers of `t` and `s`

Armstrong–Kuusi–Mourrat, Lemma 9.10, proof, Step 2, AKM.txt 22704-22810: with
`r = M t^{(1+ε)/2}`, `ε = δ(2−σ)/d`, the cube sums are `O_σ(CKt^{−δ(2−σ)/2−1}s^{−1/2−d/4})`
("shrinking δ"). Real inequalities only.

* `geom_exp_le_l910`: `(2^k)^{d/2} e^{−4^k y} ⩽ 2^{−k} e^{−y}` for `y ⩾ 2d`, `d ⩾ 1`
  (the sum over `k` of the `g_k` families).
* `sqrt_pow_cell_le_l910`: `√((4(ρ + 2))^d) ⩽ 8^{d/2} ρ^{d/2}` for `ρ ⩾ 2` (the cells of side
  `4(r + 2)`).
-/

open Set Filter

noncomputable section

namespace QSH

/-- `(2^k)^{d/2} e^{−4^k y} ⩽ 2^{−k} e^{−y}` for `y ⩾ 2d`, `d ⩾ 1`. -/
theorem geom_exp_le_l910 {d : ℕ} (hd : 1 ≤ d) {y : ℝ} (hy : 2 * d ≤ y) (k : ℕ) :
    ((2 : ℝ) ^ k) ^ ((d : ℝ) / 2) * Real.exp (-((4 : ℝ) ^ k * y)) ≤
      (1 / 2) ^ k * Real.exp (-y) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hy0 : 0 ≤ y := by linarith
  have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  -- `(2^k)^{d/2} ⩽ (2^k)^d = (2^d)^k`
  have h1 : ((2 : ℝ) ^ k) ^ ((d : ℝ) / 2) ≤ ((2 : ℝ) ^ d) ^ k := by
    calc ((2 : ℝ) ^ k) ^ ((d : ℝ) / 2) ≤ ((2 : ℝ) ^ k) ^ (d : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h2k (by linarith)
      _ = ((2 : ℝ) ^ d) ^ k := by rw [Real.rpow_natCast, ← pow_mul, ← pow_mul, mul_comm]
  -- `4^k ⩾ 1 + 3k`
  have h4 : (1 : ℝ) + 3 * k ≤ (4 : ℝ) ^ k := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 3 by norm_num) k
    norm_num at this ⊢
    linarith
  have h3 : Real.exp (-((4 : ℝ) ^ k * y)) ≤ Real.exp (-y) * Real.exp (-(6 * d) * k) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_le_mul_of_nonneg_left h4 hy0]
  -- `2^d e^{−6d} ⩽ 1/2`
  have h5 : (2 : ℝ) ^ d * Real.exp (-(6 * d)) ≤ 1 / 2 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h2e : (2 : ℝ) ^ d ≤ Real.exp d := by
      calc (2 : ℝ) ^ d ≤ Real.exp 1 ^ d := pow_le_pow_left₀ (by norm_num) he d
        _ = Real.exp d := by rw [← Real.exp_nat_mul, mul_one]
    calc (2 : ℝ) ^ d * Real.exp (-(6 * d)) ≤ Real.exp d * Real.exp (-(6 * d)) :=
          mul_le_mul_of_nonneg_right h2e (Real.exp_pos _).le
      _ = Real.exp (-(5 * d)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          norm_num
          have := Real.add_one_le_exp (1 : ℝ); linarith
  have h6 : Real.exp (-(6 * d) * k) = Real.exp (-(6 * d)) ^ k := by
    rw [← Real.exp_nat_mul]; ring_nf
  calc ((2 : ℝ) ^ k) ^ ((d : ℝ) / 2) * Real.exp (-((4 : ℝ) ^ k * y))
      ≤ ((2 : ℝ) ^ d) ^ k * (Real.exp (-y) * Real.exp (-(6 * d)) ^ k) := by
        rw [← h6]
        exact mul_le_mul h1 h3 (Real.exp_pos _).le (by positivity)
    _ = ((2 : ℝ) ^ d * Real.exp (-(6 * d))) ^ k * Real.exp (-y) := by rw [mul_pow]; ring
    _ ≤ (1 / 2) ^ k * Real.exp (-y) := by
        gcongr

/-- `√((4(ρ + 2))^d) ⩽ 8^{d/2} ρ^{d/2}` for `ρ ⩾ 2`. -/
theorem sqrt_pow_cell_le_l910 {d : ℕ} {ρ : ℝ} (hρ : 2 ≤ ρ) :
    Real.sqrt ((4 * (ρ + 2)) ^ d) ≤ (8 : ℝ) ^ ((d : ℝ) / 2) * ρ ^ ((d : ℝ) / 2) := by
  have hρ0 : 0 ≤ ρ := by linarith
  have hle : 4 * (ρ + 2) ≤ 8 * ρ := by linarith
  have h1 : Real.sqrt ((4 * (ρ + 2)) ^ d) ≤ Real.sqrt ((8 * ρ) ^ d) :=
    Real.sqrt_le_sqrt (pow_le_pow_left₀ (by positivity) hle d)
  refine h1.trans (le_of_eq ?_)
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    Real.mul_rpow (by norm_num) hρ0]
  congr 2 <;> ring

end QSH
