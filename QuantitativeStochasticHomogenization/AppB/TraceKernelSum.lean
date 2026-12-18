import QuantitativeStochasticHomogenization.AppB.TraceHardy

/-!
# The geometric kernel sum

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.15 (Sobolev trace theorem, (B.10) with the Besov norm). No printed proof
(p. 470: a special case of [82, Chap. VII, Theorem 1], see also [94]; neither source
available); the proof formalized here is a standard argument, reconstructed, not compared with the
sources (no deviation row).

* `tsum_indicator_rpow_two_pow_le`: for `r > 0`, `c > 0` and `δ > 0`,
  `∑_{j : δ ≤ c 2^{-j}} (2^r)^j ≤ (1 − 2^{-r})⁻¹ (c/δ)^r`. Summing the scales `j` at which a pair of
  points at distance `δ` is seen turns the weights `2^{jr}` into the kernel `δ^{-r}`.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace QSH

/-- **The geometric kernel sum.** For `r > 0`, `c > 0`, `δ > 0`:
`∑_{j : δ ≤ c 2^{-j}} (2^r)^j ≤ (1 − 2^{-r})⁻¹ (c/δ)^r`. -/
theorem tsum_indicator_rpow_two_pow_le {r : ℝ} (hr : 0 < r) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    ∑' j : ℕ, {j : ℕ | δ ≤ c * (2⁻¹ : ℝ) ^ j}.indicator (fun j => ((2 : ℝ≥0∞) ^ r) ^ j) j ≤
      (1 - ((2 : ℝ≥0∞) ^ r)⁻¹)⁻¹ * ENNReal.ofReal (c / δ) ^ r := by
  set x : ℝ≥0∞ := (2 : ℝ≥0∞) ^ r with hx
  set P : ℕ → Prop := fun j => δ ≤ c * (2⁻¹ : ℝ) ^ j with hP
  have hx0 : x ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  have hxt : x ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr.le (by norm_num)
  have hanti : ∀ {j k : ℕ}, j ≤ k → P k → P j := fun hjk hk =>
    hk.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk)
      hc.le)
  by_cases h0 : P 0
  swap
  · have : ∀ j, {j : ℕ | δ ≤ c * (2⁻¹ : ℝ) ^ j}.indicator (fun j => x ^ j) j = 0 :=
      fun j => indicator_of_notMem (show j ∉ {j : ℕ | δ ≤ c * (2⁻¹ : ℝ) ^ j} from
        fun hj => h0 (hanti (Nat.zero_le j) hj)) _
    rw [tsum_congr this, tsum_zero]
    exact bot_le
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < δ / c by positivity)
    (by norm_num : (2⁻¹ : ℝ) < 1)
  have hN' : ¬ P N := by
    simp only [hP, not_le]
    have := (lt_div_iff₀ hc).1 hN
    linarith
  set J := Nat.findGreatest P N with hJ
  have hPJ : P J := Nat.findGreatest_spec (P := P) (Nat.zero_le N) h0
  have hle : ∀ j, P j → j ≤ J := fun j hj => Nat.le_findGreatest
    (not_lt.1 fun hNj => hN' (hanti hNj.le hj)) hj
  have hterm : ∀ j ≤ J, x ^ j = x ^ J * x⁻¹ ^ (J - j) := fun j hj => by
    conv_rhs => rw [show J = j + (J - j) by omega, pow_add]
    rw [show j + (J - j) - j = J - j by omega, mul_assoc, ← mul_pow,
      ENNReal.mul_inv_cancel hx0 hxt, one_pow, mul_one]
  have hxJ : x ^ J ≤ ENNReal.ofReal (c / δ) ^ r := by
    rw [hx, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm, ENNReal.rpow_mul,
      ENNReal.rpow_natCast]
    gcongr
    have h2 : (2 : ℝ≥0∞) ^ J = ENNReal.ofReal (2 ^ J) := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [h2]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hδ]
    have := hPJ
    simp only [hP] at this
    calc (2 : ℝ) ^ J * δ ≤ 2 ^ J * (c * (2⁻¹ : ℝ) ^ J) := by gcongr
      _ = c := by rw [mul_left_comm, ← mul_pow]; norm_num
  calc ∑' j : ℕ, {j : ℕ | δ ≤ c * (2⁻¹ : ℝ) ^ j}.indicator (fun j => x ^ j) j
      = ∑ j ∈ Finset.range (J + 1), {j : ℕ | δ ≤ c * (2⁻¹ : ℝ) ^ j}.indicator (fun j => x ^ j) j :=
        tsum_eq_sum fun j hj => indicator_of_notMem (show j ∉ {j : ℕ | δ ≤ c * (2⁻¹ : ℝ) ^ j} from
          fun hPj => hj (Finset.mem_range.2 (Nat.lt_succ_of_le (hle j hPj)))) _
    _ ≤ ∑ j ∈ Finset.range (J + 1), x ^ J * x⁻¹ ^ (J - j) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← hterm j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
        exact indicator_le_self _ _ _
    _ = x ^ J * ∑ i ∈ Finset.range (J + 1), x⁻¹ ^ i := by
        rw [← Finset.mul_sum]
        congr 1
        have := Finset.sum_range_reflect (fun i => x⁻¹ ^ i) (J + 1)
        simp only [Nat.add_sub_cancel] at this
        exact this
    _ ≤ x ^ J * ∑' i, x⁻¹ ^ i := by gcongr; exact ENNReal.sum_le_tsum _
    _ = x ^ J * (1 - x⁻¹)⁻¹ := by rw [ENNReal.tsum_geometric]
    _ ≤ ENNReal.ofReal (c / δ) ^ r * (1 - x⁻¹)⁻¹ := by gcongr
    _ = _ := mul_comm _ _

end QSH
