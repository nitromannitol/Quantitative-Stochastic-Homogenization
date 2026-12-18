import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427StepsRandom

/-!
# Proposition 4.27, Steps 1-4 in the metric of `ā`, random part II: the partition

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27, Step 1 (pp. 182–183), `d = 2`, in the coordinates `x = Q y` of the
gap erratum E-4.27-S6 (items 2-3) and the kernels of E-4.156.

* Step 1, the concrete partition of unity (4.151) (`m = 3`):
  `χ(v) = smoothTransition(4(1 − v)/3)` (`p427PartChi`), the profile `η̂(u) = χ(u) − χ(4u)`
  (`p427PartProfile`), supported in `[1/16, 1]` (the printed `A_k`), the pieces `η_0 = χ(·/r²)` and
  `η_k = η̂(·/(r2^k)²)` of the variable `|Q⁻¹x|²`
  (`p427PartCutoff`), the telescoping `Σ_{k≤N} η_k = χ(·/(r2^N)²)`
  (`p427_sum_partCutoff_eq`), and `Σ_k η_k^ā ≡ 1` (`p427_tsum_partCutoff_eq_one`); the annulus
  conditions of `p427_measurable_sk` / `p427_step7_sum` hold at `m = 3` (`p427PartProfile_props`).
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology Matrix

noncomputable section

namespace QSH

/-! ## Step 1: the concrete partition -/

/-- Departure from the printed proof (erratum E-4.27-S6), Step 1 (pp. 182–183): the cutoff profile
`χ(v) = smoothTransition(4(1 − v)/3)` of the variable `v = |Q⁻¹x|²/ρ²`: `χ = 1` on
`(-∞, 1/4]`, `χ = 0` on `[1, ∞)`. The pieces `η_k = η̂(|Q⁻¹x|²/(r2^k)²)` are supported in the
printed `A_k = B_{r2^k} \ B_{r2^{k−2}}` (in the metric of `ā`), `η_0` in `B_r`; (4.152) holds by
the scaling (4.153). -/
def p427PartChi (v : ℝ) : ℝ := Real.smoothTransition (4 * (1 - v) / 3)

/-- Departure from the printed proof (erratum E-4.27-S6), Step 1: the annular profile `η̂(u) = χ(u) − χ(4u)`. -/
def p427PartProfile (u : ℝ) : ℝ := p427PartChi u - p427PartChi (4 * u)

/-- Departure from the printed proof (erratum E-4.27-S6), Step 1: the profiles of the pieces of the partition, as
functions of `v = |Q⁻¹x|²`: `η_0(v) = χ(v/r²)` and `η_k(v) = η̂(v/(r2^k)²)` for `k ≥ 1`
(the dilation symmetry (4.153)). -/
def p427PartCutoff (r : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun v => p427PartChi (v / r ^ 2)
  | k + 1 => fun v => p427PartProfile (v / (r * 2 ^ (k + 1)) ^ 2)

theorem contDiff_p427PartChi : ContDiff ℝ ∞ p427PartChi :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_const.sub contDiff_id)).div_const _)

theorem p427PartChi_eq_one {v : ℝ} (hv : v ≤ 1 / 4) : p427PartChi v = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

theorem p427PartChi_eq_zero {v : ℝ} (hv : 1 ≤ v) : p427PartChi v = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rw [div_nonpos_iff]; right; constructor <;> linarith)

theorem p427PartChi_antitone : Antitone p427PartChi := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

theorem contDiff_p427PartProfile : ContDiff ℝ ∞ p427PartProfile :=
  contDiff_p427PartChi.sub (contDiff_p427PartChi.comp (contDiff_const.mul contDiff_id))

/-- Departure from the printed proof (erratum E-4.27-S6), Step 1: the profile `η̂` with `0 ≤ η̂ ≤ 1`, vanishing on
`(-∞, 1/16)` and `[1, ∞)` (the printed `A_k`: `a = 1/16`, `b = 1`); at `m = 3` it satisfies the
annulus conditions `(1/8 + 2^{-m})² ≤ 1/16` and `1 ≤ (2 − 2^{-m})²` of `p427_measurable_sk` /
`p427_step7_sum`. -/
theorem p427PartProfile_props :
    ContDiff ℝ ∞ p427PartProfile ∧ (∀ v, v < 1 / 16 → p427PartProfile v = 0) ∧
      (∀ v, 1 ≤ v → p427PartProfile v = 0) ∧ (∀ v, 0 ≤ p427PartProfile v) ∧
      (∀ v, p427PartProfile v ≤ 1) ∧ (1 / 8 + ((2 : ℝ) ^ 3)⁻¹) ^ 2 ≤ 1 / 16 ∧
      (1 : ℝ) ≤ (2 - ((2 : ℝ) ^ 3)⁻¹) ^ 2 := by
  refine ⟨contDiff_p427PartProfile, fun v hv => ?_, fun v hv => ?_, fun v => ?_, fun v => ?_,
    by norm_num, by norm_num⟩
  · simp only [p427PartProfile]
    rw [p427PartChi_eq_one (by linarith), p427PartChi_eq_one (by linarith), sub_self]
  · simp only [p427PartProfile]
    rw [p427PartChi_eq_zero hv, p427PartChi_eq_zero (by linarith), sub_self]
  · simp only [p427PartProfile, sub_nonneg]
    rcases le_or_gt v 0 with h | h
    · rw [p427PartChi_eq_one (by linarith), p427PartChi_eq_one (by linarith)]
    · exact p427PartChi_antitone (by linarith)
  · have h1 : p427PartChi v ≤ 1 := Real.smoothTransition.le_one _
    have h2 : 0 ≤ p427PartChi (4 * v) := Real.smoothTransition.nonneg _
    simp only [p427PartProfile]
    linarith

/-- Departure from the printed proof (erratum E-4.27-S6), Step 1, (4.151): the telescoping
`Σ_{k≤N} η_k(v) = χ(v/(r2^N)²)`, since `η̂(v/(r2^k)²) = χ(v/(r2^k)²) − χ(v/(r2^{k−1})²)`. -/
theorem p427_sum_partCutoff_eq {r : ℝ} (hr : 0 < r) (N : ℕ) (v : ℝ) :
    ∑ k ∈ Finset.range (N + 1), p427PartCutoff r k v = p427PartChi (v / (r * 2 ^ N) ^ 2) := by
  induction N with
  | zero => simp [p427PartCutoff]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [p427PartCutoff, p427PartProfile]
    have h4 : 4 * (v / (r * 2 ^ (N + 1)) ^ 2) = v / (r * 2 ^ N) ^ 2 := by
      have : (0 : ℝ) < r * 2 ^ N := by positivity
      rw [pow_succ]
      field_simp
      ring
    rw [h4]
    ring

/-- Departure from the printed proof (erratum E-4.27-S6), Step 1, (4.151) in the metric of `ā`: on the ellipse
`|Q⁻¹x| ≤ r2^{N−1}`, `Σ_{k≤N} η_k^ā(x) = 1`. -/
theorem p427_sum_partCutoff_eq_one {d : ℕ} (Q : Mat d) {r : ℝ} (hr : 0 < r) (N : ℕ) {x : Vec d}
    (hx : p427Quad Q x ≤ (r * 2 ^ N) ^ 2 / 4) :
    ∑ k ∈ Finset.range (N + 1), p427Cutoff Q (p427PartCutoff r k) x = 1 := by
  simp only [p427Cutoff]
  rw [p427_sum_partCutoff_eq hr]
  refine p427PartChi_eq_one ?_
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Departure from the printed proof (erratum E-4.27-S6), Step 1, (4.151) in the metric of `ā`:
`Σ_{k ≥ 0} η_k^ā ≡ 1` (for each `x` only finitely many terms are nonzero), through the transfer
`p427StepCutoff_sum_eq_one` of the scalar partition `Σ_{k≤N+1} η_k(|y|²) = 1`, `|y| < r2^N`. -/
theorem p427_tsum_partCutoff_eq_one {d : ℕ} (Q : Mat d) {r : ℝ} (hr : 0 < r) (x : Vec d) :
    ∑' k, p427Cutoff Q (p427PartCutoff r k) x = 1 := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (p427Quad Q x / r ^ 2) (by norm_num : (1 : ℝ) < 4)
  have hr2 : 0 < r ^ 2 := by positivity
  have hsq : ∀ k : ℕ, (r * 2 ^ k) ^ 2 = r ^ 2 * 4 ^ k := fun k => by
    rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  have hlt : p427Quad Q x < (r * 2 ^ N) ^ 2 := by
    rw [hsq, mul_comm]
    exact (div_lt_iff₀ hr2).mp hN
  have hz : ∀ k ∉ Finset.range (N + 2), p427Cutoff Q (p427PartCutoff r k) x = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 :=
      ⟨k - 1, by have := Finset.mem_range.not.mp hk; omega⟩
    have hNj : N + 1 ≤ j := by have := Finset.mem_range.not.mp hk; omega
    have hle : (r * 2 ^ (N + 1)) ^ 2 ≤ (r * 2 ^ j) ^ 2 := by
      rw [hsq, hsq]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hNj) hr2.le
    have e : (r * 2 ^ (j + 1)) ^ 2 = 4 * (r * 2 ^ j) ^ 2 := by rw [pow_succ]; ring
    have e' : (r * 2 ^ (N + 1)) ^ 2 = 4 * (r * 2 ^ N) ^ 2 := by rw [pow_succ]; ring
    show p427PartProfile (p427Quad Q x / (r * 2 ^ (j + 1)) ^ 2) = 0
    refine p427PartProfile_props.2.1 _ ?_
    rw [e, div_lt_iff₀ (by positivity)]
    linarith
  rw [tsum_eq_sum hz]
  have h := p427StepCutoff_sum_eq_one Q (Finset.range (N + 2))
    (fun k y => if euclideanSq y < (r * 2 ^ N) ^ 2 then p427PartCutoff r k (euclideanSq y)
      else (if k = 0 then 1 else 0))
    (fun y => by
      split_ifs with hy
      · rw [p427_sum_partCutoff_eq hr]
        refine p427PartChi_eq_one ?_
        have e' : (r * 2 ^ (N + 1)) ^ 2 = 4 * (r * 2 ^ N) ^ 2 := by rw [pow_succ]; ring
        rw [e', div_le_iff₀ (by positivity)]
        linarith
      · simp)
    x
  have hlt' : euclideanSq (Q⁻¹ *ᵥ x) < (r * 2 ^ N) ^ 2 := hlt
  simp only [p427StepCutoff, hlt', ↓reduceIte] at h
  exact h

end QSH
