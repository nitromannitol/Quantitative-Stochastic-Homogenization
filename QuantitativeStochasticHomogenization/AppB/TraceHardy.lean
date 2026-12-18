import QuantitativeStochasticHomogenization.AppB.TraceGraph

/-!
# The discrete Hardy inequality of the trace theorem

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.15 (Sobolev trace theorem, (B.10) with the Besov norm). No printed proof
(p. 470: a special case of [82, Chap. VII, Theorem 1], see also [94]; neither source
available); the proof formalized here is a standard argument, reconstructed, not compared with the
sources (no deviation row). In it, the difference `f(x) − (f)_{Q_k⁺(x)}` is the tail
`∑_{j ≥ k} a_j(x)` of the differences of averages over the cubes `Q_j⁺(x)` of side `≍ 2^{-j}` in
the cone of a chart at `x ∈ ∂U`, and the weighted sum over the scales `k` of the `p`-th powers of
these tails is bounded by the discrete Hardy inequality

`∑_k b^k (∑_{j ≥ k} a_j)^q ≤ C(b, q) ∑_j b^j a_j^q`, `b > 1`, `q ≥ 1`

(`tsum_mul_tsum_shift_rpow_le`, with `b = 2^{(α − 1/p) p}`, `q = p`), with
`C(b, q) = ((1 − b^{-1/q})⁻¹)^q` (`traceHardyConst`, finite: `traceHardyConst_ne_top`).

The proof is Minkowski's inequality for a series (`lintegral_tsum_rpow_le`) for the counting
measure on `ℕ`, applied to the shifted sequences `k ↦ b^{k/q} a_{k+j}`, whose `ℓ^q` norms are at
most `b^{-j/q} (∑_m b^m a_m^q)^{1/q}`, summed as a geometric series.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

/-- The constant `((1 − b^{-1/q})⁻¹)^q` of the discrete Hardy inequality
`tsum_mul_tsum_shift_rpow_le`. -/
def traceHardyConst (b : ℝ≥0∞) (q : ℝ) : ℝ≥0∞ :=
  ((1 - b⁻¹ ^ (1 / q))⁻¹) ^ q

theorem traceHardyConst_ne_top {b : ℝ≥0∞} (hb : 1 < b) {q : ℝ} (hq : 0 < q) :
    traceHardyConst b q ≠ ⊤ := by
  have hr : b⁻¹ ^ (1 / q) < 1 :=
    ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 hb) (one_div_pos.2 hq)
  refine ENNReal.rpow_ne_top_of_nonneg hq.le ?_
  rw [Ne, ENNReal.inv_eq_top, tsub_eq_zero_iff_le, not_le]
  exact hr

/-- **The discrete Hardy inequality.** For `b ∈ (1, ∞)`, `q ≥ 1` and `a : ℕ → [0, ∞]`,
`∑_k b^k (∑_{j ≥ k} a_j)^q ≤ C(b, q) ∑_j b^j a_j^q`, with `C(b, q) = traceHardyConst b q`
(the tail `∑_{j ≥ k} a_j` written `∑_j a_{k+j}`). -/
theorem tsum_mul_tsum_shift_rpow_le {q : ℝ} (hq : 1 ≤ q) {b : ℝ≥0∞} (hb : 1 < b) (hbt : b ≠ ⊤)
    (a : ℕ → ℝ≥0∞) :
    ∑' k, b ^ k * (∑' j, a (k + j)) ^ q ≤ traceHardyConst b q * ∑' j, b ^ j * a j ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hb0 : b ≠ 0 := (zero_lt_one.trans hb).ne'
  set c : ℝ≥0∞ := b ^ (1 / q) with hc
  set r : ℝ≥0∞ := b⁻¹ ^ (1 / q) with hr
  set S : ℝ≥0∞ := ∑' m, b ^ m * a m ^ q with hS
  have rq : ∀ x : ℝ≥0∞, (x ^ (1 / q)) ^ q = x := fun x => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have qr : ∀ x : ℝ≥0∞, (x ^ q) ^ (1 / q) = x := fun x => by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  -- `(c^k)^q = b^k`
  have hck : ∀ k : ℕ, (c ^ k) ^ q = b ^ k := fun k => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm, ENNReal.rpow_mul,
      ENNReal.rpow_natCast, hc, rq]
  -- the shifted sequences
  set g : ℕ → ℕ → ℝ≥0∞ := fun j k => c ^ k * a (k + j) with hg
  have hgq : ∀ j k, g j k ^ q = b ^ k * a (k + j) ^ q := fun j k => by
    rw [hg, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, hck]
  -- the `ℓ^q` norm of one shifted sequence
  have hone : ∀ j, (∑' k, g j k ^ q) ^ (1 / q) ≤ r ^ j * S ^ (1 / q) := by
    intro j
    have hshift : ∑' k, g j k ^ q ≤ b⁻¹ ^ j * S := by
      have e : ∀ k, g j k ^ q = b⁻¹ ^ j * (b ^ (k + j) * a (k + j) ^ q) := fun k => by
        have hbj : b⁻¹ ^ j * b ^ j = 1 := by
          rw [← ENNReal.inv_pow]
          exact ENNReal.inv_mul_cancel (pow_ne_zero _ hb0) (ENNReal.pow_ne_top hbt)
        rw [hgq, pow_add, show b⁻¹ ^ j * (b ^ k * b ^ j * a (k + j) ^ q) =
          (b⁻¹ ^ j * b ^ j) * (b ^ k * a (k + j) ^ q) by ring, hbj, one_mul]
      simp_rw [e]
      rw [ENNReal.tsum_mul_left]
      gcongr
      exact ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective j)
        (fun m => b ^ m * a m ^ q)
    calc (∑' k, g j k ^ q) ^ (1 / q)
        ≤ (b⁻¹ ^ j * S) ^ (1 / q) := ENNReal.rpow_le_rpow hshift (one_div_pos.2 hq0).le
      _ = r ^ j * S ^ (1 / q) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.2 hq0).le, hr,
          ← ENNReal.rpow_natCast b⁻¹ j, ← ENNReal.rpow_natCast (b⁻¹ ^ (1 / q)) j,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm (j : ℝ)]
  -- Minkowski for the counting measure on `ℕ`
  have hmink : (∑' k, (∑' j, g j k) ^ q) ^ (1 / q) ≤ ∑' j, (∑' k, g j k ^ q) ^ (1 / q) := by
    have h := lintegral_tsum_rpow_le (μ := Measure.count) hq (g := g)
      (fun _ => measurable_of_countable _ |>.aemeasurable)
    simpa only [lintegral_count] using h
  have hlhs : ∀ k, b ^ k * (∑' j, a (k + j)) ^ q = (∑' j, g j k) ^ q := fun k => by
    rw [hg, ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ hq0.le, hck]
  have hgeom : ∑' j : ℕ, r ^ j * S ^ (1 / q) = (1 - r)⁻¹ * S ^ (1 / q) := by
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  have hroot : (∑' k, b ^ k * (∑' j, a (k + j)) ^ q) ^ (1 / q) ≤ (1 - r)⁻¹ * S ^ (1 / q) := by
    simp_rw [hlhs]
    exact hmink.trans ((ENNReal.tsum_le_tsum hone).trans hgeom.le)
  calc ∑' k, b ^ k * (∑' j, a (k + j)) ^ q
      = ((∑' k, b ^ k * (∑' j, a (k + j)) ^ q) ^ (1 / q)) ^ q := (rq _).symm
    _ ≤ ((1 - r)⁻¹ * S ^ (1 / q)) ^ q := ENNReal.rpow_le_rpow hroot hq0.le
    _ = traceHardyConst b q * S := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, rq, traceHardyConst]

end QSH
