import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma97Kernels
import QuantitativeStochasticHomogenization.Ch06.Sec01.StochasticSeries

/-!
# Lemma 9.7: Step 4 and the assembly

Armstrong–Kuusi–Mourrat, Lemma 9.7, AKM.txt 22172-22366. With `r_k = 2^{k+1} √t`,
`V_k = ∫∫ g(z)·∇_z P_{r_k}(t, y, z) P̄(s, x - y) dz dy` and `Ṽ_k = V_k - E[V_k]`, the splitting
(9.31) reads `∫ u(t, y) P̄(s, x - y) dy = E[...] - Ṽ_0 - ∑_k (Ṽ_{k+1} - Ṽ_k)`; here it is used as
the inequality `|Y| ≤ |E Y| + |Ṽ_0| + ∑_k |Ṽ_{k+1} - Ṽ_k|` (`abs_le_of_tendsto_telescope`), with
`Ṽ_k → -(Y - E Y)` from (9.13)-(9.14) (`abs_semigroupSolution_sub_le`,
`lintegral_gradY_sub_localized_le`). The terms are bounded by (9.32) (Step 1), (9.34) (Step 2) and
(9.37) (Step 3), all through `exists_osBound_fluxPairing_sub`, and summed by Lemma A.4
(`osBound_tsum_of_summable_scale`, `osBound_add`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

private theorem euclideanNorm_sub_le_a (u v : Vec d) :
    euclideanNorm (u - v) ≤ euclideanNorm u + euclideanNorm v := by
  have h := euclideanNorm_add_le' u (-v)
  have e : euclideanNorm (-v) = euclideanNorm v := by
    unfold euclideanNorm euclideanSq dot
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring
  rwa [← sub_eq_add_neg, e] at h

private theorem measurable_euclideanNorm_a {f : Vec d → Vec d} (hf : Measurable f) :
    Measurable fun z => euclideanNorm (f z) := by
  unfold euclideanNorm euclideanSq dot
  exact (Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hf)).sqrt

/-- **Telescoping**: if `W_k → L` and `∑ |W_{k+1} - W_k| < ∞`, then
`|L| ≤ |W_0| + ∑ |W_{k+1} - W_k|` (the splitting (9.31)). -/
theorem abs_le_of_tendsto_telescope {W : ℕ → ℝ} {L : ℝ} (hW : Tendsto W atTop (𝓝 L))
    (hs : Summable fun k => |W (k + 1) - W k|) :
    |L| ≤ |W 0| + ∑' k, |W (k + 1) - W k| := by
  refine le_of_tendsto' hW.abs fun n => ?_
  have htel : W n = W 0 + ∑ k ∈ Finset.range n, (W (k + 1) - W k) := by
    rw [Finset.sum_range_sub]
    ring
  calc |W n| ≤ |W 0| + ∑ k ∈ Finset.range n, |W (k + 1) - W k| := by
        rw [htel]
        exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ |W 0| + ∑' k, |W (k + 1) - W k| :=
        add_le_add le_rfl (hs.sum_le_tsum _ fun k _ => abs_nonneg _)

/-- **The scales of Step 3 are summable**: `e^{-4^{k+1}/C} 2^{k+2} 2^{(k+2)d/2} ≤ C' 4^{-k}`. -/
theorem exp_mul_pow_le {C : ℝ} (hC : 1 ≤ C) (k : ℕ) :
    Real.exp (-(4 : ℝ) ^ (k + 1) / C) * (2 ^ (k + 2) * Real.sqrt (2 ^ ((k + 2) * d))) ≤
      ((d + 2).factorial * C ^ (d + 2) * 4 ^ d) * (1 / 4) ^ k := by
  have hC0 : 0 < C := by linarith
  have h1 := pow_mul_exp_neg_le (d + 2) (ε := C⁻¹) (r := (4 : ℝ) ^ (k + 1)) (inv_pos.2 hC0)
    (by positivity)
  have he : -(4 : ℝ) ^ (k + 1) / C = -(C⁻¹ * 4 ^ (k + 1)) := by
    rw [neg_div, div_eq_inv_mul]
  rw [he]
  have h2 : (2 : ℝ) ^ (k + 2) * Real.sqrt (2 ^ ((k + 2) * d)) ≤ 4 ^ ((k + 2) * (d + 1)) := by
    have hx1 : (1 : ℝ) ≤ 2 ^ ((k + 2) * d) := one_le_pow₀ (by norm_num)
    have hs : Real.sqrt (2 ^ ((k + 2) * d)) ≤ 2 ^ ((k + 2) * d) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    calc (2 : ℝ) ^ (k + 2) * Real.sqrt (2 ^ ((k + 2) * d))
        ≤ 2 ^ (k + 2) * 2 ^ ((k + 2) * d) := by gcongr
      _ = 2 ^ ((k + 2) * (d + 1)) := by
          rw [← pow_add]
          congr 1
          ring
      _ ≤ 4 ^ ((k + 2) * (d + 1)) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hexp : (k + 2) * (d + 1) + k = (k + 1) * (d + 2) + d := by ring
  have h3 : (4 : ℝ) ^ ((k + 2) * (d + 1)) =
      ((4 : ℝ) ^ (k + 1)) ^ (d + 2) * 4 ^ d * (1 / 4) ^ k := by
    have h4 : (4 : ℝ) ^ ((k + 2) * (d + 1)) * 4 ^ k = ((4 : ℝ) ^ (k + 1)) ^ (d + 2) * 4 ^ d := by
      rw [← pow_add, ← pow_mul, ← pow_add, hexp]
    calc (4 : ℝ) ^ ((k + 2) * (d + 1))
        = (4 : ℝ) ^ ((k + 2) * (d + 1)) * 4 ^ k * (1 / 4) ^ k := by
          rw [mul_assoc, ← mul_pow, mul_one_div_cancel (by norm_num), one_pow, mul_one]
      _ = _ := by rw [h4]
  calc Real.exp (-(C⁻¹ * 4 ^ (k + 1))) * (2 ^ (k + 2) * Real.sqrt (2 ^ ((k + 2) * d)))
      ≤ Real.exp (-(C⁻¹ * 4 ^ (k + 1))) * 4 ^ ((k + 2) * (d + 1)) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = (((4 : ℝ) ^ (k + 1)) ^ (d + 2) * Real.exp (-(C⁻¹ * 4 ^ (k + 1)))) * 4 ^ d *
          (1 / 4) ^ k := by
        rw [h3]
        ring
    _ ≤ ((d + 2).factorial / C⁻¹ ^ (d + 2)) * 4 ^ d * (1 / 4) ^ k := by gcongr
    _ = _ := by rw [inv_pow, div_inv_eq_mul]

/-- `((√t)^d s^{-1-d/2})^{1/2} = t^{d/4} s^{-1/2-d/4}`. -/
theorem sqrt_pow_mul_rpow_eq {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Real.sqrt (Real.sqrt t ^ d * s ^ (-1 - (d : ℝ) / 2)) =
      t ^ ((d : ℝ) / 4) * s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) := by
  rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le, ← Real.rpow_mul hs.le]
  congr 2 <;> ring

theorem abs_fluxPairing_le {g : CoefficientField d Λ → Vec d → Vec d}
    {D : CoefficientField d Λ → Vec d → Vec d → Vec d} {ρ M : ℝ} {a : CoefficientField d Λ}
    (hk : IsCellKernel ρ M (g a) (D a)) (hM : 0 ≤ M) {K : Vec d → ℝ} (hK : Integrable K) :
    |fluxPairing g D K a| ≤ M * ∫ y, |K y| := by
  unfold fluxPairing
  calc |∫ y, (∫ z, dot (g a z) (D a y z)) * K y|
      ≤ ∫ y, |(∫ z, dot (g a z) (D a y z)) * K y| := abs_integral_le_integral_abs
    _ ≤ ∫ y, M * |K y| := integral_mono (hk.integrable_pairing hM hK).abs (hK.abs.const_mul M)
        fun y => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hk.abs_integral_dot_le hM y) (abs_nonneg _)
    _ = M * ∫ y, |K y| := integral_const_mul _ _

/-- `∫∫ g(z)·∇_z P_r(t, y, z) K(y) dz dy = -∫ u_r(t, y) K(y) dy` with `u_r` the solution (9.2) for
the kernel `P_r` ((9.22)). -/
theorem fluxPairing_localized_eq (g : CoefficientField d Λ → Vec d → Vec d)
    (DPr : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d) (t : ℝ) (K : Vec d → ℝ)
    (a : CoefficientField d Λ) :
    fluxPairing g (fun a y z => DPr a t y z) K a = -∫ y, semigroupSolution g DPr a t y * K y := by
  unfold fluxPairing semigroupSolution
  rw [← integral_neg]
  congr 1
  funext y
  ring

end QSH
