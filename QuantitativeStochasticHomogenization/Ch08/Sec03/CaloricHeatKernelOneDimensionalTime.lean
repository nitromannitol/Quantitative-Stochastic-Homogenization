import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricGaussianDerivativeRecurrence

/-!
# Time derivatives of one-dimensional heat kernel derivatives

At positive times, the time derivative of any spatial derivative of the
one-dimensional heat kernel is its second further spatial derivative.
-/

open Filter
open scoped Topology

noncomputable section

namespace QSH

/-- The heat equation for each spatial derivative of the one-dimensional kernel. -/
theorem hasDerivAt_iteratedDeriv_heatKernel1_time {t : ℝ} (ht : 0 < t)
    (n : ℕ) (x : ℝ) :
    HasDerivAt (fun s => iteratedDeriv n (heatKernel1 s) x)
      (iteratedDeriv (n + 2) (heatKernel1 t) x) t := by
  let A : ℝ → ℝ := fun s => (4 * Real.pi * s) ^ (-(1 : ℝ) / 2)
  let b : ℝ → ℝ := fun s => (Real.sqrt (2 * s))⁻¹
  have hc : 0 < 4 * Real.pi * t := by positivity
  have hs : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.mpr (by positivity)
  have hsq : Real.sqrt (2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
  have ha : HasDerivAt A (-A t / (2 * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ => 4 * Real.pi * s) (4 * Real.pi) t := by
      simpa using (hasDerivAt_id' t).const_mul (4 * Real.pi)
    have h := hlin.rpow_const (p := -(1 : ℝ) / 2) (Or.inl hc.ne')
    have hr : (4 * Real.pi * t) ^ (-(1 : ℝ) / 2 - 1) =
        (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * (4 * Real.pi * t)⁻¹ := by
      rw [Real.rpow_sub hc, Real.rpow_one, div_eq_mul_inv]
    refine h.congr_deriv ?_
    rw [hr]
    dsimp [A]
    field_simp
  have hb : HasDerivAt b (-b t / (2 * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul 2
    have hroot := hlin.sqrt (show 2 * t ≠ 0 by positivity)
    have h := hroot.inv hs.ne'
    refine h.congr_deriv ?_
    dsimp [b]
    field_simp [ht.ne', hs.ne']
    nlinarith [hsq]
  have hb2 : b t ^ 2 = (2 * t)⁻¹ := by
    dsimp [b]
    rw [inv_pow, hsq]
  have hpow (k : ℕ) : HasDerivAt (fun s => b s ^ k)
      (-(k : ℝ) * b t ^ k / (2 * t)) t := by
    induction k with
    | zero => simpa using (hasDerivAt_const t (1 : ℝ))
    | succ k ih =>
      have h := ih.mul hb
      convert h using 1
      · funext s
        simp only [Pi.mul_apply, pow_succ]
      · simp only [pow_succ, Nat.cast_succ]
        ring
  have hg : HasDerivAt (iteratedDeriv n stdGaussian1)
      (iteratedDeriv (n + 1) stdGaussian1 (b t * x)) (b t * x) := by
    rw [iteratedDeriv_succ]
    have hc := contDiff_infty.mp contDiff_stdGaussian1 (n + 1)
    exact ((ContDiff.differentiable_iteratedDeriv' n (by
      simpa only [Nat.cast_add, Nat.cast_one] using hc)) _).hasDerivAt
  have h := ha.mul ((hpow n).mul (hg.comp t (hb.mul_const x)))
  have hev : (fun s => iteratedDeriv n (heatKernel1 s) x) =ᶠ[𝓝 t]
      (fun s => A s * (b s ^ n * iteratedDeriv n stdGaussian1 (b s * x))) := by
    filter_upwards [lt_mem_nhds ht] with s hs'
    exact iteratedDeriv_heatKernel1 hs' n x
  refine HasDerivAt.congr_of_eventuallyEq (h.congr_deriv ?_) hev
  rw [iteratedDeriv_heatKernel1 ht, iteratedDeriv_stdGaussian1_succ_succ]
  change -A t / (2 * t) * (b t ^ n * iteratedDeriv n stdGaussian1 (b t * x)) +
      A t * (-(n : ℝ) * b t ^ n / (2 * t) * iteratedDeriv n stdGaussian1 (b t * x) +
        b t ^ n * (iteratedDeriv (n + 1) stdGaussian1 (b t * x) *
          (-b t / (2 * t) * x))) =
    A t * (b t ^ (n + 2) *
      (-(b t * x) * iteratedDeriv (n + 1) stdGaussian1 (b t * x) -
        (n + 1 : ℝ) * iteratedDeriv n stdGaussian1 (b t * x)))
  simp only [div_eq_mul_inv, ← hb2, pow_add, pow_two]
  ring

end QSH
