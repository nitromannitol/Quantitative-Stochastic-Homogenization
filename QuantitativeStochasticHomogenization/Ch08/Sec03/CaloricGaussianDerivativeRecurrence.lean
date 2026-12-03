import QuantitativeStochasticHomogenization.AppD.HeatKernelDerivatives

/-!
# Recurrence for derivatives of the standard Gaussian

The derivatives of the unnormalized Gaussian satisfy a three-term recurrence.
-/

noncomputable section

namespace QSH

/-- The three-term recurrence for the derivatives of `exp (-x² / 2)`. -/
theorem iteratedDeriv_stdGaussian1_succ_succ (n : ℕ) (x : ℝ) :
    iteratedDeriv (n + 2) stdGaussian1 x =
      -x * iteratedDeriv (n + 1) stdGaussian1 x -
        (n + 1 : ℝ) * iteratedDeriv n stdGaussian1 x := by
  have hd (k : ℕ) (y : ℝ) :
      HasDerivAt (iteratedDeriv k stdGaussian1)
        (iteratedDeriv (k + 1) stdGaussian1 y) y := by
    rw [iteratedDeriv_succ]
    have hc := contDiff_infty.mp contDiff_stdGaussian1 (k + 1)
    exact ((ContDiff.differentiable_iteratedDeriv' k (by
      simpa only [Nat.cast_add, Nat.cast_one] using hc)) y).hasDerivAt
  have hfirst (y : ℝ) : iteratedDeriv 1 stdGaussian1 y = -y * stdGaussian1 y := by
    rw [iteratedDeriv_one]
    unfold stdGaussian1
    rw [deriv_exp (by fun_prop)]
    simp [mul_comm]
  induction n generalizing x with
  | zero =>
    have h := ((hasDerivAt_id x).neg.mul (hd 0 x))
    have hf : iteratedDeriv 1 stdGaussian1 = fun y => -y * stdGaussian1 y := funext hfirst
    simp only [iteratedDeriv_zero] at h
    change HasDerivAt (fun y => -y * stdGaussian1 y) _ x at h
    rw [← hf] at h
    have he := h.deriv
    rw [← iteratedDeriv_succ] at he
    simp only [iteratedDeriv_zero, Nat.cast_zero, zero_add, one_mul,
      Pi.neg_apply, id_eq] at he ⊢
    linarith
  | succ n ih =>
    have hf : iteratedDeriv (n + 2) stdGaussian1 = fun y =>
        -y * iteratedDeriv (n + 1) stdGaussian1 y -
          (n + 1 : ℝ) * iteratedDeriv n stdGaussian1 y := funext ih
    have h := (((hasDerivAt_id x).neg.mul (hd (n + 1) x)).sub
      ((hd n x).const_mul (n + 1 : ℝ)))
    change HasDerivAt (fun y => -y * iteratedDeriv (n + 1) stdGaussian1 y -
      (n + 1 : ℝ) * iteratedDeriv n stdGaussian1 y) _ x at h
    rw [← hf] at h
    have he := h.deriv
    rw [← iteratedDeriv_succ] at he
    simp only [Pi.neg_apply, id_eq] at he
    simp only [Nat.cast_succ] at ⊢
    convert he using 1; ring

end QSH
