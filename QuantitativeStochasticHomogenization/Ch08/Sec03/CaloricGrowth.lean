import QuantitativeStochasticHomogenization.Ch08.Sec04.Statements

/-!
# Heat polynomials (8.32)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.3, (8.31)–(8.32), AKM.txt 19642–19720.

The space `Ā_k(Q_∞)` of the book is `caloricPolys A k` (`Ch08/Sec03/CaloricPolynomials.lean`).
For the heat equation (`A = I_d`), (8.32) describes it as the span of the products
`∏ⱼ v_{βⱼ}(t, xⱼ)`, `β₁ + … + β_d ≤ k`, of the one-dimensional heat polynomials
`v_n(t, s) = ∑_{m ≤ n/2} s^{n-2m} tᵐ / ((n-2m)! m!)` (`heatPolynomialProduct`).

Proved here:

* the derivatives of a space-time polynomial are the polynomials of its partial derivatives, so
  the caloric residual of a polynomial is the polynomial `∂ₜP - ∑ᵢⱼ Aᵢⱼ ∂ⱼ∂ᵢP`
  (`parTimeDeriv_evalSpaceTime`, `euclideanCoordSecondDeriv_evalSpaceTime`);
* the first inclusion of (8.32), "not difficult to verify" in the print: every product
  `∏ⱼ v_{βⱼ}(t, xⱼ)` with `β₁ + … + β_d ≤ k` is a heat polynomial of parabolic degree at most `k`
  (`heatPolynomialProduct_mem_caloricPolys`), hence so is their span
  (`heatSpan_subset_caloricPolys`). The one-dimensional identities are `∂ₛ v_{n+1} = v_n` and
  `∂ₜ v_{n+2} = v_n`, so `∂ₜ v_n = ∂ₛ² v_n`;
* the second inclusion of (8.32) by the printed route (`caloricPolys_subset_heatSpan`, and with the
  first `caloricPolys_heatSpan`). The heat-kernel formula with the Gaussian moments
  `∫ y^{2k} e^{-y²/4} dy = √(4π) (2k)!/k!` gives, for the datum `x^β` at time `-T`, the solution
  `β! ∏ⱼ v_{βⱼ}(t + T, xⱼ)` (`integral_pow_mul_exp_neg_sq_div_four`,
  `integral_add_sqrt_mul_pow_mul_exp`, `integral_heatKernel_monomial`, `heatKernel_monomial_eq`).
  A heat polynomial coincides over `[-T, 0]` with the combination of these with the same datum:
  the step the print only asserts is the uniqueness for polynomials with zero datum, here
  `∂ₜᵐ p = Lᵐ p = 0` at `t = -T` (`eq_zero_of_mem_caloricPolys_of_slice`). The shifted products
  `∏ⱼ v_{βⱼ}(t + T, xⱼ)` lie in the span (`heatPolynomialProduct_shift_mem_span`, from
  `v_n(t + T, s) = ∑_b T^b/b! v_{n-2b}(t, s)`), and the exponents of the datum have
  `β₁ + … + β_d ≤ k`, the parabolic degree.;
* the caloric polynomials of degree at most `k` lie in the growth space `A_k(Q_∞)` of
  `Ch08/Sec04/Statements.lean` (`caloricPolys_subset_caloricGrowthSpace`): they solve the equation
  on every cylinder (the input `caloricPolys_weakSolution_statement`, row T3, taken as a
  hypothesis) and `|p| ≤ C r^k` on `Q_r` for `r ≥ 1` (`abs_evalSpaceTime_le`,
  `tendsto_caloricPolys_growth`).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### Derivatives of space-time polynomials -/

section Derivatives

/-- The coordinate functions of `ℝ^d × ℝ`: time for `none`, `xⱼ` for `some j`. -/
private def coordCLM_cg : Option (Fin d) → (Vec d × ℝ →L[ℝ] ℝ)
  | none => ContinuousLinearMap.snd ℝ (Vec d) ℝ
  | some j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (Vec d) ℝ)

private theorem coordCLM_cg_apply (i : Option (Fin d)) (z : Vec d × ℝ) :
    coordCLM_cg i z = i.elim z.2 z.1 := by
  cases i <;> rfl

private theorem evalSpaceTime_C_cg (a : ℝ) :
    evalSpaceTime (MvPolynomial.C a : MvPolynomial (Option (Fin d)) ℝ) = fun _ => a :=
  funext fun z => by simp [evalSpaceTime]

private theorem derivCLM_apply_cg (a : Option (Fin d) → ℝ) (v : Vec d × ℝ) :
    (∑ i, a i • coordCLM_cg i) v = ∑ i, a i * coordCLM_cg i v := by
  simp

/-- The derivative of a space-time polynomial is given by its partial derivatives. -/
private theorem hasFDerivAt_evalSpaceTime_cg (P : MvPolynomial (Option (Fin d)) ℝ)
    (z : Vec d × ℝ) :
    HasFDerivAt (evalSpaceTime P)
      (∑ i, evalSpaceTime (MvPolynomial.pderiv i P) z • coordCLM_cg i) z := by
  classical
  induction P using MvPolynomial.induction_on generalizing z with
  | C a =>
    rw [evalSpaceTime_C_cg]
    simpa [MvPolynomial.pderiv_C, evalSpaceTime] using hasFDerivAt_const a z
  | add P Q hP hQ =>
    have h : evalSpaceTime (P + Q) = fun z => evalSpaceTime P z + evalSpaceTime Q z :=
      funext fun z => by simp [evalSpaceTime]
    rw [h]
    convert (hP z).add (hQ z) using 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [evalSpaceTime, add_smul]
  | mul_X P k hP =>
    have h : evalSpaceTime (P * MvPolynomial.X k) =
        fun z => evalSpaceTime P z * coordCLM_cg k z :=
      funext fun z => by simp [evalSpaceTime, coordCLM_cg_apply]
    have e1 : ∀ i, evalSpaceTime (MvPolynomial.pderiv i (P * MvPolynomial.X k)) z =
        evalSpaceTime (MvPolynomial.pderiv i P) z * coordCLM_cg k z +
          evalSpaceTime P z * (if k = i then 1 else 0) := by
      intro i
      rw [coordCLM_cg_apply]
      simp only [evalSpaceTime, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
        map_add, map_mul, MvPolynomial.eval_X, mul_ite, mul_one, mul_zero]
      split_ifs <;> simp
    have hR : ∀ v, (evalSpaceTime P z • coordCLM_cg k +
        coordCLM_cg k z • ∑ i, evalSpaceTime (MvPolynomial.pderiv i P) z • coordCLM_cg i) v =
        evalSpaceTime P z * coordCLM_cg k v +
          coordCLM_cg k z * ∑ i, evalSpaceTime (MvPolynomial.pderiv i P) z * coordCLM_cg i v := by
      intro v
      simp [mul_add]
    rw [h]
    convert (hP z).mul (coordCLM_cg k).hasFDerivAt using 1
    refine ContinuousLinearMap.ext fun v => ?_
    rw [derivCLM_apply_cg, hR]
    simp_rw [e1, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · simp
    · exact Finset.sum_congr rfl fun i _ => by ring

/-- The time derivative of a space-time polynomial. -/
theorem parTimeDeriv_evalSpaceTime (P : MvPolynomial (Option (Fin d)) ℝ) (z : Vec d × ℝ) :
    PDE.parTimeDeriv (evalSpaceTime P) z = evalSpaceTime (MvPolynomial.pderiv none P) z := by
  unfold PDE.parTimeDeriv
  rw [(hasFDerivAt_evalSpaceTime_cg P z).fderiv]
  simp [Fintype.sum_option, coordCLM_cg]

/-- The spatial derivative `∂ᵢ` of a time slice of a space-time polynomial. -/
theorem euclideanCoordDeriv_evalSpaceTime (P : MvPolynomial (Option (Fin d)) ℝ) (i : Fin d)
    (t : ℝ) :
    PDE.euclideanCoordDeriv i (fun y => evalSpaceTime P (y, t)) =
      fun y => evalSpaceTime (MvPolynomial.pderiv (some i) P) (y, t) := by
  funext y
  unfold PDE.euclideanCoordDeriv
  have h := (hasFDerivAt_evalSpaceTime_cg P (y, t)).comp y
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) y t)
  rw [Function.comp_def] at h
  rw [h.fderiv]
  simp [Fintype.sum_option, coordCLM_cg, PDE.basisVec_apply]

/-- The second spatial derivative `∂ⱼ∂ᵢ` of a time slice of a space-time polynomial. -/
theorem euclideanCoordSecondDeriv_evalSpaceTime (P : MvPolynomial (Option (Fin d)) ℝ)
    (i j : Fin d) (z : Vec d × ℝ) :
    PDE.euclideanCoordSecondDeriv i j (fun y => evalSpaceTime P (y, z.2)) z.1 =
      evalSpaceTime (MvPolynomial.pderiv (some j) (MvPolynomial.pderiv (some i) P)) z := by
  unfold PDE.euclideanCoordSecondDeriv
  rw [euclideanCoordDeriv_evalSpaceTime]
  exact congrFun (euclideanCoordDeriv_evalSpaceTime (MvPolynomial.pderiv (some i) P) j z.2) z.1

/-- The polynomial `∂ₜP - ∑ᵢⱼ Aᵢⱼ ∂ⱼ∂ᵢP`. -/
private def caloricOpPoly_cg (A : Mat d) (P : MvPolynomial (Option (Fin d)) ℝ) :
    MvPolynomial (Option (Fin d)) ℝ :=
  MvPolynomial.pderiv none P - ∑ i, ∑ j, MvPolynomial.C (A i j) *
    MvPolynomial.pderiv (some j) (MvPolynomial.pderiv (some i) P)

private theorem caloricResidual_evalSpaceTime_cg (A : Mat d)
    (P : MvPolynomial (Option (Fin d)) ℝ) (z : Vec d × ℝ) :
    caloricResidual A (evalSpaceTime P) z = evalSpaceTime (caloricOpPoly_cg A P) z := by
  unfold caloricResidual
  simp_rw [parTimeDeriv_evalSpaceTime, euclideanCoordSecondDeriv_evalSpaceTime]
  simp [caloricOpPoly_cg, evalSpaceTime]

/-- A polynomial whose space-time function vanishes is zero. -/
private theorem eq_zero_of_evalSpaceTime_cg {P : MvPolynomial (Option (Fin d)) ℝ}
    (h : ∀ z, evalSpaceTime P z = 0) : P = 0 := by
  refine MvPolynomial.funext fun x => ?_
  have hx : x = fun i : Option (Fin d) => i.elim (x none) (fun j => x (some j)) := by
    funext i
    cases i <;> rfl
  rw [map_zero, hx]
  exact h ((fun j => x (some j)), x none)

/-- The membership in `Ā_k` of a polynomial function, through the polynomial operator. -/
private theorem evalSpaceTime_mem_caloricPolys_cg {A : Mat d} {k : ℕ}
    {P : MvPolynomial (Option (Fin d)) ℝ} (hP : parabolicDegree P ≤ k)
    (hc : caloricOpPoly_cg A P = 0) : evalSpaceTime P ∈ caloricPolys A k :=
  ⟨⟨P, hP, fun _ => rfl⟩, fun z => by
    rw [caloricResidual_evalSpaceTime_cg, hc]
    simp [evalSpaceTime]⟩

private theorem caloricOpPoly_eq_zero_cg {A : Mat d} {k : ℕ}
    {P : MvPolynomial (Option (Fin d)) ℝ} (hp : evalSpaceTime P ∈ caloricPolys A k) :
    caloricOpPoly_cg A P = 0 :=
  eq_zero_of_evalSpaceTime_cg fun z => by
    rw [← caloricResidual_evalSpaceTime_cg]
    exact hp.2 z

end Derivatives

/-! ### The one-dimensional heat polynomials as polynomials -/

section HeatPolynomials

/-- The coefficient of `s^{n-2m} tᵐ` in `v_n`, zero for `2m > n`. -/
private def heatCoeff_cg (n m : ℕ) : ℝ :=
  if 2 * m ≤ n then 1 / (((n - 2 * m).factorial : ℝ) * (m.factorial : ℝ)) else 0

/-- `v_n(t, s)` as a polynomial, `s = X a`, `t = X b`. -/
private def heatPolyMv_cg {σ : Type*} (a b : σ) (n : ℕ) : MvPolynomial σ ℝ :=
  ∑ m ∈ Finset.range (n + 1), MvPolynomial.C (heatCoeff_cg n m) * MvPolynomial.X a ^ (n - 2 * m) *
    MvPolynomial.X b ^ m

private theorem heatCoeff_cg_eq_zero {n m : ℕ} (h : n < 2 * m) : heatCoeff_cg n m = 0 := by
  rw [heatCoeff_cg, ite_eq_right (show ¬ 2 * m ≤ n by omega)]

private theorem pderiv_term_space_cg {σ : Type*} {a b : σ} (hab : a ≠ b) (c : ℝ) (e m : ℕ) :
    MvPolynomial.pderiv a (MvPolynomial.C c * MvPolynomial.X a ^ e * MvPolynomial.X b ^ m) =
      MvPolynomial.C (c * e) * MvPolynomial.X a ^ (e - 1) * MvPolynomial.X b ^ m := by
  simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (Ne.symm hab), MvPolynomial.pderiv_C,
    map_mul, map_natCast]
  ring

private theorem pderiv_term_time_cg {σ : Type*} {a b : σ} (hab : a ≠ b) (c : ℝ) (e m : ℕ) :
    MvPolynomial.pderiv b (MvPolynomial.C c * MvPolynomial.X a ^ e * MvPolynomial.X b ^ m) =
      MvPolynomial.C (c * m) * MvPolynomial.X a ^ e * MvPolynomial.X b ^ (m - 1) := by
  simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne hab, MvPolynomial.pderiv_C,
    map_mul, map_natCast]
  ring

private theorem pderiv_term_other_cg {σ : Type*} {a b c : σ} (hca : a ≠ c) (hcb : b ≠ c)
    (r : ℝ) (e m : ℕ) :
    MvPolynomial.pderiv c (MvPolynomial.C r * MvPolynomial.X a ^ e * MvPolynomial.X b ^ m) = 0 := by
  simp [MvPolynomial.pderiv_X_of_ne hca, MvPolynomial.pderiv_X_of_ne hcb]

/-- `∂ₛ v_{n+1} = v_n`. -/
private theorem pderiv_heatPolyMv_space_cg {σ : Type*} {a b : σ} (hab : a ≠ b) (n : ℕ) :
    MvPolynomial.pderiv a (heatPolyMv_cg a b (n + 1)) = heatPolyMv_cg a b n := by
  unfold heatPolyMv_cg
  rw [map_sum, Finset.sum_range_succ]
  rw [pderiv_term_space_cg hab, heatCoeff_cg_eq_zero (n := n + 1) (m := n + 1) (by omega), zero_mul,
    map_zero, zero_mul, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [pderiv_term_space_cg hab]
  by_cases h2 : 2 * m ≤ n
  · have he : n + 1 - 2 * m - 1 = n - 2 * m := by omega
    have hc : heatCoeff_cg (n + 1) m * ((n + 1 - 2 * m : ℕ) : ℝ) = heatCoeff_cg n m := by
      rw [heatCoeff_cg, heatCoeff_cg, ite_eq_left (show 2 * m ≤ n + 1 by omega), ite_eq_left h2,
        show n + 1 - 2 * m = (n - 2 * m) + 1 by omega, Nat.factorial_succ]
      push_cast
      field_simp
    rw [he, hc]
  · have hc : heatCoeff_cg (n + 1) m * ((n + 1 - 2 * m : ℕ) : ℝ) = 0 := by
      by_cases h3 : 2 * m ≤ n + 1
      · rw [show n + 1 - 2 * m = 0 by omega]
        simp
      · rw [heatCoeff_cg_eq_zero (n := n + 1) (m := m) (by omega), zero_mul]
    rw [hc, heatCoeff_cg_eq_zero (n := n) (m := m) (by omega)]
    simp

/-- `∂ₜ v_{n+2} = v_n`. -/
private theorem pderiv_heatPolyMv_time_cg {σ : Type*} {a b : σ} (hab : a ≠ b) (n : ℕ) :
    MvPolynomial.pderiv b (heatPolyMv_cg a b (n + 2)) = heatPolyMv_cg a b n := by
  unfold heatPolyMv_cg
  rw [map_sum, Finset.sum_range_succ', pderiv_term_time_cg hab]
  simp only [Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero]
  rw [Finset.sum_range_succ, pderiv_term_time_cg hab,
    heatCoeff_cg_eq_zero (n := n + 2) (m := n + 1 + 1) (by omega), zero_mul, map_zero, zero_mul,
    zero_mul, add_zero]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [pderiv_term_time_cg hab, show m + 1 - 1 = m by omega,
    show n + 2 - 2 * (m + 1) = n - 2 * m by omega]
  by_cases h2 : 2 * m ≤ n
  · have hc : heatCoeff_cg (n + 2) (m + 1) * ((m + 1 : ℕ) : ℝ) = heatCoeff_cg n m := by
      rw [heatCoeff_cg, heatCoeff_cg, ite_eq_left (show 2 * (m + 1) ≤ n + 2 by omega),
        ite_eq_left h2,
        show n + 2 - 2 * (m + 1) = n - 2 * m by omega, Nat.factorial_succ]
      push_cast
      field_simp
    rw [hc]
  · rw [heatCoeff_cg_eq_zero (n := n + 2) (m := m + 1) (by omega),
      heatCoeff_cg_eq_zero (n := n) (m := m) (by omega), zero_mul]

private theorem pderiv_heatPolyMv_time_zero_cg {σ : Type*} (a b : σ) :
    MvPolynomial.pderiv b (heatPolyMv_cg a b 0) = 0 := by
  simp [heatPolyMv_cg]

private theorem pderiv_heatPolyMv_time_one_cg {σ : Type*} {a b : σ} (hab : a ≠ b) :
    MvPolynomial.pderiv b (heatPolyMv_cg a b 1) = 0 := by
  simp [heatPolyMv_cg, Finset.sum_range_succ, MvPolynomial.pderiv_X_of_ne hab,
    heatCoeff_cg_eq_zero (n := 1) (m := 1) (by norm_num)]

/-- `∂ₜ v_n = ∂ₛ² v_n`. -/
private theorem heatPolyMv_caloric_cg {σ : Type*} {a b : σ} (hab : a ≠ b) (n : ℕ) :
    MvPolynomial.pderiv b (heatPolyMv_cg a b n) =
      MvPolynomial.pderiv a (MvPolynomial.pderiv a (heatPolyMv_cg a b n)) := by
  match n with
  | 0 =>
    rw [pderiv_heatPolyMv_time_zero_cg a b]
    simp [heatPolyMv_cg]
  | 1 =>
    rw [pderiv_heatPolyMv_time_one_cg hab, pderiv_heatPolyMv_space_cg hab]
    simp [heatPolyMv_cg]
  | n + 2 =>
    rw [pderiv_heatPolyMv_time_cg hab, pderiv_heatPolyMv_space_cg hab,
      pderiv_heatPolyMv_space_cg hab]

private theorem pderiv_heatPolyMv_other_cg {σ : Type*} {a b c : σ} (hca : a ≠ c) (hcb : b ≠ c)
    (n : ℕ) : MvPolynomial.pderiv c (heatPolyMv_cg a b n) = 0 := by
  unfold heatPolyMv_cg
  rw [map_sum]
  exact Finset.sum_eq_zero fun m _ => pderiv_term_other_cg hca hcb _ _ _

private theorem heatPolynomialOneDim_eq_padded_cg (n : ℕ) (t s : ℝ) :
    heatPolynomialOneDim n t s =
      ∑ m ∈ Finset.range (n + 1), heatCoeff_cg n m * s ^ (n - 2 * m) * t ^ m := by
  unfold heatPolynomialOneDim
  refine (Finset.sum_congr rfl fun m hm => ?_).trans
    (Finset.sum_subset (fun m hm => ?_) (fun m _ hm => ?_))
  · rw [Finset.mem_range] at hm
    rw [heatCoeff_cg, ite_eq_left (show 2 * m ≤ n by omega)]
    ring
  · rw [Finset.mem_range] at hm ⊢
    omega
  · rw [Finset.mem_range] at hm
    rw [heatCoeff_cg_eq_zero (n := n) (m := m) (by omega)]
    ring

private theorem eval_heatPolyMv_cg {σ : Type*} (a b : σ) (n : ℕ) (x : σ → ℝ) :
    MvPolynomial.eval x (heatPolyMv_cg a b n) = heatPolynomialOneDim n (x b) (x a) := by
  unfold heatPolyMv_cg
  simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [heatPolynomialOneDim_eq_padded_cg]

/-- The product `∏ⱼ v_{βⱼ}(t, xⱼ)` as a space-time polynomial. -/
private def heatProductPoly_cg (β : Fin d → ℕ) : MvPolynomial (Option (Fin d)) ℝ :=
  ∏ j, heatPolyMv_cg (some j) none (β j)

private theorem evalSpaceTime_heatProductPoly_cg (β : Fin d → ℕ) :
    evalSpaceTime (heatProductPoly_cg β) = heatPolynomialProduct β := by
  funext z
  simp only [evalSpaceTime, heatProductPoly_cg, heatPolynomialProduct, map_prod,
    eval_heatPolyMv_cg]
  rfl

private theorem pderiv_prod_cg {ι σ : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) (i : σ) :
    MvPolynomial.pderiv i (∏ j ∈ s, f j) =
      ∑ j ∈ s, (∏ l ∈ s.erase j, f l) * MvPolynomial.pderiv i (f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    refine congrArg₂ (· + ·) (mul_comm _ _) (Finset.sum_congr rfl fun j hj => ?_)
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem hj ha).symm,
      Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

/-- The product of the factors other than `v_{βᵢ}(t, xᵢ)` does not depend on `xᵢ`. -/
private theorem pderiv_prod_erase_cg (β : Fin d → ℕ) (i : Fin d) :
    MvPolynomial.pderiv (some i)
      (∏ l ∈ Finset.univ.erase i, heatPolyMv_cg (some l) none (β l)) = 0 := by
  rw [pderiv_prod_cg]
  refine Finset.sum_eq_zero fun j hj => ?_
  have h0 : MvPolynomial.pderiv (some i) (heatPolyMv_cg (some j) none (β j)) = 0 :=
    pderiv_heatPolyMv_other_cg (by simpa using Finset.ne_of_mem_erase hj) (by simp) (β j)
  rw [h0, mul_zero]

/-- The spatial derivatives `∂ᵢ∂ᵢ` of the product only fall on the factor `v_{βᵢ}(t, xᵢ)`. -/
private theorem pderiv_pderiv_heatProductPoly_cg (β : Fin d → ℕ) (i : Fin d) :
    MvPolynomial.pderiv (some i) (MvPolynomial.pderiv (some i) (heatProductPoly_cg β)) =
      MvPolynomial.pderiv (some i) (MvPolynomial.pderiv (some i)
          (heatPolyMv_cg (some i) none (β i))) *
        ∏ l ∈ Finset.univ.erase i, heatPolyMv_cg (some l) none (β l) := by
  unfold heatProductPoly_cg
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), MvPolynomial.pderiv_mul,
    pderiv_prod_erase_cg, mul_zero, add_zero, MvPolynomial.pderiv_mul, pderiv_prod_erase_cg,
    mul_zero, add_zero]

/-- The product `∏ⱼ v_{βⱼ}(t, xⱼ)` solves the heat equation. -/
private theorem caloricOpPoly_heatProductPoly_cg (β : Fin d → ℕ) :
    caloricOpPoly_cg (1 : Mat d) (heatProductPoly_cg β) = 0 := by
  unfold caloricOpPoly_cg
  have hsum : ∀ i : Fin d, ∑ j, MvPolynomial.C ((1 : Mat d) i j) *
      MvPolynomial.pderiv (some j) (MvPolynomial.pderiv (some i) (heatProductPoly_cg β)) =
      MvPolynomial.pderiv (some i) (MvPolynomial.pderiv (some i) (heatProductPoly_cg β)) := by
    intro i
    simp [Matrix.one_apply, apply_ite MvPolynomial.C]
  simp_rw [hsum, pderiv_pderiv_heatProductPoly_cg]
  rw [show heatProductPoly_cg β = ∏ j, heatPolyMv_cg (some j) none (β j) from rfl, pderiv_prod_cg,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [heatPolyMv_caloric_cg (a := some i) (b := none) (by simp)]
  ring

/-- The product `∏ⱼ v_{βⱼ}(t, xⱼ)` has parabolic degree at most `β₁ + … + β_d`. -/
private theorem parabolicDegree_heatProductPoly_le_cg (β : Fin d → ℕ) :
    parabolicDegree (heatProductPoly_cg β) ≤ ∑ j, β j := by
  unfold parabolicDegree heatProductPoly_cg
  rw [map_prod]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  unfold heatPolyMv_cg
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
  by_cases h2 : 2 * m ≤ β j
  · simp only [map_mul, map_pow, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right]
    rw [show parabolicSubstitution d (some j) = MvPolynomial.X (some j) from rfl,
      show parabolicSubstitution d none = MvPolynomial.X none ^ 2 from rfl, ← pow_mul]
    have h1 := MvPolynomial.totalDegree_mul
      (MvPolynomial.C (heatCoeff_cg (β j) m) * MvPolynomial.X (some j) ^ (β j - 2 * m))
      (MvPolynomial.X (none : Option (Fin d)) ^ (2 * m))
    have h2 := MvPolynomial.totalDegree_mul (MvPolynomial.C (heatCoeff_cg (β j) m))
      (MvPolynomial.X (some j : Option (Fin d)) ^ (β j - 2 * m))
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow] at h2
    rw [MvPolynomial.totalDegree_X_pow] at h1
    omega
  · rw [heatCoeff_cg_eq_zero (n := β j) (m := m) (by omega)]
    simp

end HeatPolynomials

/-! ### The first inclusion of (8.32) -/

/-- **(8.32), first inclusion, for one product**: `∏ⱼ v_{βⱼ}(t, xⱼ)` with `β₁ + … + β_d ≤ k` is a
heat polynomial of parabolic degree at most `k`. -/
theorem heatPolynomialProduct_mem_caloricPolys {k : ℕ} (β : Fin d → ℕ) (hβ : ∑ j, β j ≤ k) :
    heatPolynomialProduct β ∈ caloricPolys (1 : Mat d) k := by
  rw [← evalSpaceTime_heatProductPoly_cg]
  exact evalSpaceTime_mem_caloricPolys_cg ((parabolicDegree_heatProductPoly_le_cg β).trans hβ)
    (caloricOpPoly_heatProductPoly_cg β)

/-- **(8.32), first inclusion** (AKM.txt 19700–19701: "It is not difficult to verify that the set
on the right-hand side of (8.32) is a subset of the set on the left-hand side."). -/
theorem heatSpan_subset_caloricPolys (d k : ℕ) :
    ((Submodule.span ℝ {f : Vec d × ℝ → ℝ | ∃ β : Fin d → ℕ, ∑ j, β j ≤ k ∧
      f = heatPolynomialProduct β}) : Set (Vec d × ℝ → ℝ)) ⊆ caloricPolys (1 : Mat d) k := by
  intro f hf
  rw [SetLike.mem_coe] at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨β, hβ, rfl⟩ := hf
    exact heatPolynomialProduct_mem_caloricPolys β hβ
  | zero => exact zero_mem_caloricPolys _ _
  | add f g _ _ hf hg => exact add_mem_caloricPolys hf hg
  | smul c f _ hf => exact const_mul_mem_caloricPolys hf c

/-! ### Uniqueness for caloric polynomials -/

section Uniqueness

private theorem optionEquivLeft_pderiv_none_cg (Q : MvPolynomial (Option (Fin d)) ℝ) :
    MvPolynomial.optionEquivLeft ℝ (Fin d) (MvPolynomial.pderiv none Q) =
      Polynomial.derivative (MvPolynomial.optionEquivLeft ℝ (Fin d) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k hP =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hP, map_mul,
      Polynomial.derivative_mul]
    congr 1
    cases k with
    | none => simp
    | some j => simp

private theorem coeff_optionEquivLeft_pderiv_some_cg (Q : MvPolynomial (Option (Fin d)) ℝ)
    (i : Fin d) (n : ℕ) :
    (MvPolynomial.optionEquivLeft ℝ (Fin d) (MvPolynomial.pderiv (some i) Q)).coeff n =
      MvPolynomial.pderiv i ((MvPolynomial.optionEquivLeft ℝ (Fin d) Q).coeff n) := by
  induction Q using MvPolynomial.induction_on generalizing n with
  | C a =>
    rw [MvPolynomial.pderiv_C, map_zero, Polynomial.coeff_zero, MvPolynomial.optionEquivLeft_C,
      Polynomial.coeff_C]
    split_ifs <;> simp
  | add P Q hP hQ => simp only [map_add, Polynomial.coeff_add, hP, hQ]
  | mul_X P k hP =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, Polynomial.coeff_add]
    cases k with
    | none =>
      simp only [MvPolynomial.pderiv_X_of_ne (show (none : Option (Fin d)) ≠ some i by simp),
        map_zero, mul_zero, Polynomial.coeff_zero, add_zero, MvPolynomial.optionEquivLeft_X_none]
      cases n with
      | zero => simp
      | succ n => rw [Polynomial.coeff_mul_X, Polynomial.coeff_mul_X, hP]
    | some j =>
      simp only [MvPolynomial.optionEquivLeft_X_some, Polynomial.coeff_mul_C, hP,
        MvPolynomial.pderiv_mul]
      by_cases h : j = i
      · subst h
        simp
      · rw [MvPolynomial.pderiv_X_of_ne (show (some j : Option (Fin d)) ≠ some i by simpa using h),
          MvPolynomial.pderiv_X_of_ne h]
        simp

private theorem eval_coeff_zero_optionEquivLeft_cg (Q : MvPolynomial (Option (Fin d)) ℝ)
    (x : Vec d) :
    MvPolynomial.eval x ((MvPolynomial.optionEquivLeft ℝ (Fin d) Q).coeff 0) =
      evalSpaceTime Q (x, 0) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [evalSpaceTime]
  | add P Q hP hQ =>
    rw [map_add, Polynomial.coeff_add, map_add, hP, hQ]
    simp [evalSpaceTime]
  | mul_X P k hP =>
    cases k with
    | none => simp [evalSpaceTime]
    | some j =>
      rw [map_mul, MvPolynomial.optionEquivLeft_X_some, Polynomial.coeff_mul_C, map_mul, hP]
      simp [evalSpaceTime]

/-- A polynomial solution with zero datum at time `0` vanishes: with `F_n` the coefficient of
`tⁿ`, `(n+1) F_{n+1} = ∑ᵢⱼ Aᵢⱼ ∂ⱼ∂ᵢ F_n` and `F_0 = 0`. -/
private theorem eq_zero_of_caloricOpPoly_cg {A : Mat d} {Q : MvPolynomial (Option (Fin d)) ℝ}
    (hQ : caloricOpPoly_cg A Q = 0) (h0 : ∀ x, evalSpaceTime Q (x, 0) = 0) : Q = 0 := by
  set F := MvPolynomial.optionEquivLeft ℝ (Fin d) Q with hF
  have hrec : ∀ n : ℕ, F.coeff (n + 1) * ((n : MvPolynomial (Fin d) ℝ) + 1) =
      ∑ i, ∑ j, MvPolynomial.C (A i j) *
        MvPolynomial.pderiv j (MvPolynomial.pderiv i (F.coeff n)) := by
    intro n
    have h := congrArg (fun P => (MvPolynomial.optionEquivLeft ℝ (Fin d) P).coeff n) hQ
    simp only [caloricOpPoly_cg, map_sub, map_sum, map_mul, MvPolynomial.optionEquivLeft_C,
      Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      optionEquivLeft_pderiv_none_cg, Polynomial.coeff_derivative,
      coeff_optionEquivLeft_pderiv_some_cg, map_zero, Polynomial.coeff_zero] at h
    exact sub_eq_zero.mp h
  have hzero : F.coeff 0 = 0 := MvPolynomial.funext fun x => by
    rw [hF, eval_coeff_zero_optionEquivLeft_cg, h0, map_zero]
  have hall : ∀ n, F.coeff n = 0 := by
    intro n
    induction n with
    | zero => exact hzero
    | succ n ih =>
      have h := hrec n
      rw [ih] at h
      simp only [map_zero, mul_zero, Finset.sum_const_zero] at h
      exact (mul_eq_zero.mp h).resolve_right (Nat.cast_add_one_ne_zero n)
  have hF0 : F = 0 := Polynomial.ext fun n => by rw [hall n, Polynomial.coeff_zero]
  exact (MvPolynomial.optionEquivLeft ℝ (Fin d)).injective (by rw [← hF, hF0, map_zero])

/-- The translation `t ↦ t + s` of the time variable. -/
private def timeShift_cg (s : ℝ) : Option (Fin d) → MvPolynomial (Option (Fin d)) ℝ
  | none => MvPolynomial.X none + MvPolynomial.C s
  | some j => MvPolynomial.X (some j)

private theorem evalSpaceTime_bind₁_timeShift_cg (s : ℝ) (P : MvPolynomial (Option (Fin d)) ℝ)
    (z : Vec d × ℝ) :
    evalSpaceTime (MvPolynomial.bind₁ (timeShift_cg s) P) z = evalSpaceTime P (z.1, z.2 + s) := by
  show MvPolynomial.eval₂Hom (RingHom.id ℝ) _ (MvPolynomial.bind₁ (timeShift_cg s) P) =
    MvPolynomial.eval₂Hom (RingHom.id ℝ) _ P
  rw [MvPolynomial.eval₂Hom_bind₁]
  congr 2
  funext i
  cases i <;> simp [timeShift_cg]

/-- The caloric residual commutes with the translations in time. -/
private theorem caloricResidual_shift_cg (A : Mat d) (p : Vec d × ℝ → ℝ) (s : ℝ)
    (z : Vec d × ℝ) :
    caloricResidual A (fun z => p (z.1, z.2 + s)) z = caloricResidual A p (z.1, z.2 + s) := by
  have h : (fun z : Vec d × ℝ => p (z.1, z.2 + s)) = fun z => p (z + ((0 : Vec d), s)) := by
    funext z
    congr 1
    ext <;> simp
  have ht : fderiv ℝ (fun z : Vec d × ℝ => p (z.1, z.2 + s)) z = fderiv ℝ p (z.1, z.2 + s) := by
    rw [h, fderiv_comp_add_right]
    congr 1
    ext <;> simp
  unfold caloricResidual PDE.parTimeDeriv
  rw [ht]

private theorem caloricOpPoly_bind₁_timeShift_cg {A : Mat d}
    {P : MvPolynomial (Option (Fin d)) ℝ} (hP : caloricOpPoly_cg A P = 0) (s : ℝ) :
    caloricOpPoly_cg A (MvPolynomial.bind₁ (timeShift_cg s) P) = 0 := by
  refine eq_zero_of_evalSpaceTime_cg fun z => ?_
  rw [← caloricResidual_evalSpaceTime_cg]
  have hf : evalSpaceTime (MvPolynomial.bind₁ (timeShift_cg s) P) =
      fun z => evalSpaceTime P (z.1, z.2 + s) :=
    funext fun z => evalSpaceTime_bind₁_timeShift_cg s P z
  rw [hf, caloricResidual_shift_cg, caloricResidual_evalSpaceTime_cg, hP]
  simp [evalSpaceTime]

/-- **Uniqueness for caloric polynomials** (the filled gap of the proof of (8.32)): an
`A`-caloric polynomial which vanishes at one time `s` vanishes everywhere. For a polynomial `p`,
`∂ₜᵐ p = (∑ᵢⱼ Aᵢⱼ ∂ᵢⱼ)ᵐ p = 0` at `t = s` for every `m`, and `p` is a polynomial in `t`. -/
theorem eq_zero_of_mem_caloricPolys_of_slice {A : Mat d} {k : ℕ} {p : Vec d × ℝ → ℝ}
    (hp : p ∈ caloricPolys A k) {s : ℝ} (h0 : ∀ x, p (x, s) = 0) (z : Vec d × ℝ) : p z = 0 := by
  obtain ⟨P, -, hPe⟩ := hp.1
  have hpe : p = evalSpaceTime P := funext hPe
  subst hpe
  have hc : caloricOpPoly_cg A P = 0 := caloricOpPoly_eq_zero_cg hp
  have hQ : MvPolynomial.bind₁ (timeShift_cg s) P = 0 :=
    eq_zero_of_caloricOpPoly_cg (caloricOpPoly_bind₁_timeShift_cg hc s) fun x => by
      rw [evalSpaceTime_bind₁_timeShift_cg, zero_add]
      exact h0 x
  have h := evalSpaceTime_bind₁_timeShift_cg s P (z.1, z.2 - s)
  simp only [hQ, sub_add_cancel] at h
  rw [show evalSpaceTime P z = evalSpaceTime P (z.1, z.2) from rfl, ← h]
  simp [evalSpaceTime]

end Uniqueness

/-! ### The heat-kernel formula: Gaussian moments -/

section HeatKernel

private theorem gamma_nat_add_half_cg (k : ℕ) :
    Real.Gamma (k + 1 / 2) = (2 * k).factorial * √Real.pi / (4 ^ k * k.factorial) := by
  induction k with
  | zero => simpa using Real.Gamma_one_half_eq
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℝ) + 1 / 2 = (k + 1 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one (show (k : ℝ) + 1 / 2 ≠ 0 by positivity), ih,
      show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

private theorem integrable_pow_mul_exp_cg (n : ℕ) :
    Integrable fun y : ℝ => y ^ n * Real.exp (-(y ^ 2) / 4) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num) (s := n)
    (by have := n.cast_nonneg (α := ℝ); linarith)
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only [Real.rpow_natCast]
  rw [show -(1 / 4 : ℝ) * y ^ 2 = -(y ^ 2) / 4 by ring]

/-- **Gaussian moments** (AKM.txt 19714–19716): `∫ y^{2k} exp(-y²/4) dy = √(4π) (2k)!/k!`. -/
theorem integral_pow_mul_exp_neg_sq_div_four (k : ℕ) :
    ∫ y : ℝ, y ^ (2 * k) * Real.exp (-(y ^ 2) / 4) =
      √(4 * Real.pi) * (2 * k).factorial / k.factorial := by
  have h1 : ∫ y : ℝ, y ^ (2 * k) * Real.exp (-(y ^ 2) / 4) =
      2 * ∫ x in Ioi (0 : ℝ), x ^ (2 * k) * Real.exp (-(x ^ 2) / 4) := by
    rw [← integral_comp_abs (f := fun x : ℝ => x ^ (2 * k) * Real.exp (-(x ^ 2) / 4))]
    congr 1
    funext y
    simp only [pow_mul, sq_abs]
  rw [h1]
  have h2 : ∫ x in Ioi (0 : ℝ), x ^ (2 * k) * Real.exp (-(x ^ 2) / 4) =
      ∫ x in Ioi (0 : ℝ), x ^ ((2 * k : ℕ) : ℝ) * Real.exp (-(1 / 4) * x ^ (2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x _ => by
      rw [Real.rpow_natCast, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        show -(1 / 4 : ℝ) * x ^ 2 = -(x ^ 2) / 4 by ring]
  rw [h2, integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((2 * k : ℕ) : ℝ)) (b := 1 / 4)
      (by norm_num) (by have : (0 : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
      (by norm_num),
    show (((2 * k : ℕ) : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 by push_cast; ring,
    gamma_nat_add_half_cg]
  have hs4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h4 : (1 / 4 : ℝ) ^ (-(((2 * k : ℕ) : ℝ) + 1) / 2) = 4 ^ k * 2 := by
    rw [one_div, Real.inv_rpow (show (0 : ℝ) ≤ 4 by norm_num),
      ← Real.rpow_neg (show (0 : ℝ) ≤ 4 by norm_num),
      show -(-(((2 * k : ℕ) : ℝ) + 1) / 2) = (k : ℝ) + 1 / 2 by push_cast; ring,
      Real.rpow_add (show (0 : ℝ) < 4 by norm_num), Real.rpow_natCast, ← Real.sqrt_eq_rpow, hs4]
  have h5 : √(4 * Real.pi) = 2 * √Real.pi := by
    rw [Real.sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num), hs4]
  rw [h4, h5]
  field_simp

/-- The odd Gaussian moments vanish (the "symmetry" of AKM.txt 19702). -/
theorem integral_pow_odd_mul_exp_neg_sq_div_four (k : ℕ) :
    ∫ y : ℝ, y ^ (2 * k + 1) * Real.exp (-(y ^ 2) / 4) = 0 := by
  have h := integral_neg_eq_self (fun y : ℝ => y ^ (2 * k + 1) * Real.exp (-(y ^ 2) / 4)) volume
  simp only [neg_sq, (show Odd (2 * k + 1) from ⟨k, rfl⟩).neg_pow, neg_mul, integral_neg] at h
  linarith

/-- **The heat-kernel formula in one variable** (AKM.txt 19703–19713):
`∫ (s + √t y)ⁿ exp(-y²/4) dy = √(4π) n! v_n(t, s)` for `t ≥ 0`, by the binomial formula and the
Gaussian moments. -/
theorem integral_add_sqrt_mul_pow_mul_exp (n : ℕ) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ y : ℝ, (s + √t * y) ^ n * Real.exp (-(y ^ 2) / 4) =
      √(4 * Real.pi) * n.factorial * heatPolynomialOneDim n t s := by
  have hexp : ∀ y : ℝ, (s + √t * y) ^ n * Real.exp (-(y ^ 2) / 4) =
      ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * s ^ (n - i) * √t ^ i) *
        (y ^ i * Real.exp (-(y ^ 2) / 4)) := by
    intro y
    rw [add_comm, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [hexp]
  rw [integral_finsetSum]
  swap
  · intro i _
    exact (integrable_pow_mul_exp_cg i).const_mul _
  simp_rw [integral_const_mul]
  have himg : (Finset.range (n / 2 + 1)).image (fun m => 2 * m) ⊆ Finset.range (n + 1) := by
    intro i hi
    simp only [Finset.mem_image, Finset.mem_range] at hi ⊢
    omega
  have hinj : ∀ a ∈ Finset.range (n / 2 + 1), ∀ b ∈ Finset.range (n / 2 + 1),
      2 * a = 2 * b → a = b := fun a _ b _ h => by omega
  refine (Finset.sum_subset himg (fun i hi hni => ?_)).symm.trans ?_
  swap
  · rw [Finset.sum_image hinj]
    unfold heatPolynomialOneDim
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    have hm2 : 2 * m ≤ n := by omega
    rw [integral_pow_mul_exp_neg_sq_div_four, pow_mul, Real.sq_sqrt ht]
    have hC : ((n.choose (2 * m) : ℕ) : ℝ) * ((2 * m).factorial : ℝ) * ((n - 2 * m).factorial : ℝ) =
        n.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm2
    field_simp
    rw [← hC]
    ring
  · simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and] at hi hni
    have hodd : i = 2 * (i / 2) + 1 := by
      have := hni (i / 2) (by omega)
      omega
    rw [hodd, integral_pow_odd_mul_exp_neg_sq_div_four, mul_zero]

/-- **The heat-kernel formula** (AKM.txt 19703–19713): for `t ≥ 0`,
`∫ ∏ⱼ (xⱼ + √t yⱼ)^{βⱼ} exp(-|y|²/4) dy = (4π)^{d/2} β! ∏ⱼ v_{βⱼ}(t, xⱼ)`. -/
theorem integral_heatKernel_monomial (β : Fin d → ℕ) (x : Vec d) {t : ℝ} (ht : 0 ≤ t) :
    ∫ y : Vec d, (∏ j, (x j + √t * y j) ^ β j) * Real.exp (-(∑ j, y j ^ 2) / 4) =
      √(4 * Real.pi) ^ d * (∏ j, ((β j).factorial : ℝ)) * heatPolynomialProduct β (x, t) := by
  have h : ∀ y : Vec d, (∏ j, (x j + √t * y j) ^ β j) * Real.exp (-(∑ j, y j ^ 2) / 4) =
      ∏ j, ((x j + √t * y j) ^ β j * Real.exp (-(y j ^ 2) / 4)) := by
    intro y
    have hs : ∑ j, -(y j ^ 2) / 4 = -(∑ j, y j ^ 2) / 4 := by
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, hs]
  simp_rw [h]
  have hfub : ∫ y : Vec d, ∏ j, ((x j + √t * y j) ^ β j * Real.exp (-(y j ^ 2) / 4)) =
      ∏ j, ∫ u : ℝ, (x j + √t * u) ^ β j * Real.exp (-(u ^ 2) / 4) :=
    integral_fintype_prod_eq_prod (fun j u => (x j + √t * u) ^ β j * Real.exp (-(u ^ 2) / 4))
  rw [hfub]
  simp_rw [integral_add_sqrt_mul_pow_mul_exp _ _ ht]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rfl

/-- **The heat kernel applied to a monomial** (AKM.txt 19703–19706): for `t > 0`, the change of
variables `y ↦ x + √t y` gives
`t^{-d/2} ∫ y^β exp(-|x - y|²/(4t)) dy = ∫ (x + √t y)^β exp(-|y|²/4) dy`. -/
theorem heatKernel_monomial_eq (β : Fin d → ℕ) (x : Vec d) {t : ℝ} (ht : 0 < t) :
    (√t ^ d)⁻¹ * ∫ y : Vec d, (∏ j, y j ^ β j) * Real.exp (-(∑ j, (x j - y j) ^ 2) / (4 * t)) =
      ∫ y : Vec d, (∏ j, (x j + √t * y j) ^ β j) * Real.exp (-(∑ j, y j ^ 2) / 4) := by
  set g : Vec d → ℝ := fun y => (∏ j, y j ^ β j) *
    Real.exp (-(∑ j, (x j - y j) ^ 2) / (4 * t)) with hg
  have h1 : ∫ y, g y = ∫ y, g (x + y) := (integral_add_left_eq_self g x).symm
  have h2 : ∫ y : Vec d, g (x + √t • y) = (√t ^ d)⁻¹ * ∫ y, g (x + y) := by
    have := Measure.integral_comp_smul_of_nonneg (volume : Measure (Vec d))
      (fun y => g (x + y)) (√t)
      (hR := Real.sqrt_nonneg t)
    rw [Module.finrank_fin_fun] at this
    simpa only [smul_eq_mul] using this
  have hst : √t ^ 2 = t := Real.sq_sqrt ht.le
  have h3 : ∀ y : Vec d, g (x + √t • y) =
      (∏ j, (x j + √t * y j) ^ β j) * Real.exp (-(∑ j, y j ^ 2) / 4) := by
    intro y
    have hsum : -(∑ j, (x j - (x j + √t * y j)) ^ 2) / (4 * t) = -(∑ j, y j ^ 2) / 4 := by
      have hj : ∀ j, (x j - (x j + √t * y j)) ^ 2 = t * y j ^ 2 := fun j => by
        rw [show (x j - (x j + √t * y j)) ^ 2 = √t ^ 2 * y j ^ 2 by ring, hst]
      simp_rw [hj]
      rw [← Finset.mul_sum]
      field_simp
    simp only [hg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsum]
  simp_rw [h3] at h2
  rw [h1, ← h2]

end HeatKernel

/-! ### Translations in time of the heat polynomials -/

section Shift

private theorem heatPolynomialOneDim_zero_time_cg (n : ℕ) (s : ℝ) :
    heatPolynomialOneDim n 0 s = s ^ n / n.factorial := by
  unfold heatPolynomialOneDim
  rw [Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    simp [zero_pow hm]
  · simp

/-- `v_n(t + T, s) = ∑_{b ≤ n/2} T^b/b! v_{n-2b}(t, s)`. -/
private theorem heatPolynomialOneDim_shift_cg (n : ℕ) (t T s : ℝ) :
    heatPolynomialOneDim n (t + T) s =
      ∑ b ∈ Finset.range (n / 2 + 1),
        T ^ b / b.factorial * heatPolynomialOneDim (n - 2 * b) t s := by
  simp_rw [heatPolynomialOneDim_eq_padded_cg]
  have hL : ∀ m, heatCoeff_cg n m * s ^ (n - 2 * m) * (t + T) ^ m =
      ∑ b ∈ Finset.range (m + 1),
        heatCoeff_cg n m * s ^ (n - 2 * m) * (T ^ b * t ^ (m - b) * (m.choose b : ℝ)) := by
    intro m
    rw [add_comm t T, add_pow, Finset.mul_sum]
  simp_rw [hL]
  rw [Finset.sum_comm' (s := Finset.range (n + 1)) (t := fun m => Finset.range (m + 1))
    (t' := Finset.range (n + 1)) (s' := fun b => Finset.Ico b (n + 1))
    (fun m b => by simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  simp_rw [Finset.sum_Ico_eq_sum_range]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr (by omega : n / 2 + 1 ≤ n + 1))
    (fun b hb hnb => ?_)).symm.trans (Finset.sum_congr rfl fun b hb => ?_)
  swap
  · rw [Finset.mem_range] at hb
    rw [Finset.mul_sum]
    refine (Finset.sum_subset
      (Finset.range_subset_range.mpr (by omega : n - 2 * b + 1 ≤ n + 1 - b))
      (fun a ha hna => ?_)).symm.trans (Finset.sum_congr rfl fun a ha => ?_)
    swap
    · rw [Finset.mem_range] at ha
      rw [Nat.add_sub_cancel_left, show n - 2 * (b + a) = n - 2 * b - 2 * a by omega]
      unfold heatCoeff_cg
      by_cases h2 : 2 * (b + a) ≤ n
      · rw [ite_eq_left h2, ite_eq_left (show 2 * a ≤ n - 2 * b by omega),
          show n - 2 * b - 2 * a = n - 2 * (b + a) by omega]
        have hC : ((b + a).choose b : ℝ) * (b.factorial : ℝ) * (a.factorial : ℝ) =
            (b + a).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right b a)
          rw [Nat.add_sub_cancel_left] at this
          exact_mod_cast this
        field_simp
        rw [← hC]
        ring
      · rw [ite_eq_right h2, ite_eq_right (show ¬ 2 * a ≤ n - 2 * b by omega)]
        ring
    · simp only [Finset.mem_range, not_lt] at ha hna
      rw [heatCoeff_cg_eq_zero (n := n) (m := b + a) (by omega)]
      ring
  · simp only [Finset.mem_range, not_lt] at hb hnb
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [heatCoeff_cg_eq_zero (n := n) (m := b + a) (by omega)]
    ring

private theorem heatPolynomialProduct_shift_cg (β : Fin d → ℕ) (T : ℝ) (z : Vec d × ℝ) :
    heatPolynomialProduct β (z.1, z.2 + T) =
      ∑ b ∈ Fintype.piFinset (fun j => Finset.range (β j / 2 + 1)),
        (∏ j, T ^ b j / (b j).factorial) * heatPolynomialProduct (fun j => β j - 2 * b j) z := by
  unfold heatPolynomialProduct
  simp_rw [heatPolynomialOneDim_shift_cg]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.prod_mul_distrib]

/-- The translates in time of a product `∏ⱼ v_{βⱼ}(t, xⱼ)`, `β₁ + … + β_d ≤ k`, lie in the span of
these products. -/
theorem heatPolynomialProduct_shift_mem_span {k : ℕ} (β : Fin d → ℕ) (hβ : ∑ j, β j ≤ k)
    (T : ℝ) :
    (fun z : Vec d × ℝ => heatPolynomialProduct β (z.1, z.2 + T)) ∈
      Submodule.span ℝ {f : Vec d × ℝ → ℝ | ∃ β : Fin d → ℕ, ∑ j, β j ≤ k ∧
        f = heatPolynomialProduct β} := by
  have h : (fun z : Vec d × ℝ => heatPolynomialProduct β (z.1, z.2 + T)) =
      ∑ b ∈ Fintype.piFinset (fun j => Finset.range (β j / 2 + 1)),
        (∏ j, T ^ b j / (b j).factorial) • heatPolynomialProduct (fun j => β j - 2 * b j) := by
    funext z
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact heatPolynomialProduct_shift_cg β T z
  rw [h]
  refine sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
  exact (Finset.sum_le_sum fun j _ => Nat.sub_le _ _).trans hβ

end Shift

/-! ### The converse inclusion of (8.32) -/

section Converse

/-- The exponent of the image of the monomial `tᵃ xᵝ` under `t ↦ t²`: the time exponent doubled. -/
private def doubleTimeExponent_cg (m : Option (Fin d) →₀ ℕ) : Option (Fin d) →₀ ℕ :=
  m + Finsupp.single none (m none)

private theorem doubleTimeExponent_apply_none_cg (m : Option (Fin d) →₀ ℕ) :
    doubleTimeExponent_cg m none = m none + m none := by
  simp [doubleTimeExponent_cg]

private theorem doubleTimeExponent_apply_some_cg (m : Option (Fin d) →₀ ℕ) (j : Fin d) :
    doubleTimeExponent_cg m (some j) = m (some j) := by
  simp [doubleTimeExponent_cg]

private theorem doubleTimeExponent_injective_cg :
    Function.Injective (doubleTimeExponent_cg (d := d)) := by
  intro m n h
  have hn : m none = n none := by
    have h' := congrArg (fun e => e none) h
    simp only [doubleTimeExponent_apply_none_cg] at h'
    omega
  ext i
  cases i with
  | none => exact hn
  | some j =>
    have h' := congrArg (fun e => e (some j)) h
    simpa only [doubleTimeExponent_apply_some_cg] using h'

private theorem doubleTimeExponent_add_cg (m n : Option (Fin d) →₀ ℕ) :
    doubleTimeExponent_cg (m + n) = doubleTimeExponent_cg m + doubleTimeExponent_cg n := by
  ext i
  rcases i with _ | j
  · simp only [Finsupp.add_apply, doubleTimeExponent_apply_none_cg]
    omega
  · simp only [Finsupp.add_apply, doubleTimeExponent_apply_some_cg]

private theorem bind₁_parabolicSubstitution_monomial_cg (m : Option (Fin d) →₀ ℕ) (c : ℝ) :
    MvPolynomial.bind₁ (parabolicSubstitution d) (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (doubleTimeExponent_cg m) c := by
  induction m using Finsupp.induction generalizing c with
  | zero =>
    have h0 : doubleTimeExponent_cg (0 : Option (Fin d) →₀ ℕ) = 0 := by
      ext i
      cases i <;> simp [doubleTimeExponent_apply_none_cg, doubleTimeExponent_apply_some_cg]
    rw [h0, ← MvPolynomial.C_apply, MvPolynomial.bind₁_C_right]
  | single_add a b f _ _ ih =>
    have hsplit : MvPolynomial.monomial (Finsupp.single a b + f) c =
        MvPolynomial.X a ^ b * MvPolynomial.monomial f c := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    have hsingle : parabolicSubstitution d a ^ b =
        MvPolynomial.monomial (doubleTimeExponent_cg (Finsupp.single a b)) (1 : ℝ) := by
      cases a with
      | none =>
        have he : doubleTimeExponent_cg (Finsupp.single (none : Option (Fin d)) b) =
            Finsupp.single none (2 * b) := by
          ext i
          rcases i with _ | j
          · rw [doubleTimeExponent_apply_none_cg]
            simp only [Finsupp.single_eq_same]
            omega
          · rw [doubleTimeExponent_apply_some_cg]
            simp
        rw [show parabolicSubstitution d none = MvPolynomial.X none ^ 2 from rfl, ← pow_mul,
          MvPolynomial.X_pow_eq_monomial, he]
      | some j =>
        have he : doubleTimeExponent_cg (Finsupp.single (some j) b) =
            Finsupp.single (some j) b := by
          ext i
          rcases i with _ | l
          · rw [doubleTimeExponent_apply_none_cg]
            simp
          · rw [doubleTimeExponent_apply_some_cg]
        rw [show parabolicSubstitution d (some j) = MvPolynomial.X (some j) from rfl,
          MvPolynomial.X_pow_eq_monomial, he]
    rw [hsplit, map_mul, map_pow, MvPolynomial.bind₁_X_right, ih, doubleTimeExponent_add_cg,
      hsingle, MvPolynomial.monomial_mul_monomial, one_mul]

private theorem coeff_bind₁_parabolicSubstitution_cg (P : MvPolynomial (Option (Fin d)) ℝ)
    (m : Option (Fin d) →₀ ℕ) :
    (MvPolynomial.bind₁ (parabolicSubstitution d) P).coeff (doubleTimeExponent_cg m) =
      P.coeff m := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  simp_rw [bind₁_parabolicSubstitution_monomial_cg, MvPolynomial.coeff_monomial,
    doubleTimeExponent_injective_cg.eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp h).symm

/-- A monomial `tᵃ xᵝ` of a polynomial has `|β| + 2a ≤` its parabolic degree. -/
private theorem sum_add_le_parabolicDegree_cg {P : MvPolynomial (Option (Fin d)) ℝ}
    {m : Option (Fin d) →₀ ℕ} (hm : m ∈ P.support) :
    (m.sum fun _ e => e) + m none ≤ parabolicDegree P := by
  have hmem : doubleTimeExponent_cg m ∈
      (MvPolynomial.bind₁ (parabolicSubstitution d) P).support := by
    rw [MvPolynomial.mem_support_iff, coeff_bind₁_parabolicSubstitution_cg]
    exact MvPolynomial.mem_support_iff.mp hm
  have hs : ((doubleTimeExponent_cg m).sum fun _ e => e) = (m.sum fun _ e => e) + m none := by
    unfold doubleTimeExponent_cg
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  rw [← hs]
  exact MvPolynomial.le_totalDegree hmem


/-- A monomial `tᵃ xᵝ` of a polynomial of parabolic degree at most `k` has `|β| ≤ k`. -/
private theorem sum_some_le_cg {P : MvPolynomial (Option (Fin d)) ℝ} {k : ℕ}
    (hP : parabolicDegree P ≤ k) {m : Option (Fin d) →₀ ℕ} (hm : m ∈ P.support) :
    ∑ j, m (some j) ≤ k := by
  refine le_trans ?_ ((sum_add_le_parabolicDegree_cg hm).trans hP)
  have h : (m.sum fun _ e => e) = ∑ i, m i := Finsupp.sum_fintype _ _ (fun _ => rfl)
  rw [h, Fintype.sum_option]
  omega

private theorem integrable_add_sqrt_mul_pow_mul_exp_cg (n : ℕ) (a s : ℝ) :
    Integrable fun u : ℝ => (a + √s * u) ^ n * Real.exp (-(u ^ 2) / 4) := by
  have hexp : (fun u : ℝ => (a + √s * u) ^ n * Real.exp (-(u ^ 2) / 4)) = fun u =>
      ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * a ^ (n - i) * √s ^ i) *
        (u ^ i * Real.exp (-(u ^ 2) / 4)) := by
    funext u
    rw [add_comm, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hexp]
  exact integrable_finsetSum _ fun i _ => (integrable_pow_mul_exp_cg i).const_mul _

private theorem integrable_heatKernel_monomial_cg (β : Fin d → ℕ) (x : Vec d) (s : ℝ) :
    Integrable fun y : Vec d =>
      (∏ j, (x j + √s * y j) ^ β j) * Real.exp (-(∑ j, y j ^ 2) / 4) := by
  have h : (fun y : Vec d => (∏ j, (x j + √s * y j) ^ β j) * Real.exp (-(∑ j, y j ^ 2) / 4)) =
      fun y => ∏ j, ((x j + √s * y j) ^ β j * Real.exp (-(y j ^ 2) / 4)) := by
    funext y
    have hs : ∑ j, -(y j ^ 2) / 4 = -(∑ j, y j ^ 2) / 4 := by
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, hs]
  rw [h]
  exact Integrable.fintype_prod (f := fun j u => (x j + √s * u) ^ β j * Real.exp (-(u ^ 2) / 4))
    fun j => integrable_add_sqrt_mul_pow_mul_exp_cg (β j) (x j) s

/-- The datum at time `-1`: `p(x, -1) = ∑_m a_m ∏ⱼ xⱼ^{m_j}` with `a_m = P_m (-1)^{m_t}`. -/
private theorem evalSpaceTime_neg_one_cg (P : MvPolynomial (Option (Fin d)) ℝ) (x : Vec d) :
    evalSpaceTime P (x, -1) = ∑ m ∈ P.support,
      P.coeff m * (-1) ^ (m none) * ∏ j, x j ^ m (some j) := by
  rw [evalSpaceTime, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fintype.prod_option, Option.elim_none, Option.elim_some]
  ring

/-- **The solution of the heat equation with a polynomial datum, in Gaussian form**
(AKM.txt 19675–19715). Write the datum of `p = evalSpaceTime P` at time `-1` as
`p(·, -1) = ∑_m a_m x^{β_m}`. For `s ≥ 0`, by the binomial formula and the Gaussian moments
(`integral_heatKernel_monomial`),
`∫ p(x + √s y, -1) exp(-|y|²/4) dy = (4π)^{d/2} ∑_m a_m β_m! ∏ⱼ v_{β_m,j}(s, xⱼ)`.
For `s > 0` the left side is the heat-kernel solution (`heatKernel_evalSpaceTime_neg_one_eq`);
at `s = 0` it is `(4π)^{d/2} p(x, -1)`. -/
theorem integral_evalSpaceTime_neg_one_mul_exp (P : MvPolynomial (Option (Fin d)) ℝ) (x : Vec d)
    {s : ℝ} (hs : 0 ≤ s) :
    ∫ y : Vec d, evalSpaceTime P (x + √s • y, -1) * Real.exp (-(∑ j, y j ^ 2) / 4) =
      √(4 * Real.pi) ^ d * ∑ m ∈ P.support, P.coeff m * (-1) ^ (m none) *
        (∏ j, ((m (some j)).factorial : ℝ)) *
          heatPolynomialProduct (fun j => m (some j)) (x, s) := by
  have hpt : ∀ y : Vec d,
      evalSpaceTime P (x + √s • y, -1) * Real.exp (-(∑ j, y j ^ 2) / 4) =
        ∑ m ∈ P.support, P.coeff m * (-1) ^ (m none) *
          ((∏ j, (x j + √s * y j) ^ m (some j)) * Real.exp (-(∑ j, y j ^ 2) / 4)) := by
    intro y
    rw [evalSpaceTime_neg_one_cg, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun m _ =>
    (integrable_heatKernel_monomial_cg (fun j => m (some j)) x s).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [integral_const_mul, integral_heatKernel_monomial _ x hs]
  ring

/-- **The heat-kernel solution of a polynomial datum** (AKM.txt 19675–19715). For `s > 0`, the
heat kernel applied to the datum `p(·, -1) = ∑_m a_m x^{β_m}` of `p = evalSpaceTime P` is
`(4π)^{d/2} ∑_m a_m β_m! ∏ⱼ v_{β_m,j}(s, xⱼ)` (the print omits the constant): the change of
variables `y ↦ x + √s y` of `heatKernel_monomial_eq`, then
`integral_evalSpaceTime_neg_one_mul_exp`. -/
theorem heatKernel_evalSpaceTime_neg_one_eq (P : MvPolynomial (Option (Fin d)) ℝ) (x : Vec d)
    {s : ℝ} (hs : 0 < s) :
    (√s ^ d)⁻¹ * ∫ y : Vec d,
        evalSpaceTime P (y, -1) * Real.exp (-(∑ j, (x j - y j) ^ 2) / (4 * s)) =
      √(4 * Real.pi) ^ d * ∑ m ∈ P.support, P.coeff m * (-1) ^ (m none) *
        (∏ j, ((m (some j)).factorial : ℝ)) *
          heatPolynomialProduct (fun j => m (some j)) (x, s) := by
  rw [← integral_evalSpaceTime_neg_one_mul_exp P x hs.le]
  set g : Vec d → ℝ := fun y =>
    evalSpaceTime P (y, -1) * Real.exp (-(∑ j, (x j - y j) ^ 2) / (4 * s)) with hg
  have h1 : ∫ y, g y = ∫ y, g (x + y) := (integral_add_left_eq_self g x).symm
  have h2 : ∫ y : Vec d, g (x + √s • y) = (√s ^ d)⁻¹ * ∫ y, g (x + y) := by
    have := Measure.integral_comp_smul_of_nonneg (volume : Measure (Vec d))
      (fun y => g (x + y)) (√s)
      (hR := Real.sqrt_nonneg s)
    rw [Module.finrank_fin_fun] at this
    simpa only [smul_eq_mul] using this
  have hst : √s ^ 2 = s := Real.sq_sqrt hs.le
  have h3 : ∀ y : Vec d, g (x + √s • y) =
      evalSpaceTime P (x + √s • y, -1) * Real.exp (-(∑ j, y j ^ 2) / 4) := by
    intro y
    have hsum : -(∑ j, (x j - (x + √s • y) j) ^ 2) / (4 * s) = -(∑ j, y j ^ 2) / 4 := by
      have hj : ∀ j, (x j - (x + √s • y) j) ^ 2 = s * y j ^ 2 := fun j => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [show (x j - (x j + √s * y j)) ^ 2 = √s ^ 2 * y j ^ 2 by ring, hst]
      simp_rw [hj]
      rw [← Finset.mul_sum]
      field_simp
    simp only [hg]
    rw [hsum]
  simp_rw [h3] at h2
  rw [h1, ← h2]

/-- **(8.32), converse inclusion** (AKM.txt 19675–19719), as printed. Let `w` be a heat
polynomial of parabolic degree at most `k` and write its datum at time `-T`, `T = 1`, as
`∑_β c_β x^β`, `|β| ≤ k`.
1. The solution of the heat equation with this datum is, by the heat-kernel formula,
   `∑_β c_β β! ∏ⱼ v_{βⱼ}(t + T, xⱼ)` (`heatKernel_evalSpaceTime_neg_one_eq`, in the Gaussian form
   `integral_evalSpaceTime_neg_one_mul_exp`, whose value at `t = -T` is the datum).
2. `w` coincides with it (filled gap: uniqueness for polynomials,
   `eq_zero_of_mem_caloricPolys_of_slice`; the expression of 1 is a heat polynomial by
   `heatPolynomialProduct_mem_caloricPolys` and the time shift).
3. It lies in the span of the products (filled gap: `v_n(t + T, s) = ∑_b T^b/b! v_{n-2b}(t, s)`,
   `heatPolynomialProduct_shift_mem_span`). -/
theorem caloricPolys_subset_heatSpan (d k : ℕ) :
    caloricPolys (1 : Mat d) k ⊆
      ((Submodule.span ℝ {f : Vec d × ℝ → ℝ | ∃ β : Fin d → ℕ, ∑ j, β j ≤ k ∧
        f = heatPolynomialProduct β}) : Set (Vec d × ℝ → ℝ)) := by
  intro p hp
  obtain ⟨P, hP, hPe⟩ := hp.1
  set c : (Option (Fin d) →₀ ℕ) → ℝ := fun m =>
    P.coeff m * (-1) ^ (m none) * ∏ j, ((m (some j)).factorial : ℝ) with hc
  -- step 1: the solution with the datum `p(·, -1)`, by the heat-kernel formula
  set h : Vec d × ℝ → ℝ := ∑ m ∈ P.support,
    c m • fun z => heatPolynomialProduct (fun j => m (some j)) (z.1, z.2 + 1) with hh
  have hgauss : ∫ y : Vec d, Real.exp (-(∑ j, y j ^ 2) / 4) = √(4 * Real.pi) ^ d := by
    have h0 := integral_heatKernel_monomial (fun _ => 0) (0 : Vec d) (le_refl (0 : ℝ))
    simpa [heatPolynomialProduct, heatPolynomialOneDim] using h0
  have hdat : ∀ x : Vec d, p (x, -1) - h (x, -1) = 0 := by
    intro x
    have h0 := integral_evalSpaceTime_neg_one_mul_exp P x (le_refl (0 : ℝ))
    simp only [Real.sqrt_zero, zero_smul, add_zero] at h0
    rw [integral_const_mul, hgauss] at h0
    have hπ : √(4 * Real.pi) ^ d ≠ 0 := by positivity
    have hp1 := mul_left_cancel₀ hπ ((mul_comm _ _).trans h0)
    rw [sub_eq_zero, hPe, hp1, hh, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, hc, neg_add_cancel]
  -- step 2: `w` coincides with it
  have hhS : h ∈ Submodule.span ℝ {f : Vec d × ℝ → ℝ | ∃ β : Fin d → ℕ, ∑ j, β j ≤ k ∧
      f = heatPolynomialProduct β} :=
    sum_mem fun m hm => Submodule.smul_mem _ _
      (heatPolynomialProduct_shift_mem_span _ (sum_some_le_cg hP hm) 1)
  have hhC : h ∈ caloricPolys (1 : Mat d) k := heatSpan_subset_caloricPolys d k hhS
  have hzero := eq_zero_of_mem_caloricPolys_of_slice (sub_mem_caloricPolys hp hhC) hdat
  have hph : p = h := funext fun z => sub_eq_zero.mp (hzero z)
  -- step 3: the span
  rw [hph]
  exact hhS

/-- **(8.32)**: the heat polynomials of parabolic degree at most `k` are the span of the products
`∏ⱼ v_{βⱼ}(t, xⱼ)`, `β₁ + … + β_d ≤ k`. -/
theorem caloricPolys_heatSpan (d k : ℕ) : caloricPolys_heatSpan_statement d k :=
  Set.Subset.antisymm (caloricPolys_subset_heatSpan d k) (heatSpan_subset_caloricPolys d k)

end Converse

/-! ### The caloric polynomials belong to `A_k(Q_∞)` -/

section Growth

/-- A space-time polynomial of parabolic degree at most `k` is bounded by `C r^k` on `Q_r`,
`r ≥ 1`, with `C` the sum of the absolute values of its coefficients. -/
theorem abs_evalSpaceTime_le {P : MvPolynomial (Option (Fin d)) ℝ} {k : ℕ}
    (hP : parabolicDegree P ≤ k) {r : ℝ} (hr : 1 ≤ r) {z : Vec d × ℝ}
    (hz : z ∈ parabolicCylinder d r) :
    |evalSpaceTime P z| ≤ (∑ s ∈ P.support, |P.coeff s|) * r ^ k := by
  have hx : ∀ j, |z.1 j| ≤ r := fun j => by
    have hz1 : euclideanNorm z.1 < r := by simpa [ball] using hz.1
    have h : z.1 j ^ 2 ≤ euclideanSq z.1 := by
      rw [euclideanSq, dot, sq]
      exact Finset.single_le_sum (f := fun j => z.1 j * z.1 j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ j)
    exact (Real.abs_le_sqrt h).trans hz1.le
  have ht : |z.2| ≤ r ^ 2 := by
    rw [abs_le]
    constructor <;> linarith [hz.2.1, hz.2.2, sq_nonneg r]
  rw [evalSpaceTime, MvPolynomial.eval_eq', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s hs => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Finset.abs_prod, Fintype.prod_option]
  simp only [Option.elim_none, Option.elim_some, abs_pow]
  have hdeg := sum_add_le_parabolicDegree_cg hs
  have hsum : (s.sum fun _ e => e) = s none + ∑ j, s (some j) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option]
  rw [hsum] at hdeg
  calc |z.2| ^ s none * ∏ j, |z.1 j| ^ s (some j) ≤ (r ^ 2) ^ s none * ∏ j, r ^ s (some j) := by
        gcongr with j
        exact hx j
    _ = r ^ (2 * s none + ∑ j, s (some j)) := by
        rw [Finset.prod_pow_eq_pow_sum, ← pow_mul, ← pow_add]
    _ ≤ r ^ k := pow_le_pow_right₀ hr (by omega)

/-- A caloric polynomial of parabolic degree at most `k` satisfies
`r^{-(k+1)} ‖p‖_{L̲²(Q_r)} → 0`. -/
theorem tendsto_caloricPolys_growth {A : Mat d} {k : ℕ} {p : Vec d × ℝ → ℝ}
    (hp : p ∈ caloricPolys A k) :
    Tendsto (fun r : ℝ => (r ^ (k + 1))⁻¹ * scalarRms volume (parabolicCylinder d r) p) atTop
      (𝓝 0) := by
  obtain ⟨P, hP, hPe⟩ := hp.1
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ s ∈ P.support, |P.coeff s| := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hcont : Continuous p := by
    rw [show p = evalSpaceTime P from funext hPe]
    exact (contDiff_evalSpaceTime P (n := 0)).continuous
  have hle : ∀ r : ℝ, 1 ≤ r →
      (r ^ (k + 1))⁻¹ * scalarRms volume (parabolicCylinder d r) p ≤ S * r⁻¹ := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hpt : ∀ z ∈ parabolicCylinder d r, |p z| ≤ S * r ^ k := fun z hz => by
      rw [hPe z, hS]
      exact abs_evalSpaceTime_le hP hr hz
    have hvol : 0 < volume.real (parabolicCylinder d r) := volume_real_parabolicCylinder_pos hr0
    have hfin : volume (parabolicCylinder d r) ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hvol).2.ne
    have hmeas : MeasurableSet (parabolicCylinder d r) :=
      (measurableSet_ball' 0 r).prod measurableSet_Ioc
    have hint : IntegrableOn (fun z => p z ^ 2) (parabolicCylinder d r) :=
      Measure.integrableOn_of_bounded (M := (S * r ^ k) ^ 2) hfin
        (hcont.pow 2).aestronglyMeasurable (by
          filter_upwards [ae_restrict_mem hmeas] with z hz
          show ‖p z ^ 2‖ ≤ (S * r ^ k) ^ 2
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hpt z hz) 2)
    have hrms : scalarRms volume (parabolicCylinder d r) p ≤ S * r ^ k := by
      unfold scalarRms
      rw [setAverage_eq, smul_eq_mul]
      calc Real.sqrt ((volume.real (parabolicCylinder d r))⁻¹ *
            ∫ z in parabolicCylinder d r, p z ^ 2) ≤ Real.sqrt ((S * r ^ k) ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            calc (volume.real (parabolicCylinder d r))⁻¹ * ∫ z in parabolicCylinder d r, p z ^ 2
                ≤ (volume.real (parabolicCylinder d r))⁻¹ *
                    ∫ z in parabolicCylinder d r, (S * r ^ k) ^ 2 := by
                  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hvol.le)
                  exact setIntegral_mono_on hint (integrableOn_const hfin) hmeas fun z hz => by
                    rw [← sq_abs]
                    exact pow_le_pow_left₀ (abs_nonneg _) (hpt z hz) 2
              _ = (S * r ^ k) ^ 2 := by
                  rw [setIntegral_const, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hvol.ne',
                    one_mul]
        _ = S * r ^ k := Real.sqrt_sq (by positivity)
    calc (r ^ (k + 1))⁻¹ * scalarRms volume (parabolicCylinder d r) p ≤
          (r ^ (k + 1))⁻¹ * (S * r ^ k) := mul_le_mul_of_nonneg_left hrms (by positivity)
      _ = S * r⁻¹ := by
          rw [pow_succ]
          field_simp
  have hup : Tendsto (fun r : ℝ => S * r⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul S
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with r hr
    exact hle r hr

/-- **`Ā_k ⊆ A_k(Q_∞)`** for the constant coefficient field `A` (AKM.txt 19775–19780, (8.31)): a
caloric polynomial of parabolic degree at most `k` is a weak solution on every cylinder `Q_R`
(the input `caloricPolys_weakSolution_statement`, row T3) and grows like `r^k`. -/
theorem caloricPolys_subset_caloricGrowthSpace (hT3 : caloricPolys_weakSolution_statement d)
    {Λ : ℝ} (A : Mat d) (hA : A.transpose = A) (hA0 : ∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ))
    (hA1 : ∀ ξ, dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ) (k : ℕ) :
    caloricPolys A k ⊆
      caloricGrowthSpace (constantCoefficientField (Λ := Λ) A hA hA0 hA1) k := by
  intro p hp
  refine ⟨fun R hR => ?_, tendsto_caloricPolys_growth hp⟩
  obtain ⟨w, hw, hws⟩ := hT3 A k p hp R hR
  refine ⟨w, fun φ => ?_, Eventually.of_forall fun z => hw z⟩
  obtain ⟨hint, hzero⟩ := hws φ
  have hfun : PDE.parWeakIntegrand (fun _ => A) w φ.toFun =
      fun z => -(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot ((A.mulVec (w.grad z)) + (fun _ => (0 : Vec d)) z) (PDE.parSpaceGrad φ.toFun z) := by
    funext z
    simp only [PDE.parWeakIntegrand, add_zero]
    rfl
  rw [hfun] at hint hzero
  exact ⟨hint, hzero⟩

end Growth

end QSH
