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
  (`caloricResidual_evalSpaceTime`);
* the first inclusion of (8.32), "not difficult to verify" in the print: every product
  `∏ⱼ v_{βⱼ}(t, xⱼ)` with `β₁ + … + β_d ≤ k` is a heat polynomial of parabolic degree at most `k`
  (`heatPolynomialProduct_mem_caloricPolys`), hence so is their span
  (`heatSpan_subset_caloricPolys`). The one-dimensional identities are `∂ₛ v_{n+1} = v_n` and
  `∂ₜ v_{n+2} = v_n`, so `∂ₜ v_n = ∂ₛ² v_n`.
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
      rw [heatCoeff_cg, heatCoeff_cg, ite_eq_left (show 2 * (m + 1) ≤ n + 2 by omega), ite_eq_left h2,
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


end QSH
