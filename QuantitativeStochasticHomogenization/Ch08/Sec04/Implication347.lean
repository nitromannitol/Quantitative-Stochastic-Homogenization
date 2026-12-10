import QuantitativeStochasticHomogenization.Ch08.Sec04.GrowthIteration

/-!
# The implication (3.47) for Theorem 8.12, by the print

Armstrong–Kuusi–Mourrat, Section 8.4, Theorem 8.12, whose proof is that of Theorem 3.8 with balls
replaced by parabolic cylinders (AKM.txt 19812-19815): the proof of (3.47), "(i)_{k-1} and (ii)_k
imply (i)_k" (AKM.txt 6157-6522), Steps 3-4, for one coefficient field `a`, following the print.
Steps 1-2 are `caloric_equation_3_60`.

* `π_k p`, the sum of the parts of parabolic weight at most `k`, is the evaluation of the
  truncation `parabolicTruncPoly P k` (`evalSpaceTime_parabolicTruncPoly`), an element of `Ā_k`
  when `p ∈ Ā_{k+1}`, whose parts of weight `h ≤ k` are those of `P`.
* Step 3 (AKM 6288-6440), `caloric_347_step3`: `Ê_k(r_m) = r_m^{-k} ‖u - π_k p_m‖`, the sums
  `ω_h(m)` and `ω(m)`, (3.61)/(3.64), (3.65), (3.66), (3.67), (3.68), the reabsorption for
  `r_m^{δ-k} ω_h(m)`, `h ≤ k - 1`, (3.69), (3.70) and the limit `q` of `(π_k - π_{k-1}) p_j` in the
  space of `A`-caloric polynomials of parabolic weight `k` (3.71). The part on the real sequences
  `ω_h`, from (3.66) on, is `caloric_347_omega_bounds`.
* Step 4 (AKM 6442-6522), `caloric_implication_347`: `φ_q` from `(ii)_k`, `u - φ_q ∈ A_{k-1}`, `q̃`
  from `(i)_{k-1}`, and `p = q + q̃`, with (3.27).

Differences of form: the three conclusions of Step 3 are limits (what Step 4 uses), not the printed
rates; the product in (3.67) is bounded by `∏ (1 + x_i) ≤ exp (∑ x_i)`, so no smallness of `r₀` is
used there; `δ < 1`. Filled gap: the print reads `u - φ_q ∈ A_{k-1}` off the radii `r_j`; the
passage to all radii is `tendsto_scalarRms_of_tendsto_geometric` (a volume factor between `r_j` and
`r_{j+1}`).
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## `π_k` as a polynomial -/

/-- `parabolicPart` computed over any finite set of exponents containing the support. -/
theorem parabolicPart_eq_sum_of_support_subset {Q : MvPolynomial (Option (Fin d)) ℝ}
    {S : Finset (Option (Fin d) →₀ ℕ)} (hS : Q.support ⊆ S) (h : ℕ) (z : Vec d × ℝ) :
    parabolicPart Q h z =
      ∑ m ∈ S with monomialParabolicWeight m = h, Q.coeff m * spaceTimeMonomial m z := by
  classical
  unfold parabolicPart
  refine Finset.sum_subset (Finset.filter_subset_filter _ hS) fun m _ hm => ?_
  have : m ∉ Q.support := fun h' => hm (Finset.mem_filter.2 ⟨h', (Finset.mem_filter.1
    (by assumption : m ∈ S.filter _)).2⟩)
  rw [MvPolynomial.notMem_support_iff.1 this, zero_mul]

/-- The truncation of `P` to its monomials of parabolic weight at most `k`; its evaluation is
`π_k p`. -/
def parabolicTruncPoly (P : MvPolynomial (Option (Fin d)) ℝ) (k : ℕ) :
    MvPolynomial (Option (Fin d)) ℝ :=
  ∑ m ∈ P.support with monomialParabolicWeight m ≤ k, MvPolynomial.monomial m (P.coeff m)

theorem coeff_parabolicTruncPoly (P : MvPolynomial (Option (Fin d)) ℝ) (k : ℕ)
    (m : Option (Fin d) →₀ ℕ) :
    (parabolicTruncPoly P k).coeff m = if monomialParabolicWeight m ≤ k then P.coeff m else 0 := by
  classical
  unfold parabolicTruncPoly
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hw : monomialParabolicWeight m ≤ k <;> by_cases hc : P.coeff m = 0 <;>
    simp [hw, hc, Finset.mem_filter, MvPolynomial.mem_support_iff]

theorem support_parabolicTruncPoly_subset (P : MvPolynomial (Option (Fin d)) ℝ) (k : ℕ) :
    (parabolicTruncPoly P k).support ⊆ P.support := fun m hm => by
  rw [MvPolynomial.mem_support_iff, coeff_parabolicTruncPoly] at hm
  rw [MvPolynomial.mem_support_iff]
  split_ifs at hm
  · exact hm
  · exact absurd rfl hm

/-- The parts of weight `h ≤ k` of the truncation are those of `P`. -/
theorem parabolicPart_parabolicTruncPoly (P : MvPolynomial (Option (Fin d)) ℝ) {h k : ℕ}
    (hh : h ≤ k) (z : Vec d × ℝ) :
    parabolicPart (parabolicTruncPoly P k) h z = parabolicPart P h z := by
  rw [parabolicPart_eq_sum_of_support_subset (support_parabolicTruncPoly_subset P k)]
  unfold parabolicPart
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : monomialParabolicWeight m ≤ k := by rw [(Finset.mem_filter.1 hm).2]; exact hh
  simp only [coeff_parabolicTruncPoly, hw, ite_true]

theorem parabolicDegree_parabolicTruncPoly_le (P : MvPolynomial (Option (Fin d)) ℝ) (k : ℕ) :
    parabolicDegree (parabolicTruncPoly P k) ≤ k :=
  parabolicDegree_sum_le fun m hm =>
    (parabolicDegree_monomial_le m _).trans (Finset.mem_filter.1 hm).2

/-- `π_k p = ∑_{h ≤ k} (π_h - π_{h-1}) p` is the evaluation of the truncation. -/
theorem evalSpaceTime_parabolicTruncPoly (P : MvPolynomial (Option (Fin d)) ℝ) (k : ℕ)
    (z : Vec d × ℝ) :
    evalSpaceTime (parabolicTruncPoly P k) z =
      ∑ h ∈ Finset.range (k + 1), parabolicPart P h z := by
  rw [evalSpaceTime_eq_sum_parabolicPart (parabolicDegree_parabolicTruncPoly_le P k) z]
  exact Finset.sum_congr rfl fun h hh =>
    parabolicPart_parabolicTruncPoly P (Nat.lt_succ_iff.1 (Finset.mem_range.1 hh)) z

/-- `π_k p ∈ Ā_k` for `p ∈ Ā_{k+1}`. -/
theorem evalSpaceTime_parabolicTruncPoly_mem {A : Mat d} {k : ℕ}
    {P : MvPolynomial (Option (Fin d)) ℝ} (hP : parabolicDegree P ≤ k + 1)
    (hPA : evalSpaceTime P ∈ caloricPolys A (k + 1)) :
    evalSpaceTime (parabolicTruncPoly P k) ∈ caloricPolys A k := by
  have hs : (fun z => ∑ h ∈ Finset.range (k + 1), (1 : ℝ) * parabolicPart P h z) ∈
      caloricPolys A (k + 1) :=
    sum_mem_caloricPolys _ (fun h hh => parabolicPart_mem_caloricPolys hP hPA
      (by have := Finset.mem_range.1 hh; omega)) _
  refine ⟨⟨_, parabolicDegree_parabolicTruncPoly_le P k, fun z => rfl⟩, fun z => ?_⟩
  have e : evalSpaceTime (parabolicTruncPoly P k) =
      fun z => ∑ h ∈ Finset.range (k + 1), (1 : ℝ) * parabolicPart P h z :=
    funext fun z => by rw [evalSpaceTime_parabolicTruncPoly]; simp only [one_mul]
  rw [e]
  exact hs.2 z

/-- `parabolicPart` is additive. -/
theorem parabolicPart_add (P Q : MvPolynomial (Option (Fin d)) ℝ) (h : ℕ) (z : Vec d × ℝ) :
    parabolicPart (P + Q) h z = parabolicPart P h z + parabolicPart Q h z := by
  classical
  have hS : (P + Q).support ⊆ P.support ∪ Q.support := MvPolynomial.support_add
  rw [parabolicPart_eq_sum_of_support_subset hS,
    parabolicPart_eq_sum_of_support_subset (Finset.subset_union_left (s₂ := Q.support)),
    parabolicPart_eq_sum_of_support_subset (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp, add_mul]

/-- The part of weight `h` of a polynomial of parabolic degree below `h` vanishes. -/
theorem parabolicPart_eq_zero_of_lt {Q : MvPolynomial (Option (Fin d)) ℝ} {k h : ℕ}
    (hQ : parabolicDegree Q ≤ k) (hk : k < h) (z : Vec d × ℝ) : parabolicPart Q h z = 0 := by
  unfold parabolicPart
  refine Finset.sum_eq_zero fun m hm => ?_
  have h1 := monomialParabolicWeight_le hQ (Finset.mem_filter.1 hm).1
  rw [(Finset.mem_filter.1 hm).2] at h1
  omega

/-- A polynomial of parabolic degree at most `k` which is homogeneous of degree `k` under
`(x, t) ↦ (l x, l² t)` is its own part of weight `k`. -/
theorem parabolicPart_eq_of_homogeneous {Q : MvPolynomial (Option (Fin d)) ℝ} {k : ℕ}
    (hQ : parabolicDegree Q ≤ k)
    (hhom : ∀ (l : ℝ) (z : Vec d × ℝ), evalSpaceTime Q (l • z.1, l ^ 2 * z.2) =
      l ^ k * evalSpaceTime Q z) (z : Vec d × ℝ) :
    parabolicPart Q k z = evalSpaceTime Q z := by
  classical
  set a : ℕ → ℝ := fun h => parabolicPart Q h z with ha
  set F : Polynomial ℝ := ∑ h ∈ Finset.range (k + 1), Polynomial.C (a h) * Polynomial.X ^ h -
    Polynomial.C (∑ h ∈ Finset.range (k + 1), a h) * Polynomial.X ^ k with hF
  have hF0 : F = 0 := Polynomial.funext fun l => by
    have h1 := hhom l z
    rw [evalSpaceTime_dilate_eq_sum hQ, evalSpaceTime_eq_sum_parabolicPart hQ] at h1
    rw [hF, Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_congr rfl fun h _ => mul_comm (a h) (l ^ h)]
    simp only [ha]
    rw [h1]
    ring
  have hc := congrArg (fun F : Polynomial ℝ => F.coeff k) hF0
  simp only [hF, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_self, ite_true]
    at hc
  rw [evalSpaceTime_eq_sum_parabolicPart hQ z]
  simp only [ha] at hc
  linarith

/-- The real-sequence part of Step 3 of (3.47) (AKM 6345-6420): from (3.66) for the sequences
`ω_h(m)`, `h ≤ k`, with `ω = ∑_{h ≤ k} ω_h`, the bound (3.67)-(3.68) `r_n^{-k} ω(n) ≤ M`, and, by
the reabsorption of the print, `r_m^{-k} ω_h(m) ≤ X_h t^m` for `h ≤ k - 1` (3.69), `t = θ^δ`. -/
theorem caloric_347_omega_bounds {k : ℕ} {θ t C : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (ht0 : 0 < t)
    (ht1 : t < 1) (hθt : θ < t) (hC0 : 0 ≤ C) {ρ : ℕ → ℝ} (hρ0 : ∀ j, 0 < ρ j)
    (hρθ : ∀ j, ρ j = θ * ρ (j + 1)) (hρim : ∀ i m, ρ (i + m) * θ ^ i = ρ m)
    {ωh : ℕ → ℕ → ℝ} {ω : ℕ → ℝ} (hωh0 : ∀ h m, 0 ≤ ωh h m)
    (hω : ∀ m, ω m = ∑ h ∈ Finset.range (k + 1), ωh h m)
    (h366 : ∀ h m, h ≤ k →
      ωh h (m + 1) ≤ (θ ^ h)⁻¹ * ωh h m + (θ ^ h)⁻¹ * C * t ^ m * ω m) :
    ∃ M, 0 ≤ M ∧ (∀ n, (ρ n ^ k)⁻¹ * ω n ≤ M) ∧
      ∃ X : ℕ → ℝ, ∀ h m, h < k → (ρ m ^ k)⁻¹ * ωh h m ≤ X h * t ^ m := by
  have hω0 : ∀ m, 0 ≤ ω m := fun m => by
    rw [hω]; exact Finset.sum_nonneg fun h _ => hωh0 h m
  -- (3.67) and (3.68): `r_n^{-k} ω(n) ≤ C r_0^{-k} ω(0)`
  have hinv : ∀ h, h ≤ k → (θ ^ h)⁻¹ ≤ (θ ^ k)⁻¹ := fun h hh =>
    inv_anti₀ (pow_pos hθ0 k) (pow_le_pow_of_le_one hθ0.le hθ1.le hh)
  have hθk0 : 0 ≤ (θ ^ k)⁻¹ := inv_nonneg.2 (pow_pos hθ0 k).le
  have hωstep : ∀ m, ω (m + 1) ≤
      (θ ^ k)⁻¹ * ((1 + ((k : ℝ) + 1) * C * t ^ m) * ω m) := fun m => by
    have hle : ∀ h ∈ Finset.range (k + 1), ωh h (m + 1) ≤
        (θ ^ k)⁻¹ * ωh h m + (θ ^ k)⁻¹ * C * t ^ m * ω m := fun h hh => by
      have hh' : h ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hh)
      refine (h366 h m hh').trans (add_le_add
        (mul_le_mul_of_nonneg_right (hinv h hh') (hωh0 h m)) ?_)
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hinv h hh') hC0) (pow_nonneg ht0.le _)) (hω0 m)
    calc ω (m + 1) = ∑ h ∈ Finset.range (k + 1), ωh h (m + 1) := hω _
      _ ≤ ∑ h ∈ Finset.range (k + 1), ((θ ^ k)⁻¹ * ωh h m + (θ ^ k)⁻¹ * C * t ^ m * ω m) :=
          Finset.sum_le_sum hle
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hω m, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have hωn : ∀ n, ω n ≤ ((θ ^ k)⁻¹) ^ n *
      Real.exp (((k : ℝ) + 1) * C * ∑ i ∈ Finset.range n, t ^ i) * ω 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : 1 + ((k : ℝ) + 1) * C * t ^ n ≤ Real.exp (((k : ℝ) + 1) * C * t ^ n) := by
        linarith [Real.add_one_le_exp (((k : ℝ) + 1) * C * t ^ n)]
      rw [Finset.sum_range_succ, mul_add, Real.exp_add, pow_succ]
      calc ω (n + 1) ≤ (θ ^ k)⁻¹ * ((1 + ((k : ℝ) + 1) * C * t ^ n) * ω n) := hωstep n
        _ ≤ (θ ^ k)⁻¹ * (Real.exp (((k : ℝ) + 1) * C * t ^ n) * (((θ ^ k)⁻¹) ^ n *
              Real.exp (((k : ℝ) + 1) * C * ∑ i ∈ Finset.range n, t ^ i) * ω 0)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h2 ih (hω0 n) (Real.exp_pos _).le) hθk0
        _ = _ := by ring
  set G := Real.exp (((k : ℝ) + 1) * C * (1 - t)⁻¹) with hG
  set M := (ρ 0 ^ k)⁻¹ * G * ω 0 with hM
  have hM0 : 0 ≤ M := by
    rw [hM]; exact mul_nonneg (mul_nonneg (inv_nonneg.2 (pow_pos (hρ0 0) _).le)
      (Real.exp_pos _).le) (hω0 0)
  have h368 : ∀ n, (ρ n ^ k)⁻¹ * ω n ≤ M := fun n => by
    have hgs : ∑ i ∈ Finset.range n, t ^ i ≤ (1 - t)⁻¹ := by
      rw [Finset.range_eq_Ico]
      simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := n) ht0.le ht1
    have hexp : Real.exp (((k : ℝ) + 1) * C * ∑ i ∈ Finset.range n, t ^ i) ≤ G :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hgs (by positivity))
    have hρn : ρ n * θ ^ n = ρ 0 := by simpa using hρim n 0
    have he : (ρ n ^ k)⁻¹ * ((θ ^ k)⁻¹) ^ n = (ρ 0 ^ k)⁻¹ := by
      rw [← hρn, mul_pow, ← pow_mul, mul_comm n k, pow_mul, inv_pow, mul_inv]
    calc (ρ n ^ k)⁻¹ * ω n
        ≤ (ρ n ^ k)⁻¹ * (((θ ^ k)⁻¹) ^ n *
            Real.exp (((k : ℝ) + 1) * C * ∑ i ∈ Finset.range n, t ^ i) * ω 0) :=
          mul_le_mul_of_nonneg_left (hωn n) (inv_nonneg.2 (pow_pos (hρ0 n) _).le)
      _ = (ρ 0 ^ k)⁻¹ * Real.exp (((k : ℝ) + 1) * C * ∑ i ∈ Finset.range n, t ^ i) * ω 0 := by
          rw [← he]; ring
      _ ≤ M := by
          rw [hM]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp
            (inv_nonneg.2 (pow_pos (hρ0 0) _).le)) (hω0 0)
  -- the reabsorption for `r_m^{δ-k} ω_h(m)`, `h ≤ k - 1`, and (3.69)
  obtain ⟨ωt, hωtdef⟩ : ∃ ωt : ℕ → ℕ → ℝ, ωt = fun h m => (ρ m ^ k)⁻¹ * ωh h m / t ^ m :=
    ⟨_, rfl⟩
  have hωt : ∀ h m, ωt h m = (ρ m ^ k)⁻¹ * ωh h m / t ^ m := fun h m => by rw [hωtdef]
  have hωt0 : ∀ h m, 0 ≤ ωt h m := fun h m => by
    rw [hωt]
    exact div_nonneg (mul_nonneg (inv_nonneg.2 (pow_pos (hρ0 m) _).le) (hωh0 h m))
      (pow_nonneg ht0.le _)
  have hq1 : θ / t < 1 := (div_lt_one ht0).2 hθt
  have hq0 : 0 ≤ θ / t := div_nonneg hθ0.le ht0.le
  have hωtstep : ∀ h m, h < k → ωt h (m + 1) ≤ θ / t * ωt h m + C / t * M := fun h m hh => by
    have hA1 : θ ^ k * (θ ^ h)⁻¹ ≤ θ := by
      rw [show k = h + (k - h) by omega, pow_add, mul_comm (θ ^ h), mul_assoc,
        mul_inv_cancel₀ (pow_pos hθ0 h).ne', mul_one]
      calc θ ^ (k - h) ≤ θ ^ 1 := pow_le_pow_of_le_one hθ0.le hθ1.le (by omega)
        _ = θ := pow_one θ
    have hA0 : 0 ≤ θ ^ k * (θ ^ h)⁻¹ := mul_nonneg (pow_pos hθ0 k).le
      (inv_nonneg.2 (pow_pos hθ0 h).le)
    have hρk1 : (ρ (m + 1) ^ k)⁻¹ = θ ^ k * (ρ m ^ k)⁻¹ := by
      rw [hρθ m, mul_pow]
      have := (pow_pos hθ0 k).ne'
      have := (pow_pos (hρ0 (m + 1)) k).ne'
      field_simp
    have hfac : 0 ≤ θ ^ k * (ρ m ^ k)⁻¹ / (t ^ m * t) :=
      div_nonneg (mul_nonneg (pow_pos hθ0 k).le (inv_nonneg.2 (pow_pos (hρ0 m) _).le))
        (mul_pos (pow_pos ht0 m) ht0).le
    have h1 := mul_le_mul_of_nonneg_left (h366 h m hh.le) hfac
    have e1 : ωt h (m + 1) = θ ^ k * (ρ m ^ k)⁻¹ / (t ^ m * t) * ωh h (m + 1) := by
      rw [hωt, hρk1, pow_succ]; ring
    have e2 : θ ^ k * (ρ m ^ k)⁻¹ / (t ^ m * t) *
        ((θ ^ h)⁻¹ * ωh h m + (θ ^ h)⁻¹ * C * t ^ m * ω m) =
          θ ^ k * (θ ^ h)⁻¹ / t * ωt h m +
            θ ^ k * (θ ^ h)⁻¹ * (C / t) * ((ρ m ^ k)⁻¹ * ω m) := by
      rw [hωt]
      have := (pow_pos ht0 m).ne'
      have := ht0.ne'
      field_simp
    rw [e1]
    refine h1.trans (le_of_eq_of_le e2 (add_le_add ?_ ?_))
    · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA1 ht0.le) (hωt0 h m)
    · have hA1' : θ ^ k * (θ ^ h)⁻¹ ≤ 1 := hA1.trans hθ1.le
      calc θ ^ k * (θ ^ h)⁻¹ * (C / t) * ((ρ m ^ k)⁻¹ * ω m)
          ≤ 1 * (C / t) * M :=
            mul_le_mul (mul_le_mul_of_nonneg_right hA1' (div_nonneg hC0 ht0.le)) (h368 m)
              (mul_nonneg (inv_nonneg.2 (pow_pos (hρ0 m) _).le) (hω0 m)) (by positivity)
        _ = C / t * M := by ring
  set X : ℕ → ℝ := fun h => ωt h 0 + C / t * M / (1 - θ / t) with hX
  have hq1' : 0 ≤ 1 - θ / t := by linarith
  have hXnn : 0 ≤ C / t * M / (1 - θ / t) :=
    div_nonneg (mul_nonneg (div_nonneg hC0 ht0.le) hM0) hq1'
  have hωtX : ∀ h m, h < k → ωt h m ≤ X h := fun h m hh => by
    induction m with
    | zero => simp only [hX]; linarith
    | succ m ih =>
      refine (hωtstep h m hh).trans ?_
      have hXe : X h - θ / t * X h = (1 - θ / t) * ωt h 0 + C / t * M := by
        have hne : (1 - θ / t) ≠ 0 := by linarith
        have htθ : t - θ ≠ 0 := sub_ne_zero.2 hθt.ne'
        have e1 : (1 - θ / t) * (C / t * M / (1 - θ / t)) = C / t * M := by field_simp
        simp only [hX]
        linear_combination e1
      have h2 := mul_le_mul_of_nonneg_left ih hq0
      have h3 := mul_nonneg hq1' (hωt0 h 0)
      linarith
  refine ⟨M, hM0, h368, X, fun h m hh => ?_⟩
  have h1 := hωtX h m hh
  rw [hωt, div_le_iff₀ (pow_pos ht0 m)] at h1
  exact h1

/-! ## Step 3 -/

/-- **Step 3 of the proof of (3.47) for Theorem 8.12, by the print** (AKM 6288-6440, with
cylinders). Under the hypotheses of Steps 1-2 (`caloric_equation_3_60`) and `δ < 1`, the minimizers
`p_j` of `E_{k+1}(r_j)`, `r_j = r₀ / θ^j`, satisfy:
* `Ê_k(r_j) = r_j^{-k} ‖u - π_k p_j‖_{L̲²(Q_{r_j})} → 0` ((3.64) with (3.68));
* `(π_k - π_{k-1}) p_j → q` in `L̲²(Q_1)`, `q` an `A`-caloric polynomial homogeneous of parabolic
  degree `k` ((3.71));
* `r_j^{-k} ‖π_{k-1} p_j‖_{L̲²(Q_{r_j})} → 0` ((3.69)).

The print proves these with rates. Here they are stated as limits, which is what Step 4 uses. -/
theorem caloric_347_step3 (d : ℕ) {Λ' : ℝ} (hΛ' : 1 ≤ Λ') (k : ℕ) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∀ {Λ : ℝ} (a : CoefficientField d Λ) (A : Mat d), A.transpose = A →
      HomogenizedMatrixBounds A Λ' → ∀ (θ C₅ δ r₀ : ℝ), 0 < θ → θ < 1 → 0 ≤ C₅ → 0 < δ →
      δ < 1 → 0 < r₀ →
      (∀ r : ℝ, r₀ ≤ r → ∀ v, IsCaloricCylinder a r v →
        caloricFlatness A (k + 1) v (θ * r) ≤
          1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) * caloricFlatness A (k + 1) v r +
            C₅ * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) v) →
      C₅ * (θ ^ (k + 1))⁻¹ * r₀ ^ (-δ) ≤ 1 / 4 →
      caloric360Constant d k Cp θ C₅ * (r₀ ^ (-δ) / (1 - θ ^ δ)) ≤ 1 / 2 →
      ∀ u : Vec d × ℝ → ℝ, (∀ R : ℝ, 0 < R → IsCaloricCylinder a R u) →
      Tendsto (fun j : ℕ => ((r₀ / θ ^ j) ^ (k + 1))⁻¹ *
        scalarRms volume (parabolicCylinder d (r₀ / θ ^ j)) u) atTop (𝓝 0) →
      ∃ (P : ℕ → MvPolynomial (Option (Fin d)) ℝ) (q : Vec d × ℝ → ℝ),
        q ∈ homogeneousCaloric A k ∧
        (∀ j, parabolicDegree (P j) ≤ k + 1 ∧ evalSpaceTime (P j) ∈ caloricPolys A (k + 1)) ∧
        Tendsto (fun j => ((r₀ / θ ^ j) ^ k)⁻¹ * scalarRms volume (parabolicCylinder d (r₀ / θ ^ j))
          (fun z => u z - ∑ h ∈ Finset.range (k + 1), parabolicPart (P j) h z)) atTop (𝓝 0) ∧
        Tendsto (fun j => scalarRms volume (parabolicCylinder d 1)
          (fun z => parabolicPart (P j) k z - q z)) atTop (𝓝 0) ∧
        Tendsto (fun j => ((r₀ / θ ^ j) ^ k)⁻¹ * scalarRms volume (parabolicCylinder d (r₀ / θ ^ j))
          (fun z => ∑ h ∈ Finset.range k, parabolicPart (P j) h z)) atTop (𝓝 0) := by
  obtain ⟨Cp, hCp0, hS12⟩ := caloric_equation_3_60 d hΛ' k
  obtain ⟨C27, hC27, h27⟩ := caloric_equation_3_27 d hΛ' k
  obtain ⟨C27', hC27', h27'⟩ := caloric_equation_3_27 d hΛ' (k + 1)
  refine ⟨Cp, hCp0, ?_⟩
  intro Λ a A hAs hbA θ C₅ δ r₀ hθ0 hθ1 hC₅ hδ0 hδ1 hr₀ H50 hs55 hs59 u hsol hu54
  obtain ⟨P, hP, ⟨hEs, has, hbs⟩, -, h357, h358, h360⟩ :=
    hS12 a A hAs hbA θ C₅ δ r₀ hθ0 hθ1 hC₅ hδ0 hδ1.le hr₀ H50 hs55 hs59 u hsol hu54
  -- the radii `r_j = θ^{-j} r₀`
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ, ρ = fun j => r₀ / θ ^ j := ⟨_, rfl⟩
  have hρj : ∀ j, ρ j = r₀ / θ ^ j := fun j => by rw [hρ]
  simp only [← hρj] at hP hEs has hbs h357 h360 hu54 ⊢
  have hρ0 : ∀ j, 0 < ρ j := fun j => by rw [hρj]; exact div_pos hr₀ (pow_pos hθ0 j)
  have hρθ : ∀ j, ρ j = θ * ρ (j + 1) := fun j => by
    rw [hρj, hρj, pow_succ, mul_div_assoc', mul_comm θ r₀, mul_div_mul_right _ _ hθ0.ne']
  have hρmono : ∀ j, ρ j ≤ ρ (j + 1) := fun j => by
    rw [hρθ j]; exact mul_le_of_le_one_left (hρ0 _).le hθ1.le
  have hratio : ∀ j, ρ (j + 1) / ρ j = 1 / θ := fun j => by
    have := (hρ0 (j + 1)).ne'
    rw [hρθ j]; field_simp
  have hρim : ∀ i m, ρ (i + m) * θ ^ i = ρ m := fun i m => by
    rw [hρj, hρj, pow_add, div_mul_eq_mul_div, mul_comm r₀,
      mul_div_mul_left _ _ (pow_pos hθ0 i).ne']
  have hT : 0 < θ ^ (k + 1) := pow_pos hθ0 _
  set t := θ ^ δ with htdef
  have ht0 : 0 < t := Real.rpow_pos_of_pos hθ0 _
  have ht1 : t < 1 := Real.rpow_lt_one hθ0.le hθ1 hδ0
  have hθt : θ < t := by
    have := Real.rpow_lt_rpow_of_exponent_gt hθ0 hθ1 hδ1
    rwa [Real.rpow_one] at this
  have hρδ : ∀ j, ρ j ^ (-δ) = r₀ ^ (-δ) * t ^ j := fun j => by
    rw [hρj, Real.div_rpow hr₀.le (pow_pos hθ0 j).le, Real.rpow_neg (pow_pos hθ0 j).le,
      div_inv_eq_mul, ← Real.rpow_natCast θ j, ← Real.rpow_mul hθ0.le, mul_comm (j : ℝ) δ,
      Real.rpow_mul hθ0.le, Real.rpow_natCast]
  have hr₀δ : 0 ≤ r₀ ^ (-δ) := Real.rpow_nonneg hr₀.le _
  have hρδ0 : ∀ j, 0 ≤ ρ j ^ (-δ) := fun j => Real.rpow_nonneg (hρ0 j).le _
  have hgeo : Summable (fun i : ℕ => t ^ i) := summable_geometric_of_lt_one ht0.le ht1
  have hmemu : ∀ j, MemLp u 2 (volume.restrict (parabolicCylinder d (ρ j))) := fun j =>
    (hsol _ (hρ0 j)).memLp
  have hmemp : ∀ j r, MemLp (evalSpaceTime (P j)) 2 (volume.restrict (parabolicCylinder d r)) :=
    fun j r => memLp_parabolicCylinder_evalSpaceTime _ _
  have hmempart : ∀ j h r, MemLp (parabolicPart (P j) h) 2
      (volume.restrict (parabolicCylinder d r)) := fun j h r => memLp_parabolicPart _ _ _
  have hhom : ∀ (f : Vec d × ℝ → ℝ) (h : ℕ),
      (∀ (l : ℝ) (z : Vec d × ℝ), f (l • z.1, l ^ 2 * z.2) = l ^ h * f z) → ∀ r : ℝ, 0 < r →
        scalarRms volume (parabolicCylinder d r) f =
          r ^ h * scalarRms volume (parabolicCylinder d 1) f :=
    fun f h hf r hr => scalarRms_parabolicCylinder_homogeneous hf hr
  have hdil : ∀ j h, ∀ (l : ℝ) (z : Vec d × ℝ),
      parabolicPart (P j) h (l • z.1, l ^ 2 * z.2) = l ^ h * parabolicPart (P j) h z :=
    fun j h l z => parabolicPart_dilate (P j) h l z
  -- (3.54): `r_j^{-(k+1)} ‖u‖ → 0`, bounded
  obtain ⟨B, hB⟩ := hu54.bddAbove_range
  have hgB : ∀ j, (ρ j ^ (k + 1))⁻¹ * scalarRms volume (parabolicCylinder d (ρ j)) u ≤ B :=
    fun j => hB ⟨j, rfl⟩
  have hFu : ∀ j, caloricFlatness A (k + 1) u (ρ j) ≤
      scalarRms volume (parabolicCylinder d (ρ j)) u := fun j => by
    refine (ciInf_le (bddBelow_caloricFlatness A (k + 1) u (ρ j))
      (⟨0, zero_mem_caloricPolys A (k + 1)⟩ : caloricPolys A (k + 1))).trans (le_of_eq ?_)
    show scalarRms volume _ (fun z => u z - (0 : Vec d × ℝ → ℝ) z) = _
    simp only [Pi.zero_apply, sub_zero]
  have hpu : ∀ j, scalarRms volume (parabolicCylinder d (ρ j)) (evalSpaceTime (P j)) ≤
      2 * scalarRms volume (parabolicCylinder d (ρ j)) u := fun j => by
    have h := scalarRms_le_add_of_sub_gen (hmemu j) (hmemp j (ρ j))
    rw [(hP j).2.2] at h
    linarith [hFu j]
  -- `N_h(j) = ‖(π_h - π_{h-1}) p_j‖_{L̲²(Q_{r_j})}`
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ → ℕ → ℝ,
      N = fun h j => scalarRms volume (parabolicCylinder d (ρ j)) (parabolicPart (P j) h) :=
    ⟨_, rfl⟩
  have hN : ∀ h j, N h j = scalarRms volume (parabolicCylinder d (ρ j)) (parabolicPart (P j) h) :=
    fun h j => by rw [hNdef]
  have hN0 : ∀ h j, 0 ≤ N h j := fun h j => by rw [hN]; exact Real.sqrt_nonneg _
  have hNp : ∀ h j, h ≤ k + 1 → N h j ≤
      C27' * scalarRms volume (parabolicCylinder d (ρ j)) (evalSpaceTime (P j)) := fun h j hh => by
    have h2 := (h27' A hAs hbA (P j) (hP j).1 (hP j).2.1 (ρ j) (hρ0 j)).2
    refine le_trans ?_ h2
    rw [hN]
    exact Finset.single_le_sum (f := fun m => scalarRms volume (parabolicCylinder d (ρ j))
      (parabolicPart (P j) m)) (fun m _ => Real.sqrt_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hh))
  -- the sums `ω_h(m)` and `ω(m)`
  set ϑ := θ ^ (k + 1) * t with hϑ
  have hϑ0 : 0 < ϑ := mul_pos hT ht0
  have hNs : ∀ h m, h ≤ k + 1 → Summable (fun i => ϑ ^ i * N h (i + m)) := fun h m hh => by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (pow_nonneg hϑ0.le _) (hN0 _ _))
      (fun i => ?_) (hgeo.mul_left (2 * C27' * B * ρ m ^ (k + 1)))
    have h1 := (hNp h (i + m) hh).trans (mul_le_mul_of_nonneg_left (hpu (i + m)) hC27')
    have h2 : scalarRms volume (parabolicCylinder d (ρ (i + m))) u ≤ B * ρ (i + m) ^ (k + 1) := by
      have := hgB (i + m)
      rwa [inv_mul_le_iff₀ (pow_pos (hρ0 _) _), mul_comm] at this
    have e : ϑ ^ i * ρ (i + m) ^ (k + 1) = t ^ i * ρ m ^ (k + 1) := by
      rw [hϑ, mul_pow, ← hρim i m, mul_pow, ← pow_mul, ← pow_mul, mul_comm (k + 1) i]
      ring
    calc ϑ ^ i * N h (i + m) ≤ ϑ ^ i * (C27' * (2 * (B * ρ (i + m) ^ (k + 1)))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2 (by norm_num)) hC27')) (pow_nonneg hϑ0.le _)
      _ = 2 * C27' * B * (ϑ ^ i * ρ (i + m) ^ (k + 1)) := by ring
      _ = 2 * C27' * B * ρ m ^ (k + 1) * t ^ i := by rw [e]; ring
  obtain ⟨ωh, hωhdef⟩ : ∃ ωh : ℕ → ℕ → ℝ, ωh = fun h m => ∑' i, ϑ ^ i * N h (i + m) := ⟨_, rfl⟩
  have hωh : ∀ h m, ωh h m = ∑' i, ϑ ^ i * N h (i + m) := fun h m => by rw [hωhdef]
  have hωh0 : ∀ h m, 0 ≤ ωh h m := fun h m => by
    rw [hωh]; exact tsum_nonneg fun i => mul_nonneg (pow_nonneg hϑ0.le _) (hN0 _ _)
  -- `ω_h(m) = N_h(m) + θ^{k+1+δ} ω_h(m+1)`
  have hωrec : ∀ h m, h ≤ k + 1 → ωh h m = N h m + ϑ * ωh h (m + 1) := fun h m hh => by
    rw [hωh, hωh, (hNs h m hh).tsum_eq_zero_add, ← tsum_mul_left]
    simp only [pow_zero, one_mul, zero_add]
    congr 1
    refine tsum_congr fun i => ?_
    rw [show i + 1 + m = i + (m + 1) by ring, pow_succ]
    ring
  have hNω : ∀ h m, h ≤ k + 1 → N h m ≤ ωh h m := fun h m hh => by
    rw [hωrec h m hh]; linarith [mul_nonneg hϑ0.le (hωh0 h (m + 1))]
  set ω : ℕ → ℝ := fun m => ∑ h ∈ Finset.range (k + 1), ωh h m with hωdef
  have hω0 : ∀ m, 0 ≤ ω m := fun m => Finset.sum_nonneg fun h _ => hωh0 h m
  -- (3.65)
  have h365 : ∀ m, ϑ * ω (m + 1) ≤ ω m := fun m => by
    simp only [hωdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => ?_
    have hh' : h ≤ k + 1 := by have := Finset.mem_range.1 hh; omega
    rw [hωrec h m hh']; linarith [hN0 h m]
  have h365i : ∀ i m, ϑ ^ i * ω (i + m) ≤ ω m := fun i m => by
    induction i with
    | zero => simp
    | succ i ih =>
      have := h365 (i + m)
      rw [show i + 1 + m = i + m + 1 by ring, pow_succ]
      nlinarith [pow_nonneg hϑ0.le i, hω0 (i + m + 1)]
  -- the quantities of Steps 1-2
  set K := caloric360Constant d k Cp θ C₅ with hKdef
  have hK0 : 0 ≤ K := by rw [hKdef, caloric360Constant]; positivity
  set C56 := C₅ * (θ ^ (k + 1))⁻¹ with hC56
  have hC560 : 0 ≤ C56 := by positivity
  obtain ⟨E, hEdef⟩ : ∃ E : ℕ → ℝ,
      E = fun j => (ρ j ^ (k + 1))⁻¹ * caloricFlatness A (k + 1) u (ρ j) := ⟨_, rfl⟩
  obtain ⟨a', hadef⟩ : ∃ a' : ℕ → ℝ, a' = fun j => ρ j ^ (-((k : ℝ) + 1 + δ)) *
      scalarRms volume (parabolicCylinder d (ρ j)) (evalSpaceTime (P j)) := ⟨_, rfl⟩
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ → ℝ, b = fun j => ρ j ^ (-((k : ℝ) + 1 + δ)) *
      scalarRms volume (parabolicCylinder d (ρ j))
        (fun z => ∑ l ∈ Finset.range (k + 1), parabolicPart (P j) l z) := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ → ℝ,
      D = fun j => scalarRms volume (parabolicCylinder d 1) (parabolicPart (P j) (k + 1)) :=
    ⟨_, rfl⟩
  have hEs' : Summable E := by rw [hEdef]; exact hEs
  have hbs' : Summable b := by rw [hbdef]; exact hbs
  have h357' : ∀ m, ∑' i, E (i + m) ≤ 2 * C56 * ∑' i, a' (i + (m + 1)) := fun m => by
    rw [hEdef, hadef]; exact h357 m
  have h360' : ∀ m, D m ≤ 2 * K * ∑' i, b (i + m) := fun m => by
    rw [hDdef, hbdef]; exact h360 m
  have hD0 : ∀ j, 0 ≤ D j := fun j => by rw [hDdef]; exact Real.sqrt_nonneg _
  have hE0 : ∀ j, 0 ≤ E j := fun j => by
    rw [hEdef]
    exact mul_nonneg (inv_nonneg.2 (pow_pos (hρ0 j) _).le)
      (by rw [← (hP j).2.2]; exact Real.sqrt_nonneg _)
  have hcoef : ∀ j, ρ j ^ (-((k : ℝ) + 1 + δ)) = (ρ j ^ (k + 1))⁻¹ * ρ j ^ (-δ) := fun j =>
    rpow_neg_natSucc_add (hρ0 j) k δ
  have ha0 : ∀ j, 0 ≤ a' j := fun j => by
    rw [hadef]; exact mul_nonneg (Real.rpow_nonneg (hρ0 j).le _) (Real.sqrt_nonneg _)
  have hb0 : ∀ j, 0 ≤ b j := fun j => by
    rw [hbdef]; exact mul_nonneg (Real.rpow_nonneg (hρ0 j).le _) (Real.sqrt_nonneg _)
  have hsumle : ∀ (j : ℕ) (s : Finset ℕ) (r : ℝ), scalarRms volume (parabolicCylinder d r)
      (fun z => ∑ h ∈ s, parabolicPart (P j) h z) ≤
        ∑ h ∈ s, scalarRms volume (parabolicCylinder d r) (parabolicPart (P j) h) :=
    fun j s r => by
      have h := scalarRms_finset_sum_le_gen (μ := volume) (U := parabolicCylinder d r) s
        (fun h => hmempart j h r) (fun _ => (1 : ℝ))
      simp only [one_mul, abs_one] at h
      exact h
  have hmemπ : ∀ j r, MemLp (fun z => ∑ h ∈ Finset.range (k + 1), parabolicPart (P j) h z) 2
      (volume.restrict (parabolicCylinder d r)) := fun j r =>
    memLp_finsetSum _ fun h _ => hmempart j h r
  have hpsplit : ∀ j, evalSpaceTime (P j) = fun z =>
      (∑ h ∈ Finset.range (k + 1), parabolicPart (P j) h z) + parabolicPart (P j) (k + 1) z :=
    fun j => funext fun z => by
      rw [evalSpaceTime_eq_sum_parabolicPart (hP j).1 z, Finset.sum_range_succ _ (k + 1)]
  have htop : ∀ j r, 0 < r → scalarRms volume (parabolicCylinder d r) (parabolicPart (P j) (k + 1))
      = r ^ (k + 1) * D j := fun j r hr => by
    rw [hhom _ _ (hdil j (k + 1)) r hr, hDdef]
  -- `‖π_k p_j‖ ≤ ∑_h N_h(j)` and `‖p_j‖ ≤ ‖π_k p_j‖ + ‖(π_{k+1} - π_k) p_j‖`
  have hab : ∀ j, a' j ≤ b j + ρ j ^ (-δ) * D j := fun j => by
    have h := scalarRms_add_le_of_memLp (hmemπ j (ρ j)) (hmempart j (k + 1) (ρ j))
    rw [← hpsplit j, htop j _ (hρ0 j)] at h
    rw [hadef, hbdef]
    simp only []
    rw [hcoef]
    have hc0 : 0 ≤ (ρ j ^ (k + 1))⁻¹ * ρ j ^ (-δ) :=
      mul_nonneg (inv_nonneg.2 (pow_pos (hρ0 j) _).le) (hρδ0 j)
    have hS := (pow_pos (hρ0 j) (k + 1)).ne'
    calc (ρ j ^ (k + 1))⁻¹ * ρ j ^ (-δ) *
          scalarRms volume (parabolicCylinder d (ρ j)) (evalSpaceTime (P j))
        ≤ (ρ j ^ (k + 1))⁻¹ * ρ j ^ (-δ) * (scalarRms volume (parabolicCylinder d (ρ j))
            (fun z => ∑ h ∈ Finset.range (k + 1), parabolicPart (P j) h z) +
              ρ j ^ (k + 1) * D j) := mul_le_mul_of_nonneg_left h hc0
      _ = _ := by field_simp
  -- `b_{m+i} ≤ r_m^{-(k+1+δ)} θ^{(k+1+δ)i} ∑_h N_h(m+i)`, and the tail of `b` by `ω(m)`
  have hcoefi : ∀ i m, (ρ (i + m) ^ (k + 1))⁻¹ * ρ (i + m) ^ (-δ) =
      (ρ m ^ (k + 1))⁻¹ * ρ m ^ (-δ) * ϑ ^ i := fun i m => by
    have h1 : ρ (i + m) ^ (k + 1) * (θ ^ (k + 1)) ^ i = ρ m ^ (k + 1) := by
      rw [← hρim i m, mul_pow, ← pow_mul, ← pow_mul, mul_comm (k + 1) i]
    have hS := (pow_pos (hρ0 (i + m)) (k + 1)).ne'
    have hS' := (pow_pos (hρ0 m) (k + 1)).ne'
    rw [hρδ, hρδ, ← h1, hϑ, mul_pow, pow_add]
    field_simp
    ring
  have hNs' : ∀ m, Summable (fun i => ∑ h ∈ Finset.range (k + 1), ϑ ^ i * N h (i + m)) :=
    fun m => summable_sum fun h hh => hNs h m (by have := Finset.mem_range.1 hh; omega)
  have hbtail : ∀ m, ∑' i, b (i + m) ≤ (ρ m ^ (k + 1))⁻¹ * ρ m ^ (-δ) * ω m := fun m => by
    have hle : ∀ i, b (i + m) ≤ (ρ m ^ (k + 1))⁻¹ * ρ m ^ (-δ) *
        ∑ h ∈ Finset.range (k + 1), ϑ ^ i * N h (i + m) := fun i => by
      rw [hbdef]
      simp only []
      rw [hcoef, hcoefi, ← Finset.mul_sum, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hϑ0.le _))
        (mul_nonneg (inv_nonneg.2 (pow_pos (hρ0 m) _).le) (hρδ0 m))
      refine (hsumle (i + m) _ _).trans (le_of_eq ?_)
      simp only [hN]
    refine (Summable.tsum_le_tsum hle ((summable_nat_add_iff m).2 hbs')
      ((hNs' m).mul_left _)).trans (le_of_eq ?_)
    rw [tsum_mul_left, Summable.tsum_finsetSum fun h hh =>
      hNs h m (by have := Finset.mem_range.1 hh; omega)]
    simp only [hωdef, hωh]
  -- (3.61) and (3.64): `Ê_k(r_m) ≤ C r_m^{-(k+δ)} ω(m)`
  obtain ⟨BD, hBD⟩ := h358.bddAbove_range
  have hDB : ∀ j, D j ≤ BD := fun j => by rw [hDdef]; exact hBD ⟨j, rfl⟩
  have hρDs : Summable (fun j => ρ j ^ (-δ) * D j) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (hρδ0 j) (hD0 j)) (fun j => ?_)
      (hgeo.mul_left (r₀ ^ (-δ) * BD))
    rw [hρδ]
    have := hDB j
    nlinarith [mul_nonneg hr₀δ (pow_nonneg ht0.le j)]
  set Z := r₀ ^ (-δ) / (1 - t) with hZ
  have hZ0 : 0 ≤ Z := div_nonneg hr₀δ (by linarith)
  have hEm : ∀ m, E m ≤ 2 * C56 * (1 + 2 * K * Z) * ∑' i, b (i + m) := fun m => by
    have h1 : E m ≤ ∑' i, E (i + m) := by
      have := ((summable_nat_add_iff m).2 hEs').le_tsum 0 (fun j _ => hE0 _)
      simpa only [zero_add] using this
    have hBt : ∀ j, ∑' i, b (i + (j + m)) ≤ ∑' i, b (i + m) := fun j => by
      rw [add_comm j m]; exact tsum_nat_add_add_le hb0 hbs' m j
    have h2 : ∑' i, a' (i + (m + 1)) ≤ ∑' i, b (i + m) + 2 * K * Z * ∑' i, b (i + m) := by
      have hs1 := (summable_nat_add_iff (m + 1)).2 hbs'
      have hs2 := (summable_nat_add_iff (m + 1)).2 hρDs
      refine (Summable.tsum_le_tsum (fun i => hab (i + (m + 1)))
        ((summable_nat_add_iff (m + 1)).2 (Summable.of_nonneg_of_le ha0 hab (hbs'.add hρDs)))
        (hs1.add hs2)).trans ?_
      rw [Summable.tsum_add hs1 hs2]
      refine add_le_add ?_ ?_
      · have := tsum_nat_add_add_le hb0 hbs' m 1
        simpa only [add_comm 1 m] using this
      · have hle : ∀ i, ρ (i + (m + 1)) ^ (-δ) * D (i + (m + 1)) ≤
            2 * K * (∑' j, b (j + m)) * (r₀ ^ (-δ) * t ^ i) := fun i => by
          rw [hρδ]
          have hBi : ∑' j, b (j + (i + (m + 1))) ≤ ∑' j, b (j + m) := by
            have := hBt (i + 1)
            rwa [show i + 1 + m = i + (m + 1) by ring] at this
          have hD : D (i + (m + 1)) ≤ 2 * K * ∑' j, b (j + m) :=
            (h360' (i + (m + 1))).trans (mul_le_mul_of_nonneg_left hBi (by linarith))
          have ht : t ^ (i + (m + 1)) ≤ t ^ i := pow_le_pow_of_le_one ht0.le ht1.le (by omega)
          have hBm : 0 ≤ ∑' i, b (i + m) := tsum_nonneg fun i => hb0 _
          calc r₀ ^ (-δ) * t ^ (i + (m + 1)) * D (i + (m + 1))
              ≤ r₀ ^ (-δ) * t ^ i * (2 * K * ∑' i, b (i + m)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left ht hr₀δ) hD (hD0 _)
                  (mul_nonneg hr₀δ (pow_nonneg ht0.le _))
            _ = _ := by ring
        refine (Summable.tsum_le_tsum hle hs2 ((hgeo.mul_left (r₀ ^ (-δ))).mul_left _)).trans
          (le_of_eq ?_)
        rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one ht0.le ht1, hZ]
        ring
    calc E m ≤ 2 * C56 * ∑' i, a' (i + (m + 1)) := h1.trans (h357' m)
      _ ≤ 2 * C56 * (∑' i, b (i + m) + 2 * K * Z * ∑' i, b (i + m)) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = _ := by ring
  obtain ⟨Ehat, hEhatdef⟩ : ∃ Ehat : ℕ → ℝ, Ehat = fun j => (ρ j ^ k)⁻¹ *
      scalarRms volume (parabolicCylinder d (ρ j))
        (fun z => u z - ∑ h ∈ Finset.range (k + 1), parabolicPart (P j) h z) := ⟨_, rfl⟩
  have hEhat0 : ∀ j, 0 ≤ Ehat j := fun j => by
    rw [hEhatdef]; exact mul_nonneg (inv_nonneg.2 (pow_pos (hρ0 j) _).le) (Real.sqrt_nonneg _)
  set Cω := 2 * C56 * (1 + 2 * K * Z) + 2 * K with hCω
  have hCω0 : 0 ≤ Cω := by positivity
  have h364 : ∀ m, Ehat m ≤ Cω * (ρ m ^ k)⁻¹ * ρ m ^ (-δ) * ω m := fun m => by
    -- `‖u - π_k p_m‖ ≤ ‖u - p_m‖ + ‖(π_{k+1} - π_k) p_m‖`
    have h1 : scalarRms volume (parabolicCylinder d (ρ m))
        (fun z => u z - ∑ h ∈ Finset.range (k + 1), parabolicPart (P m) h z) ≤
          caloricFlatness A (k + 1) u (ρ m) + ρ m ^ (k + 1) * D m := by
      have h := scalarRms_add_le_of_memLp (f := fun z => u z - evalSpaceTime (P m) z)
        (g := parabolicPart (P m) (k + 1)) ((hmemu m).sub (hmemp m (ρ m)))
        (hmempart m (k + 1) (ρ m))
      rw [(hP m).2.2, htop m _ (hρ0 m)] at h
      refine le_of_eq_of_le ?_ h
      congr 1
      funext z
      rw [hpsplit m]
      ring
    have hS := (pow_pos (hρ0 m) k).ne'
    have hρm := hρ0 m
    have hE : E m = (ρ m ^ (k + 1))⁻¹ * caloricFlatness A (k + 1) u (ρ m) := by rw [hEdef]
    have h2 : Ehat m ≤ ρ m * (E m + D m) := by
      rw [hEhatdef, hE]
      simp only []
      calc (ρ m ^ k)⁻¹ * scalarRms volume (parabolicCylinder d (ρ m))
            (fun z => u z - ∑ h ∈ Finset.range (k + 1), parabolicPart (P m) h z)
          ≤ (ρ m ^ k)⁻¹ * (caloricFlatness A (k + 1) u (ρ m) + ρ m ^ (k + 1) * D m) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (pow_pos hρm _).le)
        _ = _ := by field_simp; ring
    have h3 : E m + D m ≤ Cω * ((ρ m ^ (k + 1))⁻¹ * ρ m ^ (-δ) * ω m) := by
      have := hEm m
      have h4 := (h360' m).trans (mul_le_mul_of_nonneg_left (hbtail m) (by linarith))
      have h5 := mul_le_mul_of_nonneg_left (hbtail m)
        (by positivity : (0 : ℝ) ≤ 2 * C56 * (1 + 2 * K * Z))
      rw [hCω]
      nlinarith
    calc Ehat m ≤ ρ m * (Cω * ((ρ m ^ (k + 1))⁻¹ * ρ m ^ (-δ) * ω m)) :=
          h2.trans (mul_le_mul_of_nonneg_left h3 hρm.le)
      _ = Cω * (ρ m ^ k)⁻¹ * ρ m ^ (-δ) * ω m := by
          rw [pow_succ]; field_simp
  have hErms : ∀ j, scalarRms volume (parabolicCylinder d (ρ j))
      (fun z => u z - ∑ h ∈ Finset.range (k + 1), parabolicPart (P j) h z) = ρ j ^ k * Ehat j :=
    fun j => by
      have := (pow_pos (hρ0 j) k).ne'
      rw [hEhatdef]; field_simp
  -- `‖(π_h - π_{h-1})(p_j - p_{j+1})‖ ≤ C ‖π_k (p_j - p_{j+1})‖`
  -- `≤ C (r_j^k Ê_j + r_{j+1}^k Ê_{j+1})`
  set s := Real.sqrt ((1 / θ) ^ (d + 2)) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hdiff : ∀ h j, h ≤ k → scalarRms volume (parabolicCylinder d (ρ j))
      (fun z => parabolicPart (P j) h z - parabolicPart (P (j + 1)) h z) ≤
        C27 * (ρ j ^ k * Ehat j + s * (ρ (j + 1) ^ k * Ehat (j + 1))) := fun h j hh => by
    have hdeg : parabolicDegree (P j - P (j + 1)) ≤ k + 1 :=
      parabolicDegree_sub_le (hP j).1 (hP (j + 1)).1
    have he : evalSpaceTime (P j - P (j + 1)) =
        fun z => evalSpaceTime (P j) z - evalSpaceTime (P (j + 1)) z :=
      funext fun z => by simp only [evalSpaceTime, map_sub]
    have hmem : evalSpaceTime (P j - P (j + 1)) ∈ caloricPolys A (k + 1) := by
      rw [he]; exact sub_mem_caloricPolys (hP j).2.1 (hP (j + 1)).2.1
    have hRmem := evalSpaceTime_parabolicTruncPoly_mem hdeg hmem
    have hpartR : ∀ h', h' ≤ k → parabolicPart (parabolicTruncPoly (P j - P (j + 1)) k) h' =
        fun z => parabolicPart (P j) h' z - parabolicPart (P (j + 1)) h' z := fun h' hh' =>
      funext fun z => by
        rw [parabolicPart_parabolicTruncPoly _ hh',
          parabolicPart_sub (hP j).1 (hP (j + 1)).1 (by omega)]
    have hevalR : evalSpaceTime (parabolicTruncPoly (P j - P (j + 1)) k) =
        fun z => (u z - ∑ h ∈ Finset.range (k + 1), parabolicPart (P (j + 1)) h z) -
          (u z - ∑ h ∈ Finset.range (k + 1), parabolicPart (P j) h z) := funext fun z => by
      rw [evalSpaceTime_parabolicTruncPoly]
      have : ∑ h ∈ Finset.range (k + 1), parabolicPart (P j - P (j + 1)) h z =
          ∑ h ∈ Finset.range (k + 1), (parabolicPart (P j) h z - parabolicPart (P (j + 1)) h z) :=
        Finset.sum_congr rfl fun h hh => parabolicPart_sub (hP j).1 (hP (j + 1)).1
          (by have := Finset.mem_range.1 hh; omega) z
      rw [this, Finset.sum_sub_distrib]
      ring
    have h1 := (h27 A hAs hbA _ (parabolicDegree_parabolicTruncPoly_le _ k) hRmem (ρ j)
      (hρ0 j)).2
    have h2 : scalarRms volume (parabolicCylinder d (ρ j))
        (parabolicPart (parabolicTruncPoly (P j - P (j + 1)) k) h) ≤
          ∑ m ∈ Finset.range (k + 1), scalarRms volume (parabolicCylinder d (ρ j))
            (parabolicPart (parabolicTruncPoly (P j - P (j + 1)) k) m) :=
      Finset.single_le_sum (f := fun m => scalarRms volume (parabolicCylinder d (ρ j))
        (parabolicPart (parabolicTruncPoly (P j - P (j + 1)) k) m))
        (fun m _ => Real.sqrt_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hh))
    rw [hpartR h hh] at h2
    refine h2.trans (h1.trans (mul_le_mul_of_nonneg_left ?_ hC27))
    rw [hevalR]
    have hA := scalarRms_sub_le_of_memLp
      (f := fun z => u z - ∑ h ∈ Finset.range (k + 1), parabolicPart (P (j + 1)) h z)
      (g := fun z => u z - ∑ h ∈ Finset.range (k + 1), parabolicPart (P j) h z)
      ((hmemu j).sub (hmemπ (j + 1) (ρ j)))
      ((hmemu j).sub (hmemπ j (ρ j)))
    have hv := scalarRms_parabolicCylinder_le
      (f := fun z => u z - ∑ h ∈ Finset.range (k + 1), parabolicPart (P (j + 1)) h z)
      (hρ0 j) (hρmono j) ((hmemu (j + 1)).sub (hmemπ (j + 1) _))
    rw [hratio, hErms] at hv
    rw [← hs] at hv
    have := hErms j
    linarith
  -- `r_j^k Ê_j ≤ C r_j^{-δ} ω(j)`, and with (3.65) in terms of `ω(m)`, `j = i + m`
  have hEω : ∀ j, ρ j ^ k * Ehat j ≤ Cω * (r₀ ^ (-δ) * t ^ j) * ω j := fun j => by
    have := (pow_pos (hρ0 j) k).ne'
    have h := mul_le_mul_of_nonneg_left (h364 j) (pow_pos (hρ0 j) k).le
    rw [← hρδ]
    refine h.trans (le_of_eq ?_)
    field_simp
  have hϑinv : ∀ i, ϑ ^ i * (ϑ ^ i)⁻¹ = 1 := fun i => mul_inv_cancel₀ (pow_pos hϑ0 i).ne'
  have hωi : ∀ i m, ω (i + m) ≤ (ϑ ^ i)⁻¹ * ω m := fun i m => by
    rw [le_inv_mul_iff₀ (pow_pos hϑ0 i)]; exact h365i i m
  set C66 := C27 * Cω * (1 + s * ϑ⁻¹) * r₀ ^ (-δ) with hC66
  have hC660 : 0 ≤ C66 := by positivity
  have hNstep : ∀ h i m, h ≤ k → ϑ ^ i * N h (i + (m + 1)) ≤
      (θ ^ h)⁻¹ * (ϑ ^ i * N h (i + m) + C66 * t ^ m * ω m * t ^ i) := fun h i m hh => by
    set j := i + m with hj
    have hjj : i + (m + 1) = j + 1 := by rw [hj]; ring
    rw [hjj]
    -- `N_h(j+1) = θ^{-h} ‖(π_h - π_{h-1}) p_{j+1}‖_{L̲²(Q_{r_j})}`
    have hN1 : N h (j + 1) = (θ ^ h)⁻¹ * scalarRms volume (parabolicCylinder d (ρ j))
        (parabolicPart (P (j + 1)) h) := by
      rw [hN, hhom _ _ (hdil (j + 1) h) _ (hρ0 _), hhom _ _ (hdil (j + 1) h) _ (hρ0 _),
        hρθ j, mul_pow]
      have := (pow_pos hθ0 h).ne'
      field_simp
    have hsplit := scalarRms_le_add_of_sub_gen (hmempart j h (ρ j)) (hmempart (j + 1) h (ρ j))
    have hd := hdiff h j hh
    have hE1 := hEω j
    have hE2 := hEω (j + 1)
    have hω1 : ω (j + 1) ≤ ϑ⁻¹ * ω j := by
      rw [le_inv_mul_iff₀ hϑ0]; exact h365 j
    have hωj := hωi i m
    rw [← hj] at hωj
    have ht1' : t ^ (j + 1) ≤ t ^ j := pow_le_pow_of_le_one ht0.le ht1.le (Nat.le_succ j)
    have hcj : 0 ≤ r₀ ^ (-δ) * t ^ j := mul_nonneg hr₀δ (pow_nonneg ht0.le _)
    -- `‖(π_h - π_{h-1})(p_j - p_{j+1})‖_{L̲²(Q_{r_j})} ≤ C₆₆ t^j ω(j)`, then `ω(j) ≤ ϑ^{-i} ω(m)`
    have hd' : scalarRms volume (parabolicCylinder d (ρ j))
        (fun z => parabolicPart (P j) h z - parabolicPart (P (j + 1)) h z) ≤
          C66 * t ^ j * ω j := by
      refine hd.trans ?_
      have h2 : ρ (j + 1) ^ k * Ehat (j + 1) ≤ Cω * (r₀ ^ (-δ) * t ^ j) * (ϑ⁻¹ * ω j) := by
        refine hE2.trans (mul_le_mul (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ht1' hr₀δ) hCω0) hω1 (hω0 _) (mul_nonneg hCω0 hcj))
      have h3 := mul_le_mul_of_nonneg_left h2 hs0
      have h4 := add_le_add hE1 h3
      calc C27 * (ρ j ^ k * Ehat j + s * (ρ (j + 1) ^ k * Ehat (j + 1)))
          ≤ C27 * (Cω * (r₀ ^ (-δ) * t ^ j) * ω j +
              s * (Cω * (r₀ ^ (-δ) * t ^ j) * (ϑ⁻¹ * ω j))) :=
            mul_le_mul_of_nonneg_left h4 hC27
        _ = C66 * t ^ j * ω j := by rw [hC66]; ring
    have hd'' : C66 * t ^ j * ω j ≤ C66 * t ^ j * ((ϑ ^ i)⁻¹ * ω m) :=
      mul_le_mul_of_nonneg_left hωj (mul_nonneg hC660 (pow_nonneg ht0.le _))
    have hθh : 0 ≤ (θ ^ h)⁻¹ := inv_nonneg.2 (pow_pos hθ0 h).le
    rw [hN1, hN h j]
    have key : scalarRms volume (parabolicCylinder d (ρ j)) (parabolicPart (P (j + 1)) h) ≤
        scalarRms volume (parabolicCylinder d (ρ j)) (parabolicPart (P j) h) +
          C66 * t ^ j * ((ϑ ^ i)⁻¹ * ω m) := by linarith
    calc ϑ ^ i * ((θ ^ h)⁻¹ * scalarRms volume (parabolicCylinder d (ρ j))
          (parabolicPart (P (j + 1)) h))
        ≤ ϑ ^ i * ((θ ^ h)⁻¹ * (scalarRms volume (parabolicCylinder d (ρ j))
            (parabolicPart (P j) h) + C66 * t ^ j * ((ϑ ^ i)⁻¹ * ω m))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left key hθh) (pow_nonneg hϑ0.le _)
      _ = (θ ^ h)⁻¹ * (ϑ ^ i * scalarRms volume (parabolicCylinder d (ρ j))
            (parabolicPart (P j) h) + C66 * t ^ j * ω m * (ϑ ^ i * (ϑ ^ i)⁻¹)) := by ring
      _ = _ := by rw [hϑinv, hj, pow_add]; ring
  -- (3.66)
  set C66' := C66 / (1 - t) with hC66'
  have hC66'0 : 0 ≤ C66' := div_nonneg hC660 (by linarith)
  have h366 : ∀ h m, h ≤ k →
      ωh h (m + 1) ≤ (θ ^ h)⁻¹ * ωh h m + (θ ^ h)⁻¹ * C66' * t ^ m * ω m :=
    fun h m hh => by
      rw [hωh, hωh]
      have hs1 := hNs h m (by omega)
      have hs2 : Summable (fun i => C66 * t ^ m * ω m * t ^ i) := hgeo.mul_left _
      refine (Summable.tsum_le_tsum (fun i => hNstep h i m hh) (hNs h (m + 1) (by omega))
        ((hs1.add hs2).mul_left _)).trans (le_of_eq ?_)
      rw [tsum_mul_left, Summable.tsum_add hs1 hs2, tsum_mul_left,
        tsum_geometric_of_lt_one ht0.le ht1, hC66']
      ring
  -- (3.67), (3.68), the reabsorption for `r_m^{δ-k} ω_h(m)`, `h ≤ k - 1`, and (3.69)
  obtain ⟨M, hM0, h368, X, hX⟩ := caloric_347_omega_bounds hθ0 hθ1 ht0 ht1 hθt hC66'0 hρ0 hρθ
    hρim hωh0 (fun m => rfl) h366
  have hθk0 : 0 ≤ (θ ^ k)⁻¹ := inv_nonneg.2 (pow_pos hθ0 k).le
  -- (3.64) with (3.68): `Ê_k(r_n) → 0`
  have hEhatM : ∀ n, Ehat n ≤ Cω * M * r₀ ^ (-δ) * t ^ n := fun n => by
    refine (h364 n).trans ?_
    rw [hρδ]
    have := h368 n
    calc Cω * (ρ n ^ k)⁻¹ * (r₀ ^ (-δ) * t ^ n) * ω n
        = Cω * (r₀ ^ (-δ) * t ^ n) * ((ρ n ^ k)⁻¹ * ω n) := by ring
      _ ≤ Cω * (r₀ ^ (-δ) * t ^ n) * M :=
          mul_le_mul_of_nonneg_left this (mul_nonneg hCω0 (mul_nonneg hr₀δ (pow_nonneg ht0.le _)))
      _ = _ := by ring
  have htpow := tendsto_pow_atTop_nhds_zero_of_lt_one ht0.le ht1
  have hlimE : Tendsto Ehat atTop (𝓝 0) := by
    have h := htpow.const_mul (Cω * M * r₀ ^ (-δ))
    rw [mul_zero] at h
    exact squeeze_zero hEhat0 hEhatM h
  -- (3.70) and (3.71): `(π_k - π_{k-1}) p_m → q`
  have hqmem : ∀ m, parabolicPart (P m) k ∈ homogeneousCaloric A k := fun m =>
    parabolicPart_mem_homogeneousCaloric (hP m).1 (hP m).2.1
  set Bq := C27 * (1 + s * (θ ^ k)⁻¹) * (Cω * M * r₀ ^ (-δ)) with hBq
  have hinc : ∀ m, scalarRms volume (parabolicCylinder d 1)
      (fun z => parabolicPart (P m) k z - parabolicPart (P (m + 1)) k z) ≤ Bq * t ^ m :=
    fun m => by
      have h := hdiff k m le_rfl
      rw [hhom _ k (fun l z => by rw [hdil, hdil]; ring) _ (hρ0 m)] at h
      have hρ1 : ρ (m + 1) ^ k = ρ m ^ k * (θ ^ k)⁻¹ := by
        rw [hρθ m, mul_pow]; field_simp
      rw [hρ1] at h
      have hpos := pow_pos (hρ0 m) k
      have h' : ρ m ^ k * scalarRms volume (parabolicCylinder d 1)
          (fun z => parabolicPart (P m) k z - parabolicPart (P (m + 1)) k z) ≤
            ρ m ^ k * (C27 * (Ehat m + s * ((θ ^ k)⁻¹ * Ehat (m + 1)))) :=
        h.trans (le_of_eq (by ring))
      refine (le_of_mul_le_mul_left h' hpos).trans ?_
      have h1 := hEhatM m
      have hc : 0 ≤ Cω * M * r₀ ^ (-δ) := mul_nonneg (mul_nonneg hCω0 hM0) hr₀δ
      have hp : t ^ (m + 1) ≤ t ^ m := pow_le_pow_of_le_one ht0.le ht1.le (Nat.le_succ m)
      have h2 : Ehat (m + 1) ≤ Cω * M * r₀ ^ (-δ) * t ^ m :=
        (hEhatM (m + 1)).trans (mul_le_mul_of_nonneg_left hp hc)
      have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hs0 hθk0)
      calc C27 * (Ehat m + s * ((θ ^ k)⁻¹ * Ehat (m + 1)))
          ≤ C27 * (Cω * M * r₀ ^ (-δ) * t ^ m +
              s * (θ ^ k)⁻¹ * (Cω * M * r₀ ^ (-δ) * t ^ m)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add h1 ?_) hC27
            rw [← mul_assoc]
            exact h3
        _ = Bq * t ^ m := by rw [hBq]; ring
  obtain ⟨Cl, hCl0, Q, hQ, hQlim⟩ := exists_limit_homogeneousCaloric A k hqmem ht1 hinc
  have hlimQ : Tendsto (fun m => scalarRms volume (parabolicCylinder d 1)
      (fun z => parabolicPart (P m) k z - Q z)) atTop (𝓝 0) := by
    have h := htpow.const_mul (Cl * Bq / (1 - t))
    rw [mul_zero] at h
    refine squeeze_zero (fun m => Real.sqrt_nonneg _) (fun m => (hQlim m).trans (le_of_eq ?_)) h
    ring
  have hlimc : Tendsto (fun m => (ρ m ^ k)⁻¹ * scalarRms volume (parabolicCylinder d (ρ m))
      (fun z => ∑ h ∈ Finset.range k, parabolicPart (P m) h z)) atTop (𝓝 0) := by
    have h := htpow.const_mul (∑ h ∈ Finset.range k, X h)
    rw [mul_zero] at h
    refine squeeze_zero (fun m => mul_nonneg (inv_nonneg.2 (pow_pos (hρ0 m) _).le)
      (Real.sqrt_nonneg _)) (fun m => ?_) h
    have hb1 := hsumle m (Finset.range k) (ρ m)
    have hb2 : ∑ h ∈ Finset.range k, scalarRms volume (parabolicCylinder d (ρ m))
        (parabolicPart (P m) h) ≤ ∑ h ∈ Finset.range k, ωh h m :=
      Finset.sum_le_sum fun h hh => by
        rw [← hN]; exact hNω h m (by have := Finset.mem_range.1 hh; omega)
    have hρm := inv_nonneg.2 (pow_pos (hρ0 m) k).le
    calc (ρ m ^ k)⁻¹ * scalarRms volume (parabolicCylinder d (ρ m))
          (fun z => ∑ h ∈ Finset.range k, parabolicPart (P m) h z)
        ≤ (ρ m ^ k)⁻¹ * ∑ h ∈ Finset.range k, ωh h m :=
          mul_le_mul_of_nonneg_left (hb1.trans hb2) hρm
      _ = ∑ h ∈ Finset.range k, (ρ m ^ k)⁻¹ * ωh h m := Finset.mul_sum _ _ _
      _ ≤ ∑ h ∈ Finset.range k, X h * t ^ m :=
          Finset.sum_le_sum fun h hh => hX h m (Finset.mem_range.1 hh)
      _ = (∑ h ∈ Finset.range k, X h) * t ^ m := (Finset.sum_mul _ _ _).symm
  refine ⟨P, Q, hQ, fun j => ⟨(hP j).1, (hP j).2.1⟩, ?_, hlimQ, hlimc⟩
  rw [hEhatdef] at hlimE
  exact hlimE

/-! ## Step 4 -/

theorem parabolicDegree_add_le {P Q : MvPolynomial (Option (Fin d)) ℝ} {k : ℕ}
    (hP : parabolicDegree P ≤ k) (hQ : parabolicDegree Q ≤ k) : parabolicDegree (P + Q) ≤ k := by
  unfold parabolicDegree at *
  rw [map_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le hP hQ)

/-- From the radii `r_j = θ^{-j} r₀` to all radii: if `r_j^{-k} ‖f‖_{L̲²(Q_{r_j})} → 0`, then
`r^{-k} ‖f‖_{L̲²(Q_r)} → 0` as `r → ∞`. For `θ r_j ≤ r ≤ r_j`, the volume factor of `Q_r ⊆ Q_{r_j}`
and `r^{-k} ≤ θ^{-k} r_j^{-k}` give a fixed constant. This is the passage from (3.70)-(3.71) along
`r_j` to the definition of `A_{k-1}(Q_∞)` in Step 4 (AKM 6497). -/
theorem tendsto_scalarRms_of_tendsto_geometric {f : Vec d × ℝ → ℝ} {k : ℕ} {θ r₀ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hr₀ : 0 < r₀)
    (hf : ∀ r : ℝ, 0 < r → MemLp f 2 (volume.restrict (parabolicCylinder d r)))
    (h : Tendsto (fun j : ℕ => ((r₀ / θ ^ j) ^ k)⁻¹ *
      scalarRms volume (parabolicCylinder d (r₀ / θ ^ j)) f) atTop (𝓝 0)) :
    Tendsto (fun r : ℝ => (r ^ k)⁻¹ * scalarRms volume (parabolicCylinder d r) f) atTop
      (𝓝 0) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ, ρ = fun j => r₀ / θ ^ j := ⟨_, rfl⟩
  have hρj : ∀ j, ρ j = r₀ / θ ^ j := fun j => by rw [hρ]
  simp only [← hρj] at h
  have hρ0 : ∀ j, 0 < ρ j := fun j => by rw [hρj]; exact div_pos hr₀ (pow_pos hθ0 j)
  have hρθ : ∀ j, ρ j = θ * ρ (j + 1) := fun j => by
    rw [hρj, hρj, pow_succ]
    field_simp
  have hρmono : StrictMono ρ := strictMono_nat_of_lt_succ fun j => by
    rw [hρθ j]; nlinarith [hρ0 (j + 1)]
  have hρtop : Tendsto ρ atTop atTop := by
    have h1 := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_inv₀ hθ0 |>.2 hθ1)).const_mul_atTop hr₀
    refine h1.congr fun j => ?_
    rw [hρj, inv_pow, div_eq_mul_inv]
  set c := (θ ^ k)⁻¹ * Real.sqrt ((1 / θ) ^ (d + 2)) with hc
  have hc0 : 0 ≤ c := mul_nonneg (inv_nonneg.2 (pow_pos hθ0 k).le) (Real.sqrt_nonneg _)
  have hg0 : ∀ j, 0 ≤ (ρ j ^ k)⁻¹ * scalarRms volume (parabolicCylinder d (ρ j)) f := fun j =>
    mul_nonneg (inv_nonneg.2 (pow_pos (hρ0 j) _).le) (Real.sqrt_nonneg _)
  rw [Metric.tendsto_atTop] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / (c + 1)) (div_pos hε (by linarith))
  refine ⟨ρ N, fun r hr => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le (hρ0 N) hr
  have hex : ∃ j, r ≤ ρ j := (hρtop.eventually (eventually_ge_atTop r)).exists
  classical
  set j := Nat.find hex with hjdef
  have hrj : r ≤ ρ j := Nat.find_spec hex
  have hjN : N ≤ j := by
    by_contra hlt
    have := hρmono (not_le.1 hlt)
    linarith
  have hθr : θ * ρ j ≤ r := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · have hN0 : N = 0 := by omega
      rw [h0]
      rw [hN0] at hr
      nlinarith [hρ0 0]
    · have hmin : ¬ r ≤ ρ (j - 1) := Nat.find_min hex (show j - 1 < j by omega)
      have h1 := hρθ (j - 1)
      rw [Nat.sub_add_cancel hpos] at h1
      linarith [not_le.1 hmin]
  -- `r^{-k} ‖f‖_{Q_r} ≤ c r_j^{-k} ‖f‖_{Q_{r_j}}`
  have hv := scalarRms_parabolicCylinder_le hr0 hrj (hf _ (hρ0 j))
  have hratio : Real.sqrt ((ρ j / r) ^ (d + 2)) ≤ Real.sqrt ((1 / θ) ^ (d + 2)) := by
    refine Real.sqrt_le_sqrt (pow_le_pow_left₀ (div_pos (hρ0 j) hr0).le ?_ _)
    rw [div_le_div_iff₀ hr0 hθ0]
    linarith
  have hpow : (r ^ k)⁻¹ ≤ (θ ^ k)⁻¹ * (ρ j ^ k)⁻¹ := by
    rw [← mul_inv, ← mul_pow]
    exact inv_anti₀ (pow_pos (mul_pos hθ0 (hρ0 j)) k)
      (pow_le_pow_left₀ (mul_pos hθ0 (hρ0 j)).le hθr k)
  have hbound : (r ^ k)⁻¹ * scalarRms volume (parabolicCylinder d r) f ≤
      c * ((ρ j ^ k)⁻¹ * scalarRms volume (parabolicCylinder d (ρ j)) f) := by
    have hs0 := Real.sqrt_nonneg ((1 / θ) ^ (d + 2))
    have hf0 : 0 ≤ scalarRms volume (parabolicCylinder d (ρ j)) f := Real.sqrt_nonneg _
    calc (r ^ k)⁻¹ * scalarRms volume (parabolicCylinder d r) f
        ≤ ((θ ^ k)⁻¹ * (ρ j ^ k)⁻¹) *
            (Real.sqrt ((1 / θ) ^ (d + 2)) * scalarRms volume (parabolicCylinder d (ρ j)) f) :=
          mul_le_mul hpow (hv.trans (mul_le_mul_of_nonneg_right hratio hf0))
            (Real.sqrt_nonneg _) (mul_nonneg (inv_nonneg.2 (pow_pos hθ0 k).le)
              (inv_nonneg.2 (pow_pos (hρ0 j) k).le))
      _ = _ := by rw [hc]; ring
  have hgj := hN j hjN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg0 j)] at hgj
  have hx : 0 ≤ (r ^ k)⁻¹ * scalarRms volume (parabolicCylinder d r) f :=
    mul_nonneg (inv_nonneg.2 (pow_pos hr0 _).le) (Real.sqrt_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hx]
  calc (r ^ k)⁻¹ * scalarRms volume (parabolicCylinder d r) f
      ≤ (c + 1) * ((ρ j ^ k)⁻¹ * scalarRms volume (parabolicCylinder d (ρ j)) f) :=
        hbound.trans (mul_le_mul_of_nonneg_right (by linarith) (hg0 j))
    _ < (c + 1) * (ε / (c + 1)) := mul_lt_mul_of_pos_left hgj (by linarith)
    _ = ε := by field_simp

/-- **The implication (3.47) for Theorem 8.12, by the print** (AKM 6157-6522, with cylinders):
`(i)_{k-1}` and `(ii)_k` imply `(i)_k`. For one coefficient field `a`, the parabolic (3.51) at the
degree `k + 1` above `r₀` (`H50`), `r₀` large ((3.55) and (3.59)), `(i)_{k-1}` and `(ii)_k` above
`r₀`: every `u ∈ A_k(Q_∞)` has some `p ∈ Ā_k` with `‖u - p‖_{L̲²(Q_s)} ≤ C s^{-δ} ‖p‖_{L̲²(Q_s)}`
for every `s ≥ r₀`.

Step 4 of the print: Steps 1-3 (`caloric_347_step3`) give `q`; `(ii)_k` gives `φ_q`; the triangle
inequality with (3.70), (3.71), (3.68) and (3.69) gives `r_j^{-k} ‖u - φ_q‖_{L̲²(Q_{r_j})} → 0`, so
`u - φ_q ∈ A_{k-1}(Q_∞)` (along all radii by `tendsto_scalarRms_of_tendsto_geometric`); `(i)_{k-1}`
gives `q̃`; `p = q + q̃`, and the triangle inequality with (3.27). The constant is
`C₂ C₂₇ + C₁ (1 + C₂₇)`, `C₂₇` that of (3.27). -/
theorem caloric_implication_347 (d : ℕ) {Λ' : ℝ} (hΛ' : 1 ≤ Λ') (k : ℕ) (hk : 1 ≤ k) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧ ∃ C₂₇ : ℝ, 0 ≤ C₂₇ ∧ ∀ {Λ : ℝ} (a : CoefficientField d Λ) (A : Mat d),
      A.transpose = A → HomogenizedMatrixBounds A Λ' → ∀ (θ C₅ δ r₀ C₁ C₂ : ℝ), 0 < θ → θ < 1 →
      0 ≤ C₅ → 0 < δ → δ < 1 → 0 < r₀ → 0 ≤ C₁ → 0 ≤ C₂ →
      (∀ r : ℝ, r₀ ≤ r → ∀ v, IsCaloricCylinder a r v →
        caloricFlatness A (k + 1) v (θ * r) ≤
          1 / 4 * θ ^ (((k + 1 : ℕ) : ℝ) + 1 - δ / 2) * caloricFlatness A (k + 1) v r +
            C₅ * r ^ (-δ) * scalarRms volume (parabolicCylinder d r) v) →
      C₅ * (θ ^ (k + 1))⁻¹ * r₀ ^ (-δ) ≤ 1 / 4 →
      caloric360Constant d k Cp θ C₅ * (r₀ ^ (-δ) / (1 - θ ^ δ)) ≤ 1 / 2 →
      (∀ φ ∈ caloricGrowthSpace a (k - 1), ∃ p ∈ caloricPolys A (k - 1), ∀ s : ℝ, r₀ ≤ s →
        scalarRms volume (parabolicCylinder d s) (fun z => φ z - p z) ≤
          C₁ * s ^ (-δ) * scalarRms volume (parabolicCylinder d s) p) →
      (∀ p ∈ caloricPolys A k, ∃ φ ∈ caloricGrowthSpace a k, ∀ s : ℝ, r₀ ≤ s →
        scalarRms volume (parabolicCylinder d s) (fun z => φ z - p z) ≤
          C₂ * s ^ (-δ) * scalarRms volume (parabolicCylinder d s) p) →
      ∀ u ∈ caloricGrowthSpace a k, ∃ p ∈ caloricPolys A k, ∀ s : ℝ, r₀ ≤ s →
        scalarRms volume (parabolicCylinder d s) (fun z => u z - p z) ≤
          (C₂ * C₂₇ + C₁ * (1 + C₂₇)) * s ^ (-δ) *
            scalarRms volume (parabolicCylinder d s) p := by
  obtain ⟨Cp, hCp0, hS3⟩ := caloric_347_step3 d hΛ' k
  obtain ⟨C₂₇, hC₂₇, h27⟩ := caloric_equation_3_27 d hΛ' k
  refine ⟨Cp, hCp0, C₂₇, hC₂₇, ?_⟩
  intro Λ a A hAs hbA θ C₅ δ r₀ C₁ C₂ hθ0 hθ1 hC₅ hδ0 hδ1 hr₀ hC₁ hC₂ H50 hs55 hs59 Hi Hii u hu
  -- the radii `r_j = θ^{-j} r₀` and (3.54)
  have hρ0 : ∀ j : ℕ, 0 < r₀ / θ ^ j := fun j => div_pos hr₀ (pow_pos hθ0 j)
  have hρr₀ : ∀ j : ℕ, r₀ ≤ r₀ / θ ^ j := fun j =>
    (le_div_iff₀ (pow_pos hθ0 j)).2 (mul_le_of_le_one_right hr₀.le (pow_le_one₀ hθ0.le hθ1.le))
  have hρtop : Tendsto (fun j : ℕ => r₀ / θ ^ j) atTop atTop := by
    have h1 := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_inv₀ hθ0 |>.2 hθ1)).const_mul_atTop hr₀
    refine h1.congr fun j => ?_
    rw [inv_pow, div_eq_mul_inv]
  have hu54 : Tendsto (fun j : ℕ => ((r₀ / θ ^ j) ^ (k + 1))⁻¹ *
      scalarRms volume (parabolicCylinder d (r₀ / θ ^ j)) u) atTop (𝓝 0) := hu.2.comp hρtop
  obtain ⟨P, Q, hQ, -, hlimE, hlimQ, hlimc⟩ :=
    hS3 a A hAs hbA θ C₅ δ r₀ hθ0 hθ1 hC₅ hδ0 hδ1 hr₀ H50 hs55 hs59 u hu.1 hu54
  obtain ⟨⟨PQ, hPQdeg, hPQ⟩, -⟩ := hQ.1
  have hQe : Q = evalSpaceTime PQ := funext hPQ
  have hmemQ : ∀ r, MemLp Q 2 (volume.restrict (parabolicCylinder d r)) := fun r => by
    rw [hQe]; exact memLp_parabolicCylinder_evalSpaceTime _ _
  -- `(ii)_k` for `q`
  obtain ⟨φq, hφq, hφqQ⟩ := Hii Q hQ.1
  -- `r_j^{-k} ‖u - φ_q‖_{L̲²(Q_{r_j})} → 0`
  have hlim4 : Tendsto (fun j : ℕ => C₂ * scalarRms volume (parabolicCylinder d 1) Q *
      (r₀ / θ ^ j) ^ (-δ)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hδ0).comp hρtop).const_mul
      (C₂ * scalarRms volume (parabolicCylinder d 1) Q)
    rw [mul_zero] at h
    exact h
  have hsum := ((hlimE.add hlimQ).add hlimc).add hlim4
  simp only [add_zero] at hsum
  have hmemu : ∀ r, 0 < r → MemLp u 2 (volume.restrict (parabolicCylinder d r)) := fun r hr =>
    (hu.1 r hr).memLp
  have hmemφ : ∀ r, 0 < r → MemLp φq 2 (volume.restrict (parabolicCylinder d r)) := fun r hr =>
    (hφq.1 r hr).memLp
  have hmempart : ∀ j h r, MemLp (parabolicPart (P j) h) 2
      (volume.restrict (parabolicCylinder d r)) := fun j h r => memLp_parabolicPart _ _ _
  have hmemsum : ∀ j n r, MemLp (fun z => ∑ h ∈ Finset.range n, parabolicPart (P j) h z) 2
      (volume.restrict (parabolicCylinder d r)) := fun j n r =>
    memLp_finsetSum _ fun h _ => hmempart j h r
  have hstep4 : Tendsto (fun j : ℕ => ((r₀ / θ ^ j) ^ k)⁻¹ *
      scalarRms volume (parabolicCylinder d (r₀ / θ ^ j)) (fun z => u z - φq z)) atTop
        (𝓝 0) := by
    refine squeeze_zero (fun j => mul_nonneg (inv_nonneg.2 (pow_pos (hρ0 j) _).le)
      (Real.sqrt_nonneg _)) (fun j => ?_) hsum
    set ρ := r₀ / θ ^ j with hρ
    have hρp : 0 < ρ := hρ0 j
    have hρk := pow_pos hρp k
    -- `u - φ_q = (u - π_k p_j) + ((π_k - π_{k-1}) p_j - q) + π_{k-1} p_j - (φ_q - q)`
    have hsplit : (fun z => u z - φq z) = fun z =>
        ((u z - ∑ h ∈ Finset.range (k + 1), parabolicPart (P j) h z) +
          (parabolicPart (P j) k z - Q z) + ∑ h ∈ Finset.range k, parabolicPart (P j) h z) -
            (φq z - Q z) := funext fun z => by
      rw [Finset.sum_range_succ]; ring
    have m1 := (hmemu ρ hρp).sub (hmemsum j (k + 1) ρ)
    have m2 := (hmempart j k ρ).sub (hmemQ ρ)
    have m3 := hmemsum j k ρ
    have m4 := (hmemφ ρ hρp).sub (hmemQ ρ)
    have t1 := scalarRms_sub_le_of_memLp (f := fun z =>
        (u z - ∑ h ∈ Finset.range (k + 1), parabolicPart (P j) h z) +
          (parabolicPart (P j) k z - Q z) + ∑ h ∈ Finset.range k, parabolicPart (P j) h z)
      (g := fun z => φq z - Q z) ((m1.add m2).add m3) m4
    have t2 := scalarRms_add_le_of_memLp (f := fun z =>
        (u z - ∑ h ∈ Finset.range (k + 1), parabolicPart (P j) h z) +
          (parabolicPart (P j) k z - Q z))
      (g := fun z => ∑ h ∈ Finset.range k, parabolicPart (P j) h z) (m1.add m2) m3
    have t3 := scalarRms_add_le_of_memLp (f := fun z =>
        u z - ∑ h ∈ Finset.range (k + 1), parabolicPart (P j) h z)
      (g := fun z => parabolicPart (P j) k z - Q z) m1 m2
    -- the homogeneous terms, by scaling
    have hhomk : ∀ (l : ℝ) (z : Vec d × ℝ), parabolicPart (P j) k (l • z.1, l ^ 2 * z.2) -
        Q (l • z.1, l ^ 2 * z.2) = l ^ k * (parabolicPart (P j) k z - Q z) :=
      fun l z => by rw [parabolicPart_dilate, hQ.2]; ring
    have t4 := scalarRms_parabolicCylinder_homogeneous
      (f := fun z => parabolicPart (P j) k z - Q z) hhomk hρp
    have t5 := hφqQ ρ (hρr₀ j)
    have t6 := scalarRms_parabolicCylinder_homogeneous hQ.2 hρp
    rw [t6] at t5
    rw [← hsplit] at t1
    have hi : 0 ≤ (ρ ^ k)⁻¹ := inv_nonneg.2 hρk.le
    have e2 : (ρ ^ k)⁻¹ * (ρ ^ k * scalarRms volume (parabolicCylinder d 1)
        (fun z => parabolicPart (P j) k z - Q z)) =
          scalarRms volume (parabolicCylinder d 1) (fun z => parabolicPart (P j) k z - Q z) := by
      field_simp
    have e4 : (ρ ^ k)⁻¹ * (C₂ * ρ ^ (-δ) * (ρ ^ k * scalarRms volume (parabolicCylinder d 1) Q)) =
        C₂ * scalarRms volume (parabolicCylinder d 1) Q * ρ ^ (-δ) := by
      field_simp
    rw [t4] at t3
    have hall := mul_le_mul_of_nonneg_left (t1.trans (add_le_add (t2.trans
      (add_le_add t3 le_rfl)) t5)) hi
    refine hall.trans (le_of_eq ?_)
    rw [mul_add, mul_add, mul_add, e2, e4]
  -- `u - φ_q ∈ A_{k-1}(Q_∞)`
  have hmemA : (fun z => u z - φq z) ∈ caloricGrowthSpace a (k - 1) := by
    refine ⟨fun R hR => (hu.1 R hR).sub (hφq.1 R hR), ?_⟩
    rw [Nat.sub_add_cancel hk]
    exact tendsto_scalarRms_of_tendsto_geometric hθ0 hθ1 hr₀
      (fun r hr => (hmemu r hr).sub (hmemφ r hr)) hstep4
  -- `(i)_{k-1}` gives `q̃`, and `p = q + q̃`
  obtain ⟨qt, hqt, hqtb⟩ := Hi _ hmemA
  have hqtk := caloricPolys_mono A (Nat.sub_le k 1) hqt
  obtain ⟨⟨Pt, hPtdeg, hPt⟩, -⟩ := hqt
  have hqte : qt = evalSpaceTime Pt := funext hPt
  have hp : (fun z => Q z + qt z) ∈ caloricPolys A k :=
    add_mem_caloricPolys hQ.1 hqtk
  refine ⟨fun z => Q z + qt z, hp, fun s hs => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le hr₀ hs
  have hmemqt : MemLp qt 2 (volume.restrict (parabolicCylinder d s)) := by
    rw [hqte]; exact memLp_parabolicCylinder_evalSpaceTime _ _
  -- (3.27): `‖q‖ ≤ C₂₇ ‖p‖`, `q` the part of weight `k` of `p`
  have hdeg : parabolicDegree (PQ + Pt) ≤ k :=
    parabolicDegree_add_le hPQdeg (hPtdeg.trans (Nat.sub_le k 1))
  have hpe : evalSpaceTime (PQ + Pt) = fun z => Q z + qt z := funext fun z => by
    rw [hQe, hqte]; simp only [evalSpaceTime, map_add]
  have hpart : parabolicPart (PQ + Pt) k = Q := funext fun z => by
    have hhomPQ : ∀ (l : ℝ) (z : Vec d × ℝ), evalSpaceTime PQ (l • z.1, l ^ 2 * z.2) =
        l ^ k * evalSpaceTime PQ z := fun l z => by rw [← hQe]; exact hQ.2 l z
    rw [parabolicPart_add, parabolicPart_eq_of_homogeneous hPQdeg hhomPQ,
      parabolicPart_eq_zero_of_lt hPtdeg (by omega), add_zero, hQe]
  have h27s := (h27 A hAs hbA (PQ + Pt) hdeg (by rw [hpe]; exact hp) s hs0).2
  rw [hpe] at h27s
  have hQle : scalarRms volume (parabolicCylinder d s) Q ≤
      C₂₇ * scalarRms volume (parabolicCylinder d s) (fun z => Q z + qt z) := by
    refine le_trans ?_ h27s
    rw [← hpart]
    exact Finset.single_le_sum (f := fun m => scalarRms volume (parabolicCylinder d s)
      (parabolicPart (PQ + Pt) m)) (fun m _ => Real.sqrt_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_self k))
  have hqtle : scalarRms volume (parabolicCylinder d s) qt ≤
      scalarRms volume (parabolicCylinder d s) (fun z => Q z + qt z) +
        scalarRms volume (parabolicCylinder d s) Q := by
    have h := scalarRms_sub_le_of_memLp (f := fun z => Q z + qt z) (g := Q)
      ((hmemQ s).add hmemqt) (hmemQ s)
    refine le_of_eq_of_le ?_ h
    congr 1
    funext z
    ring
  -- the triangle inequality
  have hsplit : (fun z => u z - (Q z + qt z)) =
      fun z => (u z - φq z - qt z) + (φq z - Q z) := funext fun z => by ring
  have hT := scalarRms_add_le_of_memLp (f := fun z => u z - φq z - qt z)
    (g := fun z => φq z - Q z) (((hmemu s hs0).sub (hmemφ s hs0)).sub hmemqt)
    ((hmemφ s hs0).sub (hmemQ s))
  rw [← hsplit] at hT
  have h1 := hqtb s hs
  have h2 := hφqQ s hs
  have hδs : 0 ≤ s ^ (-δ) := Real.rpow_nonneg hs0.le _
  have hpn : 0 ≤ scalarRms volume (parabolicCylinder d s) (fun z => Q z + qt z) :=
    Real.sqrt_nonneg _
  have hQn : 0 ≤ scalarRms volume (parabolicCylinder d s) Q := Real.sqrt_nonneg _
  have h1' := mul_le_mul_of_nonneg_left (hqtle.trans (add_le_add le_rfl hQle))
    (mul_nonneg hC₁ hδs)
  have h2' := mul_le_mul_of_nonneg_left hQle (mul_nonneg hC₂ hδs)
  calc scalarRms volume (parabolicCylinder d s) (fun z => u z - (Q z + qt z))
      ≤ C₁ * s ^ (-δ) * scalarRms volume (parabolicCylinder d s) qt +
          C₂ * s ^ (-δ) * scalarRms volume (parabolicCylinder d s) Q :=
        hT.trans (add_le_add h1 h2)
    _ ≤ C₁ * s ^ (-δ) * (scalarRms volume (parabolicCylinder d s) (fun z => Q z + qt z) +
          C₂₇ * scalarRms volume (parabolicCylinder d s) (fun z => Q z + qt z)) +
        C₂ * s ^ (-δ) * (C₂₇ * scalarRms volume (parabolicCylinder d s)
          (fun z => Q z + qt z)) := add_le_add h1' h2'
    _ = _ := by ring

end QSH
