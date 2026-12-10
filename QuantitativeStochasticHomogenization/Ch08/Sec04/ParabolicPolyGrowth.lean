import QuantitativeStochasticHomogenization.Ch08.Sec04.Implication348Tools

/-!
# The parabolic (3.27): growth of polynomials of parabolic degree at most `k`

Armstrong–Kuusi–Mourrat, Section 8.4, Theorem 8.12, whose proof is that of Theorem 3.8 with balls
replaced by parabolic cylinders (AKM.txt 19812-19815). The proof of (3.48) uses (3.27), the growth
`‖p‖_{L̲²(B_s)} ≤ C (s/t)^k ‖p‖_{L̲²(B_t)}` of a polynomial of degree at most `k`; this file is its
parabolic form (`scalarRms_parabolicPoly_growth`), with `Q_s`, `Q_t` and the parabolic degree. As
for (3.27) in the library (`QSH.scalarRms_poly_growth`, `Ch03/Sec03/HomogeneousParts.lean`), the
proof splits `P(λx, λ²t)` into the powers `λ^i`, `i ≤ k` (the parts of parabolic weight `i`), and
writes each part as a fixed combination of the dilates `P(τ_j x, τ_j² t)`, `τ_j ∈ (0, 1]` (the
inverse Vandermonde matrix).
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The parabolic (3.27): growth of polynomials of parabolic degree at most `k` -/

section Growth

/-- The parabolic weight `2a + |β|` of the exponent of `tᵃ xᵝ`. -/
def monomialParabolicWeight (m : Option (Fin d) →₀ ℕ) : ℕ := (m.sum fun _ e => e) + m none

private def doubleTimeExp_i348 (m : Option (Fin d) →₀ ℕ) : Option (Fin d) →₀ ℕ :=
  m + Finsupp.single none (m none)

private theorem doubleTimeExp_apply_none_i348 (m : Option (Fin d) →₀ ℕ) :
    doubleTimeExp_i348 m none = m none + m none := by
  simp [doubleTimeExp_i348]

private theorem doubleTimeExp_apply_some_i348 (m : Option (Fin d) →₀ ℕ) (j : Fin d) :
    doubleTimeExp_i348 m (some j) = m (some j) := by
  simp [doubleTimeExp_i348]

private theorem doubleTimeExp_injective_i348 :
    Function.Injective (doubleTimeExp_i348 (d := d)) := by
  intro m n h
  have hn : m none = n none := by
    have h' := congrArg (fun e => e none) h
    simp only [doubleTimeExp_apply_none_i348] at h'
    omega
  ext i
  cases i with
  | none => exact hn
  | some j =>
    have h' := congrArg (fun e => e (some j)) h
    simpa only [doubleTimeExp_apply_some_i348] using h'

private theorem doubleTimeExp_add_i348 (m n : Option (Fin d) →₀ ℕ) :
    doubleTimeExp_i348 (m + n) = doubleTimeExp_i348 m + doubleTimeExp_i348 n := by
  ext i
  rcases i with _ | j
  · simp only [Finsupp.add_apply, doubleTimeExp_apply_none_i348]
    omega
  · simp only [Finsupp.add_apply, doubleTimeExp_apply_some_i348]

private theorem bind₁_parabolicSubstitution_monomial_i348 (m : Option (Fin d) →₀ ℕ) (c : ℝ) :
    MvPolynomial.bind₁ (parabolicSubstitution d) (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (doubleTimeExp_i348 m) c := by
  induction m using Finsupp.induction generalizing c with
  | zero =>
    have h0 : doubleTimeExp_i348 (0 : Option (Fin d) →₀ ℕ) = 0 := by
      ext i
      cases i <;> simp [doubleTimeExp_apply_none_i348, doubleTimeExp_apply_some_i348]
    rw [h0, ← MvPolynomial.C_apply, MvPolynomial.bind₁_C_right]
  | single_add a b f _ _ ih =>
    have hsplit : MvPolynomial.monomial (Finsupp.single a b + f) c =
        MvPolynomial.X a ^ b * MvPolynomial.monomial f c := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    have hsingle : parabolicSubstitution d a ^ b =
        MvPolynomial.monomial (doubleTimeExp_i348 (Finsupp.single a b)) (1 : ℝ) := by
      cases a with
      | none =>
        have he : doubleTimeExp_i348 (Finsupp.single (none : Option (Fin d)) b) =
            Finsupp.single none (2 * b) := by
          ext i
          rcases i with _ | j
          · rw [doubleTimeExp_apply_none_i348]
            simp only [Finsupp.single_eq_same]
            omega
          · rw [doubleTimeExp_apply_some_i348]
            simp
        rw [show parabolicSubstitution d none = MvPolynomial.X none ^ 2 from rfl, ← pow_mul,
          MvPolynomial.X_pow_eq_monomial, he]
      | some j =>
        have he : doubleTimeExp_i348 (Finsupp.single (some j) b) = Finsupp.single (some j) b := by
          ext i
          rcases i with _ | l
          · rw [doubleTimeExp_apply_none_i348]
            simp
          · rw [doubleTimeExp_apply_some_i348]
        rw [show parabolicSubstitution d (some j) = MvPolynomial.X (some j) from rfl,
          MvPolynomial.X_pow_eq_monomial, he]
    rw [hsplit, map_mul, map_pow, MvPolynomial.bind₁_X_right, ih, doubleTimeExp_add_i348,
      hsingle, MvPolynomial.monomial_mul_monomial, one_mul]

private theorem coeff_bind₁_parabolicSubstitution_i348 (P : MvPolynomial (Option (Fin d)) ℝ)
    (m : Option (Fin d) →₀ ℕ) :
    (MvPolynomial.bind₁ (parabolicSubstitution d) P).coeff (doubleTimeExp_i348 m) = P.coeff m := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  simp_rw [bind₁_parabolicSubstitution_monomial_i348, MvPolynomial.coeff_monomial,
    doubleTimeExp_injective_i348.eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp h).symm

/-- The monomials of a polynomial of parabolic degree at most `k` have parabolic weight at most
`k`. -/
theorem monomialParabolicWeight_le {P : MvPolynomial (Option (Fin d)) ℝ} {k : ℕ}
    (hP : parabolicDegree P ≤ k) {m : Option (Fin d) →₀ ℕ} (hm : m ∈ P.support) :
    monomialParabolicWeight m ≤ k := by
  have hmem : doubleTimeExp_i348 m ∈ (MvPolynomial.bind₁ (parabolicSubstitution d) P).support := by
    rw [MvPolynomial.mem_support_iff, coeff_bind₁_parabolicSubstitution_i348]
    exact MvPolynomial.mem_support_iff.mp hm
  have hs : ((doubleTimeExp_i348 m).sum fun _ e => e) = monomialParabolicWeight m := by
    unfold doubleTimeExp_i348 monomialParabolicWeight
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  rw [← hs]
  exact (MvPolynomial.le_totalDegree hmem).trans hP

/-- The monomial `tᵃ xᵝ` at a space-time point. -/
def spaceTimeMonomial (m : Option (Fin d) →₀ ℕ) (z : Vec d × ℝ) : ℝ :=
  ∏ i, (i.elim z.2 z.1 : ℝ) ^ m i

/-- The part of parabolic weight `i` of a space-time polynomial, as a function. -/
def parabolicPart (P : MvPolynomial (Option (Fin d)) ℝ) (i : ℕ) (z : Vec d × ℝ) : ℝ :=
  ∑ m ∈ P.support with monomialParabolicWeight m = i, P.coeff m * spaceTimeMonomial m z

theorem evalSpaceTime_dilate_monomials (P : MvPolynomial (Option (Fin d)) ℝ) (l : ℝ)
    (z : Vec d × ℝ) :
    evalSpaceTime P (l • z.1, l ^ 2 * z.2) =
      ∑ m ∈ P.support, l ^ monomialParabolicWeight m * (P.coeff m * spaceTimeMonomial m z) := by
  unfold evalSpaceTime
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  have hw : monomialParabolicWeight m = 2 * m none + ∑ j, m (some j) := by
    unfold monomialParabolicWeight
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option]
    ring
  unfold spaceTimeMonomial
  rw [Fintype.prod_option, Fintype.prod_option, hw, pow_add, pow_mul]
  simp only [Option.elim_none, Option.elim_some, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

/-- **`P(λx, λ²t) = ∑_{i ≤ k} λ^i P_i(x, t)`** for `P` of parabolic degree at most `k`. -/
theorem evalSpaceTime_dilate_eq_sum {P : MvPolynomial (Option (Fin d)) ℝ} {k : ℕ}
    (hP : parabolicDegree P ≤ k) (l : ℝ) (z : Vec d × ℝ) :
    evalSpaceTime P (l • z.1, l ^ 2 * z.2) =
      ∑ i ∈ Finset.range (k + 1), l ^ i * parabolicPart P i z := by
  rw [evalSpaceTime_dilate_monomials]
  have hmaps : ∀ m ∈ P.support, monomialParabolicWeight m ∈ Finset.range (k + 1) := fun m hm =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (monomialParabolicWeight_le hP hm))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps
    (fun m => l ^ monomialParabolicWeight m * (P.coeff m * spaceTimeMonomial m z))]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold parabolicPart
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  show l ^ monomialParabolicWeight m * (P.coeff m * spaceTimeMonomial m z) =
    l ^ i * (P.coeff m * spaceTimeMonomial m z)
  rw [(Finset.mem_filter.1 hm).2]

/-- The coefficients of a polynomial of degree at most `k` in one variable are fixed combinations
of its values at `t_j ∈ (0, 1]` (the inverse Vandermonde matrix). -/
theorem exists_vandermonde_coeffs (k : ℕ) :
    ∃ (t : Fin (k + 1) → ℝ) (L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ), (∀ j, 0 < t j) ∧
      (∀ j, t j ≤ 1) ∧ ∀ (c : ℕ → ℝ) (m : Fin (k + 1)),
        c m = ∑ j, L m j * ∑ i ∈ Finset.range (k + 1), t j ^ i * c i := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (k + 1) → ℝ,
      t = fun j : Fin (k + 1) => (((j : ℕ) : ℝ) + 1) / (k + 1) := ⟨_, rfl⟩
  have ht0 : ∀ j, 0 < t j := fun j => by rw [ht]; positivity
  have ht1 : ∀ j, t j ≤ 1 := fun j => by
    rw [ht, div_le_one (by positivity)]
    have := j.isLt
    have : ((j : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hinj : Function.Injective t := fun i j hij => by
    rw [ht] at hij
    simp only at hij
    have h := (div_left_inj' (by positivity : ((k : ℝ) + 1) ≠ 0)).1 hij
    exact Fin.ext (by exact_mod_cast (add_right_cancel h))
  obtain ⟨L, hL⟩ : ∃ L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ, L = (Matrix.vandermonde t)⁻¹ :=
    ⟨_, rfl⟩
  have hdet : (Matrix.vandermonde t).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 hinj
  have hLV : L * Matrix.vandermonde t = 1 := by
    rw [hL]; exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)
  have hdelta : ∀ m i : Fin (k + 1), ∑ j, L m j * t j ^ (i : ℕ) = if m = i then 1 else 0 := by
    intro m i
    have h := congrFun (congrFun hLV m) i
    simp only [Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.one_apply] at h
    exact h
  refine ⟨t, L, ht0, ht1, fun c m => ?_⟩
  simp_rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, hdelta]
  simp

/-- `P(λy) = ∑_{m,j} λ^m L_{mj} P(τ_j y)`, from the splitting into parabolic weights and the
inverse Vandermonde matrix. -/
private theorem evalSpaceTime_dilate_eq_vandermonde_i348 {P : MvPolynomial (Option (Fin d)) ℝ}
    {k : ℕ} (hP : parabolicDegree P ≤ k) {τ : Fin (k + 1) → ℝ}
    {L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hcomb : ∀ (c : ℕ → ℝ) (m : Fin (k + 1)),
      c m = ∑ j, L m j * ∑ i ∈ Finset.range (k + 1), τ j ^ i * c i) (l : ℝ) (y : Vec d × ℝ) :
    evalSpaceTime P (l • y.1, l ^ 2 * y.2) =
      ∑ q : Fin (k + 1) × Fin (k + 1),
        (l ^ (q.1 : ℕ) * L q.1 q.2) * evalSpaceTime P (τ q.2 • y.1, τ q.2 ^ 2 * y.2) := by
  rw [evalSpaceTime_dilate_eq_sum hP, ← Fin.sum_univ_eq_sum_range, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hc : parabolicPart P m y =
      ∑ j, L m j * ∑ i ∈ Finset.range (k + 1), τ j ^ i * parabolicPart P i y :=
    hcomb (fun i => parabolicPart P i y) m
  rw [hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalSpaceTime_dilate_eq_sum hP]
  ring

/-- `‖P(τ ·)‖_{L̲²(Q_t)} ≤ τ^{-(d+2)/2} ‖P‖_{L̲²(Q_t)}` for `τ ∈ (0, 1]`. -/
private theorem scalarRms_dilate_le_i348 (P : MvPolynomial (Option (Fin d)) ℝ) {τ t : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (ht : 0 < t) :
    scalarRms volume (parabolicCylinder d t)
        (fun y => evalSpaceTime P (τ • y.1, τ ^ 2 * y.2)) ≤
      Real.sqrt ((1 / τ) ^ (d + 2)) *
        scalarRms volume (parabolicCylinder d t) (evalSpaceTime P) := by
  have hcont : Continuous (evalSpaceTime P) := (contDiff_evalSpaceTime P (n := 0)).continuous
  have h1 := scalarRms_comp_parabolicRescale hτ0 ht (evalSpaceTime P)
  have h2 := scalarRms_parabolicCylinder_le (mul_pos hτ0 ht)
    (mul_le_of_le_one_left ht.le hτ1) (memLp_parabolicCylinder_of_continuous hcont t)
  rw [show t / (τ * t) = 1 / τ by rw [mul_comm, ← div_div, div_self ht.ne']] at h2
  exact h1.le.trans h2

/-- **The parabolic (3.27)**: a polynomial of parabolic degree at most `k` satisfies
`‖P‖_{L̲²(Q_s)} ≤ C (s/t)^k ‖P‖_{L̲²(Q_t)}` for `0 < t ≤ s`, with `C(k, d)`. -/
theorem scalarRms_parabolicPoly_growth (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : MvPolynomial (Option (Fin d)) ℝ, parabolicDegree P ≤ k →
      ∀ t s : ℝ, 0 < t → t ≤ s →
        scalarRms volume (parabolicCylinder d s) (evalSpaceTime P) ≤
          C * (s / t) ^ k * scalarRms volume (parabolicCylinder d t) (evalSpaceTime P) := by
  obtain ⟨τ, L, hτ0, hτ1, hcomb⟩ := exists_vandermonde_coeffs k
  refine ⟨∑ m : Fin (k + 1), ∑ j : Fin (k + 1), |L m j| * Real.sqrt ((1 / τ j) ^ (d + 2)),
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _), fun P hP t s ht hts => ?_⟩
  have hl0 : 0 < s / t := div_pos (lt_of_lt_of_le ht hts) ht
  have hl1 : 1 ≤ s / t := (one_le_div ht).2 hts
  have hcont : Continuous (evalSpaceTime P) := (contDiff_evalSpaceTime P (n := 0)).continuous
  have hgm : ∀ q : Fin (k + 1) × Fin (k + 1), MemLp
      (fun y : Vec d × ℝ => evalSpaceTime P (τ q.2 • y.1, τ q.2 ^ 2 * y.2)) 2
      (volume.restrict (parabolicCylinder d t)) := fun q =>
    memLp_parabolicCylinder_of_continuous (hcont.comp
      (by fun_prop : Continuous fun y : Vec d × ℝ => (τ q.2 • y.1, τ q.2 ^ 2 * y.2))) t
  have hscale := scalarRms_comp_parabolicRescale hl0 ht (evalSpaceTime P)
  rw [div_mul_cancel₀ s ht.ne'] at hscale
  have hexp : (fun y : Vec d × ℝ => evalSpaceTime P ((s / t) • y.1, (s / t) ^ 2 * y.2)) =
      fun y => ∑ q : Fin (k + 1) × Fin (k + 1), ((s / t) ^ (q.1 : ℕ) * L q.1 q.2) *
        evalSpaceTime P (τ q.2 • y.1, τ q.2 ^ 2 * y.2) :=
    funext fun y => evalSpaceTime_dilate_eq_vandermonde_i348 hP hcomb (s / t) y
  rw [← hscale, hexp]
  have hsum := scalarRms_finset_sum_le_gen (μ := volume) (U := parabolicCylinder d t)
    (Finset.univ : Finset (Fin (k + 1) × Fin (k + 1)))
    (f := fun q y => evalSpaceTime P (τ q.2 • y.1, τ q.2 ^ 2 * y.2)) hgm
    (fun q => (s / t) ^ (q.1 : ℕ) * L q.1 q.2)
  refine hsum.trans ?_
  set N := scalarRms volume (parabolicCylinder d t) (evalSpaceTime P)
  have key : ∀ q : Fin (k + 1) × Fin (k + 1), |(s / t) ^ (q.1 : ℕ) * L q.1 q.2| *
      scalarRms volume (parabolicCylinder d t)
        (fun y => evalSpaceTime P (τ q.2 • y.1, τ q.2 ^ 2 * y.2)) ≤
        |L q.1 q.2| * Real.sqrt ((1 / τ q.2) ^ (d + 2)) * (s / t) ^ k * N := by
    intro q
    have hlm : (s / t) ^ (q.1 : ℕ) ≤ (s / t) ^ k :=
      pow_le_pow_right₀ hl1 (Nat.lt_succ_iff.1 q.1.isLt)
    have hb := scalarRms_dilate_le_i348 P (hτ0 q.2) (hτ1 q.2) ht
    rw [abs_mul, abs_of_pos (pow_pos hl0 _)]
    have hN : 0 ≤ N := Real.sqrt_nonneg _
    have hA : 0 ≤ |L q.1 q.2| := abs_nonneg _
    calc (s / t) ^ (q.1 : ℕ) * |L q.1 q.2| * scalarRms volume (parabolicCylinder d t)
          (fun y => evalSpaceTime P (τ q.2 • y.1, τ q.2 ^ 2 * y.2))
        ≤ (s / t) ^ k * |L q.1 q.2| * (Real.sqrt ((1 / τ q.2) ^ (d + 2)) * N) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hlm hA) hb (Real.sqrt_nonneg _)
            (mul_nonneg (pow_nonneg hl0.le _) hA)
      _ = |L q.1 q.2| * Real.sqrt ((1 / τ q.2) ^ (d + 2)) * (s / t) ^ k * N := by ring
  refine (Finset.sum_le_sum fun q _ => key q).trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]

end Growth

end QSH
