import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma335HalfSpace
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicPolyDimension
import QuantitativeStochasticHomogenization.Ch03.Sec03.Corollary310
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Dimension

/-!
# Polynomial traces on a hyperplane for `∇ · A∇` (plan gap G3b, Lemma 3.35)

The proof of Lemma 3.35 (AKM 7849-7851) takes "an `ā`-harmonic polynomial `q ∈ Ā_k` agreeing with
the `k`-th degree Taylor series of `g` at the origin" on `∂H_e`. The display (3.142) gives such
polynomials for `A = I` only; for a general `A` this module fills the gap (plan G3b).

In the coordinates where `∂H_e = {x_{i₀} = 0}`, a polynomial `P` of degree at most `k` is
corrected by `x_{i₀}² M`, which vanishes on the hyperplane: `∇·A∇ (x_{i₀}² ·)` maps the
polynomials of degree at most `k - 2` onto those of degree at most `k - 2`
(`exists_flatPreimage`), by the downward induction on the exponent of `x_{i₀}` of
`monomial_mem_map_polyDivGrad` (HarmonicPolyDimension.lean), whose preimages `x^{u + 2e_{i₀}}`
are of this form. The induction is quantitative: with the size
`polyWeightedL1 r P = ∑ |coefficient| r^{degree}` (a bound for `|P|` on the cube of side `2r`),
the correction has size at most `C(k, d, L)` times that of `P` when `|A_{ij}| ≤ L` and
`A_{i₀i₀} ≥ 1` (`exists_harmonic_flat_correction`). The bound is used in the duality estimate of
the erratum E-3.35-q.
-/

open MvPolynomial

noncomputable section

namespace QSH

/-! ## The weighted `ℓ¹` size of a polynomial -/

section Size

variable {σ : Type*}

/-- `∑_u |P_u| r^{|u|}`: the weighted `ℓ¹` size of a real polynomial. -/
def HalfSpace335.polyWeightedL1 (r : ℝ) (P : MvPolynomial σ ℝ) : ℝ :=
  ∑ u ∈ P.support, |P.coeff u| * r ^ u.degree

open HalfSpace335

theorem polyWeightedL1_eq_of_subset {r : ℝ} {P : MvPolynomial σ ℝ} {s : Finset (σ →₀ ℕ)}
    (hs : P.support ⊆ s) : polyWeightedL1 r P = ∑ u ∈ s, |P.coeff u| * r ^ u.degree := by
  refine Finset.sum_subset hs fun u _ hu => ?_
  rw [MvPolynomial.notMem_support_iff.1 hu, abs_zero, zero_mul]

theorem polyWeightedL1_nonneg {r : ℝ} (hr : 0 ≤ r) (P : MvPolynomial σ ℝ) :
    0 ≤ polyWeightedL1 r P :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hr _)

theorem polyWeightedL1_add_le {r : ℝ} (hr : 0 ≤ r) (P Q : MvPolynomial σ ℝ) :
    polyWeightedL1 r (P + Q) ≤ polyWeightedL1 r P + polyWeightedL1 r Q := by
  classical
  rw [polyWeightedL1_eq_of_subset (MvPolynomial.support_add (p := P) (q := Q)),
    polyWeightedL1_eq_of_subset (Finset.subset_union_left (s₂ := Q.support)),
    polyWeightedL1_eq_of_subset (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [AddMonoidAlgebra.coeff_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hr _)

theorem polyWeightedL1_smul (r c : ℝ) (P : MvPolynomial σ ℝ) :
    polyWeightedL1 r (c • P) = |c| * polyWeightedL1 r P := by
  classical
  rw [polyWeightedL1_eq_of_subset (MvPolynomial.support_smul (a := c) (f := P)), polyWeightedL1,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [coeff_smul, smul_eq_mul, abs_mul, mul_assoc]

theorem polyWeightedL1_monomial (r c : ℝ) (u : σ →₀ ℕ) :
    polyWeightedL1 r (monomial u c) = |c| * r ^ u.degree := by
  classical
  rw [polyWeightedL1_eq_of_subset (MvPolynomial.support_monomial_subset (s := u) (a := c)),
    Finset.sum_singleton, coeff_monomial]
  simp

theorem polyWeightedL1_zero (r : ℝ) : polyWeightedL1 r (0 : MvPolynomial σ ℝ) = 0 := by
  simp [polyWeightedL1]

theorem polyWeightedL1_sum_le {ι : Type*} {r : ℝ} (hr : 0 ≤ r) (s : Finset ι)
    (P : ι → MvPolynomial σ ℝ) :
    polyWeightedL1 r (∑ i ∈ s, P i) ≤ ∑ i ∈ s, polyWeightedL1 r (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyWeightedL1_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (polyWeightedL1_add_le hr _ _).trans (add_le_add le_rfl ih)

/-- `|P(x)| ≤ ∑ |P_u| r^{|u|}` when every coordinate of `x` is at most `r` in absolute value. -/
theorem abs_eval_le_polyWeightedL1 {r : ℝ} {x : σ → ℝ} (hx : ∀ i, |x i| ≤ r)
    (P : MvPolynomial σ ℝ) : |eval x P| ≤ polyWeightedL1 r P := by
  rw [eval_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _

end Size

open HalfSpace335

/-! ## Preimages under `∇ · A∇ (x_{i₀}² ·)` with bounds -/

variable {d : ℕ}

/-- `P = ∇·A∇ (x_{i₀}² M)` for some `M` of degree at most `N` with `‖x_{i₀}² M‖_r ≤ β`. -/
def HasFlatPreimage (A : Mat d) (i₀ : Fin d) (r : ℝ) (N : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (β : ℝ) : Prop :=
  ∃ M ∈ restrictTotalDegree (Fin d) ℝ N,
    polyDivGrad A (X i₀ ^ 2 * M) = P ∧ polyWeightedL1 r (X i₀ ^ 2 * M) ≤ β

namespace HasFlatPreimage

variable {A : Mat d} {i₀ : Fin d} {r : ℝ} {N : ℕ}

theorem zero : HasFlatPreimage A i₀ r N 0 0 :=
  ⟨0, Submodule.zero_mem _, by simp, by simp [polyWeightedL1_zero]⟩

theorem mono {P : MvPolynomial (Fin d) ℝ} {β β' : ℝ} (h : HasFlatPreimage A i₀ r N P β)
    (hβ : β ≤ β') : HasFlatPreimage A i₀ r N P β' := by
  obtain ⟨M, hM, hP, hb⟩ := h
  exact ⟨M, hM, hP, hb.trans hβ⟩

theorem add (hr : 0 ≤ r) {P Q : MvPolynomial (Fin d) ℝ} {β β' : ℝ}
    (h : HasFlatPreimage A i₀ r N P β) (h' : HasFlatPreimage A i₀ r N Q β') :
    HasFlatPreimage A i₀ r N (P + Q) (β + β') := by
  obtain ⟨M, hM, hP, hb⟩ := h
  obtain ⟨M', hM', hQ, hb'⟩ := h'
  refine ⟨M + M', Submodule.add_mem _ hM hM', by rw [mul_add, map_add, hP, hQ], ?_⟩
  rw [mul_add]
  exact (polyWeightedL1_add_le hr _ _).trans (add_le_add hb hb')

theorem smul {P : MvPolynomial (Fin d) ℝ} {β : ℝ} (h : HasFlatPreimage A i₀ r N P β) (c : ℝ) :
    HasFlatPreimage A i₀ r N (c • P) (|c| * β) := by
  obtain ⟨M, hM, hP, hb⟩ := h
  refine ⟨c • M, Submodule.smul_mem _ c hM, by rw [mul_smul_comm, map_smul, hP], ?_⟩
  rw [mul_smul_comm, polyWeightedL1_smul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg c)

theorem sub (hr : 0 ≤ r) {P Q : MvPolynomial (Fin d) ℝ} {β β' : ℝ}
    (h : HasFlatPreimage A i₀ r N P β) (h' : HasFlatPreimage A i₀ r N Q β') :
    HasFlatPreimage A i₀ r N (P - Q) (β + β') := by
  have := h.add hr (h'.smul (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg, abs_neg, abs_one, one_mul] at this

theorem sum_const (hr : 0 ≤ r) {ι : Type*} (s : Finset ι) {P : ι → MvPolynomial (Fin d) ℝ}
    {β : ℝ} (h : ∀ i ∈ s, HasFlatPreimage A i₀ r N (P i) β) :
    HasFlatPreimage A i₀ r N (∑ i ∈ s, P i) (s.card * β) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero : HasFlatPreimage A i₀ r N 0 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_mul, one_mul,
      add_comm _ β]
    exact (h a (Finset.mem_insert_self a s)).add hr
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end HasFlatPreimage

private theorem monomial_eq_smul' (u : Fin d →₀ ℕ) (c : ℝ) :
    monomial u c = c • monomial u (1 : ℝ) := by
  rw [smul_monomial, smul_eq_mul, mul_one]

private theorem degree_tsub_single' {t : Fin d →₀ ℕ} {j : Fin d} (h : t j ≠ 0) :
    (t - Finsupp.single j 1 : Fin d →₀ ℕ).degree + 1 = t.degree := by
  have hle : Finsupp.single j 1 ≤ t := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h)
  conv_rhs => rw [← tsub_add_cancel_of_le hle]
  rw [map_add, Finsupp.degree_single]

private theorem degree_term' {t : Fin d →₀ ℕ} {i j : Fin d}
    (h : (t j : ℝ) * ((t - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℝ) ≠ 0) :
    (t - Finsupp.single j 1 - Finsupp.single i 1 : Fin d →₀ ℕ).degree + 2 = t.degree := by
  have hj : t j ≠ 0 := fun h0 => h (by rw [h0, Nat.cast_zero, zero_mul])
  have hi : (t - Finsupp.single j 1 : Fin d →₀ ℕ) i ≠ 0 := fun h0 =>
    h (by rw [h0, Nat.cast_zero, mul_zero])
  have h1 := degree_tsub_single' hj
  have h2 := degree_tsub_single' hi
  omega

private theorem monomial_mem_restrictTotalDegree' {u : Fin d →₀ ℕ} {k : ℕ} (c : ℝ)
    (h : u.degree ≤ k) : monomial u c ∈ restrictTotalDegree (Fin d) ℝ k := by
  rw [restrictTotalDegree, mem_restrictSupport_iff]
  intro v hv
  rw [Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hv))]
  exact h

private theorem degree_le_of_mem' {P : MvPolynomial (Fin d) ℝ} {k : ℕ}
    (hP : P ∈ restrictTotalDegree (Fin d) ℝ k) {u : Fin d →₀ ℕ} (hu : u ∈ P.support) :
    u.degree ≤ k := by
  rw [restrictTotalDegree, mem_restrictSupport_iff] at hP
  exact hP (Finset.mem_coe.2 hu)

/-- The coefficients of `∇·A∇ x^t`: `|A_{ij} t_j (t - e_j)_i| ≤ L |t|²`. -/
private theorem abs_coeff_term_le {A : Mat d} {L : ℝ} (hL : ∀ i j, |A i j| ≤ L)
    (t : Fin d →₀ ℕ) (i j : Fin d) :
    |A i j * ((t j : ℝ) * ((t - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℝ))| ≤
      L * (t.degree : ℝ) ^ 2 := by
  have h1 : t j ≤ t.degree := Finsupp.le_degree j t
  have h2 : (t - Finsupp.single j 1 : Fin d →₀ ℕ) i ≤ t.degree := by
    rw [Finsupp.tsub_apply]; exact (Nat.sub_le _ _).trans (Finsupp.le_degree i t)
  rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast, sq]
  exact mul_le_mul (hL i j) (mul_le_mul (by exact_mod_cast h1) (by exact_mod_cast h2)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity) ((abs_nonneg _).trans (hL i j))

/-- The constant of the quantitative preimage: `1 + (d + d²) L (k + 2)²`. -/
private def flatPreimageConst (d k : ℕ) (L : ℝ) : ℝ := 1 + (d + d * d) * L * ((k : ℝ) + 2) ^ 2

theorem one_le_flatPreimageConst {k : ℕ} {L : ℝ} (hL : 0 ≤ L) : 1 ≤ flatPreimageConst d k L := by
  unfold flatPreimageConst
  have : 0 ≤ ((d : ℝ) + d * d) * L * ((k : ℝ) + 2) ^ 2 := by positivity
  linarith

/-- **The monomials have quantitative preimages under `∇·A∇ (x_{i₀}² ·)`**: for `|u| ≤ k`,
`x^u = ∇·A∇ (x_{i₀}² M)` with `deg M ≤ k` and `‖x_{i₀}² M‖_r ≤ c^{k - u_{i₀} + 1} r^{|u| + 2}`,
`c = flatPreimageConst d k L`. The induction of `monomial_mem_map_polyDivGrad`. -/
theorem hasFlatPreimage_monomial {A : Mat d} {i₀ : Fin d} {L : ℝ} (hL : ∀ i j, |A i j| ≤ L)
    (hA : 1 ≤ A i₀ i₀) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) (u : Fin d →₀ ℕ) (hu : u.degree ≤ k) :
    HasFlatPreimage A i₀ r k (monomial u 1)
      (flatPreimageConst d k L ^ (k - u i₀ + 1) * r ^ (u.degree + 2)) := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL i₀ i₀)
  set c := flatPreimageConst d k L with hc
  have hc1 : 1 ≤ c := one_le_flatPreimageConst hL0
  suffices H : ∀ m, ∀ u : Fin d →₀ ℕ, k - u i₀ = m → u.degree ≤ k →
      HasFlatPreimage A i₀ r k (monomial u 1) (c ^ (m + 1) * r ^ (u.degree + 2)) from
    H _ u rfl hu
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro u hm hu
  generalize ht : u + Finsupp.single i₀ 2 = t
  have ht0 : t i₀ = u i₀ + 2 := by rw [← ht]; simp
  have htx : ∀ x, i₀ ≠ x → t x = u x := by
    intro x hx; rw [← ht]; simp [hx]
  have htu : t - Finsupp.single i₀ 1 - Finsupp.single i₀ 1 = u := by
    ext x
    simp only [Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hx : i₀ = x
    · subst hx; simp only [ite_true]; omega
    · simp [hx, htx x hx]
  have htdeg : t.degree = u.degree + 2 := by rw [← ht, map_add, Finsupp.degree_single]
  set β₀ := L * ((k : ℝ) + 2) ^ 2 * (c ^ m * r ^ (u.degree + 2)) with hβ₀
  have hterm : ∀ i j, (i ≠ i₀ ∨ j ≠ i₀) → HasFlatPreimage A i₀ r k
      (monomial (t - Finsupp.single j 1 - Finsupp.single i 1)
        (A i j * ((t j : ℝ) * ((t - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℝ)))) β₀ := by
    intro i j hij
    have hβ0 : 0 ≤ β₀ := by positivity
    by_cases h : (t j : ℝ) * ((t - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℝ) = 0
    · rw [h, mul_zero, map_zero]
      exact HasFlatPreimage.zero.mono hβ0
    · have hdeg := degree_term' h
      have hv0 : u i₀ < (t - Finsupp.single j 1 - Finsupp.single i 1 : Fin d →₀ ℕ) i₀ := by
        simp only [Finsupp.tsub_apply, Finsupp.single_apply]
        rcases hij with hi | hj
        · simp only [hi, ite_false]; split_ifs <;> omega
        · simp only [hj, ite_false]; split_ifs <;> omega
      have hle := Finsupp.le_degree i₀ (t - Finsupp.single j 1 - Finsupp.single i 1)
      have hui := Finsupp.le_degree i₀ u
      have hlt : k - (t - Finsupp.single j 1 - Finsupp.single i 1 : Fin d →₀ ℕ) i₀ < m := by
        omega
      have hv := ih _ hlt _ rfl (by omega)
      rw [monomial_eq_smul']
      refine (hv.smul _).mono ?_
      have hcoef := abs_coeff_term_le hL t i j
      rw [htdeg] at hcoef
      have hdv : (t - Finsupp.single j 1 - Finsupp.single i 1 : Fin d →₀ ℕ).degree + 2 =
          u.degree + 2 := by omega
      rw [hdv]
      have hpow : c ^ (k - (t - Finsupp.single j 1 - Finsupp.single i 1 : Fin d →₀ ℕ) i₀ + 1) ≤
          c ^ m := pow_le_pow_right₀ hc1 (by omega)
      have hcast : ((u.degree + 2 : ℕ) : ℝ) ≤ (k : ℝ) + 2 := by
        push_cast; exact_mod_cast (show u.degree + 2 ≤ k + 2 by omega)
      calc |A i j * ((t j : ℝ) * ((t - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℝ))| *
            (c ^ (k - (t - Finsupp.single j 1 - Finsupp.single i 1 : Fin d →₀ ℕ) i₀ + 1) *
              r ^ (u.degree + 2))
          ≤ (L * ((k : ℝ) + 2) ^ 2) * (c ^ m * r ^ (u.degree + 2)) := by
            refine mul_le_mul (hcoef.trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hcast 2) hL0))
              (mul_le_mul_of_nonneg_right hpow (pow_nonneg hr _)) (by positivity)
              (by positivity)
        _ = β₀ := by rw [hβ₀]
  have hmem : HasFlatPreimage A i₀ r k (polyDivGrad A (monomial t 1)) (r ^ (u.degree + 2)) := by
    refine ⟨monomial u 1, monomial_mem_restrictTotalDegree' 1 hu, ?_, ?_⟩
    · rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_comm, ht]
    · rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul, add_comm, ht, polyWeightedL1_monomial,
        abs_one, one_mul, htdeg]
  rw [polyDivGrad_monomial, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hmem
  have h1 := HasFlatPreimage.sum_const hr (Finset.univ.erase i₀) fun j hj =>
    hterm i₀ j (Or.inr (Finset.ne_of_mem_erase hj))
  have h2 := HasFlatPreimage.sum_const hr (Finset.univ.erase i₀) fun i hi =>
    HasFlatPreimage.sum_const hr Finset.univ fun j _ =>
      hterm i j (Or.inl (Finset.ne_of_mem_erase hi))
  have h00 := (hmem.sub hr h2).sub hr h1
  rw [add_sub_cancel_right, add_sub_cancel_right, htu, Finsupp.tsub_apply, ht0,
    Finsupp.single_eq_same] at h00
  set κ := A i₀ i₀ * (((u i₀ + 2 : ℕ) : ℝ) * ((u i₀ + 2 - 1 : ℕ) : ℝ)) with hκ
  have hκ1 : 1 ≤ κ := by
    rw [hκ]
    have : (1 : ℝ) ≤ ((u i₀ + 2 : ℕ) : ℝ) * ((u i₀ + 2 - 1 : ℕ) : ℝ) := by
      have a1 : (1 : ℝ) ≤ ((u i₀ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ u i₀ + 2)
      have a2 : (1 : ℝ) ≤ ((u i₀ + 2 - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ u i₀ + 2 - 1)
      nlinarith
    nlinarith
  rw [monomial_eq_smul'] at h00
  have h3 := h00.smul κ⁻¹
  rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h3
  refine h3.mono ?_
  have hcard : ((Finset.univ.erase i₀).card : ℝ) ≤ d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    exact_mod_cast Nat.sub_le d 1
  have hcu : ((Finset.univ : Finset (Fin d)).card : ℝ) = d := by simp
  have hβ0 : 0 ≤ β₀ := by positivity
  have hκi : |κ⁻¹| ≤ 1 := by
    rw [abs_inv, abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ hκ1
  have hS : r ^ (u.degree + 2) + (Finset.univ.erase i₀).card *
      ((Finset.univ : Finset (Fin d)).card * β₀) + (Finset.univ.erase i₀).card * β₀ ≤
      c ^ (m + 1) * r ^ (u.degree + 2) := by
    rw [hcu]
    have e1 : ((Finset.univ.erase i₀).card : ℝ) * ((d : ℝ) * β₀) ≤ d * (d * β₀) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    have e2 : ((Finset.univ.erase i₀).card : ℝ) * β₀ ≤ d * β₀ :=
      mul_le_mul_of_nonneg_right hcard hβ0
    have e3 : r ^ (u.degree + 2) ≤ c ^ m * r ^ (u.degree + 2) :=
      le_mul_of_one_le_left (pow_nonneg hr _) (one_le_pow₀ hc1)
    have e4 : c ^ (m + 1) * r ^ (u.degree + 2) =
        c ^ m * r ^ (u.degree + 2) + ((d : ℝ) + d * d) * β₀ := by
      rw [hβ₀, pow_succ, hc, flatPreimageConst]; ring
    rw [e4]; nlinarith
  have hS0 : 0 ≤ r ^ (u.degree + 2) + (Finset.univ.erase i₀).card *
      ((Finset.univ : Finset (Fin d)).card * β₀) + (Finset.univ.erase i₀).card * β₀ := by
    positivity
  calc |κ⁻¹| * (r ^ (u.degree + 2) + (Finset.univ.erase i₀).card *
        ((Finset.univ : Finset (Fin d)).card * β₀) + (Finset.univ.erase i₀).card * β₀)
      ≤ 1 * (c ^ (m + 1) * r ^ (u.degree + 2)) := mul_le_mul hκi hS hS0 zero_le_one
    _ = c ^ (m + 1) * r ^ (u.degree + 2) := one_mul _

theorem HasFlatPreimage.sum {A : Mat d} {i₀ : Fin d} {r : ℝ} {N : ℕ} (hr : 0 ≤ r) {ι : Type*}
    (s : Finset ι) {P : ι → MvPolynomial (Fin d) ℝ} {β : ι → ℝ}
    (h : ∀ i ∈ s, HasFlatPreimage A i₀ r N (P i) (β i)) :
    HasFlatPreimage A i₀ r N (∑ i ∈ s, P i) (∑ i ∈ s, β i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (HasFlatPreimage.zero : HasFlatPreimage A i₀ r N 0 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hr
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Quantitative preimages**: every `P` of degree at most `k` is `∇·A∇ (x_{i₀}² M)` with
`deg M ≤ k` and `‖x_{i₀}² M‖_r ≤ c^{k+1} r² ‖P‖_r`. -/
theorem exists_flatPreimage {A : Mat d} {i₀ : Fin d} {L : ℝ} (hL : ∀ i j, |A i j| ≤ L)
    (hA : 1 ≤ A i₀ i₀) {r : ℝ} (hr : 0 ≤ r) {k : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ restrictTotalDegree (Fin d) ℝ k) :
    HasFlatPreimage A i₀ r k P
      (flatPreimageConst d k L ^ (k + 1) * r ^ 2 * polyWeightedL1 r P) := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL i₀ i₀)
  have hc1 := one_le_flatPreimageConst (d := d) (k := k) hL0
  have hPs : P = ∑ u ∈ P.support, P.coeff u • monomial u (1 : ℝ) := by
    conv_lhs => rw [P.as_sum]
    exact Finset.sum_congr rfl fun u _ => monomial_eq_smul' u _
  rw [hPs]
  refine (HasFlatPreimage.sum hr _ fun u hu =>
    (hasFlatPreimage_monomial hL hA hr k u (degree_le_of_mem' hP hu)).smul (P.coeff u)).mono ?_
  rw [← hPs, polyWeightedL1, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  have hpow : flatPreimageConst d k L ^ (k - u i₀ + 1) ≤ flatPreimageConst d k L ^ (k + 1) :=
    pow_le_pow_right₀ hc1 (by omega)
  have h0 : 0 ≤ flatPreimageConst d k L ^ (k - u i₀ + 1) := by positivity
  calc |P.coeff u| * (flatPreimageConst d k L ^ (k - u i₀ + 1) * r ^ (u.degree + 2))
      ≤ |P.coeff u| * (flatPreimageConst d k L ^ (k + 1) * r ^ (u.degree + 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (pow_nonneg hr _))
          (abs_nonneg _)
    _ = flatPreimageConst d k L ^ (k + 1) * r ^ 2 * (|P.coeff u| * r ^ u.degree) := by ring

/-- `r² ‖∇·A∇ x^u‖_r ≤ d² L |u|² r^{|u|}`. -/
private theorem polyWeightedL1_polyDivGrad_monomial_le {A : Mat d} {L : ℝ}
    (hL : ∀ i j, |A i j| ≤ L) {r : ℝ} (hr : 0 ≤ r) (u : Fin d →₀ ℕ) :
    r ^ 2 * polyWeightedL1 r (polyDivGrad A (monomial u 1)) ≤
      d * d * (L * (u.degree : ℝ) ^ 2) * r ^ u.degree := by
  rw [polyDivGrad_monomial]
  have hterm : ∀ i j, r ^ 2 * polyWeightedL1 r (monomial (u - Finsupp.single j 1 -
      Finsupp.single i 1) (A i j * ((u j : ℝ) * ((u - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℝ))))
      ≤ L * (u.degree : ℝ) ^ 2 * r ^ u.degree := by
    intro i j
    rw [polyWeightedL1_monomial]
    by_cases h : (u j : ℝ) * ((u - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℝ) = 0
    · rw [h, mul_zero, abs_zero, zero_mul, mul_zero]
      exact mul_nonneg (mul_nonneg ((abs_nonneg _).trans (hL i j)) (sq_nonneg _))
        (pow_nonneg hr _)
    · have e : r ^ 2 * (|A i j * ((u j : ℝ) * ((u - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℝ))| *
          r ^ (u - Finsupp.single j 1 - Finsupp.single i 1).degree) =
          |A i j * ((u j : ℝ) * ((u - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℝ))| *
            r ^ u.degree := by
        rw [← degree_term' h, pow_add]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (abs_coeff_term_le hL u i j) (pow_nonneg hr _)
  have hsum := polyWeightedL1_sum_le hr Finset.univ fun i => ∑ j, monomial
    (u - Finsupp.single j 1 - Finsupp.single i 1)
    (A i j * ((u j : ℝ) * ((u - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℝ)))
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  refine (mul_le_mul_of_nonneg_left hsum hr2).trans ?_
  rw [Finset.mul_sum]
  calc ∑ i, r ^ 2 * polyWeightedL1 r (∑ j, monomial (u - Finsupp.single j 1 - Finsupp.single i 1)
        (A i j * ((u j : ℝ) * ((u - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℝ))))
      ≤ ∑ _i : Fin d, d * (L * (u.degree : ℝ) ^ 2 * r ^ u.degree) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine (mul_le_mul_of_nonneg_left (polyWeightedL1_sum_le hr _ _) hr2).trans ?_
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun j _ => hterm i j).trans ?_
        simp
    _ = d * d * (L * (u.degree : ℝ) ^ 2) * r ^ u.degree := by simp; ring

/-- `r² ‖∇·A∇ P‖_r ≤ d² L k² ‖P‖_r` for `deg P ≤ k`. -/
theorem polyWeightedL1_polyDivGrad_le {A : Mat d} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ i j, |A i j| ≤ L) {r : ℝ} (hr : 0 ≤ r) {k : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ restrictTotalDegree (Fin d) ℝ k) :
    r ^ 2 * polyWeightedL1 r (polyDivGrad A P) ≤
      d * d * (L * (k : ℝ) ^ 2) * polyWeightedL1 r P := by
  have hPs : P = ∑ u ∈ P.support, P.coeff u • monomial u (1 : ℝ) := by
    conv_lhs => rw [P.as_sum]
    exact Finset.sum_congr rfl fun u _ => monomial_eq_smul' u _
  conv_lhs => rw [hPs, map_sum]
  refine (mul_le_mul_of_nonneg_left (polyWeightedL1_sum_le hr _ _) (sq_nonneg r)).trans ?_
  rw [Finset.mul_sum, polyWeightedL1, Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  rw [map_smul, polyWeightedL1_smul, mul_left_comm]
  have hdeg : (u.degree : ℝ) ≤ k := by exact_mod_cast degree_le_of_mem' hP hu
  calc |P.coeff u| * (r ^ 2 * polyWeightedL1 r (polyDivGrad A (monomial u 1)))
      ≤ |P.coeff u| * (d * d * (L * (u.degree : ℝ) ^ 2) * r ^ u.degree) :=
        mul_le_mul_of_nonneg_left (polyWeightedL1_polyDivGrad_monomial_le hL hr u)
          (abs_nonneg _)
    _ ≤ |P.coeff u| * (d * d * (L * (k : ℝ) ^ 2) * r ^ u.degree) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hdeg 2) hL0) (by positivity))
          (pow_nonneg hr _)) (abs_nonneg _)
    _ = d * d * (L * (k : ℝ) ^ 2) * (|P.coeff u| * r ^ u.degree) := by ring

/-- The constant of the trace correction: `c^{k+1} d² L k²`, `c = flatPreimageConst d k L`. -/
def HalfSpace335.flatTraceConst (d k : ℕ) (L : ℝ) : ℝ :=
  flatPreimageConst d k L ^ (k + 1) * (d * d * (L * (k : ℝ) ^ 2))

theorem flatTraceConst_nonneg {k : ℕ} {L : ℝ} (hL : 0 ≤ L) : 0 ≤ flatTraceConst d k L := by
  have := one_le_flatPreimageConst (d := d) (k := k) hL
  unfold flatTraceConst
  have : 0 ≤ flatPreimageConst d k L := by linarith
  positivity

/-- **Plan gap G3b in the coordinates of the hyperplane `{x_{i₀} = 0}`**: a polynomial `P` of
degree at most `k` agrees on the hyperplane with the `A`-harmonic polynomial `P - x_{i₀}² M` of
degree at most `k`, and `‖x_{i₀}² M‖_r ≤ C(k, d, L) ‖P‖_r` when `|A_{ij}| ≤ L` and
`A_{i₀i₀} ≥ 1`. -/
theorem exists_harmonic_flat_correction {A : Mat d} {i₀ : Fin d} {L : ℝ}
    (hL : ∀ i j, |A i j| ≤ L) (hA : 1 ≤ A i₀ i₀) {r : ℝ} (hr : 0 ≤ r) {k : ℕ}
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ restrictTotalDegree (Fin d) ℝ k) :
    ∃ M : MvPolynomial (Fin d) ℝ, P - X i₀ ^ 2 * M ∈ harmonicPolySpace A k ∧
      polyWeightedL1 r (X i₀ ^ 2 * M) ≤ flatTraceConst d k L * polyWeightedL1 r P := by
  have hL0 : 0 ≤ L := (abs_nonneg _).trans (hL i₀ i₀)
  have hB := flatTraceConst_nonneg (d := d) (k := k) hL0
  rcases Nat.lt_or_ge k 2 with hk | hk
  · refine ⟨0, Submodule.mem_inf.2 ⟨by simpa using hP, LinearMap.mem_ker.2 ?_⟩, ?_⟩
    · rw [mul_zero, sub_zero]
      exact polyDivGrad_eq_zero A (by omega) hP
    · rw [mul_zero, polyWeightedL1_zero]
      exact mul_nonneg hB (polyWeightedL1_nonneg hr P)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have hQ := polyDivGrad_mem_restrictTotalDegree A hP
  obtain ⟨M, hM, hMP, hMb⟩ := exists_flatPreimage hL hA hr hQ
  refine ⟨M, Submodule.mem_inf.2 ⟨?_, LinearMap.mem_ker.2 ?_⟩, ?_⟩
  · refine Submodule.sub_mem _ hP ?_
    rw [mem_restrictTotalDegree] at hM ⊢
    refine (totalDegree_mul _ _).trans ?_
    have : (X i₀ ^ 2 : MvPolynomial (Fin d) ℝ).totalDegree = 2 := by
      rw [totalDegree_X_pow]
    omega
  · rw [map_sub, hMP, sub_self]
  · refine hMb.trans ?_
    have h1 := polyWeightedL1_polyDivGrad_le hL0 hL hr hP
    have hc1 := one_le_flatPreimageConst (d := d) (k := k') hL0
    have hc2 : flatPreimageConst d k' L ≤ flatPreimageConst d (k' + 2) L := by
      unfold flatPreimageConst
      have : ((k' : ℝ) + 2) ^ 2 ≤ (((k' + 2 : ℕ) : ℝ) + 2) ^ 2 := by
        have := (Nat.cast_nonneg k' : (0 : ℝ) ≤ k')
        push_cast; nlinarith
      nlinarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ d + d * d) hL0)
        (sub_nonneg.2 this)]
    have hc3 : flatPreimageConst d k' L ^ (k' + 1) ≤
        flatPreimageConst d (k' + 2) L ^ (k' + 2 + 1) :=
      (pow_le_pow_left₀ (by linarith) hc2 _).trans
        (pow_le_pow_right₀ (hc1.trans hc2) (by omega))
    calc flatPreimageConst d k' L ^ (k' + 1) * r ^ 2 * polyWeightedL1 r (polyDivGrad A P)
        = flatPreimageConst d k' L ^ (k' + 1) * (r ^ 2 * polyWeightedL1 r (polyDivGrad A P)) := by
          ring
      _ ≤ flatPreimageConst d (k' + 2) L ^ (k' + 2 + 1) *
          (d * d * (L * ((k' + 2 : ℕ) : ℝ) ^ 2) * polyWeightedL1 r P) :=
          mul_le_mul hc3 h1 (mul_nonneg (sq_nonneg r) (polyWeightedL1_nonneg hr _))
            (pow_nonneg (by linarith) _)
      _ = flatTraceConst d (k' + 2) L * polyWeightedL1 r P := by
          rw [flatTraceConst]; ring

/-! ## The symmetric part and its entries -/

private theorem pderiv_pderiv_comm' (i j : Fin d) (P : MvPolynomial (Fin d) ℝ) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k h =>
    simp only [pderiv_mul, pderiv_X, map_add, h, Pi.single_apply]
    split_ifs <;> simp
    ring

/-- `∇ · A∇` only sees the symmetric part of `A`. -/
theorem HalfSpace335.polyDivGrad_symmPart (M : Mat d) :
    polyDivGrad ((1 / 2 : ℝ) • (M + M.transpose)) = polyDivGrad M := by
  refine LinearMap.ext fun P => ?_
  rw [polyDivGrad_apply, polyDivGrad_apply]
  have hswap : ∑ i, ∑ j, M.transpose i j • pderiv i (pderiv j P) =
      ∑ i, ∑ j, M i j • pderiv i (pderiv j P) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.transpose_apply, pderiv_pderiv_comm']
  have hsplit : ∀ i j, ((1 / 2 : ℝ) • (M + M.transpose)) i j • pderiv i (pderiv j P) =
      (1 / 2 : ℝ) • (M i j • pderiv i (pderiv j P)) +
        (1 / 2 : ℝ) • (M.transpose i j • pderiv i (pderiv j P)) := by
    intro i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    rw [mul_add, add_smul, mul_smul, mul_smul]
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.smul_sum, hswap]
  rw [← add_smul, add_halves, one_smul]

private theorem dot_unitVector_mulVec_tr (B : Mat d) (a b : Fin d) :
    dot (unitVector a) (B.mulVec (unitVector b)) = B a b := by
  simp [dot, unitVector, Matrix.mulVec, dotProduct, Pi.single_apply]

private theorem dot_add_mulVec_add (B : Mat d) (x y : Vec d) :
    dot (x + y) (B.mulVec (x + y)) = dot x (B.mulVec x) + dot x (B.mulVec y) +
      dot y (B.mulVec x) + dot y (B.mulVec y) := by
  simp only [dot, Matrix.mulVec_add, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  ring

private theorem euclideanSq_unitVector_add {a b : Fin d} (hab : a ≠ b) :
    euclideanSq (unitVector a + unitVector b : Vec d) = 2 := by
  have h := dot_add_mulVec_add (1 : Mat d) (unitVector a) (unitVector b)
  simp only [Matrix.one_mulVec] at h
  rw [euclideanSq, h]
  simp [dot, unitVector, Pi.single_apply, hab, Ne.symm hab]
  norm_num

/-- The entries of the symmetric part of a matrix with the bounds (3.5): `1 ≤ S_{ii}` and
`|S_{ij}| ≤ Λ`. -/
theorem HalfSpace335.symmPart_entries_of_bounds {A : Mat d} {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) :
    (∀ i, 1 ≤ ((1 / 2 : ℝ) • (A + A.transpose)) i i) ∧
      ∀ i j, |((1 / 2 : ℝ) • (A + A.transpose)) i j| ≤ Λ := by
  have hS : ∀ i j, ((1 / 2 : ℝ) • (A + A.transpose)) i j = (A i j + A j i) / 2 := by
    intro i j; simp [Matrix.smul_apply, Matrix.transpose_apply]; ring
  have hdiag : ∀ i, 1 ≤ A i i ∧ A i i ≤ Λ := by
    intro i
    have h := hA (unitVector i)
    rw [dot_unitVector_mulVec_tr] at h
    have h1 : euclideanSq (unitVector i : Vec d) = 1 := by
      simp [euclideanSq, dot, unitVector, Pi.single_apply]
    rw [h1, mul_one] at h
    exact h
  refine ⟨fun i => by rw [hS]; linarith [hdiag i], fun i j => ?_⟩
  rw [hS]
  by_cases hij : i = j
  · subst hij
    have := hdiag i
    rw [abs_le]; constructor <;> linarith
  · have h := hA (unitVector i + unitVector j)
    rw [dot_add_mulVec_add, dot_unitVector_mulVec_tr, dot_unitVector_mulVec_tr,
      dot_unitVector_mulVec_tr, dot_unitVector_mulVec_tr, euclideanSq_unitVector_add hij] at h
    have := hdiag i
    have := hdiag j
    rw [abs_le]; constructor <;> linarith

/-- The bounds (3.5) are invariant under conjugation by a symmetric orthogonal matrix. -/
theorem homogenizedMatrixBounds_conj_orth {A F : Mat d} {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hFt : F.transpose = F) (hFF : F * F = 1) :
    HomogenizedMatrixBounds (F * A * F.transpose) Λ := by
  intro ξ
  have e1 : dot ξ ((F * A * F.transpose).mulVec ξ) =
      dot (F.mulVec ξ) (A.mulVec (F.mulVec ξ)) := by
    rw [hFt, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact (dot_mulVec_left_of_orth hFt ξ _).symm
  have e2 : euclideanSq (F.mulVec ξ) = euclideanSq ξ := by
    unfold euclideanSq
    rw [dot_mulVec_left_of_orth hFt, mulVec_mulVec_self_of_orth hFF]
  rw [e1, ← e2]
  exact hA _

/-! ## Polynomial traces on `∂H_e` -/

theorem polyWeightedL1_rename_succ {n : ℕ} (r : ℝ) (τ : MvPolynomial (Fin n) ℝ) :
    polyWeightedL1 r (rename Fin.succ τ) = polyWeightedL1 r τ := by
  classical
  rw [polyWeightedL1, support_rename_of_injective (Fin.succ_injective n),
    Finset.sum_image fun u _ v _ h => Finsupp.mapDomain_injective (Fin.succ_injective n) h]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [coeff_rename_mapDomain _ (Fin.succ_injective n), Finsupp.degree_mapDomain]

section Trace

variable {n : ℕ}

/-- **Plan gap G3b**: every polynomial `τ` of degree at most `k` on `∂H_e` (in the coordinates
`y ↦ M(y, 0)` of `halfSpaceChart`) is the trace of an `ā`-harmonic polynomial `q ∈ Ā_k`, with
`|q| ≤ C(k, d, Λ) ‖τ‖_r` on `B_r`. Rotation `halfSpaceFrame` to `∂H_e = {x₀ = 0}`, then
`exists_harmonic_flat_correction` for the symmetric part of the rotated matrix. -/
theorem exists_harmonicPolys_trace {Λ : ℝ} {A : Mat (n + 1)} (hA : HomogenizedMatrixBounds A Λ)
    {e : Vec (n + 1)} (he : euclideanNorm e = 1) (k : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (τ : MvPolynomial (Fin n) ℝ) (hτ : τ.totalDegree ≤ k) :
    ∃ q : MvPolynomial (Fin (n + 1)) ℝ, q.totalDegree ≤ k ∧
      (fun x => eval x q) ∈ harmonicPolys A k ∧
      (∀ y : Fin n → ℝ, eval (halfSpaceChart he (y, 0)) q = eval y τ) ∧
      ∀ x : Vec (n + 1), euclideanNorm x ≤ r →
        |eval x q| ≤ (1 + flatTraceConst (n + 1) k Λ) * polyWeightedL1 r τ := by
  set F := halfSpaceFrame he with hFdef
  obtain ⟨hFt, hFF, -⟩ := halfSpaceFrame_spec he
  set A' := F * A * F.transpose with hA'
  set S := (1 / 2 : ℝ) • (A' + A'.transpose) with hSdef
  obtain ⟨hS0, hSL⟩ := symmPart_entries_of_bounds (homogenizedMatrixBounds_conj_orth hA hFt hFF)
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (hSL 0 0)
  set P' : MvPolynomial (Fin (n + 1)) ℝ := rename Fin.succ τ with hP'
  have hP'k : P' ∈ restrictTotalDegree (Fin (n + 1)) ℝ k :=
    (mem_restrictTotalDegree _ _ _).2 ((totalDegree_rename_le _ _).trans hτ)
  obtain ⟨M, hMh, hMb⟩ := exists_harmonic_flat_correction (i₀ := 0) hSL (hS0 0) hr hP'k
  set q' := P' - X 0 ^ 2 * M with hq'
  obtain ⟨hq'k, hq'0⟩ := Submodule.mem_inf.1 hMh
  replace hq'0 : polyDivGrad S q' = 0 := LinearMap.mem_ker.1 hq'0
  have hdeg : (compMat F q').totalDegree ≤ k :=
    (totalDegree_compMat_le F q').trans ((mem_restrictTotalDegree _ _ _).1 hq'k)
  refine ⟨compMat F q', hdeg, ?_, fun y => ?_, fun x hx => ?_⟩
  · refine (mem_harmonicPolys_iff A hdeg).2 (Submodule.mem_inf.2
      ⟨(mem_restrictTotalDegree _ _ _).2 hdeg, LinearMap.mem_ker.2 ?_⟩)
    rw [polyDivGrad_compMat, ← polyDivGrad_symmPart, hq'0, map_zero]
  · rw [eval_compMat, halfSpaceChart, kadlecChartCLM_apply, hFt, mulVec_mulVec_self_of_orth hFF,
      hq', map_sub, map_mul, map_pow, eval_X, hP', eval_rename]
    simp only [Fin.insertNth_apply_same]
    have : (Fin.insertNth 0 (0 : ℝ) y ∘ Fin.succ) = y := by
      funext j
      simp only [Function.comp_apply]
      rw [← Fin.succAbove_zero, Fin.insertNth_apply_succAbove]
    rw [this]
    ring
  · rw [eval_compMat]
    have hcoord : ∀ i, |F.mulVec x i| ≤ r := fun i =>
      (abs_apply_le_euclideanNorm _ i).trans
        ((euclideanNorm_mulVec_of_orth hFt hFF x).symm ▸ hx)
    refine (abs_eval_le_polyWeightedL1 hcoord q').trans ?_
    have hsub : polyWeightedL1 r q' ≤ polyWeightedL1 r P' + polyWeightedL1 r (X 0 ^ 2 * M) := by
      rw [hq', sub_eq_add_neg, ← neg_one_smul ℝ (X 0 ^ 2 * M)]
      refine (polyWeightedL1_add_le hr _ _).trans ?_
      rw [polyWeightedL1_smul, abs_neg, abs_one, one_mul]
    rw [polyWeightedL1_rename_succ] at hsub hMb
    linarith

end Trace

end QSH
