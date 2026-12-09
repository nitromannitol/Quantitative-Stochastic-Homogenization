import QuantitativeStochasticHomogenization.Front.Notation
import QuantitativeStochasticHomogenization.Ch03.Sec03.PolynomialDimension

/-!
# Dimension of the `ā`-harmonic polynomials: a partial form of (3.42)

On the algebraic space of real polynomials in `d` variables, the operator
`∇ · A∇ = ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ` (`polyDivGrad A`) maps polynomials of degree at most `k + 2` onto the
polynomials of degree at most `k` as soon as some diagonal entry `A i₀ i₀` is nonzero
(`map_polyDivGrad_restrictTotalDegree`): `∇ · A∇ (x^{u + 2 e_{i₀}})` is a nonzero multiple of `x^u`
plus monomials of the same degree with a larger exponent of `x_{i₀}`, so the monomials of degree at
most `k` are reached by a downward induction on that exponent. The kernel on degree at most `k` is
the space `Ā_k` of `A`-harmonic polynomials (`harmonicPolySpace A k`), so for `A` positive definite,
`dim Ā_{k+2} + C(d+k, k) = C(d+k+2, k+2)` and, by Pascal's rule,
`dim Ā_k = C(d+k-1, k) + C(d+k-2, k-1)` for `k ≥ 1` (`finrank_harmonicPolySpace_eq_choose_add`).

This is a PARTIAL form of (3.42): only its `ā` half (`dim Ā_k` equals the printed count), on the
algebraic space of polynomials. The link to the functions `harmonicPolys` and the equality
`dim A_k = dim Ā_k` are not part of this module.
-/

open MvPolynomial Module

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The operator `∇ · A∇ = ∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼ` on real polynomials in `d` variables. -/
def polyDivGrad (A : Mat d) : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  ∑ i, ∑ j, A i j •
    ((MvPolynomial.pderiv i).toLinearMap ∘ₗ (MvPolynomial.pderiv j).toLinearMap)

/-- The `A`-harmonic polynomials of degree at most `k`: the space `Ā_k` (the `ā` half of (3.42)),
on the algebraic space of polynomials. -/
def harmonicPolySpace (A : Mat d) (k : ℕ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  restrictTotalDegree (Fin d) ℝ k ⊓ LinearMap.ker (polyDivGrad A)

theorem polyDivGrad_apply (A : Mat d) (P : MvPolynomial (Fin d) ℝ) :
    polyDivGrad A P =
      ∑ i, ∑ j, A i j • MvPolynomial.pderiv i (MvPolynomial.pderiv j P) := by
  simp [polyDivGrad, LinearMap.sum_apply]

theorem polyDivGrad_monomial (A : Mat d) (t : Fin d →₀ ℕ) :
    polyDivGrad A (monomial t 1) = ∑ i, ∑ j, monomial (t - Finsupp.single j 1 - Finsupp.single i 1)
      (A i j * ((t j : ℝ) * ((t - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℝ))) := by
  simp [polyDivGrad_apply, smul_monomial]

private theorem monomial_eq_smul (u : Fin d →₀ ℕ) (c : ℝ) :
    monomial u c = c • monomial u (1 : ℝ) := by
  rw [smul_monomial, smul_eq_mul, mul_one]

private theorem degree_tsub_single {t : Fin d →₀ ℕ} {j : Fin d} (h : t j ≠ 0) :
    (t - Finsupp.single j 1 : Fin d →₀ ℕ).degree + 1 = t.degree := by
  have hle : Finsupp.single j 1 ≤ t := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h)
  conv_rhs => rw [← tsub_add_cancel_of_le hle]
  rw [map_add, Finsupp.degree_single]

/-- A term of `∇ · A∇ x^t` with nonzero coefficient has degree `deg t - 2`. -/
private theorem degree_term {t : Fin d →₀ ℕ} {i j : Fin d}
    (h : (t j : ℝ) * ((t - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℝ) ≠ 0) :
    (t - Finsupp.single j 1 - Finsupp.single i 1 : Fin d →₀ ℕ).degree + 2 = t.degree := by
  have hj : t j ≠ 0 := fun h0 => h (by rw [h0, Nat.cast_zero, zero_mul])
  have hi : (t - Finsupp.single j 1 : Fin d →₀ ℕ) i ≠ 0 := fun h0 =>
    h (by rw [h0, Nat.cast_zero, mul_zero])
  have h1 := degree_tsub_single hj
  have h2 := degree_tsub_single hi
  omega

private theorem monomial_mem_restrictTotalDegree {u : Fin d →₀ ℕ} {k : ℕ} (c : ℝ)
    (h : u.degree ≤ k) : monomial u c ∈ restrictTotalDegree (Fin d) ℝ k := by
  rw [restrictTotalDegree, mem_restrictSupport_iff]
  intro v hv
  rw [Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hv))]
  exact h

private theorem degree_le_of_mem {P : MvPolynomial (Fin d) ℝ} {k : ℕ}
    (hP : P ∈ restrictTotalDegree (Fin d) ℝ k) {u : Fin d →₀ ℕ} (hu : u ∈ P.support) :
    u.degree ≤ k := by
  rw [restrictTotalDegree, mem_restrictSupport_iff] at hP
  exact hP (Finset.mem_coe.2 hu)

/-- `∇ · A∇` maps polynomials of degree at most `k + 2` to polynomials of degree at most `k`. -/
theorem polyDivGrad_mem_restrictTotalDegree (A : Mat d) {k : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ restrictTotalDegree (Fin d) ℝ (k + 2)) :
    polyDivGrad A P ∈ restrictTotalDegree (Fin d) ℝ k := by
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun u hu => ?_
  rw [monomial_eq_smul, map_smul, polyDivGrad_monomial]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_)
  by_cases h : (u j : ℝ) * ((u - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℝ) = 0
  · rw [h, mul_zero, map_zero]
    exact Submodule.zero_mem _
  · have := degree_term h
    have := degree_le_of_mem hP hu
    exact monomial_mem_restrictTotalDegree _ (by omega)

/-- `∇ · A∇` vanishes on the affine polynomials. -/
theorem polyDivGrad_eq_zero (A : Mat d) {k : ℕ} (hk : k ≤ 1) {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ restrictTotalDegree (Fin d) ℝ k) : polyDivGrad A P = 0 := by
  rw [P.as_sum, map_sum]
  refine Finset.sum_eq_zero fun u hu => ?_
  rw [monomial_eq_smul, map_smul, polyDivGrad_monomial]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_)
  by_cases h : (u j : ℝ) * ((u - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℝ) = 0
  · rw [h, mul_zero, map_zero]
  · have := degree_term h
    have := degree_le_of_mem hP hu
    omega

/-- Every monomial of degree at most `k` is `∇ · A∇` of a polynomial of degree at most `k + 2`:
`∇ · A∇ x^{u + 2 e_{i₀}}` is `A i₀ i₀ (u i₀ + 2)(u i₀ + 1) x^u` plus monomials of the same degree
with a larger exponent of `x_{i₀}`, handled by a downward induction on `u i₀`. -/
theorem monomial_mem_map_polyDivGrad {A : Mat d} {i₀ : Fin d} (hA : A i₀ i₀ ≠ 0) (k : ℕ)
    (u : Fin d →₀ ℕ) (hu : u.degree ≤ k) :
    monomial u (1 : ℝ) ∈ (restrictTotalDegree (Fin d) ℝ (k + 2)).map (polyDivGrad A) := by
  set V := (restrictTotalDegree (Fin d) ℝ (k + 2)).map (polyDivGrad A)
  suffices H : ∀ m, ∀ u : Fin d →₀ ℕ, k - u i₀ = m → u.degree ≤ k → monomial u (1 : ℝ) ∈ V from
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
  have hterm : ∀ i j, (i ≠ i₀ ∨ j ≠ i₀) → monomial (t - Finsupp.single j 1 - Finsupp.single i 1)
      (A i j * ((t j : ℝ) * ((t - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℝ))) ∈ V := by
    intro i j hij
    by_cases h : (t j : ℝ) * ((t - Finsupp.single j 1 : Fin d →₀ ℕ) i : ℝ) = 0
    · rw [h, mul_zero, map_zero]
      exact Submodule.zero_mem _
    · have hdeg := degree_term h
      have hv0 : u i₀ < (t - Finsupp.single j 1 - Finsupp.single i 1 : Fin d →₀ ℕ) i₀ := by
        simp only [Finsupp.tsub_apply, Finsupp.single_apply]
        rcases hij with hi | hj
        · simp only [hi, ite_false]; split_ifs <;> omega
        · simp only [hj, ite_false]; split_ifs <;> omega
      have hle := Finsupp.le_degree i₀ (t - Finsupp.single j 1 - Finsupp.single i 1)
      rw [monomial_eq_smul]
      exact Submodule.smul_mem _ _ (ih _ (by omega) _ rfl (by omega))
  have hmem : polyDivGrad A (monomial t 1) ∈ V :=
    Submodule.mem_map_of_mem (monomial_mem_restrictTotalDegree 1 (by omega))
  rw [polyDivGrad_monomial, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hmem
  have h1 := Submodule.sum_mem V (t := Finset.univ.erase i₀) fun j hj =>
    hterm i₀ j (Or.inr (Finset.ne_of_mem_erase hj))
  have h2 := Submodule.sum_mem V (t := Finset.univ.erase i₀) fun i hi =>
    Submodule.sum_mem V (t := Finset.univ) fun j _ => hterm i j (Or.inl (Finset.ne_of_mem_erase hi))
  have h00 := V.sub_mem (V.sub_mem hmem h2) h1
  rw [add_sub_cancel_right, add_sub_cancel_right, htu, Finsupp.tsub_apply, ht0,
    Finsupp.single_eq_same] at h00
  have hc : A i₀ i₀ * (((u i₀ + 2 : ℕ) : ℝ) * ((u i₀ + 2 - 1 : ℕ) : ℝ)) ≠ 0 :=
    mul_ne_zero hA (mul_ne_zero (by positivity) (by norm_cast; omega))
  rw [monomial_eq_smul] at h00
  have := V.smul_mem (A i₀ i₀ * (((u i₀ + 2 : ℕ) : ℝ) * ((u i₀ + 2 - 1 : ℕ) : ℝ)))⁻¹ h00
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- `∇ · A∇` maps the polynomials of degree at most `k + 2` onto those of degree at most `k`. -/
theorem map_polyDivGrad_restrictTotalDegree {A : Mat d} {i₀ : Fin d} (hA : A i₀ i₀ ≠ 0)
    (k : ℕ) : (restrictTotalDegree (Fin d) ℝ (k + 2)).map (polyDivGrad A) =
      restrictTotalDegree (Fin d) ℝ k := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun P hP =>
    polyDivGrad_mem_restrictTotalDegree A hP) fun P hP => ?_
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun u hu => ?_
  rw [monomial_eq_smul]
  exact Submodule.smul_mem _ _ (monomial_mem_map_polyDivGrad hA k u (degree_le_of_mem hP hu))

/-- Rank–nullity for `∇ · A∇` from degree `k + 2` onto degree `k`:
`dim Ā_{k+2} + C(d+k, k) = C(d+k+2, k+2)`. -/
theorem finrank_harmonicPolySpace_add {A : Mat d} {i₀ : Fin d} (hA : A i₀ i₀ ≠ 0) (k : ℕ) :
    finrank ℝ (harmonicPolySpace A (k + 2)) + (d + k).choose k = (d + k + 2).choose (k + 2) := by
  set p := restrictTotalDegree (Fin d) ℝ (k + 2)
  have h := (polyDivGrad A ∘ₗ p.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, map_polyDivGrad_restrictTotalDegree hA,
    finrank_restrictTotalDegree, finrank_restrictTotalDegree, LinearMap.ker_comp,
    (Submodule.equivMapOfInjective _ p.injective_subtype _).finrank_eq,
    Submodule.map_comap_subtype] at h
  rw [show d + k + 2 = d + (k + 2) by omega, ← h, add_comm]
  rfl

/-- For `k ≤ 1` every polynomial of degree at most `k` is `A`-harmonic. -/
theorem harmonicPolySpace_eq_of_le_one (A : Mat d) {k : ℕ} (hk : k ≤ 1) :
    harmonicPolySpace A k = restrictTotalDegree (Fin d) ℝ k :=
  inf_eq_left.2 fun _ hP => polyDivGrad_eq_zero A hk hP

theorem finrank_harmonicPolySpace_zero (A : Mat d) : finrank ℝ (harmonicPolySpace A 0) = 1 := by
  rw [harmonicPolySpace_eq_of_le_one A zero_le_one, finrank_restrictTotalDegree,
    Nat.choose_zero_right]

/-- `dim Ā_k = C(d+k, k) - C(d+k-2, k-2)` for `k ≥ 2` and `A` positive definite. -/
theorem finrank_harmonicPolySpace_eq_choose_sub {A : Mat d} (hA : A.PosDef) (hd : 0 < d) {k : ℕ}
    (hk : 2 ≤ k) :
    finrank ℝ (harmonicPolySpace A k) = (d + k).choose k - (d + k - 2).choose (k - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have h := finrank_harmonicPolySpace_add (hA.diag_pos (i := ⟨0, hd⟩)).ne' j
  rw [show d + (j + 2) - 2 = d + j by omega, show j + 2 - 2 = j by omega,
    show d + (j + 2) = d + j + 2 by omega]
  omega

/-- **A partial form of (3.42)**, its `ā` half on the algebraic polynomials: the dimension count
`dim Ā_k = C(d+k-1, k) + C(d+k-2, k-1)` for `k ≥ 1` and `A` positive definite. The link to
`harmonicPolys` and `dim A_k = dim Ā_k` are not stated here. -/
theorem finrank_harmonicPolySpace_eq_choose_add {A : Mat d} (hA : A.PosDef) (hd : 0 < d) {k : ℕ}
    (hk : 1 ≤ k) :
    finrank ℝ (harmonicPolySpace A k) = (d + k - 1).choose k + (d + k - 2).choose (k - 1) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show e + 1 + (j + 1) - 1 = e + j + 1 by omega, show e + 1 + (j + 1) - 2 = e + j by omega,
    Nat.add_sub_cancel]
  rcases j with _ | j
  · rw [harmonicPolySpace_eq_of_le_one A le_rfl, finrank_restrictTotalDegree]
    simp [Nat.choose_one_right]
  · have h := finrank_harmonicPolySpace_add (hA.diag_pos (i := ⟨0, hd⟩)).ne' j
    have p1 :
        (e + j + 3).choose (j + 2) = (e + j + 2).choose (j + 1) + (e + j + 2).choose (j + 2) :=
      Nat.choose_succ_succ _ _
    have p2 : (e + j + 2).choose (j + 1) = (e + j + 1).choose j + (e + j + 1).choose (j + 1) :=
      Nat.choose_succ_succ _ _
    rw [show e + 1 + j + 2 = e + j + 3 by omega, show e + 1 + j = e + j + 1 by omega] at h
    show finrank ℝ (harmonicPolySpace A (j + 2)) =
      (e + j + 2).choose (j + 2) + (e + j + 1).choose (j + 1)
    omega

end QSH
