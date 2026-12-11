import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPolynomialWeak
import QuantitativeStochasticHomogenization.Ch08.Sec04.Statements

/-!
# (8.39), the deterministic half: `dim Ā_k(Q_∞) = (d + k choose d)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.4, (8.39), AKM.txt 19806–19809: "dim(A_k(Q_∞)) = dim(Ā_k(Q_∞)) = (d+k choose d)".

Filled gap (AKM.txt 19806–19809): the print states the dimension of `Ā_k(Q_∞)` without proof.
The argument here is the one recorded in the docstring of the statement: the map `P ↦ P(·, 0)`
is a bijection from the `A`-caloric polynomials of parabolic degree at most `k` onto the spatial
polynomials of degree at most `k`, with inverse `q ↦ ∑ₘ tᵐ (∑ᵢⱼ Aᵢⱼ ∂ⱼ∂ᵢ)ᵐ q / m!`.

* The caloric polynomials are the image, under the injective linear map `P ↦ evalSpaceTime P`, of
  the subspace `caloricSubmodule A k` of space-time polynomials of parabolic degree at most `k`
  with `∂ₜP = ∑ᵢⱼ Aᵢⱼ ∂ⱼ∂ᵢP` (`caloricPolys_eq_map`); so their span has the dimension of that
  subspace.
* Writing `P = ∑ₘ tᵐ cₘ(x)` (`MvPolynomial.optionEquivLeft`), the equation reads
  `(m + 1) cₘ₊₁ = L cₘ` with `L = ∑ᵢⱼ Aᵢⱼ ∂ⱼ∂ᵢ`, so `P` is determined by `c₀ = P(·, 0)`
  (`eq_zero_of_heat_of_coeff_zero`), and `caloricLift` is the inverse
  (`coeff_zero_caloricLift`): `L` lowers the degree by two, so `L^{k+1} q = 0` when
  `deg q ≤ k`.
* The spatial polynomials of degree at most `k` have the monomial basis, indexed by the
  exponents `n` with `|n| ≤ k`, and there are `(d + k choose d)` of them (stars and bars,
  `Sym.card_sym_eq_choose`).
-/

noncomputable section

namespace QSH

variable {d : ℕ}

namespace CaloricDimension

/-! ### Evaluation of space-time polynomials -/

/-- `P ↦ ((x, t) ↦ P(t, x))` as a linear map. -/
def evalSpaceTimeLinear (d : ℕ) :
    MvPolynomial (Option (Fin d)) ℝ →ₗ[ℝ] (Vec d × ℝ → ℝ) where
  toFun := evalSpaceTime
  map_add' P Q := funext fun z => by simp [evalSpaceTime]
  map_smul' c P := funext fun z => by simp [evalSpaceTime, MvPolynomial.smul_eq_C_mul]

/-- A space-time polynomial is determined by its values (`ℝ` is infinite). -/
theorem evalSpaceTimeLinear_injective : Function.Injective (evalSpaceTimeLinear d) := by
  intro P Q h
  apply MvPolynomial.funext
  intro x
  have hx : x = fun i : Option (Fin d) => i.elim (x none) (fun j => x (some j)) := by
    funext i
    cases i <;> rfl
  have h' : evalSpaceTime P ((fun j => x (some j)), x none) =
      evalSpaceTime Q ((fun j => x (some j)), x none) :=
    congrFun h ((fun j => x (some j)), x none)
  rw [hx]
  exact h'

/-! ### The heat operator on polynomials -/

/-- The operator `P ↦ ∑ᵢⱼ Aᵢⱼ ∂ⱼ∂ᵢP` on space-time polynomials. -/
def heatOp (A : Mat d) : Module.End ℝ (MvPolynomial (Option (Fin d)) ℝ) :=
  ∑ i, ∑ j, A i j • ((MvPolynomial.pderiv (R := ℝ) (some j) :
      MvPolynomial (Option (Fin d)) ℝ →ₗ[ℝ] MvPolynomial (Option (Fin d)) ℝ).comp
    (MvPolynomial.pderiv (R := ℝ) (some i) :
      MvPolynomial (Option (Fin d)) ℝ →ₗ[ℝ] MvPolynomial (Option (Fin d)) ℝ))

theorem heatOp_apply (A : Mat d) (P : MvPolynomial (Option (Fin d)) ℝ) :
    heatOp A P = ∑ i, ∑ j, A i j •
      MvPolynomial.pderiv (some j) (MvPolynomial.pderiv (some i) P) := by
  simp [heatOp]

/-- The operator `q ↦ ∑ᵢⱼ Aᵢⱼ ∂ⱼ∂ᵢq` on spatial polynomials. -/
def spaceHeatOp (A : Mat d) : Module.End ℝ (MvPolynomial (Fin d) ℝ) :=
  ∑ i, ∑ j, A i j • ((MvPolynomial.pderiv (R := ℝ) j :
      MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ).comp
    (MvPolynomial.pderiv (R := ℝ) i : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ))

theorem spaceHeatOp_apply (A : Mat d) (q : MvPolynomial (Fin d) ℝ) :
    spaceHeatOp A q = ∑ i, ∑ j, A i j • MvPolynomial.pderiv j (MvPolynomial.pderiv i q) := by
  simp [spaceHeatOp]

/-- The caloric residual of a polynomial is the polynomial `∂ₜP - ∑ᵢⱼ Aᵢⱼ ∂ⱼ∂ᵢP`. -/
theorem caloricResidual_evalSpaceTime (A : Mat d) (P : MvPolynomial (Option (Fin d)) ℝ)
    (z : Vec d × ℝ) :
    caloricResidual A (evalSpaceTime P) z =
      evalSpaceTime (MvPolynomial.pderiv none P - heatOp A P) z := by
  unfold caloricResidual
  simp_rw [parTimeDeriv_evalSpaceTime, euclideanCoordSecondDeriv_evalSpaceTime]
  simp [heatOp_apply, evalSpaceTime, MvPolynomial.smul_eq_C_mul, map_sum]

/-- The space-time polynomials of parabolic degree at most `k` with `∂ₜP = ∑ᵢⱼ Aᵢⱼ ∂ⱼ∂ᵢP`. -/
def caloricSubmodule (A : Mat d) (k : ℕ) : Submodule ℝ (MvPolynomial (Option (Fin d)) ℝ) :=
  Submodule.comap (MvPolynomial.bind₁ (parabolicSubstitution d)).toLinearMap
      (MvPolynomial.restrictTotalDegree (Option (Fin d)) ℝ k) ⊓
    LinearMap.ker ((MvPolynomial.pderiv (R := ℝ) (none : Option (Fin d)) :
      MvPolynomial (Option (Fin d)) ℝ →ₗ[ℝ] MvPolynomial (Option (Fin d)) ℝ) - heatOp A)

theorem mem_caloricSubmodule {A : Mat d} {k : ℕ} {P : MvPolynomial (Option (Fin d)) ℝ} :
    P ∈ caloricSubmodule A k ↔
      parabolicDegree P ≤ k ∧ MvPolynomial.pderiv none P - heatOp A P = 0 := by
  rw [caloricSubmodule, Submodule.mem_inf, Submodule.mem_comap, LinearMap.mem_ker]
  exact Iff.and (MvPolynomial.mem_restrictTotalDegree _ _ _) Iff.rfl

/-- **`Ā_k` is the image of `caloricSubmodule A k` under evaluation.** -/
theorem caloricPolys_eq_map (A : Mat d) (k : ℕ) :
    caloricPolys A k =
      ((caloricSubmodule A k).map (evalSpaceTimeLinear d) : Set (Vec d × ℝ → ℝ)) := by
  ext p
  rw [SetLike.mem_coe, Submodule.mem_map]
  constructor
  · rintro ⟨⟨P, hP, hPe⟩, hc⟩
    have hp : p = evalSpaceTime P := funext hPe
    subst hp
    refine ⟨P, mem_caloricSubmodule.2 ⟨hP, ?_⟩, rfl⟩
    apply evalSpaceTimeLinear_injective
    funext z
    have h := hc z
    rw [caloricResidual_evalSpaceTime] at h
    rw [map_zero]
    exact h
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨hdeg, hcal⟩ := mem_caloricSubmodule.1 hP
    refine ⟨⟨P, hdeg, fun z => rfl⟩, fun z => ?_⟩
    show caloricResidual A (evalSpaceTime P) z = 0
    rw [caloricResidual_evalSpaceTime, hcal]
    simp [evalSpaceTime]

/-! ### Expansion in powers of `t` -/

theorem optionEquivLeft_pderiv_none (P : MvPolynomial (Option (Fin d)) ℝ) :
    MvPolynomial.optionEquivLeft ℝ (Fin d) (MvPolynomial.pderiv none P) =
      Polynomial.derivative (MvPolynomial.optionEquivLeft ℝ (Fin d) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j h =>
    cases j with
    | none =>
      simp [h, Polynomial.derivative_mul]
      ring
    | some i =>
      simp [h, Polynomial.derivative_mul]
      ring

theorem coeff_optionEquivLeft_pderiv_some (i : Fin d) (P : MvPolynomial (Option (Fin d)) ℝ)
    (m : ℕ) :
    (MvPolynomial.optionEquivLeft ℝ (Fin d) (MvPolynomial.pderiv (some i) P)).coeff m =
      MvPolynomial.pderiv i ((MvPolynomial.optionEquivLeft ℝ (Fin d) P).coeff m) := by
  induction P using MvPolynomial.induction_on generalizing m with
  | C a =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp [Polynomial.coeff_C, hm.ne']
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j h =>
    cases j with
    | none =>
      cases m with
      | zero => simp
      | succ m => simp [h]
    | some l =>
      by_cases hl : l = i
      · subst hl
        simp [h, Polynomial.coeff_mul_C]
      · have hl' : (some l : Option (Fin d)) ≠ some i := fun e => hl (Option.some_injective _ e)
        simp [h, Polynomial.coeff_mul_C, hl, hl']

theorem coeff_optionEquivLeft_heatOp (A : Mat d) (P : MvPolynomial (Option (Fin d)) ℝ)
    (m : ℕ) :
    (MvPolynomial.optionEquivLeft ℝ (Fin d) (heatOp A P)).coeff m =
      spaceHeatOp A ((MvPolynomial.optionEquivLeft ℝ (Fin d) P).coeff m) := by
  simp [heatOp_apply, spaceHeatOp_apply, Polynomial.finsetSum_coeff,
    coeff_optionEquivLeft_pderiv_some]

/-- **A caloric polynomial vanishing at `t = 0` is zero**: its coefficients `cₘ` in `t` satisfy
`(m + 1) cₘ₊₁ = L cₘ` and `c₀ = 0`. -/
theorem eq_zero_of_heat_of_coeff_zero {A : Mat d} {P : MvPolynomial (Option (Fin d)) ℝ}
    (hP : MvPolynomial.pderiv none P - heatOp A P = 0)
    (h0 : (MvPolynomial.optionEquivLeft ℝ (Fin d) P).coeff 0 = 0) : P = 0 := by
  have hrec : ∀ m : ℕ, (MvPolynomial.optionEquivLeft ℝ (Fin d) P).coeff (m + 1) *
      ((m : MvPolynomial (Fin d) ℝ) + 1) =
      spaceHeatOp A ((MvPolynomial.optionEquivLeft ℝ (Fin d) P).coeff m) := by
    intro m
    have h := congrArg (fun Q => (MvPolynomial.optionEquivLeft ℝ (Fin d) Q).coeff m) hP
    simp only [map_sub, Polynomial.coeff_sub, optionEquivLeft_pderiv_none,
      Polynomial.coeff_derivative, coeff_optionEquivLeft_heatOp, map_zero,
      Polynomial.coeff_zero] at h
    exact sub_eq_zero.1 h
  have hall : ∀ m, (MvPolynomial.optionEquivLeft ℝ (Fin d) P).coeff m = 0 := by
    intro m
    induction m with
    | zero => exact h0
    | succ m ih =>
      have h := hrec m
      rw [ih, map_zero] at h
      exact (mul_eq_zero.1 h).resolve_right (Nat.cast_add_one_ne_zero m)
  have hF : MvPolynomial.optionEquivLeft ℝ (Fin d) P = 0 :=
    Polynomial.ext fun m => by rw [hall m, Polynomial.coeff_zero]
  exact (MvPolynomial.optionEquivLeft ℝ (Fin d)).injective (by rw [hF, map_zero])

/-! ### Degrees -/

theorem optionEquivLeft_bind₁_parabolicSubstitution (P : MvPolynomial (Option (Fin d)) ℝ) :
    MvPolynomial.optionEquivLeft ℝ (Fin d) (MvPolynomial.bind₁ (parabolicSubstitution d) P) =
      Polynomial.expand (MvPolynomial (Fin d) ℝ) 2
        (MvPolynomial.optionEquivLeft ℝ (Fin d) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j h =>
    cases j with
    | none => simp [h, parabolicSubstitution]
    | some i => simp [h, parabolicSubstitution]

/-- The value at `t = 0` has degree at most the parabolic degree. -/
theorem totalDegree_coeff_zero_le (P : MvPolynomial (Option (Fin d)) ℝ) :
    ((MvPolynomial.optionEquivLeft ℝ (Fin d) P).coeff 0).totalDegree ≤ parabolicDegree P := by
  have h := MvPolynomial.totalDegree_coeff_optionEquivLeft_le ℝ (Fin d)
    (MvPolynomial.bind₁ (parabolicSubstitution d) P) 0
  rw [optionEquivLeft_bind₁_parabolicSubstitution, Polynomial.coeff_expand two_pos] at h
  simpa [parabolicDegree] using h

/-- A partial derivative lowers the total degree by one. -/
theorem totalDegree_pderiv_le {σ : Type*} (i : σ) (p : MvPolynomial σ ℝ) :
    (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  refine Finset.sup_le fun m hm => ?_
  have hc : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h0
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv, h0, zero_mul] at hm
    exact hm rfl
  have h1 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hc)
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at h1
  show (m.sum fun _ e => e) ≤ _
  omega

theorem pderiv_eq_zero_of_totalDegree_eq_zero {σ : Type*} (i : σ) {p : MvPolynomial σ ℝ}
    (hp : p.totalDegree = 0) : MvPolynomial.pderiv i p = 0 := by
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 hp, MvPolynomial.pderiv_C]

/-- `L` lowers the total degree by two (or gives `0`). -/
theorem spaceHeatOp_degree (A : Mat d) (q : MvPolynomial (Fin d) ℝ) :
    spaceHeatOp A q = 0 ∨ (spaceHeatOp A q).totalDegree + 2 ≤ q.totalDegree := by
  by_cases hq : q.totalDegree ≤ 1
  · left
    rw [spaceHeatOp_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have h1 : (MvPolynomial.pderiv i q).totalDegree = 0 := by
      have := totalDegree_pderiv_le i q
      omega
    rw [pderiv_eq_zero_of_totalDegree_eq_zero j h1, smul_zero]
  · right
    have h : (spaceHeatOp A q).totalDegree ≤ q.totalDegree - 2 := by
      rw [spaceHeatOp_apply]
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ =>
        MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
      refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
      have h1 := totalDegree_pderiv_le j (MvPolynomial.pderiv i q)
      have h2 := totalDegree_pderiv_le i q
      omega
    omega

/-- `Lᵐ q` is `0` or has degree at most `deg q - 2m`. -/
theorem spaceHeatOp_pow_degree (A : Mat d) {q : MvPolynomial (Fin d) ℝ} {k : ℕ}
    (hq : q.totalDegree ≤ k) (m : ℕ) :
    (spaceHeatOp A ^ m) q = 0 ∨ ((spaceHeatOp A ^ m) q).totalDegree + 2 * m ≤ k := by
  induction m with
  | zero => exact Or.inr (by simpa using hq)
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply]
    rcases ih with h | h
    · left
      rw [h, map_zero]
    · rcases spaceHeatOp_degree A ((spaceHeatOp A ^ m) q) with h' | h'
      · exact Or.inl h'
      · right
        omega

/-! ### The inverse map `q ↦ ∑ₘ tᵐ Lᵐ q / m!` -/

/-- `q ↦ ∑_{m ≤ k} tᵐ Lᵐ q / m!`. -/
def caloricLift (A : Mat d) (k : ℕ) (q : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Option (Fin d)) ℝ :=
  ∑ m ∈ Finset.range (k + 1), ((m.factorial : ℝ)⁻¹) •
    (MvPolynomial.rename (Option.some : Fin d → Option (Fin d)) ((spaceHeatOp A ^ m) q) *
      MvPolynomial.X none ^ m)

theorem optionEquivLeft_rename_some (c : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.optionEquivLeft ℝ (Fin d)
        (MvPolynomial.rename (Option.some : Fin d → Option (Fin d)) c) = Polynomial.C c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j h => simp [h]

theorem coeff_optionEquivLeft_caloricLift (A : Mat d) (k : ℕ) (q : MvPolynomial (Fin d) ℝ)
    (n : ℕ) :
    (MvPolynomial.optionEquivLeft ℝ (Fin d) (caloricLift A k q)).coeff n =
      if n ≤ k then ((n.factorial : ℝ)⁻¹) • (spaceHeatOp A ^ n) q else 0 := by
  simp [caloricLift, map_sum, optionEquivLeft_rename_some, Polynomial.finsetSum_coeff,
    smul_ite, Finset.sum_ite_eq]

theorem coeff_zero_caloricLift (A : Mat d) (k : ℕ) (q : MvPolynomial (Fin d) ℝ) :
    (MvPolynomial.optionEquivLeft ℝ (Fin d) (caloricLift A k q)).coeff 0 = q := by
  rw [coeff_optionEquivLeft_caloricLift, ite_eq_left (Nat.zero_le k)]
  simp

/-- **The lift is caloric**: `(m + 1) cₘ₊₁ = L cₘ` for `cₘ = Lᵐ q / m!`, and `L^{k+1} q = 0`. -/
theorem caloricLift_heat (A : Mat d) {k : ℕ} {q : MvPolynomial (Fin d) ℝ}
    (hq : q.totalDegree ≤ k) :
    MvPolynomial.pderiv none (caloricLift A k q) - heatOp A (caloricLift A k q) = 0 := by
  have hnil : spaceHeatOp A ((spaceHeatOp A ^ k) q) = 0 := by
    have h : (spaceHeatOp A ^ (k + 1)) q = 0 := by
      rcases spaceHeatOp_pow_degree A hq (k + 1) with h | h
      · exact h
      · omega
    rwa [pow_succ', Module.End.mul_apply] at h
  apply (MvPolynomial.optionEquivLeft ℝ (Fin d)).injective
  rw [map_zero]
  refine Polynomial.ext fun n => ?_
  rw [map_sub, Polynomial.coeff_sub, optionEquivLeft_pderiv_none, Polynomial.coeff_derivative,
    coeff_optionEquivLeft_heatOp, coeff_optionEquivLeft_caloricLift,
    coeff_optionEquivLeft_caloricLift, Polynomial.coeff_zero]
  by_cases hn : n + 1 ≤ k
  · rw [ite_eq_left hn, ite_eq_left (by omega : n ≤ k)]
    have hx : ∀ x : MvPolynomial (Fin d) ℝ,
        x * ((n : MvPolynomial (Fin d) ℝ) + 1) = ((n : ℝ) + 1) • x := by
      intro x
      rw [MvPolynomial.smul_eq_C_mul, mul_comm x]
      congr 1
      simp
    rw [hx, smul_smul, map_smul, pow_succ', Module.End.mul_apply, Nat.factorial_succ,
      sub_eq_zero]
    congr 1
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hn1, one_mul]
  · rw [ite_eq_right hn]
    by_cases hn' : n ≤ k
    · have hnk : n = k := by omega
      subst hnk
      rw [ite_eq_left hn', map_smul, hnil, smul_zero, zero_mul, sub_zero]
    · rw [ite_eq_right hn', map_zero, zero_mul, sub_zero]

theorem bind₁_parabolicSubstitution_rename_some (c : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.bind₁ (parabolicSubstitution d)
        (MvPolynomial.rename (Option.some : Fin d → Option (Fin d)) c) =
      MvPolynomial.rename (Option.some : Fin d → Option (Fin d)) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j h => simp [h, parabolicSubstitution]

theorem parabolicDegree_caloricLift (A : Mat d) {k : ℕ} {q : MvPolynomial (Fin d) ℝ}
    (hq : q.totalDegree ≤ k) : parabolicDegree (caloricLift A k q) ≤ k := by
  unfold parabolicDegree caloricLift
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m _ => ?_
  rw [map_smul, map_mul, map_pow, bind₁_parabolicSubstitution_rename_some,
    MvPolynomial.bind₁_X_right]
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  rcases spaceHeatOp_pow_degree A hq m with h | h
  · rw [h, map_zero, zero_mul, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := MvPolynomial.totalDegree_rename_le (Option.some : Fin d → Option (Fin d))
      ((spaceHeatOp A ^ m) q)
    have h2 : ((parabolicSubstitution d none) ^ m).totalDegree ≤ 2 * m := by
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      show m * (MvPolynomial.X none ^ 2 : MvPolynomial (Option (Fin d)) ℝ).totalDegree ≤ 2 * m
      rw [MvPolynomial.totalDegree_X_pow]
      omega
    omega

theorem caloricLift_mem (A : Mat d) {k : ℕ} {q : MvPolynomial (Fin d) ℝ}
    (hq : q.totalDegree ≤ k) : caloricLift A k q ∈ caloricSubmodule A k :=
  mem_caloricSubmodule.2 ⟨parabolicDegree_caloricLift A hq, caloricLift_heat A hq⟩

/-! ### The bijection with the spatial polynomials of degree at most `k` -/

/-- `P ↦ P(·, 0)` from `caloricSubmodule A k` to the spatial polynomials of degree `≤ k`. -/
def timeZeroRestriction (A : Mat d) (k : ℕ) :
    caloricSubmodule A k →ₗ[ℝ] MvPolynomial.restrictTotalDegree (Fin d) ℝ k where
  toFun P := ⟨(MvPolynomial.optionEquivLeft ℝ (Fin d) P.1).coeff 0,
    (MvPolynomial.mem_restrictTotalDegree _ _ _).2
      ((totalDegree_coeff_zero_le P.1).trans (mem_caloricSubmodule.1 P.2).1)⟩
  map_add' P Q := by
    apply Subtype.ext
    simp
  map_smul' c P := by
    apply Subtype.ext
    simp

theorem timeZeroRestriction_bijective (A : Mat d) (k : ℕ) :
    Function.Bijective (timeZeroRestriction A k) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro P hP
    have h0 : (MvPolynomial.optionEquivLeft ℝ (Fin d) P.1).coeff 0 = 0 :=
      congrArg Subtype.val hP
    apply Subtype.ext
    exact eq_zero_of_heat_of_coeff_zero (mem_caloricSubmodule.1 P.2).2 h0
  · intro q
    have hq : (q.1).totalDegree ≤ k := (MvPolynomial.mem_restrictTotalDegree _ _ _).1 q.2
    refine ⟨⟨caloricLift A k q.1, caloricLift_mem A hq⟩, ?_⟩
    apply Subtype.ext
    exact coeff_zero_caloricLift A k q.1

/-! ### Counting the monomials -/

/-- Exponents `f` on `Fin d` with `|f| ≤ k` are exponents on `Option (Fin d)` with mass `k`. -/
def optionSumEquiv (d k : ℕ) :
    {f : Fin d → ℕ // ∑ i, f i ≤ k} ≃ {P : Option (Fin d) → ℕ // ∑ i, P i = k} where
  toFun f := ⟨fun o => o.elim (k - ∑ i, f.1 i) f.1, by
    rw [Fintype.sum_option]
    have := f.2
    show k - ∑ i, f.1 i + ∑ i, f.1 i = k
    omega⟩
  invFun P := ⟨fun i => P.1 (some i), by
    have := P.2
    rw [Fintype.sum_option] at this
    show ∑ i, P.1 (some i) ≤ k
    omega⟩
  left_inv f := Subtype.ext rfl
  right_inv P := by
    apply Subtype.ext
    funext o
    cases o with
    | none =>
      have := P.2
      rw [Fintype.sum_option] at this
      show k - ∑ i, P.1 (some i) = P.1 none
      omega
    | some i => rfl

/-- **Stars and bars**: there are `(d + k choose d)` exponents `n` on `Fin d` with `|n| ≤ k`. -/
theorem card_exponents_le (d k : ℕ) :
    Nat.card {n : Fin d →₀ ℕ // (n.sum fun _ e => e) ≤ k} = (d + k).choose d := by
  classical
  have e : {n : Fin d →₀ ℕ // (n.sum fun _ e => e) ≤ k} ≃ Sym (Option (Fin d)) k :=
    ((Finsupp.equivFunOnFinite.subtypeEquiv fun n => by simp [Finsupp.sum_fintype]).trans
      (optionSumEquiv d k)).trans (Sym.equivNatSumOfFintype (Option (Fin d)) k).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_option,
    Fintype.card_fin, show d + 1 + k - 1 = d + k by omega]
  exact Nat.choose_symm_add.symm

theorem finrank_restrictTotalDegree (d k : ℕ) :
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ k) = (d + k).choose d :=
  (Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport ℝ
    {n : Fin d →₀ ℕ | (n.sum fun _ e => e) ≤ k})).trans (card_exponents_le d k)

theorem finrank_caloricSubmodule (A : Mat d) (k : ℕ) :
    Module.finrank ℝ (caloricSubmodule A k) = (d + k).choose d := by
  rw [(LinearEquiv.ofBijective _ (timeZeroRestriction_bijective A k)).finrank_eq]
  exact finrank_restrictTotalDegree d k

end CaloricDimension

open CaloricDimension in
/-- **(8.39), the deterministic half** (AKM.txt 19806–19809): for every matrix `A`, the span of
`Ā_k(Q_∞)` (which is `Ā_k(Q_∞)` itself) has dimension `(d + k choose d)`. -/
theorem finrank_span_caloricPolys (d k : ℕ) (A : Mat d) :
    Module.finrank ℝ (Submodule.span ℝ (caloricPolys A k)) = (d + k).choose d := by
  rw [caloricPolys_eq_map, Submodule.span_eq,
    ← (Submodule.equivMapOfInjective (evalSpaceTimeLinear d) evalSpaceTimeLinear_injective
      (caloricSubmodule A k)).finrank_eq]
  exact finrank_caloricSubmodule A k

/-- **(8.39), the deterministic half** in the form of `caloricPolys_finrank_statement`. -/
theorem caloricPolys_finrank (d k : ℕ) : caloricPolys_finrank_statement d k :=
  fun A => finrank_span_caloricPolys d k A

end QSH
