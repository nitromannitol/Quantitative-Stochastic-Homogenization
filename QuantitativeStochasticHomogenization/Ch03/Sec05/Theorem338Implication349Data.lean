import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338Implication348Random
import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338StepFourTrace

/-!
# Theorem 3.38, (iii)_k with boundary data: the polynomial of the data

Armstrong–Kuusi–Mourrat, proof of Theorem 3.38 (Exercise 3.39, p. 117: the proof "follows
closely that of Theorem 3.8"), the step (3.49) of the proof of Theorem 3.8 (pp. 93–94) on the
half balls `E_r = B_r ∩ H_e`, with boundary data `g ∈ C^{k,γ}` (filled gap):
* `exists_tracePoly_control`: Lemma 3.31 at scale `R` (`HalfSpace350.exists_approx`) gives
  the `ā`-harmonic `w` on `E_{R/2}` with trace `g`; Lemma 3.35 with the trace of its polynomial
  (`lemma335_real_trace`, `m = k`, `P₀ = 0`, radius `R/2`) gives `p_R ∈ Ā_k` with trace `T_k g`;
  the trace bound of E-3.35-q (`HalfSpace335.traceBound` with `w = 0`, `S` the symmetric part) at
  radius `R` bounds the chart trace `τ` of `p_R`, hence `|g(0)|` and `R ‖∇_{e⊥} g‖_{L^∞}` up to the
  Taylor remainder (`abs_ext_le`, `euclideanNorm_gradient_ext_le`), through the extension
  `τ ∘ tail ∘ F` of `τ` (`exists_chartExt`, `polyWeightedL1_pderiv_le`); the term
  `C K R^{−α(d−s)} ‖p_R‖` is absorbed above a deterministic scale `H₁`, and
  `‖p_R‖_{L̲²(E_R)} ⩽ C (‖u‖_{L̲²(E_R)} + R^{k+γ} [∇^k g])`.
* `isSolutionHalfBall_congr_trace`, `isSolutionHalfBall_sub_ext`: with `φ_q` the solution of
  `(ii)_k` with the trace of `p_R`, `u − φ_q` has the trace `ĝ = (g − T_k g) ∘ π_e`.

Filled gap: Theorem 3.38 is left as Exercise 3.39
(p. 117); its template, (3.49) (pp. 93–94), has no boundary data. On H_e, (iii)_k with
data g ∈ C^{k,γ} (k ⩾ 1) is reduced to zero data as follows:
- subtract φ_q, where q ∈ Ā_k has trace T_k g and
  ‖q‖_{L̲²(E_R)} ⩽ C(‖u‖_{L̲²(E_R)} + R^{k+γ}[∇^k g]) (Lemma 3.31 at scale R and the trace bound of
  E-3.35-q);
- replace by the a-harmonic v with zero trace on E_R, whose error is bounded at every r ∈ [X, R]
  by C R^{k+γ}[∇^k g], using the step of (3.146)⁰ at degree 0 with the data (g − T_k g)∘π_e;
- apply the zero-data (iii')_{k+1};
- run (3.49) as printed, (3.75) with the data term. The top part of q_ψ vanishes on ∂H_e by the
  Step 4 trace lemma.
A single replacement controls the error only in L̲²(E_R): the factor (r/s)^{d/2} of (3.144) is not
in (3.149).
-/

open MeasureTheory Filter Set Topology MvPolynomial

noncomputable section

namespace QSH

namespace HalfSpace349

open HalfSpace335 HalfSpace346 HalfSpace350

variable {n : ℕ}

private theorem volume_halfBall_ne_top (e : Vec (n + 1)) (t : ℝ) :
    volume (ball (0 : Vec (n + 1)) t ∩ halfSpace e) ≠ ⊤ :=
  ((isBounded_ball 0 t).subset inter_subset_left).measure_lt_top.ne

private theorem volume_halfBall_ne_zero {e : Vec (n + 1)} (he : euclideanNorm e = 1) {t : ℝ}
    (ht : 0 < t) : volume (ball (0 : Vec (n + 1)) t ∩ halfSpace e) ≠ 0 := fun h0 => by
  have := measureReal_halfBall_dir_pos he ht
  rw [measureReal_def, h0, ENNReal.toReal_zero] at this
  exact lt_irrefl 0 this

/-! ## Polynomial facts -/

/-- `∑_u |(∂_i P)_u| r^{|u|} ⩽ (k/r) ∑_u |P_u| r^{|u|}` for `deg P ⩽ k`. -/
theorem polyWeightedL1_pderiv_le {m k : ℕ} {r : ℝ} (hr : 0 < r) {P : MvPolynomial (Fin m) ℝ}
    (hP : P.totalDegree ≤ k) (i : Fin m) :
    polyWeightedL1 r (pderiv i P) ≤ k / r * polyWeightedL1 r P := by
  have hPk : P ∈ restrictTotalDegree (Fin m) ℝ k := (mem_restrictTotalDegree _ _ _).2 hP
  conv_lhs => rw [P.as_sum, map_sum]
  refine (polyWeightedL1_sum_le hr.le _ _).trans ?_
  rw [polyWeightedL1, Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  have hdeg : u.degree ≤ k := by
    rw [restrictTotalDegree, mem_restrictSupport_iff] at hPk
    exact hPk (Finset.mem_coe.2 hu)
  rw [pderiv_monomial, polyWeightedL1_monomial]
  by_cases hui : u i = 0
  · rw [hui, Nat.cast_zero, mul_zero, abs_zero, zero_mul]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg k) hr.le)
      (mul_nonneg (abs_nonneg _) (pow_nonneg hr.le _))
  · have hle : Finsupp.single i 1 ≤ u := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hui)
    have hd1 : (u - Finsupp.single i 1).degree + 1 = u.degree := by
      conv_rhs => rw [← tsub_add_cancel_of_le hle]
      rw [map_add, Finsupp.degree_single]
    have hui' : (u i : ℝ) ≤ k := by exact_mod_cast (Finsupp.le_degree i u).trans hdeg
    rw [abs_mul, Nat.abs_cast, ← hd1, pow_succ]
    have h0 : 0 ≤ |P.coeff u| * r ^ (u - Finsupp.single i 1).degree := by positivity
    calc |P.coeff u| * (u i : ℝ) * r ^ (u - Finsupp.single i 1).degree
        = (u i : ℝ) * (|P.coeff u| * r ^ (u - Finsupp.single i 1).degree) := by ring
      _ ≤ k * (|P.coeff u| * r ^ (u - Finsupp.single i 1).degree) :=
          mul_le_mul_of_nonneg_right hui' h0
      _ = k / r * (|P.coeff u| * (r ^ (u - Finsupp.single i 1).degree * r)) := by
          field_simp

/-- **The extension of a chart trace**: for `τ` a polynomial of degree at most `k` in the chart
coordinates of `∂H_e`, the polynomial `Q = τ ∘ tail ∘ F` (`F` the frame of `H_e`) has the values
`Q(M(y, 0)) = τ(y)` and `|∇Q(x)| ⩽ ((n+1) k / r) ∑_u |τ_u| r^{|u|}` on `B_r`. -/
theorem exists_chartExt {e : Vec (n + 1)} (he : euclideanNorm e = 1) {k : ℕ}
    {τ : MvPolynomial (Fin n) ℝ} (hτ : τ.totalDegree ≤ k) :
    ∃ Q : MvPolynomial (Fin (n + 1)) ℝ,
      (∀ y, eval (halfSpaceChart he (y, 0)) Q = eval y τ) ∧
      ∀ r : ℝ, 0 < r → ∀ x : Vec (n + 1), euclideanNorm x ≤ r →
        euclideanNorm (gradient (fun z => eval z Q) x) ≤
          ((n + 1 : ℕ) : ℝ) * (k / r * polyWeightedL1 r τ) := by
  set F := halfSpaceFrame he with hFdef
  obtain ⟨hFt, hFF, -⟩ := halfSpaceFrame_spec he
  set P' : MvPolynomial (Fin (n + 1)) ℝ := rename Fin.succ τ with hP'
  have hP'k : P'.totalDegree ≤ k := (totalDegree_rename_le _ _).trans hτ
  obtain ⟨Q, -, hQ⟩ := exists_poly_comp_mulVec F P'
  refine ⟨Q, fun y => ?_, fun r hr x hx => ?_⟩
  · rw [hQ, halfSpaceChart, kadlecChartCLM_apply, ← hFdef, hFt, mulVec_mulVec_self_of_orth hFF,
      hP', eval_rename]
    congr 1
  · have e1 : (fun z => eval z Q) = fun z => eval (F.mulVec z) P' := funext hQ
    have hf : HasFDerivAt (fun z : Vec (n + 1) => F.mulVec z)
        (LinearMap.toContinuousLinearMap (Matrix.toLin' F)) x := by
      have h := (LinearMap.toContinuousLinearMap (Matrix.toLin' F)).hasFDerivAt (x := x)
      convert h using 1
      funext z
      simp [Matrix.toLin'_apply]
    have hχ : DifferentiableAt ℝ (fun z => eval z P') (F.mulVec x) :=
      (hasFDerivAt_eval_mvPolynomial P' _).differentiableAt
    rw [e1, gradient_comp_of_hasFDerivAt hχ hf, hFt, euclideanNorm_mulVec_of_orth hFt hFF]
    have hg : gradient (fun z => eval z P') (F.mulVec x) =
        fun i => eval (F.mulVec x) (pderiv i P') := by
      funext i
      show coordinateDerivative i (fun y => eval y P') (F.mulVec x) = _
      rw [coordinateDerivative_eval_mvPolynomial]
    rw [hg]
    have hFx : ∀ j, |F.mulVec x j| ≤ r := fun j =>
      (abs_apply_le_euclideanNorm _ j).trans ((euclideanNorm_mulVec_of_orth hFt hFF x).le.trans hx)
    refine (euclideanNorm_le_sum_abs_apply _).trans ?_
    calc ∑ i, |eval (F.mulVec x) (pderiv i P')|
        ≤ ∑ _i : Fin (n + 1), k / r * polyWeightedL1 r τ := by
          refine Finset.sum_le_sum fun i _ => (abs_eval_le_polyWeightedL1 hFx _).trans ?_
          rw [← polyWeightedL1_rename_succ r τ]
          exact polyWeightedL1_pderiv_le hr hP'k i
      _ = ((n + 1 : ℕ) : ℝ) * (k / r * polyWeightedL1 r τ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## The data terms of Lemma 3.31 bounded by the trace polynomial -/

/-- The tangential gradient of `g` on `B_R ∩ ∂H_e` through a polynomial `Q` with the trace of
`T_k g`: `‖∇_{e⊥} g‖_{L^∞(B_R ∩ ∂H_e)} ⩽ sup_{B_R} |∇Q| + H R^{k−1+γ}/(k−1)!`
(`g ∘ π_e = Q ∘ π_e + (g − T_k g) ∘ π_e`, `iSup_gradient_comp_proj`, and the gradient bound of the
extension of Step 35.3, `euclideanNorm_gradient_ext_le`). -/
theorem tangentialGradientSup_le_of_trace {e : Vec (n + 1)} (he : euclideanNorm e = 1) {k : ℕ}
    (hk : 1 ≤ k) {g : Vec (n + 1) → ℝ} (hg : ContDiff ℝ k g) {γ H R MQ : ℝ} (hγ : 0 < γ)
    (hH0 : 0 ≤ H)
    (hH : ∀ x ∈ ball 0 R ∩ frontier (halfSpace e), ∀ y ∈ ball 0 R ∩ frontier (halfSpace e),
      Real.sqrt (∑ ι : Fin k → Fin (n + 1),
        (iteratedFDeriv ℝ k g x (fun l => Pi.single (ι l) 1) -
          iteratedFDeriv ℝ k g y (fun l => Pi.single (ι l) 1)) ^ 2) ≤
        H * euclideanNorm (x - y) ^ γ)
    {Q : MvPolynomial (Fin (n + 1)) ℝ}
    (hQT : ∀ x, dot x e = 0 → eval x (PDE.taylorPoly g k) = eval x Q)
    (hQb : ∀ x : Vec (n + 1), euclideanNorm x ≤ R →
      euclideanNorm (gradient (fun z => eval z Q) x) ≤ MQ) :
    tangentialGradientSup e (ball 0 R ∩ frontier (halfSpace e)) g ≤
      ENNReal.ofReal (MQ + H * R ^ ((k : ℝ) - 1 + γ) / ((k - 1).factorial : ℝ)) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast hk)
  rw [← HalfSpace350.iSup_gradient_comp_proj he hg1 R]
  refine iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal ?_
  have hxR : euclideanNorm x < R := by
    have h : euclideanNorm (x - 0) < R := hx.1
    rwa [sub_zero] at h
  set T := PDE.taylorPoly g k with hTdef
  have hpe : ∀ y, HalfSpaceL331.proj e y = halfSpaceProj e y := fun y => by
    rw [halfSpaceProj_apply]; rfl
  have hQ1 : ContDiff ℝ 1 (fun z => eval z Q) := contDiff_eval_mvPolynomial Q
  have hT1 : ContDiff ℝ 1 (fun z => eval z T) := contDiff_eval_mvPolynomial T
  have e1 : (fun y => g (HalfSpaceL331.proj e y)) = fun y => eval (HalfSpaceL331.proj e y) Q +
      (g (halfSpaceProj e y) - eval (halfSpaceProj e y) T) := funext fun y => by
    rw [← hpe y, ← hQT _ (HalfSpaceL331.dot_proj he y)]; ring
  have hd1 : Differentiable ℝ (fun y => eval (HalfSpaceL331.proj e y) Q) :=
    (hQ1.comp (HalfSpaceL331.contDiff_proj e)).differentiable one_ne_zero
  have hd2 : Differentiable ℝ (fun y => g (halfSpaceProj e y) - eval (halfSpaceProj e y) T) :=
    ((hg1.comp (halfSpaceProj e).contDiff).sub (hT1.comp (halfSpaceProj e).contDiff)).differentiable
      one_ne_zero
  rw [e1, gradient_add_of_differentiable hd1 hd2]
  refine (PDE.vecEuclideanNorm_add_le _ _).trans
    (add_le_add ?_ (euclideanNorm_gradient_ext_le hk hg he hγ hH0 hH hxR))
  rw [HalfSpaceL331.gradient_comp_proj e hQ1 x]
  exact (HalfSpaceL331.euclideanNorm_proj_le he _).trans
    (hQb _ ((HalfSpaceL331.euclideanNorm_proj_le he x).trans hxR.le))

/-- **The data terms**: for `p ∈ Ā_k` with the trace `T_k g` on `∂H_e`, the data terms of
Lemma 3.31 at scale `R` are bounded by `‖p‖_{L̲²(E_R)}` and the Hölder seminorm:
`|g(0)| + R M_T ⩽ c₁ ‖p‖_{L̲²(E_R)} + 2 R^{k+γ} H` with `‖∇_{e⊥} g‖_{L^∞(B_R ∩ ∂H_e)} ⩽ M_T`,
`c₁ = (1 + (n+1) k) C_trace`. The trace bound of E-3.35-q (`traceBound`, `w = 0`, radius `R`)
bounds the chart trace `τ` of `p`; `|g(0)| ⩽ |τ(0)| + H R^{k+γ}` (`abs_ext_le` at `0`) and the
tangential gradient through the extension of `τ` (`exists_chartExt`). -/
theorem exists_dataBound {Λ : ℝ} (hΛ : 1 ≤ Λ) {A : Mat (n + 1)} (hA : HomogenizedMatrixBounds A Λ)
    {e : Vec (n + 1)} (he : euclideanNorm e = 1) {k : ℕ} (hk : 1 ≤ k) {g : Vec (n + 1) → ℝ}
    (hg : ContDiff ℝ k g) {γ H R : ℝ} (hγ : 0 < γ) (hH0 : 0 ≤ H) (hR : 0 < R)
    (hH : ∀ x ∈ ball 0 R ∩ frontier (halfSpace e), ∀ y ∈ ball 0 R ∩ frontier (halfSpace e),
      Real.sqrt (∑ ι : Fin k → Fin (n + 1),
        (iteratedFDeriv ℝ k g x (fun l => Pi.single (ι l) 1) -
          iteratedFDeriv ℝ k g y (fun l => Pi.single (ι l) 1)) ^ 2) ≤
        H * euclideanNorm (x - y) ^ γ)
    {p : Vec (n + 1) → ℝ} (hp : p ∈ harmonicPolys A k)
    (hptr : ∀ x, dot x e = 0 → p x = eval x (PDE.taylorPoly g k)) :
    ∃ MT : ℝ, 0 ≤ MT ∧
      tangentialGradientSup e (ball 0 R ∩ frontier (halfSpace e)) g ≤ ENNReal.ofReal MT ∧
      |g 0| + R * MT ≤ (1 + ((n + 1 : ℕ) : ℝ) * k) * traceBoundConst n k Λ *
          scalarRms volume (ball 0 R ∩ halfSpace e) p + 2 * (R ^ ((k : ℝ) + γ) * H) := by
  have hp' := hp
  obtain ⟨⟨Pp, hPp, hPpe⟩, -⟩ := hp
  obtain rfl : p = fun x => eval x Pp := funext hPpe
  have hpPp : (fun x => eval x Pp) ∈ harmonicPolys A k := hp'
  set T := PDE.taylorPoly g k with hTdef
  set E := ball (0 : Vec (n + 1)) R ∩ halfSpace e with hEdef
  -- the trace bound at radius `R`, with `w = 0`
  obtain ⟨τ, hτdeg, hτ⟩ := exists_chartTrace he Pp
  have hτk : τ.totalDegree ≤ k := hτdeg.trans hPp
  have hSs := symmetricPart_transpose A
  have hSb : HomogenizedMatrixBounds (symmetricPart A) Λ := fun ξ => by
    rw [dot_symmetricPart_mulVec]; exact hA ξ
  have hqA : polyDivGrad A Pp = 0 :=
    LinearMap.mem_ker.1 (Submodule.mem_inf.1 ((mem_harmonicPolys_iff A hPp).1 hpPp)).2
  have hqS : polyDivGrad (symmetricPart A) Pp = 0 := by
    rw [symmetricPart, polyDivGrad_symmPart]; exact hqA
  have hvan0 : VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun _ => (0 : ℝ))
      (fun _ => (0 : Vec (n + 1))) := by
    simpa [VanishesOnFrontierWithin, Set.indicator] using
      hasWeakGradient_mono (subset_univ (ball (0 : Vec (n + 1)) R))
        (hasWeakGradient_const (0 : ℝ))
  have hdiv0 : HasWeakDivergence E (fun x => (symmetricPart A).mulVec ((fun _ => 0) x))
      (fun _ => 0) := by
    simpa using (hasWeakDivergence_const_field (0 : Vec (n + 1))).mono' (subset_univ E)
  have hL := traceBound hΛ hSs hSb he hR hτk hqS (fun y => (hτ y).symm) (memLp_const 0)
    (memLp_const 0) hvan0 hdiv0
  simp only [add_zero] at hL
  set pw := polyWeightedL1 R τ with hpw
  have hpw0 : 0 ≤ pw := polyWeightedL1_nonneg hR.le τ
  -- the extension of `τ`
  obtain ⟨Q, hQτ, hQb⟩ := exists_chartExt he hτk
  have hQT : ∀ x, dot x e = 0 → eval x T = eval x Q := fun x hx => by
    obtain ⟨y, rfl⟩ := exists_halfSpaceChart_eq he hx
    rw [← hptr _ hx, hQτ, hτ]
  have hMQ : ∀ x : Vec (n + 1), euclideanNorm x ≤ R →
      euclideanNorm (gradient (fun z => eval z Q) x) ≤
        ((n + 1 : ℕ) : ℝ) * (k / R * pw) := fun x hx => hQb R hR x hx
  have hTS := tangentialGradientSup_le_of_trace he hk hg hγ hH0 hH hQT hMQ
  set MT := ((n + 1 : ℕ) : ℝ) * (k / R * pw) +
    H * R ^ ((k : ℝ) - 1 + γ) / ((k - 1).factorial : ℝ) with hMT
  have hfk1 : (1 : ℝ) ≤ ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hfk : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hY0 : 0 ≤ H * R ^ ((k : ℝ) + γ) := mul_nonneg hH0 (Real.rpow_nonneg hR.le _)
  have hMT0 : 0 ≤ MT := by positivity
  refine ⟨MT, hMT0, hTS, ?_⟩
  -- `|g(0)|`
  have hg0 : |g 0| ≤ pw + H * R ^ ((k : ℝ) + γ) := by
    have h0 := abs_ext_le hk hg he hγ.le hH0 hH (x := 0) (by
      rw [show euclideanNorm (0 : Vec (n + 1)) = 0 by simp [euclideanNorm, euclideanSq, dot]]
      exact hR)
    rw [map_zero] at h0
    have hT0 : eval 0 T = eval 0 τ := by
      rw [hQT 0 (by simp [dot]), ← hQτ 0]
      congr 1
      rw [show ((0 : Fin n → ℝ), (0 : ℝ)) = 0 from rfl, map_zero]
    have hτ0 : |eval 0 τ| ≤ pw := abs_eval_le_polyWeightedL1 (fun i => by simp [hR.le]) τ
    have h1 : |g 0| ≤ |g 0 - eval 0 T| + |eval 0 T| := by
      have := abs_add_le (g 0 - eval 0 T) (eval 0 T); rwa [sub_add_cancel] at this
    have h2 : H * R ^ ((k : ℝ) + γ) / (k.factorial : ℝ) ≤ H * R ^ ((k : ℝ) + γ) :=
      div_le_self hY0 hfk
    have h1' : |g 0| ≤ |g 0 - eval 0 T| + |eval 0 τ| := by rw [← hT0]; exact h1
    linarith
  -- `R M_T`
  have hpow : R * R ^ ((k : ℝ) - 1 + γ) = R ^ ((k : ℝ) + γ) := by
    conv_rhs => rw [show (k : ℝ) + γ = 1 + ((k : ℝ) - 1 + γ) by ring, Real.rpow_add hR,
      Real.rpow_one]
  have hRMT : R * MT ≤ ((n + 1 : ℕ) : ℝ) * k * pw + H * R ^ ((k : ℝ) + γ) := by
    have h1 : R * (((n + 1 : ℕ) : ℝ) * (k / R * pw)) = ((n + 1 : ℕ) : ℝ) * k * pw := by
      field_simp
    have h2 : R * (H * R ^ ((k : ℝ) - 1 + γ) / ((k - 1).factorial : ℝ)) ≤
        H * R ^ ((k : ℝ) + γ) := by
      rw [mul_div_assoc', ← mul_assoc, mul_comm R H, mul_assoc, hpow]
      exact div_le_self hY0 hfk1
    rw [hMT, mul_add, h1]
    linarith
  have hc : (1 + ((n + 1 : ℕ) : ℝ) * k) * pw ≤ (1 + ((n + 1 : ℕ) : ℝ) * k) *
      traceBoundConst n k Λ * scalarRms volume E (fun x => eval x Pp) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hL (by positivity)
  nlinarith

/-- **The polynomial of the data** (filled gap). For one coefficient field `a` with the
conclusion of Lemma 3.31 on `H_e` (`HalfSpaceApprox`), above `X_A ∨ H₁` (`H₁` deterministic),
every `a`-harmonic `u ∈ H¹(E_R)` with `u = g` on `B_R ∩ ∂H_e` has a `p ∈ Ā_k` with
`p = T_k g` on `∂H_e` and `‖p‖_{L̲²(E_R)} ⩽ C (‖u‖_{L̲²(E_R)} + R^{k+γ} H)`, `C(k, d, Λ)`.
Proof: Lemma 3.31 at scale `R` (`exists_approx`) gives `w`; Lemma 3.35 with the trace of its
polynomial (`lemma335_real_trace`, `m = k`, `P₀ = 0`, radius `R/2`, at `s = R/2`) gives `p`;
`exists_dataBound` bounds the data terms of Lemma 3.31 by `‖p‖_{L̲²(E_R)}`, which is at most
`C_g 2^k ‖p‖_{L̲²(E_{R/2})}` (`scalarRms_poly_growth_halfBall`); the term
`(1 + C) K R^{−α(d−s)} c₁ C_g 2^k ‖p‖_{L̲²(E_{R/2})}` is absorbed for `R ⩾ H₁`. -/
theorem exists_tracePoly_control (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ca α s : ℝ, 0 ≤ Ca → 0 < α * (((n + 1 : ℕ) : ℝ) - s) →
    ∃ H₁ : ℝ, 1 ≤ H₁ ∧ ∀ P : Measure (CoefficientField (n + 1) Λ),
      HomogenizedMatrixBounds (homogenizedMatrix P) Λ →
    ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ (Xa : ℝ) (a : CoefficientField (n + 1) Λ),
      HalfSpaceApprox P e α s Ca Xa a →
    ∀ γ : ℝ, 0 < γ → ∀ R : ℝ, Xa ≤ R → H₁ ≤ R →
    ∀ g : Vec (n + 1) → ℝ, ContDiff ℝ k g → ∀ H : ℝ, 0 ≤ H →
    (∀ x ∈ ball 0 R ∩ frontier (halfSpace e), ∀ y ∈ ball 0 R ∩ frontier (halfSpace e),
      Real.sqrt (∑ ι : Fin k → Fin (n + 1),
        (iteratedFDeriv ℝ k g x (fun l => Pi.single (ι l) 1) -
          iteratedFDeriv ℝ k g y (fun l => Pi.single (ι l) 1)) ^ 2) ≤
        H * euclideanNorm (x - y) ^ γ) →
    ∀ (u : Vec (n + 1) → ℝ) (G : Vec (n + 1) → Vec (n + 1)),
      H1 (ball 0 R ∩ halfSpace e) u G →
      HasWeakDivergence (ball 0 R ∩ halfSpace e) (fun x => (a x).mulVec (G x)) (fun _ => 0) →
      VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => u x - g x)
        (fun x => G x - gradient g x) →
      ∃ p ∈ harmonicPolys (homogenizedMatrix P) k,
        (∀ x, dot x e = 0 → p x = eval x (PDE.taylorPoly g k)) ∧
        scalarRms volume (ball 0 R ∩ halfSpace e) p ≤
          C * (scalarRms volume (ball 0 R ∩ halfSpace e) u + R ^ ((k : ℝ) + γ) * H) := by
  obtain ⟨C35, hC35, h35⟩ := lemma335_real_trace hd hΛ k k hk
  obtain ⟨Cg, hCg, hgrow⟩ := scalarRms_poly_growth_halfBall (n := n) k
  have hΛ0 : 0 ≤ Λ := by linarith
  set D : ℝ := ((n + 1 : ℕ) : ℝ) / 2 with hD
  set c₁ := (1 + ((n + 1 : ℕ) : ℝ) * k) * traceBoundConst n k Λ with hc₁
  have hc₁0 : 0 ≤ c₁ := mul_nonneg (by positivity) (traceBoundConst_nonneg hΛ0)
  set c₂ := Cg * 2 ^ k with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  set M := 2 * (1 + C35) * (2 ^ D + 1) + 2 * (2 + 3 * C35) with hM
  refine ⟨c₂ * M, by positivity, fun Ca α s hCa hβ => ?_⟩
  obtain ⟨H₁, hH₁1, hH₁⟩ := exists_scale_rpow_le Ca one_pos hβ
  obtain ⟨H₂, -, hH₂⟩ := exists_scale_rpow_le ((1 + C35) * c₁ * c₂ * Ca)
    (by norm_num : (0 : ℝ) < 1 / 2) hβ
  refine ⟨max H₁ H₂, hH₁1.trans (le_max_left _ _), ?_⟩
  intro P hA e he Xa a ha γ hγ R hXR hHR g hg H hH0 hH u G hu hdiv hvan
  have hR : 0 < R := lt_of_lt_of_le one_pos (hH₁1.trans ((le_max_left _ _).trans hHR))
  have hR2 : 0 < R / 2 := half_pos hR
  set ε := Ca * R ^ (-(α * (((n + 1 : ℕ) : ℝ) - s))) with hε
  have hε0 : 0 ≤ ε := mul_nonneg hCa (Real.rpow_nonneg hR.le _)
  have hε1 : ε ≤ 1 := hH₁ R ((le_max_left _ _).trans hHR)
  have hε2 : (1 + C35) * c₁ * c₂ * ε ≤ 1 / 2 := by
    have := hH₂ R ((le_max_right _ _).trans hHR); rw [hε, ← mul_assoc]; exact this
  set E := ball (0 : Vec (n + 1)) R ∩ halfSpace e with hEdef
  set E2 := ball (0 : Vec (n + 1)) (R / 2) ∩ halfSpace e with hE2def
  have hE2E : E2 ⊆ E := inter_subset_inter_left _ (ball_zero_subset_ball_zero (by linarith))
  -- Lemma 3.31 at scale `R`
  obtain ⟨w, W, hw1, hwdiv, hwvan, hwb⟩ := HalfSpace350.exists_approx (by omega) he ha hXR hR
    (hg.of_le (by exact_mod_cast hk)) hu hdiv hvan
  -- Lemma 3.35 with the trace of its polynomial on `E_{R/2}`
  have hH2 : ∀ x ∈ ball 0 (R / 2) ∩ frontier (halfSpace e),
      ∀ y ∈ ball 0 (R / 2) ∩ frontier (halfSpace e),
      Real.sqrt (∑ ι : Fin k → Fin (n + 1),
        (iteratedFDeriv ℝ k g x (fun l => Pi.single (ι l) 1) -
          iteratedFDeriv ℝ k g y (fun l => Pi.single (ι l) 1)) ^ 2) ≤
        H * euclideanNorm (x - y) ^ γ := fun x hx y hy =>
    hH x ⟨ball_zero_subset_ball_zero (by linarith) hx.1, hx.2⟩ y
      ⟨ball_zero_subset_ball_zero (by linarith) hy.1, hy.2⟩
  have hwvan0 : VanishesOnFrontierWithin (ball 0 (R / 2)) (halfSpace e)
      (fun x => w x - (g x - eval x (0 : MvPolynomial (Fin (n + 1)) ℝ)))
      (fun x => W x - gradient (fun y => g y - eval y (0 : MvPolynomial (Fin (n + 1)) ℝ)) x) := by
    simp only [map_zero, sub_zero]; exact hwvan
  obtain ⟨p, hp, hptr, hps⟩ := h35 (homogenizedMatrix P) hA e he γ hγ (R / 2) hR2 g hg
    (PDE.taylorPoly_totalDegree_le g k) H hH0 hH2 0 (by simp) w W hw1 hwdiv hwvan0
  have hptr' : ∀ x, dot x e = 0 → p x = eval x (PDE.taylorPoly g k) := fun x hx => by
    rw [hptr x hx, map_zero, sub_zero]
  refine ⟨p, hp, hptr', ?_⟩
  obtain ⟨MT, hMT0, hTS, hdata⟩ := exists_dataBound hΛ hA he hk hg hγ hH0 hR hH hp hptr'
  -- the norms
  set U := scalarRms volume E u with hU
  set Y := scalarRms volume E2 p with hY
  set Z := scalarRms volume E p with hZ
  set Wn := scalarRms volume E2 w with hWn
  set Er := scalarRms volume E2 (fun x => u x - w x) with hEr
  set B := R ^ ((k : ℝ) + γ) * H with hB
  have hU0 : 0 ≤ U := scalarRms_nonneg _ _
  have hB0 : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hR.le _) hH0
  obtain ⟨⟨Pp, hPp, hPpe⟩, -⟩ := hp
  have hpfun : p = fun x => eval x Pp := funext hPpe
  -- `Z ⩽ c₂ Y`
  have hZY : Z ≤ c₂ * Y := by
    have h := hgrow e he Pp hPp 2 (R / 2) hR2 (by norm_num)
    rw [show 2 * (R / 2) = R by ring, ← hpfun] at h
    rw [hc₂]; linarith
  -- the error of Lemma 3.31
  set X := scalarRms volume E (fun x => u x - g 0) with hX
  have hX : X ≤ U + |g 0| := by
    have h := scalarRms_sub_le hu.1
      (memLp_const (g 0) : MemLp (fun _ => g 0) 2 (volume.restrict E))
    rwa [HalfSpace338.scalarRms_const_of (volume_halfBall_ne_zero he hR)
      (volume_halfBall_ne_top e R)] at h
  have hEr : Er ≤ ε * (X + R * MT) := by
    have hb : ENNReal.ofReal Er ≤ ENNReal.ofReal (ε * (X + R * MT)) := by
      refine hwb.trans ?_
      rw [ENNReal.ofReal_mul hε0, ENNReal.ofReal_add (scalarRms_nonneg _ _)
        (mul_nonneg hR.le hMT0), ENNReal.ofReal_mul hR.le]
      gcongr
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hε0
      (add_nonneg (scalarRms_nonneg _ _) (mul_nonneg hR.le hMT0)))).1 hb
  -- `‖w‖_{L̲²(E_{R/2})} ⩽ 2^{d/2} ‖u‖_{L̲²(E_R)} + Er`
  have hu2 : MemLp u 2 (volume.restrict E2) := hu.1.mono_measure (Measure.restrict_mono hE2E le_rfl)
  have huw : MemLp (fun x => u x - w x) 2 (volume.restrict E2) := hu2.sub hw1.1
  have hWn : Wn ≤ 2 ^ D * U + Er := by
    have h1 := scalarRms_sub_le hu2 huw
    rw [show (fun x => u x - (u x - w x)) = w from funext fun x => by ring] at h1
    have h2 := scalarRms_halfBall_dir_le he hR2 (by linarith : R / 2 ≤ R) hu.1.integrable_sq
    rw [show R / (R / 2) = 2 by field_simp] at h2
    linarith
  -- `‖p‖_{L̲²(E_{R/2})} ⩽ (1 + C) ‖w‖ + C R^{k+γ} H`
  have hYW : Y ≤ (1 + C35) * Wn + C35 * B := by
    have h := hps (R / 2) hR2 le_rfl
    simp only [div_self hR2.ne', one_pow, Real.one_rpow, mul_one] at h
    have hp2 : MemLp p 2 (volume.restrict E2) := by
      rw [hpfun]; exact (memLp_eval_halfBall Pp e (R / 2)).1
    have h1 := scalarRms_sub_le hw1.1 (hw1.1.sub hp2)
    rw [show (fun x => w x - (w - p) x) = p from funext fun x => by simp] at h1
    have hRB : (R / 2) ^ ((k : ℝ) + γ) * H ≤ B :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hR2.le (by linarith) (by positivity)) hH0
    have : C35 * (R / 2) ^ ((k : ℝ) + γ) * H ≤ C35 * B := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hRB (by linarith)
    change Y ≤ Wn + scalarRms volume E2 (fun x => w x - p x) at h1
    linarith only [h, h1, this]
  -- absorption
  have hgX : |g 0| + R * MT ≤ c₁ * c₂ * Y + 2 * B := by
    have := mul_le_mul_of_nonneg_left hZY hc₁0
    rw [hc₁] at this ⊢; linarith
  have hErY : Er ≤ ε * U + ε * c₁ * c₂ * Y + 2 * B := by
    have h1 : Er ≤ ε * (U + c₁ * c₂ * Y + 2 * B) := hEr.trans
      (mul_le_mul_of_nonneg_left (by linarith) hε0)
    have h2 : ε * (2 * B) ≤ 2 * B := mul_le_of_le_one_left (by positivity) hε1
    linarith only [h1, h2]
  have hYfin : Y ≤ M * (U + B) := by
    have hY0 : 0 ≤ Y := scalarRms_nonneg _ _
    have hε3 : (1 + C35) * (ε * c₁ * c₂ * Y) ≤ 1 / 2 * Y := by
      calc (1 + C35) * (ε * c₁ * c₂ * Y) = ((1 + C35) * c₁ * c₂ * ε) * Y := by ring
        _ ≤ 1 / 2 * Y := mul_le_mul_of_nonneg_right hε2 hY0
    have h2D : 0 ≤ (2 : ℝ) ^ D := by positivity
    have hεU : (1 + C35) * (ε * U) ≤ (1 + C35) * U :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hU0 hε1) (by linarith)
    have h1 : Y ≤ (1 + C35) * (2 ^ D * U + ε * U + ε * c₁ * c₂ * Y + 2 * B) + C35 * B := by
      have := mul_le_mul_of_nonneg_left (show Wn ≤ 2 ^ D * U + ε * U + ε * c₁ * c₂ * Y + 2 * B
        by linarith only [hWn, hErY]) (by linarith : (0 : ℝ) ≤ 1 + C35)
      linarith only [this, hYW]
    have hexp : (1 + C35) * (2 ^ D * U + ε * U + ε * c₁ * c₂ * Y + 2 * B) =
        (1 + C35) * 2 ^ D * U + (1 + C35) * (ε * U) + (1 + C35) * (ε * c₁ * c₂ * Y) +
          2 * (1 + C35) * B := by ring
    have a1 : 0 ≤ (1 + C35) * (2 ^ D + 1) * B := by positivity
    have a2 : 0 ≤ (2 + 3 * C35) * U := by positivity
    have hY2 : Y ≤ 2 * ((1 + C35) * 2 ^ D * U + (1 + C35) * U + (2 + 3 * C35) * B) := by
      linarith only [h1, hexp, hε3, hεU]
    calc Y ≤ 2 * ((1 + C35) * 2 ^ D * U + (1 + C35) * U + (2 + 3 * C35) * B) := hY2
      _ ≤ 2 * ((1 + C35) * 2 ^ D * U + (1 + C35) * U + (2 + 3 * C35) * B) +
          2 * ((1 + C35) * (2 ^ D + 1) * B) + 2 * ((2 + 3 * C35) * U) := by
          linarith only [a1, a2]
      _ = M * (U + B) := by rw [hM]; ring
  calc Z ≤ c₂ * Y := hZY
    _ ≤ c₂ * (M * (U + B)) := mul_le_mul_of_nonneg_left hYfin hc₂0
    _ = c₂ * M * (U + B) := by ring

/-! ## The subtraction of `φ_q` -/

/-- The zero traces add (as `Lemma329.vanishes_add`, not imported here). -/
theorem vanishesOnFrontierWithin_add {V U : Set (Vec (n + 1))} {f₁ f₂ : Vec (n + 1) → ℝ}
    {g₁ g₂ : Vec (n + 1) → Vec (n + 1)} (h₁ : VanishesOnFrontierWithin V U f₁ g₁)
    (h₂ : VanishesOnFrontierWithin V U f₂ g₂) :
    VanishesOnFrontierWithin V U (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) := by
  have h := hasWeakGradient_add h₁ h₂
  unfold VanishesOnFrontierWithin
  convert h using 1 <;> funext x <;> by_cases hx : x ∈ U <;> simp [hx]

/-- **A change of trace data along `∂H_e`**: if `q, q' ∈ C¹` agree on `∂H_e`, a solution in `E_R`
with trace `q` has trace `q'` (`vanishesOnFrontierWithin_of_eq_zero_on_hyperplane` for `q − q'`). -/
theorem isSolutionHalfBall_congr_trace {Λ : ℝ} {a : CoefficientField (n + 1) Λ}
    {e : Vec (n + 1)} (he : euclideanNorm e = 1) {R : ℝ} {q q' u : Vec (n + 1) → ℝ}
    (hq : ContDiff ℝ 1 q) (hq' : ContDiff ℝ 1 q') (h0 : ∀ x, dot x e = 0 → q x = q' x)
    (h : IsSolutionHalfBall a e R q u) : IsSolutionHalfBall a e R q' u := by
  obtain ⟨G, hH1, hdiv, hvan⟩ := h
  refine ⟨G, hH1, hdiv, ?_⟩
  have hz := vanishesOnFrontierWithin_of_eq_zero_on_hyperplane (by omega) he (hq.sub hq')
    (fun x hx => by rw [h0 x hx, sub_self]) (ball 0 R)
  have hgr : gradient (fun x => q x - q' x) = fun x => gradient q x - gradient q' x := by
    funext x; funext i
    simp only [gradient, coordinateDerivative, Pi.sub_apply]
    rw [fderiv_fun_sub ((hq.differentiable one_ne_zero) x) ((hq'.differentiable one_ne_zero) x)]
    rfl
  rw [hgr] at hz
  have h := vanishesOnFrontierWithin_add hvan hz
  convert h using 1
  · funext x; ring
  · funext x; ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- **The subtraction of `φ_q`** (filled gap): with `φ_q` a solution with the trace of `p = T_k g` on `∂H_e`
(`(ii)_k` in the form `HalfStatementII`), `u − φ_q` has the trace `ĝ = (g − T_k g) ∘ π_e` on `B_R ∩ ∂H_e`. -/
theorem isSolutionHalfBall_sub_ext {Λ : ℝ} {a : CoefficientField (n + 1) Λ} {e : Vec (n + 1)}
    (he : euclideanNorm e = 1) {k : ℕ} (hk : 1 ≤ k) {R : ℝ} {g u φ : Vec (n + 1) → ℝ}
    (hg : ContDiff ℝ k g) {Pp : MvPolynomial (Fin (n + 1)) ℝ}
    (hptr : ∀ x, dot x e = 0 → eval x Pp = eval x (PDE.taylorPoly g k))
    (hu : IsSolutionHalfBall a e R g u) (hφ : IsSolutionHalfBall a e R (fun x => eval x Pp) φ) :
    IsSolutionHalfBall a e R (fun x => g (halfSpaceProj e x) -
      eval (halfSpaceProj e x) (PDE.taylorPoly g k)) (fun x => u x - φ x) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast hk)
  have hP1 : ContDiff ℝ 1 (fun x => eval x Pp) := contDiff_eval_mvPolynomial Pp
  have hT1 : ContDiff ℝ 1 (fun x => eval x (PDE.taylorPoly g k)) :=
    contDiff_eval_mvPolynomial _
  have h := hu.sub (hg1.differentiable one_ne_zero) (hP1.differentiable one_ne_zero) hφ
  refine isSolutionHalfBall_congr_trace he (hg1.sub hP1)
    ((hg1.comp (halfSpaceProj e).contDiff).sub (hT1.comp (halfSpaceProj e).contDiff))
    (fun x hx => ?_) h
  simp only [halfSpaceProj_of_dot_eq_zero hx, hptr x hx]

end HalfSpace349

end QSH
