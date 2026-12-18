import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338Implication349Data

/-!
# Theorem 3.38, (iii)_k with boundary data: the replacement with zero trace

Armstrong–Kuusi–Mourrat, proof of Theorem 3.38 (Exercise 3.39, p. 117), the step (3.49) of
the proof of Theorem 3.8 (pp. 93–94) on the half balls `E_r = B_r ∩ H_e`, with boundary data:
* first part (`exists_fieldReplacement`): the `a`-harmonic `z ∈ ĝ + H¹₀(E_R)`
  (`exists_fieldDirichlet_solution`), with `‖z‖_{L̲²(E_R)} ⩽ C (M₀ + R M₁)` for `|ĝ| ⩽ M₀`,
  `|∇ĝ| ⩽ M₁` (testing as in (3.129), Poincaré as in `HalfSpace335.exists_comparison`);
* second part (`scalarRms_le_of_ext_trace`): the step of (3.146)⁰ at degree `0`, iterated:
  for `z` `a`-harmonic in `E_R` with the trace `ĝ = (g − T_k g) ∘ π_e`,
  `‖z‖_{L̲²(E_r)} ⩽ C (‖z‖_{L̲²(E_R)} + R^{k+γ} [∇^k g])` for every `r ∈ [r₀, R]`.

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
open scoped Matrix

noncomputable section

namespace QSH

namespace HalfSpace349

open HalfSpace335 HalfSpace346 HalfSpace350

variable {n : ℕ}

private theorem volume_halfBall_ne_top' (e : Vec (n + 1)) (t : ℝ) :
    volume (ball (0 : Vec (n + 1)) t ∩ halfSpace e) ≠ ⊤ :=
  ((isBounded_ball 0 t).subset inter_subset_left).measure_lt_top.ne

private theorem volume_halfBall_ne_zero' {e : Vec (n + 1)} (he : euclideanNorm e = 1) {t : ℝ}
    (ht : 0 < t) : volume (ball (0 : Vec (n + 1)) t ∩ halfSpace e) ≠ 0 := fun h0 => by
  have := measureReal_halfBall_dir_pos he ht
  rw [measureReal_def, h0, ENNReal.toReal_zero] at this
  exact lt_irrefl 0 this

/-- `‖f‖_{L̲²(E_R)} ⩽ c` from `∫_{E_R} f² ⩽ c² |E_R|`. -/
theorem scalarRms_halfBall_le_of_integral {e : Vec (n + 1)} (he : euclideanNorm e = 1) {R c : ℝ}
    (hR : 0 < R) (hc : 0 ≤ c) {f : Vec (n + 1) → ℝ}
    (hf : ∫ x in ball 0 R ∩ halfSpace e, f x ^ 2 ≤
      c ^ 2 * volume.real (ball (0 : Vec (n + 1)) R ∩ halfSpace e)) :
    scalarRms volume (ball 0 R ∩ halfSpace e) f ≤ c := by
  have hE0 := measureReal_halfBall_dir_pos he hR
  rw [← Real.sqrt_sq hc]
  refine Real.sqrt_le_sqrt ?_
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hE0, mul_comm]
  exact hf

/-- **The replacement** (filled gap): for `h ∈ C¹` with `|h| ⩽ M₀` and `|∇h| ⩽ M₁` on `E_R`,
the `a`-harmonic `z ∈ h + H¹₀(E_R)` (`exists_fieldDirichlet_solution` with `b = a`) has the trace
`h` on `B_R ∩ ∂H_e` and `‖z‖_{L̲²(E_R)} ⩽ M₀ + 2 Λ √C_P R M₁`: testing as in (3.129)
(`integral_euclideanSq_le_of_H01`) gives `∫ |∇z − ∇h|² ⩽ Λ² ∫ |∇h|²`, and Poincaré's inequality
in `H¹₀(E_R)` (`setIntegral_sq_le_of_H01`, `E_R ⊆ □_{2R}`) bounds `z − h`. -/
theorem exists_fieldReplacement {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField (n + 1) Λ)
    {e : Vec (n + 1)} (he : euclideanNorm e = 1) {R : ℝ} (hR : 0 < R) {h : Vec (n + 1) → ℝ}
    (hh : ContDiff ℝ 1 h) {M₀ M₁ : ℝ} (hM₀ : ∀ x ∈ ball 0 R ∩ halfSpace e, |h x| ≤ M₀)
    (hM₁ : ∀ x ∈ ball 0 R ∩ halfSpace e, euclideanNorm (gradient h x) ≤ M₁) :
    ∃ z : Vec (n + 1) → ℝ, IsSolutionHalfBall a e R h z ∧
      scalarRms volume (ball 0 R ∩ halfSpace e) z ≤
        M₀ + 2 * Λ * Real.sqrt (testPoincareConstant (n + 1)) * R * M₁ := by
  set O := ball (0 : Vec (n + 1)) R ∩ halfSpace e with hOdef
  have hOo : IsOpen O := (isOpen_ball 0 R).inter (halfSpace_isOpen e)
  have hOb : Bornology.IsBounded O := (isBounded_ball 0 R).subset inter_subset_left
  have hOm : MeasurableSet O := hOo.measurableSet
  have hΛ0 : 0 ≤ Λ := by linarith
  have hOc : O ⊆ cube 0 (2 * R) := fun x hx i => by
    rw [Pi.zero_apply, sub_zero, show 2 * R / 2 = R by ring]
    have h1 : euclideanNorm (x - 0) < R := hx.1
    rw [sub_zero] at h1
    exact lt_of_le_of_lt (abs_apply_le_euclideanNorm x i) h1
  have hM₀0 : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ _ (smul_mem_ball_halfSpace he hR))
  have hM₁0 : 0 ≤ M₁ := (euclideanNorm_nonneg _).trans (hM₁ _ (smul_mem_ball_halfSpace he hR))
  have hh1 : H1 O h (gradient h) := Lemma332.h1_of_contDiff hOo hOb hh hM₁
  have hbm : ∀ i j, AEStronglyMeasurable (fun x => a x i j) volume := fun i j =>
    (a.locally_integrable i j).aestronglyMeasurable
  have hbd : ∀ x ∈ O, ∀ ξ, euclideanNorm (a x *ᵥ ξ) ≤ Λ * euclideanNorm ξ := fun x _ ξ =>
    euclideanNorm_mulVec_le_of_abs_dot_le (a.symmetric x) hΛ0 (fun v => by
      obtain ⟨h1, h2⟩ := a.elliptic x v
      rw [abs_of_nonneg ((euclideanSq_nonneg v).trans h1)]
      exact h2) ξ
  obtain ⟨z, Gz, hz0, hz1, hzdiv⟩ := exists_fieldDirichlet_solution hOo hOb one_pos hΛ hbm
    (fun x _ => a.symmetric x) (fun x _ ξ => by rw [one_mul]; exact a.elliptic x ξ) hh1
  refine ⟨z, ⟨Gz, hz1, hzdiv, vanishesOnFrontierWithin_halfSpace_of_H01 hz0⟩, ?_⟩
  -- the energy of `z − h`
  have hbmv : ∀ {Z : Vec (n + 1) → Vec (n + 1)}, MemLp Z 2 (volume.restrict O) →
      MemLp (fun x => a x *ᵥ Z x) 2 (volume.restrict O) := fun hZ =>
    Lemma329.memLp_field_mulVec hOm hΛ0 hbm hbd hZ
  have hE1 : (∫ x in O, euclideanSq (Gz x - gradient h x)) ≤
      (1 ^ 2)⁻¹ * (Λ ^ 2 * (∫ x in O, euclideanSq (gradient h x))) := by
    have hdiv1 : HasWeakDivergence O
        (fun x => a x *ᵥ (Gz x - gradient h x) + a x *ᵥ gradient h x) (fun _ => 0) := by
      have e : (fun x => a x *ᵥ (Gz x - gradient h x) + a x *ᵥ gradient h x) =
          fun x => a x *ᵥ Gz x := funext fun x => by rw [Matrix.mulVec_sub]; abel
      rw [e]; exact hzdiv
    refine (integral_euclideanSq_le_of_H01 hOm one_pos (fun x _ ξ => by
      rw [one_mul]; exact (a.elliptic x ξ).1) hz0 (hbmv hz0.2.1) (hbmv hh1.2.1) hdiv1).trans ?_
    exact mul_le_mul_of_nonneg_left
      (Lemma329.integral_euclideanSq_mulVec_le hOm hbd hh1.2.1 (hbmv hh1.2.1))
      (inv_nonneg.2 (sq_nonneg _))
  have hint1 : ∫ x in O, euclideanSq (gradient h x) ≤ M₁ ^ 2 * volume.real O := by
    have h := setIntegral_mono_on (integrable_euclideanSq_of_memLp hh1.2.1)
      (integrable_const (M₁ ^ 2)) hOm fun x hx => by
        rw [← sq_euclideanNorm]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hM₁ x hx) 2
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h
    exact h
  have hint0 : ∫ x in O, h x ^ 2 ≤ M₀ ^ 2 * volume.real O := by
    have h := setIntegral_mono_on hh1.1.integrable_sq (integrable_const (M₀ ^ 2)) hOm
      fun x hx => by
        have := hM₀ x hx
        nlinarith [abs_nonneg (h x), sq_abs (h x)]
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h
    exact h
  -- Poincaré for `z − h`
  have hP := setIntegral_sq_le_of_H01 0 (by positivity : (0 : ℝ) < 2 * R) hOc hz0
  have hcP : 0 ≤ testPoincareConstant (n + 1) := testPoincareConstant_nonneg (n + 1)
  set c := 2 * Λ * Real.sqrt (testPoincareConstant (n + 1)) * R * M₁ with hc
  have hc0 : 0 ≤ c := by positivity
  have hzh : ∫ x in O, (z x - h x) ^ 2 ≤ c ^ 2 * volume.real O := by
    refine hP.trans ?_
    have hsq : c ^ 2 = testPoincareConstant (n + 1) * (2 * R) ^ 2 * (Λ ^ 2 * M₁ ^ 2) := by
      rw [hc, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hcP]; ring
    rw [hsq]
    have hV0 : 0 ≤ volume.real O := measureReal_nonneg
    have h2 : ∫ x in O, euclideanSq (Gz x - gradient h x) ≤ Λ ^ 2 * (M₁ ^ 2 * volume.real O) := by
      refine hE1.trans ?_
      rw [one_pow, inv_one, one_mul]
      exact mul_le_mul_of_nonneg_left hint1 (sq_nonneg _)
    calc testPoincareConstant (n + 1) * (2 * R) ^ 2 * ∫ x in O, euclideanSq (Gz x - gradient h x)
        ≤ testPoincareConstant (n + 1) * (2 * R) ^ 2 * (Λ ^ 2 * (M₁ ^ 2 * volume.real O)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hzhs := scalarRms_halfBall_le_of_integral he hR hc0 hzh
  have hhs := scalarRms_halfBall_le_of_integral he hR hM₀0 hint0
  have hs := scalarRms_add_le hz0.1 hh1.1
  have e1 : (fun x => (z x - h x) + h x) = z := funext fun x => by ring
  rw [e1] at hs
  linarith

/-! ## The step of (3.146)⁰ at degree `0`, iterated -/

/-- The data `ĝ = (g − T_k g) ∘ π_e` of the reduction. -/
def extData (e : Vec (n + 1)) (k : ℕ) (g : Vec (n + 1) → ℝ) : Vec (n + 1) → ℝ :=
  fun x => g (halfSpaceProj e x) - eval (halfSpaceProj e x) (PDE.taylorPoly g k)

theorem contDiff_extData (e : Vec (n + 1)) {k : ℕ} (hk : 1 ≤ k) {g : Vec (n + 1) → ℝ}
    (hg : ContDiff ℝ k g) : ContDiff ℝ 1 (extData e k g) :=
  ((hg.of_le (by exact_mod_cast hk)).comp (halfSpaceProj e).contDiff).sub
    ((contDiff_eval_mvPolynomial _).comp (halfSpaceProj e).contDiff)

theorem comparisonConst_nonneg_349 {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    0 ≤ comparisonConst (n + 1) Λ := by
  unfold comparisonConst
  have := testPoincareConstant_nonneg (n + 1)
  have : 0 ≤ Λ := by linarith
  positivity

/-- The arithmetic of the last step of `step_ext`: the triangle inequalities on `E_{θt}`, the
volume ratio `K_d = (1/(2θ))^{d/2}`, Lemma 3.35 for `v`, and the bounds of the two replacement
errors give `‖z‖_{L̲²(E_{θt})} ⩽ ½ ‖z‖_{L̲²(E_t)} + (K_d + 1)(2 + c₂) t^{k+γ} H`. -/
private lemma arith_step_ext {Z W V A₁ A₂ Zt Er Ewv ε c2 Ht Kd : ℝ} (hZt0 : 0 ≤ Zt)
    (hHt0 : 0 ≤ Ht) (hε1 : ε ≤ 1) (hε4 : (Kd + 1) * ε ≤ 1 / 4) (hKd0 : 0 ≤ Kd)
    (hErb : Er ≤ ε * (Zt + 2 * Ht)) (hEwvb : Ewv ≤ c2 * Ht) (h1 : Z ≤ W + A₁)
    (h2 : W ≤ V + A₂) (hvb : V ≤ 1 / 4 * Zt + (Er + Ewv)) (h3 : A₁ ≤ Kd * Er)
    (h4 : A₂ ≤ Kd * Ewv) : Z ≤ 1 / 2 * Zt + (Kd + 1) * (2 + c2) * Ht := by
  have hsum : Er + Ewv ≤ ε * Zt + (2 + c2) * Ht := by
    have h := mul_le_of_le_one_left (by positivity : (0 : ℝ) ≤ 2 * Ht) hε1
    linarith only [hErb, hEwvb, h]
  have hKε : (Kd + 1) * (ε * Zt) ≤ 1 / 4 * Zt := by
    calc (Kd + 1) * (ε * Zt) = ((Kd + 1) * ε) * Zt := by ring
      _ ≤ 1 / 4 * Zt := mul_le_mul_of_nonneg_right hε4 hZt0
  calc Z ≤ 1 / 4 * Zt + (Er + Ewv) + Kd * Ewv + Kd * Er := by
        linarith only [h1, h2, hvb, h3, h4]
    _ = 1 / 4 * Zt + (Kd + 1) * (Er + Ewv) := by ring
    _ ≤ 1 / 4 * Zt + (Kd + 1) * (ε * Zt + (2 + c2) * Ht) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by linarith))
    _ ≤ 1 / 2 * Zt + (Kd + 1) * (2 + c2) * Ht := by linarith only [hKε, hZt0]

/-- **One step of (3.146)⁰ at degree `0` with the data `ĝ`** (filled gap): for `z`
`a`-harmonic in `E_t` with the trace `ĝ = (g − T_k g) ∘ π_e`, `t ⩾ X_A ∨ H₂`,
`‖z‖_{L̲²(E_{θt})} ⩽ ½ ‖z‖_{L̲²(E_t)} + C' t^{k+γ} H`. The pieces, as the printed proof of
Lemma 3.37 (p. 116) with `k = 0` and Lemma 3.35's own steps:
* Lemma 3.31 at scale `t` (`exists_approx`, data `ĝ`): `w` with
  `‖z − w‖_{L̲²(E_{t/2})} ⩽ K t^{−α(d−s)} (‖z‖_{L̲²(E_t)} + 2 t^{k+γ} H)`;
* the `ā`-replacement of `w` with the data `ĝ` (`exists_comparison`, Steps 35.4-35.5): `v` with
  zero trace and `‖w − v‖_{L̲²(E_{t/2})} ⩽ √(2C) t^{k+γ} H`;
* Lemma 3.35 at zero data and `m = 0` (`HalfSpace338.scalarRms_zeroTrace_le`):
  `‖v‖_{L̲²(E_{θt})} ⩽ C 2θ ‖v‖_{L̲²(E_{t/2})}`;
* `θ = 1/(8 C 2^{d/2})`, and `H₂` with `((2θ)^{−d/2} + 1) K t^{−α(d−s)} ⩽ 1/4`. -/
theorem step_ext (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ θ C' : ℝ, 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 ≤ C' ∧ ∀ Ca α s : ℝ, 0 ≤ Ca →
    0 < α * (((n + 1 : ℕ) : ℝ) - s) → ∃ H₂ : ℝ, 1 ≤ H₂ ∧
    ∀ P : Measure (CoefficientField (n + 1) Λ), HomogenizedMatrixBounds (homogenizedMatrix P) Λ →
    ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ (Xa : ℝ) (a : CoefficientField (n + 1) Λ),
      HalfSpaceApprox P e α s Ca Xa a →
    ∀ γ : ℝ, 0 < γ → ∀ g : Vec (n + 1) → ℝ, ContDiff ℝ k g → ∀ H : ℝ, 0 ≤ H →
    ∀ t : ℝ, Xa ≤ t → H₂ ≤ t →
    (∀ x ∈ ball 0 t ∩ frontier (halfSpace e), ∀ y ∈ ball 0 t ∩ frontier (halfSpace e),
      Real.sqrt (∑ ι : Fin k → Fin (n + 1),
        (iteratedFDeriv ℝ k g x (fun l => Pi.single (ι l) 1) -
          iteratedFDeriv ℝ k g y (fun l => Pi.single (ι l) 1)) ^ 2) ≤
        H * euclideanNorm (x - y) ^ γ) →
    ∀ z : Vec (n + 1) → ℝ, IsSolutionHalfBall a e t (extData e k g) z →
      scalarRms volume (ball 0 (θ * t) ∩ halfSpace e) z ≤
        1 / 2 * scalarRms volume (ball 0 t ∩ halfSpace e) z + C' * (t ^ ((k : ℝ) + γ) * H) := by
  obtain ⟨C35, hC35, h35⟩ := HalfSpace338.scalarRms_zeroTrace_le hd hΛ
  set D : ℝ := ((n + 1 : ℕ) : ℝ) / 2 with hD
  have hD0 : 0 ≤ D := by positivity
  have h2D : 1 ≤ (2 : ℝ) ^ D := Real.one_le_rpow (by norm_num) hD0
  set cc := comparisonConst (n + 1) Λ with hcc
  have hcc0 : 0 ≤ cc := comparisonConst_nonneg_349 hΛ
  set θ := 1 / (8 * C35 * 2 ^ D) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθC : C35 * (2 * θ) * 2 ^ D = 1 / 4 := by rw [hθ]; field_simp; ring
  have hθC' : C35 * (2 * θ) ≤ 1 / 4 := by
    rw [← hθC]; exact le_mul_of_one_le_right (by positivity) h2D
  have hθ8 : θ ≤ 1 / 8 := by
    rw [hθ, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul hC35 h2D zero_le_one (by linarith)]
  set Kθ := (1 / (2 * θ)) ^ D + 1 with hKθ
  have hKθ0 : 0 ≤ Kθ := by positivity
  set c2 := Real.sqrt (2 * cc) with hc2
  have hc20 : 0 ≤ c2 := Real.sqrt_nonneg _
  refine ⟨θ, Kθ * (2 + c2), hθ0, by linarith, by positivity, fun Ca α s hCa hβ => ?_⟩
  obtain ⟨H₁, hH₁1, hH₁⟩ := exists_scale_rpow_le Ca one_pos hβ
  obtain ⟨H₂, -, hH₂⟩ := exists_scale_rpow_le (Kθ * Ca) (by norm_num : (0 : ℝ) < 1 / 4) hβ
  refine ⟨max H₁ H₂, hH₁1.trans (le_max_left _ _), ?_⟩
  intro P hA e he Xa a ha γ hγ g hg H hH0 t hXt hHt hH z hz
  have ht : 0 < t := lt_of_lt_of_le one_pos (hH₁1.trans ((le_max_left _ _).trans hHt))
  set ε := Ca * t ^ (-(α * (((n + 1 : ℕ) : ℝ) - s))) with hε
  have hε0 : 0 ≤ ε := mul_nonneg hCa (Real.rpow_nonneg ht.le _)
  have hε1 : ε ≤ 1 := hH₁ t ((le_max_left _ _).trans hHt)
  have hε4 : Kθ * ε ≤ 1 / 4 := by
    have := hH₂ t ((le_max_right _ _).trans hHt); rw [hε, ← mul_assoc]; exact this
  set ρ := t / 2 with hρ
  have hρ0 : 0 < ρ := half_pos ht
  set Ht := H * t ^ ((k : ℝ) + γ) with hHt'
  have hHt0 : 0 ≤ Ht := mul_nonneg hH0 (Real.rpow_nonneg ht.le _)
  -- the bounds of `ĝ` on `E_t`
  set gh := extData e k g with hgh
  have hgh1 : ContDiff ℝ 1 gh := contDiff_extData e hk hg
  have hfk : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hfk1 : (1 : ℝ) ≤ ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  set M₁ := H * t ^ ((k : ℝ) - 1 + γ) / ((k - 1).factorial : ℝ) with hM₁
  have hM₁0 : 0 ≤ M₁ := div_nonneg (mul_nonneg hH0 (Real.rpow_nonneg ht.le _)) (by positivity)
  have hb0 : ∀ x : Vec (n + 1), euclideanNorm x < t → |gh x| ≤ Ht := fun x hx =>
    (abs_ext_le hk hg he hγ.le hH0 hH hx).trans (div_le_self hHt0 hfk)
  have hb1 : ∀ x : Vec (n + 1), euclideanNorm x < t → euclideanNorm (gradient gh x) ≤ M₁ :=
    fun x hx => euclideanNorm_gradient_ext_le hk hg he hγ hH0 hH hx
  have hpow : t * t ^ ((k : ℝ) - 1 + γ) = t ^ ((k : ℝ) + γ) := by
    conv_rhs => rw [show (k : ℝ) + γ = 1 + ((k : ℝ) - 1 + γ) by ring, Real.rpow_add ht,
      Real.rpow_one]
  have htM : t * M₁ ≤ Ht := by
    rw [hM₁, mul_div_assoc', ← mul_assoc, mul_comm t H, mul_assoc, hpow]
    exact div_le_self hHt0 hfk1
  have hnorm : ∀ {r : ℝ} {x : Vec (n + 1)}, x ∈ ball (0 : Vec (n + 1)) r → euclideanNorm x < r :=
    fun {r x} hx => by
      have h : euclideanNorm (x - 0) < r := hx
      rwa [sub_zero] at h
  -- Lemma 3.31 at scale `t`
  obtain ⟨G, hzH1, hzdiv, hzvan⟩ := hz
  obtain ⟨w, W, hw1, hwdiv, hwvan, hwb⟩ :=
    HalfSpace350.exists_approx (by omega) he ha hXt ht hgh1 hzH1 hzdiv hzvan
  have hTS : tangentialGradientSup e (ball 0 t ∩ frontier (halfSpace e)) gh ≤
      ENNReal.ofReal M₁ :=
    (HalfSpace350.tangentialGradientSup_le he _ _).trans
      (iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal (hb1 x (hnorm hx.1)))
  set Zt := scalarRms volume (ball 0 t ∩ halfSpace e) z with hZt
  have hZt0 : 0 ≤ Zt := scalarRms_nonneg _ _
  have hX : scalarRms volume (ball 0 t ∩ halfSpace e) (fun x => z x - gh 0) ≤ Zt + Ht := by
    have h := scalarRms_sub_le hzH1.1
      (memLp_const (gh 0) : MemLp (fun _ => gh 0) 2 (volume.restrict (ball 0 t ∩ halfSpace e)))
    rw [HalfSpace338.scalarRms_const_of (volume_halfBall_ne_zero' he ht)
      (volume_halfBall_ne_top' e t)] at h
    have := hb0 0 (by simpa [euclideanNorm, euclideanSq, dot] using ht)
    linarith only [h, this]
  set Er := scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => z x - w x) with hEr
  have hErb : Er ≤ ε * (Zt + 2 * Ht) := by
    have hX0 := scalarRms_nonneg (ball (0 : Vec (n + 1)) t ∩ halfSpace e) (fun x => z x - gh 0)
    have hb : ENNReal.ofReal Er ≤ ENNReal.ofReal (ε * (scalarRms volume
        (ball (0 : Vec (n + 1)) t ∩ halfSpace e) (fun x => z x - gh 0) + t * M₁)) := by
      refine hwb.trans ?_
      rw [ENNReal.ofReal_mul hε0, ENNReal.ofReal_add hX0 (mul_nonneg ht.le hM₁0),
        ENNReal.ofReal_mul ht.le]
      gcongr
    have hb' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hε0
      (add_nonneg hX0 (mul_nonneg ht.le hM₁0)))).1 hb
    exact hb'.trans (mul_le_mul_of_nonneg_left (by linarith only [hX, htM]) hε0)
  -- the `ā`-replacement of `w` with the data `ĝ` on `E_{t/2}`
  set O := ball (0 : Vec (n + 1)) ρ ∩ halfSpace e with hOdef
  have hOo : IsOpen O := (isOpen_ball 0 ρ).inter (halfSpace_isOpen e)
  have hOb : Bornology.IsBounded O := (isBounded_ball 0 ρ).subset inter_subset_left
  have hOt : ∀ x ∈ O, euclideanNorm x < t := fun x hx => by
    have := hnorm hx.1; linarith
  have hOc : O ⊆ cube 0 t := fun x hx i => by
    rw [Pi.zero_apply, sub_zero]
    exact lt_of_le_of_lt (abs_apply_le_euclideanNorm x i) (hnorm hx.1)
  have hghH1 : H1 O gh (gradient gh) :=
    Lemma332.h1_of_contDiff hOo hOb hgh1 fun x hx => hb1 x (hOt x hx)
  obtain ⟨v, Gv, hv1, hvdiv, hv0, hvint⟩ := exists_comparison hOo hOb ht hOc hΛ hA hw1 hwdiv
    hghH1 (fun x hx => hb0 x (hOt x hx)) (fun x hx => hb1 x (hOt x hx))
  set Ewv := scalarRms volume O (fun x => w x - v x) with hEwv
  have hEwvb : Ewv ≤ c2 * Ht := by
    refine scalarRms_halfBall_le_of_integral he hρ0 (by positivity) (hvint.trans ?_)
    have hV0 : 0 ≤ volume.real O := measureReal_nonneg
    have hsq : (c2 * Ht) ^ 2 = 2 * cc * Ht ^ 2 := by
      rw [mul_pow, hc2, Real.sq_sqrt (by positivity)]
    rw [hsq]
    have h1 : Ht ^ 2 + t ^ 2 * M₁ ^ 2 ≤ 2 * Ht ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg ht.le hM₁0) htM 2
      rw [mul_pow] at this; linarith
    have := mul_le_mul_of_nonneg_left h1 hcc0
    calc cc * (Ht ^ 2 + t ^ 2 * M₁ ^ 2) * volume.real O ≤ cc * (2 * Ht ^ 2) * volume.real O :=
          mul_le_mul_of_nonneg_right this hV0
      _ = 2 * cc * Ht ^ 2 * volume.real O := by ring
  -- `v` has zero trace
  have hvvan : VanishesOnFrontierWithin (ball 0 ρ) (halfSpace e) v Gv := by
    have h := vanishesOnFrontierWithin_add (vanishesOnFrontierWithin_halfSpace_of_H01 hv0) hwvan
    convert h using 1
    · funext x; ring
    · funext x; ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  -- Lemma 3.35 at zero data on `E_{t/2}`, at `s = θ t`
  have hθt : θ * t ≤ ρ := by rw [hρ]; nlinarith
  have hθt0 : 0 < θ * t := mul_pos hθ0 ht
  have hv35 := h35 _ hA e he ρ hρ0 v Gv hv1 hvdiv hvvan (θ * t) hθt0 hθt
  rw [show θ * t / ρ = 2 * θ by rw [hρ]; field_simp] at hv35
  -- assembling
  have hzρ : MemLp z 2 (volume.restrict O) := hzH1.1.mono_measure
    (Measure.restrict_mono (inter_subset_inter_left _ (ball_zero_subset_ball_zero (by linarith)))
      le_rfl)
  have hzw : MemLp (fun x => z x - w x) 2 (volume.restrict O) := hzρ.sub hw1.1
  have hwv : MemLp (fun x => w x - v x) 2 (volume.restrict O) := hw1.1.sub hv1.1
  have hzρb : scalarRms volume O z ≤ 2 ^ D * Zt := by
    have h := scalarRms_halfBall_dir_le he hρ0 (by linarith : ρ ≤ t) hzH1.1.integrable_sq
    rwa [show t / ρ = 2 by rw [hρ]; field_simp] at h
  have hwρ : scalarRms volume O w ≤ scalarRms volume O z + Er := by
    have h := scalarRms_sub_le hzρ hzw
    rwa [show (fun x => z x - (z x - w x)) = w from funext fun x => by ring] at h
  have hvρ : scalarRms volume O v ≤ scalarRms volume O w + Ewv := by
    have h := scalarRms_sub_le hw1.1 hwv
    rwa [show (fun x => w x - (w x - v x)) = v from funext fun x => by ring] at h
  have hsmall : ∀ f : Vec (n + 1) → ℝ, MemLp f 2 (volume.restrict O) →
      scalarRms volume (ball 0 (θ * t) ∩ halfSpace e) f ≤
        (1 / (2 * θ)) ^ D * scalarRms volume O f := fun f hf => by
    have h := scalarRms_halfBall_dir_le he hθt0 hθt hf.integrable_sq
    rwa [show ρ / (θ * t) = 1 / (2 * θ) by rw [hρ]; field_simp] at h
  set Eθ := ball (0 : Vec (n + 1)) (θ * t) ∩ halfSpace e with hEθ
  have hθO : Eθ ⊆ O := inter_subset_inter_left _ (ball_zero_subset_ball_zero hθt)
  have hmθ : ∀ {f : Vec (n + 1) → ℝ}, MemLp f 2 (volume.restrict O) →
      MemLp f 2 (volume.restrict Eθ) := fun hf =>
    hf.mono_measure (Measure.restrict_mono hθO le_rfl)
  have h1 : scalarRms volume Eθ z ≤ scalarRms volume Eθ w + scalarRms volume Eθ
      (fun x => z x - w x) := by
    have h := scalarRms_add_le (hmθ hw1.1) (hmθ hzw)
    rwa [show (fun x => w x + (z x - w x)) = z from funext fun x => by ring] at h
  have h2 : scalarRms volume Eθ w ≤ scalarRms volume Eθ v + scalarRms volume Eθ
      (fun x => w x - v x) := by
    have h := scalarRms_add_le (hmθ hv1.1) (hmθ hwv)
    rwa [show (fun x => v x + (w x - v x)) = w from funext fun x => by ring] at h
  have h3 := hsmall _ hzw
  have h4 := hsmall _ hwv
  set Kd := (1 / (2 * θ)) ^ D with hKd
  have hKd0 : 0 ≤ Kd := by positivity
  have hvb : scalarRms volume Eθ v ≤ 1 / 4 * Zt + (Er + Ewv) := by
    have hv0' : 0 ≤ scalarRms volume O v := scalarRms_nonneg _ _
    calc scalarRms volume Eθ v ≤ C35 * (2 * θ) * scalarRms volume O v := hv35
      _ ≤ C35 * (2 * θ) * (2 ^ D * Zt + Er + Ewv) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 4 * Zt + C35 * (2 * θ) * (Er + Ewv) := by rw [← hθC]; ring
      _ ≤ 1 / 4 * Zt + (Er + Ewv) := by
          have : 0 ≤ Er + Ewv := add_nonneg (scalarRms_nonneg _ _) (scalarRms_nonneg _ _)
          have h14 := mul_le_of_le_one_left this (by linarith only [hθC'] :
            C35 * (2 * θ) ≤ 1)
          linarith only [h14]
  calc scalarRms volume Eθ z ≤ 1 / 2 * Zt + (Kd + 1) * (2 + c2) * Ht :=
        arith_step_ext hZt0 hHt0 hε1 hε4 hKd0 hErb hEwvb h1 h2 hvb h3 h4
    _ = 1 / 2 * Zt + Kθ * (2 + c2) * (t ^ ((k : ℝ) + γ) * H) := by rw [hKθ, hHt']; ring

/-- **The error of the replacement at every radius** (filled gap; "the step of (3.146)⁰ at
degree 0, iterated"). For `z` `a`-harmonic in `E_R` with the trace
`ĝ = (g − T_k g) ∘ π_e` on `B_R ∩ ∂H_e` (`k ⩾ 1`, `[∇^k g]_{C^{0,γ}(B_R ∩ ∂H_e)} ⩽ H`), and every
`r ∈ [X_A ∨ H₂, R]`, `‖z‖_{L̲²(E_r)} ⩽ C (‖z‖_{L̲²(E_R)} + R^{k+γ} H)`, `C(k, d, Λ)`. Proof: with
`M = θ^{−d/2} ‖z‖_{L̲²(E_R)} + 2 C' R^{k+γ} H`, `‖z‖_{L̲²(E_r)} ⩽ M` on `[θR, R]` by the volume
ratio, and if it holds on `[θ^{j+1} R, R]` it holds on `[θ^{j+2} R, R]` by `step_ext` at `t = r/θ`
(`½ M + C' t^{k+γ} H ⩽ M`): the volume factor is paid once, at the fixed ratio `θ`.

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
in (3.149). -/
theorem scalarRms_le_of_ext_trace (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Ca α s : ℝ, 0 ≤ Ca → 0 < α * (((n + 1 : ℕ) : ℝ) - s) →
    ∃ H₂ : ℝ, 1 ≤ H₂ ∧
    ∀ P : Measure (CoefficientField (n + 1) Λ), HomogenizedMatrixBounds (homogenizedMatrix P) Λ →
    ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ (Xa : ℝ) (a : CoefficientField (n + 1) Λ),
      HalfSpaceApprox P e α s Ca Xa a →
    ∀ γ : ℝ, 0 < γ → ∀ g : Vec (n + 1) → ℝ, ContDiff ℝ k g → ∀ H : ℝ, 0 ≤ H → ∀ R : ℝ,
    (∀ x ∈ ball 0 R ∩ frontier (halfSpace e), ∀ y ∈ ball 0 R ∩ frontier (halfSpace e),
      Real.sqrt (∑ ι : Fin k → Fin (n + 1),
        (iteratedFDeriv ℝ k g x (fun l => Pi.single (ι l) 1) -
          iteratedFDeriv ℝ k g y (fun l => Pi.single (ι l) 1)) ^ 2) ≤
        H * euclideanNorm (x - y) ^ γ) →
    ∀ z : Vec (n + 1) → ℝ, IsSolutionHalfBall a e R (extData e k g) z →
    ∀ r : ℝ, Xa ≤ r → H₂ ≤ r → r ≤ R →
      scalarRms volume (ball 0 r ∩ halfSpace e) z ≤
        C * (scalarRms volume (ball 0 R ∩ halfSpace e) z + R ^ ((k : ℝ) + γ) * H) := by
  obtain ⟨θ, C', hθ0, hθ2, hC', hstep⟩ := step_ext hd hΛ k hk
  set D : ℝ := ((n + 1 : ℕ) : ℝ) / 2 with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨(1 / θ) ^ D + 2 * C', by positivity, fun Ca α s hCa hβ => ?_⟩
  obtain ⟨H₂, hH₂1, hst⟩ := hstep Ca α s hCa hβ
  refine ⟨H₂, hH₂1, ?_⟩
  intro P hA e he Xa a ha γ hγ g hg H hH0 R hH z hz r hXr hHr hrR
  have hr0 : 0 < r := lt_of_lt_of_le one_pos (hH₂1.trans hHr)
  have hR0 : 0 < R := lt_of_lt_of_le hr0 hrR
  have hθ1 : θ < 1 := by linarith
  set ZR := scalarRms volume (ball 0 R ∩ halfSpace e) z with hZR
  have hZR0 : 0 ≤ ZR := scalarRms_nonneg _ _
  set B := R ^ ((k : ℝ) + γ) * H with hB
  have hB0 : 0 ≤ B := mul_nonneg (Real.rpow_nonneg hR0.le _) hH0
  set M := (1 / θ) ^ D * ZR + 2 * C' * B with hM
  obtain ⟨G, hzG⟩ := hz
  have hzH1 := hzG.1
  -- the base: radii in `[θR, R]`
  have hbase : ∀ t : ℝ, θ * R ≤ t → t ≤ R →
      scalarRms volume (ball 0 t ∩ halfSpace e) z ≤ M := fun t ht htR => by
    have ht0 : 0 < t := lt_of_lt_of_le (mul_pos hθ0 hR0) ht
    have h := scalarRms_halfBall_dir_le he ht0 htR hzH1.1.integrable_sq
    have hRt : R / t ≤ 1 / θ := by
      rw [div_le_div_iff₀ ht0 hθ0]; linarith
    have h1 : (R / t) ^ D ≤ (1 / θ) ^ D :=
      Real.rpow_le_rpow (div_pos hR0 ht0).le hRt hD0
    have : 0 ≤ 2 * C' * B := by positivity
    nlinarith
  -- the induction on the number of steps
  have hclaim : ∀ j : ℕ, ∀ t : ℝ, θ ^ (j + 1) * R ≤ t → Xa ≤ t → H₂ ≤ t → t ≤ R →
      scalarRms volume (ball 0 t ∩ halfSpace e) z ≤ M := by
    intro j
    induction j with
    | zero => intro t ht _ _ htR; exact hbase t (by simpa using ht) htR
    | succ j ih =>
      intro t ht hXt hHt htR
      by_cases htθ : θ * R ≤ t
      · exact hbase t htθ htR
      rw [not_le] at htθ
      have ht0 : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le one_pos hH₂1) hHt
      set t' := t / θ with ht'
      have htt' : θ * t' = t := by rw [ht']; field_simp
      have ht'R : t' ≤ R := by rw [ht', div_le_iff₀ hθ0]; linarith
      have htt'' : t ≤ t' := by rw [ht', le_div_iff₀ hθ0]; nlinarith
      have hjt' : θ ^ (j + 1) * R ≤ t' := by
        rw [ht', le_div_iff₀ hθ0]
        calc θ ^ (j + 1) * R * θ = θ ^ (j + 1 + 1) * R := by ring
          _ ≤ t := ht
      have hHt' : ∀ x ∈ ball 0 t' ∩ frontier (halfSpace e),
          ∀ y ∈ ball 0 t' ∩ frontier (halfSpace e),
          Real.sqrt (∑ ι : Fin k → Fin (n + 1),
            (iteratedFDeriv ℝ k g x (fun l => Pi.single (ι l) 1) -
              iteratedFDeriv ℝ k g y (fun l => Pi.single (ι l) 1)) ^ 2) ≤
            H * euclideanNorm (x - y) ^ γ := fun x hx y hy =>
        hH x ⟨ball_zero_subset_ball_zero ht'R hx.1, hx.2⟩ y
          ⟨ball_zero_subset_ball_zero ht'R hy.1, hy.2⟩
      have hzt' : IsSolutionHalfBall a e t' (extData e k g) z := ⟨G, hzG.mono ht'R⟩
      have h1 := hst P hA e he Xa a ha γ hγ g hg H hH0 t' (hXt.trans htt'') (hHt.trans htt'')
        hHt' z hzt'
      rw [htt'] at h1
      have h2 := ih t' hjt' (hXt.trans htt'') (hHt.trans htt'') ht'R
      have h3 : t' ^ ((k : ℝ) + γ) * H ≤ B :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by linarith) ht'R (by positivity)) hH0
      have : 0 ≤ (1 / θ) ^ D * ZR := by positivity
      nlinarith
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hr0 hR0) hθ1
  have hjr : θ ^ (j + 1) * R ≤ r := by
    have h1 : θ ^ (j + 1) ≤ θ ^ j := pow_le_pow_of_le_one hθ0.le hθ1.le (Nat.le_succ j)
    have h2 : θ ^ j * R ≤ r := by rw [lt_div_iff₀ hR0] at hj; linarith
    nlinarith
  refine (hclaim j r hjr hXr hHr hrR).trans ?_
  have : 0 ≤ (1 / θ) ^ D := by positivity
  rw [hM]; nlinarith

end HalfSpace349

end QSH
