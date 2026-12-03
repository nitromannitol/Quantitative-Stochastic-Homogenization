import QuantitativeStochasticHomogenization.Front.Notation

/-!
# The Legendre transform of a uniformly convex function

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.3, the facts about the Legendre–Fenchel transform behind (11.32)–(11.35).

Let `f : ℝᵈ → ℝ` be differentiable and satisfy, for all `q, q'`,
`c |q' - q|² ≤ f(q') - f(q) - (q' - q) · ∇f(q) ≤ ½ |q' - q|²`, with `c > 0`
(uniform convexity and a quadratic upper bound).

* `bijective_gradient_of_quadratic_bounds`: `∇f` is a bijection of `ℝᵈ`, so that `(∇f)⁻¹` is the
  inverse function used in (11.35).
* `iSup_dot_sub_eq_of_gradient_eq`: the supremum `f*(p) = sup_q (p · q - f(q))` defining the
  Legendre transform is attained at the point `q₀` with `∇f(q₀) = p`.
* `iSup_dot_sub_quadratic_bounds`: the second-order expansion of `f*` at `p`, with linear term
  `(p' - p) · q₀`, where `q₀ = (∇f)⁻¹(p)`.
* `gradient_iSup_dot_sub`: `f*` is differentiable with `∇f*(p) = (∇f)⁻¹(p)`.
-/

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Elementary lemmas -/

/-- The two-sided quadratic bounds on `f` relative to its gradient. -/
private def QuadraticBounds (f : Vec d → ℝ) (c : ℝ) : Prop :=
  ∀ q q' : Vec d, c * euclideanSq (q' - q) ≤ f q' - f q - dot (q' - q) (gradient f q) ∧
    f q' - f q - dot (q' - q) (gradient f q) ≤ (1 / 2 : ℝ) * euclideanSq (q' - q)

private theorem dot_eq_dotProduct (x y : Vec d) : dot x y = dotProduct x y := rfl

private theorem euclideanSq_eq_dotProduct (x : Vec d) : euclideanSq x = dotProduct x x := rfl

private theorem euclideanSq_nonneg_aux (x : Vec d) : 0 ≤ euclideanSq x :=
  show 0 ≤ ∑ i, x i * x i from Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem eq_zero_of_euclideanSq_eq_zero {x : Vec d} (h : euclideanSq x = 0) : x = 0 :=
  dotProduct_self_eq_zero.mp h

/-- `‖x‖² ≤ |x|²` for the supremum norm. -/
private theorem norm_sq_le_euclideanSq (x : Vec d) : ‖x‖ ^ 2 ≤ euclideanSq x := by
  have h : ‖x‖ ≤ Real.sqrt (euclideanSq x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j))
      (Finset.mem_univ i) |>.trans_eq (by simp [euclideanSq, dot, sq])
  calc ‖x‖ ^ 2 ≤ Real.sqrt (euclideanSq x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = euclideanSq x := Real.sq_sqrt (euclideanSq_nonneg_aux x)

/-- `|x|² ≤ d ‖x‖²` for the supremum norm. -/
private theorem euclideanSq_le_card_mul_norm_sq (x : Vec d) :
    euclideanSq x ≤ d * ‖x‖ ^ 2 := by
  calc euclideanSq x = ∑ i, x i * x i := rfl
    _ ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at this
        nlinarith [abs_mul_abs_self (x i), abs_nonneg (x i)]
    _ = d * ‖x‖ ^ 2 := by simp

/-- `∇f` is strongly monotone: `2c |q' - q|² ≤ (∇f(q') - ∇f(q)) · (q' - q)`. -/
private theorem two_mul_mul_euclideanSq_le {f : Vec d → ℝ} {c : ℝ} (hf : QuadraticBounds f c)
    (q q' : Vec d) :
    2 * c * euclideanSq (q' - q) ≤ dot (gradient f q' - gradient f q) (q' - q) := by
  have h1 := (hf q q').1
  have h2 := (hf q' q).1
  simp only [euclideanSq_eq_dotProduct, dot_eq_dotProduct, sub_dotProduct, dotProduct_sub]
    at h1 h2 ⊢
  simp only [dotProduct_comm] at h1 h2 ⊢
  linarith

/-- The gradient `∇f` is injective. -/
private theorem injective_gradient {f : Vec d → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : QuadraticBounds f c) : Function.Injective (gradient f) := fun q q' h => by
  have h1 := two_mul_mul_euclideanSq_le hf q q'
  rw [h, sub_self] at h1
  have h2 : dot (0 : Vec d) (q' - q) = 0 := by simp [dot]
  rw [h2] at h1
  have h3 : euclideanSq (q' - q) = 0 :=
    le_antisymm (by nlinarith [euclideanSq_nonneg_aux (q' - q)]) (euclideanSq_nonneg_aux _)
  exact (sub_eq_zero.mp (eq_zero_of_euclideanSq_eq_zero h3)).symm

/-- Co-coercivity: `½ |∇f(y) - ∇f(q)|² ≤ f(y) - f(q) - (y - q) · ∇f(q)`. -/
private theorem half_euclideanSq_le {f : Vec d → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : QuadraticBounds f c) (q y : Vec d) :
    (1 / 2 : ℝ) * euclideanSq (gradient f y - gradient f q) ≤
      f y - f q - dot (y - q) (gradient f q) := by
  have h1 := (hf y (y - (gradient f y - gradient f q))).2
  have h2 := (hf q (y - (gradient f y - gradient f q))).1
  have h3 := mul_nonneg hc.le (euclideanSq_nonneg_aux (y - (gradient f y - gradient f q) - q))
  simp only [euclideanSq_eq_dotProduct, dot_eq_dotProduct, sub_dotProduct, dotProduct_sub]
    at h1 h2 h3 ⊢
  simp only [dotProduct_comm] at h1 h2 h3 ⊢
  linarith

/-- The function `q ↦ p · q` as a continuous linear map. -/
private def dotLinear (p : Vec d) : Vec d →L[ℝ] ℝ :=
  ∑ i, p i • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)

private theorem dotLinear_apply (p q : Vec d) : dotLinear p q = dot p q := by
  simp only [dotLinear, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dot]

/-- The gradient `∇f` is surjective. -/
private theorem exists_gradient_eq {f : Vec d → ℝ} {c : ℝ} (hc : 0 < c)
    (hfd : Differentiable ℝ f) (hf : QuadraticBounds f c) (p : Vec d) :
    ∃ q, gradient f q = p := by
  set a : Vec d := gradient f 0 - p with ha
  set A : ℝ := ∑ i, |a i| with hA
  set φ : Vec d → ℝ := fun q => f q - dot p q with hφ
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hφc : Continuous φ := by
    have : φ = fun q => f q - dotLinear p q := by
      funext q
      rw [hφ, dotLinear_apply]
    rw [this]
    exact hfd.continuous.sub (dotLinear p).continuous
  have hφ0 : φ 0 = f 0 := by simp [hφ, dot]
  have hcoer : ∀ q : Vec d, A / c < ‖q‖ → φ 0 < φ q := fun q hq => by
    have h1 := (hf 0 q).1
    rw [sub_zero] at h1
    have h2 : -(‖q‖ * A) ≤ dot q a := by
      have : ∀ i, -(‖q‖ * |a i|) ≤ q i * a i := fun i => by
        have := norm_le_pi_norm q i
        rw [Real.norm_eq_abs] at this
        calc -(‖q‖ * |a i|) ≤ -(|q i| * |a i|) :=
              neg_le_neg (mul_le_mul_of_nonneg_right this (abs_nonneg _))
          _ = -|q i * a i| := by rw [abs_mul]
          _ ≤ q i * a i := neg_abs_le _
      calc -(‖q‖ * A) = ∑ i, -(‖q‖ * |a i|) := by simp [hA, Finset.mul_sum]
        _ ≤ ∑ i, q i * a i := Finset.sum_le_sum fun i _ => this i
        _ = dot q a := rfl
    have h3 := norm_sq_le_euclideanSq q
    have h4 : dot q (gradient f 0) - dot p q = dot q a := by
      simp only [ha, dot_eq_dotProduct, dotProduct_sub, dotProduct_comm]
    have h5 : A < c * ‖q‖ := by rwa [div_lt_iff₀ hc, mul_comm] at hq
    have h6 : 0 < ‖q‖ := lt_of_le_of_lt (div_nonneg hA0 hc.le) hq
    rw [hφ0]
    simp only [hφ]
    nlinarith [mul_le_mul_of_nonneg_left h3 hc.le, mul_pos h6 (sub_pos.mpr h5)]
  have hr : 0 ≤ A / c + 1 := by positivity
  obtain ⟨q, hqK, hmin⟩ := (isCompact_closedBall (0 : Vec d) (A / c + 1)).exists_isMinOn
    ⟨0, by simpa using hr⟩ hφc.continuousOn
  have hqlt : ‖q‖ < A / c + 1 := by
    have h0 : ‖q‖ ≤ A / c := by
      by_contra hlt
      have := hcoer q (not_le.mp hlt)
      have := hmin (Metric.mem_closedBall_self hr)
      simp only [Set.mem_ofPred_eq] at this
      linarith
    linarith
  have hloc : IsLocalMin φ q := by
    refine hmin.isLocalMin (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ?_)
      Metric.ball_subset_closedBall)
    simpa using hqlt
  have hd : HasFDerivAt φ (fderiv ℝ f q - dotLinear p) q := by
    have : φ = fun q => f q - dotLinear p q := by
      funext q
      rw [hφ, dotLinear_apply]
    rw [this]
    exact (hfd q).hasFDerivAt.sub (dotLinear p).hasFDerivAt
  have h0 := hloc.fderiv_eq_zero
  rw [hd.fderiv] at h0
  refine ⟨q, funext fun i => ?_⟩
  have := congrArg (fun L : Vec d →L[ℝ] ℝ => L (unitVector i)) h0
  simp only [sub_apply, zero_apply, dotLinear_apply,
    unitVector] at this
  have e : dot p (Pi.single i 1) = p i := by simp [dot, Pi.single_apply]
  rw [e] at this
  exact sub_eq_zero.mp this

/-! ## The Legendre transform -/

/-- The gradient of such an `f` is a bijection of `ℝᵈ`. -/
theorem bijective_gradient_of_quadratic_bounds {f : Vec d → ℝ} {c : ℝ} (hc : 0 < c)
    (hfd : Differentiable ℝ f)
    (hf : ∀ q q' : Vec d, c * euclideanSq (q' - q) ≤ f q' - f q - dot (q' - q) (gradient f q) ∧
      f q' - f q - dot (q' - q) (gradient f q) ≤ (1 / 2 : ℝ) * euclideanSq (q' - q)) :
    Function.Bijective (gradient f) :=
  ⟨injective_gradient hc hf, fun p => exists_gradient_eq hc hfd hf p⟩

/-- The supremum defining the Legendre transform at `p` is attained where `∇f = p`. -/
theorem iSup_dot_sub_eq_of_gradient_eq {f : Vec d → ℝ} {c : ℝ} (hc : 0 < c)
    (_hfd : Differentiable ℝ f)
    (hf : ∀ q q' : Vec d, c * euclideanSq (q' - q) ≤ f q' - f q - dot (q' - q) (gradient f q) ∧
      f q' - f q - dot (q' - q) (gradient f q) ≤ (1 / 2 : ℝ) * euclideanSq (q' - q))
    {p q₀ : Vec d} (hq₀ : gradient f q₀ = p) :
    (⨆ q : Vec d, dot p q - f q) = dot p q₀ - f q₀ := by
  refine IsLUB.ciSup_eq (IsGreatest.isLUB ⟨⟨q₀, rfl⟩, ?_⟩)
  rintro _ ⟨q, rfl⟩
  have h := (hf q₀ q).1
  have h3 := mul_nonneg hc.le (euclideanSq_nonneg_aux (q - q₀))
  subst hq₀
  simp only [euclideanSq_eq_dotProduct, dot_eq_dotProduct, sub_dotProduct, dotProduct_sub]
    at h h3 ⊢
  simp only [dotProduct_comm] at h h3 ⊢
  linarith

/-- Quadratic expansion of the Legendre transform `f*` at `p`, with `q₀ = (∇f)⁻¹(p)`. -/
theorem iSup_dot_sub_quadratic_bounds {f : Vec d → ℝ} {c : ℝ} (hc : 0 < c)
    (hfd : Differentiable ℝ f)
    (hf : ∀ q q' : Vec d, c * euclideanSq (q' - q) ≤ f q' - f q - dot (q' - q) (gradient f q) ∧
      f q' - f q - dot (q' - q) (gradient f q) ≤ (1 / 2 : ℝ) * euclideanSq (q' - q))
    {p q₀ : Vec d} (hq₀ : gradient f q₀ = p) (p' : Vec d) :
    (1 / 2 : ℝ) * euclideanSq (p' - p) ≤
        (⨆ q : Vec d, dot p' q - f q) - (⨆ q : Vec d, dot p q - f q) - dot (p' - p) q₀ ∧
      (⨆ q : Vec d, dot p' q - f q) - (⨆ q : Vec d, dot p q - f q) - dot (p' - p) q₀ ≤
        1 / (4 * c) * euclideanSq (p' - p) := by
  obtain ⟨q₁, hq₁⟩ := exists_gradient_eq hc hfd hf p'
  rw [iSup_dot_sub_eq_of_gradient_eq hc hfd hf hq₁, iSup_dot_sub_eq_of_gradient_eq hc hfd hf hq₀]
  have hlow := half_euclideanSq_le hc hf q₁ q₀
  have hup := (hf q₀ q₁).1
  have hsq := euclideanSq_nonneg_aux (p' - p - (2 * c) • (q₁ - q₀))
  subst hq₀ hq₁
  have hsq' : 0 ≤ euclideanSq (gradient f q₁ - gradient f q₀) -
      4 * c * dot (gradient f q₁ - gradient f q₀) (q₁ - q₀) +
        4 * c ^ 2 * euclideanSq (q₁ - q₀) := by
    simp only [euclideanSq_eq_dotProduct, dot_eq_dotProduct, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at hsq ⊢
    simp only [dotProduct_comm] at hsq ⊢
    linarith
  constructor
  · simp only [euclideanSq_eq_dotProduct, dot_eq_dotProduct, sub_dotProduct, dotProduct_sub]
      at hlow ⊢
    simp only [dotProduct_comm] at hlow ⊢
    linarith
  · rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have hD : f q₀ - f q₁ - dot (q₀ - q₁) (gradient f q₁) ≤
        dot (gradient f q₁ - gradient f q₀) (q₁ - q₀) - c * euclideanSq (q₁ - q₀) := by
      simp only [euclideanSq_eq_dotProduct, dot_eq_dotProduct, sub_dotProduct, dotProduct_sub]
        at hup ⊢
      simp only [dotProduct_comm] at hup ⊢
      linarith
    have := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 4 * c)
    simp only [euclideanSq_eq_dotProduct, dot_eq_dotProduct, sub_dotProduct, dotProduct_sub]
      at this hsq' ⊢
    simp only [dotProduct_comm] at this hsq' ⊢
    nlinarith

/-- The derivative of the Legendre transform `f*` at `p`, as a continuous linear map. -/
private theorem hasFDerivAt_iSup_dot_sub {f : Vec d → ℝ} {c : ℝ} (hc : 0 < c)
    (hfd : Differentiable ℝ f) (hf : QuadraticBounds f c) {p q₀ : Vec d}
    (hq₀ : gradient f q₀ = p) :
    HasFDerivAt (fun p' : Vec d => ⨆ q : Vec d, dot p' q - f q) (dotLinear q₀) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
  set C : ℝ := d / (4 * c) with hC
  have hC0 : 0 ≤ C := by positivity
  have hM : 0 < C + 1 := by linarith
  have hball : Metric.ball (0 : Vec d) (ε / (C + 1)) ∈ nhds (0 : Vec d) :=
    Metric.ball_mem_nhds _ (div_pos hε hM)
  filter_upwards [hball] with h hh
  rw [mem_ball_zero_iff] at hh
  obtain ⟨b1, b2⟩ := iSup_dot_sub_quadratic_bounds hc hfd hf hq₀ (p + h)
  rw [add_sub_cancel_left] at b1 b2
  have e : dot q₀ h = dot h q₀ := dotProduct_comm _ _
  rw [dotLinear_apply, e, Real.norm_eq_abs, abs_of_nonneg (by linarith [euclideanSq_nonneg_aux h])]
  have hs := euclideanSq_le_card_mul_norm_sq h
  have hn := norm_nonneg h
  have hq : 1 / (4 * c) * euclideanSq h ≤ C * ‖h‖ ^ 2 := by
    calc 1 / (4 * c) * euclideanSq h ≤ 1 / (4 * c) * (d * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = C * ‖h‖ ^ 2 := by rw [hC]; ring
  have hlt : ‖h‖ * (C + 1) ≤ ε := by
    have := mul_lt_mul_of_pos_right hh hM
    rw [div_mul_cancel₀ _ hM.ne'] at this
    exact this.le
  have : C * ‖h‖ ^ 2 ≤ ε * ‖h‖ := by
    nlinarith [mul_nonneg hn hn, mul_nonneg hC0 hn, mul_nonneg hn (mul_nonneg hn hn)]
  linarith

/-- The Legendre transform is differentiable, with gradient `(∇f)⁻¹`. -/
theorem gradient_iSup_dot_sub {f : Vec d → ℝ} {c : ℝ} (hc : 0 < c)
    (hfd : Differentiable ℝ f)
    (hf : ∀ q q' : Vec d, c * euclideanSq (q' - q) ≤ f q' - f q - dot (q' - q) (gradient f q) ∧
      f q' - f q - dot (q' - q) (gradient f q) ≤ (1 / 2 : ℝ) * euclideanSq (q' - q))
    {p q₀ : Vec d} (hq₀ : gradient f q₀ = p) :
    Differentiable ℝ (fun p' : Vec d => ⨆ q : Vec d, dot p' q - f q) ∧
      gradient (fun p' : Vec d => ⨆ q : Vec d, dot p' q - f q) p = q₀ := by
  refine ⟨fun p' => ?_, ?_⟩
  · obtain ⟨q', hq'⟩ := exists_gradient_eq hc hfd hf p'
    exact (hasFDerivAt_iSup_dot_sub hc hfd hf hq').differentiableAt
  · funext i
    simp only [gradient, coordinateDerivative]
    rw [(hasFDerivAt_iSup_dot_sub hc hfd hf hq₀).fderiv, dotLinear_apply]
    simp [dot, unitVector, Pi.single_apply]

end QSH
