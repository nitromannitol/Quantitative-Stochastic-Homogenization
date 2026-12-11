import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma335TestFn
import QuantitativeStochasticHomogenization.AppB.LipschitzDirichlet
import QuantitativeStochasticHomogenization.AppB.ConvexLipschitz

/-!
# The duality bound on the trace of `q` (erratum E-3.35-q of Lemma 3.35)

For a symmetric `S` with `|ξ|² ⩽ ξ·Sξ ⩽ Λ|ξ|²`, an `S`-harmonic polynomial `q` whose trace on
`∂H_e` is `τ` (`deg τ ⩽ k`), and `w ∈ H¹(E_r)` solving `−∇·(S∇w) = 0` and vanishing on
`B_r ∩ ∂H_e`, the coefficients of `τ` are bounded by the normalized `L²(E_r)` norm of `q + w`
(`exists_traceBound`):
`∑_u |τ_u| r^{|u|} ⩽ C(d, k, Λ) ‖q + w‖_{L̲²(E_r)}`.

Testing `V = q + w` with `L*Φ_ι = ∑_{ij} S_{ij} ∂_i∂_j Φ_ι`: the `w` part vanishes
(`setIntegral_mul_testOp_eq_zero`, the weak equation tested with `Φ_ι ∈ H¹₀(E_r)` and the zero trace
of `w`), and Green's identity on `H_e` (`setIntegral_eval_mul_testOp`) gives
`∫_{E_r} q L*Φ_ι = −r^{d−2}(e·Se) (G a)_ι` with `a_ι = τ_ι r^{|ι|}`.
-/

open Set Filter Topology MvPolynomial MeasureTheory

noncomputable section

namespace QSH

open HalfSpace335

variable {n k : ℕ}

/-! ## Calculus helpers -/

private theorem coordinateDerivative_mul_du {d : ℕ} {f g : Vec d → ℝ} {x : Vec d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin d) :
    coordinateDerivative i (fun y => f y * g y) x =
      coordinateDerivative i f x * g x + f x * coordinateDerivative i g x := by
  have h : HasFDerivAt (fun y => f y * g y) (f x • fderiv ℝ g x + g x • fderiv ℝ f x) x :=
    hf.hasFDerivAt.mul hg.hasFDerivAt
  unfold coordinateDerivative
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem coordinateDerivative_sum_mul_du {d : ℕ} {f : Fin d → Vec d → ℝ} {x : Vec d}
    (hf : ∀ j, DifferentiableAt ℝ (f j) x) (c : Fin d → ℝ) (i : Fin d) :
    coordinateDerivative i (fun y => ∑ j, c j * f j y) x =
      ∑ j, c j * coordinateDerivative i (f j) x := by
  unfold coordinateDerivative
  rw [fderiv_fun_sum fun j _ => (hf j).const_mul (c j), sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_const_mul (hf j), smul_apply, smul_eq_mul]

private theorem fderiv_apply_eq_sum_du {d : ℕ} (f : Vec d → ℝ) (x v : Vec d) :
    fderiv ℝ f x v = ∑ j, v j * coordinateDerivative j f x := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : Pi.single j (v j) = v j • unitVector j := by
    ext m
    by_cases hm : m = j
    · subst hm; simp [unitVector]
    · simp [unitVector, hm]
  rw [e, map_smul, smul_eq_mul]
  rfl

/-- `∫_{H_e} ∂_i f = −∫ f(chart(y, 0)) e_i dy` for `f ∈ C¹_c`. -/
theorem integral_halfSpace_coordinateDerivative {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    {f : Vec (n + 1) → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (i : Fin (n + 1)) :
    ∫ x in halfSpace e, coordinateDerivative i f x =
      -∫ y, f (halfSpaceChart he (y, 0)) * e i := by
  have hcomp : ∀ m : Fin (n + 1), (fun x => (Pi.single i (f x) : Vec (n + 1)) m) =
      if m = i then f else fun _ => 0 := by
    intro m
    by_cases hm : m = i
    · subst hm; simp
    · simp [hm]
  have h := integral_halfSpace_div he (W := fun x => (Pi.single i (f x) : Vec (n + 1)))
    (fun m => by rw [hcomp]; split_ifs; exacts [hf, contDiff_const])
    (fun m => by rw [hcomp]; split_ifs; exacts [hfc, HasCompactSupport.zero])
  have hsum : ∀ x, ∑ m, coordinateDerivative m (fun x => (Pi.single i (f x) : Vec (n + 1)) m) x
      = coordinateDerivative i f x := by
    intro x
    rw [Finset.sum_eq_single i]
    · rw [hcomp]; simp only [↓reduceIte]
    · intro m _ hm
      rw [hcomp]
      simp [hm, coordinateDerivative]
    · simp
  simp only [hsum] at h
  rw [h]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [dot]
  rw [Finset.sum_eq_single i]
  · simp
  · intro m _ hm; simp [hm]
  · simp

/-! ## Green's identity for the polynomial -/

variable {e : Vec (n + 1)} (he : euclideanNorm e = 1)

theorem testOp_eval_eq_zero {S : Mat (n + 1)}
    {q : MvPolynomial (Fin (n + 1)) ℝ} (hq : polyDivGrad S q = 0) (x : Vec (n + 1)) :
    testOp S (fun y => eval y q) x = 0 := by
  have h := congrArg (eval x) hq
  rw [polyDivGrad_apply, map_zero] at h
  unfold testOp
  rw [← h]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eval]
  congr 1
  have e1 : coordinateDerivative j (fun y => eval y q) = fun y => eval y (pderiv j q) :=
    funext fun y => coordinateDerivative_eval j q y
  rw [e1, coordinateDerivative_eval]

theorem testOp_eq_zero_of_notMem (S : Mat (n + 1)) {f : Vec (n + 1) → ℝ} {x : Vec (n + 1)}
    (hx : x ∉ tsupport f) : testOp S f x = 0 := by
  unfold testOp
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [coordinateDerivative_eq_zero_of_notMem_tsupport
    (fun h => hx (tsupport_coordinateDerivative_subset f j h)) i, mul_zero]

private theorem coordinateDerivative_sub_du {d : ℕ} {f g : Vec d → ℝ} {x : Vec d}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin d) :
    coordinateDerivative i (fun y => f y - g y) x =
      coordinateDerivative i f x - coordinateDerivative i g x := by
  unfold coordinateDerivative
  rw [fderiv_fun_sub hf hg, sub_apply]

/-- **Green's identity on `H_e`** (filled gap for the erratum E-3.35-q): for an `S`-harmonic
polynomial `q`, `∫_{E_r} q L*Φ_ι = −r⁻¹ (Se·e) ∫ q(chart(y, 0)) θ(|y/r|²)(y/r)^ι dy`. -/
theorem setIntegral_eval_mul_testOp {S : Mat (n + 1)} (hSs : S.transpose = S)
    {q : MvPolynomial (Fin (n + 1)) ℝ} (hq : polyDivGrad S q = 0) {r : ℝ} (hr : 0 < r)
    (ι : GramIndex n k) :
    ∫ x in ball 0 r ∩ halfSpace e, eval x q * testOp S (traceTestFn he r ι) x =
      -(r⁻¹ * dot (S.mulVec e) e) * ∫ y, eval (halfSpaceChart he (y, 0)) q *
        (hyperplaneBump (r⁻¹ • y) * gramMono ι (r⁻¹ • y)) := by
  set Φ := traceTestFn he r ι with hΦdef
  set Q : Vec (n + 1) → ℝ := fun x => eval x q with hQdef
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ := contDiff_traceTestFn he r ι
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_eval_mvPolynomial q
  have hΦc : HasCompactSupport Φ := hasCompactSupport_traceTestFn he hr ι
  have hdΦ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative j Φ) :=
    fun j => contDiff_coordinateDerivative' hΦ j
  have hdQ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative j Q) :=
    fun j => contDiff_coordinateDerivative' hQ j
  have hd : ∀ {f : Vec (n + 1) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → ∀ x, DifferentiableAt ℝ f x :=
    fun hf x => hf.differentiable (by simp) x
  set A : Fin (n + 1) → Vec (n + 1) → ℝ := fun m x => ∑ j, S m j * coordinateDerivative j Φ x
  set B : Fin (n + 1) → Vec (n + 1) → ℝ := fun m x => ∑ j, S m j * coordinateDerivative j Q x
  have hA : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (A m) := fun m =>
    ContDiff.sum fun j _ => contDiff_const.mul (hdΦ j)
  have hB : ∀ m, ContDiff ℝ (⊤ : ℕ∞) (B m) := fun m =>
    ContDiff.sum fun j _ => contDiff_const.mul (hdQ j)
  set W : Vec (n + 1) → Vec (n + 1) := fun x m => Q x * A m x - Φ x * B m x with hWdef
  have hWc1 : ∀ m, ContDiff ℝ 1 fun x => W x m := fun m =>
    ((hQ.mul (hA m)).sub (hΦ.mul (hB m))).of_le (by exact_mod_cast le_top)
  have hAc : ∀ m, HasCompactSupport (A m) := fun m => by
    have h := hasCompactSupport_finset_sum' Finset.univ
      (f := fun j x => S m j * coordinateDerivative j Φ x)
      (fun j _ => (hasCompactSupport_coordinateDerivative hΦc j).mul_left (f := fun _ => S m j))
    exact h
  have hWcs : ∀ m, HasCompactSupport fun x => W x m := fun m =>
    ((hAc m).mul_left (f := Q)).sub (hΦc.mul_right (f' := B m))
  have hdiv : ∀ x, ∑ m, coordinateDerivative m (fun x => W x m) x = Q x * testOp S Φ x := by
    intro x
    have hm : ∀ m, coordinateDerivative m (fun x => W x m) x =
        (coordinateDerivative m Q x * A m x + Q x * ∑ j, S m j *
          coordinateDerivative m (coordinateDerivative j Φ) x) -
        (coordinateDerivative m Φ x * B m x + Φ x * ∑ j, S m j *
          coordinateDerivative m (coordinateDerivative j Q) x) := by
      intro m
      show coordinateDerivative m (fun x => Q x * A m x - Φ x * B m x) x = _
      rw [coordinateDerivative_sub_du (f := fun y => Q y * A m y) (g := fun y => Φ y * B m y)
        ((hd hQ x).mul (hd (hA m) x))
        ((hd hΦ x).mul (hd (hB m) x)), coordinateDerivative_mul_du (hd hQ x) (hd (hA m) x),
        coordinateDerivative_mul_du (hd hΦ x) (hd (hB m) x),
        coordinateDerivative_sum_mul_du (fun j => hd (hdΦ j) x),
        coordinateDerivative_sum_mul_du (fun j => hd (hdQ j) x)]
    simp only [hm]
    have hT := testOp_eval_eq_zero hq x
    have hsym : ∑ m, coordinateDerivative m Q x * A m x =
        ∑ m, coordinateDerivative m Φ x * B m x := by
      simp only [A, B, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
      have : S j m = S m j := by
        have := congrFun (congrFun hSs m) j; simpa [Matrix.transpose_apply] using this
      rw [this]; ring
    unfold testOp at hT ⊢
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hsym,
      ← Finset.mul_sum, ← Finset.mul_sum, hT]
    ring
  have h := integral_halfSpace_div he hWc1 hWcs
  simp only [hdiv] at h
  have hsub : ∫ x in halfSpace e, Q x * testOp S Φ x =
      ∫ x in ball 0 r ∩ halfSpace e, Q x * testOp S Φ x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (halfSpace_measurableSet e)
      inter_subset_right fun x hx => by
        have hxt : x ∉ tsupport Φ := fun h' =>
          hx.2 ⟨tsupport_traceTestFn_subset he hr ι h', hx.1⟩
        rw [testOp_eq_zero_of_notMem S hxt, mul_zero]
  rw [← hsub, h, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hc0 : dot (halfSpaceChart he (y, 0)) e = 0 := dot_halfSpaceChart he (y, 0)
  have hΦ0 : Φ (halfSpaceChart he (y, 0)) = 0 := traceTestFn_eq_zero_of_dot_eq_zero he r ι hc0
  have hbd : dot (W (halfSpaceChart he (y, 0))) e =
      Q (halfSpaceChart he (y, 0)) * fderiv ℝ Φ (halfSpaceChart he (y, 0)) (S.mulVec e) := by
    rw [fderiv_apply_eq_sum_du]
    simp only [dot, hWdef, hΦ0, zero_mul, sub_zero, A, Matrix.mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    have : S m j = S j m := by
      have := congrFun (congrFun hSs j) m; simpa [Matrix.transpose_apply] using this
    rw [this]; ring
  simp only at hbd ⊢
  rw [hbd, hΦdef, fderiv_traceTestFn_chart]
  ring


/-! ## The weak equation tested with `Φ_ι` -/

theorem convex_ball_halfSpace (r : ℝ) (e : Vec (n + 1)) :
    Convex ℝ (ball (0 : Vec (n + 1)) r ∩ halfSpace e) := by
  refine Convex.inter ?_ (halfSpace_convex e)
  rcases le_or_gt r 0 with hr | hr
  · have : ball (0 : Vec (n + 1)) r = ∅ := by
      ext y
      simp only [ball, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact hr.trans (by unfold euclideanNorm; exact Real.sqrt_nonneg _)
    rw [this]; exact convex_empty
  · rw [ball_eq_euclideanBall 0 hr]; exact PDE.convex_euclideanBall 0 r

theorem smul_mem_ball_halfSpace {e : Vec (n + 1)} (he : euclideanNorm e = 1) {r : ℝ}
    (hr : 0 < r) :
    (r / 2) • e ∈ ball (0 : Vec (n + 1)) r ∩ halfSpace e := by
  have hee : dot e e = 1 := by
    have h := he
    unfold euclideanNorm at h
    rw [Real.sqrt_eq_one] at h
    exact h
  refine ⟨?_, ?_⟩
  · show euclideanNorm ((r / 2) • e - 0) < r
    have h : euclideanSq ((r / 2) • e) = (r / 2) ^ 2 := by
      have : euclideanSq ((r / 2) • e) = (r / 2) ^ 2 * dot e e := by
        simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hee, mul_one]
    rw [sub_zero]
    unfold euclideanNorm
    rw [h, Real.sqrt_sq (by positivity)]
    linarith
  · show 0 < dot ((r / 2) • e) e
    have : dot ((r / 2) • e) e = (r / 2) * dot e e := by
      simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, hee]; linarith

/-- `Φ_ι ∈ H¹₀(E_r)`: it is smooth, supported in `B_r` and vanishes on `∂H_e`. -/
theorem H01_traceTestFn {r : ℝ} (hr : 0 < r) (ι : GramIndex n k) :
    H01 (ball 0 r ∩ halfSpace e) (traceTestFn he r ι) (gradient (traceTestFn he r ι)) := by
  set Φ := traceTestFn he r ι
  set U := ball (0 : Vec (n + 1)) r ∩ halfSpace e
  have hUo : IsOpen U := (isOpen_ball 0 r).inter (halfSpace_isOpen e)
  have hUb : Bornology.IsBounded U := (isBounded_ball 0 r).subset inter_subset_left
  have hU : IsLipschitzDomain U := isLipschitzDomain_of_convex hUo
    ⟨_, smul_mem_ball_halfSpace he hr⟩ (convex_ball_halfSpace r e) hUb
  have hΦ1 : ContDiff ℝ 1 Φ := contDiff_traceTestFn he r ι
  have hsupp : ∀ x, x ∉ ball (0 : Vec (n + 1)) r → x ∉ tsupport Φ := fun x hx h =>
    hx (tsupport_traceTestFn_subset he hr ι h)
  have hgrad0 : ∀ x, x ∉ tsupport Φ → gradient Φ x = 0 := fun x hx =>
    funext fun i => coordinateDerivative_eq_zero_of_notMem_tsupport hx i
  -- `closure U ⊆ B_{2r}`
  have hcl : closure U ⊆ ball (0 : Vec (n + 1)) (2 * r) := by
    have hK : IsClosed {x : Vec (n + 1) | euclideanNorm x ≤ r} :=
      isClosed_le (Real.continuous_sqrt.comp continuous_euclideanSq_gr) continuous_const
    refine (closure_minimal (fun x hx => ?_) hK).trans fun x hx => ?_
    · have : euclideanNorm (x - 0) < r := hx.1
      rw [sub_zero] at this
      exact this.le
    · show euclideanNorm (x - 0) < 2 * r
      rw [sub_zero]
      have : euclideanNorm x ≤ r := hx
      linarith
  -- `H¹`
  have hgc : Continuous fun x => euclideanNorm (gradient Φ x) :=
    Real.continuous_sqrt.comp (continuous_euclideanSq_gr.comp (continuous_gradient_of_contDiff hΦ1))
  obtain ⟨M, hM⟩ := hgc.bounded_above_of_compact_support
    (HasCompactSupport.intro (hasCompactSupport_traceTestFn he hr ι) fun x hx => by
      simp only [hgrad0 x hx]
      simp [euclideanNorm, euclideanSq, dot])
  have hu : H1 (ball 0 (2 * r) ∩ U) Φ (gradient Φ) := by
    rw [inter_eq_right.2 (subset_closure.trans hcl)]
    refine Lemma332.h1_of_contDiff hUo hUb hΦ1 (S := M) fun y _ => ?_
    have := hM y
    rwa [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ euclideanNorm (gradient Φ y) from
      Real.sqrt_nonneg _)] at this
  -- the zero trace
  have hv : VanishesOnFrontierWithin (ball 0 (2 * r)) U Φ (gradient Φ) := by
    have h := vanishesOnFrontierWithin_of_eq_zero_on_hyperplane n.succ_pos he hΦ1
      (fun x hx => traceTestFn_eq_zero_of_dot_eq_zero he r ι hx) (ball 0 (2 * r))
    have e1 : U.indicator Φ = (halfSpace e).indicator Φ := by
      funext x
      by_cases hxb : x ∈ ball (0 : Vec (n + 1)) r
      · by_cases hxH : x ∈ halfSpace e <;> simp [Set.indicator, U, hxb, hxH]
      · have h0 : Φ x = 0 := image_eq_zero_of_notMem_tsupport (hsupp x hxb)
        simp [Set.indicator, U, hxb, h0]
    have e2 : U.indicator (gradient Φ) = (halfSpace e).indicator (gradient Φ) := by
      funext x
      by_cases hxb : x ∈ ball (0 : Vec (n + 1)) r
      · by_cases hxH : x ∈ halfSpace e <;> simp [Set.indicator, U, hxb, hxH]
      · have h0 : gradient Φ x = 0 := hgrad0 x (hsupp x hxb)
        simp [Set.indicator, U, hxb, h0]
    unfold VanishesOnFrontierWithin at h ⊢
    rwa [e1, e2]
  exact LipschitzDirichlet.H01_of_vanishesOnFrontierWithin hU hUb (isOpen_ball 0 (2 * r)) hcl hu hv

private theorem integrable_mul_of_compactSupport_du {U : Set (Vec (n + 1))} {f g : Vec (n + 1) → ℝ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hg : Integrable g (volume.restrict U)) :
    Integrable (fun x => g x * f x) (volume.restrict U) := by
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hfc
  have h := hg.bdd_mul (c := C) hf.aestronglyMeasurable (Eventually.of_forall hC)
  exact h.congr (Eventually.of_forall fun x => mul_comm _ _)

/-- **The weak part** (filled gap for the erratum E-3.35-q): for `w` vanishing on `B_r ∩ ∂H_e`
with `−∇·(S∇w) = 0` in `E_r`, `∫_{E_r} w L*Φ_ι = 0` (the zero trace of `w`, then the weak
equation tested with `Φ_ι ∈ H¹₀(E_r)`). -/
theorem setIntegral_mul_testOp_eq_zero {S : Mat (n + 1)} (hSs : S.transpose = S) {K : ℝ}
    (hK : 0 ≤ K) (hSn : ∀ ξ, euclideanNorm (S.mulVec ξ) ≤ K * euclideanNorm ξ) {r : ℝ}
    (hr : 0 < r) (ι : GramIndex n k) {w : Vec (n + 1) → ℝ} {Gw : Vec (n + 1) → Vec (n + 1)}
    (hw : MemLp w 2 (volume.restrict (ball 0 r ∩ halfSpace e)))
    (hG : MemLp Gw 2 (volume.restrict (ball 0 r ∩ halfSpace e)))
    (hvan : VanishesOnFrontierWithin (ball 0 r) (halfSpace e) w Gw)
    (hdiv : HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => S.mulVec (Gw x)) (fun _ => 0)) :
    ∫ x in ball 0 r ∩ halfSpace e, w x * testOp S (traceTestFn he r ι) x = 0 := by
  set Φ := traceTestFn he r ι
  set U := ball (0 : Vec (n + 1)) r ∩ halfSpace e
  have hUt : volume U < ⊤ := (isBounded_ball 0 r).subset inter_subset_left |>.measure_lt_top
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUt.ne
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ := contDiff_traceTestFn he r ι
  have hΦc : HasCompactSupport Φ := hasCompactSupport_traceTestFn he hr ι
  have hdΦ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative j Φ) :=
    fun j => contDiff_coordinateDerivative' hΦ j
  set ψ : Fin (n + 1) → Vec (n + 1) → ℝ := fun i x => ∑ j, S i j * coordinateDerivative j Φ x
  have hψ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) := fun i =>
    ContDiff.sum fun j _ => contDiff_const.mul (hdΦ j)
  have hψc : ∀ i, HasCompactSupport (ψ i) := fun i =>
    hasCompactSupport_finset_sum' Finset.univ (f := fun j x => S i j * coordinateDerivative j Φ x)
      (fun j _ => (hasCompactSupport_coordinateDerivative hΦc j).mul_left (f := fun _ => S i j))
  have hψt : ∀ i, IsSpatialTest (ball 0 r) (ψ i) := fun i => by
    refine ⟨hψ i, hψc i, (closure_minimal (fun x hx => ?_) (isClosed_tsupport Φ)).trans
      (tsupport_traceTestFn_subset he hr ι)⟩
    by_contra h
    exact hx (Finset.sum_eq_zero fun j _ => by
      rw [coordinateDerivative_eq_zero_of_notMem_tsupport h j, mul_zero])
  have hd : ∀ {f : Vec (n + 1) → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → ∀ x, DifferentiableAt ℝ f x :=
    fun hf x => hf.differentiable (by simp) x
  -- the zero trace of `w`, coordinate by coordinate
  have hHm : MeasurableSet (halfSpace e) := halfSpace_measurableSet e
  have hcoord : ∀ i, ∫ x in U, w x * coordinateDerivative i (ψ i) x =
      -∫ x in U, Gw x i * ψ i x := by
    intro i
    have h := (hvan i).2.2 (ψ i) (hψt i)
    have e1 : ∀ x, (halfSpace e).indicator w x * coordinateDerivative i (ψ i) x =
        (halfSpace e).indicator (fun x => w x * coordinateDerivative i (ψ i) x) x := fun x => by
      by_cases hx : x ∈ halfSpace e <;> simp [Set.indicator, hx]
    have e2 : ∀ x, (halfSpace e).indicator Gw x i * ψ i x =
        (halfSpace e).indicator (fun x => Gw x i * ψ i x) x := fun x => by
      by_cases hx : x ∈ halfSpace e <;> simp [Set.indicator, hx]
    simp only [e1, e2, setIntegral_indicator hHm] at h
    exact h
  have hw1 : Integrable w (volume.restrict U) := hw.integrable one_le_two
  have hG1 : ∀ i, Integrable (fun x => Gw x i) (volume.restrict U) := fun i =>
    (MemLp.eval hG i).integrable one_le_two
  have hcont : ∀ i, Continuous (coordinateDerivative i (ψ i)) := fun i =>
    (contDiff_coordinateDerivative' (hψ i) i).continuous
  have hI1 : ∀ i, Integrable (fun x => w x * coordinateDerivative i (ψ i) x) (volume.restrict U) :=
    fun i => integrable_mul_of_compactSupport_du (hcont i)
      (hasCompactSupport_coordinateDerivative (hψc i) i) hw1
  have hI2 : ∀ i, Integrable (fun x => Gw x i * ψ i x) (volume.restrict U) := fun i =>
    integrable_mul_of_compactSupport_du (hψ i).continuous (hψc i) (hG1 i)
  -- `∑_i ∂_i ψ_i = L*Φ`
  have hsum1 : ∀ x, ∑ i, w x * coordinateDerivative i (ψ i) x = w x * testOp S Φ x := by
    intro x
    rw [← Finset.mul_sum]
    congr 1
    unfold testOp
    refine Finset.sum_congr rfl fun i _ => ?_
    exact coordinateDerivative_sum_mul_du (fun j => hd (hdΦ j) x) _ i
  -- `∑_i (∇w)_i ψ_i = S∇w · ∇Φ`
  have hsum2 : ∀ x, ∑ i, Gw x i * ψ i x = dot (S.mulVec (Gw x)) (gradient Φ x) := by
    intro x
    simp only [ψ, dot, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have : S i j = S j i := by
      have := congrFun (congrFun hSs j) i; simpa [Matrix.transpose_apply] using this
    rw [this, show gradient Φ x j = coordinateDerivative j Φ x from rfl]; ring
  have hSG : MemLp (fun x => S.mulVec (Gw x)) 2 (volume.restrict U) :=
    Lemma329.memLp_field_mulVec (b := fun _ => S) ((isOpen_ball 0 r).inter
      (halfSpace_isOpen e)).measurableSet hK (fun _ _ => aestronglyMeasurable_const)
      (fun _ _ ξ => hSn ξ) hG
  have hzero := HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 hSG hdiv
    (H01_traceTestFn he hr ι)
  calc ∫ x in U, w x * testOp S Φ x
      = ∑ i, ∫ x in U, w x * coordinateDerivative i (ψ i) x := by
        rw [← integral_finsetSum _ fun i _ => hI1 i]
        exact integral_congr_ae (Eventually.of_forall fun x => (hsum1 x).symm)
    _ = -∑ i, ∫ x in U, Gw x i * ψ i x := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => hcoord i
    _ = 0 := by
        rw [← integral_finsetSum _ fun i _ => hI2 i, neg_eq_zero, ← hzero]
        exact integral_congr_ae (Eventually.of_forall fun x => hsum2 x)

end QSH
