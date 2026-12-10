import QuantitativeStochasticHomogenization.Ch03.Sec03.Equation352
import QuantitativeStochasticHomogenization.Ch03.Sec03.PolynomialDerivatives
import QuantitativeStochasticHomogenization.Ch03.Sec03.Lemma39
import QuantitativeStochasticHomogenization.Ch02.Sec03.Theorem218Polynomial
import QuantitativeStochasticHomogenization.Ch02.Sec03.HomogenizedInverse
import QuantitativeStochasticHomogenization.Ch11.Sec05.BallLipschitzDomain

/-!
# The estimate (3.52) with the right-hand side of Lemma 3.9

Armstrong–Kuusi–Mourrat, Lemma 3.9 (AKM.txt 6736-6744): "the proof is almost identical to that of
(3.46), except that it requires a version of Theorem 2.18 with (smooth) right-hand sides". Step 1 of
the proof of (3.46), (3.52), for a polynomial `p` of degree at most `k`: the solution
`u ∈ p + H¹₀(B_r)` of `-∇·(a∇u) = -∇·(ā∇p)` in `B_r` satisfies
`‖u - p‖_{L̲²(B_r)} ≤ C r^{-γ} ‖p‖_{L̲²(B_r)}`
(`equation_3_52_source`), by `theorem_2_18_smooth_source` after the dilation `x ↦ 2r x`, as
`equation_3_52` is obtained from Theorem 2.18.

The solution is `p + w` with `w ∈ H¹₀(B_r)` given by `exists_ballDirichlet_field` with the field
`∇p - a⁻¹ā∇p` (`exists_ballDirichlet_source`). The bound `M` of the first three derivatives of the
dilated polynomial on `B_{1/2}` is `C(k, d)` times its `L̲²(B_{1/2})` norm
(`exists_polynomial_derivatives_le`).
-/

open MeasureTheory Filter Set Topology
open scoped Pointwise

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

theorem isUnit_coefficient (a : CoefficientField d Λ) (x : Vec d) : IsUnit (a x) := by
  have hinj : Function.Injective (a x).mulVec := by
    intro u v huv
    have h := (a.elliptic x (u - v)).1
    rw [Matrix.mulVec_sub, huv, sub_self] at h
    have h0 : dot (u - v) (0 : Vec d) = 0 := by simp [dot]
    rw [h0] at h
    exact sub_eq_zero.1 (eq_zero_of_euclideanSq_nonpos h)
  exact Matrix.mulVec_injective_iff_isUnit.1 hinj

theorem coefficient_mulVec_inv_mulVec (a : CoefficientField d Λ) (x v : Vec d) :
    (a x).mulVec ((a x)⁻¹.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).1 (isUnit_coefficient a x)), Matrix.one_mulVec]

/-- `|a(x)⁻¹ v| ≤ |v|`. -/
theorem euclideanSq_coefficient_inv_mulVec_le (a : CoefficientField d Λ) (x v : Vec d) :
    euclideanSq ((a x)⁻¹.mulVec v) ≤ euclideanSq v := by
  set w := (a x)⁻¹.mulVec v
  have h1 := (a.elliptic x w).1
  rw [coefficient_mulVec_inv_mulVec] at h1
  have hcs : dot w v ^ 2 ≤ euclideanSq w * euclideanSq v := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w v
    simpa only [euclideanSq, dot, sq] using h
  have h0 : 0 ≤ euclideanSq w := euclideanSq_nonneg w
  have hv0 : 0 ≤ euclideanSq v := euclideanSq_nonneg v
  rcases h0.eq_or_lt with hw | hw
  · rw [← hw]; exact hv0
  · nlinarith

theorem aemeasurable_det_of_entries {M : Vec d → Mat d}
    (h : ∀ i j, AEMeasurable (fun x => M x i j) volume) :
    AEMeasurable (fun x => (M x).det) volume := by
  simp only [Matrix.det_apply']
  exact Finset.aemeasurable_fun_sum _ fun σ _ =>
    (Finset.aemeasurable_fun_prod _ fun i _ => h (σ i) i).const_mul _

theorem aemeasurable_coefficient_inv_entry (a : CoefficientField d Λ) (i j : Fin d) :
    AEMeasurable (fun x => (a x)⁻¹ i j) volume := by
  classical
  have ha : ∀ k l, AEMeasurable (fun x => a x k l) volume := fun k l =>
    (a.locally_integrable k l).aestronglyMeasurable.aemeasurable
  have e : (fun x => (a x)⁻¹ i j) = fun x => (a x).det⁻¹ *
      ((a x).updateRow j (Pi.single i 1)).det := by
    funext x
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.adjugate_apply]
  rw [e]
  refine (aemeasurable_det_of_entries ha).inv.mul (aemeasurable_det_of_entries fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases hk : k = j
  · simp only [hk, ite_true]; exact aemeasurable_const
  · simp only [hk, ite_false]; exact ha k l

/-- A smooth function has its classical gradient as weak gradient. -/
private theorem hasWeakGradient_gradient_of_contDiff' {G : Vec d → ℝ} (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (U : Set (Vec d)) : HasWeakGradient U G (gradient G) := fun i =>
  ⟨hG.continuous.locallyIntegrable.locallyIntegrableOn U,
    (continuous_coordinateDerivative (hG.of_le (by simp)) i).locallyIntegrable.locallyIntegrableOn
      U,
    fun φ hφ => setIntegral_mul_coordinateDerivative_of_contDiff hG hφ i⟩

private theorem continuous_euclideanNorm' : Continuous (euclideanNorm : Vec d → ℝ) := by
  unfold euclideanNorm euclideanSq dot
  exact Real.continuous_sqrt.comp
    (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i))

/-- A continuous function is bounded on a Euclidean ball. -/
theorem exists_bound_on_ball {g : Vec d → ℝ} (hg : Continuous g) (ρ : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ ball (0 : Vec d) ρ, |g x| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec d) ρ).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x hx => ?_⟩
  have hx' : x ∈ Metric.closedBall (0 : Vec d) ρ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_).trans
      (mem_ball_zero_iff'.1 hx).le
    rw [Real.norm_eq_abs]
    exact abs_coord_le_euclideanNorm x i
  exact (hM x hx').trans (le_max_left _ _)

/-- **The Dirichlet problem in `B_ρ` with a right-hand side `-∇·(A∇f)`**: there is
`w ∈ H¹₀(B_ρ)` with `-∇·(b(∇w + ∇f) - A∇f) = 0` in `B_ρ`. -/
theorem exists_ballDirichlet_source (hΛ : 1 ≤ Λ) (hd : 0 < d) {ρ : ℝ} (hρ : 0 < ρ)
    (b : CoefficientField d Λ) (A : Mat d) {f : Vec d → ℝ} (hf : Continuous (gradient f)) :
    ∃ (w : Vec d → ℝ) (gw : Vec d → Vec d), H01 (ball 0 ρ) w gw ∧
      HasWeakDivergence (ball 0 ρ)
        (fun x => (b x).mulVec (gw x + gradient f x) - A.mulVec (gradient f x)) (fun _ => 0) := by
  set F : Vec d → Vec d := fun x => gradient f x - (b x)⁻¹.mulVec (A.mulVec (gradient f x))
    with hFdef
  have hAf : Continuous fun x => A.mulVec (gradient f x) := continuous_const.matrix_mulVec hf
  obtain ⟨M1, hM10, hM1⟩ := exists_bound_on_ball (continuous_euclideanNorm'.comp hf) ρ
  obtain ⟨M2, hM20, hM2⟩ := exists_bound_on_ball (continuous_euclideanNorm'.comp hAf) ρ
  have hF : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict (ball 0 ρ)) := by
    intro i
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) ρ)) :=
      isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 ρ)
    have hm : AEStronglyMeasurable (fun x => F x i) (volume.restrict (ball 0 ρ)) := by
      refine (AEMeasurable.aestronglyMeasurable ?_).restrict
      have e : (fun x => F x i) = fun x => gradient f x i -
          ∑ j, (b x)⁻¹ i j * (A.mulVec (gradient f x)) j := by
        funext x; simp only [hFdef, Pi.sub_apply, Matrix.mulVec, dotProduct]
      rw [e]
      exact ((continuous_apply i).comp hf).measurable.aemeasurable.sub
        (Finset.aemeasurable_fun_sum _ fun j _ => (aemeasurable_coefficient_inv_entry b i j).mul
          ((continuous_apply j).comp hAf).measurable.aemeasurable)
    refine MemLp.of_bound hm (M1 + M2) ((ae_restrict_iff' (measurableSet_ball' 0 ρ)).2
      (Eventually.of_forall fun x hx => ?_))
    rw [Real.norm_eq_abs]
    have h1 : |F x i| ≤ euclideanNorm (F x) := abs_coord_le_euclideanNorm _ i
    have h2 : euclideanNorm (F x) ≤ euclideanNorm (gradient f x) +
        euclideanNorm ((b x)⁻¹.mulVec (A.mulVec (gradient f x))) := by
      have h := euclideanNorm_add_le (gradient f x) (-(b x)⁻¹.mulVec (A.mulVec (gradient f x)))
      rw [← sub_eq_add_neg] at h
      refine h.trans (le_of_eq ?_)
      congr 1
      rw [show -(b x)⁻¹.mulVec (A.mulVec (gradient f x)) =
        (-1 : ℝ) • (b x)⁻¹.mulVec (A.mulVec (gradient f x)) by simp, euclideanNorm_smul_abs]
      simp
    have h3 : euclideanNorm ((b x)⁻¹.mulVec (A.mulVec (gradient f x))) ≤
        euclideanNorm (A.mulVec (gradient f x)) :=
      Real.sqrt_le_sqrt (euclideanSq_coefficient_inv_mulVec_le b x _)
    have h4 : euclideanNorm (gradient f x) ≤ M1 := (le_abs_self _).trans (hM1 x hx)
    have h5 : euclideanNorm (A.mulVec (gradient f x)) ≤ M2 := (le_abs_self _).trans (hM2 x hx)
    linarith
  obtain ⟨w, gw, hw, hdiv⟩ := exists_ballDirichlet_field hΛ hd hρ b hF
  refine ⟨w, gw, hw, ?_⟩
  convert hdiv using 2 with x
  simp only [hFdef]
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_sub, coefficient_mulVec_inv_mulVec]
  abel

/-- **(3.52) with a right-hand side at one scale**, for one coefficient field, from the estimate
of Theorem 2.18 with smooth right-hand side on `B_{1/2}`: for `r ≥ 1/2` and a polynomial `p` of
degree at most `k` there is `u ∈ A[p](B_r)` (the solution of the Dirichlet problem in `B_r` with the
values
of `p`) with `‖u - p‖²_{L̲²(B_r)} ≤ C₂ (C_d ‖p‖_{L̲²(B_r)})² ((2r)^{-β(d-s')} + X (2r)^{-s'})`. -/
theorem sourceApprox_at_scale (hΛ : 1 ≤ Λ) (hd0 : 0 < d) (a : CoefficientField d Λ) (A : Mat d)
    {C₂ β s' X Cd : ℝ} {k : ℕ}
    (hder : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k → ∀ x : Vec d,
      euclideanNorm x ≤ 1 → ∀ i j l : Fin d,
      |coordinateDerivative i (fun y => MvPolynomial.eval y Q) x| ≤
          Cd * scalarRms volume (ball 0 (1 / 2)) (fun x => MvPolynomial.eval x Q) ∧
      |coordinateDerivative j (coordinateDerivative i (fun y => MvPolynomial.eval y Q)) x| ≤
          Cd * scalarRms volume (ball 0 (1 / 2)) (fun x => MvPolynomial.eval x Q) ∧
      |coordinateDerivative l (coordinateDerivative j
          (coordinateDerivative i (fun y => MvPolynomial.eval y Q))) x| ≤
          Cd * scalarRms volume (ball 0 (1 / 2)) (fun x => MvPolynomial.eval x Q))
    (h218 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (u : Vec d → ℝ) (M : ℝ), ContDiff ℝ (⊤ : ℕ∞) u →
      (∀ x ∈ ball (0 : Vec d) (1 / 2), ∀ i, |coordinateDerivative i u x| ≤ M) →
      (∀ x ∈ ball (0 : Vec d) (1 / 2), ∀ i j,
        |coordinateDerivative j (coordinateDerivative i u) x| ≤ M) →
      (∀ x ∈ ball (0 : Vec d) (1 / 2), ∀ i j k, |coordinateDerivative k
        (coordinateDerivative j (coordinateDerivative i u)) x| ≤ M) →
      ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d),
      H01 (ball 0 (1 / 2)) (fun x => uε x - u x) (fun x => gε x - gradient u x) →
      HasWeakDivergence (ball 0 (1 / 2)) (fun x => (a (ε⁻¹ • x)).mulVec (gε x) -
        A.mulVec (gradient u x)) (fun _ => 0) →
      scalarRms volume (ball 0 (1 / 2)) (fun x => uε x - u x) ^ 2 ≤
        C₂ * M ^ 2 * (ε ^ (β * ((d : ℝ) - s')) + X * ε ^ s'))
    {r : ℝ} (hr : 1 / 2 ≤ r) {Q : MvPolynomial (Fin d) ℝ} (hQ : Q.totalDegree ≤ k) :
    ∃ u, IsSourceSolutionBall a A (fun x => MvPolynomial.eval x Q) r u ∧
      scalarRms volume (ball 0 r) (fun x => u x - MvPolynomial.eval x Q) ^ 2 ≤
        C₂ * (Cd * scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q)) ^ 2 *
          ((2 * r)⁻¹ ^ (β * ((d : ℝ) - s')) + X * (2 * r)⁻¹ ^ s') := by
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  set R : ℝ := 2 * r with hRdef
  have hR : 0 < R := by rw [hRdef]; linarith
  have hR1 : 1 ≤ R := by rw [hRdef]; linarith
  set U₀ : Set (Vec d) := ball 0 (1 / 2) with hU₀
  set p : Vec d → ℝ := fun x => MvPolynomial.eval x Q with hp
  have hRU : R • U₀ = ball 0 r := by
    rw [hU₀, smul_ball_zero hR, hRdef]; ring_nf
  have hUm : MeasurableSet U₀ := measurableSet_ball' 0 _
  have hBm : MeasurableSet (ball (0 : Vec d) r) := measurableSet_ball' 0 _
  have hBt : volume (ball (0 : Vec d) r) ≠ ⊤ := volume_ball_ne_top' 0 _
  have hmapB : ∀ y ∈ ball (0 : Vec d) r, R⁻¹ • y ∈ U₀ := fun y hy => by
    rw [← hRU] at hy
    obtain ⟨x, hx, rfl⟩ := Set.mem_smul_set.1 hy
    rwa [inv_smul_smul₀ hR.ne']
  -- the dilated polynomial
  obtain ⟨QR, hQR, hQRe⟩ := exists_rescaled_polynomial hQ R
  set f : Vec d → ℝ := fun x => MvPolynomial.eval x QR with hf
  have hfe : f = fun x => p (R • x) := funext hQRe
  have hfc : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_eval_mvPolynomial QR
  have hgradf : ∀ i, (fun x => gradient f x i) = fun x => MvPolynomial.eval x
      (MvPolynomial.pderiv i QR) := fun i => coordinateDerivative_eval_mvPolynomial QR i
  have hgf : Continuous (gradient f) := continuous_pi fun i => by
    rw [hgradf i]; exact MvPolynomial.continuous_eval _
  have hpd : Differentiable ℝ p := differentiable_eval_mvPolynomial Q
  -- the bound `M` of the derivatives of `f` on `B_{1/2}`
  set M : ℝ := Cd * scalarRms volume U₀ f with hM
  have hMeq : scalarRms volume U₀ f = scalarRms volume (ball 0 r) p := by
    rw [← hRU, ← TwoScale.scalarRms_comp_smul hR, hfe]
  have hx1 : ∀ x ∈ U₀, euclideanNorm x ≤ 1 := fun x hx =>
    (mem_ball_zero_iff'.1 hx).le.trans (by norm_num)
  -- the Dirichlet problem on `B_{1/2}` for `x ↦ a (R x)`
  obtain ⟨w, gw, hw, hdivw⟩ := exists_ballDirichlet_source hΛ hd0 (by norm_num : (0 : ℝ) < 1 / 2)
    (rescaledCoefficientField a (inv_ne_zero hR.ne')) A hgf
  set uε : Vec d → ℝ := fun x => w x + f x with huε
  set gε : Vec d → Vec d := fun x => gw x + gradient f x with hgε
  have hH : H01 U₀ (fun x => uε x - f x) (fun x => gε x - gradient f x) :=
    hw.congr (fun x => (add_sub_cancel_right _ _).symm) (fun x => (add_sub_cancel_right _ _).symm)
  have hdiv' : HasWeakDivergence U₀ (fun x => (a (R⁻¹⁻¹ • x)).mulVec (gε x) -
      A.mulVec (gradient f x)) (fun _ => 0) := by
    simpa only [rescaledCoefficientField_apply] using hdivw
  have hb := h218 R⁻¹ (inv_pos.2 hR) (inv_le_one_of_one_le₀ hR1) f M hfc
    (fun x hx i => (hder QR hQR x (hx1 x hx) i i i).1)
    (fun x hx i j => (hder QR hQR x (hx1 x hx) i j j).2.1)
    (fun x hx i j l => (hder QR hQR x (hx1 x hx) i j l).2.2) uε gε hH hdiv'
  -- the functions on `B_{1/2}`
  have huε2 : MemLp uε 2 (volume.restrict U₀) := hw.1.add (memLp_eval_ball QR _)
  have hgf2 : ∀ i, MemLp (fun x => gradient f x i) 2 (volume.restrict U₀) := fun i => by
    rw [hgradf i]; exact memLp_eval_ball _ _
  have hgε2 : ∀ i, MemLp (fun x => gε x i) 2 (volume.restrict U₀) := fun i =>
    (MemLp.eval hw.2.1 i).add (hgf2 i)
  have hgrad : HasWeakGradient U₀ uε gε :=
    hasWeakGradient_add hw.2.2.1 (hasWeakGradient_gradient_of_contDiff' hfc U₀)
  have hdiv0 : HasWeakDivergence U₀ (fun x => ((fun _ => (0 : Mat d)) x).mulVec (gε x))
      (fun _ => 0) := by
    simpa only [Matrix.zero_mulVec] using hasWeakDivergence_zero U₀
  obtain ⟨hu2, hG2, hG, -⟩ := rescale_h1_div hUm hBm hBt (inv_pos.2 hR) hmapB
    (fun _ => (0 : Mat d)) huε2 hgε2 hgrad hdiv0 (fun i => by
      simp only [Matrix.zero_mulVec, Pi.zero_apply]; exact locallyIntegrableOn_zero)
  -- the equation for the back-rescaled solution
  have hgradp : ∀ y, gradient f (R⁻¹ • y) = R • gradient p y := fun y => by
    funext i
    change coordinateDerivative i f (R⁻¹ • y) = R * coordinateDerivative i p y
    rw [hfe, coordinateDerivative_comp_smul hpd R i, smul_inv_smul₀ hR.ne']
  have hGR : ∀ i, MemLp (fun y => gε (R⁻¹ • y) i) 2 (volume.restrict (ball (0 : Vec d) r)) :=
    fun i => by
      have h := (hG2 i).const_mul R
      refine MemLp.ae_eq (Eventually.of_forall fun y => ?_) h
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  have hloc : ∀ i, LocallyIntegrableOn (fun y =>
      ((fun x => (rescaledCoefficientField a (inv_ne_zero hR.ne') x).mulVec (gw x + gradient f x) -
        A.mulVec (gradient f x)) (R⁻¹ • y + 0)) i) (ball (0 : Vec d) r) volume := fun i => by
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r)) :=
      isFiniteMeasure_restrict.mpr hBt
    have e : (fun y => ((fun x => (rescaledCoefficientField a (inv_ne_zero hR.ne') x).mulVec
        (gw x + gradient f x) - A.mulVec (gradient f x)) (R⁻¹ • y + 0)) i) =
        fun y => (a y).mulVec (gε (R⁻¹ • y)) i - (A.mulVec (gradient f (R⁻¹ • y))) i := by
      funext y
      simp only [add_zero, rescaledCoefficientField_apply, inv_inv, smul_inv_smul₀ hR.ne',
        Pi.sub_apply, hgε]
    rw [e]
    refine IntegrableOn.locallyIntegrableOn (Integrable.sub ?_ ?_)
    · exact (memLp_coefficient_mulVec_apply_of_coord hΛ0 a hGR i).integrable one_le_two
    · have hc : Continuous fun y => (A.mulVec (gradient f (R⁻¹ • y))) i :=
        (continuous_apply i).comp
          (continuous_const.matrix_mulVec (hgf.comp (continuous_const_smul R⁻¹)))
      obtain ⟨Mb, -, hMb⟩ := exists_bound_on_ball hc r
      refine (MemLp.of_bound hc.aestronglyMeasurable Mb ((ae_restrict_iff' hBm).2
        (Eventually.of_forall fun y hy => ?_))).integrable one_le_two
      rw [Real.norm_eq_abs]
      exact hMb y hy
  have hd := TwoScale.hasWeakDivergence_comp_smul_add (inv_pos.2 hR) 0
    (fun y hy => by rw [add_zero]; exact hmapB y hy) hdivw hloc
  have hd' := hasWeakDivergence_const_smul hd R⁻¹
  refine ⟨fun y => uε (R⁻¹ • y), ⟨hu2, fun y => R⁻¹ • gε (R⁻¹ • y), hG2, hG, ?_⟩, ?_⟩
  · convert hd' using 2 with y
    · simp only [add_zero, rescaledCoefficientField_apply, inv_inv, smul_inv_smul₀ hR.ne', hgradp,
        Matrix.mulVec_smul, smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul, hgε,
        Matrix.mulVec_add, smul_add]
    · simp
  · have hrms : scalarRms volume (ball 0 r) (fun y => uε (R⁻¹ • y) - p y) =
        scalarRms volume U₀ (fun x => uε x - f x) := by
      rw [← hRU, ← TwoScale.scalarRms_comp_smul hR, hfe]
      simp only [inv_smul_smul₀ hR.ne']
    rw [hrms]
    refine hb.trans (le_of_eq ?_)
    rw [hM, hMeq]

/-- **(3.52) with the right-hand side of Lemma 3.9**, for `d ≥ 2`, `Λ > 1` and `s ∈ (0, d)`: above a
random scale `X ≤ O_s(C)`, for almost every coefficient field, every `k`, every `r ≥ X` and every
polynomial `p` of degree at most `k`, there is `u ∈ A[p](B_r)` (the solution of the Dirichlet
problem in `B_r` with the values of `p`) with `‖u - p‖_{L̲²(B_r)} ≤ C_k r^{-γ} ‖p‖_{L̲²(B_r)}`. -/
theorem equation_3_52_source (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ (C : ℕ → ℝ) (CX : ℝ), 0 < CX ∧ (∀ k, 0 ≤ C k) ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
        ∀ (k : ℕ) (r : ℝ), X a ≤ r → ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k →
          ∃ u, IsSourceSolutionBall a (homogenizedMatrix P) (fun x => MvPolynomial.eval x Q) r u ∧
            scalarRms volume (ball 0 r) (fun x => u x - MvPolynomial.eval x Q) ≤
              C k * r ^ (-γ) * scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q) := by
  have hd0 : 0 < d := by omega
  have hds : 0 < (d : ℝ) - s := by linarith
  -- the domain `B_{1/2} ⊆ □_0`
  have hUc0 : ball (0 : Vec d) (1 / 2) ⊆ triadicCube d 0 := fun x hx => by
    have h := mem_ball_zero_iff'.1 hx
    refine Set.mem_pi.2 fun i _ => ?_
    have hi := (abs_coord_le_euclideanNorm x i).trans_lt h
    rw [abs_lt] at hi
    simp only [pow_zero, Set.mem_Ioo]
    constructor <;> linarith [hi.1, hi.2]
  obtain ⟨β, hβ, h2⟩ := theorem_2_18_smooth_source hd hΛ
    (isLipschitzDomain_ball (0 : Vec d) (by norm_num : (0 : ℝ) < 1 / 2)) hUc0
  obtain ⟨C₁, hC₁, h1⟩ := h2 ((s + d) / 2) (by linarith) (by linarith)
  choose Cd hCd0 hCd using fun k : ℕ =>
    exists_polynomial_derivatives_le (d := d) k (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨CX, hCX⟩ : ∃ CX : ℝ,
      CX = (2 : ℝ) ^ s⁻¹ * max (C₁ ^ (1 / s)) (1 / Real.log 2 ^ s⁻¹) := ⟨_, rfl⟩
  have hCX0 : 0 ≤ CX := by rw [hCX]; positivity
  set γ : ℝ := min β 1 * ((d : ℝ) - s) / 4 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; have := lt_min hβ one_pos; positivity
  refine ⟨γ, hγ0, fun k => Real.sqrt (2 * C₁) * Cd k, CX + 1, by linarith,
    fun k => mul_nonneg (Real.sqrt_nonneg _) (hCd0 k), fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨X₁, hX₁, hX₁0, hae⟩ := h1 P hP
  refine ⟨fun a => max (X₁ a ^ (1 / s)) 1, ?_, fun a => le_max_right _ _, ?_⟩
  · have h1' := hX₁.rpow hX₁0 (one_div_pos.2 hs)
    rw [one_div_one_div] at h1'
    have h2' := osBound_of_le_const (P := P) (X := fun _ => (1 : ℝ)) measurable_const hs one_pos
      (Eventually.of_forall fun _ => le_rfl)
    refine (osBound_max h1' h2').mono_scale ?_
    rw [← hCX]
    linarith
  filter_upwards [hae] with a ha
  intro k r hXr Q hQ
  have hr1 : 1 ≤ r := (le_max_right _ _).trans hXr
  have hr0 : 0 < r := by linarith
  -- Theorem 2.18 with smooth right-hand side, in real form
  have h218 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (u : Vec d → ℝ) (M : ℝ), ContDiff ℝ (⊤ : ℕ∞) u →
      (∀ x ∈ ball (0 : Vec d) (1 / 2), ∀ i, |coordinateDerivative i u x| ≤ M) →
      (∀ x ∈ ball (0 : Vec d) (1 / 2), ∀ i j,
        |coordinateDerivative j (coordinateDerivative i u) x| ≤ M) →
      (∀ x ∈ ball (0 : Vec d) (1 / 2), ∀ i j k, |coordinateDerivative k
        (coordinateDerivative j (coordinateDerivative i u)) x| ≤ M) →
      ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d),
      H01 (ball 0 (1 / 2)) (fun x => uε x - u x) (fun x => gε x - gradient u x) →
      HasWeakDivergence (ball 0 (1 / 2)) (fun x => (a (ε⁻¹ • x)).mulVec (gε x) -
        (homogenizedMatrix P).mulVec (gradient u x)) (fun _ => 0) →
      scalarRms volume (ball 0 (1 / 2)) (fun x => uε x - u x) ^ 2 ≤
        C₁ * M ^ 2 * (ε ^ (β * ((d : ℝ) - (s + d) / 2)) + X₁ a * ε ^ ((s + d) / 2)) := by
    intro ε hε hε1 u M hu hM1 hM2 hM3 uε gε hH hdiv
    have hb := (le_self_add.trans le_self_add).trans (ha ε hε hε1 u M hu hM1 hM2 hM3 uε gε hH hdiv)
    have h0 : 0 ≤ C₁ * M ^ 2 * (ε ^ (β * ((d : ℝ) - (s + d) / 2)) + X₁ a * ε ^ ((s + d) / 2)) :=
      mul_nonneg (mul_nonneg hC₁.le (sq_nonneg _)) (add_nonneg (Real.rpow_nonneg hε.le _)
        (mul_nonneg (hX₁0 a) (Real.rpow_nonneg hε.le _)))
    rwa [← ENNReal.ofReal_pow (scalarRms_nonneg _ _), ENNReal.ofReal_le_ofReal_iff h0] at hb
  obtain ⟨u, hu, hb⟩ := sourceApprox_at_scale hΛ.le hd0 a (homogenizedMatrix P) (hCd k) h218
    (by linarith : (1 : ℝ) / 2 ≤ r) hQ
  refine ⟨u, hu, ?_⟩
  -- the rate
  set R : ℝ := 2 * r with hRdef
  have hR1 : 1 ≤ R := by rw [hRdef]; linarith
  have hR0 : 0 < R := by linarith
  set q := scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q)
  have hq0 : 0 ≤ q := scalarRms_nonneg _ _
  have hXR : X₁ a ≤ R ^ s := by
    have h := (le_max_left _ _).trans (hXr.trans (by rw [hRdef]; linarith : r ≤ R))
    have e : X₁ a = (X₁ a ^ (1 / s)) ^ s := by
      rw [← Real.rpow_mul (hX₁0 a), one_div_mul_cancel hs.ne', Real.rpow_one]
    rw [e]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (hX₁0 a) _) h hs.le
  have hb1 : R⁻¹ ^ (β * ((d : ℝ) - (s + d) / 2)) ≤ R ^ (-(2 * γ)) := by
    refine inv_rpow_le_rpow_neg hR1 ?_
    have : min β 1 * ((d : ℝ) - s) ≤ β * ((d : ℝ) - s) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hds.le
    rw [hγ]; linarith
  have hb2 : X₁ a * R⁻¹ ^ ((s + d) / 2) ≤ R ^ (-(2 * γ)) := by
    calc X₁ a * R⁻¹ ^ ((s + d) / 2) ≤ R ^ s * R ^ (-((s + d) / 2)) :=
          mul_le_mul hXR (inv_rpow_le_rpow_neg hR1 le_rfl)
            (Real.rpow_nonneg (inv_nonneg.2 hR0.le) _) (Real.rpow_nonneg hR0.le _)
      _ = R ^ (-(((d : ℝ) - s) / 2)) := by
          rw [← Real.rpow_add hR0]; congr 1; ring
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le hR1 ?_
          have : min β 1 * ((d : ℝ) - s) ≤ 1 * ((d : ℝ) - s) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hds.le
          rw [hγ]; linarith
  have hRr : R ^ (-(2 * γ)) ≤ r ^ (-(2 * γ)) :=
    Real.rpow_le_rpow_of_nonpos hr0 (by rw [hRdef]; linarith) (by linarith)
  have hrγ : (r ^ (-γ)) ^ 2 = r ^ (-(2 * γ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; congr 1; push_cast; ring
  have hsq : scalarRms volume (ball 0 r) (fun x => u x - MvPolynomial.eval x Q) ^ 2 ≤
      (Real.sqrt (2 * C₁) * Cd k * r ^ (-γ) * q) ^ 2 := by
    refine hb.trans ?_
    have e : (Real.sqrt (2 * C₁) * Cd k * r ^ (-γ) * q) ^ 2 =
        C₁ * (Cd k * q) ^ 2 * (2 * (r ^ (-γ)) ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [e, hrγ]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₁.le (sq_nonneg _))
  have h0 : 0 ≤ Real.sqrt (2 * C₁) * Cd k * r ^ (-γ) * q :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hCd0 k))
      (Real.rpow_nonneg hr0.le _)) hq0
  have hle := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (scalarRms_nonneg _ _), Real.sqrt_sq h0] at hle
  exact hle

end QSH
