import QuantitativeStochasticHomogenization.Ch03.Sec03.HomogeneousParts
import QuantitativeStochasticHomogenization.Ch03.Sec03.SolutionLimit

/-!
# Derivatives of polynomials

Calculus of polynomial functions on `ℝ^d`, used for the right-hand side `-∇·(ā∇p)` of Lemma 3.9
(AKM.txt 6736-6744): a polynomial function is smooth with derivatives given by the formal partial
derivatives (`coordinateDerivative_eval_mvPolynomial`), and on the unit ball its first three
derivatives are bounded by its `L̲²(B_r)` norm, for polynomials of degree at most `k`
(`exists_polynomial_derivatives_le`), by the equivalence of norms in finite dimension.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The derivative of a polynomial function is given by its formal partial derivatives. -/
theorem hasFDerivAt_eval_mvPolynomial (Q : MvPolynomial (Fin d) ℝ) (x : Vec d) :
    HasFDerivAt (fun y => MvPolynomial.eval y Q)
      (∑ i, MvPolynomial.eval x (MvPolynomial.pderiv i Q) •
        (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)) x := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_smul,
      Finset.sum_const_zero]
    exact hasFDerivAt_const a x
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p j hp =>
    have hX : HasFDerivAt (fun y : Vec d => y j) (ContinuousLinearMap.proj j : Vec d →L[ℝ] ℝ) x :=
      hasFDerivAt_apply j x
    have h := hp.mul hX
    simp only [map_mul, MvPolynomial.eval_X]
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    classical
    have e : ∀ i, MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.X j :
        MvPolynomial (Fin d) ℝ)) = if j = i then 1 else 0 := fun i => by
      rw [MvPolynomial.pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    simp only [_root_.add_apply, _root_.smul_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, MvPolynomial.pderiv_mul, map_add, map_mul,
      MvPolynomial.eval_X, e, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, add_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

theorem differentiable_eval_mvPolynomial (Q : MvPolynomial (Fin d) ℝ) :
    Differentiable ℝ fun y : Vec d => MvPolynomial.eval y Q := fun x =>
  (hasFDerivAt_eval_mvPolynomial Q x).differentiableAt

theorem coordinateDerivative_eval_mvPolynomial (Q : MvPolynomial (Fin d) ℝ) (i : Fin d) :
    coordinateDerivative i (fun y => MvPolynomial.eval y Q) =
      fun x => MvPolynomial.eval x (MvPolynomial.pderiv i Q) := by
  funext x
  classical
  rw [coordinateDerivative, (hasFDerivAt_eval_mvPolynomial Q x).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, unitVector, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem contDiff_eval_mvPolynomial (Q : MvPolynomial (Fin d) ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun y : Vec d => MvPolynomial.eval y Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p j hp =>
    simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (contDiff_apply ℝ ℝ j)

/-- Formal partial derivatives do not raise the total degree. -/
theorem totalDegree_pderiv_le (Q : MvPolynomial (Fin d) ℝ) (i : Fin d) :
    (MvPolynomial.pderiv i Q).totalDegree ≤ Q.totalDegree := by
  refine Finset.sup_le fun s hs => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
  have hs' : s + Finsupp.single i 1 ∈ Q.support :=
    MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hs)
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs')
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_right _ _

/-- A polynomial function vanishing almost everywhere on a ball centered at `0` is zero. -/
theorem eq_zero_of_scalarRms_eq_zero {k : ℕ} {Q : MvPolynomial (Fin d) ℝ} (hQ : Q.totalDegree ≤ k)
    {r : ℝ} (hr : 0 < r) (h0 : scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q) = 0) :
    Q = 0 := by
  obtain ⟨C, hC0, hC⟩ := scalarRms_homogeneousComponents_zero (d := d) k
  have hsum := (hC Q hQ r hr).2
  rw [h0, mul_zero] at hsum
  have hcomp : ∀ m ∈ Finset.range (k + 1), scalarRms volume (ball 0 r)
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) = 0 := fun m hm =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => scalarRms_nonneg _ _)).1
      (le_antisymm hsum (Finset.sum_nonneg fun m _ => scalarRms_nonneg _ _)) m hm
  have hV : 0 < volume.real (ball (0 : Vec d) r) := volume_real_ball_pos 0 hr
  -- each homogeneous component vanishes on the ball, hence everywhere
  have hzero : ∀ m ∈ Finset.range (k + 1), MvPolynomial.homogeneousComponent m Q = 0 := by
    intro m hm
    set Qm := MvPolynomial.homogeneousComponent m Q
    have he : eLpNorm (fun x => MvPolynomial.eval x Qm) 2 (volume.restrict (ball (0 : Vec d) r))
        = 0 := by
      rw [eLpNorm_eq_ofReal_sqrt_mul_scalarRms hV (memLp_eval_ball Qm r), hcomp m hm, mul_zero,
        ENNReal.ofReal_zero]
    have hae := (eLpNorm_eq_zero_iff two_ne_zero).1 he
    have hon : EqOn (fun x => MvPolynomial.eval x Qm) 0 (ball (0 : Vec d) r) :=
      Measure.eqOn_open_of_ae_eq hae (isOpen_ball 0 r)
        (MvPolynomial.continuous_eval Qm).continuousOn continuousOn_const
    have hhom : Qm.IsHomogeneous m := MvPolynomial.homogeneousComponent_isHomogeneous m Q
    refine MvPolynomial.funext fun v => ?_
    rw [map_zero]
    -- scale `v` into the ball
    obtain ⟨t, ht0, htv⟩ : ∃ t : ℝ, 0 < t ∧ t • v ∈ ball (0 : Vec d) r := by
      refine ⟨r / (2 * (euclideanNorm v + 1)), by
        have := Real.sqrt_nonneg (euclideanSq v); unfold euclideanNorm; positivity, ?_⟩
      show euclideanNorm ((r / (2 * (euclideanNorm v + 1))) • v - 0) < r
      have hn := Real.sqrt_nonneg (euclideanSq v)
      have hn' : 0 ≤ euclideanNorm v := hn
      rw [sub_zero, euclideanNorm_smul_abs, abs_of_pos (by positivity)]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    have h1 := hon htv
    simp only [Pi.zero_apply] at h1
    have h2 : MvPolynomial.eval (t • v) Qm = t ^ m * MvPolynomial.eval v Qm :=
      PDE.eval_smul_of_isHomogeneous hhom t v
    rw [h2] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ ht0.ne')
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent Q]
  refine Finset.sum_eq_zero fun m hm => ?_
  by_cases hmk : m ≤ k
  · exact hzero m (Finset.mem_range.2 (Nat.lt_succ_of_le hmk))
  · exact MvPolynomial.homogeneousComponent_eq_zero m Q (by
      have := Finset.mem_range.1 hm; omega)

/-- **Norm equivalence for polynomials of degree at most `k`**: every linear functional is bounded
by the normalized `L²(B_r)` norm. -/
theorem exists_abs_le_scalarRms_of_linear (k : ℕ) {r : ℝ} (hr : 0 < r)
    (ℓ : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k →
      |ℓ Q| ≤ C * scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q) := by
  set V := MvPolynomial.restrictTotalDegree (Fin d) ℝ k
  set μ := volume.restrict (ball (0 : Vec d) r)
  have hV : 0 < volume.real (ball (0 : Vec d) r) := volume_real_ball_pos 0 hr
  let T : V →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun Q => (memLp_eval_ball (Q : MvPolynomial (Fin d) ℝ) r).toLp _
      map_add' := fun Q R => by
        refine Lp.ext ?_
        filter_upwards [(memLp_eval_ball ((Q + R : V) : MvPolynomial (Fin d) ℝ) r).coeFn_toLp,
          Lp.coeFn_add ((memLp_eval_ball (Q : MvPolynomial (Fin d) ℝ) r).toLp _)
            ((memLp_eval_ball (R : MvPolynomial (Fin d) ℝ) r).toLp _),
          (memLp_eval_ball (Q : MvPolynomial (Fin d) ℝ) r).coeFn_toLp,
          (memLp_eval_ball (R : MvPolynomial (Fin d) ℝ) r).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, Submodule.coe_add, map_add]
      map_smul' := fun c Q => by
        refine Lp.ext ?_
        filter_upwards [(memLp_eval_ball ((c • Q : V) : MvPolynomial (Fin d) ℝ) r).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_eval_ball (Q : MvPolynomial (Fin d) ℝ) r).toLp _),
          (memLp_eval_ball (Q : MvPolynomial (Fin d) ℝ) r).coeFn_toLp] with x h1 h2 h3
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, Submodule.coe_smul, MvPolynomial.smul_eval,
          smul_eq_mul, mul_comm] }
  have hnorm : ∀ Q : V, ‖T Q‖ = Real.sqrt (volume.real (ball (0 : Vec d) r)) *
      scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x (Q : MvPolynomial (Fin d) ℝ)) :=
    fun Q => by
      change ‖(memLp_eval_ball (Q : MvPolynomial (Fin d) ℝ) r).toLp _‖ = _
      rw [Lp.norm_toLp, eLpNorm_eq_ofReal_sqrt_mul_scalarRms hV (memLp_eval_ball _ r),
        ENNReal.toReal_ofReal (mul_nonneg (Real.sqrt_nonneg _) (scalarRms_nonneg _ _))]
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Q hQ
    have h0 := hnorm Q
    rw [hQ, norm_zero] at h0
    have hs : scalarRms volume (ball 0 r)
        (fun x => MvPolynomial.eval x (Q : MvPolynomial (Fin d) ℝ)) = 0 := by
      have hsq := Real.sqrt_pos.2 hV
      rcases mul_eq_zero.1 h0.symm with h | h
      · exact absurd h hsq.ne'
      · exact h
    exact Subtype.ext (eq_zero_of_scalarRms_eq_zero
      ((MvPolynomial.mem_restrictTotalDegree _ _ _).1 Q.2) hr hs)
  let e := LinearEquiv.ofInjective T hinj
  let f : LinearMap.range T →ₗ[ℝ] ℝ := (ℓ ∘ₗ V.subtype) ∘ₗ e.symm.toLinearMap
  let fc : LinearMap.range T →L[ℝ] ℝ := ⟨f, LinearMap.continuous_of_finiteDimensional f⟩
  refine ⟨‖fc‖ * Real.sqrt (volume.real (ball (0 : Vec d) r)),
    mul_nonneg (ContinuousLinearMap.opNorm_nonneg fc) (Real.sqrt_nonneg _), fun Q hQ => ?_⟩
  set Qv : V := ⟨Q, (MvPolynomial.mem_restrictTotalDegree _ _ _).2 hQ⟩
  have h1 : fc (e Qv) = ℓ Q := by
    change ℓ (V.subtype (e.symm (e Qv))) = ℓ Q
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have h2 : ‖e Qv‖ = ‖T Qv‖ := rfl
  have h3 := fc.le_opNorm (e Qv)
  rw [h1, h2, hnorm Qv, Real.norm_eq_abs] at h3
  calc |ℓ Q| ≤ ‖fc‖ * (Real.sqrt (volume.real (ball (0 : Vec d) r)) *
        scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q)) := h3
    _ = _ := by ring

/-- The finite set of exponents of total degree at most `k`. -/
theorem exists_finset_exponents (k : ℕ) :
    ∃ S : Finset (Fin d →₀ ℕ), ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k →
      Q.support ⊆ S := by
  classical
  refine ⟨(Fintype.piFinset fun _ : Fin d => Finset.range (k + 1)).image
    Finsupp.equivFunOnFinite.symm, fun Q hQ s hs => ?_⟩
  refine Finset.mem_image.2 ⟨Finsupp.equivFunOnFinite s, Fintype.mem_piFinset.2 fun i => ?_,
    Equiv.symm_apply_apply _ _⟩
  have h1 := (MvPolynomial.le_totalDegree hs).trans hQ
  have h2 : s i ≤ s.sum fun _ e => e := by
    by_cases hi : s i = 0
    · rw [hi]; exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hi)
  simp only [Finsupp.equivFunOnFinite_apply, Finset.mem_range]
  omega

/-- **Values of a degree-nonincreasing operator on polynomials, bounded by the `L̲²(B_r)` norm**,
on the unit ball. -/
theorem exists_eval_le_scalarRms (k : ℕ) {r : ℝ} (hr : 0 < r)
    (D : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ)
    (hD : ∀ Q, (D Q).totalDegree ≤ Q.totalDegree) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k → ∀ x : Vec d,
      euclideanNorm x ≤ 1 →
      |MvPolynomial.eval x (D Q)| ≤
        C * scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q) := by
  obtain ⟨S, hS⟩ := exists_finset_exponents (d := d) k
  choose C hC0 hC using fun s : Fin d →₀ ℕ =>
    exists_abs_le_scalarRms_of_linear (d := d) k hr (MvPolynomial.lcoeff ℝ s ∘ₗ D)
  refine ⟨∑ s ∈ S, C s, Finset.sum_nonneg fun s _ => hC0 s, fun Q hQ x hx => ?_⟩
  have hDQ : (D Q).totalDegree ≤ k := (hD Q).trans hQ
  have h1 := abs_eval_mvPolynomial_le hDQ le_rfl (x := x) (by simpa using hx)
  rw [one_pow, mul_one] at h1
  refine h1.trans ?_
  rw [Finset.sum_mul]
  calc ∑ s ∈ (D Q).support, |(D Q).coeff s| ≤ ∑ s ∈ S, |(D Q).coeff s| :=
        Finset.sum_le_sum_of_subset_of_nonneg (hS _ hDQ) fun _ _ _ => abs_nonneg _
    _ ≤ ∑ s ∈ S, C s * scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q) :=
        Finset.sum_le_sum fun s _ => hC s Q hQ

/-- The polynomial `x ↦ Q(t x)`. -/
theorem exists_rescaled_polynomial {k : ℕ} {Q : MvPolynomial (Fin d) ℝ} (hQ : Q.totalDegree ≤ k)
    (t : ℝ) : ∃ Qt : MvPolynomial (Fin d) ℝ, Qt.totalDegree ≤ k ∧
      ∀ x, MvPolynomial.eval x Qt = MvPolynomial.eval (t • x) Q := by
  refine ⟨∑ m ∈ Finset.range (k + 1),
    MvPolynomial.C (t ^ m) * MvPolynomial.homogeneousComponent m Q, ?_, fun x => ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    have hm' := Finset.mem_range.1 hm
    by_cases h0 : MvPolynomial.homogeneousComponent m Q = 0
    · rw [h0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
    · rw [(MvPolynomial.homogeneousComponent_isHomogeneous m Q).totalDegree h0]; omega
  · rw [eval_smul_eq_sum hQ, map_sum]
    simp only [map_mul, MvPolynomial.eval_C]

/-- **The first three derivatives of a polynomial of degree at most `k` on the unit ball**, bounded
by its `L̲²(B_r)` norm. -/
theorem exists_polynomial_derivatives_le (k : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k → ∀ x : Vec d,
      euclideanNorm x ≤ 1 → ∀ i j l : Fin d,
      |coordinateDerivative i (fun y => MvPolynomial.eval y Q) x| ≤
          C * scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q) ∧
      |coordinateDerivative j (coordinateDerivative i (fun y => MvPolynomial.eval y Q)) x| ≤
          C * scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q) ∧
      |coordinateDerivative l (coordinateDerivative j
          (coordinateDerivative i (fun y => MvPolynomial.eval y Q))) x| ≤
          C * scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q) := by
  let P : Fin d → MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ := fun i =>
    (MvPolynomial.pderiv i).toLinearMap
  have hP : ∀ i Q, (P i Q).totalDegree ≤ Q.totalDegree := fun i Q => totalDegree_pderiv_le Q i
  choose C1 hC10 hC1 using fun i => exists_eval_le_scalarRms (d := d) k hr (P i) (hP i)
  choose C2 hC20 hC2 using fun i j => exists_eval_le_scalarRms (d := d) k hr (P j ∘ₗ P i)
    (fun Q => (hP j _).trans (hP i Q))
  choose C3 hC30 hC3 using fun i j l => exists_eval_le_scalarRms (d := d) k hr
    (P l ∘ₗ P j ∘ₗ P i) (fun Q => (hP l _).trans ((hP j _).trans (hP i Q)))
  set C := ∑ i, C1 i + ∑ i, ∑ j, C2 i j + ∑ i, ∑ j, ∑ l, C3 i j l with hC
  have h1le : ∀ i, C1 i ≤ C := fun i => by
    have := Finset.single_le_sum (f := C1) (fun i _ => hC10 i) (Finset.mem_univ i)
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hC20 i j
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
        Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hC30 i j l
    linarith
  have h2le : ∀ i j, C2 i j ≤ C := fun i j => by
    have a1 := Finset.single_le_sum (f := fun j => C2 i j) (fun j _ => hC20 i j) (Finset.mem_univ j)
    have a2 := Finset.single_le_sum (f := fun i => ∑ j, C2 i j)
      (fun i _ => Finset.sum_nonneg fun j _ => hC20 i j) (Finset.mem_univ i)
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hC10 i
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
        Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hC30 i j l
    linarith
  have h3le : ∀ i j l, C3 i j l ≤ C := fun i j l => by
    have a1 := Finset.single_le_sum (f := fun l => C3 i j l) (fun l _ => hC30 i j l)
      (Finset.mem_univ l)
    have a2 := Finset.single_le_sum (f := fun j => ∑ l, C3 i j l)
      (fun j _ => Finset.sum_nonneg fun l _ => hC30 i j l) (Finset.mem_univ j)
    have a3 := Finset.single_le_sum (f := fun i => ∑ j, ∑ l, C3 i j l)
      (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => hC30 i j l)
      (Finset.mem_univ i)
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hC10 i
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hC20 i j
    linarith
  have hC0 : 0 ≤ C := add_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => hC10 i)
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC20 i j))
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
      hC30 i j l)
  refine ⟨C, hC0, fun Q hQ x hx i j l => ?_⟩
  have hrms0 := scalarRms_nonneg (d := d) (ball 0 r) (fun x => MvPolynomial.eval x Q)
  simp only [coordinateDerivative_eval_mvPolynomial]
  refine ⟨?_, ?_, ?_⟩
  · exact (hC1 i Q hQ x hx).trans (mul_le_mul_of_nonneg_right (h1le i) hrms0)
  · exact (hC2 i j Q hQ x hx).trans (mul_le_mul_of_nonneg_right (h2le i j) hrms0)
  · exact (hC3 i j l Q hQ x hx).trans (mul_le_mul_of_nonneg_right (h3le i j l) hrms0)

end QSH

