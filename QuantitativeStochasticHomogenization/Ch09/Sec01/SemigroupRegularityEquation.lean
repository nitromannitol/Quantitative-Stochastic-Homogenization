import QuantitativeStochasticHomogenization.Ch09.Sec01.SemigroupRegularityParH1

/-!
# The solution (9.2) solves (9.1) in `(0, ∞) × ℝ^d`

Library FILL for `semigroupSolution_regular_statement` (batch b16, AKM.txt 21516–21526), piece P5b.
On a cylinder `B_R × [t₀, t₁]`, `t₀ > 0`, with `s = t₀/2`:

* `u(t, x) = ∫ u(s, z) P(t − s, z, x) dz` (the semigroup identity and (E.3));
* `Du(t, ·) = ∫ u(s, z) ∇_yP(t − s, z, ·) dz` almost everywhere, both being weak gradients of
  `u(t, ·)` (`hasWeakGradient_green_superposition`, uniqueness of weak gradients);
* each column `(t, x) ↦ P(t − s, z, x)` solves the equation on the cylinder ((E.2), translated in
  time by `s`, `isParabolicSolution_parH1TimeShiftOn`);
* Fubini over `z` against each test function (`isParabolicSolution_semigroupParH1`), with the
  integrability from the mass (E.4) and from (E.8) (`lintegral_cylinder_sq_gradY_lt_top`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace SemigroupRegularity

variable {d : ℕ}

/-- **Uniqueness of weak gradients in `ℝ^d`** (as in `SemigroupRegularityIdentity`). -/
private theorem hasWeakGradient_ae_eq_univ' {f : Vec d → ℝ} {g₁ g₂ : Vec d → Vec d}
    (H₁ : HasWeakGradient univ f g₁) (H₂ : HasWeakGradient univ f g₂) :
    g₁ =ᵐ[volume] g₂ := by
  have hcomp : ∀ i : Fin d, ∀ᵐ x ∂(volume : Measure (Vec d)), g₁ x i = g₂ x i := by
    intro i
    have hloc : LocallyIntegrableOn (fun x => g₁ x i - g₂ x i) univ volume :=
      (H₁ i).2.1.sub (H₂ i).2.1
    have h0 := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      fun ψ hψ hψc hψU => by
        have htest : IsSpatialTest univ ψ := ⟨hψ, hψc, hψU⟩
        have e1 := (H₁ i).2.2 ψ htest
        have e2 := (H₂ i).2.2 ψ htest
        have i1 : IntegrableOn (fun x => g₁ x i * ψ x) univ :=
          integrableOn_mul_spatialTest (H₁ i).2.1 htest
        have i2 : IntegrableOn (fun x => g₂ x i * ψ x) univ :=
          integrableOn_mul_spatialTest (H₂ i).2.1 htest
        rw [Measure.restrict_univ] at e1 e2
        rw [integrableOn_univ] at i1 i2
        have hsplit : ∫ x, g₁ x i * ψ x = ∫ x, g₂ x i * ψ x := by linarith
        calc ∫ x, ψ x • (g₁ x i - g₂ x i) = ∫ x, (g₁ x i * ψ x - g₂ x i * ψ x) := by
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              simp only [smul_eq_mul]
              ring
          _ = 0 := by rw [integral_sub i1 i2, hsplit, sub_self]
    filter_upwards [h0] with x hx
    exact sub_eq_zero.1 (hx (mem_univ x))
  filter_upwards [ae_all_iff.2 hcomp] with x hx
  funext i
  exact hx i

private theorem volume_ball_prod_Icc_ne_top' (R t₀ t₁ : ℝ) :
    volume (ball (0 : Vec d) R ×ˢ Icc t₀ t₁) ≠ ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top (volume_ball_ne_top' 0 R) (by rw [Real.volume_Icc]; exact
    ENNReal.ofReal_ne_top)

private theorem dot_smul_left' (c : ℝ) (v w : Vec d) : dot (c • v) w = c * dot v w := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem integrable_dot_mulVec {f : Vec d → Vec d}
    (hf : ∀ j, Integrable (fun z => f z j)) (A : Mat d) (W : Vec d) :
    Integrable (fun z => dot (A.mulVec (f z)) W) := by
  simp only [dot, Matrix.mulVec, dotProduct]
  exact integrable_finsetSum _ fun i _ =>
    (integrable_finsetSum _ fun j _ => (hf j).const_mul _).mul_const _

private theorem integral_dot_mulVec {f : Vec d → Vec d}
    (hf : ∀ j, Integrable (fun z => f z j)) (A : Mat d) (W : Vec d) :
    ∫ z, dot (A.mulVec (f z)) W = dot (A.mulVec (fun j => ∫ z, f z j)) W := by
  simp only [dot, Matrix.mulVec, dotProduct]
  refine (integral_finsetSum Finset.univ fun i _ =>
    (integrable_finsetSum Finset.univ fun j _ => (hf j).const_mul (A i j)).mul_const (W i)).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (integral_mul_const (W i) _).trans ?_
  congr 1
  refine (integral_finsetSum Finset.univ fun j _ => (hf j).const_mul (A i j)).trans ?_
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

private theorem abs_dot_le_of_apply_le {W : Vec d} {C : Fin d → ℝ} (hC : ∀ i, |W i| ≤ C i)
    (w : Vec d) : |dot w W| ≤ euclideanNorm w * ∑ i, C i := by
  unfold dot
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul (abs_apply_le_euclideanNorm'' w i) (hC i) (abs_nonneg _) (Real.sqrt_nonneg _)

private theorem euclideanNorm_coefficient_mulVec_le {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (a : CoefficientField d Λ) (x v : Vec d) :
    euclideanNorm ((a x).mulVec v) ≤ Λ * euclideanNorm v := by
  have h := euclideanSq_coefficient_mulVec_le_sq a x v
  calc euclideanNorm ((a x).mulVec v) = Real.sqrt (euclideanSq ((a x).mulVec v)) := rfl
    _ ≤ Real.sqrt (Λ ^ 2 * euclideanSq v) := Real.sqrt_le_sqrt h
    _ = Λ * euclideanNorm v := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hΛ]
        rfl

section Solution

variable {Λ : ℝ} {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
  {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
  {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}

/-- **The equation (9.1) on cylinders**: the function `semigroupParH1` of `H¹_par(B_R × [t₀, t₁])`
solves `(∂ₜ − ∇·a∇)u = 0` weakly. -/
theorem isParabolicSolution_semigroupParH1 (hE1 : propositionE1_statement d Λ)
    (hD : IsSemigroupDecayData P g G DxG DyG) (a : CoefficientField d Λ) (R : ℝ) {t₀ t₁ : ℝ}
    (ht₀ : 0 < t₀) (ht₀₁ : t₀ < t₁) :
    IsParabolicSolution a (ball (0 : Vec d) R) (Icc t₀ t₁)
      (semigroupParH1 (t₁ := t₁) hE1 hD a R ht₀) (fun _ => 0) := by
  set B := ball (0 : Vec d) R with hB
  set I := Icc t₀ t₁ with hI
  set U := semigroupParH1 (t₁ := t₁) hE1 hD a R ht₀ with hU
  intro φ
  set Q := B ×ˢ I with hQ
  have hQm : MeasurableSet Q := (isOpen_ball 0 R).measurableSet.prod measurableSet_Icc
  set ψt : Vec d × ℝ → ℝ := PDE.parTimeDeriv φ.toFun with hψt
  set ψx : Vec d × ℝ → Vec d := PDE.parSpaceGrad φ.toFun with hψx
  set f : Vec d × ℝ → ℝ := fun q =>
    -(U.toFun q * ψt q) + dot ((a q.1).mulVec (U.grad q) + 0) (ψx q) with hf
  show IntegrableOn f Q ∧ ∫ q in Q, f q = 0
  -- dimension `0`: everything vanishes
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hf0 : f = fun _ => 0 := funext fun q => by
      simp [hf, hU, semigroupParH1, semigroupSolution, dot]
    rw [hf0]
    exact ⟨integrableOn_zero, by simp⟩
  -- empty ball
  rcases le_or_gt R 0 with hR | hR
  · have hB0 : B = ∅ := eq_empty_of_forall_notMem fun x hx =>
      absurd ((Real.sqrt_nonneg _).trans_lt (show euclideanNorm (x - 0) < R from hx)) (not_lt.2 hR)
    have hQ0 : Q = ∅ := by rw [hQ, hB0, empty_prod]
    rw [hQ0]
    exact ⟨integrableOn_empty, by simp⟩
  have hΛ := one_le_of_coefficientField hd a
  have hΛ0 : 0 ≤ Λ := by linarith
  set s := t₀ / 2 with hsdef
  have hs : 0 < s := half_pos ht₀
  have hsI : ∀ t ∈ I, s < t := fun t ht => by linarith [ht.1]
  have hτI : ∀ t ∈ I, t + -s ∈ Icc s (t₁ + -s) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨M, hM0, hM⟩ := exists_abs_semigroupSolution_le_of_le hE1 hD a hs
  set v : Vec d → ℝ := fun z => semigroupSolution g DyG a s z with hv
  have hvm : Measurable v :=
    (measurable_semigroupSolution hD a).comp (measurable_const.prodMk measurable_id)
  have hvM : ∀ z, |v z| ≤ M := fun z => hM s le_rfl z
  have hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG a p.1 p.2.1 p.2.2) :=
    hD.measurable_gradY.comp (measurable_const.prodMk measurable_id)
  have hG := hD.green a
  -- the test function
  have hfd : Continuous (fderiv ℝ φ.toFun) := φ.contDiff.continuous_fderiv (by simp)
  have hψtc : Continuous ψt := hfd.clm_apply continuous_const
  obtain ⟨Ct, hCt⟩ := hψtc.bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) _)
  have hψxc : ∀ i, Continuous (fun q => ψx q i) := fun i => hfd.clm_apply continuous_const
  have hψxm : Measurable ψx := measurable_pi_iff.2 fun i => (hψxc i).measurable
  choose Cx hCx using fun i => (hψxc i).bounded_above_of_compact_support
    (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (PDE.basisVec i, (0 : ℝ)))
  set Cw := ∑ i, Cx i with hCw
  have hdotW : ∀ q (w : Vec d), |dot w (ψx q)| ≤ euclideanNorm w * Cw := fun q w =>
    abs_dot_le_of_apply_le (fun i => by rw [← Real.norm_eq_abs]; exact hCx i q) w
  have hCw0 : 0 ≤ Cw := Finset.sum_nonneg fun i _ => (norm_nonneg _).trans (hCx i (0, 0))
  -- the kernel, made measurable at nonpositive times
  set Gp : ℝ → Vec d → Vec d → ℝ := greenPos (G a) with hGp
  have hGpm : Measurable (fun p : ℝ × Vec d × Vec d => Gp p.1 p.2.1 p.2.2) :=
    measurable_greenPos hG.continuousOn
  -- the integrand of the columns
  set Φ : Vec d → Vec d × ℝ → ℝ := fun z q =>
    -(Gp (q.2 + -s) z q.1 * ψt q) + dot ((a q.1).mulVec (DyG a (q.2 + -s) z q.1)) (ψx q)
    with hΦ
  -- each column solves the equation
  have hzero : ∀ z, ∫ q in Q, Φ z q = 0 := by
    intro z
    obtain ⟨c, hceq, hcsol⟩ := hG.solves_snd z R hR (t₀ + -s) (t₁ + -s)
      (by rw [hsdef]; linarith) (by linarith)
    have hsh := isParabolicSolution_parH1TimeShiftOn a (isOpen_ball 0 R).measurableSet hcsol
    obtain ⟨-, hint0⟩ := hsh φ
    rw [← hint0]
    refine setIntegral_congr_fun hQm fun q hq => ?_
    have hq' : (q.1, q.2 + -s) ∈ ball (0 : Vec d) R ×ˢ Icc (t₀ + -s) (t₁ + -s) :=
      ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩
    obtain ⟨h1, h2⟩ := hceq _ hq'
    have hpos : 0 < q.2 + -s := (hτI q.2 hq.2).1.trans_lt' hs
    simp only [hΦ, hGp, greenPos_of_pos hpos, parH1TimeShiftOn_toFun, parH1TimeShiftOn_grad, h1,
      h2, add_zero]
    rfl
  -- the measure on the product
  set μ : Measure ((Vec d × ℝ) × Vec d) := (volume.restrict Q).prod volume with hμ
  have hfst : Measure.QuasiMeasurePreserving (fun p : (Vec d × ℝ) × Vec d => p.1.1) μ volume := by
    have h0 : Measure.QuasiMeasurePreserving (Prod.fst : Vec d × ℝ → Vec d) volume volume := by
      rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst
    exact (h0.mono_left (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)).comp
      Measure.quasiMeasurePreserving_fst
  have haij : ∀ i j, AEStronglyMeasurable (fun p : (Vec d × ℝ) × Vec d => a p.1.1 i j) μ :=
    fun i j => (a.locally_integrable i j).aestronglyMeasurable.comp_quasiMeasurePreserving hfst
  have hGpq : Measurable (fun p : (Vec d × ℝ) × Vec d => Gp (p.1.2 + -s) p.2 p.1.1) :=
    hGpm.comp ((measurable_fst.snd.add_const _).prodMk (measurable_snd.prodMk measurable_fst.fst))
  have hDq : Measurable (fun p : (Vec d × ℝ) × Vec d => DyG a (p.1.2 + -s) p.2 p.1.1) :=
    hm.comp ((measurable_fst.snd.add_const _).prodMk (measurable_snd.prodMk measurable_fst.fst))
  -- integrability of the kernel and of its gradient on `Q × ℝ^d`
  have hIGn : Integrable (fun p : (Vec d × ℝ) × Vec d => Gp (p.1.2 + -s) p.2 p.1.1) μ := by
    refine ⟨hGpq.aestronglyMeasurable, ?_⟩
    show ∫⁻ p, ‖Gp (p.1.2 + -s) p.2 p.1.1‖ₑ ∂μ < ⊤
    rw [hμ, lintegral_prod _ hGpq.enorm.aemeasurable]
    have e : ∫⁻ q in Q, ∫⁻ z, ‖Gp (q.2 + -s) z q.1‖ₑ = ∫⁻ _q in Q, 1 := by
      refine setLIntegral_congr_fun_ae hQm (Eventually.of_forall fun q hq => ?_)
      have hpos : 0 < q.2 + -s := (hτI q.2 hq.2).1.trans_lt' hs
      simp only [hGp, greenPos_of_pos hpos, Real.enorm_eq_ofReal_abs]
      exact hG.mass_fst _ hpos q.1
    rw [e, setLIntegral_const, one_mul]
    exact lt_top_iff_ne_top.2 (volume_ball_prod_Icc_ne_top' R t₀ t₁)
  have hIDn : Integrable
      (fun p : (Vec d × ℝ) × Vec d => euclideanNorm (DyG a (p.1.2 + -s) p.2 p.1.1)) μ := by
    have hnm : Measurable
        (fun p : (Vec d × ℝ) × Vec d => euclideanNorm (DyG a (p.1.2 + -s) p.2 p.1.1)) :=
      continuous_euclideanNorm_vec.measurable.comp hDq
    refine ⟨hnm.aestronglyMeasurable, ?_⟩
    show ∫⁻ p, ‖euclideanNorm (DyG a (p.1.2 + -s) p.2 p.1.1)‖ₑ ∂μ < ⊤
    have e : ∀ p : (Vec d × ℝ) × Vec d, ‖euclideanNorm (DyG a (p.1.2 + -s) p.2 p.1.1)‖ₑ =
        ENNReal.ofReal (euclideanNorm (DyG a (p.1.2 + -s) p.2 p.1.1)) := fun p =>
      Real.enorm_eq_ofReal (Real.sqrt_nonneg _)
    simp_rw [e]
    rw [hμ, lintegral_prod _ hnm.ennreal_ofReal.aemeasurable]
    set h : Vec d × ℝ → ℝ≥0∞ := fun q =>
      ∫⁻ z, ENNReal.ofReal (euclideanNorm (DyG a (q.2 + -s) z q.1)) with hh
    have hhm : Measurable h := (ENNReal.measurable_ofReal.comp
      (continuous_euclideanNorm_vec.measurable.comp hDq)).lintegral_prod_right'
    have hcyl := lintegral_cylinder_sq_gradY_lt_top hE1 hΛ hD a R (t₀ := t₀) (t₁ := t₁)
      (θ := fun t => t + -s) (measurable_id.add_const _) hs hτI
    have hcs := lintegral_sq_le_mul_lintegral_div (volume.restrict Q) hhm measurable_const
      (w := fun _ => (1 : ℝ≥0∞)) (fun _ => one_ne_zero) (fun _ => ENNReal.one_ne_top)
    simp only [div_one, lintegral_const, Measure.restrict_apply_univ, one_mul] at hcs
    have hsq : (∫⁻ q in Q, h q) ^ 2 < ⊤ :=
      lt_of_le_of_lt hcs (ENNReal.mul_lt_top (lt_top_iff_ne_top.2
        (volume_ball_prod_Icc_ne_top' R t₀ t₁)) hcyl)
    exact lt_top_iff_ne_top.2 fun htop => by
      rw [htop, ENNReal.top_pow two_ne_zero] at hsq
      exact lt_irrefl _ hsq
  have hIG : Integrable (fun p : (Vec d × ℝ) × Vec d => v p.2 * Gp (p.1.2 + -s) p.2 p.1.1) μ :=
    hIGn.bdd_mul (hvm.comp measurable_snd).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hvM p.2)
  have hID : ∀ j, Integrable
      (fun p : (Vec d × ℝ) × Vec d => v p.2 * DyG a (p.1.2 + -s) p.2 p.1.1 j) μ := fun j =>
    (hIDn.const_mul M).mono' (((hvm.comp measurable_snd).mul
      ((measurable_pi_apply j).comp hDq)).aestronglyMeasurable)
      (Eventually.of_forall fun p => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hvM p.2) (abs_apply_le_euclideanNorm'' _ _) (abs_nonneg _) hM0)
  -- integrability of the superposed integrand
  have hint : Integrable (fun p : (Vec d × ℝ) × Vec d => v p.2 * Φ p.2 p.1) μ := by
    have hmeas : AEStronglyMeasurable (fun p : (Vec d × ℝ) × Vec d => v p.2 * Φ p.2 p.1) μ := by
      simp only [hΦ, dot, Matrix.mulVec, dotProduct]
      refine (hvm.comp measurable_snd).aestronglyMeasurable.mul (AEStronglyMeasurable.add ?_ ?_)
      · exact (hGpq.mul (hψtc.measurable.comp measurable_fst)).aestronglyMeasurable.neg
      · refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => AEStronglyMeasurable.mul ?_
          ((measurable_pi_apply i).comp (hψxm.comp measurable_fst)).aestronglyMeasurable
        exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
          (haij i j).mul ((measurable_pi_apply j).comp hDq).aestronglyMeasurable
    refine ((hIGn.const_mul (M * Ct)).add (hIDn.const_mul (M * (Λ * Cw)))).mono' hmeas
      (Eventually.of_forall fun p => ?_)
    have hGp0 : 0 ≤ Gp (p.1.2 + -s) p.2 p.1.1 := greenPos_nonneg hG _ _ _
    have hCt0 : 0 ≤ Ct := (norm_nonneg _).trans (hCt p.1)
    rw [Real.norm_eq_abs, abs_mul]
    simp only [Pi.add_apply]
    refine (mul_le_mul (hvM p.2) le_rfl (abs_nonneg _) hM0).trans ?_
    rw [mul_assoc, mul_assoc, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hM0
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg, abs_mul, abs_of_nonneg hGp0, mul_comm]
      exact mul_le_mul_of_nonneg_right (by rw [← Real.norm_eq_abs]; exact hCt p.1) hGp0
    · refine (hdotW p.1 _).trans ?_
      calc euclideanNorm ((a p.1.1).mulVec (DyG a (p.1.2 + -s) p.2 p.1.1)) * Cw
          ≤ Λ * euclideanNorm (DyG a (p.1.2 + -s) p.2 p.1.1) * Cw :=
            mul_le_mul_of_nonneg_right (euclideanNorm_coefficient_mulVec_le hΛ0 a _ _) hCw0
        _ = Λ * Cw * euclideanNorm (DyG a (p.1.2 + -s) p.2 p.1.1) := by ring
  -- `u` and `Du` on `Q` as superpositions
  have hsg : ∀ (a : CoefficientField d Λ) (s t : ℝ), 0 < s → s < t → ∀ x : Vec d,
      semigroupSolution g DyG a t x = ∫ z, G a (t - s) x z * semigroupSolution g DyG a s z :=
    fun a s t hs hst x => semigroupSolution_semigroup hE1 hD a hs hst x
  have hrep : ∀ t ∈ I, semigroupSolution g DyG a t =
      fun x => ∫ z, v z * G a (t + -s) z x := by
    intro t ht
    funext x
    rw [hsg a s t hs (hsI t ht) x, sub_eq_add_neg]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have hpos : 0 < t + -s := (hτI t ht).1.trans_lt' hs
    simp only [hv]
    rw [hG.symm _ hpos x z, mul_comm]
  set Ds : Vec d × ℝ → Vec d := fun q i => ∫ z, v z * DyG a (q.2 + -s) z q.1 i with hDs
  have hDsm : Measurable Ds := measurable_pi_iff.2 fun i =>
    (((hvm.comp measurable_snd).mul ((measurable_pi_apply i).comp
      (hm.comp ((measurable_fst.snd.add_const _).prodMk
        (measurable_snd.prodMk measurable_fst.fst))))).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Vec d)))).measurable
  have hDum : Measurable (fun q : Vec d × ℝ => semigroupGradient g DyG a q.2 q.1) :=
    (measurable_semigroupGradient hD).comp (measurable_const.prodMk
      (measurable_snd.prodMk measurable_fst))
  have hgrad : ∀ᵐ q ∂(volume.restrict Q), U.grad q = Ds q := by
    have hSG := isSolutionGradient_semigroupGradient hE1 hD hsg
    have hslice : ∀ t ∈ I, ∀ᵐ x ∂(volume : Measure (Vec d)),
        semigroupGradient g DyG a t x = Ds (x, t) := by
      intro t ht
      have hpos : 0 < t + -s := (hτI t ht).1.trans_lt' hs
      have h1 := (hSG.1 a).2 t (ht₀.trans_le ht.1)
      have h2 := hasWeakGradient_green_superposition hG hm (hD.sliceGradY a) hpos
        (fun S hS => lintegral_gradY_fst_lt_top hE1 hΛ hG hm (hD.sliceGradY a) hpos hS) hvm hvM
      rw [← hrep t ht] at h2
      exact hasWeakGradient_ae_eq_univ' h1 h2
    have hset : MeasurableSet
        {q : Vec d × ℝ | q.2 ∈ I → semigroupGradient g DyG a q.2 q.1 = Ds q} := by
      have : {q : Vec d × ℝ | q.2 ∈ I → semigroupGradient g DyG a q.2 q.1 = Ds q} =
          {q | q.2 ∈ I}ᶜ ∪ {q | semigroupGradient g DyG a q.2 q.1 = Ds q} := by
        ext q; exact imp_iff_not_or
      rw [this]
      exact (measurableSet_Icc.preimage measurable_snd).compl.union
        (measurableSet_eq_fun hDum hDsm)
    have hall : ∀ᵐ q ∂(volume : Measure (Vec d × ℝ)),
        q.2 ∈ I → semigroupGradient g DyG a q.2 q.1 = Ds q := by
      rw [Measure.volume_eq_prod, Measure.ae_prod_iff_ae_ae hset]
      refine (Measure.ae_ae_comm (p := fun x t => t ∈ I →
        semigroupGradient g DyG a t x = Ds (x, t)) hset).2 (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ I
      · filter_upwards [hslice t ht] with x hx using fun _ => hx
      · exact Eventually.of_forall fun x h => absurd h ht
    filter_upwards [ae_restrict_of_ae hall, ae_restrict_mem hQm] with q hq hqQ
    exact hq hqQ.2
  -- the integrand is the superposition of the column integrands
  have hslices : ∀ᵐ q ∂(volume.restrict Q),
      Integrable (fun z => v z * Gp (q.2 + -s) z q.1) ∧
        ∀ j, Integrable (fun z => v z * DyG a (q.2 + -s) z q.1 j) := by
    filter_upwards [hIG.prod_right_ae, ae_all_iff.2 fun j => (hID j).prod_right_ae] with q h1 h2
    exact ⟨h1, h2⟩
  have heq : ∀ᵐ q ∂(volume.restrict Q), f q = ∫ z, v z * Φ z q := by
    filter_upwards [hgrad, hslices, ae_restrict_mem hQm] with q hq1 ⟨hq2, hq3⟩ hq
    have hpos : 0 < q.2 + -s := (hτI q.2 hq.2).1.trans_lt' hs
    have hpt : ∀ z, v z * Φ z q = -(v z * Gp (q.2 + -s) z q.1 * ψt q) +
        dot ((a q.1).mulVec (fun j => v z * DyG a (q.2 + -s) z q.1 j)) (ψx q) := fun z => by
      rw [show (fun j => v z * DyG a (q.2 + -s) z q.1 j) = v z • DyG a (q.2 + -s) z q.1 from rfl,
        Matrix.mulVec_smul, dot_smul_left']
      simp only [hΦ]
      ring
    simp_rw [hpt]
    have hA : Integrable (fun z => -(v z * Gp (q.2 + -s) z q.1 * ψt q)) :=
      (hq2.mul_const _).neg
    have hB := integrable_dot_mulVec hq3 (a q.1) (ψx q)
    refine Eq.trans ?_ (integral_add hA hB).symm
    rw [integral_neg, integral_mul_const, integral_dot_mulVec hq3]
    have hu : U.toFun q = ∫ z, v z * Gp (q.2 + -s) z q.1 := by
      show semigroupSolution g DyG a q.2 q.1 = _
      rw [hrep q.2 hq.2]
      simp only [hGp, greenPos_of_pos hpos]
    simp only [hf, hu, hq1, add_zero, hDs]
  refine ⟨?_, ?_⟩
  · exact hint.integral_prod_left.congr (heq.mono fun q h => h.symm)
  · rw [integral_congr_ae heq, integral_integral_swap hint]
    simp_rw [integral_const_mul, hzero, mul_zero, integral_zero]

end Solution

end SemigroupRegularity

end QSH
