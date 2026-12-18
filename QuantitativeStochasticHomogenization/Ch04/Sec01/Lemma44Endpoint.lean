import QuantitativeStochasticHomogenization.Ch04.Sec01.Lemma44
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitHarmonicGradient
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma335HalfSpace
import QuantitativeStochasticHomogenization.Ch03.Sec03.PolynomialDerivatives

/-!
# Lemma 4.4 including unit ellipticity

At unit ellipticity a subquadratic harmonic function is affine. The corrected
affine gradients agree almost everywhere with their slopes. This supplies the
same structure for the maximizers of J₁ used by the strict-bound proof, with
the convexity constants at the original bound.
-/

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace QSH
variable {d : ℕ} {Λ : ℝ} {P : Measure (CoefficientField d Λ)}

/-- Every subquadratic harmonic function at unit ellipticity has constant gradient. -/
theorem HarmonicA1.exists_ae_grad_eq_const_of_unit_ellipticity (hd : 2 ≤ d)
    {a : CoefficientField d 1} (w : HarmonicA1 a) : ∃ p : Vec d, w.grad =ᵐ[volume] fun _ => p := by
  have hgrowth : w.potential ∈ growthHarmonicSpace 1 1 := by
    refine ⟨fun R hR => ?_, ?_⟩
    · refine ⟨(w.local_energy R hR).1, w.grad, fun i => ?_, w.weak_gradient.mono_univ, ?_⟩
      · refine memLp_grad_component_of_norm (w.local_energy R hR).2 ?_
        have h := (w.weak_gradient i).2.1.aestronglyMeasurable
        rw [Measure.restrict_univ] at h
        exact h.restrict
      · simpa only [Matrix.one_mulVec, a.eq_one_of_unit_ellipticity] using
          (w.harmonic.mono_univ : HasWeakDivergence (ball 0 R)
            (fun x => (a x).mulVec (w.grad x)) (fun _ => 0))
    · have he : (fun r : ℝ => (r ^ (1 + 1 : ℕ))⁻¹ * scalarRms volume (ball 0 r) w.potential) =
          (fun r : ℝ => r ^ (-2 : ℤ) * Real.sqrt (⨍ x in ball 0 r, |w.potential x| ^ 2)) := by
        funext r
        simp [scalarRms, zpow_neg, sq_abs]
      rw [he]
      exact w.growth
  have hb : HomogenizedMatrixBounds (1 : Mat d) 1 := by
    intro ξ
    simp [Matrix.one_mulVec, euclideanSq]
  obtain ⟨p, hp, he⟩ := exists_harmonicPoly_ae_of_growth hd (by norm_num : (1 : ℝ) ≤ 1)
    1 (A := (1 : Mat d)) (by simp) hb hgrowth
  obtain ⟨⟨Q, hQ, hpQ⟩, -⟩ := hp
  have ha : ∀ᵐ x ∂(volume.restrict (univ : Set (Vec d))), MvPolynomial.eval x Q = w.potential x := by
    rw [Measure.restrict_univ]
    exact he.mono fun x hx => (hx.trans (hpQ x)).symm
  have hgrad := TwoScale.ae_gradient_eq_of_ae_eq isOpen_univ w.weak_gradient (PDE.contDiff_eval_mvPolynomial Q) ha
  rw [Measure.restrict_univ] at hgrad
  refine ⟨fun i => (MvPolynomial.pderiv i Q).coeff 0, hgrad.mono fun x hx => ?_⟩
  rw [← hx]
  funext i
  change coordinateDerivative i (fun y => MvPolynomial.eval y Q) x = _
  rw [coordinateDerivative_eval_mvPolynomial]
  have hdeg := totalDegree_foldr_pderiv_le [i] Q
  simp only [List.foldr_cons, List.foldr_nil, List.length_singleton] at hdeg
  have h0 : (MvPolynomial.pderiv i Q).totalDegree = 0 := by omega
  have hconst := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 h0
  change MvPolynomial.eval x (MvPolynomial.pderiv i Q) = _
  rw [hconst, MvPolynomial.eval_C]

/-- The almost sure description of the gradients of A₁ holds with non-strict ellipticity. -/
theorem ae_j1Structure_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) : ∀ᵐ a ∂P, J1Structure S a := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    filter_upwards [ae_all_iff.2 fun i : Fin d => (S.corrector (unitVector i)).ae_grad_eq_zero_of_unit_ellipticity hd,
      ae_exists_harmonicA1_correctedAffine S] with a ha hex
    refine ⟨fun w => ?_, fun c => ?_⟩
    · obtain ⟨c, hc⟩ := w.exists_ae_grad_eq_const_of_unit_ellipticity hd
      refine ⟨c, ?_⟩
      filter_upwards [hc, ae_all_iff.2 ha] with x hx hax
      simp [hx, correctedAffineGrad, hax]
    · obtain ⟨w, -, hw⟩ := hex c
      exact ⟨w, hw⟩
  · exact ae_j1Structure hd hΛ hP S

/-- Lemma 4.4 with the bounds at the original ellipticity constant. -/
theorem lemma_4_4_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) (hP : LawHypotheses P) (S : HomogenizationData P) :
    ∀ᵐ a ∂P, ∀ Ψ : Vec d → ℝ, J1Mask S a Ψ →
      (∀ p q : Vec d, ∃ v : HarmonicA1 a, IsJ1Maximizer a Ψ p q v) ∧
      (∀ (p q : Vec d) (v : HarmonicA1 a),
        (∀ w : HarmonicA1 a,
          Integrable (fun x => Ψ x * dot (w.grad x) ((a x).mulVec (v.grad x))) ∧
          Integrable (fun x => Ψ x * (-dot p ((a x).mulVec (w.grad x)) + dot q (w.grad x)))) ∧
        (IsJ1Maximizer a Ψ p q v ↔ ∀ w : HarmonicA1 a,
          ∫ x, Ψ x * dot (w.grad x) ((a x).mulVec (v.grad x)) =
            ∫ x, Ψ x * (-dot p ((a x).mulVec (w.grad x)) + dot q (w.grad x)))) ∧
      (∀ (p q : Vec d) (v v' : HarmonicA1 a), IsJ1Maximizer a Ψ p q v →
        IsJ1Maximizer a Ψ p q v' → v.grad =ᵐ[volume] v'.grad) ∧
      (∀ (p q : Vec d) (v : HarmonicA1 a), IsJ1Maximizer a Ψ p q v →
        (Integrable (fun x => Ψ x * dot (v.grad x) ((a x).mulVec (v.grad x))) ∧
          J1 a Ψ p q = (1 / 2 : ℝ) * ∫ x, Ψ x * dot (v.grad x) ((a x).mulVec (v.grad x))) ∧
        (Integrable (fun x => Ψ x * euclideanSq (v.grad x)) ∧
          (1 / 2 : ℝ) * ∫ x, Ψ x * euclideanSq (v.grad x) ≤ J1 a Ψ p q ∧
          J1 a Ψ p q ≤ Λ * euclideanSq p + euclideanSq q) ∧
        (∀ p' q' : Vec d, Integrable (fun x => Ψ x * dot (-(a x).mulVec p' + q') (v.grad x)) ∧
          J1 a Ψ (p + p') (q + q') = J1 a Ψ p q + J1 a Ψ p' q' +
            ∫ x, Ψ x * dot (-(a x).mulVec p' + q') (v.grad x)) ∧
        (∀ w : HarmonicA1 a,
          Integrable (fun x => Ψ x * dot (w.grad x - v.grad x)
            ((a x).mulVec (w.grad x - v.grad x))) ∧
          Integrable (fun x => Ψ x * (-(1 / 2 : ℝ) * dot (w.grad x) ((a x).mulVec (w.grad x)) -
            dot p ((a x).mulVec (w.grad x)) + dot q (w.grad x))) ∧
          (1 / 2 : ℝ) * ∫ x, Ψ x * dot (w.grad x - v.grad x)
            ((a x).mulVec (w.grad x - v.grad x)) = J1 a Ψ p q - j1Functional a Ψ p q w.grad) ∧
        ((∀ i, Integrable (fun x => Ψ x * ((a x).mulVec (v.grad x)) i)) ∧
          HasFDerivAt (fun p' => J1 a Ψ p' q)
            (dotContinuousLinearMap fun i => -∫ x, Ψ x * ((a x).mulVec (v.grad x)) i) p) ∧
        ((∀ i, Integrable (fun x => Ψ x * v.grad x i)) ∧
          HasFDerivAt (fun q' => J1 a Ψ p q')
            (dotContinuousLinearMap fun i => ∫ x, Ψ x * v.grad x i) q)) ∧
      (∀ (p q p' q' : Vec d) (v₁ v₂ v₃ : HarmonicA1 a), IsJ1Maximizer a Ψ p q v₁ →
        IsJ1Maximizer a Ψ p' q' v₂ → IsJ1Maximizer a Ψ (p + p') (q + q') v₃ →
        ∀ᵐ x ∂(volume : Measure (Vec d)), v₃.grad x = v₁.grad x + v₂.grad x) ∧
      (∀ (t : ℝ) (p q : Vec d) (v v' : HarmonicA1 a), IsJ1Maximizer a Ψ p q v →
        IsJ1Maximizer a Ψ (t • p) (t • q) v' →
        ∀ᵐ x ∂(volume : Measure (Vec d)), v'.grad x = t • v.grad x) ∧
      (∀ (t : ℝ) (p q : Vec d), J1 a Ψ (t • p) (t • q) = t ^ 2 * J1 a Ψ p q) ∧
      (J1Nondegenerate S a Ψ →
        (∀ p₁ p₂ q : Vec d, (1 / 16 : ℝ) * euclideanSq (p₁ - p₂) ≤
          (1 / 2 : ℝ) * J1 a Ψ p₁ q + (1 / 2 : ℝ) * J1 a Ψ p₂ q -
            J1 a Ψ ((1 / 2 : ℝ) • (p₁ + p₂)) q) ∧
        ∀ q₁ q₂ p : Vec d, 1 / (16 * Λ) * euclideanSq (q₁ - q₂) ≤
          (1 / 2 : ℝ) * J1 a Ψ p q₁ + (1 / 2 : ℝ) * J1 a Ψ p q₂ -
            J1 a Ψ p ((1 / 2 : ℝ) • (q₁ + q₂))) := by
  have hP1 : IsProbabilityMeasure P := hP.1
  have hA := S.homogenizedMatrixBounds (by linarith : (0 : ℝ) ≤ Λ)
  filter_upwards [ae_j1Structure_of_one_le hd hΛ hP S] with a hS
  intro Ψ hΨ
  refine ⟨fun p q => ?_, fun p q v => hS.isJ1Maximizer_iff_firstVariation hΨ p q v,
    fun p q v v' hv hv' => hv.grad_ae_eq_of_isJ1Maximizer hv' hS hΨ,
    fun p q v hv => ⟨hv.J1_eq_integral hS hΨ, hv.bounds hS hΨ, hv.J1_add_add hS hΨ,
      hv.secondVariation hS hΨ, hv.hasFDerivAt_left hS hΨ (by linarith),
      hv.hasFDerivAt_right hS hΨ⟩,
    fun p q p' q' v₁ v₂ v₃ h1 h2 h3 => h1.grad_add h2 h3 hS hΨ,
    fun t p q v v' hv hv' => hv.grad_smul hv' hS hΨ,
    fun t p q => hS.J1_smul_smul hΨ t p q,
    fun hnd => ⟨hS.uniformConvexity_left hΨ hA hnd,
      hS.uniformConvexity_right hΨ (by linarith) hA hnd⟩⟩
  obtain ⟨v, hv, -⟩ := hS.exists_isJ1Maximizer hΨ p q
  exact ⟨v, hv⟩

end QSH
