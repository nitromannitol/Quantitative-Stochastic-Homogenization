import QuantitativeStochasticHomogenization.Ch04.Sec01.Lemma44
import QuantitativeStochasticHomogenization.Ch04.Sec03.AverageMeasurability
import QuantitativeStochasticHomogenization.Ch04.Sec03.ExpectedDensities
import QuantitativeStochasticHomogenization.Ch04.Sec03.AdditivityFromTrial
import QuantitativeStochasticHomogenization.Ch02.Sec01.Theorem24
import QuantitativeStochasticHomogenization.Front.Assumptions.MeasurableVersion

/-!
# Lemma 4.17: the left side of (4.59) is almost surely measurable

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, Lemma 4.17. The conclusion
`‖∇v(·, Φ_{x,r}, p, q) − ∇φ_{(−p + ā⁻¹q)}‖_{L²(Φ_{x,r})} = O_s(C r^{-α})` is stated with
`AEOsBound`, which contains the almost sure measurability of the left side. This file proves it
(`aemeasurable_lemma_4_17_lhs`), for every family of maximizers `v`.

* The Gram matrix `M_{ij} = ∫ Φ_{x,r} Wᵢ·a Wⱼ` and the load `bᵢ = ∫ Φ_{x,r} (-p·a Wᵢ + q·Wᵢ)` of
  (4.8) are integrals of jointly measurable functions of the coefficient field and the space
  variable (the corrector gradients are jointly measurable, and `a(y)` agrees for almost every `y`
  with the jointly measurable version `coefficientVersion a y`), hence measurable in the
  coefficient field (`measurable_J1Gram_apply`, `measurable_J1Load_apply`); so is the slope `M⁻¹ b` of the
  maximizers (`measurable_J1Slope`), since the entries of `M⁻¹` are rational functions of those of
  `M`.
* Almost surely the gradient of a maximizer is the corrected affine gradient of slope `M⁻¹ b`
  (Lemma 4.4, `IsJ1Maximizer.grad_ae_eq`), so the left side of (4.59) agrees almost surely with a
  quantity that does not involve the family `v` and is the square root of an integral of a jointly
  measurable function.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

section Measurability

variable {P : Measure (CoefficientField d Λ)}

/-- The corrected coordinate gradients `Wᵢ = eᵢ + ∇φ_{eᵢ}` are jointly measurable. -/
theorem measurable_correctorColumn_uncurry (S : HomogenizationData P) (i : Fin d) :
    Measurable fun w : CoefficientField d Λ × Vec d => correctorColumn S w.1 i w.2 :=
  measurable_const.add (S.corrector (unitVector i)).measurable_grad

private theorem measurable_heatKernel_snd (x : Vec d) (r : ℝ) :
    Measurable fun w : CoefficientField d Λ × Vec d => heatKernel x r w.2 := by
  have hg : Measurable fun w : CoefficientField d Λ × Vec d => ((x, r), w.2) :=
    measurable_const.prodMk measurable_snd
  exact (measurable_heatKernel_center_radius (d := d)).comp hg

private theorem measurable_dot_uncurry :
    Measurable fun m : Vec d × Vec d => dot m.1 m.2 :=
  (continuous_fst.dotProduct continuous_snd).measurable

/-- **The entries of the Gram matrix of (4.8) at a heat kernel mask are measurable** in the
coefficient field. -/
theorem measurable_J1Gram_apply (S : HomogenizationData P) (x : Vec d) (r : ℝ) (i j : Fin d) :
    Measurable fun a : CoefficientField d Λ => J1Gram S a (heatKernel x r) i j := by
  let F : CoefficientField d Λ × Vec d → ℝ := fun w => heatKernel x r w.2 *
    dot (correctorColumn S w.1 i w.2)
      ((coefficientVersion w.1 w.2).mulVec (correctorColumn S w.1 j w.2))
  have hF : Measurable F := by
    have hAW : Measurable fun w : CoefficientField d Λ × Vec d =>
        (coefficientVersion w.1 w.2).mulVec (correctorColumn S w.1 j w.2) :=
      measurable_mulVec_coefficientVersion (measurable_correctorColumn_uncurry S j)
    exact (measurable_heatKernel_snd x r).mul
      (measurable_dot_uncurry.comp ((measurable_correctorColumn_uncurry S i).prodMk hAW))
  have hfun : (fun a : CoefficientField d Λ => J1Gram S a (heatKernel x r) i j) =
      fun a => ∫ y, F (a, y) := by
    funext a
    unfold J1Gram
    refine integral_congr_ae ?_
    filter_upwards [ae_coefficientVersion_eq a] with y hy
    simp only [F, hy]
  rw [hfun]
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable

/-- **The entries of the load of (4.8) at a heat kernel mask are measurable** in the coefficient
field. -/
theorem measurable_J1Load_apply (S : HomogenizationData P) (x : Vec d) (r : ℝ) (p q : Vec d)
    (i : Fin d) :
    Measurable fun a : CoefficientField d Λ => J1Load S a (heatKernel x r) p q i := by
  let F : CoefficientField d Λ × Vec d → ℝ := fun w => heatKernel x r w.2 *
    (-dot p ((coefficientVersion w.1 w.2).mulVec (correctorColumn S w.1 i w.2)) +
      dot q (correctorColumn S w.1 i w.2))
  have hF : Measurable F := by
    have hAW : Measurable fun w : CoefficientField d Λ × Vec d =>
        (coefficientVersion w.1 w.2).mulVec (correctorColumn S w.1 i w.2) :=
      measurable_mulVec_coefficientVersion (measurable_correctorColumn_uncurry S i)
    exact (measurable_heatKernel_snd x r).mul
      ((measurable_dot_uncurry.comp (measurable_const.prodMk hAW)).neg.add
        (measurable_dot_uncurry.comp (measurable_const.prodMk (measurable_correctorColumn_uncurry S i))))
  have hfun : (fun a : CoefficientField d Λ => J1Load S a (heatKernel x r) p q i) =
      fun a => ∫ y, F (a, y) := by
    funext a
    unfold J1Load
    refine integral_congr_ae ?_
    filter_upwards [ae_coefficientVersion_eq a] with y hy
    simp only [F, hy]
  rw [hfun]
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable

/-- **The slope `M⁻¹ b` of the maximizers of `J₁(Φ_{x,r}, p, q)` is measurable** in the
coefficient field. -/
theorem measurable_J1Slope (S : HomogenizationData P) (x : Vec d) (r : ℝ) (p q : Vec d) :
    Measurable fun a : CoefficientField d Λ => J1Slope S a (heatKernel x r) p q := by
  have hinv : ∀ i j, Measurable fun a : CoefficientField d Λ => (J1Gram S a (heatKernel x r))⁻¹ i j :=
    measurable_inv_apply_of_apply (measurable_J1Gram_apply S x r)
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [J1Slope, Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ => (hinv i j).mul (measurable_J1Load_apply S x r p q j)

/-- The integrand of the left side of (4.59) with the gradient of the maximizer replaced by the
corrected affine gradient of slope `M⁻¹ b` is jointly measurable. -/
private theorem measurable_lhs_integrand (S : HomogenizationData P) (x : Vec d) (r : ℝ)
    (p q ξ : Vec d) :
    Measurable fun w : CoefficientField d Λ × Vec d => heatKernel x r w.2 *
      euclideanNorm (correctedAffineGrad S w.1 (J1Slope S w.1 (heatKernel x r) p q) w.2 -
        (ξ + (S.corrector ξ).grad w.1 w.2)) ^ 2 := by
  have hc : Measurable fun w : CoefficientField d Λ × Vec d =>
      J1Slope S w.1 (heatKernel x r) p q :=
    (measurable_J1Slope S x r p q).comp measurable_fst
  have hG : Measurable fun w : CoefficientField d Λ × Vec d =>
      correctedAffineGrad S w.1 (J1Slope S w.1 (heatKernel x r) p q) w.2 := by
    unfold correctedAffineGrad
    exact hc.add (Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hc).smul (S.corrector (unitVector i)).measurable_grad)
  have hH : Measurable fun w : CoefficientField d Λ × Vec d => ξ + (S.corrector ξ).grad w.1 w.2 :=
    measurable_const.add (S.corrector ξ).measurable_grad
  have hN : Measurable fun z : Vec d => euclideanNorm z := by
    unfold euclideanNorm euclideanSq
    exact (Real.continuous_sqrt.comp (continuous_id.dotProduct continuous_id)).measurable
  exact (measurable_heatKernel_snd x r).mul ((hN.comp (hG.sub hH)).pow_const 2)

/-- For every family `v` of maximizers of `J₁(Φ_{x,r}, p, q)` and every slope `ξ`, the quantity
`‖∇v − (ξ + ∇φ_ξ)‖_{L²(Φ_{x,r})}` is almost surely measurable. -/
theorem aemeasurable_sqrt_integral_maximizer_sub (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hP : LawHypotheses P) (S : HomogenizationData P) (x : Vec d) {r : ℝ} (hr : 0 < r)
    (p q ξ : Vec d) (v : (a : CoefficientField d Λ) → HarmonicA1 a)
    (hv : ∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) p q (v a)) :
    AEMeasurable (fun a => Real.sqrt (∫ y, heatKernel x r y *
      euclideanNorm ((v a).grad y - (ξ + (S.corrector ξ).grad a y)) ^ 2)) P := by
  have hm := ((measurable_lhs_integrand S x r p q ξ).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec d)))).measurable.sqrt
  refine hm.aemeasurable.congr ?_
  filter_upwards [ae_j1Structure hd hΛ hP S, ae_j1Mask_heatKernel hd hΛ hP S, hv]
    with a hS hM hva
  refine congrArg Real.sqrt (integral_congr_ae ?_)
  filter_upwards [hva.grad_ae_eq hS (hM x r hr)] with y hy
  rw [hy]

/-- **Lemma 4.17, measurability**: for every family `v` of maximizers `v(·, Φ_{x,r}, p, q)`, the
left side `‖∇v − ∇φ_{(−p + ā⁻¹q)}‖_{L²(Φ_{x,r})}` of (4.59), with `∇φ_ξ = ξ + ∇φ_ξ`, is almost
surely measurable. -/
theorem aemeasurable_lemma_4_17_lhs (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) (x : Vec d) {r : ℝ} (hr : 0 < r) (p q : Vec d)
    (v : (a : CoefficientField d Λ) → HarmonicA1 a)
    (hv : ∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) p q (v a)) :
    AEMeasurable (fun a => Real.sqrt (∫ y, heatKernel x r y *
      euclideanNorm ((v a).grad y -
        (homogenizedSlope S.homogenized p q +
          (S.corrector (homogenizedSlope S.homogenized p q)).grad a y)) ^ 2)) P :=
  aemeasurable_sqrt_integral_maximizer_sub hd hΛ hP S x hr p q _ v hv

end Measurability

end QSH

end
