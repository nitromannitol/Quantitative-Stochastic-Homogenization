import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma417
import QuantitativeStochasticHomogenization.Ch04.Sec03.FluxAverageMeasurability
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectedSpanEnergy

/-!
# Proposition 4.10 by the printed route: the trial gap from Lemma 4.17

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, proof of Proposition 4.10 (AKM 9578-9592), first step. The proof starts from
Lemma 4.17, (4.59): `‖∇v(·, Φ_{x,r}, p, q) − ∇φ_{ξ*}‖_{L²(Φ_{x,r})} ≤ O_s(C r^{-α})`, with
`ξ* = −p + ā⁻¹q` (`lemma_4_17`). By quadratic response (4.19) at the maximizer `v`, with the
competitor `w ∈ A₁` with `∇w = ∇φ_{ξ*}` (`GradientsOfA1AreCorrected`),
`J₁(Φ_{x,r}, p, q) − (value of (4.8) at ∇φ_{ξ*}) = ½ ‖∇v − ∇φ_{ξ*}‖²_{a, Φ_{x,r}}
≤ (Λ/2) ‖∇v − ∇φ_{ξ*}‖²_{L²(Φ_{x,r})}`, so the square of (4.59) bounds this trial gap by
`O_{s/2}((Λ/2) C² r^{-2α})` at every center (`trialGapEstimateAt_of_lemma_4_17`). This is the bound
that (4.66) needs for the masks `Φ_{x,r}`; (4.66)-(4.67) themselves are the next step.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

private theorem continuous_euclideanNorm' : Continuous (fun x : Vec d => euclideanNorm x) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

/-- **Quadratic response bounds the gap by the `L²(Φ)` distance**: if `v` maximizes
`J₁(Φ_{y,r}, p, q)` and (4.19) holds at the competitor `w`, then
`J₁(Φ_{y,r}, p, q) − (value of (4.8) at ∇w) ≤ (Λ/2) ∫ Φ_{y,r} |∇v − ∇w|²`. -/
theorem J1Heat_sub_j1Functional_le (a : CoefficientField d Λ) (y : Vec d) {r : ℝ} (hr : 0 < r)
    (p q : Vec d) (v w : HarmonicA1 a)
    (hint : Integrable (fun x => heatKernel y r x *
      dot (w.grad x - v.grad x) ((a x).mulVec (w.grad x - v.grad x))))
    (heq : (1 / 2 : ℝ) * ∫ x, heatKernel y r x *
        dot (w.grad x - v.grad x) ((a x).mulVec (w.grad x - v.grad x)) =
      J1 a (heatKernel y r) p q - j1Functional a (heatKernel y r) p q w.grad) :
    J1Heat a y r p q - j1Functional a (heatKernel y r) p q w.grad ≤
      Λ / 2 * ∫ x, heatKernel y r x * euclideanNorm (v.grad x - w.grad x) ^ 2 := by
  have hD : ∀ x, euclideanNorm (v.grad x - w.grad x) ^ 2 =
      euclideanSq (w.grad x - v.grad x) := fun x => by
    rw [← euclideanNorm_neg, neg_sub, euclideanNorm_sq]
  have hm : AEStronglyMeasurable
      (fun x => heatKernel y r x * euclideanNorm (v.grad x - w.grad x) ^ 2) volume :=
    (integrable_heatKernel y hr).aestronglyMeasurable.mul
      ((continuous_euclideanNorm'.measurable.comp_aemeasurable
        (v.aemeasurable_grad.sub w.aemeasurable_grad)).pow_const 2).aestronglyMeasurable
  have hg : Integrable (fun x => heatKernel y r x * euclideanNorm (v.grad x - w.grad x) ^ 2) := by
    refine hint.mono' hm (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg y r x) (sq_nonneg _)), hD]
    exact mul_le_mul_of_nonneg_left ((a.elliptic x _).1) (heatKernel_nonneg y r x)
  unfold J1Heat
  rw [← heq, integral_const_mul]
  have hle : ∫ x, heatKernel y r x *
      dot (w.grad x - v.grad x) ((a x).mulVec (w.grad x - v.grad x)) ≤
      ∫ x, Λ * (heatKernel y r x * euclideanNorm (v.grad x - w.grad x) ^ 2) := by
    refine integral_mono hint (hg.const_mul Λ) fun x => ?_
    rw [hD, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((a.elliptic x _).2) (heatKernel_nonneg y r x)
  rw [integral_const_mul] at hle
  linarith

/-- **The trial gap from Lemma 4.17** (first step of the printed proof of Proposition 4.10): under
`Fluc(s, α)` with constant `C_F`, for a bounded jointly measurable version `J` of `J₁` and
homogenization data whose corrected fields are almost surely the gradients of `A₁`, the trial gap
`(J(Φ_{y,r}, p, q) − (value of (4.8) at ∇φ_{ξ*}))₊` is `O_{s/2}(C_g r^{-2α})` at every center, with
`C_g = (Λ/2) C²` and `C` the constant of `lemma_4_17` (chosen before the law). -/
theorem trialGapEstimateAt_of_lemma_4_17 (hd : 2 ≤ d) (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2) (hCF : 0 < CF) :
    ∃ Cg : ℝ, 0 < Cg ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, (∀ᵐ a ∂P, GradientsOfA1AreCorrected S a) →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        TrialGapEstimateAt P S J (s / 2) (2 * α) Cg := by
  obtain ⟨C, hC, h417⟩ := lemma_4_17 hd hΛ hs0 hs2 hα0 hα hCF
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨Λ / 2 * C ^ 2, by positivity, fun P hP S hspan J hJ hF r hr p q hp hq => ?_⟩
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  set c := homogenizedSlope S.homogenized p q with hc
  have hmeasG : Measurable (Function.uncurry fun (y : Vec d) (a : CoefficientField d Λ) =>
      max (trialGapOf J S a y r p q) 0) :=
    (((hJ.measurable_slice r p q).comp measurable_swap).sub
      (measurable_trialValue_uncurry S r p q c)).max measurable_const
  refine ⟨hmeasG, fun y => ?_⟩
  have h44 := lemma_4_4 hd hΛ hP S
  have hmask := ae_j1Mask_heatKernel hd hΛ hP S
  have hex : ∀ᵐ a ∂P, ∃ v : HarmonicA1 a, IsJ1Maximizer a (heatKernel y r) p q v := by
    filter_upwards [h44, hmask] with a ha hm
    exact (ha _ (hm y r hr0)).1 p q
  classical
  let v : (a : CoefficientField d Λ) → HarmonicA1 a := fun a =>
    if h : ∃ v : HarmonicA1 a, IsJ1Maximizer a (heatKernel y r) p q v then h.choose
    else zeroHarmonicA1 a
  have hv : ∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel y r) p q (v a) := by
    filter_upwards [hex] with a ha
    have hva : v a = ha.choose := dif_pos ha
    rw [hva]
    exact ha.choose_spec
  obtain ⟨Y, hXY, hY⟩ := (h417 P hP S J hJ hF y r hr p q hp hq v hv).exists_osBound
  have hY' : OsBound P (fun a => max (Y a) 0) s (C * r ^ (-α)) := by
    refine ⟨hY.1.max measurable_const, hY.2.1, hY.2.2.1, ?_⟩
    calc (∫⁻ a, ENNReal.ofReal (Real.exp (((C * r ^ (-α))⁻¹ * max (max (Y a) 0) 0) ^ s)) ∂P)
        = ∫⁻ a, ENNReal.ofReal (Real.exp (((C * r ^ (-α))⁻¹ * max (Y a) 0) ^ s)) ∂P := by
          simp only [max_eq_left (le_max_right _ (0 : ℝ))]
      _ ≤ 2 := hY.2.2.2
  have hZ := (hY'.sq fun a => le_max_right _ _).const_mul (by positivity : (0 : ℝ) < Λ / 2)
  have hθ : Λ / 2 * (C * r ^ (-α)) ^ 2 = Λ / 2 * C ^ 2 * r ^ (-(2 * α)) := by
    rw [mul_pow, ← Real.rpow_natCast (r ^ (-α)), ← Real.rpow_mul hr0.le]
    push_cast
    ring_nf
  rw [hθ] at hZ
  refine hZ.of_le_ae (hmeasG.comp (measurable_const.prodMk measurable_id)) ?_
  filter_upwards [hspan, h44, hmask, hv, hJ.2.2, hXY,
    ae_corrector_ae_eq_correctedField_l417 hd hΛ hP S S c] with a hsa ha hm hva hJa hXa hGa
  obtain ⟨w, hw⟩ := hsa.2 c
  obtain ⟨-, -, -, h4, -⟩ := ha _ (hm y r hr0)
  obtain ⟨-, -, -, hqr, -⟩ := h4 p q (v a) hva
  obtain ⟨hint, -, heq⟩ := hqr w
  have hgap := J1Heat_sub_j1Functional_le a y hr0 p q (v a) w hint heq
  have hwG : w.grad =ᵐ[volume] fun x => c + (S.corrector c).grad a x := hw.trans hGa.symm
  have hI : ∫ x, heatKernel y r x * euclideanNorm ((v a).grad x - w.grad x) ^ 2 =
      ∫ x, heatKernel y r x * euclideanNorm ((v a).grad x - (c + (S.corrector c).grad a x)) ^ 2 :=
    integral_congr_ae (hwG.mono fun x hx => by simp only [hx])
  have hI0 : 0 ≤ ∫ x, heatKernel y r x *
      euclideanNorm ((v a).grad x - (c + (S.corrector c).grad a x)) ^ 2 :=
    integral_nonneg fun x => mul_nonneg (heatKernel_nonneg y r x) (sq_nonneg _)
  have hYa : Y a = Real.sqrt (∫ x, heatKernel y r x *
      euclideanNorm ((v a).grad x - (c + (S.corrector c).grad a x)) ^ 2) := hXa.symm
  have hsq : (max (Y a) 0) ^ 2 = ∫ x, heatKernel y r x *
      euclideanNorm ((v a).grad x - (c + (S.corrector c).grad a x)) ^ 2 := by
    rw [hYa, max_eq_left (Real.sqrt_nonneg _), Real.sq_sqrt hI0]
  have hgap' : trialGapOf J S a y r p q ≤ Λ / 2 * (max (Y a) 0) ^ 2 := by
    unfold trialGapOf
    rw [hJa, hsq, ← hI, ← j1Functional_congr_ae a _ p q hw]
    exact hgap
  show max (trialGapOf J S a y r p q) 0 ≤ Λ / 2 * (max (Y a) 0) ^ 2
  exact max_le hgap' (by positivity)

end QSH
