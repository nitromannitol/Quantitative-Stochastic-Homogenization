import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma417
import QuantitativeStochasticHomogenization.Ch04.Sec03.FluxAverageMeasurability
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectedSpanEnergy
import QuantitativeStochasticHomogenization.Ch04.Sec03.ImprovedAdditivity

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
that (4.66) needs for the masks `Φ_{x,r}`.

Then (4.66)-(4.67) (AKM 9579-9595): with `v_R` the maximizer at `Φ_{z,R}` and `v_y` those at
`Φ_{y,r}`, quadratic response and the semigroup property write the additivity defect as
`½ ∫ Φ_{z,ρ}(y) ‖∇v_R − ∇v_y‖²_{a,Φ_{y,r}} dy`, and the triangle inequality through `∇φ_{ξ*}`
bounds it by twice the trial gaps at `(z, R)` and at `(·, r)` averaged against `Φ_{z,ρ}`
(`additivityDefect_le_two_trialGaps`). With Lemma A.4 this is `Add(s/2, 2α)`
(`addEstimateAt_half_of_lemma_4_17`).
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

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
  rw [← heq]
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
    have hva : v a = ha.choose := by
      dsimp only [v]
      split_ifs
      rfl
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

/-- The parallelogram bound behind the triangle inequality of (4.66): if `(X + Y)·M(X + Y) ≥ 0`,
then `(X − Y)·M(X − Y) ≤ 2 X·MX + 2 Y·MY`. -/
theorem dot_sub_mulVec_sub_le_two (M : Mat d) (X Y : Vec d)
    (h : 0 ≤ dot (X + Y) (M.mulVec (X + Y))) :
    dot (X - Y) (M.mulVec (X - Y)) ≤ 2 * dot X (M.mulVec X) + 2 * dot Y (M.mulVec Y) := by
  simp only [dot_eq_dotProduct, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add,
    add_dotProduct, dotProduct_sub, sub_dotProduct] at h ⊢
  linarith

/-- **(4.66) and (4.67), pathwise** (AKM 9579-9595). Let `0 < r < R`, `ρ = √(R² − r²)`, `v_R` the
maximizer of `J₁(Φ_{z,R}, p, q)`, `v_y` a maximizer of `J₁(Φ_{y,r}, p, q)`, and `w ∈ A₁` (the
corrected affine function of slope `ξ*`). By the semigroup property and quadratic response (4.19)
at `v_y` with the competitor `v_R`, the additivity defect is
`Δ = ∫ Φ_{z,ρ} J₁(Φ_{·,r}) − J₁(Φ_{z,R}) = ½ ∫ Φ_{z,ρ}(y) ‖∇v_R − ∇v_y‖²_{a,Φ_{y,r}} dy ≥ 0` (4.67).
The triangle inequality (4.66) through `∇w`,
`½ ‖∇v_R − ∇v_y‖²_a ≤ ‖∇w − ∇v_R‖²_a + ‖∇w − ∇v_y‖²_a`, the semigroup property for the first term
and quadratic response at `v_R` and at `v_y` with the competitor `w` give
`Δ ≤ 2 (J₁(Φ_{z,R}) − (value of (4.8) at ∇w))₊ + 2 ∫ Φ_{z,ρ}(y) (J₁(Φ_{y,r}) − (value at ∇w))₊`.
(fill: the norms of (4.66) are the `a`-weighted ones, so that each square is a trial gap; the
`L²` norms of (4.59) are compared with them in `trialGapEstimateAt_of_lemma_4_17`.) -/
theorem additivityDefect_le_two_trialGaps (a : CoefficientField d Λ) (z : Vec d) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (p q : Vec d) (vR w : HarmonicA1 a)
    (hvR : IsJ1Maximizer a (heatKernel z R) p q vR)
    (hex : ∀ y, ∃ v : HarmonicA1 a, IsJ1Maximizer a (heatKernel y r) p q v)
    (hQR : ∀ (y : Vec d) (t : ℝ), 0 < t → ∀ v : HarmonicA1 a,
      IsJ1Maximizer a (heatKernel y t) p q v → ∀ w' : HarmonicA1 a,
      Integrable (fun x => heatKernel y t x *
        dot (w'.grad x - v.grad x) ((a x).mulVec (w'.grad x - v.grad x))) ∧
      Integrable (fun x => heatKernel y t x * j1Integrand a p q w'.grad x) ∧
      (1 / 2 : ℝ) * ∫ x, heatKernel y t x *
          dot (w'.grad x - v.grad x) ((a x).mulVec (w'.grad x - v.grad x)) =
        J1Heat a y t p q - j1Functional a (heatKernel y t) p q w'.grad)
    (hJ : AEStronglyMeasurable (fun y => J1Heat a y r p q) volume) :
    0 ≤ (∫ y, heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) y * J1Heat a y r p q) -
        J1Heat a z R p q ∧
      (∫ y, heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) y * J1Heat a y r p q) -
          J1Heat a z R p q ≤
        2 * max (J1Heat a z R p q - j1Functional a (heatKernel z R) p q w.grad) 0 +
          2 * ∫ y, heatKernel z (Real.sqrt (R ^ 2 - r ^ 2)) y *
            max (J1Heat a y r p q - j1Functional a (heatKernel y r) p q w.grad) 0 := by
  set ρ := Real.sqrt (R ^ 2 - r ^ 2) with hρdef
  have hρ : 0 < ρ := sqrt_sq_sub_sq_pos hrR hr.le
  have hR : 0 < R := hr.trans hrR
  choose v hv using hex
  -- quadratic response at the large scale, at the competitors `v_R` and `w`
  obtain ⟨-, hIR, -⟩ := hQR z R hR vR hvR vR
  obtain ⟨hIY, hIG, heqR⟩ := hQR z R hR vR hvR w
  -- the heat semigroup
  obtain ⟨-, hjRi, hjReq⟩ := integral_heatKernel_mul_eq_integral_integral z hr hrR hIR
  obtain ⟨-, hjGi, hjGeq⟩ := integral_heatKernel_mul_eq_integral_integral z hr hrR hIG
  obtain ⟨hYae, hQi, hQeq⟩ := integral_heatKernel_mul_eq_integral_integral z hr hrR hIY
  have hjRi' : Integrable fun y =>
      heatKernel z ρ y * j1Functional a (heatKernel y r) p q vR.grad := hjRi
  have hjGi' : Integrable fun y =>
      heatKernel z ρ y * j1Functional a (heatKernel y r) p q w.grad := hjGi
  have hjReq' : j1Functional a (heatKernel z R) p q vR.grad =
      ∫ y, heatKernel z ρ y * j1Functional a (heatKernel y r) p q vR.grad := hjReq
  have hvR' : j1Functional a (heatKernel z R) p q vR.grad = J1Heat a z R p q := hvR
  have hJb : ∀ y, 0 ≤ J1Heat a y r p q ∧ J1Heat a y r p q ≤ Λ * euclideanSq p + euclideanSq q :=
    fun y => J1Heat_nonneg_le a y hr p q
  have hJint : Integrable fun y => heatKernel z ρ y * J1Heat a y r p q :=
    (integrable_heatKernel z hρ).mul_bdd hJ (c := Λ * euclideanSq p + euclideanSq q)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hJb y).1]
        exact (hJb y).2)
  have hpos : ∀ x ξ : Vec d, 0 ≤ dot ξ ((a x).mulVec ξ) := fun x ξ =>
    (euclideanSq_nonneg ξ).trans (a.elliptic x ξ).1
  -- (4.67): the defect at each center is a nonnegative quadratic response
  have hA0 : ∀ y, 0 ≤ J1Heat a y r p q - j1Functional a (heatKernel y r) p q vR.grad := by
    intro y
    rw [← (hQR y r hr (v y) (hv y) vR).2.2]
    exact mul_nonneg (by norm_num)
      (integral_nonneg fun x => mul_nonneg (heatKernel_nonneg y r x) (hpos x _))
  -- (4.66): the triangle inequality through `∇w`, at almost every center
  have hpt : ∀ᵐ y, J1Heat a y r p q - j1Functional a (heatKernel y r) p q vR.grad ≤
      2 * (J1Heat a y r p q - j1Functional a (heatKernel y r) p q w.grad) +
        ∫ x, heatKernel y r x *
          dot (w.grad x - vR.grad x) ((a x).mulVec (w.grad x - vR.grad x)) := by
    filter_upwards [hYae] with y hYy
    obtain ⟨hAi, -, hAeq⟩ := hQR y r hr (v y) (hv y) vR
    obtain ⟨hBi, -, hBeq⟩ := hQR y r hr (v y) (hv y) w
    have hle : ∫ x, heatKernel y r x *
          dot (vR.grad x - (v y).grad x) ((a x).mulVec (vR.grad x - (v y).grad x)) ≤
        ∫ x, (2 * (heatKernel y r x *
          dot (w.grad x - (v y).grad x) ((a x).mulVec (w.grad x - (v y).grad x))) +
          2 * (heatKernel y r x *
            dot (w.grad x - vR.grad x) ((a x).mulVec (w.grad x - vR.grad x)))) := by
      refine integral_mono hAi ((hBi.const_mul 2).add (hYy.const_mul 2)) fun x => ?_
      have e : vR.grad x - (v y).grad x =
          (w.grad x - (v y).grad x) - (w.grad x - vR.grad x) := by abel
      have h2 := dot_sub_mulVec_sub_le_two (a x) (w.grad x - (v y).grad x)
        (w.grad x - vR.grad x) (hpos x _)
      rw [← e] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 (heatKernel_nonneg y r x)
      linarith
    rw [integral_add (hBi.const_mul 2) (hYy.const_mul 2), integral_const_mul,
      integral_const_mul] at hle
    linarith
  -- integration against `Φ_{z,ρ}`
  have hL : Integrable fun y => heatKernel z ρ y * J1Heat a y r p q -
      heatKernel z ρ y * j1Functional a (heatKernel y r) p q vR.grad := hJint.sub hjRi'
  have hG : Integrable fun y => heatKernel z ρ y * J1Heat a y r p q -
      heatKernel z ρ y * j1Functional a (heatKernel y r) p q w.grad := hJint.sub hjGi'
  have hRt : Integrable fun y => 2 * (heatKernel z ρ y * J1Heat a y r p q -
      heatKernel z ρ y * j1Functional a (heatKernel y r) p q w.grad) +
      heatKernel z ρ y * ∫ x, heatKernel y r x *
        dot (w.grad x - vR.grad x) ((a x).mulVec (w.grad x - vR.grad x)) :=
    (hG.const_mul 2).add hQi
  have hmono := integral_mono_ae hL hRt (by
    filter_upwards [hpt] with y hy
    have h3 := mul_le_mul_of_nonneg_left hy (heatKernel_nonneg z ρ y)
    linarith)
  have hL0 : 0 ≤ ∫ y, (heatKernel z ρ y * J1Heat a y r p q -
      heatKernel z ρ y * j1Functional a (heatKernel y r) p q vR.grad) := by
    refine integral_nonneg fun y => ?_
    have h3 := mul_nonneg (heatKernel_nonneg z ρ y) (hA0 y)
    show (0 : ℝ) ≤ _
    linarith
  have hLeq : ∫ y, (heatKernel z ρ y * J1Heat a y r p q -
      heatKernel z ρ y * j1Functional a (heatKernel y r) p q vR.grad) =
      (∫ y, heatKernel z ρ y * J1Heat a y r p q) - J1Heat a z R p q := by
    rw [integral_sub hJint hjRi', ← hjReq', hvR']
  have hReq : ∫ y, (2 * (heatKernel z ρ y * J1Heat a y r p q -
      heatKernel z ρ y * j1Functional a (heatKernel y r) p q w.grad) +
      heatKernel z ρ y * ∫ x, heatKernel y r x *
        dot (w.grad x - vR.grad x) ((a x).mulVec (w.grad x - vR.grad x))) =
      2 * (∫ y, (heatKernel z ρ y * J1Heat a y r p q -
        heatKernel z ρ y * j1Functional a (heatKernel y r) p q w.grad)) +
      2 * (J1Heat a z R p q - j1Functional a (heatKernel z R) p q w.grad) := by
    rw [integral_add (hG.const_mul 2) hQi, integral_const_mul, ← hQeq]
    linarith
  -- the positive parts
  have hmaxi : Integrable fun y => heatKernel z ρ y *
      max (J1Heat a y r p q - j1Functional a (heatKernel y r) p q w.grad) 0 := by
    have e : (fun y => heatKernel z ρ y *
        max (J1Heat a y r p q - j1Functional a (heatKernel y r) p q w.grad) 0) =
        fun y => max (heatKernel z ρ y * J1Heat a y r p q -
          heatKernel z ρ y * j1Functional a (heatKernel y r) p q w.grad) 0 := by
      funext y
      rw [mul_max_of_nonneg _ _ (heatKernel_nonneg z ρ y), mul_zero, mul_sub]
    rw [e]
    exact hG.pos_part
  have hGle : ∫ y, (heatKernel z ρ y * J1Heat a y r p q -
      heatKernel z ρ y * j1Functional a (heatKernel y r) p q w.grad) ≤
      ∫ y, heatKernel z ρ y *
        max (J1Heat a y r p q - j1Functional a (heatKernel y r) p q w.grad) 0 := by
    refine integral_mono hG hmaxi fun y => ?_
    have h3 := mul_le_mul_of_nonneg_left
      (le_max_left (J1Heat a y r p q - j1Functional a (heatKernel y r) p q w.grad) 0)
      (heatKernel_nonneg z ρ y)
    linarith
  have hmR := le_max_left (J1Heat a z R p q - j1Functional a (heatKernel z R) p q w.grad) 0
  constructor
  · linarith
  · linarith

/-- **`Add(s/2, 2α)` from Lemma 4.17** (AKM 9579-9595, (4.66)-(4.67)): under `Fluc(s, α)` with
constant `C_F`, for a bounded jointly measurable version `J` of `J₁` and homogenization data whose
corrected fields are almost surely the gradients of `A₁`, `Add(s/2, 2α)` holds with a constant
chosen before the law. The pathwise bound of the defect is `additivityDefect_le_two_trialGaps`;
the two trial gaps are `O_{s/2}(C r^{-2α})` by (4.59) (`trialGapEstimateAt_of_lemma_4_17`), the
one at scale `R > r` with `R^{-2α} ≤ r^{-2α}`, and the average over the centers by Lemma A.4
(`osBound_integral_heatKernel_mul`). -/
theorem addEstimateAt_half_of_lemma_4_17 (hd : 2 ≤ d) (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2) (hCF : 0 < CF) :
    ∃ D : ℝ, 0 < D ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, (∀ᵐ a ∂P, GradientsOfA1AreCorrected S a) →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        AddEstimateAt P J (s / 2) (2 * α) D := by
  obtain ⟨Cg, hCg, hTG⟩ := trialGapEstimateAt_of_lemma_4_17 hd hΛ hs0 hs2 hα0 hα hCF
  have hA1 : 1 * Cg ≤ averageConstant (s / 2) * Cg :=
    mul_le_mul_of_nonneg_right (one_le_averageConstant _) hCg.le
  refine ⟨2 * (2 : ℝ) ^ (s / 2)⁻¹ * (2 * Cg + 2 * (averageConstant (s / 2) * Cg)),
    mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos two_pos _)) (by linarith),
    fun P hP S hspan J hJ hF => ?_⟩
  have := hP.1
  intro z r R hr hrR p q hp hq
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hR0 : 0 < R := hr0.trans hrR
  obtain ⟨hm, hos⟩ := hTG P hP S hspan J hJ hF r hr p q hp hq
  obtain ⟨-, hosR⟩ := hTG P hP S hspan J hJ hF R (hr.trans hrR.le) p q hp hq
  set ρ := Real.sqrt (R ^ 2 - r ^ 2) with hρdef
  have hρ : 0 < ρ := sqrt_sq_sub_sq_pos hrR hr0.le
  have hJy : ∀ a : CoefficientField d Λ, Measurable fun y => J a y r p q := fun a =>
    (hJ.measurable_slice r p q).comp (measurable_const.prodMk measurable_id)
  have hint : ∀ a : CoefficientField d Λ,
      Integrable fun x => heatKernel z ρ x * J a x r p q := by
    intro a
    refine (integrable_heatKernel z hρ).mul_bdd (hJy a).aestronglyMeasurable
      (c := |Λ| + 1) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    exact hJ.2.1 a y r p q hp hq
  refine ⟨Eventually.of_forall hint, ?_⟩
  -- Lemma A.4 for the average of the trial gaps at scale `r`
  have hA4 := (osBound_integral_heatKernel_mul hm (fun y a => le_max_right _ _) hos z hρ).2
  have hRr : Cg * R ^ (-(2 * α)) ≤ Cg * r ^ (-(2 * α)) := by
    refine mul_le_mul_of_nonneg_left ?_ hCg.le
    rw [Real.rpow_neg hR0.le, Real.rpow_neg hr0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hr0 _)
      (Real.rpow_le_rpow hr0.le hrR.le (by positivity))
  have hB := osBound_add_le_sum (((hosR z).mono_scale hRr).const_mul two_pos)
    (hA4.const_mul two_pos)
  -- measurability of the additivity defect
  have hΦm : Measurable fun y : Vec d => heatKernel z ρ y :=
    ((continuous_heatKernel_uncurry ρ).comp (continuous_const.prodMk continuous_id)).measurable
  have hmR : Measurable fun a : CoefficientField d Λ => J a z R p q :=
    (hJ.measurable_slice R p q).comp (measurable_id.prodMk measurable_const)
  have hmI : Measurable fun a : CoefficientField d Λ =>
      ∫ x, heatKernel z ρ x * J a x r p q := by
    have hsm : StronglyMeasurable (Function.uncurry fun (a : CoefficientField d Λ) (x : Vec d) =>
        heatKernel z ρ x * J a x r p q) :=
      ((hΦm.comp measurable_snd).mul (hJ.measurable_slice r p q)).stronglyMeasurable
    exact hsm.integral_prod_right.measurable
  have hmY : Measurable fun a : CoefficientField d Λ =>
      |J a z R p q - ∫ x, heatKernel z ρ x * J a x r p q| :=
    continuous_abs.measurable.comp (hmR.sub hmI)
  refine (hB.mono_scale (le_of_eq (by ring))).of_le_ae hmY ?_
  have h44 := lemma_4_4 hd hΛ hP S
  have hmask := ae_j1Mask_heatKernel hd hΛ hP S
  filter_upwards [hspan, h44, hmask, hJ.2.2] with a hsa ha hma hJa
  obtain ⟨w, hw⟩ := hsa.2 (homogenizedSlope S.homogenized p q)
  have hTGeq : ∀ y t, trialGapOf J S a y t p q =
      J1Heat a y t p q - j1Functional a (heatKernel y t) p q w.grad := fun y t => by
    unfold trialGapOf
    rw [hJa, j1Functional_congr_ae a _ p q hw]
  obtain ⟨vR, hvR⟩ := (ha _ (hma z R hR0)).1 p q
  have hQR : ∀ (y : Vec d) (t : ℝ), 0 < t → ∀ v : HarmonicA1 a,
      IsJ1Maximizer a (heatKernel y t) p q v → ∀ w' : HarmonicA1 a,
      Integrable (fun x => heatKernel y t x *
        dot (w'.grad x - v.grad x) ((a x).mulVec (w'.grad x - v.grad x))) ∧
      Integrable (fun x => heatKernel y t x * j1Integrand a p q w'.grad x) ∧
      (1 / 2 : ℝ) * ∫ x, heatKernel y t x *
          dot (w'.grad x - v.grad x) ((a x).mulVec (w'.grad x - v.grad x)) =
        J1Heat a y t p q - j1Functional a (heatKernel y t) p q w'.grad := by
    intro y t ht v hv w'
    obtain ⟨-, -, -, h4, -⟩ := ha _ (hma y t ht)
    obtain ⟨-, -, -, hqr, -⟩ := h4 p q v hv
    exact hqr w'
  have hJya : AEStronglyMeasurable (fun y => J1Heat a y r p q) volume :=
    (hJy a).aestronglyMeasurable.congr (Eventually.of_forall fun y => hJa y r p q)
  obtain ⟨h0, h1⟩ := additivityDefect_le_two_trialGaps a z hr0 hrR p q vR w hvR
    (fun y => (ha _ (hma y r hr0)).1 p q) hQR hJya
  simp only [hTGeq, hJa]
  rw [abs_sub_comm, abs_of_nonneg h0]
  exact h1

end QSH
