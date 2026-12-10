import QuantitativeStochasticHomogenization.Ch05.Sec05.Lemma536Pointwise
import QuantitativeStochasticHomogenization.Ch05.Sec05.Lemma536Flux
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectorHeatCalculus
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma414Bound
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Liouville

/-!
# Lemma 5.36: the split (5.131)–(5.134)

Armstrong–Kuusi–Mourrat, Section 5.5, proof of Lemma 5.36. On the event where the gradients of
`A₁` are the corrected fields with finite Gaussian energy, `e + ∇φ_e` is the corrected field
`G e`, and the heat calculus of `φ_e` holds, for every centre `x`:

* `e + ∇(φ_e ∗ Φ_r)(x) = ∫ Φ_{x,r} (e + ∇φ_e)` (`lemma536Pairing_eq`), so the pairing of (5.130)
  is the integral of a jointly measurable function of `(a, x)`;
* with `u ∈ A₁`, `∇u = e + ∇φ_e`, the defect `|∫ Φ_{x,r} a∇u - (ā + b_r(x)) ∫ Φ_{x,r} ∇u|` is at
  most `‖∇u‖_{L²(Φ_{x,r})} H_r(x)` (`HarmonicA1.euclideanNorm_flux_sub_le_coarseFluxDefect`, the
  definition (5.64) of `H_r`);
* `∫ ∇ψ · ∫ Φ_{x,r} a∇u dx = 0` by (5.133), so
  `|pairing| ≤ ∫ |∇ψ(x)| N(x) H_r(x) dx` (`abs_lemma536Pairing_le`).
-/

open MeasureTheory Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-! ## The flux defect bounds every normalized element of `A₁` -/

/-- The set defining `H_r(z)` is bounded above by `Λ + |A + b_r(z)|`. -/
theorem bddAbove_coarseFluxDefect_set (hΛ0 : 0 ≤ Λ) (a : CoefficientField d Λ) (A : Mat d)
    (z : Vec d) {r : ℝ} (hr : 0 < r) :
    BddAbove {e : ℝ | ∃ w : HarmonicA1 a,
      Integrable (fun x => heatKernel z r x * euclideanNorm (w.grad x) ^ 2) ∧
      Real.sqrt (∫ x, heatKernel z r x * euclideanNorm (w.grad x) ^ 2) ≤ 1 ∧
      e = euclideanNorm
        ((∫ x, heatKernel z r x • (a x).mulVec (w.grad x)) -
          (A + coarsenedCoefficient a A z r).mulVec (∫ x, heatKernel z r x • w.grad x))} := by
  set M := A + coarsenedCoefficient a A z r with hM
  refine ⟨Λ + Real.sqrt (∑ i, ∑ j, M i j ^ 2), ?_⟩
  rintro _ ⟨w, hint, hE, rfl⟩
  have hX := (euclideanNorm_integral_heatKernel_smul_mulVec_le a hΛ0 z hr
    w.aemeasurable_grad hint).trans (mul_le_mul_of_nonneg_left hE hΛ0)
  have hv := (euclideanNorm_integral_heatKernel_smul_le_sqrt z hr w.aemeasurable_grad
    hint).trans hE
  have hMv := (euclideanNorm_mulVec_le M (∫ x, heatKernel z r x • w.grad x)).trans
    (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _))
  have h1 := euclideanNorm_sub_le (∫ x, heatKernel z r x • (a x).mulVec (w.grad x))
    (M.mulVec (∫ x, heatKernel z r x • w.grad x))
  linarith

/-- **The definition (5.64) of `H_r`**: for every `u ∈ A₁`,
`|∫ Φ_{z,r} a∇u - (A + b_r(z)) ∫ Φ_{z,r} ∇u| ≤ ‖∇u‖_{L²(Φ_{z,r})} H_r(z)`. If the norm is
positive, `u/‖∇u‖_{L²(Φ_{z,r})}` is in the set defining `H_r(z)`; otherwise `∇u = 0` almost
everywhere. -/
theorem HarmonicA1.euclideanNorm_flux_sub_le_coarseFluxDefect (hΛ : 1 ≤ Λ)
    {a : CoefficientField d Λ} (A : Mat d) (u : HarmonicA1 a) (z : Vec d) {r : ℝ} (hr : 0 < r) :
    euclideanNorm ((∫ y, heatKernel z r y • (a y).mulVec (u.grad y)) -
        (A + coarsenedCoefficient a A z r).mulVec (∫ y, heatKernel z r y • u.grad y)) ≤
      Real.sqrt (∫ y, heatKernel z r y * euclideanSq (u.grad y)) * coarseFluxDefect a A z r := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hint := u.integrable_heatKernel_mul_euclideanSq_grad hΛ z hr
  set M := A + coarsenedCoefficient a A z r with hM
  set E := ∫ y, heatKernel z r y * euclideanSq (u.grad y) with hE
  have hE0 : 0 ≤ E :=
    integral_nonneg fun y => mul_nonneg (heatKernel_nonneg z r y) (euclideanSq_nonneg _)
  rcases hE0.lt_or_eq with hpos | hzero
  · set s := Real.sqrt E with hs
    have hs0 : 0 < s := Real.sqrt_pos.mpr hpos
    have hss : s ^ 2 = E := Real.sq_sqrt hE0
    set w := u.smul s⁻¹ with hw
    have hsq : ∀ y, heatKernel z r y * euclideanNorm (w.grad y) ^ 2 =
        (s⁻¹) ^ 2 * (heatKernel z r y * euclideanSq (u.grad y)) := fun y => by
      rw [hw, HarmonicA1.smul_grad, euclideanNorm_smul_eq_abs_mul, mul_pow, sq_abs,
        euclideanNorm_sq]
      ring
    have hwint : Integrable (fun y => heatKernel z r y * euclideanNorm (w.grad y) ^ 2) := by
      simp only [hsq]
      exact hint.const_mul _
    have hwE : Real.sqrt (∫ y, heatKernel z r y * euclideanNorm (w.grad y) ^ 2) ≤ 1 := by
      simp only [hsq]
      rw [integral_const_mul, ← hE, inv_pow, hss, inv_mul_cancel₀ hpos.ne', Real.sqrt_one]
    have hmem : euclideanNorm ((∫ y, heatKernel z r y • (a y).mulVec (w.grad y)) -
        M.mulVec (∫ y, heatKernel z r y • w.grad y)) ≤ coarseFluxDefect a A z r :=
      le_csSup (bddAbove_coarseFluxDefect_set hΛ0 a A z hr) ⟨w, hwint, hwE, rfl⟩
    have h1 : (∫ y, heatKernel z r y • (a y).mulVec (w.grad y)) =
        s⁻¹ • ∫ y, heatKernel z r y • (a y).mulVec (u.grad y) := by
      rw [← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hw, HarmonicA1.smul_grad, Matrix.mulVec_smul]
      rw [smul_comm]
    have h2 : (∫ y, heatKernel z r y • w.grad y) = s⁻¹ • ∫ y, heatKernel z r y • u.grad y := by
      rw [← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only [hw, HarmonicA1.smul_grad]
      rw [smul_comm]
    rw [h1, h2, Matrix.mulVec_smul, ← smul_sub, euclideanNorm_smul_eq_abs_mul,
      abs_of_pos (inv_pos.mpr hs0)] at hmem
    have := mul_le_mul_of_nonneg_left hmem hs0.le
    rwa [← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul] at this
  · have hae : (fun y => heatKernel z r y * euclideanSq (u.grad y)) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun y => mul_nonneg (heatKernel_nonneg z r y)
        (euclideanSq_nonneg _)) hint).mp hzero.symm
    have hg : ∀ᵐ y, u.grad y = 0 := hae.mono fun y hy => by
      have hy' : euclideanSq (u.grad y) = 0 :=
        (mul_eq_zero.mp hy).resolve_left (heatKernel_pos z hr y).ne'
      exact eq_zero_of_euclideanSq_le_zero hy'.le
    have h1 : (∫ y, heatKernel z r y • (a y).mulVec (u.grad y)) = 0 := by
      rw [← integral_zero (Vec d) (Vec d)]
      exact integral_congr_ae (hg.mono fun y hy => by simp [hy])
    have h2 : (∫ y, heatKernel z r y • u.grad y) = 0 := by
      rw [← integral_zero (Vec d) (Vec d)]
      exact integral_congr_ae (hg.mono fun y hy => by simp [hy])
    rw [h1, h2, ← hzero, Real.sqrt_zero, zero_mul]
    simp [euclideanNorm, euclideanSq, dot]

/-! ## The versions of `N(x)`, of the heat-averaged flux and of the heat-averaged gradient -/

/-- `∫ Φ_{x,r} v = v`. -/
theorem integral_heatKernel_smul_const (x : Vec d) {r : ℝ} (hr : 0 < r) (v : Vec d) :
    ∫ y, heatKernel x r y • v = v := by
  rw [integral_smul_const, integral_heatKernel x hr, one_smul]

section Versions

variable {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P) (e : Vec d) (r : ℝ)

/-- The version `√(∑ eᵢeⱼ ∫ Φ_{x,r} Wᵢ·Wⱼ)` of `N(x)`. -/
def lemma536NormVersion (x : Vec d) (a : CoefficientField d Λ) : ℝ :=
  Real.sqrt (gramEnergyAt S x r a e)

/-- The version `∑ eᵢ ∫ Φ_{x,r} ã Wᵢ` of `∫ Φ_{x,r} a(e + ∇φ_e)`. -/
def lemma536FluxVersion (x : Vec d) (a : CoefficientField d Λ) : Vec d :=
  ∑ i, e i • columnFlux S x r a i

/-- The version `∑ eᵢ ∫ Φ_{x,r} Wᵢ` of `∫ Φ_{x,r} (e + ∇φ_e)`. -/
def lemma536AverageVersion (x : Vec d) (a : CoefficientField d Λ) : Vec d :=
  ∑ i, e i • columnAverage S x r a i

theorem measurable_lemma536NormVersion_uncurry :
    Measurable fun w : CoefficientField d Λ × Vec d => lemma536NormVersion S e r w.2 w.1 :=
  Real.continuous_sqrt.measurable.comp (measurable_gramEnergyAt_uncurry S r e)

theorem measurable_lemma536FluxVersion_uncurry :
    Measurable fun w : CoefficientField d Λ × Vec d => lemma536FluxVersion S e r w.2 w.1 :=
  Finset.measurable_fun_sum _ fun i _ => by
    have h := (measurable_columnFlux_uncurry S r i).const_smul (e i)
    exact h

theorem measurable_lemma536AverageVersion_uncurry :
    Measurable fun w : CoefficientField d Λ × Vec d => lemma536AverageVersion S e r w.2 w.1 :=
  Finset.measurable_fun_sum _ fun i _ => by
    have h := (measurable_columnAverage_uncurry S r i).const_smul (e i)
    exact h

theorem measurable_mulVec_version_uncurry (A : Mat d) :
    Measurable fun w : CoefficientField d Λ × Vec d =>
      (A + coarsenedCoefficientVersion S A w.2 r w.1).mulVec
        (lemma536AverageVersion S e r w.2 w.1) := by
  refine measurable_pi_iff.mpr fun i => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply]
  exact Finset.measurable_fun_sum _ fun j _ =>
    (measurable_const.add (measurable_coarsenedCoefficientVersion_uncurry S A r i j)).mul
      (measurable_pi_iff.mp (measurable_lemma536AverageVersion_uncurry S e r) j)

/-- The event of the split: (4.12), the Gaussian energy of the corrected fields,
`e + ∇φ_e = G e` and the heat calculus of `φ_e`. -/
structure Lemma536Event (a : CoefficientField d Λ) : Prop where
  corrected : GradientsOfA1AreCorrected S a
  energy : ∀ (i : Fin d) (z : Vec d) (r : ℝ), 0 < r →
    Integrable (fun x => heatKernel z r x *
      euclideanSq (unitVector i + (S.corrector (unitVector i)).grad a x))
  field : (fun y => e + (S.corrector e).grad a y) =ᵐ[volume] correctedField S a e
  heat : HeatCalculusData ((S.corrector e).potential a) ((S.corrector e).grad a)

theorem ae_lemma536Event (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P) :
    ∀ᵐ a ∂P, Lemma536Event S e a := by
  filter_upwards [ae_gradientsOfA1AreCorrected_of_liouville firstOrderLiouville_printed hd hΛ hP S,
    hasGaussianCorrectorEnergy_of_lawHypotheses hd hΛ hP S,
    ae_corrector_ae_eq_correctedField_l417 hd hΛ hP S S e,
    Corrector.ae_heatCalculusData hΛ.le (S.corrector e)] with a h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

variable {S e r} {a : CoefficientField d Λ}

theorem Lemma536Event.normVersion_eq (h : Lemma536Event S e a) (hr : 0 < r) (x : Vec d) :
    lemma536NormVersion S e r x a = lemma536Norm S e x r a := by
  unfold lemma536NormVersion lemma536Norm
  rw [← integral_heatKernel_mul_euclideanSq_correctedField S x hr (fun i => h.energy i x r hr) e]
  congr 1
  refine integral_congr_ae (h.field.mono fun y hy => ?_)
  simp only at hy
  simp only [euclideanNorm_sq, hy]

theorem Lemma536Event.coarseFluxDefect_eq (h : Lemma536Event S e a) (hr : 0 < r) (A : Mat d)
    (x : Vec d) : coarseFluxDefect a A x r = coarseFluxDefectVersion S A x r a :=
  coarseFluxDefect_eq_version S A x hr (fun i => h.energy i x r hr) h.corrected

/-- **The pairing of (5.130) as the integral of the versions.** -/
theorem Lemma536Event.lemma536Pairing_eq (h : Lemma536Event S e a) (hr : 0 < r)
    (ψ : Vec d → ℝ) :
    lemma536Pairing S e r ψ a = ∫ x, dot (gradient ψ x)
      ((S.homogenized + coarsenedCoefficientVersion S S.homogenized x r a).mulVec
        (lemma536AverageVersion S e r x a)) := by
  have hv : ∀ x, e + gradient (fun x' => ∫ y, heatKernel x' r y * (S.corrector e).potential a y) x =
      lemma536AverageVersion S e r x a := fun x => by
    have hint := fun i => h.energy i x r hr
    have hsm : (fun x' => ∫ y, heatKernel x' r y * (S.corrector e).potential a y) =
        heatSmooth (r ^ 2) ((S.corrector e).potential a) :=
      funext fun x' => integral_heatKernel_mul_eq_heatSmooth x' r _
    rw [hsm, h.heat.gradient_heatAverage hr x]
    have hg := h.heat.integrable_heatKernel_smul_grad x hr
    have hc : Integrable fun y => heatKernel x r y • e :=
      (integrable_heatKernel x hr).smul_const e
    calc e + ∫ y, heatKernel x r y • (S.corrector e).grad a y
        = ∫ y, heatKernel x r y • (e + (S.corrector e).grad a y) := by
          simp only [smul_add]
          rw [integral_add hc hg, integral_heatKernel_smul_const x hr e]
      _ = ∫ y, heatKernel x r y • correctedField S a e y :=
          integral_congr_ae (h.field.mono fun y hy => by simp only at hy ⊢; rw [hy])
      _ = _ := integral_heatKernel_smul_correctedField S x hr hint e
  have hb : ∀ x, coarsenedCoefficient a S.homogenized x r =
      coarsenedCoefficientVersion S S.homogenized x r a := fun x =>
    coarsenedCoefficient_eq_version S S.homogenized x hr (fun i => h.energy i x r hr) h.corrected
  unfold lemma536Pairing
  simp only [hv, hb]

/-- **(5.131)–(5.134) on the event**: `|pairing| ≤ ∫ |∇ψ(x)| N(x) H_r(x) dx`, with the versions of
`N` and `H_r`, if `(1 + ‖x‖)^{-(d+1)} N(x)` is integrable. -/
theorem Lemma536Event.abs_lemma536Pairing_le (hΛ : 1 < Λ) (h : Lemma536Event S e a) (hr : 0 < r)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ) {K : ℝ} (hK : DecaysAtInfinity ψ K) {Cb : ℝ}
    (hCb : ∀ x, coarseFluxDefect a S.homogenized x r ≤ Cb)
    (hN : Integrable fun x => lemma536Weight x * lemma536NormVersion S e r x a) :
    |lemma536Pairing S e r ψ a| ≤ ∫ x, euclideanNorm (gradient ψ x) *
      (lemma536NormVersion S e r x a * coarseFluxDefectVersion S S.homogenized x r a) := by
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨u, hu⟩ := h.corrected.2 e
  have hint := fun x => fun i => h.energy i x r hr
  rw [h.lemma536Pairing_eq hr ψ]
  set A := S.homogenized with hA
  -- the versions at every centre
  have hFl : ∀ x, (∫ y, heatKernel x r y • (a y).mulVec (u.grad y)) =
      lemma536FluxVersion S e r x a := fun x => by
    rw [lemma536FluxVersion, ← integral_heatKernel_smul_flux_correctedField S x hr (hint x) e]
    exact integral_congr_ae (hu.mono fun y hy => by simp only [hy])
  have hAv : ∀ x, (∫ y, heatKernel x r y • u.grad y) = lemma536AverageVersion S e r x a :=
    fun x => by
      rw [lemma536AverageVersion, ← integral_heatKernel_smul_correctedField S x hr (hint x) e]
      exact integral_congr_ae (hu.mono fun y hy => by simp only [hy])
  have hEn : ∀ x, Real.sqrt (∫ y, heatKernel x r y * euclideanSq (u.grad y)) =
      lemma536NormVersion S e r x a := fun x => by
    rw [lemma536NormVersion,
      ← integral_heatKernel_mul_euclideanSq_correctedField S x hr (hint x) e]
    congr 1
    exact integral_congr_ae (hu.mono fun y hy => by simp only [hy])
  have hdef : ∀ x, euclideanNorm (lemma536FluxVersion S e r x a -
      (A + coarsenedCoefficientVersion S A x r a).mulVec (lemma536AverageVersion S e r x a)) ≤
      lemma536NormVersion S e r x a * coarseFluxDefectVersion S A x r a := fun x => by
    have := u.euclideanNorm_flux_sub_le_coarseFluxDefect hΛ.le A x hr
    rwa [hFl, hAv, hEn, coarsenedCoefficient_eq_version S A x hr (hint x) h.corrected,
      h.coarseFluxDefect_eq hr A x] at this
  have hFlb : ∀ x, euclideanNorm (lemma536FluxVersion S e r x a) ≤
      Λ * lemma536NormVersion S e r x a := fun x => by
    have h2 : Integrable fun y => heatKernel x r y * euclideanNorm (u.grad y) ^ 2 := by
      simpa only [euclideanNorm_sq] using u.integrable_heatKernel_mul_euclideanSq_grad hΛ.le x hr
    have := euclideanNorm_integral_heatKernel_smul_mulVec_le a hΛ0 x hr u.aemeasurable_grad h2
    simp only [euclideanNorm_sq] at this
    rwa [hFl, hEn] at this
  -- measurability in the centre
  have hFlm : Measurable fun x => lemma536FluxVersion S e r x a :=
    by simpa only [Function.comp_def] using
      (measurable_lemma536FluxVersion_uncurry S e r).comp (measurable_prodMk_left (x := a))
  have hNm : Measurable fun x => lemma536NormVersion S e r x a :=
    by simpa only [Function.comp_def] using
      (measurable_lemma536NormVersion_uncurry S e r).comp (measurable_prodMk_left (x := a))
  have hHm : Measurable fun x => coarseFluxDefectVersion S A x r a :=
    by simpa only [Function.comp_def] using
      (measurable_coarseFluxDefectVersion_uncurry S A r).comp (measurable_prodMk_left (x := a))
  have hMm : Measurable fun x =>
      (A + coarsenedCoefficientVersion S A x r a).mulVec (lemma536AverageVersion S e r x a) :=
    by simpa only [Function.comp_def] using
      (measurable_mulVec_version_uncurry S e r A).comp (measurable_prodMk_left (x := a))
  have hgc := continuous_gradient_of_contDiff hψ
  obtain ⟨B, hB0, hB⟩ := hK.exists_gradient_le hψ
  -- (5.133)
  have hF : Integrable fun x => lemma536Weight x *
      euclideanNorm (∫ y, heatKernel x r y • (a y).mulVec (u.grad y)) := by
    simp only [hFl]
    refine (hN.const_mul Λ).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact integrable_lemma536Weight.aestronglyMeasurable.mul
        (continuous_euclideanNorm'.measurable.comp hFlm).aestronglyMeasurable
    · have hw := lemma536Weight_pos x
      have h0 : 0 ≤ lemma536Weight x * euclideanNorm (lemma536FluxVersion S e r x a) :=
        mul_nonneg hw.le (Real.sqrt_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      calc lemma536Weight x * euclideanNorm (lemma536FluxVersion S e r x a)
          ≤ lemma536Weight x * (Λ * lemma536NormVersion S e r x a) :=
            mul_le_mul_of_nonneg_left (hFlb x) hw.le
        _ = Λ * (lemma536Weight x * lemma536NormVersion S e r x a) := by ring
  obtain ⟨h1i, h10⟩ := u.integral_dot_gradient_heat_average_flux_eq_zero hΛ.le hr hψ hK hF
  simp only [hFl] at h1i h10
  -- the defect term
  set D : Vec d → ℝ := fun x => dot (gradient ψ x) (lemma536FluxVersion S e r x a -
    (A + coarsenedCoefficientVersion S A x r a).mulVec (lemma536AverageVersion S e r x a))
    with hD
  have hDb : ∀ x, |D x| ≤ euclideanNorm (gradient ψ x) *
      (lemma536NormVersion S e r x a * coarseFluxDefectVersion S A x r a) := fun x =>
    (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left (hdef x) (Real.sqrt_nonneg _))
  have hR : Integrable fun x => euclideanNorm (gradient ψ x) *
      (lemma536NormVersion S e r x a * coarseFluxDefectVersion S A x r a) := by
    refine (hN.const_mul (B * Cb)).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (continuous_euclideanNorm'.comp hgc).aestronglyMeasurable.mul
        (hNm.mul hHm).aestronglyMeasurable
    · have hH0 := coarseFluxDefectVersion_nonneg S A x r a
      have hHC : coarseFluxDefectVersion S A x r a ≤ Cb := by
        rw [← h.coarseFluxDefect_eq hr A x]
        exact hCb x
      have hN0 : 0 ≤ lemma536NormVersion S e r x a := Real.sqrt_nonneg _
      have hg0 : 0 ≤ euclideanNorm (gradient ψ x) := Real.sqrt_nonneg _
      have hw := lemma536Weight_pos x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hg0 (mul_nonneg hN0 hH0))]
      calc euclideanNorm (gradient ψ x) *
            (lemma536NormVersion S e r x a * coarseFluxDefectVersion S A x r a)
          ≤ (B * lemma536Weight x) * (lemma536NormVersion S e r x a * Cb) :=
            mul_le_mul (hB x) (mul_le_mul_of_nonneg_left hHC hN0) (by positivity)
              (by positivity)
        _ = B * Cb * (lemma536Weight x * lemma536NormVersion S e r x a) := by ring
  have hDi : Integrable D :=
    hR.mono' (aemeasurable_dot hgc.measurable.aemeasurable
      (hFlm.sub hMm).aemeasurable).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hDb x)
  -- the split
  have hsplit : ∀ x, dot (gradient ψ x)
      ((A + coarsenedCoefficientVersion S A x r a).mulVec (lemma536AverageVersion S e r x a)) =
      dot (gradient ψ x) (lemma536FluxVersion S e r x a) - D x := fun x => by
    simp only [hD, dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  simp only [hsplit]
  rw [integral_sub h1i hDi, h10, zero_sub, abs_neg]
  exact abs_integral_le_integral_abs.trans (integral_mono hDi.abs hR hDb)

end Versions

end QSH
