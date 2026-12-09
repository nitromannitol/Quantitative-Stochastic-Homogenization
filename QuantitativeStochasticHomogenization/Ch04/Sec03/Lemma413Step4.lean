import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Step3

/-!
# Lemma 4.13, Step 4: (4.42), (4.43), (4.44)

Armstrong–Kuusi–Mourrat, Section 4.3, proof of Lemma 4.13, Step 4 (AKM 8944-8991): for `r ≥ r₀`,
`|a_{x,r} - ā| ≤ C r^{-α}` (4.42). With `φ_e = e + ∇φ_e`:

* (4.43), Lemma 3.23 ((3.106), (3.107)): `|E ∫ Φ_{x,r} (a - ā) φ_e| ≤ C exp(-c r²)`; in the library
  Lemma 3.23 is attached to the homogenization data as `ExpectedAveragesEstimateAt P S d C_E`
  (expectations of the averages of `φ_e` and `a φ_e` within `C_E r^{-d}` of `e` and `ā e`);
* (4.44): `|E ∫ Φ_{x,r} (a - a_{x,r}) φ_e| ≤ C r^{-α}`, from (4.40) on `{r ≥ 𝒴}` (where
  `‖φ_e‖_{L²(Φ_{x,r})} ≤ C`) and from (3.87), (4.24) and Lemma A.3 on `{r < 𝒴}`
  (`norm_expected_commutator_le_l413`);
* the triangle inequality, (4.43), (4.44) and (3.106) give (4.42) (`lemma_4_13_step_4`).
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

open BaseExponent

variable {d : ℕ} {Λ : ℝ}

/-- The factor `1 + 2 ⌈1/s⌉!` bounding `E[X] / θ` for `X = O_s(θ)`, `X ≥ 0`. -/
def osMomentFactor_l413 (s : ℝ) : ℝ := 1 + 2 * ((Nat.ceil s⁻¹).factorial : ℝ)

theorem osMomentFactor_l413_pos (s : ℝ) : 0 < osMomentFactor_l413 s := by
  unfold osMomentFactor_l413
  positivity

/-- **The triangle inequality of Step 4**: `a_{x,r} e - ā e` is
`(E[∫ a φ_e] - ā e) - (E[∫ a φ_e] - a_{x,r} E[∫ φ_e]) - a_{x,r} (E[∫ φ_e] - e)`. -/
theorem norm_mulVec_sub_le_of_expectations_l413 {M A : Mat d} {e EG EF : Vec d} {K₀ η κ : ℝ}
    (hK₀ : 0 ≤ K₀) (hM : ∀ v : Vec d, euclideanNorm (M.mulVec v) ≤ K₀ * euclideanNorm v)
    (hG : euclideanNorm (EG - e) ≤ η) (hF : euclideanNorm (EF - A.mulVec e) ≤ η)
    (hc : euclideanNorm (EF - M.mulVec EG) ≤ κ) :
    euclideanNorm (M.mulVec e - A.mulVec e) ≤ (K₀ + 1) * η + κ := by
  have h : M.mulVec e - A.mulVec e =
      (EF - A.mulVec e) - (EF - M.mulVec EG) - M.mulVec (EG - e) := by
    rw [Matrix.mulVec_sub]
    abel
  rw [h]
  have h1 := euclideanNorm_sub_le_l413 ((EF - A.mulVec e) - (EF - M.mulVec EG))
    (M.mulVec (EG - e))
  have h2 := euclideanNorm_sub_le_l413 (EF - A.mulVec e) (EF - M.mulVec EG)
  have h3 := hM (EG - e)
  have h4 := mul_le_mul_of_nonneg_left hG hK₀
  linarith

theorem correctedField_smul_l413 {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)
    (a : CoefficientField d Λ) (t : ℝ) (ξ x : Vec d) :
    correctedField S a (t • ξ) x = t • correctedField S a ξ x := by
  simp only [correctedField, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, mul_smul]

/-- ROUTE DEVIATION (replaced citation, rework pending: lc-chk3 qa-225e RQ1): the print reads this
bound off Lemma 3.17, (3.86), at the scale `𝒴(x)` (AKM 8957-8960); here it is read off Proposition
3.21.

**`‖e + ∇φ_e‖_{L²(Φ_{z,r})} ≤ C` above the scale** (the bound of (3.86) used in Step 4), read off
the energy bound of Proposition 3.21 at `(z, r)` with `ε ≤ 1/4`:
`∫ Φ |φ_e|² ≤ ∫ Φ φ_e·aφ_e ≤ e·āe + 2ε ≤ Λ + 1/2` for `|e| = 1`. -/
theorem integral_heatKernel_mul_sq_correctedField_le_l413 {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) {a : CoefficientField d Λ} {z : Vec d} {r ε : ℝ}
    (hA : HomogenizedMatrixBounds S.homogenized Λ) (hε : ε ≤ 1 / 4)
    (hbd : GaussianAverageBounds a S.homogenized (correctedField S a) z r ε) {e : Vec d}
    (he : euclideanNorm e = 1)
    (hG2 : Integrable (fun x => heatKernel z r x * euclideanNorm (correctedField S a e x) ^ 2)) :
    ∫ x, heatKernel z r x * euclideanNorm (correctedField S a e x) ^ 2 ≤ Λ + 1 / 2 := by
  obtain ⟨-, -, h3, -, -, h6⟩ := hbd e
  have hmono : ∫ x, heatKernel z r x * euclideanNorm (correctedField S a e x) ^ 2 ≤
      ∫ x, heatKernel z r x * dot (correctedField S a e x)
        ((a.field x).mulVec (correctedField S a e x)) :=
    integral_mono hG2 h3 fun x => mul_le_mul_of_nonneg_left
      (by rw [euclideanNorm_sq]; exact (a.elliptic x _).1) (heatKernel_nonneg z r x)
  have he2 : euclideanSq e = 1 := by rw [← euclideanNorm_sq, he]; norm_num
  have hAe := (hA e).2
  rw [he2] at hAe
  rw [he] at h6
  simp only [one_pow, mul_one] at h6
  have := (abs_le.mp h6).2
  linarith

variable {P : Measure (CoefficientField d Λ)}

/-- **The pointwise bound behind (4.44)**, at one coefficient field: the commutator
`∫ Φ_{z,r} (a - M) φ_e` is at most `√(2Λ) Z` when the energy bound of Proposition 3.21 holds at
`(z, r)` (then `φ_e/√(2Λ) ∈ A₁(z, r)` and (4.40) applies), and at most `(Λ + K₀) X` otherwise, where
`‖φ_e‖_{L²(Φ_{z,r})} ≤ X` (3.87) and the indicator `I` is one. -/
theorem pointwise_commutator_le_l413 (S : HomogenizationData P)
    (hA : HomogenizedMatrixBounds S.homogenized Λ) (hΛ : 1 ≤ Λ) (z : Vec d) {r : ℝ}
    (hr0 : 0 < r) {M : Mat d} {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hM : ∀ v : Vec d, euclideanNorm (M.mulVec v) ≤ K₀ * euclideanNorm v)
    {e : Vec d} (he : euclideanNorm e = 1) {a : CoefficientField d Λ}
    (hena : ∀ (i : Fin d) (z : Vec d) (r : ℝ), 0 < r → Integrable (fun x => heatKernel z r x *
      euclideanSq (unitVector i + (S.corrector (unitVector i)).grad a x)))
    (hca : GradientsOfA1AreCorrected S a) {Za : ℝ}
    (hZa : ∀ w : HarmonicA1 a,
      Integrable (fun x => heatKernel z r x * euclideanNorm (w.grad x) ^ 2) →
      Real.sqrt (∫ x, heatKernel z r x * euclideanNorm (w.grad x) ^ 2) ≤ 1 →
      euclideanNorm (∫ x, heatKernel z r x • ((a x - M).mulVec (w.grad x))) ≤ Za)
    {Ya ε : ℝ} (hYa : Ya ≤ r → GaussianAverageBounds a S.homogenized (correctedField S a) z r ε)
    (hε : ε ≤ 1 / 4) {Xa : ℝ}
    (hXa : Integrable (fun y => heatKernel z r y * euclideanNorm (correctedField S a e y) ^ 2) ∧
      Real.sqrt (∫ y, heatKernel z r y * euclideanNorm (correctedField S a e y) ^ 2) ≤
        Xa * euclideanNorm e)
    (hZ0 : 0 ≤ Za) (hX0 : 0 ≤ Xa) {Ia : ℝ} (hIa : 0 ≤ Ia) (hI1 : r < Ya → Ia = 1) :
    euclideanNorm (fluxAverage S a z r e - M.mulVec (gradientAverage S a z r e)) ≤
      Real.sqrt (2 * Λ) * Za + (Λ + K₀) * (Xa * Ia) := by
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hsq : 0 < Real.sqrt (2 * Λ) := Real.sqrt_pos.mpr (by positivity)
  have hint := fun i => hena i z r hr0
  have h0 := heatKernel_nonneg z r
  have hΦ := integrable_heatKernel z hr0
  have hm : AEMeasurable (correctedField S a e) volume :=
    (measurable_correctedField_apply S a e).aemeasurable
  have hG2 := integrable_heatKernel_mul_euclideanSq_correctedField S z hr0 hint e
  have hGn2 : Integrable
      (fun x => heatKernel z r x * euclideanNorm (correctedField S a e x) ^ 2) := by
    simpa only [euclideanNorm_sq] using hG2
  have h1 := integrable_mask_smul h0 hΦ hm hG2
  have h2 := integrable_mask_smul h0 hΦ (aemeasurable_mulVec a hm)
    (integrable_mask_mul_euclideanSq_mulVec a h0 hΦ hm hG2)
  have hVeq : fluxAverage S a z r e - M.mulVec (gradientAverage S a z r e) =
      ∫ x, heatKernel z r x • ((a x - M).mulVec (correctedField S a e x)) :=
    (integral_heatKernel_smul_sub_mulVec_l413 M h1 h2).symm
  rw [hVeq]
  have hXI0 : 0 ≤ (Λ + K₀) * (Xa * Ia) := mul_nonneg (by linarith) (mul_nonneg hX0 hIa)
  by_cases hgd : Ya ≤ r
  · have hEg := integral_heatKernel_mul_sq_correctedField_le_l413 S hA hε (hYa hgd) he hGn2
    set t : ℝ := (Real.sqrt (2 * Λ))⁻¹ with ht
    have ht0 : 0 < t := inv_pos.mpr hsq
    obtain ⟨w, hw⟩ := hca.2 (t • e)
    have hwg : ∀ᵐ x ∂(volume : Measure (Vec d)), w.grad x = t • correctedField S a e x :=
      hw.mono fun x hx => by rw [hx, correctedField_smul_l413]
    have hEw : (fun x => heatKernel z r x * euclideanNorm (w.grad x) ^ 2) =ᵐ[volume]
        fun x => t ^ 2 * (heatKernel z r x * euclideanNorm (correctedField S a e x) ^ 2) :=
      hwg.mono fun x hx => by
        simp only
        rw [hx, euclideanNorm_smul, abs_of_pos ht0]
        ring
    have hintw := (hGn2.const_mul (t ^ 2)).congr hEw.symm
    have ht2 : t ^ 2 = (2 * Λ)⁻¹ := by rw [ht, inv_pow, Real.sq_sqrt (by positivity)]
    have hEw1 : Real.sqrt (∫ x, heatKernel z r x * euclideanNorm (w.grad x) ^ 2) ≤ 1 := by
      rw [integral_congr_ae hEw, integral_const_mul, ht2]
      refine Real.sqrt_le_one.mpr ?_
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    have hZw := hZa w hintw hEw1
    have hscale : (∫ x, heatKernel z r x • ((a x - M).mulVec (w.grad x))) =
        t • ∫ x, heatKernel z r x • ((a x - M).mulVec (correctedField S a e x)) := by
      rw [← integral_smul]
      refine integral_congr_ae (hwg.mono fun x hx => ?_)
      simp only
      rw [hx, Matrix.mulVec_smul, smul_comm]
    rw [hscale, euclideanNorm_smul, abs_of_pos ht0] at hZw
    have hst : Real.sqrt (2 * Λ) * t = 1 := mul_inv_cancel₀ hsq.ne'
    calc euclideanNorm (∫ x, heatKernel z r x • ((a x - M).mulVec (correctedField S a e x)))
        = Real.sqrt (2 * Λ) * (t * euclideanNorm (∫ x, heatKernel z r x •
            ((a x - M).mulVec (correctedField S a e x)))) := by rw [← mul_assoc, hst, one_mul]
      _ ≤ Real.sqrt (2 * Λ) * Za := mul_le_mul_of_nonneg_left hZw hsq.le
      _ ≤ _ := le_add_of_nonneg_right hXI0
  · have hI := hI1 (not_le.mp hgd)
    obtain ⟨hXi, hXb⟩ := hXa
    rw [he, mul_one] at hXb
    have := norm_integral_commutator_le_l413 a hΛ0.le hK₀ hM z hr0 hm hXi hXb
    rw [hI, mul_one]
    have hs : 0 ≤ Real.sqrt (2 * Λ) * Za := mul_nonneg hsq.le hZ0
    linarith

/-- **(4.44) at one direction** (AKM 8957-8982): `|E ∫ Φ_{z,r} (a - M) φ_e| ≤ C r^{-α}`, where
`|M v| ≤ K₀ |v|` and (4.40) holds for `M` with the bound `Z = O_s(θ_Z)`. On `{𝒴 ≤ r}` the field
`φ_e / √(2Λ)` is in `A₁(z, r)` (energy bound above the scale), so the commutator is at most
`√(2Λ) Z`; on `{r < 𝒴}` it is at most `(Λ + K₀) ‖φ_e‖_{L²(Φ)} ≤ (Λ + K₀) X` with `X = O_{s₁}(C₁)`
(3.87), and `X 1{r ≤ 𝒴}` is `O(C₁ (θ_Y/r)^t)` by (4.24) and Lemma A.3 (`OsBound.mul`). -/
theorem norm_expected_commutator_le_l413 [IsProbabilityMeasure P] (S : HomogenizationData P)
    (hen : HasGaussianCorrectorEnergy S) (hcorr : ∀ᵐ a ∂P, GradientsOfA1AreCorrected S a)
    (hA : HomogenizedMatrixBounds S.homogenized Λ) (hΛ : 1 ≤ Λ) (z : Vec d) {r : ℝ}
    (hr : 1 ≤ r) {M : Mat d} {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hM : ∀ v : Vec d, euclideanNorm (M.mulVec v) ≤ K₀ * euclideanNorm v)
    {e : Vec d} (he : euclideanNorm e = 1)
    (hGi : Integrable (fun a => gradientAverage S a z r e) P)
    (hFi : Integrable (fun a => fluxAverage S a z r e) P)
    {Z : CoefficientField d Λ → ℝ} {s θZ : ℝ} (hZ : OsBound P Z s θZ) (hZ0 : ∀ a, 0 ≤ Z a)
    (hZw : ∀ᵐ a ∂P, ∀ w : HarmonicA1 a,
      Integrable (fun x => heatKernel z r x * euclideanNorm (w.grad x) ^ 2) →
      Real.sqrt (∫ x, heatKernel z r x * euclideanNorm (w.grad x) ^ 2) ≤ 1 →
      euclideanNorm (∫ x, heatKernel z r x • ((a x - M).mulVec (w.grad x))) ≤ Z a)
    {Y : CoefficientField d Λ → ℝ} {s₂ θY t ε : ℝ} (hY : OsBound P Y s₂ θY)
    (hY0 : ∀ a, 0 ≤ Y a) (ht : 0 < t) (hε : ε ≤ 1 / 4)
    (hYg : ∀ᵐ a ∂P, Y a ≤ r → GaussianAverageBounds a S.homogenized (correctedField S a) z r ε)
    {X : CoefficientField d Λ → ℝ} {s₁ C₁ : ℝ} (hX : OsBound P X s₁ C₁) (hX0 : ∀ a, 0 ≤ X a)
    (hXe : ∀ᵐ a ∂P,
      Integrable (fun y => heatKernel z r y * euclideanNorm (correctedField S a e y) ^ 2) ∧
      Real.sqrt (∫ y, heatKernel z r y * euclideanNorm (correctedField S a e y) ^ 2) ≤
        X a * euclideanNorm e) :
    euclideanNorm ((∫ a, fluxAverage S a z r e ∂P) -
        M.mulVec (∫ a, gradientAverage S a z r e ∂P)) ≤
      Real.sqrt d * (Real.sqrt (2 * Λ) * (θZ * osMomentFactor_l413 s) +
        (Λ + K₀) * (C₁ * (θY / r) ^ t * osMomentFactor_l413 (s₁ * (s₂ / t) / (s₁ + s₂ / t)))) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hsq : 0 < Real.sqrt (2 * Λ) := Real.sqrt_pos.mpr (by positivity)
  have hI0 : ∀ a, 0 ≤ Set.indicator {a | r ≤ Y a} (fun _ => (1 : ℝ)) a :=
    fun a => Set.indicator_nonneg (fun _ _ => zero_le_one) a
  have hind := hY.indicator_le_of hY0 hr0 ht
  have hXI := hX.mul hind hX0 hI0
  have hXI0 : ∀ a, 0 ≤ X a * Set.indicator {a | r ≤ Y a} (fun _ => (1 : ℝ)) a :=
    fun a => mul_nonneg (hX0 a) (hI0 a)
  have hZint : Integrable Z P := hZ.integrable_of_nonneg hZ0
  have hXIint : Integrable (fun a => X a * Set.indicator {a | r ≤ Y a} (fun _ => (1 : ℝ)) a) P :=
    hXI.integrable_of_nonneg hXI0
  have hBint : Integrable (fun a => Real.sqrt (2 * Λ) * Z a +
      (Λ + K₀) * (X a * Set.indicator {a | r ≤ Y a} (fun _ => (1 : ℝ)) a)) P :=
    (hZint.const_mul _).add (hXIint.const_mul _)
  set L : Vec d →L[ℝ] Vec d := LinearMap.toContinuousLinearMap (Matrix.mulVecLin M) with hL
  have hLx : ∀ v, L v = M.mulVec v := fun v => rfl
  have hGM : Integrable (fun a => M.mulVec (gradientAverage S a z r e)) P :=
    L.integrable_comp hGi
  have hVint : Integrable (fun a => fluxAverage S a z r e -
      M.mulVec (gradientAverage S a z r e)) P := hFi.sub hGM
  have hEV : (∫ a, (fluxAverage S a z r e - M.mulVec (gradientAverage S a z r e)) ∂P) =
      (∫ a, fluxAverage S a z r e ∂P) - M.mulVec (∫ a, gradientAverage S a z r e ∂P) := by
    rw [integral_sub hFi hGM]
    congr 1
    simpa only [hLx] using L.integral_comp_comm hGi
  -- the pointwise bound on the two events
  have hpt : ∀ᵐ a ∂P,
      euclideanNorm (fluxAverage S a z r e - M.mulVec (gradientAverage S a z r e)) ≤
        Real.sqrt (2 * Λ) * Z a +
          (Λ + K₀) * (X a * Set.indicator {a | r ≤ Y a} (fun _ => (1 : ℝ)) a) := by
    filter_upwards [hen, hcorr, hZw, hYg, hXe] with a hena hca hZa hYa hXa
    exact pointwise_commutator_le_l413 S hA hΛ z hr0 hK₀ hM he hena hca hZa hYa hε hXa
      (hZ0 a) (hX0 a) (hI0 a)
      (fun h => Set.indicator_of_mem (show a ∈ {a | r ≤ Y a} from h.le) _)
  have hVn : Integrable (fun a => euclideanNorm (fluxAverage S a z r e -
      M.mulVec (gradientAverage S a z r e))) P := by
    refine hBint.mono' (continuous_euclideanNorm.comp_aestronglyMeasurable
      hVint.aestronglyMeasurable) ?_
    filter_upwards [hpt] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg _)]
    exact ha
  have hJ : euclideanNorm (fun k => ∫ a, (fluxAverage S a z r e -
      M.mulVec (gradientAverage S a z r e)) k ∂P) ≤ Real.sqrt d * ∫ a, euclideanNorm
        (fluxAverage S a z r e - M.mulVec (gradientAverage S a z r e)) ∂P :=
    euclideanNorm_integral_le (fun k => hVint.eval k) hVn
  have hcomp : (fun k => ∫ a, (fluxAverage S a z r e -
      M.mulVec (gradientAverage S a z r e)) k ∂P) =
      ∫ a, (fluxAverage S a z r e - M.mulVec (gradientAverage S a z r e)) ∂P := by
    funext k
    exact (eval_integral (fun j => hVint.eval j) k).symm
  rw [hcomp, hEV] at hJ
  refine hJ.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have h1 := hZ.integral_le_of_nonneg hZ0
  have h2 := hXI.integral_le_of_nonneg hXI0
  calc ∫ a, euclideanNorm (fluxAverage S a z r e - M.mulVec (gradientAverage S a z r e)) ∂P
      ≤ ∫ a, (Real.sqrt (2 * Λ) * Z a +
          (Λ + K₀) * (X a * Set.indicator {a | r ≤ Y a} (fun _ => (1 : ℝ)) a)) ∂P :=
        integral_mono_ae hVn hBint hpt
    _ = Real.sqrt (2 * Λ) * ∫ a, Z a ∂P + (Λ + K₀) *
          ∫ a, X a * Set.indicator {a | r ≤ Y a} (fun _ => (1 : ℝ)) a ∂P := by
        rw [integral_add (hZint.const_mul _) (hXIint.const_mul _), integral_const_mul,
          integral_const_mul]
    _ ≤ _ := by
        unfold osMomentFactor_l413
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hsq.le)
          (mul_le_mul_of_nonneg_left h2 (by linarith))

/-- **Lemma 4.13, Step 4, (4.42)** (AKM 8944-8991): if (4.44) holds in every direction `eᵢ` with
constant `κ`, then `|(a_{z,r} - ā) v| ≤ √d ((K₀ + 1) C_E + κ) r^{-α} |v|`, by the triangle inequality
and the expectations of Lemma 3.23 ((4.43), (3.106), in the form `ExpectedAveragesEstimateAt` at the
rate `r^{-d} ≤ r^{-α}`, `α ≤ d`).

FORM (checked lc-chk3, qa-225e RQ2): (4.43) is Lemma 3.23 for the correctors; the library's
`lemma_3_23` carries its own homogenization data (`∃ S`), so it is used in the form
`ExpectedAveragesEstimateAt P S d C_E` at the `S` of `UniformGaussianInputs` (same periodization
argument, polynomial error `r^{-d}` in place of `exp(-cr²)`); the print uses it only as
`≤ C r^{-α}`, AKM 8978-8985. -/
theorem lemma_4_13_step_4 (S : HomogenizationData P) {CE : ℝ} (hCE : 0 ≤ CE)
    (hEA : ExpectedAveragesEstimateAt P S d CE) {α : ℝ} (hαd : α ≤ d) (z : Vec d) {r : ℝ}
    (hr : 1 ≤ r) {M : Mat d} {K₀ κ : ℝ} (hK₀ : 0 ≤ K₀) (hκ : 0 ≤ κ)
    (hM : ∀ v : Vec d, euclideanNorm (M.mulVec v) ≤ K₀ * euclideanNorm v)
    (h44 : ∀ i : Fin d, euclideanNorm ((∫ a, fluxAverage S a z r (unitVector i) ∂P) -
      M.mulVec (∫ a, gradientAverage S a z r (unitVector i) ∂P)) ≤ κ * r ^ (-α))
    (v : Vec d) :
    euclideanNorm ((M - S.homogenized).mulVec v) ≤
      Real.sqrt d * (((K₀ + 1) * CE + κ) * r ^ (-α)) * euclideanNorm v := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hρ : r ^ (-(d : ℝ)) ≤ r ^ (-α) :=
    Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  have hδ : 0 ≤ ((K₀ + 1) * CE + κ) * r ^ (-α) :=
    mul_nonneg (add_nonneg (mul_nonneg (by linarith) hCE) hκ) (Real.rpow_nonneg hr0.le _)
  refine euclideanNorm_sub_mulVec_le_of_columns hδ (fun i => ?_) v
  obtain ⟨-, -, -, hG, hF, -⟩ := hEA z r hr (unitVector i)
  rw [euclideanNorm_unitVector, mul_one] at hG hF
  have hG' : euclideanNorm ((∫ a, gradientAverage S a z r (unitVector i) ∂P) - unitVector i) ≤
      CE * r ^ (-α) := hG.trans (mul_le_mul_of_nonneg_left hρ hCE)
  have hF' : euclideanNorm ((∫ a, fluxAverage S a z r (unitVector i) ∂P) -
      S.homogenized.mulVec (unitVector i)) ≤ CE * r ^ (-α) :=
    hF.trans (mul_le_mul_of_nonneg_left hρ hCE)
  have := norm_mulVec_sub_le_of_expectations_l413 hK₀ hM hG' hF' (h44 i)
  calc _ ≤ (K₀ + 1) * (CE * r ^ (-α)) + κ * r ^ (-α) := this
    _ = ((K₀ + 1) * CE + κ) * r ^ (-α) := by ring

end QSH
