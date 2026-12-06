import QuantitativeStochasticHomogenization.Ch04.Sec01.BaseExponent
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizationObjectivePair

/-!
# The inclusions (4.25) on the event of the Gaussian average bounds

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.1, (4.25): for `r ≥ 𝒴_s(x)`,
`{∇φ_ξ : |ξ| ≤ c} ⊆ ∇A₁(x, r) ⊆ {∇φ_ξ : |ξ| ≤ C}`,
where `A₁(x, r)` is the class of `w ∈ A₁` with Gaussian energy `‖∇w‖_{L²(Φ_{x,r})} ≤ 1`
(`gradA1Ball`) and `∇φ_ξ` stands for the corrected field `ξ + ∇φ_ξ`.

The event `r ≥ 𝒴_s(x)` enters through the Gaussian average bounds of Proposition 3.21 at `(x, r)`
(`GaussianAverageBounds`) with an error `ε ≤ 1/4`, and the structure (4.12) of `A₁`
(`GradientsOfA1AreCorrected`). The Gaussian energy of a corrected field is comparable to the
average `∫ Φ G ξ · a G ξ`, which the bounds place within `2ε|ξ|²` of `ξ·āξ`:
`|ξ|² ≤ ξ·āξ ≤ Λ|ξ|²` then gives `(1 - 2ε)|ξ|² ≤ Λ ∫ Φ |G ξ|²` for the upper inclusion and
`∫ Φ |G ξ|² ≤ (Λ + 2ε)|ξ|²` for the lower one.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The gradients of `A₁(x, r)`: the gradients of `w ∈ A₁` with Gaussian energy
`(∫ Φ_{x,r} |∇w|²)^{1/2} ≤ 1`. -/
def gradA1Ball (a : CoefficientField d Λ) (z : Vec d) (r : ℝ) : Set (Vec d → Vec d) :=
  {g | (∃ w : HarmonicA1 a, w.grad = g) ∧
    Integrable (fun x => heatKernel z r x * euclideanNorm (g x) ^ 2) ∧
    Real.sqrt (∫ x, heatKernel z r x * euclideanNorm (g x) ^ 2) ≤ 1}

section Inclusions

variable {P : Measure (CoefficientField d Λ)}

/-- The Gaussian energy of a corrected field is integrable and lies between the energy average
`∫ Φ G·aG` divided by `Λ` and that average. -/
theorem correctedField_energy_bounds (S : HomogenizationData P) (a : CoefficientField d Λ)
    {z : Vec d} {r ε : ℝ} (hr : 0 < r)
    (hbd : GaussianAverageBounds a S.homogenized (correctedField S a) z r ε) (ξ : Vec d) :
    Integrable (fun x => heatKernel z r x * euclideanNorm (correctedField S a ξ x) ^ 2) ∧
      (∫ x, heatKernel z r x * euclideanNorm (correctedField S a ξ x) ^ 2) ≤
        ∫ x, heatKernel z r x *
          dot (correctedField S a ξ x) ((a x).mulVec (correctedField S a ξ x)) ∧
      (∫ x, heatKernel z r x *
          dot (correctedField S a ξ x) ((a x).mulVec (correctedField S a ξ x))) ≤
        Λ * ∫ x, heatKernel z r x * euclideanNorm (correctedField S a ξ x) ^ 2 := by
  obtain ⟨h1, -, h3, -⟩ := hbd ξ
  set G := correctedField S a ξ with hG
  have hne : ∀ x, heatKernel z r x ≠ 0 := fun x => (heatKernel_pos_of_ne z hr.ne' x).ne'
  have hGm : AEStronglyMeasurable G volume := by
    have h := ((continuous_heatKernel_right z r).inv₀ hne).aestronglyMeasurable.smul
      h1.aestronglyMeasurable
    refine h.congr (Eventually.of_forall fun x => ?_)
    show (heatKernel z r x)⁻¹ • heatKernel z r x • G x = G x
    rw [smul_smul, inv_mul_cancel₀ (hne x), one_smul]
  have hcont : Continuous (euclideanNorm (d := d)) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  have hmeas : AEStronglyMeasurable
      (fun x => heatKernel z r x * euclideanNorm (G x) ^ 2) volume :=
    (continuous_heatKernel_right z r).aestronglyMeasurable.mul
      ((hcont.comp_aestronglyMeasurable hGm).pow 2)
  have hlow : ∀ x, euclideanNorm (G x) ^ 2 ≤ dot (G x) ((a x).mulVec (G x)) := fun x => by
    rw [BaseExponent.euclideanNorm_sq]
    exact (a.elliptic x (G x)).1
  have hup : ∀ x, dot (G x) ((a x).mulVec (G x)) ≤ Λ * euclideanNorm (G x) ^ 2 := fun x => by
    rw [BaseExponent.euclideanNorm_sq]
    exact (a.elliptic x (G x)).2
  have hΦ : ∀ x, 0 ≤ heatKernel z r x := fun x => heatKernel_nonneg z r x
  have hint : Integrable (fun x => heatKernel z r x * euclideanNorm (G x) ^ 2) := by
    refine h3.mono' hmeas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hΦ x) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hlow x) (hΦ x)
  refine ⟨hint, integral_mono hint h3 fun x => mul_le_mul_of_nonneg_left (hlow x) (hΦ x), ?_⟩
  rw [← integral_const_mul]
  refine integral_mono h3 (hint.const_mul Λ) fun x => ?_
  calc heatKernel z r x * dot (G x) ((a x).mulVec (G x))
      ≤ heatKernel z r x * (Λ * euclideanNorm (G x) ^ 2) :=
        mul_le_mul_of_nonneg_left (hup x) (hΦ x)
    _ = Λ * (heatKernel z r x * euclideanNorm (G x) ^ 2) := by ring

/-- **(4.25) on the event of the Gaussian average bounds.** If the bounds of Proposition 3.21 hold
at `(z, r)` with `ε ≤ 1/4` and the gradients of `A₁` are the corrected fields (4.12), then the
corrected fields with `|ξ| ≤ 1/(Λ + 1)` are gradients of `A₁(z, r)`, and every gradient of
`A₁(z, r)` is a corrected field with `|ξ| ≤ √(2Λ)`. -/
theorem gradA1Ball_inclusions (S : HomogenizationData P) (a : CoefficientField d Λ)
    (hcorr : GradientsOfA1AreCorrected S a) (hA : HomogenizedMatrixBounds S.homogenized Λ)
    (hΛ : 1 ≤ Λ) {z : Vec d} {r ε : ℝ} (hr : 0 < r) (hε : ε ≤ 1 / 4)
    (hbd : GaussianAverageBounds a S.homogenized (correctedField S a) z r ε) :
    (∀ ξ : Vec d, euclideanNorm ξ ≤ 1 / (Λ + 1) →
      ∃ g ∈ gradA1Ball a z r, g =ᵐ[volume] correctedField S a ξ) ∧
    (∀ g ∈ gradA1Ball a z r,
      ∃ ξ : Vec d, euclideanNorm ξ ≤ Real.sqrt (2 * Λ) ∧ g =ᵐ[volume] correctedField S a ξ) := by
  have hξ2 : ∀ ξ : Vec d, euclideanNorm ξ ^ 2 = euclideanSq ξ :=
    fun ξ => BaseExponent.euclideanNorm_sq ξ
  have hΛ0 : 0 < Λ + 1 := by linarith
  refine ⟨fun ξ hξ => ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hcorr.2 ξ
    obtain ⟨hint, hle, -⟩ := correctedField_energy_bounds S a hr hbd ξ
    obtain ⟨-, -, -, -, -, h3⟩ := hbd ξ
    have hAξ := (hA ξ).2
    have hn0 := BaseExponent.euclideanNorm_nonneg ξ
    have hc0 : 0 < 1 / (Λ + 1) := by positivity
    have hc1 : 1 / (Λ + 1) ≤ 1 := by
      rw [div_le_one hΛ0]
      linarith
    have hsq : euclideanNorm ξ ^ 2 ≤ (1 / (Λ + 1)) ^ 2 := pow_le_pow_left₀ hn0 hξ 2
    have hcc : (Λ + 1) * (1 / (Λ + 1)) ^ 2 = 1 / (Λ + 1) := by
      field_simp
    have h3' := (abs_le.mp h3).2
    have hcongr : ∫ x, heatKernel z r x * euclideanNorm (w.grad x) ^ 2 =
        ∫ x, heatKernel z r x * euclideanNorm (correctedField S a ξ x) ^ 2 :=
      integral_congr_ae (by filter_upwards [hw] with x hx; rw [hx])
    have hnn : 2 * ε * euclideanNorm ξ ^ 2 ≤ 1 / 2 * euclideanNorm ξ ^ 2 := by
      nlinarith [sq_nonneg (euclideanNorm ξ)]
    have hAξ' : dot ξ (S.homogenized.mulVec ξ) ≤ Λ * euclideanNorm ξ ^ 2 := by
      rw [hξ2]; exact hAξ
    have hξc : (Λ + 1) * euclideanNorm ξ ^ 2 ≤ 1 / (Λ + 1) := by
      rw [← hcc]
      exact mul_le_mul_of_nonneg_left hsq hΛ0.le
    have hE : ∫ x, heatKernel z r x * euclideanNorm (correctedField S a ξ x) ^ 2 ≤ 1 := by
      have hn0' := sq_nonneg (euclideanNorm ξ)
      nlinarith
    refine ⟨w.grad, ⟨⟨w, rfl⟩, hint.congr (by filter_upwards [hw] with x hx; rw [hx]), ?_⟩, hw⟩
    rw [hcongr]
    exact Real.sqrt_le_one.mpr hE
  · rintro g ⟨⟨w, rfl⟩, hint, hsq⟩
    obtain ⟨ξ, hξ⟩ := hcorr.1 w
    obtain ⟨-, hle, hup⟩ := correctedField_energy_bounds S a hr hbd ξ
    obtain ⟨-, -, -, -, -, h3⟩ := hbd ξ
    have hcongr : ∫ x, heatKernel z r x * euclideanNorm (w.grad x) ^ 2 =
        ∫ x, heatKernel z r x * euclideanNorm (correctedField S a ξ x) ^ 2 :=
      integral_congr_ae (by filter_upwards [hξ] with x hx; rw [hx])
    have hE : ∫ x, heatKernel z r x * euclideanNorm (correctedField S a ξ x) ^ 2 ≤ 1 := by
      rw [← hcongr]
      have := (Real.sqrt_le_iff.mp hsq).2
      linarith
    have hAξ := (hA ξ).1
    rw [← hξ2] at hAξ
    have h3' := (abs_le.mp h3).1
    have hn0 := sq_nonneg (euclideanNorm ξ)
    have hΛE := mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ Λ)
    have hnn : 2 * ε * euclideanNorm ξ ^ 2 ≤ 1 / 2 * euclideanNorm ξ ^ 2 := by
      nlinarith [sq_nonneg (euclideanNorm ξ)]
    have hbound : euclideanNorm ξ ^ 2 ≤ 2 * Λ := by
      nlinarith
    exact ⟨ξ, (le_abs_self _).trans (Real.abs_le_sqrt hbound), hξ⟩

end Inclusions

end QSH
