import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma416Steps
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorGradAeEq
import QuantitativeStochasticHomogenization.Ch05.Sec04.UniformGaussianInputsHolds
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevLinearEstimates
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestFiniteBallProof
import QuantitativeStochasticHomogenization.Ch04.Sec04.SlopeEstimatesFromLinear
import QuantitativeStochasticHomogenization.Ch04.Sec04.FiniteBallObservationAbsorption

/-!
# The (4.27) identity and the energy (3.87) of the corrected fields

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Sections 4.2–4.3. Two facts used by the proof of Lemma 4.13 (Steps 3 and 4) and by Lemma 4.17.
They depend on nothing from Lemmas 4.14–4.17, so they are stated here, before Lemma 4.14, which
uses Lemma 4.13.

* `IsJ1Maximizer.integral_heatKernel_smul_grad_eq`: by the polarization (4.16) with `p' = 0` and
  `q' = eᵢ`, `eᵢ·∫ Φ_{x,r} ∇v(p, q) = J₁(p, q + eᵢ) − J₁(p, q) − J₁(0, eᵢ)`, and by the homogeneity
  `J₁(t p, t q) = t² J₁(p, q)` with `t = ½` this is
  `4 (J₁(p/2, (q + eᵢ)/2) − J₁(p/2, q/2) − J₁(0, eᵢ/2))`, the `i`-th entry of `polarizationVector`.
* `lemma_4_17_corrected_energy`: (3.87), (3.103) and the minimal scale give `X = O_s(C)` with,
  almost surely, `‖G_ξ‖_{L²(Φ_{x,r})} ≤ X |ξ|` for every `r ≥ 1` and every `ξ`
  (`X = (Λ + 2C)^{1/2} 𝒴_{sd/2}(x)^{d/2}`), with the helpers `sqrt_pow_eq_rpow_l417`,
  `sqrt_max_div_pow_le_l417`, `sqrt_integral_correctedField_le_l417` ((3.103) in norm form) and
  `ae_correctedField_ae_eq_l417` (the corrected fields of two data agree).
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

section Polarization

variable {P : Measure (CoefficientField d Λ)} {S : HomogenizationData P}
  {a : CoefficientField d Λ}

/-- **(4.16) with `p' = 0`, `q' = eᵢ`, at the slopes `(p/2, q/2)`**: the averaged gradient of a
maximizer of `J₁(Φ_{x,r}, p, q)` is integrable and equals the polarization vector
`4 (J₁(p/2, (q + eᵢ)/2) − J₁(p/2, q/2) − J₁(0, eᵢ/2))`. -/
theorem IsJ1Maximizer.integral_heatKernel_smul_grad_eq {x : Vec d} {r : ℝ} {p q : Vec d}
    {v : HarmonicA1 a} (hv : IsJ1Maximizer a (heatKernel x r) p q v) (hS : J1Structure S a)
    (hΨ : J1Mask S a (heatKernel x r)) :
    Integrable (fun y => heatKernel x r y • v.grad y) ∧
      (∫ y, heatKernel x r y • v.grad y) = polarizationVector a x r p q := by
  have key : ∀ i : Fin d, Integrable (fun y => heatKernel x r y * v.grad y i) ∧
      ∫ y, heatKernel x r y * v.grad y i =
        J1 a (heatKernel x r) p (q + unitVector i) - J1 a (heatKernel x r) p q -
          J1 a (heatKernel x r) 0 (unitVector i) := by
    intro i
    obtain ⟨hi, he⟩ := hv.J1_add_add hS hΨ 0 (unitVector i)
    have hpt : (fun y => heatKernel x r y * dot (-(a y).mulVec 0 + unitVector i) (v.grad y)) =
        fun y => heatKernel x r y * v.grad y i := by
      funext y
      simp [dot, unitVector, Pi.single_apply]
    rw [hpt] at hi he
    rw [add_zero] at he
    exact ⟨hi, by linarith⟩
  have hint : Integrable (fun y => heatKernel x r y • v.grad y) :=
    Integrable.of_eval fun i => by simpa only [Pi.smul_apply, smul_eq_mul] using (key i).1
  refine ⟨hint, funext fun i => ?_⟩
  rw [eval_integral (fun j => hint.eval j) i]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [(key i).2]
  have h1 := hS.J1_smul_smul hΨ (1 / 2) p (q + unitVector i)
  have h2 := hS.J1_smul_smul hΨ (1 / 2) p q
  have h3 := hS.J1_smul_smul hΨ (1 / 2) 0 (unitVector i)
  rw [smul_zero] at h3
  simp only [polarizationVector, J1Heat]
  rw [h1, h2, h3]
  ring

end Polarization

section Deterministic

variable {P : Measure (CoefficientField d Λ)}

/-- `√(m^d) = m^{d/2}` for `m ≥ 0`. -/
theorem sqrt_pow_eq_rpow_l417 {m : ℝ} (hm : 0 ≤ m) : Real.sqrt (m ^ d) = m ^ ((d : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hm]
  congr 1
  ring

/-- The factor `(max(𝒴, r)/r)^{d/2}` is at most `𝒴^{d/2}` when `r, 𝒴 ≥ 1`. -/
theorem sqrt_max_div_pow_le_l417 {Y₀ r : ℝ} (hY : 1 ≤ Y₀) (hr : 1 ≤ r) :
    Real.sqrt ((max Y₀ r / r) ^ d) ≤ Y₀ ^ ((d : ℝ) / 2) := by
  have hr0 : 0 < r := by linarith
  have hm : 0 ≤ max Y₀ r / r := div_nonneg (by positivity) hr0.le
  rw [sqrt_pow_eq_rpow_l417 hm]
  refine Real.rpow_le_rpow hm ?_ (by positivity)
  rw [div_le_iff₀ hr0]
  refine max_le ?_ ?_ <;> nlinarith

/-- **(3.103) in norm form**: under (3.101)–(3.103) above `Y₀ ≥ 1`, for every `r > 0`, the
Gaussian energy of `G_ξ` is finite and `‖G_ξ‖ ≤ (Λ + 2C)^{1/2} (max(Y₀, r)/r)^{d/2} |ξ|`. -/
theorem sqrt_integral_correctedField_le_l417 (S : HomogenizationData P)
    (a : CoefficientField d Λ) (x : Vec d) {Y₀ CY μ : ℝ} (hΛ : 0 ≤ Λ) (hY₁ : 1 ≤ Y₀)
    (hCY : 0 ≤ CY) (hμ : 0 ≤ μ) (hA : HomogenizedMatrixBounds S.homogenized Λ)
    (hb : ∀ ρ : ℝ, Y₀ ≤ ρ →
      GaussianAverageBounds a S.homogenized (correctedField S a) x ρ (CY * ρ ^ (-μ)))
    (ξ : Vec d) {r : ℝ} (hr : 0 < r) :
    (Integrable fun z => heatKernel x r z * euclideanNorm (correctedField S a ξ z) ^ 2) ∧
      Real.sqrt (∫ z, heatKernel x r z * euclideanNorm (correctedField S a ξ z) ^ 2) ≤
        Real.sqrt (Λ + 2 * CY) * Real.sqrt ((max Y₀ r / r) ^ d) * euclideanNorm ξ := by
  obtain ⟨hi, hle⟩ := integral_heatKernel_mul_euclideanSq_correctedField_le S a x hY₁ hCY hμ hA
    hb ξ hr
  simp only [← euclideanNorm_sq] at hi hle
  refine ⟨hi, ?_⟩
  have hm : 0 ≤ (max Y₀ r / r) ^ d := pow_nonneg (div_nonneg (by positivity) hr.le) d
  calc Real.sqrt (∫ z, heatKernel x r z * euclideanNorm (correctedField S a ξ z) ^ 2)
      ≤ Real.sqrt ((max Y₀ r / r) ^ d * ((Λ + 2 * CY) * euclideanNorm ξ ^ 2)) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt (Λ + 2 * CY) * Real.sqrt ((max Y₀ r / r) ^ d) * euclideanNorm ξ := by
        rw [Real.sqrt_mul hm, Real.sqrt_mul (by linarith), Real.sqrt_sq (euclideanNorm_nonneg ξ)]
        ring

end Deterministic

/-- The corrected fields of two homogenization data agree almost everywhere, almost surely, at
every slope (uniqueness of corrector gradients, `Corrector.ae_grad_eq`). -/
theorem ae_correctedField_ae_eq_l417 (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S S' : HomogenizationData P) :
    ∀ᵐ a ∂P, ∀ ξ : Vec d, correctedField S a ξ =ᵐ[volume] correctedField S' a ξ := by
  have h : ∀ᵐ a ∂P, ∀ i : Fin d,
      (S.corrector (unitVector i)).grad a =ᵐ[volume] (S'.corrector (unitVector i)).grad a :=
    ae_all_iff.mpr fun i => Corrector.ae_grad_eq hd hΛ.le hP _ _
  filter_upwards [h] with a ha ξ
  have h' : ∀ᵐ y ∂(volume : Measure (Vec d)), ∀ i : Fin d,
      (S.corrector (unitVector i)).grad a y = (S'.corrector (unitVector i)).grad a y :=
    ae_all_iff.mpr ha
  filter_upwards [h'] with y hy
  simp only [correctedField, correctedCoordinate, hy]

/-- **The energy of the corrected fields** ((3.87), (3.103) and the minimal scale): there is
`X = O_s(C)` with, almost surely, `‖G_ξ‖_{L²(Φ_{x,r})} ≤ X |ξ|` for every `r ≥ 1` and every `ξ`
(`X = (Λ + 2C)^{1/2} 𝒴_{sd/2}(x)^{d/2}`). -/
theorem lemma_4_17_corrected_energy (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) (x : Vec d), ∃ X : CoefficientField d Λ → ℝ,
        OsBound P X s C ∧ (∀ a, 0 ≤ X a) ∧ ∀ᵐ a ∂P, ∀ r : ℝ, 1 ≤ r → ∀ ξ : Vec d,
          (Integrable fun y => heatKernel x r y * euclideanNorm (correctedField S a ξ y) ^ 2) ∧
          Real.sqrt (∫ y, heatKernel x r y * euclideanNorm (correctedField S a ξ y) ^ 2) ≤
            X a * euclideanNorm ξ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hsd0 : 0 < s * d / 2 := by positivity
  have hsd : s * d / 2 < d := by nlinarith
  obtain ⟨δ, μ, CY, -, -, hμ, hCY, hex⟩ := exists_isMinimalScale hd hΛ hsd0 hsd
  have hΛ0 : 0 ≤ Λ := by linarith
  have hsq : 0 < Real.sqrt (Λ + 2 * CY) := Real.sqrt_pos.mpr (by linarith)
  refine ⟨Real.sqrt (Λ + 2 * CY) * CY ^ ((d : ℝ) / 2), by positivity, ?_⟩
  intro P hP S x
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨S', Y, hY⟩ := hex P hP
  have h1 := (hY.osBound x).rpow (fun a => zero_le_one.trans (hY.one_le a x))
    (by positivity : (0 : ℝ) < d / 2)
  rw [show s * d / 2 / (d / 2) = s by field_simp] at h1
  refine ⟨fun a => Real.sqrt (Λ + 2 * CY) * Y a x ^ ((d : ℝ) / 2), h1.const_mul hsq,
    fun a => mul_nonneg hsq.le (Real.rpow_nonneg (zero_le_one.trans (hY.one_le a x)) _), ?_⟩
  have hA := S'.homogenizedMatrixBounds hΛ0
  filter_upwards [hY.prop321 x, ae_correctedField_ae_eq_l417 hd hΛ hP S S'] with a hb hGG r hr ξ
  obtain ⟨hi, hE⟩ := sqrt_integral_correctedField_le_l417 S' a x hΛ0 (hY.one_le a x) hCY.le hμ.le
    hA hb ξ (by linarith)
  have heq : (fun y => heatKernel x r y * euclideanNorm (correctedField S a ξ y) ^ 2) =ᵐ[volume]
      fun y => heatKernel x r y * euclideanNorm (correctedField S' a ξ y) ^ 2 := by
    filter_upwards [hGG ξ] with y hy
    rw [hy]
  refine ⟨hi.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq]
  refine hE.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sqrt_max_div_pow_le_l417 (hY.one_le a x) hr) hsq.le) (euclideanNorm_nonneg ξ))

end QSH
