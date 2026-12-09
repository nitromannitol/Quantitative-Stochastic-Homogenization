import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenProved
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorIdentification
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevLinearEstimates

/-!
# Gaussian flux averages for a given corrector

The matched commutator and linear estimates yield the sharp flux average
bound. Corrector uniqueness transfers the bound to the given first-order
corrector.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- First-order correctors of the same slope have the same gradient almost everywhere. -/
theorem Corrector.ae_grad_eq {d : ℕ} {K : ℝ} (hd : 2 ≤ d) (hK : 1 ≤ K)
    {P : Measure (CoefficientField d K)} (hP : LawHypotheses P)
    {e : Vec d} (φ ψ : Corrector P e) :
    ∀ᵐ a ∂P, φ.grad a =ᵐ[volume] ψ.grad a := by
  obtain ⟨κ, C, hκ, hC, hpk⟩ := exists_highContrastCorrectorPackage d hd
  obtain ⟨pk⟩ := hpk K hK P hP
  filter_upwards [ae_dilated_eq_highContrast hP hd hκ hC.le pk φ,
    ae_dilated_eq_highContrast hP hd hκ hC.le pk ψ] with a hφ hψ
  have hq : Measure.QuasiMeasurePreserving (fun x : Vec d => (2 : ℝ)⁻¹ • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero two_ne_zero)
  filter_upwards [hq.ae (hφ.2.2.trans hψ.2.2.symm)] with x hx
  simpa only [dilatedGradient, smul_inv_smul₀ (two_ne_zero' ℝ)] using hx

/-- The Gaussian flux bound at the exponent `d/2` holds for the given corrector. -/
theorem exists_corrector_flux_gaussian_average_bound (d : ℕ) (hd : 2 ≤ d)
    (K s : ℝ) (hK : 1 < K) (hs : 0 < s) (hs₂ : s < 2) :
    ∃ C > 0, ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∃ A : Mat d, ∀ (e : Vec d), euclideanNorm e ≤ 1 → ∀ (φ : Corrector P e)
        (x : Vec d) (r : ℝ), 1 ≤ r →
          (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y •
            ((a y).mulVec (e + φ.grad a y) - A.mulVec e))) ∧
          OsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y •
            ((a y).mulVec (e + φ.grad a y) - A.mulVec e))) s
            (C * r ^ (-((d : ℝ) / 2))) := by
  let q : ℝ := max 1 s
  have hq₁ : 1 ≤ q := le_max_left _ _
  have hq₂ : q < 2 := max_lt (by norm_num) hs₂
  obtain ⟨Cc, Cl, hCc, hCl, hdata⟩ :=
    exists_uniform_commutator_linear_half_dim hd hK (uniformGaussianInputs_holds hd hK)
      (uniformImprovementOfAdditivity_holds hd hK) (uniformLocalizationEstimates_holds hd hK)
      (zero_lt_one.trans_le hq₁) hq₂
  let M : ℝ := (2 * Real.exp 1 - 1) ^ s⁻¹
  have hM : 0 < M := Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  refine ⟨M * ((d : ℝ) * Cc + 2 * K * Cl), by positivity, ?_⟩
  intro P hP
  let : IsProbabilityMeasure P := hP.1
  obtain ⟨S, hcom, hlin⟩ := hdata P hP
  refine ⟨S.homogenized, ?_⟩
  intro e he φ x r hr
  obtain ⟨hi, hbound⟩ := fluxAverages_linearize_of_exponent_ge_one (by omega) S
    (zero_lt_one.trans hK) (S.homogenizedMatrixBounds (zero_lt_one.trans hK).le)
    (averagesIntegrable_of_lawHypotheses hd hK hP S) hq₁ hCl.le hcom hlin he x hr
  have heq : ∀ᵐ a ∂P, (fun y => heatKernel x r y •
      ((a y).mulVec (e + φ.grad a y) - S.homogenized.mulVec e)) =ᵐ[volume]
        (fun y => heatKernel x r y •
          ((a y).mulVec (e + (S.linearize.corrector e).grad a y) - S.homogenized.mulVec e)) := by
    filter_upwards [φ.ae_grad_eq hd hK.le hP (S.linearize.corrector e)] with a ha
    filter_upwards [ha] with y hy
    rw [hy]
  refine ⟨?_, ?_⟩
  · filter_upwards [hi, heq] with a ha h
    exact ha.congr h.symm
  · have h := hbound.of_le_ae
      (measurable_euclideanNorm_integral_heatKernel_flux φ S.homogenized x r)
      (heq.mono fun a ha => by rw [integral_congr_ae ha])
    simpa only [M, mul_assoc, neg_div] using h.mono_exponent hs (le_max_right 1 s)

/-- The Gaussian flux bound at the exponent `d/2` (Theorem 4.1, (4.3)), centered at `ā e` for the
homogenized matrix `ā` of any homogenization data of the law. -/
theorem exists_corrector_flux_gaussian_average_bound_homogenized (d : ℕ) (hd : 2 ≤ d)
    (K s : ℝ) (hK : 1 < K) (hs : 0 < s) (hs₂ : s < 2) :
    ∃ C > 0, ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ H : HomogenizationData P, ∀ (e : Vec d), euclideanNorm e ≤ 1 → ∀ (φ : Corrector P e)
        (x : Vec d) (r : ℝ), 1 ≤ r →
          (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y •
            ((a y).mulVec (e + φ.grad a y) - H.homogenized.mulVec e))) ∧
          OsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y •
            ((a y).mulVec (e + φ.grad a y) - H.homogenized.mulVec e))) s
            (C * r ^ (-((d : ℝ) / 2))) := by
  let q : ℝ := max 1 s
  have hq₁ : 1 ≤ q := le_max_left _ _
  have hq₂ : q < 2 := max_lt (by norm_num) hs₂
  obtain ⟨Cc, Cl, hCc, hCl, hdata⟩ :=
    exists_uniform_commutator_linear_half_dim hd hK (uniformGaussianInputs_holds hd hK)
      (uniformImprovementOfAdditivity_holds hd hK) (uniformLocalizationEstimates_holds hd hK)
      (zero_lt_one.trans_le hq₁) hq₂
  let M : ℝ := (2 * Real.exp 1 - 1) ^ s⁻¹
  have hM : 0 < M := Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  refine ⟨M * ((d : ℝ) * Cc + 2 * K * Cl), by positivity, ?_⟩
  intro P hP
  let : IsProbabilityMeasure P := hP.1
  obtain ⟨S, hcom, hlin⟩ := hdata P hP
  intro H e he φ x r hr
  rw [← S.homogenized_eq H]
  obtain ⟨hi, hbound⟩ := fluxAverages_linearize_of_exponent_ge_one (by omega) S
    (zero_lt_one.trans hK) (S.homogenizedMatrixBounds (zero_lt_one.trans hK).le)
    (averagesIntegrable_of_lawHypotheses hd hK hP S) hq₁ hCl.le hcom hlin he x hr
  have heq : ∀ᵐ a ∂P, (fun y => heatKernel x r y •
      ((a y).mulVec (e + φ.grad a y) - S.homogenized.mulVec e)) =ᵐ[volume]
        (fun y => heatKernel x r y •
          ((a y).mulVec (e + (S.linearize.corrector e).grad a y) - S.homogenized.mulVec e)) := by
    filter_upwards [φ.ae_grad_eq hd hK.le hP (S.linearize.corrector e)] with a ha
    filter_upwards [ha] with y hy
    rw [hy]
  refine ⟨?_, ?_⟩
  · filter_upwards [hi, heq] with a ha h
    exact ha.congr h.symm
  · have h := hbound.of_le_ae
      (measurable_euclideanNorm_integral_heatKernel_flux φ S.homogenized x r)
      (heq.mono fun a ha => by rw [integral_congr_ae ha])
    simpa only [M, mul_assoc, neg_div] using h.mono_exponent hs (le_max_right 1 s)

end QSH
