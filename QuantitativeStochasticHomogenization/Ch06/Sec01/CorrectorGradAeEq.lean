import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorIdentification

/-!
# Uniqueness of the gradient of a first-order corrector

First-order correctors of the same slope have almost surely the same gradient, by the
identification with the high-contrast corrector (`ae_dilated_eq_highContrast`). Split off from
`CorrectorFluxGaussianAverage` so that Lemmas 4.16-4.21 can use it without importing the
Chapter 5 results built on Proposition 4.11.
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

end QSH
