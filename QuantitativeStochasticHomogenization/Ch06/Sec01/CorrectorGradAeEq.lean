import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorIdentification
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317AllCorrectors
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitHarmonicGradient

/-!
# Uniqueness of the gradient of a first-order corrector

First-order correctors of the same slope have almost surely the same gradient, by the uniqueness
of Lemma 3.16 (AKM 6939-6948): for `1 < Λ`, by (i)₀ of Theorem 3.8 through
`Corrector.ae_eq_add_const_printed`; for `Λ = 1`, both gradients vanish
(`Corrector.ae_grad_eq_zero_of_unit_ellipticity`). Split off from
`CorrectorFluxGaussianAverage` so that Lemmas 4.16-4.21 can use it without importing the
Chapter 5 results built on Proposition 4.11.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- First-order correctors of the same slope have the same gradient almost everywhere.
Lemma 3.16, uniqueness (AKM 6939-6948): for `1 < K` this is (i)₀ of Theorem 3.8 through
`Corrector.ae_eq_add_const_printed`. For `K = 1` the corrector gradient is `0`
(`Corrector.ae_grad_eq_zero_of_unit_ellipticity`); no Lemma 3.16 is needed. -/
theorem Corrector.ae_grad_eq {d : ℕ} {K : ℝ} (hd : 2 ≤ d) (hK : 1 ≤ K)
    {P : Measure (CoefficientField d K)} (hP : LawHypotheses P)
    {e : Vec d} (φ ψ : Corrector P e) :
    ∀ᵐ a ∂P, φ.grad a =ᵐ[volume] ψ.grad a := by
  obtain hK | rfl := hK.lt_or_eq
  · filter_upwards [Corrector.ae_eq_add_const_printed hd hK hP φ ψ] with a ha
    exact ha.2
  · filter_upwards [φ.ae_grad_eq_zero_of_unit_ellipticity hd,
      ψ.ae_grad_eq_zero_of_unit_ellipticity hd] with a hφ hψ
    filter_upwards [hφ, hψ] with x hx hy
    rw [hx, hy]

end QSH
