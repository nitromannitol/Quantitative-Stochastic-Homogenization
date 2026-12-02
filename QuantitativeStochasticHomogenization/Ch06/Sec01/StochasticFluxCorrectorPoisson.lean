import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPoisson
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorDivergenceProof

/-!
# The weak Poisson equation for a flux corrector

For a corrector of unit slope, the heat-selected flux gradient satisfies the weak Poisson
identity with the orientation determined by the heat formula.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-- A unit-slope flux corrector satisfies the weak Poisson identity almost surely. -/
theorem FluxCorrector.ae_weakPoisson {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    {e : Vec d} (he : euclideanNorm e = 1) {φ : Corrector P e} (S : FluxCorrector φ) :
    ∀ᵐ a ∂P, ∀ (i j : Fin d) (ψ : Vec d → ℝ), IsSmoothCompact ψ →
      (∫ x, dot (S.grad a i j x) (gradient ψ x)) =
        (∫ x, centeredFlux φ a x i * coordinateDerivative j ψ x) -
          ∫ x, centeredFlux φ a x j * coordinateDerivative i ψ x := by
  have hK1 : 1 ≤ Λ := hΛ.le
  obtain ⟨κ, C₀, hκ, hC₀, hpk⟩ := exists_highContrastCorrectorPackage d hd
  obtain ⟨pk⟩ := hpk Λ hK1 P hP
  obtain ⟨Ap, Cab, hAp, -, hpair⟩ := exists_uniform_flux_pairing d hd Λ hK1 hκ hC₀.le
  filter_upwards [hpair P pk hP e he φ, ae_heatFormulaHypotheses_representativeFlux hd hΛ hP he φ,
    S.heat_selected] with a hpa hg hS
  set g := representativeFlux φ a with hgdef
  set c : Vec d := fun k => (_root_.Homogenization.matVecMul pk.abar e) k - meanFlux φ k with hc
  have hG : IsHeatSelectedFluxGradient g (S.grad a) :=
    isHeatSelectedFluxGradient_congr_ae (representativeFlux_ae_eq φ a).symm hS
  have hX0 : 0 < 2 * pk.X (toHighContrast hK1 a) := by
    have := pk.one_le_X (toHighContrast hK1 a)
    linarith
  have hfun : ∀ k, (fun y => g y k - c k) = fun y =>
      ((coefficientRepresentative a y).mulVec (e + φ.grad a y)) k -
        (_root_.Homogenization.matVecMul pk.abar e) k := by
    intro k
    funext y
    simp only [hgdef, representativeFlux, hc, Pi.sub_apply]
    ring
  have hpairk : ∀ k, HasScalePairingBound (fun y => g y k - c k)
      (2 * pk.X (toHighContrast hK1 a)) Ap κ := by
    intro k
    rw [hfun k]
    exact hpa.2.2 k
  have hmomc : ∀ k, HasGaussianMoments fun y => g y k - c k := fun k =>
    (hg.moments k).sub_const (hg.measurable k) (c k)
  intro i j ψ hψ
  have h := integral_dot_heatSelectedGradient_gradient hg hG hpairk hX0 hAp hκ hmomc i j hψ
  have heq (k l : Fin d) :
      (∫ x, g x k * coordinateDerivative l ψ x) =
        ∫ x, centeredFlux φ a x k * coordinateDerivative l ψ x := by
    apply integral_congr_ae
    filter_upwards [representativeFlux_ae_eq φ a] with x hx
    rw [hgdef, hx]
  rw [heq i j, heq j i] at h
  exact h

/-- The same identity paired with the weak gradient relation for the potential. -/
theorem FluxCorrector.ae_weakGradient_and_weakPoisson {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    {e : Vec d} (he : euclideanNorm e = 1) {φ : Corrector P e} (S : FluxCorrector φ) :
    ∀ᵐ a ∂P, ∀ i j : Fin d,
      HasWeakGradient Set.univ (fun x => S.potential a x i j) (S.grad a i j) ∧
      ∀ (ψ : Vec d → ℝ), IsSmoothCompact ψ →
        (∫ x, dot (S.grad a i j x) (gradient ψ x)) =
          (∫ x, centeredFlux φ a x i * coordinateDerivative j ψ x) -
            ∫ x, centeredFlux φ a x j * coordinateDerivative i ψ x := by
  filter_upwards [S.weak_gradient, S.ae_weakPoisson hd hΛ hP he] with a hw hp
  exact fun i j => ⟨hw i j, hp i j⟩

end QSH
