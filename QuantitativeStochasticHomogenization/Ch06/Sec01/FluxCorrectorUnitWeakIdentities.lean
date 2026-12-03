import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitGradient
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectorTensorIdentity

/-!
# Weak identities for flux correctors at unit ellipticity

At unit ellipticity, the centered flux and flux-corrector gradient vanish almost everywhere.
The weak Poisson identity and the divergence identity hold for every fixed slope.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ} {P : Measure (CoefficientField d 1)} [IsProbabilityMeasure P]
variable {e : Vec d} {φ : Corrector P e}

/-- At unit ellipticity the flux corrector satisfies the weak Poisson identity. -/
theorem FluxCorrector.ae_weakPoisson_of_unit_ellipticity (hd : 2 ≤ d)
    (S : FluxCorrector φ) :
    ∀ᵐ a ∂P, ∀ (i j : Fin d) (ψ : Vec d → ℝ), IsSmoothCompact ψ →
      (∫ x, dot (S.grad a i j x) (gradient ψ x)) =
        (∫ x, centeredFlux φ a x i * coordinateDerivative j ψ x) -
          ∫ x, centeredFlux φ a x j * coordinateDerivative i ψ x := by
  filter_upwards [S.ae_grad_eq_zero_of_unit_ellipticity hd,
    φ.ae_centeredFlux_eq_zero_of_unit_ellipticity hd] with a hg hf
  intro i j ψ _
  have hleft : (∫ x, dot (S.grad a i j x) (gradient ψ x)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hg] with x hx
    simp [hx i j, dot]
  have hright (k l : Fin d) :
      (∫ x, centeredFlux φ a x k * coordinateDerivative l ψ x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hf] with x hx
    simp [hx]
  rw [hleft, hright i j, hright j i, sub_zero]

/-- At unit ellipticity, each row of the flux potential has weak divergence equal to the
flux minus the slope. -/
theorem FluxCorrector.ae_hasWeakDivergence_of_unit_ellipticity (hd : 2 ≤ d)
    (S : FluxCorrector φ) :
    ∀ᵐ a ∂P, ∀ j : Fin d,
      HasWeakDivergence Set.univ (fun x k => S.potential a x j k)
        (fun x => ((a x).mulVec (e + φ.grad a x)) j - e j) := by
  classical
  filter_upwards [S.weak_gradient, S.ae_grad_eq_zero_of_unit_ellipticity hd,
    φ.ae_grad_eq_zero_of_unit_ellipticity hd] with a hw hg hφ
  intro j
  have hdiv := hasWeakDivergence_of_hasWeakGradient
    (F := fun x k => S.potential a x j k) (fun k => hw j k)
  refine hdiv.congr_ae (Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [hg, hφ] with x hx hφx
  simp only [hx j, Pi.zero_apply, Finset.sum_const_zero, hφx, add_zero,
    a.eq_one_of_unit_ellipticity x, Matrix.one_mulVec, sub_self]

end QSH
