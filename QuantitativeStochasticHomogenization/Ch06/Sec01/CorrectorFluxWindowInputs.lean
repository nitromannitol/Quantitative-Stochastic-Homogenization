import QuantitativeStochasticHomogenization.Ch06.Sec01.LocalCorrectorGradient
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxLocalL2
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianAbsoluteAverage

/-!
# Local and Gaussian bounds for corrector fluxes

A common gradient majorant controls the scalar components of the centered flux
on all large balls and in Gaussian averages over the unit spatial window.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace QSH

/-- Each unit-slope corrector has, almost surely, simultaneous local and Gaussian
bounds for all coordinates and all centers with a prescribed coordinate bound. -/
theorem exists_corrector_flux_window_bounds (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ ε C Kg : ℝ, 0 < ε ∧ 0 < C ∧ 0 ≤ Kg ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∃ Y : CoefficientField d K → ℝ, OsBound P Y (2 + ε) C ∧
        ∀ e : Vec d, euclideanNorm e = 1 → ∀ φ : Corrector P e,
          ∀ᵐ a ∂P, 0 ≤ Y a ∧
            ∀ (B : ℝ), 0 ≤ B → ∀ (c : Vec d), (∀ k, |c k| ≤ B) →
              ∀ k : Fin d,
                (∀ R : ℝ, 1 ≤ R →
                  eLpNorm (fun y => ((coefficientRepresentative a y).mulVec
                    (e + φ.grad a y)) k - c k) 2 (volume.restrict (ball 0 R)) ≤
                    volume (ball (0 : Vec d) R) ^ (1 / 2 : ℝ) *
                      ENNReal.ofReal (K * (1 + Y a) + B)) ∧
                ∀ (t : ℝ), 1 ≤ t → ∀ x : Vec d, euclideanNorm x ≤ 1 →
                  Integrable (fun y => euclideanHeatKernel t (x - y) *
                    |((coefficientRepresentative a y).mulVec (e + φ.grad a y)) k - c k|)
                    volume ∧
                  ∫ y, euclideanHeatKernel t (x - y) *
                    |((coefficientRepresentative a y).mulVec (e + φ.grad a y)) k - c k| ≤
                      Kg * (K * (1 + Y a) + B) := by
  obtain ⟨ε, C, hε, hC, hgrad⟩ :=
    exists_corrector_gradient_all_radii_bound d hd K hK
  obtain ⟨Kg, hKg, hgauss⟩ := gaussian_absolute_average_le d
  refine ⟨ε, C, Kg, hε, hC, hKg, ?_⟩
  intro P hP
  obtain ⟨Y, hY, hgrad⟩ := hgrad P hP
  refine ⟨Y, hY, ?_⟩
  intro e he φ
  filter_upwards [hgrad e he φ, φ.locally_square_integrable] with a ha hloc
  have hY0 : 0 ≤ Y a := (Real.sqrt_nonneg _).trans (ha 1 le_rfl)
  refine ⟨hY0, ?_⟩
  intro B hB c hc k
  let F : Vec d → ℝ := fun y => ((coefficientRepresentative a y).mulVec
    (e + φ.grad a y)) k - c k
  have hF : Measurable F := measurable_flux a
    (φ.measurable_grad.comp (measurable_const.prodMk measurable_id)) e c k
  have hK0 : 0 ≤ K := by linarith
  have hU : 0 ≤ K * (1 + Y a) + B := by positivity
  have hball : ∀ R : ℝ, 1 ≤ R → eLpNorm F 2 (volume.restrict (ball 0 R)) ≤
      volume (ball (0 : Vec d) R) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (K * (1 + Y a) + B) := by
    intro R hR
    have hR0 : 0 < R := by linarith
    have hh := eLpNorm_flux_le (e := e) hK.le a (hloc R hR0).2 c k hR0
    rw [he] at hh
    have hYbound : ENNReal.ofReal (vectorRms volume (ball 0 R) (φ.grad a)) ≤
        ENNReal.ofReal (Y a) := ENNReal.ofReal_le_ofReal (ha R hR)
    have hcBound : ENNReal.ofReal |c k| ≤ ENNReal.ofReal B :=
      ENNReal.ofReal_le_ofReal (hc k)
    have hb : ENNReal.ofReal K * (ENNReal.ofReal (1 : ℝ) +
        ENNReal.ofReal (vectorRms volume (ball 0 R) (φ.grad a))) + ENNReal.ofReal |c k| ≤
        ENNReal.ofReal (K * (1 + Y a) + B) := by
      rw [ENNReal.ofReal_add (mul_nonneg hK0 (add_nonneg zero_le_one hY0)) hB,
        ENNReal.ofReal_mul hK0, ENNReal.ofReal_add zero_le_one hY0]
      exact add_le_add (mul_le_mul_right (add_le_add_right hYbound _) _) hcBound
    exact hh.trans (mul_le_mul_right hb _)
  exact ⟨hball, hgauss F hF _ hU hball⟩

end QSH
