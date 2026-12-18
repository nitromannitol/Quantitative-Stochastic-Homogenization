import QuantitativeStochasticHomogenization.Ch04.Sec04.Proposition411
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitEllipticity
import QuantitativeStochasticHomogenization.Ch01.Sec05.ConvexMeyers

/-!
# Localization at unit ellipticity

Every coefficient field is the identity when the ellipticity bound is one.
A jointly measurable energy then depends on its spatial parameters alone.
Freezing its coefficient argument gives a local version with zero error.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Unit-elliptic coefficient fields are equal. -/
theorem CoefficientField.eq_of_unit_ellipticity (a b : CoefficientField d 1) : a = b := by
  have h : a.field = b.field := funext fun x =>
    (a.eq_one_of_unit_ellipticity x).trans (b.eq_one_of_unit_ellipticity x).symm
  cases a
  cases b
  cases h
  rfl

/-- At unit ellipticity, localization has zero error for each radius and slope. -/
theorem locFieldEstimateAt_of_unit_ellipticity {P : Measure (CoefficientField d 1)}
    [IsProbabilityMeasure P] {J : CoefficientField d 1 → Vec d → ℝ → Vec d → Vec d → ℝ}
    (hJ : IsBoundedJointVersion P J) {s δ γ : ℝ} (hs : 0 < s) :
    LocFieldEstimateAt P localSigma J s δ γ 1 := by
  let a₀ : CoefficientField d 1 :=
    constantCoefficientField 1 Matrix.transpose_one
      (fun e => by simp [euclideanSq]) (fun e => by simp [euclideanSq])
  intro r hr p q _ _
  let F : Vec d → ℝ := fun z => J a₀ z r p q
  have hF : Measurable F :=
    (hJ.measurable_slice r p q).comp (measurable_const.prodMk measurable_id)
  refine ⟨fun _ => F, fun U hU => ?_, fun z => ?_⟩
  · exact (hF.indicator hU).comp measurable_snd
  · have h0 : (fun a => |J a z r p q - F z|) = fun _ => 0 := by
      funext a
      rw [a.eq_of_unit_ellipticity a₀]
      simp [F]
    rw [h0]
    refine ⟨measurable_const, hs, mul_pos one_pos (Real.rpow_pos_of_pos (by linarith) _), ?_⟩
    simp [Real.zero_rpow hs.ne']

/-- **Proposition 4.11**, including unit ellipticity and the exponent range of E-4.11-range. -/
theorem uniformLocalizationEstimates_sLtTwo_of_one_le {Λ : ℝ}
    (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {s α δ η C : ℝ}
    (hs0 : 0 < s) (hs2 : s < 2) (hα0 : 0 < α) (hαs : α < (d : ℝ) / s)
    (hδ : 0 < δ) (hη : 0 < η) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α C →
        LocFieldEstimateAt P localSigma J s δ (min (α * (1 + δ) + δ) ((d : ℝ) / s) - η) D := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1, one_pos, fun P hP J hJ _ => ?_⟩
    have := hP.1
    exact locFieldEstimateAt_of_unit_ellipticity hJ hs0
  · exact uniformLocalizationEstimates_sLtTwo hd hΛ hs0 hs2 hα0 hαs hδ hη hC

end QSH
