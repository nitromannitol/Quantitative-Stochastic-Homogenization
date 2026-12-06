import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67Identity
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67Bound
import QuantitativeStochasticHomogenization.Ch03.Sec03.FirstOrderLiouvilleReduction

/-!
# Lemma 6.7: the two-scale expansion and the identity `∇ · (a^ε ∇w^ε - ā ∇u) = ∇ · F^ε`

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.2, Lemma 6.7, (6.27)-(6.29).

* `w^ε` has the explicit weak gradient `twoScaleExpansionGradient` (`hasWeakGradient_twoScaleExpansion`);
* every weak gradient of `w^ε` agrees almost everywhere with it (uniqueness of weak gradients), and
  weak divergences do not see changes of the field on null sets, so (6.27) holds for every weak
  gradient `Dw` (`hasWeakDivergence_twoScale`);
* (6.29) follows with the constant `C(d) = 1`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **(6.27)** for every weak gradient `Dw` of the two-scale expansion. -/
theorem hasWeakDivergence_twoScale {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsH1Loc u Du) {Dw : Vec d → Vec d}
    (hDw : HasWeakGradient Set.univ (twoScaleExpansion ε u Du D.φ) Dw) :
    HasWeakDivergence Set.univ
      (fun x => (a (ε⁻¹ • x)).mulVec (Dw x) - aBar.mulVec (Du x) -
        twoScaleFlux a aBar ε u Du D.φ D.S x) (fun _ => 0) := by
  have hae : twoScaleExpansionGradient ε Du D.φ D.Dφ =ᵐ[volume] Dw :=
    hasWeakGradient_ae_eq (hasWeakGradient_twoScaleExpansion D hε hu) hDw
      (Filter.EventuallyEq.refl _ _)
  refine (hasWeakDivergence_twoScale_explicit D hε hu).congr_ae ?_ (Filter.EventuallyEq.refl _ _)
  filter_upwards [hae] with x hx
  rw [hx]

/-- **Lemma 6.7** (6.27)-(6.29). -/
theorem lemma_6_7 : lemma_6_7_statement := by
  intro d _
  refine ⟨1, one_pos, ?_⟩
  intro Λ a aBar D ε hε u Du hu
  refine ⟨⟨_, hasWeakGradient_twoScaleExpansion D hε hu⟩, fun Dw hDw => ?_⟩
  have hdiv := hasWeakDivergence_twoScale D hε hu hDw
  refine ⟨hdiv, ?_⟩
  rw [ENNReal.ofReal_one, one_mul]
  exact negativeSobolevOneNorm_two_le_eLpMeanNormOn_of_univ hdiv

end QSH
