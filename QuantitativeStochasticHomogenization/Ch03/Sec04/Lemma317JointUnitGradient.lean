import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317JointUniform
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317UnitGradient

/-!
# Joint corrector rates and unit-ball gradient

The common-scale rates and the unit-ball gradient estimate hold on one event.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- The joint large-scale rates and the unit-ball gradient bound for one corrector family. -/
theorem lemma_3_17_joint_rates_unit_gradient (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 < Λ) :
    ∃ β C ε D : ℝ, 0 < β ∧ 0 < C ∧ 0 < ε ∧ 0 < D ∧ ∀ s : ℝ, 0 < s → s < d →
      ∃ Cs : ℝ, 0 < Cs ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∃ R Y : CoefficientField d Λ → ℝ, Measurable R ∧ OsBound P R s Cs ∧
        OsBound P Y (2 + ε) D ∧
        ∀ᵐ a ∂P, (1 ≤ R a ∧ ∀ r : ℝ, R a ≤ r → ∀ e : Vec d, euclideanNorm e = 1 →
          Real.sqrt (ballOscillation ((S.linearize.corrector e).potential a) r) ≤
            C * r ^ (1 - β * ((d : ℝ) - s)) ∧
          vectorHatNegativeSobolevNorm (ball 0 r) ((S.linearize.corrector e).grad a) ≤
            ENNReal.ofReal (C * r ^ (1 - β * ((d : ℝ) - s))) ∧
          vectorHatNegativeSobolevNorm (ball 0 r)
            (fun x => (a x).mulVec (e + (S.linearize.corrector e).grad a x) -
              (homogenizedMatrix P).mulVec e) ≤
            ENNReal.ofReal (C * r ^ (1 - β * ((d : ℝ) - s))) ∧
          negativeSobolevOneEndpointNorm (ball 0 r) (fun x =>
            (1 / 2 : ℝ) * dot (e + (S.linearize.corrector e).grad a x)
                ((a x).mulVec (e + (S.linearize.corrector e).grad a x)) -
              (1 / 2 : ℝ) * dot e ((homogenizedMatrix P).mulVec e)) ≤
            ENNReal.ofReal (C * r ^ (1 - β * ((d : ℝ) - s))) ∧
          Real.sqrt (⨍ x in ball 0 r, euclideanSq ((S.linearize.corrector e).grad a x)) ≤ C) ∧
          ∀ e : Vec d, euclideanNorm e = 1 →
            vectorRms volume (ball 0 1) ((S.linearize.corrector e).grad a) ≤ Y a := by
  obtain ⟨β, C, hβ, hC, hrates⟩ := lemma_3_17_joint_rates_uniform d hd Λ hΛ
  obtain ⟨ε, D, hε, hD, hunit⟩ := lemma_3_17_unit_gradient d hd Λ hΛ
  refine ⟨β, C, ε, D, hβ, hC, hε, hD, fun s hs hsd => ?_⟩
  obtain ⟨Cs, hCs, hrates⟩ := hrates s hs hsd
  refine ⟨Cs, hCs, fun P hP S => ?_⟩
  obtain ⟨R, hRm, hR, hrates⟩ := hrates P hP S
  obtain ⟨Y, hY, hunit⟩ := hunit P hP S
  refine ⟨R, Y, hRm, hR, hY, ?_⟩
  filter_upwards [hrates, hunit] with a ha hb
  exact ⟨ha, hb⟩

end QSH
