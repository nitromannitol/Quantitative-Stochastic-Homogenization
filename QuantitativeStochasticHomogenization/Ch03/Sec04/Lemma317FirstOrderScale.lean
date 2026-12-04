import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317JointUnitGradient
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38IOne

/-!
# A common scale for correctors and first-order approximation

The joint corrector estimates and the first-order approximation hold above one measurable scale.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- The corrector rates, unit-ball gradient bound, and first-order approximation share a scale. -/
theorem lemma_3_17_first_order_common_scale (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 < Λ) :
    ∃ β C ε D : ℝ, 0 < β ∧ 0 < C ∧ 0 < ε ∧ 0 < D ∧ ∀ s : ℝ, 0 < s → s < d →
      ∃ δ A Cs : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 ≤ A ∧ 0 < Cs ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∃ R Y : CoefficientField d Λ → ℝ, Measurable R ∧ OsBound P R s Cs ∧
        OsBound P Y (2 + ε) D ∧ ∀ᵐ a ∂P,
          (1 ≤ R a ∧ ∀ r : ℝ, R a ≤ r → ∀ e : Vec d, euclideanNorm e = 1 →
            ENNReal.ofReal (Real.sqrt (ballOscillation ((S.linearize.corrector e).potential a) r)) +
              vectorHatNegativeSobolevNorm (ball 0 r) ((S.linearize.corrector e).grad a) +
              vectorHatNegativeSobolevNorm (ball 0 r)
                (fun x => (a x).mulVec (e + (S.linearize.corrector e).grad a x) -
                  (homogenizedMatrix P).mulVec e) +
              negativeSobolevOneEndpointNorm (ball 0 r) (fun x =>
                (1 / 2 : ℝ) * dot (e + (S.linearize.corrector e).grad a x)
                    ((a x).mulVec (e + (S.linearize.corrector e).grad a x)) -
                  (1 / 2 : ℝ) * dot e ((homogenizedMatrix P).mulVec e)) ≤
              ENNReal.ofReal (C * r ^ (1 - β * ((d : ℝ) - s))) ∧
            Real.sqrt (⨍ x in ball 0 r, euclideanSq ((S.linearize.corrector e).grad a x)) ≤ C) ∧
          (∀ e : Vec d, euclideanNorm e = 1 →
            vectorRms volume (ball 0 1) ((S.linearize.corrector e).grad a) ≤ Y a) ∧
          ∀ u ∈ solutionGrowthSpace a 1, ∃ p ∈ harmonicPolys (homogenizedMatrix P) 1,
            ∀ r : ℝ, R a ≤ r → scalarRms volume (ball 0 r) (fun x => u x - p x) ≤
              A * r ^ (-δ) * scalarRms volume (ball 0 r) p := by
  obtain ⟨β, C, ε, D, hβ, hC, hε, hD, hcorrector⟩ :=
    lemma_3_17_joint_rates_unit_gradient d hd Λ hΛ
  refine ⟨β, 4 * C, ε, D, hβ, by positivity, hε, hD, fun s hs hsd => ?_⟩
  obtain ⟨Cs, hCs, hcorrector⟩ := hcorrector s hs hsd
  obtain ⟨δ, hδ, hδhalf, A, CX, hA, hCX, happ⟩ := theorem_3_8_i_one hd hΛ hs hsd
  refine ⟨δ, A, (2 : ℝ) ^ s⁻¹ * max Cs CX, hδ, hδhalf, hA, by positivity,
    fun P hP S => ?_⟩
  obtain ⟨R, Y, hRm, hRos, hYos, hcorrector⟩ := hcorrector P hP S
  obtain ⟨X, hXos, _, happ⟩ := happ P hP
  refine ⟨fun a => max (R a) (X a), Y, hRm.max hXos.1, osBound_max hRos hXos, hYos, ?_⟩
  filter_upwards [hcorrector, happ] with a ha hb
  refine ⟨⟨ha.1.1.trans (le_max_left _ _), ?_⟩, ha.2, ?_⟩
  · intro r hr e he
    obtain ⟨ho, hg, hf, hn, hrms⟩ := ha.1.2 r ((le_max_left _ _).trans hr) e he
    have ht : 0 ≤ C * r ^ (1 - β * ((d : ℝ) - s)) :=
      mul_nonneg hC.le (Real.rpow_nonneg (zero_le_one.trans (ha.1.1.trans ((le_max_left _ _).trans hr))) _)
    constructor
    · calc
        _ ≤ ENNReal.ofReal (C * r ^ (1 - β * ((d : ℝ) - s))) +
              ENNReal.ofReal (C * r ^ (1 - β * ((d : ℝ) - s))) +
              ENNReal.ofReal (C * r ^ (1 - β * ((d : ℝ) - s))) +
              ENNReal.ofReal (C * r ^ (1 - β * ((d : ℝ) - s))) :=
          add_le_add (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal ho) hg) hf) hn
        _ = _ := by
          rw [← ENNReal.ofReal_add ht ht, ← ENNReal.ofReal_add (add_nonneg ht ht) ht,
            ← ENNReal.ofReal_add (add_nonneg (add_nonneg ht ht) ht) ht]
          congr 1
          ring
    · exact hrms.trans (by nlinarith [hC])
  · intro u hu
    obtain ⟨p, hp, hpa⟩ := hb u hu
    exact ⟨p, hp, fun r hr => hpa r ((le_max_right _ _).trans hr)⟩

end QSH
