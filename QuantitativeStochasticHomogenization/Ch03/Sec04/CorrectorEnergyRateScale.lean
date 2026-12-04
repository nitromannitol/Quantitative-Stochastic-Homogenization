import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorEnergyCommonScale
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorEnergyCollapse

/-!
# Corrector energy decay

The energy density of every unit-direction corrector has a common quantitative
negative Sobolev bound above a random scale with stretched-exponential tails.
-/

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- The selected corrector energy satisfies the energy estimate of (3.91). -/
theorem corrector_energy_rate_scale (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 < Λ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ s : ℝ, 0 < s → s < d →
      ∃ C Cs : ℝ, 0 < C ∧ 0 < Cs ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∃ R : CoefficientField d Λ → ℝ, Measurable R ∧ OsBound P R s Cs ∧
        ∀ᵐ a ∂P, 1 ≤ R a ∧ ∀ r : ℝ, R a ≤ r → ∀ e : Vec d, euclideanNorm e = 1 →
          negativeSobolevTwoNorm 1 (ball 0 (r / 2)) (fun x =>
            (1 / 2 : ℝ) * dot (e + (S.linearize.corrector e).grad a x)
                ((a x).mulVec (e + (S.linearize.corrector e).grad a x)) -
              (1 / 2 : ℝ) * dot e ((homogenizedMatrix P).mulVec e)) ≤
            ENNReal.ofReal (C * r ^ (2 - γ * ((d : ℝ) - s))) := by
  obtain ⟨α, α', β, hα, hα', hβ, hscale⟩ := corrector_energy_common_scale d hd Λ hΛ
  let γ := min α (min (α' / 2) β)
  have hγ : 0 < γ := by dsimp [γ]; positivity
  refine ⟨γ, hγ, fun s hs hsd => ?_⟩
  obtain ⟨C, C', Cs, hC, hC', hCs, hscale⟩ := hscale s hs hsd
  let K : ℝ := (volume (ball (0 : Vec d) 1)).toReal ^ ((2 : ℝ) / d) * Λ / 8 *
    C' * (2 * (Real.sqrt ((2 : ℝ) ^ d) * Real.sqrt Λ) + C')
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨(2 : ℝ) ^ d * (4 * C) + K, Cs, by positivity, hCs, fun P hP S => ?_⟩
  obtain ⟨R, hRm, hRos, hR⟩ := hscale P hP S
  refine ⟨R, hRm, hRos, ?_⟩
  filter_upwards [hR] with a ha
  refine ⟨ha.1, fun r hr e he => ?_⟩
  have hr1 : 1 ≤ r := ha.1.trans hr
  have hds : 0 ≤ (d : ℝ) - s := by linarith
  have hleft : γ ≤ α := min_le_left _ _
  have hmid : γ ≤ α' / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hright : γ ≤ β := (min_le_right _ _).trans (min_le_right _ _)
  have hca : γ * ((d : ℝ) - s) ≤ α * ((d : ℝ) - s) :=
    mul_le_mul_of_nonneg_right hleft hds
  have hcb : γ * ((d : ℝ) - s) ≤
      min (α' * ((d : ℝ) - s) / 2) (β * ((d : ℝ) - s)) := by
    refine le_min ?_ (mul_le_mul_of_nonneg_right hright hds)
    have h := mul_le_mul_of_nonneg_right hmid hds
    nlinarith
  have h := (ha.2 r hr e he).trans
    (corrector_energy_collapse hr1 (show 0 ≤ 4 * C by positivity) hK hca hcb)
  exact h

end QSH
