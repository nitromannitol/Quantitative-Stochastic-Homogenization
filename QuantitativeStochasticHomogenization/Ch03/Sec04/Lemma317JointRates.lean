import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorEndpointEnergyRate
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorVectorRateAssembly

/-!
# Joint corrector rates

The oscillation, vector deviations, energy deviation, and gradient bound hold on a common scale.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- Joint corrector estimates on every sufficiently large ball and for every unit slope. -/
theorem lemma_3_17_joint_rates (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 < Λ) :
    ∃ β : ℝ, 0 < β ∧ ∀ s : ℝ, 0 < s → s < d →
      ∃ C Cs : ℝ, 0 < C ∧ 0 < Cs ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∃ R : CoefficientField d Λ → ℝ, Measurable R ∧ OsBound P R s Cs ∧
        ∀ᵐ a ∂P, 1 ≤ R a ∧ ∀ r : ℝ, R a ≤ r → ∀ e : Vec d, euclideanNorm e = 1 →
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
          Real.sqrt (⨍ x in ball 0 r, euclideanSq ((S.linearize.corrector e).grad a x)) ≤ C := by
  obtain ⟨β₁, T, hβ₁, hT, hosc⟩ := lemma_3_17_oscillation_gradient d hd Λ hΛ
  obtain ⟨β₂, hβ₂, hvec⟩ := lemma_3_17_corrector_vector_rates d hd Λ hΛ
  obtain ⟨β₃, hβ₃, henergy⟩ := corrector_energy_endpoint_rate_scale d hd Λ hΛ
  let β := min β₁ (min β₂ β₃)
  have hβ : 0 < β := by dsimp [β]; positivity
  refine ⟨β, hβ, fun s hs hsd => ?_⟩
  obtain ⟨Cs₁, hCs₁, hosc⟩ := hosc s hs hsd
  obtain ⟨C₂, Cs₂, hC₂, hCs₂, hvec⟩ := hvec s hs hsd
  obtain ⟨C₃, Cs₃, hC₃, hCs₃, henergy⟩ := henergy s hs hsd
  let C := max T (max (2 * C₂) C₃)
  let Cs := (2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max Cs₁ Cs₂) Cs₃
  have hC : 0 < C := lt_of_lt_of_le hT (le_max_left _ _)
  have hCs : 0 < Cs := by dsimp [Cs]; positivity
  refine ⟨C, Cs, hC, hCs, fun P hP S => ?_⟩
  obtain ⟨R₁, _, hR₁, hosc⟩ := hosc P hP S
  obtain ⟨R₂, _, hR₂, hvec⟩ := hvec P hP S
  obtain ⟨R₃, _, hR₃, henergy⟩ := henergy P hP S
  let R := fun a => max (max (R₁ a) (R₂ a)) (R₃ a)
  have hR : OsBound P R s Cs := osBound_max (osBound_max hR₁ hR₂) hR₃
  refine ⟨R, hR.1, hR, ?_⟩
  filter_upwards [hosc, hvec, henergy] with a ha hb hc
  have h₁ : R₁ a ≤ R a := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : R₂ a ≤ R a := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : R₃ a ≤ R a := le_max_right _ _
  have hRone : 1 ≤ R a := ha.1.trans h₁
  refine ⟨hRone, fun r hr e he => ?_⟩
  have hr1 : 1 ≤ r := hRone.trans hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hds : 0 < (d : ℝ) - s := by linarith
  have hβ₁' : β ≤ β₁ := min_le_left _ _
  have hβ₂' : β ≤ β₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hβ₃' : β ≤ β₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hp₁ : r ^ (1 - β₁ * ((d : ℝ) - s)) ≤ r ^ (1 - β * ((d : ℝ) - s)) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by nlinarith)
  have hp₂ : r ^ (1 - β₂ * ((d : ℝ) - s)) ≤ r ^ (1 - β * ((d : ℝ) - s)) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by nlinarith)
  have hp₃ : r ^ (1 - β₃ * ((d : ℝ) - s)) ≤ r ^ (1 - β * ((d : ℝ) - s)) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by nlinarith)
  have htwopow : (2 : ℝ) ^ (1 - β₂ * ((d : ℝ) - s)) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
      _ = 2 := Real.rpow_one _
  have hvecpow : C₂ * (2 * r) ^ (1 - β₂ * ((d : ℝ) - s)) ≤
      C * r ^ (1 - β * ((d : ℝ) - s)) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr0.le]
    have hC₂C : 2 * C₂ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hpow0 : 0 ≤ r ^ (1 - β₂ * ((d : ℝ) - s)) := Real.rpow_nonneg hr0.le _
    have htmp : C₂ * (2 : ℝ) ^ (1 - β₂ * ((d : ℝ) - s)) ≤ 2 * C₂ := by nlinarith
    calc
      _ ≤ (2 * C₂) * r ^ (1 - β₂ * ((d : ℝ) - s)) := by nlinarith
      _ ≤ C * r ^ (1 - β₂ * ((d : ℝ) - s)) := mul_le_mul_of_nonneg_right hC₂C hpow0
      _ ≤ _ := mul_le_mul_of_nonneg_left hp₂ hC.le
  have hosc' := ha.2 e he r (h₁.trans hr)
  have hvec' := hb.2 (2 * r) (h₂.trans (by linarith)) e he
  have henergy' := hc.2 r (h₃.trans hr) e he
  have hTle : T ≤ C := le_max_left _ _
  have hC₃le : C₃ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hoscfinal : T * r ^ (1 - β₁ * ((d : ℝ) - s)) ≤
      C * r ^ (1 - β * ((d : ℝ) - s)) :=
    (mul_le_mul_of_nonneg_left hp₁ hT.le).trans
      (mul_le_mul_of_nonneg_right hTle (Real.rpow_nonneg hr0.le _))
  have henergyfinal : C₃ * r ^ (1 - β₃ * ((d : ℝ) - s)) ≤
      C * r ^ (1 - β * ((d : ℝ) - s)) :=
    (mul_le_mul_of_nonneg_left hp₃ hC₃.le).trans
      (mul_le_mul_of_nonneg_right hC₃le (Real.rpow_nonneg hr0.le _))
  refine ⟨hosc'.1.trans hoscfinal, ?_, ?_, henergy'.trans (ENNReal.ofReal_le_ofReal henergyfinal),
    hosc'.2.trans hTle⟩
  · have hv := hvec'.1.trans (ENNReal.ofReal_le_ofReal hvecpow)
    simpa only [show 2 * r / 2 = r by ring] using hv
  · have hv := hvec'.2.trans (ENNReal.ofReal_le_ofReal hvecpow)
    simpa only [show 2 * r / 2 = r by ring] using hv

end QSH
