import QuantitativeStochasticHomogenization.Ch07.Sec01.Theorem71
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientWiden

/-!
# Theorem 7.1 and the random scale of Remark 3.13 at Λ = 1

The spatial scale pulls back along coefficient widening. The deterministic
maximal and mollified estimates already allow equality. Apply them with
their original ellipticity bound to each admissible scale.
-/

open MeasureTheory
open scoped ENNReal
namespace QSH
open Theorem815RandomScale

/-- The Lipschitz scale with equality allowed on p. xxxv. -/
def lipschitzScale_exists_statement_of_one_le : Prop :=
  ∀ (d : ℕ) (Λ s : ℝ), 2 ≤ d → 1 ≤ Λ → 0 < s → s < d →
  ∃ CX CL : ℝ, 0 < CX ∧ 0 < CL ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → Vec d → ℝ, IsLipschitzScale P s CX CL X

/-- Widening leaves the pointwise field and all spatial comparisons unchanged. -/
theorem lipschitzScale_exists_of_one_le : lipschitzScale_exists_statement_of_one_le := by
  intro d Λ s hd hΛ hs hsd
  have h : Λ ≤ Λ + 1 := le_add_of_nonneg_right zero_le_one
  have h' : 1 < Λ + 1 := by linarith
  obtain ⟨CX, CL, hCX, hCL, H⟩ := lipschitzScale_exists d _ s hd h' hs hsd
  refine ⟨CX, CL, hCX, hCL, fun P hP => ?_⟩
  obtain ⟨X, hm, hx, hx₁, hl, hae⟩ := H _ (lawHypotheses_map_widen h hP)
  have hw := measurable_coefficientFieldWiden (d := d) h
  refine ⟨fun a => X (coefficientFieldWiden h a), ?_, fun x => osBound_comp_of_map hw (hx x),
    fun a => hx₁ _, fun a => hl _, (ae_of_ae_map hw.aemeasurable hae).mono fun _ ha => ha⟩
  exact hm.comp ((hw.comp measurable_fst).prodMk measurable_snd)

/-- The corrected form of Theorem 7.1 including the unit ratio. -/
def theorem_7_1_statement_of_one_le : Prop :=
  ∀ (d : ℕ) (Λ s : ℝ), 2 ≤ d → 1 ≤ Λ → 0 < s → s < 2 →
  ∃ CX CL : ℝ, 0 < CX ∧ 0 < CL ∧
    (∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → Vec d → ℝ, IsLipschitzScale P (s * d / 2) CX CL X) ∧
    ∀ p : ℝ, 2 < p →
    (∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ X : CoefficientField d Λ → Vec d → ℝ, IsLipschitzScale P (s * d / 2) CX CL X →
      ∀ᵐ a ∂P, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d),
          IsDivergenceFormSolution (fun x => a.field (ε⁻¹ • x)) (ball (0 : Vec d) 1) u g F →
            normalizedLqNorm (ball (0 : Vec d) (1 / 2)) (p / 2)
                (coarsenedMaximalFunction (fun x => ε * X a (ε⁻¹ • x))
                  (indicatorSqNorm (ball (0 : Vec d) 1) g)) ≤
              ENNReal.ofReal C *
                ((PDE.eLpMeanNormOn (ball (0 : Vec d) 1) 2 (fun x => euclideanNorm (g x))) ^ 2 +
                  normalizedLqNorm (ball (0 : Vec d) 1) (p / 2)
                    (fun x => ENNReal.ofReal
                      (variableMollifierConv (fun y => ε * X a (ε⁻¹ • y))
                        (indicatorSqNorm (ball (0 : Vec d) 1) F) x)))) ∧
    ∀ q : ℝ, 2 ≤ q → q < p →
      ∃ C' : ℝ, 0 < C' ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ X : CoefficientField d Λ → Vec d → ℝ, IsLipschitzScale P (s * d / 2) CX CL X →
      ∃ Y : ℝ → CoefficientField d Λ → ℝ,
        (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → OsBound P (Y ε) (s / 2) C') ∧
        ∀ᵐ a ∂P, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
          ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d),
            IsDivergenceFormSolution (fun x => a.field (ε⁻¹ • x)) (ball (0 : Vec d) 1) u g F →
              normalizedLqNorm (ball (0 : Vec d) (1 / 2)) (q / 2)
                  (fun x => ENNReal.ofReal
                    (mollifierConv ε (indicatorSqNorm (ball (0 : Vec d) 1) g) x)) ≤
                ENNReal.ofReal (Y ε a) *
                  ((PDE.eLpMeanNormOn (ball (0 : Vec d) 1) 2 (fun x => euclideanNorm (g x))) ^ 2 +
                    normalizedLqNorm (ball (0 : Vec d) 1) (p / 2)
                      (fun x => ENNReal.ofReal
                        (mollifierConv ε (indicatorSqNorm (ball (0 : Vec d) 1) F) x)))

/-- Maximal and mollified estimates with the common scale. -/
theorem theorem_7_1_of_one_le : theorem_7_1_statement_of_one_le := by
  intro d Λ s hd hΛ hs hs2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsd0 : 0 < s * d / 2 := by positivity
  have hsdd : s * d / 2 < d := by nlinarith
  obtain ⟨CX, CL, hCX, hCL, hX⟩ := lipschitzScale_exists_of_one_le d Λ (s * d / 2) hd hΛ hsd0 hsdd
  refine ⟨CX, CL, hCX, hCL, hX, fun p hp => ⟨?_, fun q hq hqp => ?_⟩⟩
  · obtain ⟨C, hC, hmax⟩ := theorem_7_1_maximal d Λ CL p (by omega) hΛ hCL hp
    refine ⟨C, hC, fun P _ X hXs => ?_⟩
    filter_upwards [hXs.2.2.2.2] with a ha ε hε _ u g F hsol
    exact hmax (rescaledCoefficientField a hε.ne') (fun x => ε * X a (ε⁻¹ • x))
      (rescaledScale_pos (fun x => zero_lt_one.trans_le (hXs.2.2.1 a x)) hε)
      (abs_rescaledScale_sub_le (hXs.2.2.2.1 a) hε)
      (ha.rescaledCoefficientField hε) u g F hsol
  · obtain ⟨C₁, hC₁, hmol⟩ := theorem_7_1_mollified d Λ CL p q (by omega) hΛ hCL hq hqp
    have hm : 0 < p * q / (2 * (p - q)) := by
      have : 0 < p - q := by linarith
      have : 0 < q := by linarith
      positivity
    obtain ⟨C₂, hC₂, hY⟩ :=
      exists_osBound_normalizedLqNorm_rescaledScale d s (p * q / (2 * (p - q))) CX hs hm
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun P hP X hXs => ?_⟩
    have : IsProbabilityMeasure P := hP.1
    refine ⟨fun ε a => C₁ * (normalizedLqNorm (ball (0 : Vec d) (1 / 2)) (p * q / (2 * (p - q)))
        (fun x => ENNReal.ofReal (X a (ε⁻¹ • x) ^ d))).toReal, fun ε hε _ => ?_, ?_⟩
    · exact (hY Λ CL P X hXs ε hε).2.2.const_mul hC₁
    · filter_upwards [hXs.2.2.2.2] with a ha ε hε hε2 u g F hsol
      have h := hmol (rescaledCoefficientField a hε.ne') (fun x => ε * X a (ε⁻¹ • x))
        (rescaledScale_pos (fun x => zero_lt_one.trans_le (hXs.2.2.1 a x)) hε)
        (abs_rescaledScale_sub_le (hXs.2.2.2.1 a) hε)
        (ha.rescaledCoefficientField hε) ε hε hε2 (le_rescaledScale (hXs.2.2.1 a) hε) u g F hsol
      beta_reduce at h ⊢
      rw [rescaledScale_div_pow (X a) hε] at h
      rwa [ENNReal.ofReal_mul hC₁.le, ENNReal.ofReal_toReal
        (normalizedLqNorm_rescaledScale_ne_top (hXs.2.2.2.1 a) hε hm)]

end QSH
