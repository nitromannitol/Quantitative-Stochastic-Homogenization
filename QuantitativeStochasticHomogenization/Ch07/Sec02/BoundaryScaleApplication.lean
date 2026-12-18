import QuantitativeStochasticHomogenization.Ch07.Sec02.Theorem77Maximal
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleIdentity

/-!
# The stochastic application in Theorem 7.7

The threshold function in (7.29) is the macroscopic scale
`x ↦ ε * X ε a (ε⁻¹ • x)`. The two estimates of `IsBoundaryLipschitzScale`
already use that scale and the rescaled coefficient field. Positivity and the
2-Lipschitz bound carry over under this rescaling.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace QSH

/-- The estimate conjunct of Theorem 7.7 for any common boundary scale on the
original and auxiliary domains. -/
theorem theorem_7_7_estimate_of_maximal (hmax : theorem_7_7_maximal_statement)
    {d : ℕ} {Λ s CX CL : ℝ} {γ : ℝ≥0} {U V : Set (Vec d)}
    (hd : 1 ≤ d) (hΛ : 1 ≤ Λ) (hCL : 0 < CL) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hU : IsCkAlphaDomain 1 γ U) (hUb : Bornology.IsBounded U) (hV : IsLemma715Domain γ U V) :
    ∀ p : ℝ, 2 < p →
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ X : ℝ → CoefficientField d Λ → Vec d → ℝ,
        IsBoundaryLipschitzScale P U (s * d / 2) CX CL X →
        IsBoundaryLipschitzScale P V (s * d / 2) CX CL X →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ᵐ a ∂P,
        ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d),
          IsDivergenceFormSolution (fun x => a.field (ε⁻¹ • x)) (ball (0 : Vec d) 1 ∩ U) u g F →
          VanishesOnFrontierWithin (ball (0 : Vec d) 1) U u g →
            normalizedLqNorm (ball (0 : Vec d) (1 / 2) ∩ U) (p / 2)
                (coarsenedMaximalFunction (fun x => ε * X ε a (ε⁻¹ • x))
                  (indicatorSqNorm (ball (0 : Vec d) 1 ∩ U) g)) ≤
              ENNReal.ofReal C *
                ((PDE.eLpMeanNormOn (ball (0 : Vec d) 1 ∩ U) 2
                    (fun x => euclideanNorm (g x))) ^ 2 +
                  normalizedLqNorm (ball (0 : Vec d) 1 ∩ U) (p / 2)
                    (fun x => ENNReal.ofReal
                      (variableMollifierConv (fun y => ε * X ε a (ε⁻¹ • y))
                        (indicatorSqNorm (ball (0 : Vec d) 1 ∩ U) F) x))) := by
  intro p hp
  obtain ⟨C, hC, hdet⟩ := hmax d Λ CL p γ U hd hΛ hCL hp hγ hγ1 hU hUb V hV
  refine ⟨C, hC, fun P _ X hXU hXV ε hε hε2 => ?_⟩
  obtain ⟨-, -, hX1, hXlip⟩ := hXU.1 ε hε hε2
  filter_upwards [hXU.2 ε hε hε2, hXV.2 ε hε hε2] with a haU haV
  let ρ := fun x : Vec d => ε * X ε a (ε⁻¹ • x)
  have hρpos (x : Vec d) : 0 < ρ x := mul_pos hε (one_pos.trans_le (hX1 a _))
  have hρlip (x y : Vec d) : |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y) := by
    calc |ρ x - ρ y| = ε * |X ε a (ε⁻¹ • x) - X ε a (ε⁻¹ • y)| := by
           dsimp [ρ]
           rw [← mul_sub, abs_mul, abs_of_pos hε]
      _ ≤ ε * (2 * euclideanNorm (ε⁻¹ • x - ε⁻¹ • y)) :=
           mul_le_mul_of_nonneg_left (hXlip a _ _) hε.le
      _ = 2 * euclideanNorm (x - y) := by
           rw [← smul_sub, euclideanNorm_smul_eq_abs_mul, abs_of_pos (inv_pos.mpr hε),
             show ε * (2 * (ε⁻¹ * euclideanNorm (x - y))) =
               (ε * ε⁻¹) * (2 * euclideanNorm (x - y)) by ring,
             mul_inv_cancel₀ hε.ne', one_mul]
  exact hdet (rescaledCoefficientField a hε.ne') ρ hρpos hρlip haU.1 haU.2 haV.2

end QSH
