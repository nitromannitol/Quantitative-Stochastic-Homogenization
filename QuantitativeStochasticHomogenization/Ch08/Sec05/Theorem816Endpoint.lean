import QuantitativeStochasticHomogenization.Ch08.Sec05.Theorem816Mixed
import QuantitativeStochasticHomogenization.Ch07.Sec01.LipschitzScaleEndpoint

/-!
# Theorem 8.16 including the unit ellipticity ratio

The scale of Remark 3.13 applies to the full parameter range.
-/

open MeasureTheory Set Filter
open scoped ENNReal
namespace QSH

/-- The corrected statement with the full range of Λ. -/
def theorem_8_16_random_statement_of_one_le : Prop :=
  ∀ (d : ℕ) (Λ s : ℝ), 2 ≤ d → 1 ≤ Λ → 0 < s → s < d →
  ∃ CX CL : ℝ, 0 < CX ∧ 0 < CL ∧
    (∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
      ∃ X : CoefficientField d Λ → Vec d → ℝ, IsLipschitzScale Pr s CX CL X) ∧
    ∀ (α₁ K γ KH : ℝ), 0 < α₁ → 0 < K → 0 < γ → 0 < KH →
    ∃ C : ℝ, 0 < C ∧ ∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
    ∀ X : CoefficientField d Λ → Vec d → ℝ, IsLipschitzScale Pr s CX CL X →
    ∀ (P : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (DDP : CoefficientField d Λ → ℝ → Vec d → Vec d → Mat d)
      (DG : CoefficientField d Λ → Vec d → Vec d → Vec d)
      (DDG : CoefficientField d Λ → Vec d → Vec d → Mat d),
    (∀ a, IsParabolicGreenFunction a (P a) (DxP a) (DyP a)) →
    (∀ a, IsParabolicGreenRegular a (P a) (DxP a) (DyP a) (DDP a)) →
    (∀ a, NashAronsonUpperBound (P a) α₁ K) →
    (∀ a, NashHolderOscillation (P a) γ KH) →
    (∀ a y, HasWeakGradient {y}ᶜ (fun x => ellipticGreenOf (P a) x y) (fun x => DG a x y) ∧
      HasWeakDivergence {y}ᶜ (fun x => (a x).mulVec (DG a x y)) (fun _ => 0) ∧
      ∀ (x : Vec d) (R : ℝ), R < euclideanNorm (x - y) →
        ∀ i : Fin d, MemLp (fun x' => DG a x' y i) 2 (volume.restrict (ball x R))) →
    (∀ a, ∀ᵐ x, (∀ i : Fin d,
        HasWeakGradient {x}ᶜ (fun y => DG a x y i) (fun y j => DDG a x y i j) ∧
      HasWeakDivergence {x}ᶜ (fun y => (a y).mulVec (fun j => DDG a x y i j)) (fun _ => 0)) ∧
      ∀ (y' : Vec d) (R : ℝ), R < euclideanNorm (y' - x) →
        ∀ i j : Fin d, MemLp (fun y => DDG a x y i j) 2 (volume.restrict (ball y' R))) →
    (∀ a, AEStronglyMeasurable (fun q : Vec d × Vec d => DG a q.1 q.2) volume) →
    (∀ a, AEStronglyMeasurable (fun q : Vec d × Vec d => DDG a q.1 q.2) volume) →
    ∀ᵐ a ∂Pr,
    (∀ x y : Vec d, X a x < euclideanNorm (x - y) / 2 →
      ∀ r : ℝ, X a x ≤ r → r ≤ euclideanNorm (x - y) / 2 →
        MemLp (fun x' => DG a x' y) 2 (volume.restrict (ball x r)) ∧
        setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DG a x' y)) ≤
          ENNReal.ofReal (C * euclideanNorm (x - y) ^ (1 - (d : ℝ)))) ∧
    (∀ x y : Vec d, X a y < euclideanNorm (y - x) / 2 →
      ∀ r : ℝ, X a y ≤ r → r ≤ euclideanNorm (y - x) / 2 →
        MemLp (fun y' => DG a y' x) 2 (volume.restrict (ball y r)) ∧
        setMeanLpNorm volume (ball y r) 2 (fun y' => euclideanNorm (DG a y' x)) ≤
          ENNReal.ofReal (C * euclideanNorm (y - x) ^ (1 - (d : ℝ)))) ∧
    ∀ x y : Vec d, max (X a x) (X a y) < euclideanNorm (x - y) / 4 →
      ∀ r r' : ℝ, X a x ≤ r → r ≤ euclideanNorm (x - y) / 4 →
        X a y ≤ r' → r' ≤ euclideanNorm (x - y) / 4 →
        MemLp (fun q : Vec d × Vec d => fun i j => DDG a q.1 q.2 i j) 2
          (volume.restrict (ball x r ×ˢ ball y r')) ∧
        setMeanLpNorm volume (ball x r ×ˢ ball y r') 2 (fun q => matFrobeniusNorm (DDG a q.1 q.2)) ≤
          ENNReal.ofReal (C * euclideanNorm (x - y) ^ (-(d : ℝ)))

/-- Apply the deterministic result on the event of the scale estimate. -/
theorem theorem_8_16_random_of_one_le : theorem_8_16_random_statement_of_one_le := by
  intro d Λ s hd hΛ hs hsd
  obtain ⟨CX, CL, hCX, hCL, hX⟩ := lipschitzScale_exists_of_one_le d Λ s hd hΛ hs hsd
  refine ⟨CX, CL, hCX, hCL, hX, fun α₁ K γ KH hα₁ hK hγ hKH => ?_⟩
  obtain ⟨C, hC, h⟩ := theorem_8_16 d Λ α₁ K γ KH CL hd hΛ hα₁ hK hγ hKH hCL
  refine ⟨C, hC, fun Pr _ X hXs P DxP DyP DDP DG DDG h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
  filter_upwards [hXs.2.2.2.2] with a ha
  exact h a (P a) (DxP a) (DyP a) (DDP a) (DG a) (DDG a) (X a) (h1 a) (h2 a) (h3 a) (h4 a)
    (h5 a) (h6 a) (h7 a) (h8 a) (hXs.2.2.1 a) ha

end QSH
