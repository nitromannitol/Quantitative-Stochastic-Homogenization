import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Full

/-!
# Theorem 3.8: the proof

Proves the statement of `Challenge.lean` by the library theorem `QSH.theorem_3_8_full`.
-/

open MeasureTheory Module

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

theorem _root_.QSHAudit.Theorem3_8.theorem_3_8_full (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ (C : ℕ → ℝ) (CX : ℝ), (∀ k, 0 ≤ C k) ∧ 0 < CX ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ (∀ᵐ a ∂P, ∀ k : ℕ,
      (∀ u ∈ solutionGrowthSpace a k, ∃ p ∈ harmonicPolys (homogenizedMatrix P) k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
          C k * R ^ (-δ) * scalarRms volume (ball 0 R) p) ∧
      (∀ p ∈ harmonicPolys (homogenizedMatrix P) k, ∃ u ∈ solutionGrowthSpace a k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
          C k * R ^ (-δ) * scalarRms volume (ball 0 R) p) ∧
      (∀ R : ℝ, X a ≤ R → ∀ u, IsSolutionBall a R u → ∃ φ ∈ solutionGrowthSpace a k,
        ∀ r : ℝ, X a ≤ r → r ≤ R → scalarRms volume (ball 0 r) (fun x => u x - φ x) ≤
          C k * (r / R) ^ (k + 1) * scalarRms volume (ball 0 R) u)) ∧
    (∀ᵐ a ∂P, ∀ k : ℕ, FiniteDimensional ℝ (classSpan (solutionGrowthSpace a k)) ∧
      finrank ℝ (classSpan (solutionGrowthSpace a k)) =
        finrank ℝ (classSpan (harmonicPolys (homogenizedMatrix P) k)) ∧
      finrank ℝ (classSpan (harmonicPolys (homogenizedMatrix P) k)) =
        if k = 0 then 1 else (d + k - 1).choose k + (d + k - 2).choose (k - 1)) :=
  QSH.theorem_3_8_full hd hΛ hs hsd

end QSH
end
