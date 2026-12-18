import QuantitativeStochasticHomogenization.Ch03.Sec02.Theorem33

/-!
# Theorem 3.3: the proof

Proves the statement of `Challenge.lean` by the library theorem `QSH.theorem_3_3`.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ}

section Theorem33

theorem _root_.QSHAudit.Theorem3_3.theorem_3_3 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
        ∀ R : ℝ, X a ≤ R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        MemLp u 2 (volume.restrict (ball 0 R)) →
        (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 R))) →
        HasWeakGradient (ball 0 R) u g →
        HasWeakDivergence (ball 0 R) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
        ∀ r : ℝ, X a ≤ r → r ≤ R →
          1 / r * scalarRms volume (ball 0 r) (fun x => u x - ⨍ y in ball 0 r, u y) ≤
            C / R * scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y) ∧
          scalarRms volume (ball 0 r) u ≤ C * scalarRms volume (ball 0 R) u :=
  QSH.theorem_3_3 hd hΛ hs hsd

end Theorem33
end QSH
end
