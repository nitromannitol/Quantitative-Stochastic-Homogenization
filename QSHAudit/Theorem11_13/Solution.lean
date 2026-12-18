import QuantitativeStochasticHomogenization.Ch11.Sec05.Theorem1113

/-!
# Theorem 11.13: the proof

Proves the statement of `Challenge.lean` by the library theorem `QSH.theorem_11_13`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

theorem _root_.QSHAudit.Theorem11_13.theorem_11_13 (hd : 2 ≤ d) {Λ : ℝ} {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ M : ℝ, 1 ≤ M →
      ∃ X : Lagrangian d Λ K → ℝ,
        OsBound P X s (C * (K ^ (1 / s) + M ^ (1 / s))) ∧ (∀ L, 1 ≤ X L) ∧ ∀ᵐ L ∂P,
        ∀ R : ℝ, X L ≤ R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        H1 (ball 0 R) u g → L.IsSolution (ball 0 R) u g →
        1 / R * scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y) ≤ M →
        ∀ r : ℝ, X L ≤ r → 2 * r ≤ R →
          vectorRms volume (ball 0 r) g ≤
            C * (1 / R * scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y) +
              K) :=
  QSH.theorem_11_13 hd hs hsd

end QSH
end
