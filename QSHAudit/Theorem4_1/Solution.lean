import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41EnergyDensity
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Gradient

/-!
# Theorem 4.1: the proof

Proves the statement of `Challenge.lean` by the library theorems `QSH.theorem_4_1_gradient`,
`QSH.theorem_4_1_flux` and `QSH.theorem_4_1_energy`.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

theorem _root_.QSHAudit.Theorem4_1.theorem_4_1_gradient (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ (x : Vec d) (r : ℝ), 1 ≤ r →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y • (S.corrector e).grad a y) volume) ∧
        AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y • (S.corrector e).grad a y))
          s (C * r ^ (-(d : ℝ) / 2)) :=
  QSH.theorem_4_1_gradient hd hΛ hs0 hs2

end QSH
end

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

theorem _root_.QSHAudit.Theorem4_1.theorem_4_1_flux (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ (x : Vec d) (r : ℝ), 1 ≤ r →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y •
          ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e)) volume) ∧
        AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y •
            ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e)))
          s (C * r ^ (-(d : ℝ) / 2)) :=
  QSH.theorem_4_1_flux hd hΛ hs0 hs2

end QSH
end

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

theorem _root_.QSHAudit.Theorem4_1.theorem_4_1_energy (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ (x : Vec d) (r : ℝ), 1 ≤ r →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y *
          dot (e + (S.corrector e).grad a y)
            ((a y).mulVec (e + (S.corrector e).grad a y))) volume) ∧
        AEOsBound P (fun a => |∫ y, heatKernel x r y *
            ((1 / 2 : ℝ) * dot (e + (S.corrector e).grad a y)
                ((a y).mulVec (e + (S.corrector e).grad a y)) -
              (1 / 2 : ℝ) * dot e (S.homogenized.mulVec e))|)
          s (C * r ^ (-(d : ℝ) / 2)) :=
  QSH.theorem_4_1_energy hd hΛ hs0 hs1

end QSH
end
