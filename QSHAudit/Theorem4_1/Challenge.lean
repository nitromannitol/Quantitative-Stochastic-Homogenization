import Mathlib
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppA.OsNotation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec04FirstOrderCorrectors
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch04.Opening
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Theorem 4.1

Armstrong–Kuusi–Mourrat, Theorem 4.1, as stated in the library by `QSH.theorem_4_1_gradient`,
`QSH.theorem_4_1_flux` and `QSH.theorem_4_1_energy`. The statements are copied from the library. The
definitions they use are copied into the vocabulary files imported above, which import only Mathlib.
The proofs are left as `sorry`. `Solution.lean` proves the same statements from the library, and the
comparator checks that each statement agrees with its copy, definitions included.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **Theorem 4.1, (4.2)**, `s ∈ (0, 2)`, every `S`: `|∫ Φ_{x,r} ∇φ_e| ≤ O_s(C r^{-d/2})` for
`e ∈ B₁`, `x ∈ ℝ^d`, `r ≥ 1`. -/
theorem _root_.QSHAudit.Theorem4_1.theorem_4_1_gradient (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ (x : Vec d) (r : ℝ), 1 ≤ r →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y • (S.corrector e).grad a y) volume) ∧
        AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y • (S.corrector e).grad a y))
          s (C * r ^ (-(d : ℝ) / 2)) :=
  sorry

end QSH
end

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **Theorem 4.1, (4.3)**, `s ∈ (0, 2)`, every `S`:
`|∫ Φ_{x,r} (a(e + ∇φ_e) − āe)| ≤ O_s(C r^{-d/2})`. -/
theorem _root_.QSHAudit.Theorem4_1.theorem_4_1_flux (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ (x : Vec d) (r : ℝ), 1 ≤ r →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y •
          ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e)) volume) ∧
        AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y •
            ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e)))
          s (C * r ^ (-(d : ℝ) / 2)) :=
  sorry

end QSH
end

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **Theorem 4.1, (4.4)**, for `s ∈ (0, 1)` (the book's argument; see the header), every `S`:
`|∫ Φ_{x,r} (½(e + ∇φ_e)·a(e + ∇φ_e) − ½ e·āe)| ≤ O_s(C r^{-d/2})`.

STATEMENT ERRATUM (E-4.4-s): (4.4) is proved for s ∈ (0, 1). For s ∈ [1, 2) the printed step
(the triangle inequality with (4.128)) bounds the nonnegative quadratic term `½∫Φ_r δ·aδ` only as
`O_{s/2}(Cr^{−d})`, s/2 < 1 (ERRATUM E-4.4-s / E-4.138-s). Not shown false. Slightly larger s is
reachable in d ⩾ 3 through (4.5), but no other result needs it. -/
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
  sorry

end QSH
end
