import QuantitativeStochasticHomogenization.Ch04.Sec06.Remark428
import QuantitativeStochasticHomogenization.Ch09.Sec02.Duhamel974

/-!
# Chapter 9 with Remark 4.28 supplied

the bounded-class form of Remark 4.28 (`remark_4_28_statement`), is proved
(`remark_4_28`, `Ch04/Sec06/Remark428.lean`, under the statement erratum E-4.28-f and the
filled gaps recorded there). This file supplies it to the compositions of Chapter 9 that took
it as the named input `h428`. The remaining named inputs are (4.147) of Proposition 4.27 (`h427`)
and, for (9.73) and Theorem 9.12, Lemma 9.15 (`h915`). These are compositions; there is no new
step.
-/

open MeasureTheory

namespace QSH

namespace Lemma914

/-- **Lemma 9.14** proved from (4.147) (named input): `lemma_9_14_of_open_inputs` with Remark 4.28
supplied (`remark_4_28`). -/
theorem lemma_9_14_of_estimate_4_147
    (h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r)))) :
    lemma_9_14_statement :=
  lemma_9_14_of_open_inputs remark_4_28 h427

end Lemma914

namespace Lemma919

/-- **Lemma 9.19** proved from (4.147) (named input): `lemma_9_19_of_remaining_inputs` with Remark 4.28
supplied (`remark_4_28`). -/
theorem lemma_9_19_of_estimate_4_147
    (h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r)))) :
    lemma_9_19_statement :=
  lemma_9_19_of_remaining_inputs remark_4_28 h427

end Lemma919

/-- **(9.73) proved from Lemma 9.15 and (4.147)** (named inputs):
`induction_9_73_of_remaining_inputs` with Remark 4.28 supplied (`remark_4_28`). -/
theorem induction_9_73_of_lemma_9_15_and_estimate_4_147 (h915 : lemma_9_15_statement)
    (h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r)))) :
    induction_9_73_statement :=
  induction_9_73_of_remaining_inputs h915 remark_4_28 h427

/-- **Theorem 9.12 proved from Lemma 9.15 and (4.147)** (named inputs):
`theorem_9_12_of_remaining_inputs` with Remark 4.28 supplied (`remark_4_28`). -/
theorem theorem_9_12_of_lemma_9_15_and_estimate_4_147 (h915 : lemma_9_15_statement)
    (h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r)))) :
    theorem_9_12_statement :=
  theorem_9_12_of_remaining_inputs h915 remark_4_28 h427

end QSH
