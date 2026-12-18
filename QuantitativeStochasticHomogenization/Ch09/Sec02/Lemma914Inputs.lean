import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma914TwoDimAssembly
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationProof
import QuantitativeStochasticHomogenization.AppE.PropositionE1Holds

/-!
# Lemma 9.14 with Proposition E.1 and (9.3) supplied

Armstrong–Kuusi–Mourrat, Lemma 9.14 (pp. 373–375). `lemma_9_14_of` takes Proposition E.1
(`hE1`) and (9.3) in the form `correctorRepresentation_9_3_statement` (`hb23`) as hypotheses. Both are proved:
Proposition E.1 by `propositionE1_holds`, and (9.3) by `QSH.correctorRepresentation_9_3` (filled
gap). This module supplies them.

* `lemma_9_14_of_inputs`: Lemma 9.14 (all `d ≥ 2`; the case `d > 2`, `lemma_9_14_three_le_of`,
  is used only inside `lemma_9_14_of`), proved from Theorem 9.1, Lemma 9.6, Remark 4.28 and (4.147)
  (named inputs).
* `lemma_9_19_of_open_inputs`: Lemma 9.19 from `lemma_9_19_of_inputs` with Lemma 9.14 supplied
  by `lemma_9_14_of_inputs`, i.e. from Theorem 9.1, Lemma 9.6, Remark 4.28, `duhamelTwoScale_statement` and (4.147) (named
  inputs).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

namespace Lemma914

/-- **Lemma 9.14** (pp. 373–375), proved from Theorem 9.1, Lemma 9.6, Remark 4.28, (4.147)
(named inputs); Proposition E.1 and (9.3) supplied (`propositionE1_holds`,
`QSH.correctorRepresentation_9_3`). The hypothesis `h427` is that of `lemma_9_14_of`. -/
theorem lemma_9_14_of_inputs (h91 : theorem_9_1_statement) (h96 : lemma_9_6_statement)
    (h428 : remark_4_28_statement)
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
  lemma_9_14_of (fun d _ Λ _ => propositionE1_holds d Λ) h91 h96
    (fun _ => correctorRepresentation_9_3) h428 h427

end Lemma914

namespace Lemma919

/-- **Lemma 9.19** from Theorem 9.1, Lemma 9.6, Remark 4.28, `duhamelTwoScale_statement` and (4.147) (named inputs):
`lemma_9_19_of_inputs` with Lemma 9.14 supplied by `Lemma914.lemma_9_14_of_inputs`. -/
theorem lemma_9_19_of_open_inputs (h91 : theorem_9_1_statement) (h96 : lemma_9_6_statement)
    (h428 : remark_4_28_statement) (hb20 : duhamelTwoScale_statement)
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
  lemma_9_19_of_inputs (Lemma914.lemma_9_14_of_inputs h91 h96 h428 h427) hb20 h427

end Lemma919

end QSH
