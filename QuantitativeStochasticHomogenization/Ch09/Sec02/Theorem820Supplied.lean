import QuantitativeStochasticHomogenization.Ch09.Sec01.InputsSupplied
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma99Assembly
import QuantitativeStochasticHomogenization.Ch09.Sec02.InputsSupplied
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma914Inputs
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820Proved

/-!
# Chapter 9 with Theorem 8.20 supplied

Compositions only, no step of the book. Theorem 8.20 is proved on main (`QSH.theorem_8_20`,
`Ch08/Sec06/Theorem820Proved.lean`). The compositions of Sections 9.1 and 9.2 that took it as a
named input (`lemma_9_9_of`, `lemma_9_6_of_inputs`, `lemma_9_18_of_inputs`) are closed here,
and so are those that depended on it through Lemmas 9.6 and 9.9:

* `lemma_9_9`, `lemma_9_6`, `lemma_9_5`, `lemma_9_10`, `theorem_9_1`: proved;
* `Lemma914.lemma_9_14_of_open_inputs`: Lemma 9.14 proved from Remark 4.28 and (4.147) (named inputs);
* `Lemma919.lemma_9_19_of_proved_inputs`: Lemma 9.19 proved from Remark 4.28, `duhamelTwoScale_statement` and (4.147) (named
  inputs);
* `lemma_9_18_of_open_inputs`: Lemma 9.18 proved from Lemma 9.15 and (9.70) (named inputs).
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

/-- **Lemma 9.9**: `lemma_9_9_of` with Theorem 8.20 supplied (`theorem_8_20`). -/
theorem lemma_9_9 : lemma_9_9_statement :=
  lemma_9_9_of theorem_8_20

/-- **Lemma 9.6**: `lemma_9_6_of_inputs` with Theorem 8.20 supplied (`theorem_8_20`). -/
theorem lemma_9_6 : lemma_9_6_statement :=
  lemma_9_6_of_inputs theorem_8_20

/-- **Lemma 9.5**: `lemma_9_5_of_inputs` with Lemma 9.6 supplied (`lemma_9_6`). -/
theorem lemma_9_5 : lemma_9_5_statement :=
  lemma_9_5_of_inputs lemma_9_6

/-- **Lemma 9.10**: `lemma_9_10_of_inputs` with Lemma 9.9 supplied (`lemma_9_9`). -/
theorem lemma_9_10 : lemma_9_10_statement :=
  lemma_9_10_of_inputs lemma_9_9

/-- **Theorem 9.1**: `theorem_9_1_of_inputs` with Lemmas 9.6 and 9.9 supplied (`lemma_9_6`,
`lemma_9_9`). -/
theorem theorem_9_1 : theorem_9_1_statement :=
  theorem_9_1_of_inputs lemma_9_6 lemma_9_9

/-- **Lemma 9.18 from Lemma 9.15 and (9.70)** (named inputs): `lemma_9_18_of_inputs` with
Theorem 8.20 supplied (`theorem_8_20`). -/
theorem lemma_9_18_of_open_inputs (h915 : lemma_9_15_statement)
    (h970 : estimate_9_70_statement) : lemma_9_18_statement :=
  lemma_9_18_of_inputs theorem_8_20 h915 h970

namespace Lemma914

/-- **Lemma 9.14** proved from Remark 4.28 and (4.147) (named inputs): `lemma_9_14_of_inputs` with
Theorem 9.1 and Lemma 9.6 supplied (`theorem_9_1`, `lemma_9_6`). The hypothesis `h427` is
that of `lemma_9_14_of`. -/
theorem lemma_9_14_of_open_inputs (h428 : remark_4_28_statement)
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
  lemma_9_14_of_inputs theorem_9_1 lemma_9_6 h428 h427

end Lemma914

namespace Lemma919

/-- **Lemma 9.19** proved from Remark 4.28, `duhamelTwoScale_statement` and (4.147) (named inputs):
`lemma_9_19_of_open_inputs` with Theorem 9.1 and Lemma 9.6 supplied (`theorem_9_1`,
`lemma_9_6`). -/
theorem lemma_9_19_of_proved_inputs (h428 : remark_4_28_statement)
    (hb20 : duhamelTwoScale_statement)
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
  lemma_9_19_of_open_inputs theorem_9_1 lemma_9_6 h428 hb20 h427

end Lemma919

end QSH
