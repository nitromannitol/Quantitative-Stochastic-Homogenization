import QuantitativeStochasticHomogenization.Ch09.Sec02.Remark428Supplied
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma915Two
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma917Of
import QuantitativeStochasticHomogenization.Ch09.Sec02.Theorem820Supplied
import QuantitativeStochasticHomogenization.Ch09.Sec02.InputsSupplied

/-!
# Chapter 9 from (4.147)

Chapter 9 from (4.147). The closure is `Closure427.lean`: one-line instantiations of these theorems
at `QSH.proposition_4_27_h427` (Proposition 4.27, `Ch04/Sec06/Proposition427.lean`).

Each theorem below takes one hypothesis, `h427`, the form of (4.147) of Proposition 4.27 used by
`Lemma914.lemma_9_14_of_estimate_4_147` (`d = 2`, every `Λ > 1`), and proves the row's
`*_statement` by composition of the `_of_` theorems of Chapter 9: Lemmas 9.14, 9.15, 9.17,
9.18, 9.19, (9.70), (9.73), Theorem 9.12 and Corollary 9.13. These are compositions; there is
no new step.
-/

open MeasureTheory

namespace QSH

/-- **Lemma 9.14 from (4.147)** (named input `h427`):
`Lemma914.lemma_9_14_of_estimate_4_147` (with `remark_4_28` supplied). -/
theorem lemma_9_14_of_h427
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
  Lemma914.lemma_9_14_of_estimate_4_147 h427

/-- **(9.70) from (4.147)** (named input `h427`):
`estimate_9_70_of_lemma_9_14` with Lemma 9.14 from `lemma_9_14_of_h427`. -/
theorem estimate_9_70_of_h427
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
    estimate_9_70_statement :=
  estimate_9_70_of_lemma_9_14 (lemma_9_14_of_h427 h427)

/-- **Lemma 9.15 from (4.147)** (named input `h427`):
`Lemma915.lemma_9_15_of` with (9.70) from `estimate_9_70_of_h427`. -/
theorem lemma_9_15_of_h427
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
    lemma_9_15_statement :=
  Lemma915.lemma_9_15_of (estimate_9_70_of_h427 h427) h427

/-- **Lemma 9.17 from (4.147)** (named input `h427`):
`lemma_9_17_of` with Lemma 9.15 from `lemma_9_15_of_h427`. -/
theorem lemma_9_17_of_h427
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
    lemma_9_17_statement :=
  lemma_9_17_of (lemma_9_15_of_h427 h427)

/-- **Lemma 9.18 from (4.147)** (named input `h427`):
`lemma_9_18_of_open_inputs` (Theorem 8.20 supplied) with
Lemma 9.15 and (9.70) from `h427`. -/
theorem lemma_9_18_of_h427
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
    lemma_9_18_statement :=
  lemma_9_18_of_open_inputs (lemma_9_15_of_h427 h427) (estimate_9_70_of_h427 h427)

/-- **Lemma 9.19 from (4.147)** (named input `h427`):
`Lemma919.lemma_9_19_of_estimate_4_147` (with `remark_4_28` supplied). -/
theorem lemma_9_19_of_h427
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
  Lemma919.lemma_9_19_of_estimate_4_147 h427

/-- **(9.73) from (4.147)** (named input `h427`):
`induction_9_73_of_lemma_9_15_and_estimate_4_147` with
Lemma 9.15 from `lemma_9_15_of_h427`. -/
theorem induction_9_73_of_h427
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
  induction_9_73_of_lemma_9_15_and_estimate_4_147 (lemma_9_15_of_h427 h427) h427

/-- **Theorem 9.12 from (4.147)** (named input `h427`):
`theorem_9_12_of_lemma_9_15_and_estimate_4_147` with
Lemma 9.15 from `lemma_9_15_of_h427`. -/
theorem theorem_9_12_of_h427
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
  theorem_9_12_of_lemma_9_15_and_estimate_4_147 (lemma_9_15_of_h427 h427) h427

/-- **Corollary 9.13 from (4.147)** (named input `h427`):
`corollary_9_13_of_inputs` (both `d = 2` and `d > 2`;
Proposition E.1 supplied) with Theorem 9.12 from `theorem_9_12_of_h427`. -/
theorem corollary_9_13_of_h427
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
    corollary_9_13_statement :=
  corollary_9_13_of_inputs (theorem_9_12_of_h427 h427)

end QSH
