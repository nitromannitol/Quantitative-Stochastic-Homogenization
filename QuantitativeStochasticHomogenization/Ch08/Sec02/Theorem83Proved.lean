import QuantitativeStochasticHomogenization.Ch08.Sec02.GlobalMeyersEstimate
import QuantitativeStochasticHomogenization.Ch08.Sec02.Theorem83
import QuantitativeStochasticHomogenization.Ch08.Sec02.Theorem83Random
import QuantitativeStochasticHomogenization.Ch08.Sec04.CauchyDirichletFieldSource
import QuantitativeStochasticHomogenization.Ch08.Sec06.CaloricDimensionRandom

/-!
# Section 8.2: Theorem 8.3 and Lemmas 8.4-8.6

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.2. The reductions of Lemmas 8.4-8.6 and of Theorem 8.3 to the global Meyers estimate
(8.17) (`lemma_8_4_of_inputs`, `lemma_8_5`, `lemma_8_6_of_inputs`, `theorem_8_3_of_meyers`,
`theorem_8_3_random_of`) are applied to `meyers_8_17`:

* `lemma_8_4`, `lemma_8_5_holds`, `lemma_8_6`: Lemmas 8.4, 8.5 and 8.6;
* `theorem_8_3`: the deterministic form (8.21) of Theorem 8.3;
* `theorem_8_3_random`: the printed random form (8.13) of Theorem 8.3.

The results of Sections 8.3-8.6 whose only remaining input was the random form of Theorem 8.3
follow: `theorem_8_7` (Theorem 8.7), `remark_8_8` (Remark 8.8), `theorem_8_12_per_k_holds`
(Theorem 8.12 in the per-`k` form), `caloricGrowthSpace_dimension` (the random half of (8.39)),
`caloricA1Classification` (`A_1(Q_∞) = {c + ℓ_ξ + φ_ξ}`) and `theorem_8_20_of_scaleInputs`
(Theorem 8.20 given `Theorem820ScaleInputs`).
-/

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Lemma 8.4** (AKM 19164-19318), from the global Meyers estimate (8.17) (`meyers_8_17`). -/
theorem lemma_8_4 : lemma_8_4_statement :=
  lemma_8_4_of_inputs meyers_8_17

/-- **Lemma 8.5**, from the global Meyers estimate (8.17) (`meyers_8_17`). The name `lemma_8_5`
is taken by the reduction `lemma_8_5 (h3 : meyers_8_17_statement)`. -/
theorem lemma_8_5_holds : lemma_8_5_statement :=
  lemma_8_5 meyers_8_17

/-- **Lemma 8.6**, from the global Meyers estimate (8.17) (`meyers_8_17`). -/
theorem lemma_8_6 : lemma_8_6_statement :=
  lemma_8_6_of_inputs meyers_8_17

/-- **Theorem 8.3**, the deterministic form (8.21), from the global Meyers estimate (8.17)
(`meyers_8_17`). -/
theorem theorem_8_3 : theorem_8_3_statement :=
  theorem_8_3_of_meyers meyers_8_17

/-- **Theorem 8.3**, the printed random form (8.13), from the deterministic form (8.21)
(`theorem_8_3`) and the stochastic input (`theorem_8_3_random_of`). -/
theorem theorem_8_3_random : theorem_8_3_random_statement :=
  theorem_8_3_random_of theorem_8_3

/-- **Theorem 8.7**, from Theorem 8.3 (random form) (`theorem_8_7_of_theorem_8_3_only`). -/
theorem theorem_8_7 : theorem_8_7_statement :=
  theorem_8_7_of_theorem_8_3_only theorem_8_3_random

/-- **Remark 8.8**, from Theorem 8.3 (random form) (`remark_8_8_of_theorem_8_3_only`). -/
theorem remark_8_8 : remark_8_8_statement :=
  remark_8_8_of_theorem_8_3_only theorem_8_3_random

/-- **Theorem 8.12 for every `k`**, per-`k` form, from Theorem 8.3 (random form)
(`theorem_8_12_per_k_of_8_3`). The name `theorem_8_12_per_k` is taken by the conditional form
of `Ch08/Sec04/Theorem812.lean`. -/
theorem theorem_8_12_per_k_holds {Λ s : ℝ} (k : ℕ) :
    parabolicStatementI d Λ s k ∧ parabolicStatementII d Λ s k ∧
      parabolicStatementIII d Λ s k :=
  theorem_8_12_per_k_of_8_3 theorem_8_3_random k

/-- **The random half of (8.39)**, from Theorem 8.3 (random form)
(`caloricGrowthSpace_dimension_of_8_3`). -/
theorem caloricGrowthSpace_dimension (d : ℕ) (Λ : ℝ) :
    caloricGrowthSpace_dimension_statement d Λ :=
  caloricGrowthSpace_dimension_of_8_3 theorem_8_3_random d Λ

/-- **`A_1(Q_∞) = {c + ℓ_ξ + φ_ξ}`**, from Theorem 8.3 (random form)
(`caloricA1Classification_of_8_3`). -/
theorem caloricA1Classification : CaloricA1Classification :=
  caloricA1Classification_of_8_3 theorem_8_3_random

/-- **Theorem 8.20** given `Theorem820ScaleInputs`, from Theorem 8.3 (random form)
(`theorem_8_20_of_scaleInputs_8_3_only`). -/
theorem theorem_8_20_of_scaleInputs (hS : Theorem820ScaleInputs) : theorem_8_20_statement :=
  theorem_8_20_of_scaleInputs_8_3_only hS theorem_8_3_random

end QSH
