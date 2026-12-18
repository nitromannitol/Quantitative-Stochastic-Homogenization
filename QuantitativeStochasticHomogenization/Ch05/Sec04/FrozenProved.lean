import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenFromCompactTests
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestFiniteBallProof
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421Bridge

/-!
# The frozen statements E1–E7

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Theorem 4.1, (4.126), Lemma 5.24, Lemma 5.29 and (5.85), with constants chosen before the law.

The common input to E1–E7 is Proposition 4.11 proved from Lemmas 4.21 and 4.22
on the classes `FlucLaw`. In E6 use the fluctuation estimate at `α = d/2`
to put every admissible law in a single such class, then apply Lemmas 4.21
and 4.22 at that same exponent. The finite-ball and single-slope estimates
below remain available independently from the compact-test argument.

The proofs of E1–E7 are stated here and not after the markers of the files under `Frozen/`: each
of these files is imported by the modules of its proof, whose last steps have the frozen
proposition as their type (for E1, `Frozen.AveragedCorrectorGradient` is imported by
`Ch04.Opening.Theorem41`, which `FrozenFromCompactTests` imports), so a proof in the file itself
would close an import cycle.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- **The estimate with compact tests** for every `d ≥ 2`, `Λ > 1` and `k > 0`. -/
theorem uniformCompactTestFiniteBall : UniformCompactTestFiniteBall :=
  fun _ hd _ hΛ _ hk => compactTestFiniteBall hd hΛ hk

/-- **The finite-ball observation of the proof of Lemma 4.21** at every order `k > 0`. -/
theorem finiteBallObservation_holds {d : ℕ} (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∀ k : ℝ, 0 < k → ∃ σ θ : ℝ, 0 < σ ∧ σ ≤ 1 / 2 ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧
      FiniteBallObservation d Λ σ θ k :=
  finiteBallObservation_of_uniformCompactTests uniformCompactTestFiniteBall hd hΛ

/-- Departure from the printed proof: in the proof of Lemma
4.21, the printed route (Steps 1-6: (4.93); Step 2 with v_j, Poincaré, Fluc(s, α), Lemmas
4.16-4.17; Steps 3 and 5 with (4.90), Lemma 4.20, Theorem 3.8 at order m; Step 4 with Theorem
3.8 (iii)_1 and Caccioppoli) is replaced by: corrected-coordinate competitor and the linear
estimate (Step 2), compact tests (Steps 3, 5), Theorem C of Armstrong–Kuusi–Loher (Step 4), no
Step 1; on the classes `LinearLaw`; the printed step is correct. Proposition 4.11
(`uniformLocalizationEstimates_holds`) follows the printed route.

**The single-slope estimate on the classes `LinearLaw`**. -/
theorem uniformLinearSlopeEstimates_holds : UniformLinearSlopeEstimates :=
  uniformLinearSlopeEstimates_of_compactTests uniformCompactTestFiniteBall

/-- **Proposition 4.11 at the exponents of the bootstrap, with constants chosen before the law**,
by the printed route (pp. 155–163): fix (4.84) and suppose
`Fluc(s, α)` (4.85); `Fluc(s, α)` feeds Lemma 4.21 directly, Lemma 4.21 (4.91) and Lemma 4.22 on
the classes `FlucLaw s α C` (`flucApproximationEstimates_holds`, from `lemma_4_21_printed`
through `lemma_4_22_origin` and the translation of the law to every centre), with the localized
families `V_r^δ` built at the same `α`; the localization estimate with one constant for all laws
and the localized field of one localized family complete the proof
(`uniformLocalizationEstimates_of_flucApproximation`). -/
theorem uniformLocalizationEstimates_holds {d : ℕ} (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    UniformLocalizationEstimates d Λ :=
  uniformLocalizationEstimates_of_flucApproximation hΛ (flucApproximationEstimates_holds hd hΛ)

private theorem printedBootstrapInputs (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 < Λ) :
    UniformGaussianInputs d Λ ∧ UniformImprovementOfAdditivity d Λ ∧
      UniformLocalizationEstimates d Λ :=
  ⟨uniformGaussianInputs_holds hd hΛ, uniformImprovementOfAdditivity_holds hd hΛ,
    uniformLocalizationEstimates_holds hd hΛ⟩

/-- **The Gaussian gradient bound at the exponent `d/2` with one constant for all laws**. -/
theorem uniformLinearAverageEstimate_holds : UniformLinearAverageEstimate :=
  uniformLinearAverageEstimate_of_uniform_inputs printedBootstrapInputs

/-- **Theorem 4.6 (i) with constants chosen before the law**: Proposition 3.21, the heat
identity (H) and Proposition 4.11 by the printed route (Lemmas 4.21-4.22 on the classes `FlucLaw`,
`flucApproximationEstimates_holds`). -/
theorem uniformAdditivityJ1_holds : UniformAdditivityJ1 :=
  uniformAdditivityJ1_of_rate_heat_pilot uniformGaussianCorrectorRate_holds
    uniformHeatPathwiseKernel fun _ hd _ hΛ =>
      pilotLocalizationEstimates_of_flucApproximation hΛ (flucApproximationEstimates_holds hd hΛ)

/-- **Theorem 4.6 (iii) with constants chosen before the law**: the Gaussian inputs, Proposition
4.10 and Proposition 4.11 by the printed route (`uniformLocalizationEstimates_holds`). -/
theorem uniformFluctuationJ1_holds : UniformFluctuationJ1 :=
  uniformFluctuationJ1_of_uniform_inputs printedBootstrapInputs

/-- **(5.58) with a constant chosen before the law**. -/
theorem uniformEnergyEstimate_holds :
    ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
        EnergyEstimate P S.homogenized C₀ :=
  uniformEnergyEstimate_of_uniform_inputs fun _ hd _ hΛ =>
    ⟨uniformGaussianInputs_holds hd hΛ, uniformImprovementOfAdditivity_holds hd hΛ,
      uniformLocalizationEstimates_holds hd hΛ, uniformExpectationEstimates_holds hd hΛ⟩

/-- **E1, Theorem 4.1** (`QSH.Frozen.averagedCorrectorGradient`). -/
theorem averagedCorrectorGradient_holds : QSH.Frozen.averagedCorrectorGradient :=
  averagedCorrectorGradient_of_uniform_inputs printedBootstrapInputs

/-- **E2, Lemma 5.29 (ii)** (`QSH.Frozen.blockBoundary`). -/
theorem blockBoundary_holds : QSH.Frozen.blockBoundary :=
  blockBoundary_of_uniform_inputs printedBootstrapInputs

/-- **E3, Lemma 5.29 (iii)** (`QSH.Frozen.blockChange`). -/
theorem blockChange_holds : QSH.Frozen.blockChange :=
  blockChange_of_uniform_inputs printedBootstrapInputs

/-- **E4, Lemma 5.29 (i)** (`QSH.Frozen.blockCLT`). -/
theorem blockCLT_holds : QSH.Frozen.blockCLT :=
  blockCLT_of_uniform_inputs printedBootstrapInputs

/-- **E5, Lemma 5.24** (`QSH.Frozen.coarsenedCoefficientEstimates`). -/
theorem coarsenedCoefficientEstimates_holds : QSH.Frozen.coarsenedCoefficientEstimates :=
  coarsenedCoefficientEstimates_of_energyEstimate uniformEnergyEstimate_holds

/-- **E6, (5.85)**. Use (4.91) and Lemma 4.22 with the constant in Theorem 4.6 (iii)
for the whole class of admissible laws. -/
theorem localizedEnergy_holds : QSH.Frozen.localizedEnergy := by
  refine localizedEnergy_of_uniformApproximation aemeasurable_J1Heat_of_lawHypotheses ?_
  intro d hd Λ s δ γ hΛ hs1 hs2 hδ hγ1 hγ2
  have hs : 0 < s := by linarith
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hα : 0 < (d : ℝ) / 2 := by linarith
  have hγ : 0 < γ := lt_trans (by positivity) hγ1
  have hcap := lt_of_lt_of_le hγ2 (min_le_right _ _)
  have hdim := lt_of_lt_of_le hγ2 (min_le_left _ _)
  obtain ⟨σ, θ, C₀, hσ, hσ2, hθ, hθ2, hC₀, happ⟩ :=
    flucApproximationEstimates_holds hd hΛ δ s _ γ hδ hs hs2 hα le_rfl hγ hcap hdim
  obtain ⟨CF, hCF, hF⟩ := exists_uniform_flucEstimateAt_half_dim hd
    (uniformBaseFluctuation_holds hd hΛ) (uniformImprovementOfAdditivity_holds hd hΛ)
    (uniformLocalizationEstimates_holds hd hΛ) hs hs2
  obtain ⟨C, hC, hest⟩ := happ CF hCF
  refine ⟨(d : ℝ) / 2, σ, θ, C₀, C, ⟨hα, le_rfl, hcap, hσ, hσ2, hθ, hθ2, hC₀, hC⟩, ?_⟩
  intro P hP
  obtain ⟨J, hJ⟩ := ((uniformGaussianInputs_holds hd hΛ).hasJointHeatVersion hd hΛ P hP
    ).exists_isBoundedJointVersion (by omega)
  exact hest P ⟨hP, J, hJ, hF P hP J hJ⟩

/-- **E7, (4.126)** (`QSH.Frozen.negativeSobolevCorrector`). -/
theorem negativeSobolevCorrector_holds : QSH.Frozen.negativeSobolevCorrector :=
  negativeSobolevCorrector_of_uniform_inputs printedBootstrapInputs

end QSH
