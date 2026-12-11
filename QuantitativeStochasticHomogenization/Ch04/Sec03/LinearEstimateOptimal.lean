import QuantitativeStochasticHomogenization.Ch04.Sec03.HomogenizedBoundsFromAverages

/-!
# The linear estimate and Lemma 4.13 at the optimal exponent `d/2`

The inputs of the linear estimate from Proposition 3.21 and the expectations
(`inputs_of_rate_and_expectations`). The per-law forms of Lemma 4.13 and of the linear estimate at
the exponent `d/2` were retired with the old route of Lemma 4.13 (DEVIATIONS RW-4.13). With
constants chosen before the law, for some homogenization data of each law, they are
`exists_uniform_commutator_linear_half_dim` (its inputs are proved by `uniformGaussianInputs_holds`,
`uniformImprovementOfAdditivity_holds` and `uniformLocalizationEstimates_holds`) and
`uniformLinearAverageEstimate_holds`.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

section Optimal

variable {P : Measure (CoefficientField d Λ)}

/-- The consequences of Proposition 3.21 and of the expectations (1) used below: the bounds on
`ā`, the energy bound below the scale at every exponent, and the integrability of the averages
and of the trial. -/
theorem inputs_of_rate_and_expectations [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (S : HomogenizationData P) (hΛ : 0 < Λ)
    (hrate : ∀ τ : ℝ, 0 < τ → τ < d → ∃ C μ : ℝ, 0 < C ∧ 0 < μ ∧
      GaussianCorrectorRate P S τ C μ)
    (hexp : ∀ β : ℝ, 0 < β → β ≤ d → ExpectedAveragesEstimate P S β) :
    HomogenizedMatrixBounds S.homogenized Λ ∧
      (∀ τ : ℝ, 0 < τ → τ < d → ∃ CN : ℝ, 0 < CN ∧ GaussianEnergyBound P S τ CN) ∧
      AveragesIntegrable P S ∧ TrialIntegrable P S := by
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hdr : (1 : ℝ) < d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨K, hK⟩ := exists_dot_mulVec_le S.homogenized
  obtain ⟨C1, μ1, -, hμ1, hr1⟩ := hrate 1 one_pos hdr
  obtain ⟨CN1, -, hN1⟩ := gaussianEnergyBound_of_rate S hK one_pos hμ1.le hr1
  have hint := averagesIntegrable_of_energyBound S hΛ.le hN1
  have hA := homogenizedMatrixBounds_of_expectedAverages S hΛ.le hint one_pos (hexp 1 one_pos hd1')
  refine ⟨hA, fun τ hτ0 hτd => ?_, hint, trialIntegrable_of_energyBound S hΛ.le hN1⟩
  obtain ⟨C, μ, -, hμ', hr⟩ := hrate τ hτ0 hτd
  exact gaussianEnergyBound_of_rate S (fun ξ => (hA ξ).2) hτ0 hμ'.le hr
end Optimal

end QSH
