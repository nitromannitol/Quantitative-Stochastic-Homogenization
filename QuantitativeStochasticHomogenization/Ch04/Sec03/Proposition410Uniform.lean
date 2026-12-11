import QuantitativeStochasticHomogenization.Ch05.Sec03.UniformEnergyEstimate
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientGram
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Liouville
import QuantitativeStochasticHomogenization.Ch04.Sec03.Proposition410Base
import QuantitativeStochasticHomogenization.Ch04.Sec03.Remark418Printed
import QuantitativeStochasticHomogenization.Ch04.Sec06.UniformCommutatorLinear

/-!
# Proposition 4.10 and (4.70) with constants chosen before the law

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, Proposition 4.10 and Remark 4.18.

From the Gaussian inputs with constants chosen before the law (`UniformGaussianInputs`), the
proof of Proposition 4.10 (AKM 9579-9696) gives its two conclusions with constants chosen before
the law, for every bounded jointly measurable version of `J₁`
(`uniformImprovementOfAdditivity_of_gaussianInputs`, by
`uniformImprovementOfAdditivity_of_gaussianInputs_printed`): `Add(s/2, 2α)` from Lemma 4.17,
(4.66) and (4.67), and `Add(s, α + η)` by the interpolation (4.68)-(4.69) with Proposition 4.3
and Lemma A.3 (i). Remark 4.18 gives (4.70) from Lemma 4.17 and Lemma 3.23
(`uniformExpectationEstimates_of_gaussianInputs`, by `uniformExpectationEstimates_printed`).

The trial gap with a constant chosen before the law (`exists_uniform_trialGap`) is kept as a
separate result: Lemma 4.13 and the heat identity give a linear estimate at `(s, α)`, and the trial
gap at the homogenized slope is then `O_{s/2}(C r^{-2α})`.

The homogenized matrix does not depend on the homogenization data (`HomogenizationData.homogenized_eq`,
in `Proposition410Base`), so (4.70) holds for every homogenization data.

With these, the remaining inputs of the bootstrap are `UniformGaussianInputs` and Proposition 4.11
with constants chosen before the law (`bootstrapInputs_of_gaussianInputs`), and the Gaussian inputs
follow from Proposition 3.21 and the heat identity (H) with constants chosen before the law
(`bootstrapInputs_of_rate_heat_localization`).
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-- **The trial gap estimate with the constant chosen before the law**, at the exponents `(s, α)`,
an exponent `τ ∈ (s d/2, d)` and the incoming constant `C_F` of `Fluc(s, α)`, for the
homogenization data of the Gaussian inputs with constants `C(τ)`, `μ(τ)`, `C_E`. -/
theorem exists_uniform_trialGap (hd : 2 ≤ d) (hΛ : 1 < Λ) {C μ : ℝ → ℝ} {CE Ck : ℝ} (hCE : 0 < CE)
    (hCμ : ∀ τ : ℝ, 0 < τ → τ < d → 0 < C τ ∧ 0 < μ τ)
    (hG : ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∃ S : HomogenizationData P,
      HeatIdentityBound P S Ck ∧ ExpectedAveragesEstimateAt P S d CE ∧
        ∀ τ : ℝ, 0 < τ → τ < d → GaussianCorrectorRate P S τ (C τ) (μ τ))
    {s α τ CF : ℝ} (hs0 : 0 < s) (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2)
    (hτ1 : s * ((d : ℝ) / 2) < τ) (hτ2 : τ < d) (hCF : 0 < CF) :
    ∃ Cg : ℝ, 0 < Cg ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∃ S : HomogenizationData P,
        GaussianCorrectorRate P S τ (C τ) (μ τ) ∧ TrialIntegrable P S ∧
        TrialExpectationEstimateAt P S (2 * α) (5 * (2 * CE)) ∧
        ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
          TrialGapEstimateAt P S J (s / 2) (2 * α) Cg := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb2 : 0 < (d : ℝ) / 2 := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hτ0 : 0 < τ := lt_of_le_of_lt (by positivity) hτ1
  have hτs : s ≤ τ / ((d : ℝ) / 2) := by rw [le_div_iff₀ hb2]; exact hτ1.le
  obtain ⟨hCτ, hμτ⟩ := hCμ τ hτ0 hτ2
  have hCN0 : 0 < gaussianRateEnergyScale τ (C τ) Λ :=
    lt_max_of_lt_left (mul_pos (Real.rpow_pos_of_pos two_pos _) (lt_max_of_lt_left hCτ))
  have hs2 : s < 2 := lt_of_mul_lt_mul_right
    (hτ1.trans (hτ2.trans_eq (by ring : (d : ℝ) = 2 * ((d : ℝ) / 2)))) hb2.le
  obtain ⟨Cc, Cl, hCc, hCl, hCL⟩ := exists_uniform_commutator_linear (Ck := Ck) hd hΛ
    hs0 hs2 hα0 hα hCF hτ0 hCτ hμτ hCE hτs
  obtain ⟨Cg, hCg, hgap⟩ := exists_trialGapEstimateAt_of_linearAverages hd1 hΛ0 hs0 hα hτ1 hCτ
    hμτ hCN0 hCF hCl (by positivity : (0 : ℝ) < 2 * CE)
  refine ⟨Cg, hCg, fun P hP => ?_⟩
  have := hP.1
  obtain ⟨S, hH, hE, hr⟩ := hG P hP
  have hA := S.homogenizedMatrixBounds hΛ0
  have hspan := ae_gradientsOfA1AreCorrected_of_liouville firstOrderLiouville_printed hd hΛ hP S
  have hN := (gaussianEnergyBound_of_rate_at S (fun ξ => (hA ξ).2) hτ0 hμτ.le
    (hr τ hτ0 hτ2)).2
  have hint := averagesIntegrable_of_lawHypotheses hd hΛ hP S
  have hEα : ExpectedAveragesEstimateAt P S α CE := hE.mono hCE.le (by linarith)
  have hE2α : ExpectedAveragesEstimateAt P S (2 * α) CE := hE.mono hCE.le (by linarith)
  have hobj := trialObjectiveExpectationAt_of_expectedAverages S hint hCE hE2α
  refine ⟨S, hr τ hτ0 hτ2, trialIntegrable_of_energyBound S hΛ0 hN,
    trialExpectationEstimateAt_of_objective S hA (by positivity) hobj, fun J hJ hF => ?_⟩
  obtain ⟨-, hlin⟩ := hCL P hP S J hJ.measurable_slice hJ.2.2 hF (hr τ hτ0 hτ2) hEα hH
  exact hgap P S hA hspan J hJ.measurable_slice (fun a z r p q _ hp hq => hJ.2.1 a z r p q hp hq)
    hJ.2.2 (measurable_trialValue_uncurry S) (hr τ hτ0 hτ2) hN hF hlin hobj

/-- **Proposition 4.10 with constants chosen before the law**, from the Gaussian inputs with
constants chosen before the law, by the printed route (AKM 9579-9696,
`uniformImprovementOfAdditivity_of_gaussianInputs_printed`): `Add(s/2, 2α)` from Lemma 4.17,
(4.66) and (4.67); `Add(s, α + η)` by (4.68)-(4.69) and Lemma A.3 (i), with
`η = ½ min(μ(t), (2 − s)/4)`, `t = d(2 + s)/4`. -/
theorem uniformImprovementOfAdditivity_of_gaussianInputs (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hG : UniformGaussianInputs d Λ) : UniformImprovementOfAdditivity d Λ :=
  uniformImprovementOfAdditivity_of_gaussianInputs_printed hd hΛ hG

/-- **(4.70) with constants chosen before the law**, from the Gaussian inputs with constants
chosen before the law, for every homogenization data, by the printed route (Remark 4.18,
AKM 9698-9706, `uniformExpectationEstimates_printed`): Lemma 4.17 and Lemma 3.23. -/
theorem uniformExpectationEstimates_of_gaussianInputs (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hG : UniformGaussianInputs d Λ) : UniformExpectationEstimates d Λ :=
  (fun _ => uniformExpectationEstimates_printed hd hΛ) hG

/-- **The inputs of the bootstrap from the Gaussian inputs and Proposition 4.11**, all with
constants chosen before the law: Proposition 4.10 and (4.70) follow from the Gaussian inputs. -/
theorem bootstrapInputs_of_gaussianInputs
    (h : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → UniformGaussianInputs d Λ ∧
      UniformLocalizationEstimates d Λ) :
    ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → UniformGaussianInputs d Λ ∧
      UniformImprovementOfAdditivity d Λ ∧ UniformLocalizationEstimates d Λ ∧
      UniformExpectationEstimates d Λ := fun d hd Λ hΛ =>
  ⟨(h d hd Λ hΛ).1, uniformImprovementOfAdditivity_of_gaussianInputs hd hΛ (h d hd Λ hΛ).1,
    (h d hd Λ hΛ).2, uniformExpectationEstimates_of_gaussianInputs hd hΛ (h d hd Λ hΛ).1⟩

/-- **The inputs of the bootstrap from Proposition 3.21, the heat identity (H) and
Proposition 4.11**, all with constants chosen before the law (`uniformGaussianInputs_of_rate_heat`
and `bootstrapInputs_of_gaussianInputs`). -/
theorem bootstrapInputs_of_rate_heat_localization
    (hrate : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → ∃ C μ : ℝ → ℝ,
      (∀ τ : ℝ, 0 < τ → τ < d → 0 < C τ ∧ 0 < μ τ) ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∃ S : HomogenizationData P,
        ∀ τ : ℝ, 0 < τ → τ < d → GaussianCorrectorRate P S τ (C τ) (μ τ))
    (hH : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → ∃ Ck : ℝ,
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
        ∃ k : ℝ → ℝ → Vec d → ℝ, (∀ r, Measurable (Function.uncurry (k r))) ∧
        (∀ r u x, 0 < k r u x) ∧ (∀ r u, 1 ≤ u → Integrable (k r u) ∧ ∫ x, k r u x ≤ Ck * u⁻¹) ∧
        HeatPathwiseBound P S k)
    (h411 : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → UniformLocalizationEstimates d Λ) :
    ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → UniformGaussianInputs d Λ ∧
      UniformImprovementOfAdditivity d Λ ∧ UniformLocalizationEstimates d Λ ∧
      UniformExpectationEstimates d Λ :=
  bootstrapInputs_of_gaussianInputs fun d hd Λ hΛ =>
    ⟨uniformGaussianInputs_of_rate_heat hd hΛ (hrate d hd Λ hΛ) (hH d hd Λ hΛ), h411 d hd Λ hΛ⟩

end QSH
