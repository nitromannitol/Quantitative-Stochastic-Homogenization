import QuantitativeStochasticHomogenization.Ch04.Sec02.Theorem46UniformBase
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevSublinear
import QuantitativeStochasticHomogenization.Ch04.Opening.Theorem41Energy
import QuantitativeStochasticHomogenization.Ch04.Sec03.HeatIdentityReduction
import QuantitativeStochasticHomogenization.Ch04.Sec03.EnergyFromRate
import QuantitativeStochasticHomogenization.Ch04.Sec03.HeatIdentityFromPathwise
import QuantitativeStochasticHomogenization.Ch04.Sec03.FluxAverageMeasurability
import QuantitativeStochasticHomogenization.Ch05.Sec04.LocalizedAdditivityProof
import QuantitativeStochasticHomogenization.Ch04.Sec03.ExpectedAveragesFromRate
import QuantitativeStochasticHomogenization.Ch04.Sec03.ExpectedCommutatorDecay
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Liouville

/-!
# The Gaussian inputs with constants chosen before the law

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3 (Step 1 of the proof of Proposition 4.10), Theorem 4.6 and the inputs of Theorem 4.24
((4.126)) and Theorem 4.1.

`UniformGaussianInputs d Λ` collects, for one homogenization data `S` of each law, the heat
identity (H) with kernel mass `C_k/u`, the expectations (1) at the rate `r^{-d}` with one
constant, and Proposition 3.21 at every exponent `τ ∈ (0, d)` with constants `C(τ)`, `μ(τ)`
chosen before the law. With Propositions 4.10 and 4.11 with constants chosen before the law,
it gives:
* the commutator and linear estimates at `(s, d/2)` with constants chosen before the law, hence
  `QSH.Frozen.negativeSobolevCorrector`, `QSH.Frozen.averagedCorrectorGradient` and the Gaussian
  gradient bound `UniformLinearAverageEstimate`: these use Lemma 4.13 and are in
  `UniformCommutatorLinear.lean` (`exists_uniform_commutator_linear_half_dim`);
* Theorem 4.6 (i) and (iii) with constants chosen before the law
  (`uniformAdditivityJ1_of_uniform_inputs`, `uniformFluctuationJ1_of_uniform_inputs`), hence
  `QSH.Frozen.blockCLT`, `QSH.Frozen.blockBoundary` and `QSH.Frozen.blockChange`.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-- **The Gaussian inputs with constants chosen before the law** (Proposition 3.21, the
expectations (1) and the heat identity (H)): there are `C(τ), μ(τ) > 0` for `τ ∈ (0, d)` and
`C_E > 0`, `C_k` such that every law satisfying the assumptions has homogenization data `S` with the
heat identity (H) with kernel mass `C_k/u`, the expectations (1) at the rate `r^{-d}` with
constant `C_E`, and Proposition 3.21 at every `τ ∈ (0, d)` with constant `C(τ)` and rate
`μ(τ)`. -/
def UniformGaussianInputs (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ (C μ : ℝ → ℝ) (CE Ck : ℝ), 0 < CE ∧ (∀ τ : ℝ, 0 < τ → τ < d → 0 < C τ ∧ 0 < μ τ) ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∃ S : HomogenizationData P,
      HeatIdentityBound P S Ck ∧ ExpectedAveragesEstimateAt P S d CE ∧
        ∀ τ : ℝ, 0 < τ → τ < d → GaussianCorrectorRate P S τ (C τ) (μ τ)

/-- **The Gaussian inputs from Proposition 3.21 and the heat identity (H)**, both with constants
chosen before the law: the expectations (1) at the rate `r^{-d}` follow with a constant chosen
before the law (`expectedAveragesEstimateAt_of_energy_and_rate` with the energy bound below the
scale at `τ = 1`), and the heat identity in the lower-integral form `HeatPathwiseBound` with
kernel mass `(d + 1)/u` gives `HeatIdentityBound` (`heatIdentityBound_of_pathwise_of_rate`). -/
theorem uniformGaussianInputs_of_rate_heat (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hrate : ∃ C μ : ℝ → ℝ, (∀ τ : ℝ, 0 < τ → τ < d → 0 < C τ ∧ 0 < μ τ) ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∃ S : HomogenizationData P,
        ∀ τ : ℝ, 0 < τ → τ < d → GaussianCorrectorRate P S τ (C τ) (μ τ))
    (hH : ∃ Ck : ℝ, ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∃ k : ℝ → ℝ → Vec d → ℝ,
        (∀ r, Measurable (Function.uncurry (k r))) ∧ (∀ r u x, 0 < k r u x) ∧
        (∀ r u, 1 ≤ u → Integrable (k r u) ∧ ∫ x, k r u x ≤ Ck * u⁻¹) ∧
        HeatPathwiseBound P S k) :
    UniformGaussianInputs d Λ := by
  obtain ⟨C, μ, hCμ, hrate⟩ := hrate
  obtain ⟨Ck, hH⟩ := hH
  have hd0 : 0 < d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h1d : (1 : ℝ) < d := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨hC1, hμ1⟩ := hCμ 1 one_pos h1d
  obtain ⟨Cβ, hCβ, hCβb⟩ := periodizationError_le_rpow (d := d) (β := d) (by linarith)
  set CN : ℝ := gaussianRateEnergyScale 1 (C 1) Λ with hCN
  have hCN0 : 0 < CN :=
    lt_max_of_lt_left (mul_pos (Real.rpow_pos_of_pos two_pos _) (lt_max_of_lt_left hC1))
  have hc0 : 0 < (cellHeatLower d)⁻¹ := inv_pos.mpr (cellHeatLower_pos d)
  have hm : 0 ≤ momentConstant (1 / d) * CN ^ (d : ℝ) :=
    mul_nonneg (momentConstant_pos _).le (Real.rpow_nonneg hCN0.le _)
  refine ⟨C, μ, ((d : ℝ) + 1) * Cβ * (cellHeatLower d)⁻¹ * (Λ + 1) *
    (1 + CN * (1 + momentConstant (1 / d) * CN ^ (d : ℝ))), Ck, by positivity, hCμ,
    fun P hP => ?_⟩
  have := hP.1
  obtain ⟨S, hS⟩ := hrate P hP
  have hA := S.homogenizedMatrixBounds hΛ0
  have hN := (gaussianEnergyBound_of_rate_at S (fun ξ => (hA ξ).2) one_pos hμ1.le
    (hS 1 one_pos h1d)).2
  obtain ⟨k, hkm, hk0, hki, hpath⟩ := hH P hP S
  exact ⟨S, heatIdentityBound_of_pathwise_of_rate S hΛ0 hkm hk0 hki hpath one_pos hμ1
      (hS 1 one_pos h1d),
    expectedAveragesEstimateAt_of_energy_and_rate hd0 hP S hΛ0 hN hμ1 (hS 1 one_pos h1d) hCβ hCβb,
    hS⟩

theorem UniformGaussianInputs.uniformBaseFluctuation (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hG : UniformGaussianInputs d Λ) : UniformBaseFluctuation d Λ := by
  obtain ⟨C, μ, _, _, _, hCμ, hG⟩ := hG
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine uniformBaseFluctuation_of_rate hd hΛ fun u hu1 hu2 => ?_
  obtain ⟨hC, hμ⟩ := hCμ u (by linarith) (by linarith)
  refine ⟨C u, μ u, hC, hμ, fun P hP => ?_⟩
  obtain ⟨S, -, -, hr⟩ := hG P hP
  exact ⟨S, hr u (by linarith) (by linarith)⟩

theorem UniformGaussianInputs.hasJointHeatVersion (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hG : UniformGaussianInputs d Λ) (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P) :
    HasJointHeatVersion P := by
  obtain ⟨_, _, _, _, _, _, hG⟩ := hG
  obtain ⟨S, -⟩ := hG P hP
  exact hasJointHeatVersion_of_lawHypotheses hd hΛ hP S

/-- **The Gaussian gradient bound with constants chosen before the law**: the linear estimate
`|∫ Φ_{z,r} (ξ + ∇φ_ξ) - ξ| ≤ O_s(C (1 + |ξ|) r^{-d/2})` for every `s ∈ (0, 2)`, with `C` depending
only on `s, d, Λ`. -/
def UniformLinearAverageEstimate : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s : ℝ, 1 < Λ → 0 < s → s < 2 → ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∃ S : HomogenizationData P,
      ∀ (z : Vec d) (r : ℝ), 1 ≤ r → ∀ ξ : Vec d,
        OsBound P (fun a => euclideanNorm ((∫ x, heatKernel z r x • correctedField S a ξ x) - ξ))
          s (C * (1 + euclideanNorm ξ) * r ^ (-((d : ℝ) / 2)))

/-- **Theorem 4.6 (i) with constants chosen before the law**, `UniformAdditivityJ1`, from the
Gaussian inputs and Propositions 4.10 and 4.11 with constants chosen before the law. -/
theorem uniformAdditivityJ1_of_uniform_inputs
    (h : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → UniformGaussianInputs d Λ ∧
      UniformImprovementOfAdditivity d Λ ∧ UniformLocalizationEstimates d Λ) :
    UniformAdditivityJ1 :=
  uniformAdditivityJ1_of_bootstrap
    (fun d hd Λ hΛ => ⟨(h d hd Λ hΛ).1.uniformBaseFluctuation hd hΛ, (h d hd Λ hΛ).2.1,
      (h d hd Λ hΛ).2.2⟩)
    fun d hd Λ hΛ => (h d hd Λ hΛ).1.hasJointHeatVersion hd hΛ

/-- **Theorem 4.6 (iii) with constants chosen before the law**, `UniformFluctuationJ1`, from the
Gaussian inputs and Propositions 4.10 and 4.11 with constants chosen before the law. -/
theorem uniformFluctuationJ1_of_uniform_inputs
    (h : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → UniformGaussianInputs d Λ ∧
      UniformImprovementOfAdditivity d Λ ∧ UniformLocalizationEstimates d Λ) :
    UniformFluctuationJ1 :=
  uniformFluctuationJ1_of_bootstrap
    (fun d hd Λ hΛ => ⟨(h d hd Λ hΛ).1.uniformBaseFluctuation hd hΛ, (h d hd Λ hΛ).2.1,
      (h d hd Λ hΛ).2.2⟩)
    fun d hd Λ hΛ => (h d hd Λ hΛ).1.hasJointHeatVersion hd hΛ

theorem UniformGaussianInputs.nonempty_homogenizationData (hG : UniformGaussianInputs d Λ)
    (P : Measure (CoefficientField d Λ)) (hP : LawHypotheses P) :
    Nonempty (HomogenizationData P) := by
  obtain ⟨_, _, _, _, _, _, hG⟩ := hG
  obtain ⟨S, -⟩ := hG P hP
  exact ⟨S⟩

/-- **Lemma 5.29 (i), `QSH.Frozen.blockCLT`**, from the Gaussian inputs and Propositions 4.10 and
4.11 with constants chosen before the law. -/
theorem blockCLT_of_uniform_inputs
    (h : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → UniformGaussianInputs d Λ ∧
      UniformImprovementOfAdditivity d Λ ∧ UniformLocalizationEstimates d Λ) :
    QSH.Frozen.blockCLT :=
  blockCLT_of_uniformAdditivityJ1 (uniformAdditivityJ1_of_uniform_inputs h)
    fun d hd Λ hΛ P hP => (h d hd Λ hΛ).1.nonempty_homogenizationData P hP

/-- **Lemma 5.29 (ii), `QSH.Frozen.blockBoundary`**, from the Gaussian inputs and
Propositions 4.10 and 4.11 with constants chosen before the law. -/
theorem blockBoundary_of_uniform_inputs
    (h : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → UniformGaussianInputs d Λ ∧
      UniformImprovementOfAdditivity d Λ ∧ UniformLocalizationEstimates d Λ) :
    QSH.Frozen.blockBoundary :=
  blockBoundary_of_uniformAdditivityJ1 (uniformAdditivityJ1_of_uniform_inputs h)
    fun d hd Λ hΛ P hP => (h d hd Λ hΛ).1.nonempty_homogenizationData P hP

/-- **Lemma 5.29 (iii), `QSH.Frozen.blockChange`**, from the Gaussian inputs and
Propositions 4.10 and 4.11 with constants chosen before the law. -/
theorem blockChange_of_uniform_inputs
    (h : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → UniformGaussianInputs d Λ ∧
      UniformImprovementOfAdditivity d Λ ∧ UniformLocalizationEstimates d Λ) :
    QSH.Frozen.blockChange :=
  blockChange_of_uniformAdditivityJ1 (uniformAdditivityJ1_of_uniform_inputs h)
    fun d hd Λ hΛ P hP => (h d hd Λ hΛ).1.nonempty_homogenizationData P hP

end QSH
