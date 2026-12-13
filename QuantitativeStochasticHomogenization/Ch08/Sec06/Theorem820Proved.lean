import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820ScaleInputsProved
import QuantitativeStochasticHomogenization.AppE.PropositionE1Holds
import QuantitativeStochasticHomogenization.AppE.LemmaE8Holds
import QuantitativeStochasticHomogenization.AppE.GreenHolderGainOf
import QuantitativeStochasticHomogenization.Ch08.Sec05.GreenEllipticBridgeTwo

/-!
# Theorem 8.20 and Corollary 8.21

Armstrong–Kuusi–Mourrat, Section 8.6, Theorem 8.20 (AKM.txt 21266-21300) and Corollary 8.21
(AKM 21443-21445). Both are compositions of results already in the library:

* `theorem_8_20`: `theorem_8_20_of_E1` (`Theorem820ScaleInputsProved.lean`) with Proposition E.1
  (`propositionE1_holds`, `AppE/PropositionE1Holds.lean`);
* `nashHolderOscillationPar_two_of_pos` (every `Λ > 0`) and its case `nashHolderOscillationPar_two`
  (`Λ > 1`): the oscillation `NashHolderOscillationPar` of every parabolic Green function in `d = 2`, from the interior Hölder gain b24 (`greenHolderGain_statement`,
  proved by `E8.greenHolderGain_of_E3` with Proposition E.3 on balls, `propositionE3_balls_holds`)
  through `nashHolderOscillationPar_of_holderGain` (`Ch08/Sec05/GreenEllipticBridgeTwo.lean`) at
  `α = (2Λ)⁻¹`;
* `corollary_8_21`: `corollary_8_21_of_E1_holder` with the two results above.

Inherited route: (3.85) and (6.13) come from `sublinearCorrectors`; for (6.13) this is the
ROUTE DEVIATION (rework pending) recorded at `proposition_6_2_oscillation`. Corollary 8.21
inherits the ROUTE DEVIATIONs of erratum 8.21-small (`corollary_8_21_of_gradientInputs`) and,
for `d = 2`, of erratum E3 (`corollary821GradientInputsTwo_of_holder`). This file adds no route
change of its own.
-/

namespace QSH

/-- **Theorem 8.20** (homogenization of the parabolic Green function): `theorem_8_20_of_E1` with
Proposition E.1 (`propositionE1_holds`). Inherited route: the ROUTE DEVIATION (rework pending)
of (6.13) at `proposition_6_2_oscillation`. -/
theorem theorem_8_20 : theorem_8_20_statement :=
  theorem_8_20_of_E1 propositionE1_holds

/-- **The parabolic Hölder oscillation of the Green function in `d = 2`, for every `Λ > 0`**
(AKM 20222-20229): b24 (`greenHolderGain_statement 2 Λ`, from Proposition E.3 on balls,
`propositionE3_balls_holds`) at `α = (2Λ)⁻¹ ∈ (0, Λ⁻¹)`, with exponent `γ`, gives
`NashHolderOscillationPar P (γ/2) (max (C α) 0)` for every parabolic Green function `P`
(`nashHolderOscillationPar_of_holderGain`). -/
theorem nashHolderOscillationPar_two_of_pos :
    ∀ Λ : ℝ, 0 < Λ → ∃ γp Kp : ℝ, 0 < γp ∧ 0 ≤ Kp ∧ ∀ (a : CoefficientField 2 Λ)
      (P : ℝ → Vec 2 → Vec 2 → ℝ) (DxP DyP : ℝ → Vec 2 → Vec 2 → Vec 2),
      IsParabolicGreenFunction a P DxP DyP → NashHolderOscillationPar P γp Kp := by
  intro Λ hΛ0
  obtain ⟨γ, hγ, C, hC⟩ := E8.greenHolderGain_of_E3 (propositionE3_balls_holds 2 Λ)
  have hα : (2 * Λ)⁻¹ ∈ Set.Ioo (0 : ℝ) Λ⁻¹ :=
    ⟨by positivity, inv_strictAnti₀ hΛ0 (by linarith)⟩
  refine ⟨γ / 2, max (C (2 * Λ)⁻¹) 0, by positivity, le_max_right _ _, ?_⟩
  intro a P DxP DyP hP
  exact nashHolderOscillationPar_of_holderGain hP hα.1.le (hC a P DxP DyP hP _ hα)

/-- **The parabolic Hölder oscillation of the Green function in `d = 2`**, for `Λ > 1`:
`nashHolderOscillationPar_two_of_pos`. -/
theorem nashHolderOscillationPar_two :
    ∀ Λ : ℝ, 1 < Λ → ∃ γp Kp : ℝ, 0 < γp ∧ 0 ≤ Kp ∧ ∀ (a : CoefficientField 2 Λ)
      (P : ℝ → Vec 2 → Vec 2 → ℝ) (DxP DyP : ℝ → Vec 2 → Vec 2 → Vec 2),
      IsParabolicGreenFunction a P DxP DyP → NashHolderOscillationPar P γp Kp :=
  fun Λ hΛ => nashHolderOscillationPar_two_of_pos Λ (by linarith)

/-- ROUTE DEVIATION (erratum 8.21-small, and erratum E3 for `d = 2`, inherited from
`corollary_8_21_of_E1_holder`): **Corollary 8.21** (homogenization of the elliptic Green
function): `corollary_8_21_of_E1_holder` with Proposition E.1 (`propositionE1_holds`) and
`nashHolderOscillationPar_two`. -/
theorem corollary_8_21 : corollary_8_21_statement :=
  corollary_8_21_of_E1_holder propositionE1_holds nashHolderOscillationPar_two

end QSH
