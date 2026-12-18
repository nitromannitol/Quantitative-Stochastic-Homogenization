import QuantitativeStochasticHomogenization.Ch08.Sec02.Theorem83Proved
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820FromTheorem87
import QuantitativeStochasticHomogenization.Ch08.Sec06.Corollary821Random

/-!
# Theorem 8.20: the scale inputs from Theorem 8.7 and Proposition E.1

Armstrong–Kuusi–Mourrat, Section 8.6, proof of Theorem 8.20 (p. 343), with the
minimal scales of Remark 8.14 (pp. 322–323). The proof uses, above `X_{(σ+d)/2}(y)` at every
centre `y`: (3.94) (Remark 3.19), (3.85) (Lemma 3.17), (6.13) (Proposition 6.2), (8.52)
(Theorem 8.15) and (E.8) (Proposition E.1). The named input `Theorem820ScaleInputs` collects them
over a lattice family `Yl`, `Yl(z) ≤ O_{((σ+d)/2+d)/2}(C₀)`, at the exponent `θ = β(d - σ)`.

The library reduces `Theorem820ScaleInputs` step by step:

* `theorem820ScaleInputs_of_named` (`Theorem820CorrectorScale.lean`): (3.85) at every centre
  (`exists_lattice_correctorL2Above`), (6.13) (`exists_lattice_fluxCorrectorL2Above`) and the
  `CorrectorData`; the lattice families combined by their maximum, `β = β₀ ∧ β₁/4 ∧ β₂/4 ∧ 1/d`;
* `theorem820NamedScaleInputs_of_green` (`Theorem820CorrectorOscillation.lean`): (3.94) from
  (3.85) and the De Giorgi–Nash estimate (Remark 3.19);
* `theorem820GreenScaleInputs_of_lipschitzScale_E1` (`Theorem820GreenScale.lean`): (8.52) from
  (8.51) of Theorem 8.15 at the centre `z` and the pole `x` above the lattice scale of Theorem 8.7
  (`greenGradientDecayAbove_of_lipschitz`), and (E.8) for every parabolic Green function from
  `propositionE1_statement` (`greenGradientEnergyBound_of_propositionE1`);
* `exists_lattice_parabolicLipschitzEstimateAbove` (`Theorem820LipschitzScale.lean`): Theorem 8.7
  at every centre above the lattice family of translated Theorem 8.7 scales.

Theorem 8.7 is proved (`theorem_8_7`, `Theorem83Proved.lean`), so the input
`Theorem820LipschitzScaleInput` holds (`theorem820LipschitzScaleInput_holds`), and
`Theorem820ScaleInputs` holds given Proposition E.1 only (`theorem820ScaleInputs_of`). With
`theorem_8_20_of_scaleInputs`, Theorem 8.20 holds given Proposition E.1 only
(`theorem_8_20_of_E1`).

Corollary 8.21 (p. 345) is reduced in `Corollary821Random.lean` to Theorem 8.20,
`Theorem820ScaleInputs` and the case `d = 2` of (8.75) (`corollary_8_21_of_scaleInputs`), and that
case to Proposition E.1 and `NashHolderOscillationPar` (`corollary_8_21_of_scaleInputs_holder`,
Departure from the printed proof, erratum E3). With the two results above:

* `corollary_8_21_of_E1`: Corollary 8.21 given Proposition E.1 and the named case `d = 2`
  (`Corollary821GradientInputsTwo`); the statement covers every `d ⩾ 2`, so the case `d = 2`
  stays a hypothesis of this form;
* `corollary_8_21_of_E1_holder`: Corollary 8.21 given Proposition E.1 and
  `NashHolderOscillationPar` in `d = 2`.

Both inherit the departure from the printed proof of erratum 8.21-small (`corollary_8_21_of_gradientInputs`), and
the second the one of erratum E3 (`corollary821GradientInputsTwo_of_holder`).

Inputs: (3.85) comes from the printed Lemma 3.17 (`exists_corrector_bounds`); (6.13) from the
printed route of Proposition 6.2 (`exists_fluxCorrector_oscillation_rate`). Known inputs of both
still on the high-contrast route: see
CORRESPONDENCE.md, section
'Lemma 3.17, Lemma 6.1 and Proposition 6.2: sublinearity of the correctors'. This file adds no route change of its own; it only composes the results above.
-/

namespace QSH

/-- **Theorem 8.7 at every centre above a lattice family** (the named input
`Theorem820LipschitzScaleInput`): `exists_lattice_parabolicLipschitzEstimateAbove` with Theorem 8.7
(`theorem_8_7`). -/
theorem theorem820LipschitzScaleInput_holds : Theorem820LipschitzScaleInput :=
  fun _ _ hd hΛ _ hs hsd => exists_lattice_parabolicLipschitzEstimateAbove theorem_8_7 hd hΛ hs hsd

/-- **The scale inputs of Theorem 8.20 from Proposition E.1**: (8.52) and (E.8) above the lattice
scale of Theorem 8.7 (`theorem820GreenScaleInputs_of_lipschitzScale_E1`), (3.94) by Remark 3.19
(`theorem820NamedScaleInputs_of_green`), (3.85), (6.13) and the `CorrectorData`
(`theorem820ScaleInputs_of_named`). -/
theorem theorem820ScaleInputs_of (hE1 : ∀ (d : ℕ) (Λ : ℝ), propositionE1_statement d Λ) :
    Theorem820ScaleInputs :=
  theorem820ScaleInputs_of_named (theorem820NamedScaleInputs_of_green
    (theorem820GreenScaleInputs_of_lipschitzScale_E1 theorem820LipschitzScaleInput_holds hE1))

/-- **Theorem 8.20 given Proposition E.1**: `theorem_8_20_of_scaleInputs` with
`theorem820ScaleInputs_of`. -/
theorem theorem_8_20_of_E1 (hE1 : ∀ (d : ℕ) (Λ : ℝ), propositionE1_statement d Λ) :
    theorem_8_20_statement :=
  theorem_8_20_of_scaleInputs (theorem820ScaleInputs_of hE1)

/-- Departure from the printed proof (erratum 8.21-small, inherited from `corollary_8_21_of_gradientInputs`):
**Corollary 8.21 given Proposition E.1 and the named case `d = 2` of (8.75)**:
`corollary_8_21_of_scaleInputs` with `theorem_8_20_of_E1` and `theorem820ScaleInputs_of`. -/
theorem corollary_8_21_of_E1 (hE1 : ∀ (d : ℕ) (Λ : ℝ), propositionE1_statement d Λ)
    (h2 : Corollary821GradientInputsTwo) : corollary_8_21_statement :=
  corollary_8_21_of_scaleInputs (theorem_8_20_of_E1 hE1) (theorem820ScaleInputs_of hE1) h2

/-- Departure from the printed proof (erratum 8.21-small, and erratum E3 for `d = 2`, inherited from
`corollary_8_21_of_scaleInputs_holder`): **Corollary 8.21 given Proposition E.1 and the
oscillation `NashHolderOscillationPar` in `d = 2`**: `corollary_8_21_of_scaleInputs_holder` with
`theorem_8_20_of_E1` and `theorem820ScaleInputs_of`. -/
theorem corollary_8_21_of_E1_holder (hE1 : ∀ (d : ℕ) (Λ : ℝ), propositionE1_statement d Λ)
    (hHp : ∀ Λ : ℝ, 1 < Λ → ∃ γp Kp : ℝ, 0 < γp ∧ 0 ≤ Kp ∧ ∀ (a : CoefficientField 2 Λ)
      (P : ℝ → Vec 2 → Vec 2 → ℝ) (DxP DyP : ℝ → Vec 2 → Vec 2 → Vec 2),
      IsParabolicGreenFunction a P DxP DyP → NashHolderOscillationPar P γp Kp) :
    corollary_8_21_statement :=
  corollary_8_21_of_scaleInputs_holder (theorem_8_20_of_E1 hE1) (theorem820ScaleInputs_of hE1)
    (fun Λ _ => hE1 2 Λ) hHp

end QSH
