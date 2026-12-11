import QuantitativeStochasticHomogenization.Ch08.Sec02.Theorem83Proved
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820FromTheorem87

/-!
# Theorem 8.20: the scale inputs from Theorem 8.7 and Proposition E.1

Armstrong–Kuusi–Mourrat, Section 8.6, proof of Theorem 8.20 (AKM.txt 21266-21300), with the
minimal scales of Remark 8.14 (AKM 19935-19960). The proof uses, above `X_{(σ+d)/2}(y)` at every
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

Inherited route: (3.85) and (6.13) come from `sublinearCorrectors`; for (6.13) this is the
ROUTE DEVIATION (rework pending) recorded at `proposition_6_2_oscillation`. This file adds no route
change of its own; it only composes the results above.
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

end QSH
