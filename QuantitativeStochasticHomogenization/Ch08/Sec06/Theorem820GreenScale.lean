import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820CorrectorOscillation
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820GreenInputs

/-!
# Theorem 8.20: the named Green inputs from Theorem 8.7 at every centre and Proposition E.1

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 8.20 (AKM 21050-21110): "(8.52) ... and (E.8)" above the random scale. The
named input `Theorem820GreenScaleInputs` of `theorem_8_20_of_lemmas_and_green_inputs` is assembled
from:

* `Theorem820LipschitzScaleInput`: Theorem 8.7 at every centre and every final time above a
  lattice family, `ParabolicLipschitzEstimateAbove a (latticeSupScale (Yl a)) CL` almost surely,
  `Yl(z) = O_s(C₀)` at every lattice point `z`. This is the conclusion of the translation of
  `theorem_8_7_statement` by the stationarity of the law (plan row V2), taken here as a named
  hypothesis in that exact form;
* (8.52) from (8.51) at the centre `z` and the pole `x` above that scale
  (`greenGradientDecayAbove_of_lipschitz`);
* (E.8) for every parabolic Green function from `propositionE1_statement`
  (`greenGradientEnergyBound_of_propositionE1`); (E.8) holds for every coefficient field, so the
  lattice family is that of Theorem 8.7 alone.

Results:

* `theorem820GreenScaleInputs_of_lipschitzScale_E1`;
* `theorem_8_20_of_lipschitzScale_E1`: Theorem 8.20 from Lemmas 8.22, 8.25, Proposition E.1,
  `Theorem820LipschitzScaleInput` and `Theorem820GradientInput` (8.71).
-/

open MeasureTheory Set

noncomputable section

namespace QSH

/-- **Theorem 8.7 at every centre and every final time above a lattice family** (the conclusion of
plan row V2): for `d ≥ 2`, `Λ > 1` and `s ∈ (0, d)` there are `C₀, CL > 0` such that for every law
there is a family `Yl(z) ≥ 1`, `z ∈ ℤ^d`, with `Yl(z) = O_s(C₀)`, above whose lattice scale (8.24)
holds at every centre and final time with constant `CL`, almost surely. -/
def Theorem820LipschitzScaleInput : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∀ s : ℝ, 0 < s → s < d →
  ∃ C₀ CL : ℝ, 0 < C₀ ∧ 0 < CL ∧ ∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
  ∃ Yl : CoefficientField d Λ → LatticeIndex d → ℝ, (∀ a z, 1 ≤ Yl a z) ∧
    (∀ z, OsBound Pr (fun a => Yl a z) s C₀) ∧
    ∀ᵐ a ∂Pr, BddAbove (range fun z => 2 * d * Yl a z - euclideanNorm (latticeShift z)) →
      ParabolicLipschitzEstimateAbove a (latticeSupScale (Yl a)) CL

/-- **The named Green inputs of Theorem 8.20 from Theorem 8.7 at every centre and Proposition
E.1**: the lattice family is that of `Theorem820LipschitzScaleInput` at the exponent
`((σ + d)/2 + d)/2`; (8.52) above its lattice scale by `greenGradientDecayAbove_of_lipschitz`,
(E.8) by `greenGradientEnergyBound_of_propositionE1`. -/
theorem theorem820GreenScaleInputs_of_lipschitzScale_E1 (hV2 : Theorem820LipschitzScaleInput)
    (hE1 : ∀ (d : ℕ) (Λ : ℝ), propositionE1_statement d Λ) : Theorem820GreenScaleInputs := by
  intro d Λ hd hΛ σ hσ hσd
  have hd1 : 1 ≤ d := by omega
  have hσd' : σ < (d : ℝ) := hσd
  obtain ⟨C₀, CL, hC₀, hCL, hY⟩ := hV2 d Λ hd hΛ (((σ + d) / 2 + d) / 2) (by positivity)
    (by linarith)
  obtain ⟨CE, -, hCE⟩ := greenGradientEnergyBound_of_propositionE1 (hE1 d Λ)
  refine ⟨C₀, hC₀, fun CA => ?_⟩
  obtain ⟨CG, -, hCG⟩ := greenGradientDecayAbove_of_lipschitz hd hΛ.le CA hCL
  refine ⟨CG, CE, fun Pr hLaw S Pg DPg DyPg _ hgreen hgrad _ hNA => ?_⟩
  obtain ⟨Yl, hY1, hYos, hYae⟩ := hY Pr hLaw
  refine ⟨Yl, hY1, hYos, ?_⟩
  filter_upwards [hYae] with a ha hb
  refine ⟨hCG a (Pg a) (DPg a) (DyPg a) _ (hgreen a) (fun t y ht => hgrad a t ht y) (hNA a)
    (one_le_latticeSupScale hd1 hb (hY1 a)) (ha hb), fun α' h0 h1 => ?_⟩
  exact hCE a (Pg a) (DPg a) (DyPg a) (hgreen a) α' h0 h1

/-- **Theorem 8.20 from Lemmas 8.22, 8.25, Proposition E.1, Theorem 8.7 at every centre and
(8.71)**: (3.94), (3.85), (6.13) and the `CorrectorData` come from the library, (8.52) and (E.8)
from `theorem820GreenScaleInputs_of_lipschitzScale_E1`. -/
theorem theorem_8_20_of_lipschitzScale_E1 (h822 : lemma_8_22_statement)
    (h825 : lemma_8_25_statement) (hV2 : Theorem820LipschitzScaleInput)
    (hE1 : ∀ (d : ℕ) (Λ : ℝ), propositionE1_statement d Λ) (hG : Theorem820GradientInput) :
    theorem_8_20_statement :=
  theorem_8_20_of_lemmas_and_green_inputs h822 h825
    (theorem820GreenScaleInputs_of_lipschitzScale_E1 hV2 hE1) hG

end QSH
