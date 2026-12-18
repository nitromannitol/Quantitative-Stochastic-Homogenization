import QuantitativeStochasticHomogenization.Ch06.Sec03.Theorem615Layer
import QuantitativeStochasticHomogenization.Ch06.Sec03.Theorem615Energy
import QuantitativeStochasticHomogenization.Ch06.Sec03.FluxBoundOn
import QuantitativeStochasticHomogenization.Ch06.Sec03.Lemma614

/-!
# Section 6.3: Theorem 6.15

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.3, Theorem 6.15 (the proof is Exercise 6.16): `theorem_6_15`, the
deterministic form `theorem_6_15_statement` of the estimate (6.57) for the Neumann problem.

The proof assembles three results:

* the energy step (`eLpNorm_gradient_sub_le_flux_add_skewFlux_of_isW1p`):
  `‖∇u^ε - Dw‖_{L²(U)} ≤ ‖F^ε‖_{L²(U)} + ‖|η rowDiv M + M ∇η|‖_{L²(U)}`, `η` the cutoff of (6.41)
  and `M` the skew field `ε ∑_k (ζ_ε ∗ ∂_k u) S^ε_{e_k}`;
* the bound (6.35) of `F^ε` on `U` (`eLpNorm_twoScaleFlux_le_twoScaleXOn`):
  `‖F^ε‖_{L²(U)} ≤ C ε^α (1 + X_{ε,p}(U)) ‖u‖_{W^{1+α,p}}`;
* the boundary layer bound (`exists_eLpNorm_cutoff_skewFlux_le`), which uses Lemma 6.14
  (`lemma_6_14`).

The two bounds are the two summands of `neumannTwoScaleX`. As `α ≤ 1/2 < 1`, the norm of `u`
is taken with `D2u = 0`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

/-- Departure from the printed proof (erratum E-a): Theorem 6.15 has no printed proof (Exercise 6.16, p. 266);
the proof follows that of Theorem 6.11, whose Step 2 bounds the pairing
`∫_U ∇z^ε·a^ε∇w^ε − ∫_U ∇z^ε·ā∇u` by `C ‖∇z^ε‖_{L²(U)} ‖∇·a^ε∇w^ε − ∇·ā∇u‖_{H⁻¹(B₁)}`
(p. 265), which needs `U ⊆ B₁`. Replacement: the energy step
(`eLpNorm_gradient_sub_le_flux_add_skewFlux_of_isW1p`) pairs with `F^ε` in `L²(U)`, and `F^ε` is
bounded by (6.35) on `U` (`eLpNorm_twoScaleFlux_le_twoScaleXOn`, `twoScaleXOn U`).

Departure from the printed proof (erratum E-b): the bound of the flux term "by Theorem 6.4" (p. 265) uses
(6.24) with the factor `X_{ε,p}`; the bound proved is with the factor `1 + X_{ε,p}(U)` (erratum
(6.24), see `theorem_6_4_statement`), which the first summand of `neumannTwoScaleX` carries.

**Theorem 6.15** (6.57), deterministic form. -/
theorem theorem_6_15 : theorem_6_15_statement := by
  intro d Λ α γ p hd hα0 hα1 hp hγ0 hγp hγα U hU hb
  have hα1' : α < 1 := by linarith
  obtain ⟨C0, hC0, hF⟩ :=
    eLpNorm_twoScaleFlux_le_twoScaleXOn Λ α p hd hα0 (by linarith) hp U hU.1 hb
  obtain ⟨C1, hC1, hL⟩ :=
    exists_eLpNorm_cutoff_skewFlux_le lemma_6_14 hd Λ α γ hp hα0 hα1' hγ0 hγp hγα hU hb
  refine ⟨C0 + C1, by positivity, ?_⟩
  intro a aBar hsymm hell D ε hε hε2 u Du hu uε gε hH1 hweak Dw hDw
  have hE := eLpNorm_gradient_sub_le_flux_add_skewFlux_of_isW1p hU.1 hb D hε hε2 hp.le hu hH1
    hweak hDw
  have h1 := hF a aBar hsymm hell D ε hε hε2 u Du (fun _ _ => 0) hu
    (fun h => absurd h hα1'.ne)
  have h2 := hL a aBar hsymm hell D ε hε hε2 u Du hu
  refine hE.trans ((add_le_add h1 h2).trans ?_)
  unfold neumannTwoScaleX
  rw [ENNReal.ofReal_mul hC0.le]
  have e1 : ENNReal.ofReal C0 ≤ ENNReal.ofReal (C0 + C1) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have e2 : ENNReal.ofReal C1 ≤ ENNReal.ofReal (C0 + C1) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  calc _ ≤ ENNReal.ofReal (C0 + C1) * ENNReal.ofReal (ε ^ α) *
        (1 + twoScaleXOn U ε p D.φ D.S) * sobolevOnePlusNorm α p u Du (fun _ _ => 0) +
      ENNReal.ofReal (C0 + C1) * boundaryLayerBound d ε p α γ (boundaryLayerFluxX U ε p D.S)
        (1 + boundaryLayerCorrectorGradX U ε p D.Dφ) *
        sobolevOnePlusNorm α p u Du (fun _ _ => 0) := by gcongr
    _ = _ := by ring

end QSH
