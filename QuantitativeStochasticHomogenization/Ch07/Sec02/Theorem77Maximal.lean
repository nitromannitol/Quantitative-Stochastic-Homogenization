import QuantitativeStochasticHomogenization.Ch07.Sec02.Lemma715

/-!
# Theorem 7.7, deterministic maximal form (7.29)

AKM Theorem 7.7, (7.29), deterministic form, under the localized characterization of `H¹₀`
(`H01InterBallMulHypothesis`, a pending input: the theorem `theorem_7_7_maximal` follows once
`H01_inter_ball_mul_of_vanishesOnFrontierWithin` supplies it, and the def is then deleted).

ROUTE DEVIATION (erratum 7.7-loc): the print (AKM 18241-18242) says the proof is "completely
analogous" to that of Theorem 7.1, that is, Lemma 7.15 followed by the comparison of `M_ρ` with
`ζ_ρ ∗` on `B_1 ∩ U`. That comparison does not hold on `B_1 ∩ U` for every `C^{1,γ}` domain `U`:
when `∂U` is internally tangent to `∂B_1` (for instance `U = B_3 \ B̄_{1/2}(e₁/2)`), `B_1 ∩ U` has
a crescent of thickness `t²` at distance `t` from the point of tangency, and a mass concentrated
there makes the ratio of the two sides unbounded as `ρ → 0` for `1 < p/2 < 1 + 1/d`. The
proof here goes through the set `Ũ` of the proof of Lemma 7.15, which has Lipschitz boundary:

1. Lemma 7.15 in its form on `Ũ` (`lemma_7_15_tilde_of_h01InterBallMulHypothesis`, the printed
   proof before its last step), with the term `‖M_ρ(1_Ũ|F|²)‖_{L̲^{p/2}(Ũ)}`;
2. the comparison of `M_ρ` with `ζ_ρ ∗` on `Ũ`
   (`exists_normalizedLqNorm_coarsenedMaximalFunction_le_of_isLipschitzOpenSet`, `p/2 > 1`);
3. `ζ_ρ ∗ 1_Ũ|F|² ≤ ζ_ρ ∗ 1_{B_1 ∩ U}|F|²`, since `ζ_ρ ≥ 0`;
4. `Ũ ⊆ B_1 ∩ U`, with the volume ratio `(|B_1 ∩ U| / |Ũ|)^{2/p}`
   (`normalizedLqNorm_le_rpow_mul_of_subset`).

The statement (7.29) is the printed one.

## Main results

* `theorem_7_7_maximal_of_h01InterBallMulHypothesis`: `theorem_7_7_maximal_statement` under
  `H01InterBallMulHypothesis`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The variable mollification is monotone in the set of the indicator: for `V ⊆ W` with
`|F|²` integrable on `W`, `ζ_ρ ∗ 1_V|F|² ≤ ζ_ρ ∗ 1_W|F|²` pointwise. -/
private theorem variableMollifierConv_indicatorSqNorm_mono_t77 {V W : Set (Vec d)}
    (hVW : V ⊆ W) {ρ : Vec d → ℝ} (hρ : ∀ x, 0 < ρ x) {F : Vec d → Vec d}
    (hW : Integrable (indicatorSqNorm W F)) (x : Vec d) :
    variableMollifierConv ρ (indicatorSqNorm V F) x ≤
      variableMollifierConv ρ (indicatorSqNorm W F) x := by
  unfold variableMollifierConv mollifierConv
  refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
      mul_nonneg (scaledMollifier_nonneg (hρ x) _) (indicatorSqNorm_nonneg V F y))
    (integrable_scaledMollifier_sub_mul (hρ x) hW.integrableOn)
    (Eventually.of_forall fun y => mul_le_mul_of_nonneg_left ?_
      (scaledMollifier_nonneg (hρ x) _))
  unfold indicatorSqNorm
  exact indicator_le_indicator_of_subset hVW (fun z => euclideanSq_nonneg' _) y

/-- **Theorem 7.7** (7.29), deterministic form, under the localized characterization of `H¹₀`
(`H01InterBallMulHypothesis`, a pending input: the theorem `theorem_7_7_maximal` follows once it
is supplied).

ROUTE DEVIATION (erratum 7.7-loc): the printed step "completely analogous to Theorem 7.1" (the
comparison of `M_ρ` with `ζ_ρ ∗` on `B_1 ∩ U`) fails when `B_1 ∩ U` has an internally tangent
crescent; the comparison is made on `Ũ` instead (see the module docstring). The statement is the
printed one. -/
theorem theorem_7_7_maximal_of_h01InterBallMulHypothesis
    (hH : ∀ d, H01InterBallMulHypothesis d) : theorem_7_7_maximal_statement := by
  intro d Λ CL p γ U hd hΛ hCL hp _ _ hU hUb V hV
  obtain ⟨C, hC, h⟩ :=
    lemma_7_15_tilde_of_h01InterBallMulHypothesis hH d Λ CL p γ U hd hΛ hCL hp hU hUb V hV
  have hVc := hV.1
  have hV1 : V ⊆ ball (0 : Vec d) 1 ∩ U := hV.2.2.1
  have hVo : IsOpen V := hVc.1
  have hVb : Bornology.IsBounded V :=
    (isBounded_ball (0 : Vec d) 1).subset fun y hy => (hV1 hy).1
  have hUo : IsOpen U := (isLipschitzDomain_of_isCkAlphaDomain_one hU).1
  have hW1m : MeasurableSet (ball (0 : Vec d) 1 ∩ U) := ((isOpen_ball _ _).inter hUo).measurableSet
  have hs : 1 < p / 2 := by linarith
  have hs0 : 0 < p / 2 := by linarith
  by_cases hVne : V.Nonempty
  swap
  · -- `Ũ = ∅`: the `F` term on `Ũ` is `0`
    refine ⟨C, hC, fun a ρ hρpos hρ hLip hBU hBV u g F hsol hvan => ?_⟩
    have hY0 : normalizedLqNorm V (p / 2)
        (coarsenedMaximalFunction ρ (indicatorSqNorm V F)) = 0 := by
      rw [not_nonempty_iff_eq_empty.1 hVne]
      unfold normalizedLqNorm
      rw [Measure.restrict_empty, lintegral_zero_measure, mul_zero,
        ENNReal.zero_rpow_of_pos (one_div_pos.2 hs0)]
    refine (h a ρ hρpos hρ hLip hBU hBV u g F hsol hvan).trans (mul_le_mul' le_rfl ?_)
    rw [hY0, add_zero]
    exact le_self_add
  have hV0 : volume V ≠ 0 := hVo.measure_ne_zero volume hVne
  have hW10 : volume (ball (0 : Vec d) 1 ∩ U) ≠ 0 := fun h0 => hV0 (measure_mono_null hV1 h0)
  have hW1t : volume (ball (0 : Vec d) 1 ∩ U) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' 0 _) (measure_mono inter_subset_left)
  obtain ⟨CM, hCM, hM⟩ := exists_normalizedLqNorm_coarsenedMaximalFunction_le_of_isLipschitzOpenSet
    (isCkAlphaOpenSet_zero_one_of_one hVc) hVne hVb hs
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0∞,
      r = (volume (ball (0 : Vec d) 1 ∩ U) * (volume V)⁻¹) ^ (1 / (p / 2)) := ⟨_, rfl⟩
  have hrt : r ≠ ⊤ := by
    rw [hr]
    exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hs0.le)
      (ENNReal.mul_ne_top hW1t (ENNReal.inv_ne_top.2 hV0))
  refine ⟨C * (1 + CM * r.toReal), by positivity,
    fun a ρ hρpos hρ hLip hBU hBV u g F hsol hvan => ?_⟩
  set A := (PDE.eLpMeanNormOn (ball (0 : Vec d) 1 ∩ U) 2 (fun x => euclideanNorm (g x))) ^ 2
  set Y := normalizedLqNorm (ball (0 : Vec d) 1 ∩ U) (p / 2)
    (fun x => ENNReal.ofReal
      (variableMollifierConv ρ (indicatorSqNorm (ball (0 : Vec d) 1 ∩ U) F) x)) with hY
  have hFW : Integrable (indicatorSqNorm (ball (0 : Vec d) 1 ∩ U) F) := by
    unfold indicatorSqNorm
    exact (integrableOn_euclideanSq_of_coord hsol.2.1).integrable_indicator hW1m
  have hFV : Integrable (indicatorSqNorm V F) := by
    unfold indicatorSqNorm
    exact ((integrableOn_euclideanSq_of_coord hsol.2.1).mono_set hV1).integrable_indicator
      hVo.measurableSet
  -- steps 2-4 of the route through `Ũ`
  have hYV : normalizedLqNorm V (p / 2) (coarsenedMaximalFunction ρ (indicatorSqNorm V F)) ≤
      ENNReal.ofReal CM * r * Y := by
    refine (hM ρ _ hρpos hρ (indicatorSqNorm_nonneg V F)
      (fun y hy => indicator_of_notMem hy _) hFV).trans ?_
    rw [mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hsub := normalizedLqNorm_le_rpow_mul_of_subset hV1 hW10 hW1t hs0
      (fun x => ENNReal.ofReal
        (variableMollifierConv ρ (indicatorSqNorm (ball (0 : Vec d) 1 ∩ U) F) x))
    rw [← hr, ← hY] at hsub
    refine le_trans ?_ hsub
    unfold normalizedLqNorm
    exact ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (lintegral_mono fun x =>
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        (variableMollifierConv_indicatorSqNorm_mono_t77 hV1 hρpos hFW x)) hs0.le))
      (one_div_nonneg.2 hs0.le)
  refine (h a ρ hρpos hρ hLip hBU hBV u g F hsol hvan).trans ?_
  calc ENNReal.ofReal C * (A + normalizedLqNorm V (p / 2)
        (coarsenedMaximalFunction ρ (indicatorSqNorm V F)))
      ≤ ENNReal.ofReal C * (A + ENNReal.ofReal CM * r * Y) :=
        mul_le_mul' le_rfl (add_le_add le_rfl hYV)
    _ ≤ ENNReal.ofReal C * ((1 + ENNReal.ofReal CM * r) * (A + Y)) := by
        refine mul_le_mul' le_rfl ?_
        calc A + ENNReal.ofReal CM * r * Y
            ≤ (A + Y) + ENNReal.ofReal CM * r * (A + Y) :=
              add_le_add le_self_add (mul_le_mul' le_rfl le_add_self)
          _ = (1 + ENNReal.ofReal CM * r) * (A + Y) := by ring
    _ = ENNReal.ofReal (C * (1 + CM * r.toReal)) * (A + Y) := by
        rw [ENNReal.ofReal_mul hC.le,
          ENNReal.ofReal_add zero_le_one (mul_nonneg hCM.le ENNReal.toReal_nonneg),
          ENNReal.ofReal_one, ENNReal.ofReal_mul hCM.le, ENNReal.ofReal_toReal hrt, mul_assoc]

end QSH
