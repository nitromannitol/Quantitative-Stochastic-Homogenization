import QuantitativeStochasticHomogenization.Ch05.Sec04.MollifiedEnergyBound
import QuantitativeStochasticHomogenization.Ch05.Sec04.UniformGaussianInputsHolds

/-!
# Theorem 4.24, (4.125): the assembly

Armstrong–Kuusi–Mourrat, Theorem 4.24, (4.125) for `p ∈ [2, ∞)` (proof on pp. 177–180), in
the three regimes of the frozen statements `MollifiedNegativeSobolevCorrector{Below,Critical,Above}`
(STATEMENT ERRATUM E-4.125-energy for the energy term; the D6-frac exclusion).

* `exists_gradFlux_sum_bound`: the gradient and flux terms, summed over the components `j`
  (`OsBound.max_zero`, `osBound_add_quasi`, `osBound_sum_fin_quasi`), from the per-component
  bounds (`GradFluxComponentBound`).
* `mollifiedNegativeSobolevCorrectorBelowLeHalf_holds`: `δ = min(δ_gf, δ_E)`, the minimum of the
  `δ` of `gradFluxComponentBound_below` (`2 + δ_gf`) and of `energyBound_below` (`1 + δ_E`), both
  chosen before `p`; the larger exponents are lowered by `OsBound.mono_exponent`.
* `mollifiedNegativeSobolevCorrectorCriticalLeHalf_holds`,
  `mollifiedNegativeSobolevCorrectorAboveLeHalf_holds`: every `s ∈ (0, 2)` for the gradient and
  flux terms and every `s ∈ (0, 1)` for the energy term.
* The three regimes are proved on the printed range `ε ∈ (0, ½]` (p. 172), the Props
  `MollifiedNegativeSobolevCorrector{Below,Critical,Above}LeHalf`: the frozen statements with
  `ε ≤ 1 / 2`. The inputs take `ε ≤ 1/2` (the split at `t = ε² ≤ 1/4`), so this is the book's
  proof. The frozen statements `mollifiedNegativeSobolevCorrector{Below,Critical,Above}_holds`
  (`ε < 1 / 2`) follow by restriction.

In each regime `C` is chosen after `p` (and `s`) and before the law; the homogenization data `S`
comes from `uniformGaussianInputs_holds`. The hypothesis `1 < Λ` of the frozen statements is the
hypothesis of every input.

The extra δ below d/2 is the one of `gradFluxComponentBound_below` and `energyBound_below`
(marked there).
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The sum over the components -/

/-- The constant of the sum of the gradient and flux terms over `d` components. -/
def gradFluxSumConst (d : ℕ) (s : ℝ) : ℝ :=
  (2 * quasiTriangleConst s) ^ (d - 1) * (2 * quasiTriangleConst s)

theorem gradFluxSumConst_pos {s : ℝ} (hs : 0 < s) : 0 < gradFluxSumConst d s := by
  have := two_le_quasiTriangleConst hs
  unfold gradFluxSumConst
  positivity

/-- **The gradient and flux terms of (4.125)**, summed over the components: if every component
of both terms is `O_s(θ)`, then `mollifiedCorrectorGradFlux ≤ O_s(gradFluxSumConst d s · θ)`. -/
theorem exists_gradFlux_sum_bound (hd : 2 ≤ d) {P : Measure (CoefficientField d Λ)}
    [IsProbabilityMeasure P] {S : HomogenizationData P} {α p : ℝ} {e : Vec d} {ε s θ : ℝ}
    (h : ∀ j : Fin d, GradFluxComponentBound S α p e ε j s θ) :
    ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧ OsBound P Z s (gradFluxSumConst d s * θ) ∧
      ∀ᵐ a ∂P, mollifiedCorrectorGradFlux S α p e ε a ≤ ENNReal.ofReal (Z a) := by
  choose Z hZm hZ hZae using fun j => (h j).1
  choose Z' hZm' hZ' hZae' using fun j => (h j).2
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have hY : ∀ j, OsBound P (fun a => max (Z j a) 0 + max (Z' j a) 0) s
      (quasiTriangleConst s * (θ + θ)) := fun j =>
    osBound_add_quasi (hZ j).max_zero (hZ' j).max_zero
  have hsum := osBound_sum_fin_quasi hY
  refine ⟨fun a => ∑ j, (max (Z j a) 0 + max (Z' j a) 0), hsum.1,
    hsum.mono_scale (le_of_eq ?_), ?_⟩
  · unfold gradFluxSumConst
    rw [Nat.add_sub_cancel]
    ring
  filter_upwards [ae_all_iff.2 hZae, ae_all_iff.2 hZae'] with a ha ha'
  have h0 : ∀ x : ℝ, 0 ≤ max x 0 := fun x => le_max_right x 0
  unfold mollifiedCorrectorGradFlux
  calc _ ≤ (∑ j, ENNReal.ofReal (max (Z j a) 0)) + ∑ j, ENNReal.ofReal (max (Z' j a) 0) :=
        add_le_add (Finset.sum_le_sum fun j _ =>
          (ha j).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
          (Finset.sum_le_sum fun j _ =>
            (ha' j).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    _ = ∑ j, ENNReal.ofReal (max (Z j a) 0 + max (Z' j a) 0) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_add (h0 _) (h0 _)).symm
    _ = _ := (ENNReal.ofReal_sum_of_nonneg fun j _ => add_nonneg (h0 _) (h0 _)).symm

/-- `c · (C θ) ≤ (c C + C') θ` for `C' ≥ 0`, `θ ≥ 0`. -/
private theorem mul_mul_le_add_mul {c C C' θ : ℝ} (hC' : 0 ≤ C') (hθ : 0 ≤ θ) :
    c * (C * θ) ≤ (c * C + C') * θ := by
  nlinarith

/-! ## (4.125) on the printed range `ε ∈ (0, ½]` -/

/-- **(4.125), `α < d/2`, on the printed range `ε ∈ (0, ½]`**: the frozen
`MollifiedNegativeSobolevCorrectorBelow` with `ε ≤ 1 / 2` (p. 172). -/
def MollifiedNegativeSobolevCorrectorBelowLeHalf : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → ∀ α : ℝ, 0 < α → α < (d : ℝ) / 2 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ, 2 ≤ p → (α - ⌊α⌋) * (p / (p - 1)) ≠ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        (∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧ OsBound P Z (2 + δ) (C * ε ^ α) ∧
          ∀ᵐ a ∂P, mollifiedCorrectorGradFlux S α p e ε a ≤ ENNReal.ofReal (Z a)) ∧
        (∃ W : CoefficientField d Λ → ℝ, Measurable W ∧ OsBound P W (1 + δ) (C * ε ^ α) ∧
          ∀ᵐ a ∂P, mollifiedCorrectorEnergy S α p e ε a ≤ ENNReal.ofReal (W a))

/-- **(4.125), `α = d/2`, on the printed range `ε ∈ (0, ½]`**: the frozen
`MollifiedNegativeSobolevCorrectorCritical` with `ε ≤ 1 / 2` (p. 172). -/
def MollifiedNegativeSobolevCorrectorCriticalLeHalf : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s : ℝ, 1 < Λ → 0 < s → s < 2 → ∀ α : ℝ, α = (d : ℝ) / 2 →
    ∀ p : ℝ, 2 ≤ p → (α - ⌊α⌋) * (p / (p - 1)) ≠ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        (∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧
          OsBound P Z s (C * ε ^ ((d : ℝ) / 2) * |Real.log ε| ^ ((1 : ℝ) / 2)) ∧
          ∀ᵐ a ∂P, mollifiedCorrectorGradFlux S α p e ε a ≤ ENNReal.ofReal (Z a)) ∧
        (s < 1 → ∃ W : CoefficientField d Λ → ℝ, Measurable W ∧
          OsBound P W s (C * ε ^ ((d : ℝ) / 2) * |Real.log ε| ^ ((1 : ℝ) / 2)) ∧
          ∀ᵐ a ∂P, mollifiedCorrectorEnergy S α p e ε a ≤ ENNReal.ofReal (W a))

/-- **(4.125), `α > d/2`, on the printed range `ε ∈ (0, ½]`**: the frozen
`MollifiedNegativeSobolevCorrectorAbove` with `ε ≤ 1 / 2` (p. 172). -/
def MollifiedNegativeSobolevCorrectorAboveLeHalf : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s : ℝ, 1 < Λ → 0 < s → s < 2 → ∀ α : ℝ, (d : ℝ) / 2 < α →
    ∀ p : ℝ, 2 ≤ p → (α - ⌊α⌋) * (p / (p - 1)) ≠ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        (∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧
          OsBound P Z s (C * ε ^ ((d : ℝ) / 2)) ∧
          ∀ᵐ a ∂P, mollifiedCorrectorGradFlux S α p e ε a ≤ ENNReal.ofReal (Z a)) ∧
        (s < 1 → ∃ W : CoefficientField d Λ → ℝ, Measurable W ∧
          OsBound P W s (C * ε ^ ((d : ℝ) / 2)) ∧
          ∀ᵐ a ∂P, mollifiedCorrectorEnergy S α p e ε a ≤ ENNReal.ofReal (W a))

/-! ## The three regimes -/

/-- **(4.125), `α < d/2`** (Theorem 4.24, STATEMENT ERRATUM E-4.125-energy for the energy term):
`gradFluxComponentBound_below` (`O_{2+δ_gf}`) summed over `j` and `energyBound_below`
(`O_{1+δ_E}`), with `δ = min(δ_gf, δ_E)` before `p` and `OsBound.mono_exponent`. -/
theorem mollifiedNegativeSobolevCorrectorBelowLeHalf_holds :
    MollifiedNegativeSobolevCorrectorBelowLeHalf := by
  intro d hd Λ hΛ α hα hαd
  obtain ⟨δg, hδg, hG⟩ := gradFluxComponentBound_below hd hΛ hα hαd
  obtain ⟨δE, hδE, hE⟩ := energyBound_below hd hΛ hα hαd
  have hδ : 0 < min δg δE := lt_min hδg hδE
  refine ⟨min δg δE, hδ, fun p hp hfrac => ?_⟩
  obtain ⟨Cg, hCg, hGp⟩ := hG p hp hfrac
  obtain ⟨CE, hCE, hEp⟩ := hE p hp hfrac
  have hκ : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hKg := gradFluxSumConst_pos (d := d) (by linarith : (0 : ℝ) < 2 + δg)
  set κg : ℝ := (2 * Real.exp 1 - 1) ^ (2 + min δg δE)⁻¹ * gradFluxSumConst d (2 + δg) with hκg
  set κE : ℝ := (2 * Real.exp 1 - 1) ^ (1 + min δg δE)⁻¹ with hκE
  have hκg0 : 0 < κg := mul_pos (Real.rpow_pos_of_pos hκ _) hKg
  have hκE0 : 0 < κE := Real.rpow_pos_of_pos hκ _
  refine ⟨κg * Cg + κE * CE, by positivity, fun P hP => ?_⟩
  have := hP.1
  obtain ⟨S⟩ := (uniformGaussianInputs_holds hd hΛ).nonempty_homogenizationData P hP
  refine ⟨S, fun e he ε hε hε2 => ⟨?_, ?_⟩⟩
  · obtain ⟨Z, hZm, hZ, hZae⟩ := exists_gradFlux_sum_bound hd (hGp P hP S e he ε hε hε2)
    refine ⟨Z, hZm, (hZ.mono_exponent (by linarith)
      (by linarith [min_le_left δg δE])).mono_scale ?_, hZae⟩
    calc (2 * Real.exp 1 - 1) ^ (2 + min δg δE)⁻¹ * (gradFluxSumConst d (2 + δg) * (Cg * ε ^ α))
        = κg * (Cg * ε ^ α) := by rw [hκg]; ring
      _ ≤ _ := mul_mul_le_add_mul (by positivity) (by positivity)
  · obtain ⟨W, hWm, hW, hWae⟩ := hEp P hP S e he ε hε hε2
    refine ⟨W, hWm, (hW.mono_exponent (by linarith)
      (by linarith [min_le_right δg δE])).mono_scale ?_, hWae⟩
    calc (2 * Real.exp 1 - 1) ^ (1 + min δg δE)⁻¹ * (CE * ε ^ α) = κE * (CE * ε ^ α) := rfl
      _ ≤ (κE * CE + κg * Cg) * ε ^ α := mul_mul_le_add_mul (by positivity) (by positivity)
      _ = _ := by ring

/-- **(4.125), `α = d/2`** (Theorem 4.24, STATEMENT ERRATUM E-4.125-energy for the energy term):
`gradFluxComponentBound_critical` at `s ∈ (0, 2)` summed over `j`, and, for `s < 1`,
`energyBound_critical`. -/
theorem mollifiedNegativeSobolevCorrectorCriticalLeHalf_holds :
    MollifiedNegativeSobolevCorrectorCriticalLeHalf := by
  intro d hd Λ s hΛ hs0 hs2 α hαd p hp hfrac
  obtain ⟨Cg, hCg, hGp⟩ := gradFluxComponentBound_critical hd hΛ hs0 hs2 hαd hp hfrac
  obtain ⟨CE, hCE, hEp⟩ : ∃ CE : ℝ, 0 < CE ∧ (s < 1 →
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        EnergyBound S α p e ε s (CE * ε ^ ((d : ℝ) / 2) * |Real.log ε| ^ ((1 : ℝ) / 2))) := by
    by_cases hs1 : s < 1
    · obtain ⟨CE, hCE, h⟩ := energyBound_critical hd hΛ hs0 hs1 hαd hp hfrac
      exact ⟨CE, hCE, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hs1⟩
  have hKg := gradFluxSumConst_pos (d := d) hs0
  refine ⟨gradFluxSumConst d s * Cg + CE, by positivity, fun P hP => ?_⟩
  have := hP.1
  obtain ⟨S⟩ := (uniformGaussianInputs_holds hd hΛ).nonempty_homogenizationData P hP
  refine ⟨S, fun e he ε hε hε2 => ⟨?_, fun hs1 => ?_⟩⟩
  · obtain ⟨Z, hZm, hZ, hZae⟩ := exists_gradFlux_sum_bound hd (hGp P hP S e he ε hε hε2)
    refine ⟨Z, hZm, hZ.mono_scale ?_, hZae⟩
    calc gradFluxSumConst d s * (Cg * ε ^ ((d : ℝ) / 2) * |Real.log ε| ^ ((1 : ℝ) / 2))
        = gradFluxSumConst d s * (Cg * (ε ^ ((d : ℝ) / 2) * |Real.log ε| ^ ((1 : ℝ) / 2))) := by
          ring
      _ ≤ (gradFluxSumConst d s * Cg + CE) * (ε ^ ((d : ℝ) / 2) * |Real.log ε| ^ ((1 : ℝ) / 2)) :=
          mul_mul_le_add_mul hCE.le (by positivity)
      _ = _ := by ring
  · obtain ⟨W, hWm, hW, hWae⟩ := hEp hs1 P hP S e he ε hε hε2
    refine ⟨W, hWm, hW.mono_scale ?_, hWae⟩
    have hX : 0 ≤ ε ^ ((d : ℝ) / 2) * |Real.log ε| ^ ((1 : ℝ) / 2) := by positivity
    calc CE * ε ^ ((d : ℝ) / 2) * |Real.log ε| ^ ((1 : ℝ) / 2)
        = CE * (ε ^ ((d : ℝ) / 2) * |Real.log ε| ^ ((1 : ℝ) / 2)) := by ring
      _ ≤ (gradFluxSumConst d s * Cg + CE) * (ε ^ ((d : ℝ) / 2) * |Real.log ε| ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (by linarith [mul_pos hKg hCg]) hX
      _ = _ := by ring

/-- **(4.125), `α > d/2`** (Theorem 4.24, STATEMENT ERRATUM E-4.125-energy for the energy term):
`gradFluxComponentBound_above` at `s ∈ (0, 2)` summed over `j`, and, for `s < 1`,
`energyBound_above`. -/
theorem mollifiedNegativeSobolevCorrectorAboveLeHalf_holds :
    MollifiedNegativeSobolevCorrectorAboveLeHalf := by
  intro d hd Λ s hΛ hs0 hs2 α hαd p hp hfrac
  obtain ⟨Cg, hCg, hGp⟩ := gradFluxComponentBound_above hd hΛ hs0 hs2 hαd hp hfrac
  obtain ⟨CE, hCE, hEp⟩ : ∃ CE : ℝ, 0 < CE ∧ (s < 1 →
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∀ e : Vec d, euclideanNorm e < 1 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        EnergyBound S α p e ε s (CE * ε ^ ((d : ℝ) / 2))) := by
    by_cases hs1 : s < 1
    · obtain ⟨CE, hCE, h⟩ := energyBound_above hd hΛ hs0 hs1 hαd hp hfrac
      exact ⟨CE, hCE, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hs1⟩
  have hKg := gradFluxSumConst_pos (d := d) hs0
  refine ⟨gradFluxSumConst d s * Cg + CE, by positivity, fun P hP => ?_⟩
  have := hP.1
  obtain ⟨S⟩ := (uniformGaussianInputs_holds hd hΛ).nonempty_homogenizationData P hP
  refine ⟨S, fun e he ε hε hε2 => ⟨?_, fun hs1 => ?_⟩⟩
  · obtain ⟨Z, hZm, hZ, hZae⟩ := exists_gradFlux_sum_bound hd (hGp P hP S e he ε hε hε2)
    exact ⟨Z, hZm, hZ.mono_scale (mul_mul_le_add_mul hCE.le (by positivity)), hZae⟩
  · obtain ⟨W, hWm, hW, hWae⟩ := hEp hs1 P hP S e he ε hε hε2
    exact ⟨W, hWm, hW.mono_scale (mul_le_mul_of_nonneg_right
      (by linarith [mul_pos hKg hCg]) (by positivity)), hWae⟩

/-! ## The frozen statements, on `ε ∈ (0, ½)` -/

/-- **(4.125), `α < d/2`**, the frozen statement:
`mollifiedNegativeSobolevCorrectorBelowLeHalf_holds` restricted to `ε < 1/2`. -/
theorem mollifiedNegativeSobolevCorrectorBelow_holds : MollifiedNegativeSobolevCorrectorBelow := by
  intro d hd Λ hΛ α hα hαd
  obtain ⟨δ, hδ, h⟩ := mollifiedNegativeSobolevCorrectorBelowLeHalf_holds d hd Λ hΛ α hα hαd
  refine ⟨δ, hδ, fun p hp hfrac => ?_⟩
  obtain ⟨C, hC, h⟩ := h p hp hfrac
  refine ⟨C, hC, fun P hP => ?_⟩
  obtain ⟨S, h⟩ := h P hP
  exact ⟨S, fun e he ε hε hε2 => h e he ε hε hε2.le⟩

/-- **(4.125), `α = d/2`**, the frozen statement:
`mollifiedNegativeSobolevCorrectorCriticalLeHalf_holds` restricted to `ε < 1/2`. -/
theorem mollifiedNegativeSobolevCorrectorCritical_holds :
    MollifiedNegativeSobolevCorrectorCritical := by
  intro d hd Λ s hΛ hs0 hs2 α hαd p hp hfrac
  obtain ⟨C, hC, h⟩ :=
    mollifiedNegativeSobolevCorrectorCriticalLeHalf_holds d hd Λ s hΛ hs0 hs2 α hαd p hp hfrac
  refine ⟨C, hC, fun P hP => ?_⟩
  obtain ⟨S, h⟩ := h P hP
  exact ⟨S, fun e he ε hε hε2 => h e he ε hε hε2.le⟩

/-- **(4.125), `α > d/2`**, the frozen statement:
`mollifiedNegativeSobolevCorrectorAboveLeHalf_holds` restricted to `ε < 1/2`. -/
theorem mollifiedNegativeSobolevCorrectorAbove_holds : MollifiedNegativeSobolevCorrectorAbove := by
  intro d hd Λ s hΛ hs0 hs2 α hαd p hp hfrac
  obtain ⟨C, hC, h⟩ :=
    mollifiedNegativeSobolevCorrectorAboveLeHalf_holds d hd Λ s hΛ hs0 hs2 α hαd p hp hfrac
  refine ⟨C, hC, fun P hP => ?_⟩
  obtain ⟨S, h⟩ := h P hP
  exact ⟨S, fun e he ε hε hε2 => h e he ε hε hε2.le⟩

end QSH

end
