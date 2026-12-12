import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem46Localization
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421Bridge
import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenFromSlope
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizedEnergyJointMeasurability

/-!
# Theorem 4.6 (iv) without the excluded corner: Step 4 of the printed proof at the exponent `s`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Theorem 4.6 (iv) (AKM 8669-8674), proof of Theorem 4.6, Step 4 (AKM 8776-8779): "Now that we
have proved Fluc(s, d/2) for every s < 2, we may apply once more Propositions 4.10 and 4.11 to
obtain that ... Loc(s, δ, d/2 (1 + δ) + δ − η) hold for every s < 2 and δ, η > 0."

Step 4 applies Proposition 4.11 (AKM 8713-8717, for every `s ∈ (0, ∞)` and `α ∈ (0, d/s)`;
its proof fixes `s ∈ (0, 2)`, (4.84), AKM 10052-10053) at the exponent `s` of the statement and
`α = d/2`, with `Fluc(s, d/2)`. No intermediate exponent is used, so the corner `s ≤ 1`,
`γ ≥ d`, excluded in `UniformLocalizationJ1`, is covered.

* `PilotLocalizationEstimatesAll`: Proposition 4.11 for the localized energies in the range
  `s ∈ (0, 2)` of (4.84). This is the body of `PilotLocalizationEstimates`, which assumes `1 < s`.
* `UniformLocalizationJ1Full`: the statement of `UniformLocalizationJ1` without the hypothesis
  `¬ (s ≤ 1 ∧ d ≤ γ)`.
* `uniformLocalizationJ1Full_of_loc_pilotAll`: Step 4, from the bootstrap form of
  Proposition 4.11 and `PilotLocalizationEstimatesAll`. `Fluc(s, d/2)` for `s ∈ (0, 2)`
  (`exists_uniform_flucEstimateAt_half_dim`) and Proposition 4.11 at `(s, d/2, δ, ε)` give
  Theorem 4.6 (iv) for all `s ∈ (0, 2)` and `δ, ε > 0`. Below `r = 2` and for `γ ≤ 0` the
  localization is `0` and `J₁` is bounded (`aeOsBound_abs_J1Heat_sub_zero`).
* By the printed route of Proposition 4.11 (localized families at the same `α`), from
  Lemmas 4.21-4.22 on the classes `FlucLaw` (`FlucApproximationEstimates`):
  `pilotLocalizationEstimatesAll_of_flucApproximation`,
  `uniformLocalizationJ1Full_of_flucApproximation`, and with `FlucApproximationEstimates` from
  (4.91) (`flucApproximationEstimates_holds`): `uniformLocalizationJ1Full_holds`, and
  `uniformLocalizationJ1_holds` (the statement with the corner excluded) from it.
* Filled gap (E-4.27-S6 item 9): the same construction gives a localized `J₁^{(δ)}` that is
  jointly measurable in the coefficients and the centre, `(a, x) ↦ 1_U(x) J₁^{(δ)}(a, x, r, p, q)`
  `F(V) ⊗ Borel`-measurable when `B_{r^{1+δ}}(x) ⊆ V` for `x ∈ U`
  (`uniformLocalizationJ1Full_of_loc_pilotAll_measurable`,
  `uniformLocalizationJ1Full_holds_measurable`; `measurable_indicator_familyJ1`). An internal
  strengthening; the frozen statement is unchanged.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- **Proposition 4.11** (AKM 8713-8717) for the localized energies, in the range of its proof
(4.84) (AKM 10052-10053): `s ∈ (0, 2)`, `α ∈ (0, d/2]`, `δ, η > 0`. The body is that of
`PilotLocalizationEstimates`, which assumes `1 < s`. -/
def PilotLocalizationEstimatesAll (d : ℕ) (Λ : ℝ) : Prop :=
  ∀ s α δ η C : ℝ, 0 < s → s < 2 → 0 < α → α ≤ (d : ℝ) / 2 → 0 < δ → 0 < η → 0 < C →
    ∃ αc σ θ C₀ D : ℝ, 0 < σ ∧ 0 < θ ∧ 0 < C₀ ∧ 0 < D ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α C →
        ∀ W : LocalizedFamily d Λ δ (min (α * (1 + δ) + δ) ((d : ℝ) / s) - η) αc σ θ C₀,
        ∀ (z : Vec d) (r : ℝ) (hr : 2 ≤ r) (p q : Vec d),
          euclideanNorm p < 1 → euclideanNorm q < 1 →
          AEOsBound P (fun a => |J1Heat a z r p q - localizedJ1 (W a z r hr) r p q|) s
            (D * r ^ (-(min (α * (1 + δ) + δ) ((d : ℝ) / s) - η)))

/-- **Theorem 4.6 (iv)** (AKM 8669-8674) in the book's ranges `s ∈ (0, 2)`, `δ, ε > 0`, with
constants chosen before the law: `UniformLocalizationJ1` without the hypothesis
`¬ (s ≤ 1 ∧ d ≤ γ)`. -/
def UniformLocalizationJ1Full : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s δ ε : ℝ, 1 < Λ → 0 < s → s < 2 → 0 < δ → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∃ Jδ : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ,
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∀ (z : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
          euclideanNorm p < 1 → euclideanNorm q < 1 →
          @Measurable (CoefficientField d Λ) ℝ (localSigma (ball z (r ^ (1 + δ))))
            inferInstance (fun a => Jδ a z r p q) ∧
          AEOsBound P (fun a => |J1Heat a z r p q - Jδ a z r p q|) s
            (C * r ^ (-(min ((d : ℝ) / s) ((d : ℝ) / 2 * (1 + δ) + δ) - ε)))

/-- Filled gap (E-4.27-S6 item 9): joint measurability of the localized J₁, from the construction
of Theorem 4.6 (iv). **Step 4 of the proof of Theorem 4.6** (AKM 8776-8779), part (iv), with the
localized energy of the construction (`familyJ1` of a localized family), which is moreover jointly
measurable in the coefficients and the centre (`measurable_indicator_familyJ1`). From Proposition
4.11 in the two forms it is used in: at the exponents of the bootstrap (`hloc`, which gives
`Fluc(s, d/2)` for `s ∈ (0, 2)`) and at the exponent `s` of the statement and `α = d/2`
(`hpilot`), with `Fluc(s, d/2)` for `s ∈ (0, 2)` (`exists_uniform_flucEstimateAt_half_dim`), and
`η = ε`. Below `r = 2`, and for `γ ≤ 0`, the localization is `0` and `J₁` is bounded (fill,
`aeOsBound_abs_J1Heat_sub_zero`). -/
theorem uniformLocalizationJ1Full_of_loc_pilotAll_measurable
    (hloc : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → UniformLocalizationEstimates d Λ)
    (hpilot : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → PilotLocalizationEstimatesAll d Λ)
    (d : ℕ) (hd : 2 ≤ d) (Λ s δ ε : ℝ) (hΛ : 1 < Λ) (hs0 : 0 < s) (hs2 : s < 2) (hδ : 0 < δ)
    (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ Jδ : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ,
      (∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∀ (z : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
          euclideanNorm p < 1 → euclideanNorm q < 1 →
          @Measurable (CoefficientField d Λ) ℝ (localSigma (ball z (r ^ (1 + δ))))
            inferInstance (fun a => Jδ a z r p q) ∧
          AEOsBound P (fun a => |J1Heat a z r p q - Jδ a z r p q|) s
            (C * r ^ (-(min ((d : ℝ) / s) ((d : ℝ) / 2 * (1 + δ) + δ) - ε)))) ∧
      ∀ (r : ℝ) (p q : Vec d) (U V : Set (Vec d)), MeasurableSet U →
        (∀ x ∈ U, ball x (r ^ (1 + δ)) ⊆ V) →
        @Measurable (CoefficientField d Λ × Vec d) ℝ
          (@Prod.instMeasurableSpace _ _ (localSigma V) _) _
          (fun w => U.indicator (fun x => Jδ w.1 x r p q) w.2) := by
  have hΛ0 : 0 ≤ Λ := by linarith
  have hd0 : 0 < d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb2 : 0 < (d : ℝ) / 2 := by linarith
  have hBpos : 0 < (|Λ| + 1) / Real.log 2 ^ s⁻¹ :=
    div_pos (by positivity) (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _)
  set γ : ℝ := min ((d : ℝ) / s) ((d : ℝ) / 2 * (1 + δ) + δ) - ε with hγdef
  have hγ' : min ((d : ℝ) / 2 * (1 + δ) + δ) ((d : ℝ) / s) - ε = γ := by
    rw [hγdef, min_comm]
  by_cases hγ0 : γ ≤ 0
  · -- `γ ≤ 0`: the localization `0` works, `J₁` being bounded on the unit ball
    refine ⟨(|Λ| + 1) / Real.log 2 ^ s⁻¹, hBpos, fun _ _ _ _ _ => 0,
      fun P hP z r hr p q hp hq => ⟨measurable_const, ?_⟩, fun r p q U V _ _ => ?_⟩
    swap
    · have h0 : (fun w : CoefficientField d Λ × Vec d =>
          U.indicator (fun _ => (0 : ℝ)) w.2) = fun _ => 0 :=
        funext fun w => by simp
      rw [h0]
      exact @measurable_const _ _ _ (@Prod.instMeasurableSpace _ _ (localSigma V) _) _
    have : IsProbabilityMeasure P := hP.1
    refine (aeOsBound_abs_J1Heat_sub_zero hd0 hΛ0 hs0 z (by linarith) hp hq).mono_scale ?_
    exact le_mul_of_one_le_right hBpos.le (Real.one_le_rpow hr (by linarith))
  rw [not_le] at hγ0
  -- `Fluc(s, d/2)` for every law, then Proposition 4.11 at `(s, d/2, δ, ε)`
  have hG := uniformGaussianInputs_holds hd hΛ
  obtain ⟨CF, hCF, hF⟩ := exists_uniform_flucEstimateAt_half_dim hd
    (hG.uniformBaseFluctuation hd hΛ) (uniformImprovementOfAdditivity_holds hd hΛ)
    (hloc d hd Λ hΛ) hs0 hs2
  obtain ⟨αc, σ, θ, C₀, D, hσ, hθ, hC₀, hD, hloc⟩ :=
    hpilot d hd Λ hΛ s ((d : ℝ) / 2) δ ε CF hs0 hs2 hb2 le_rfl hδ hε hCF
  obtain ⟨W, hWm⟩ := exists_localizedFamily_measurable d hΛ0 δ
    (min ((d : ℝ) / 2 * (1 + δ) + δ) ((d : ℝ) / s) - ε) αc hσ hθ hC₀
  refine ⟨max D ((|Λ| + 1) / Real.log 2 ^ s⁻¹ * 2 ^ γ), lt_max_of_lt_left hD, familyJ1 W,
    fun P hP z r hr p q hp hq => ⟨?_, ?_⟩,
    fun r p q U V hU hV => measurable_indicator_familyJ1 hΛ0 hσ hθ hC₀ W r p q hU hV⟩
  · by_cases hr2 : 2 ≤ r
    · have he : (fun a => familyJ1 W a z r p q) = fun a => localizedJ1 (W a z r hr2) r p q := by
        funext a
        simp [familyJ1, hr2]
      rw [he]
      exact hWm z r hr2 p q
    · have he : (fun a => familyJ1 W a z r p q) = fun _ => (0 : ℝ) := by
        funext a
        simp [familyJ1, hr2]
      rw [he]
      exact measurable_const
  · have : IsProbabilityMeasure P := hP.1
    have hr0 : 0 < r := by linarith
    have hpos : 0 < r ^ (-γ) := Real.rpow_pos_of_pos hr0 _
    by_cases hr2 : 2 ≤ r
    · obtain ⟨J, hJ⟩ := (hG.hasJointHeatVersion hd hΛ P hP).exists_isBoundedJointVersion hd0
      have h1 := hloc P hP J hJ (hF P hP J hJ) W z r hr2 p q hp hq
      have hsc : D * r ^ (-(min ((d : ℝ) / 2 * (1 + δ) + δ) ((d : ℝ) / s) - ε)) ≤
          max D ((|Λ| + 1) / Real.log 2 ^ s⁻¹ * 2 ^ γ) * r ^ (-γ) := by
        rw [hγ']
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le
      have he : (fun a => |J1Heat a z r p q - familyJ1 W a z r p q|) =
          fun a => |J1Heat a z r p q - localizedJ1 (W a z r hr2) r p q| := by
        funext a
        simp [familyJ1, hr2]
      rw [he]
      exact h1.mono_scale hsc
    · have hr2' : r ≤ 2 := (not_le.mp hr2).le
      have he : (fun a => |J1Heat a z r p q - familyJ1 W a z r p q|) =
          fun a => |J1Heat a z r p q - 0| := by
        funext a
        simp [familyJ1, hr2]
      rw [he]
      refine (aeOsBound_abs_J1Heat_sub_zero hd0 hΛ0 hs0 z hr0 hp hq).mono_scale ?_
      have h1 : r ^ γ ≤ 2 ^ γ := Real.rpow_le_rpow hr0.le hr2' hγ0.le
      have h3 : 0 < r ^ γ := Real.rpow_pos_of_pos hr0 _
      have h4 : 1 ≤ 2 ^ γ * (r ^ γ)⁻¹ := by
        rw [← div_eq_mul_inv]
        exact (one_le_div h3).2 h1
      calc (|Λ| + 1) / Real.log 2 ^ s⁻¹
          ≤ (|Λ| + 1) / Real.log 2 ^ s⁻¹ * (2 ^ γ * (r ^ γ)⁻¹) :=
            le_mul_of_one_le_right hBpos.le h4
        _ = (|Λ| + 1) / Real.log 2 ^ s⁻¹ * 2 ^ γ * r ^ (-γ) := by
            rw [Real.rpow_neg hr0.le]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le

/-- **Step 4 of the proof of Theorem 4.6** (AKM 8776-8779), part (iv), from Proposition 4.11 in
the two forms it is used in (`uniformLocalizationJ1Full_of_loc_pilotAll_measurable`, its first
clause). -/
theorem uniformLocalizationJ1Full_of_loc_pilotAll
    (hloc : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → UniformLocalizationEstimates d Λ)
    (hpilot : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → PilotLocalizationEstimatesAll d Λ) :
    UniformLocalizationJ1Full := by
  intro d hd Λ s δ ε hΛ hs0 hs2 hδ hε
  obtain ⟨C, hC, Jδ, h, -⟩ := uniformLocalizationJ1Full_of_loc_pilotAll_measurable hloc hpilot
    d hd Λ s δ ε hΛ hs0 hs2 hδ hε
  exact ⟨C, hC, Jδ, h⟩

/-- **Proposition 4.11 for the localized energies in the range (4.84)**, `s ∈ (0, 2)`, by the
printed route (AKM 8713-8717, 10050-10079, 10474-10552): the localized families are built at the
same `α` as `Fluc(s, α)`, from Lemmas 4.21-4.22 on the classes `FlucLaw`
(`FlucApproximationEstimates`). -/
theorem pilotLocalizationEstimatesAll_of_flucApproximation {d : ℕ} {Λ : ℝ} (hΛ : 1 < Λ)
    (h : FlucApproximationEstimates d Λ) : PilotLocalizationEstimatesAll d Λ :=
  fun _ _ _ _ _ hs0 hs2 hα0 hα hδ hη hC =>
    localizationEstimates_of_flucApproximation hΛ h hs0 hs2 hα0 hα hδ hη hC

/-- **Theorem 4.6 (iv)** (AKM 8669-8674) in the book's ranges `s ∈ (0, 2)`, `δ, ε > 0`, by the
printed route from Lemmas 4.21-4.22 on the classes `FlucLaw`: Proposition 4.11 at the exponents
of the bootstrap gives `Fluc(s, d/2)` (Steps 1-3), and once more at the exponent `s` and
`α = d/2` it gives `Loc` (Step 4, AKM 8776-8779). -/
theorem uniformLocalizationJ1Full_of_flucApproximation
    (h : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → FlucApproximationEstimates d Λ) :
    UniformLocalizationJ1Full :=
  uniformLocalizationJ1Full_of_loc_pilotAll
    (fun d hd Λ hΛ => uniformLocalizationEstimates_of_flucApproximation hΛ (h d hd Λ hΛ))
    (fun d hd Λ hΛ => pilotLocalizationEstimatesAll_of_flucApproximation hΛ (h d hd Λ hΛ))

/-- **Theorem 4.6 (iv)** (AKM 8669-8674) in the book's ranges `s ∈ (0, 2)`, `δ, ε > 0`, with
constants chosen before the law: Step 4 of the printed proof (AKM 8776-8779), with Lemmas
4.21-4.22 on the classes `FlucLaw` from (4.91) (`flucApproximationEstimates_holds`). -/
theorem uniformLocalizationJ1Full_holds : UniformLocalizationJ1Full :=
  uniformLocalizationJ1Full_of_flucApproximation fun _ hd _ hΛ =>
    flucApproximationEstimates_holds hd hΛ

/-- **Theorem 4.6 (iv)** in the book's ranges, with the corner `s ≤ 1`, `d ≤ γ` excluded by
hypothesis (`UniformLocalizationJ1`): `uniformLocalizationJ1Full_holds`, the hypothesis unused. -/
theorem uniformLocalizationJ1_holds : UniformLocalizationJ1 :=
  fun d hd Λ s δ ε hΛ hs0 hs2 hδ hε _ =>
    uniformLocalizationJ1Full_holds d hd Λ s δ ε hΛ hs0 hs2 hδ hε

/-- Filled gap (E-4.27-S6 item 9): joint measurability of the localized J₁, from the construction
of Theorem 4.6 (iv). **Theorem 4.6 (iv)** (AKM 8669-8674) as in `uniformLocalizationJ1Full_holds`,
with a localized energy `J₁^{(δ)}` such that moreover, for every measurable set `U` of centres and
every `V ⊇ B_{r^{1+δ}}(x)` (`x ∈ U`), `(a, x) ↦ 1_U(x) J₁^{(δ)}(a, x, r, p, q)` is
`F(V) ⊗ Borel`-measurable. Same construction (`familyJ1` of a localized family,
`measurable_indicator_familyJ1`); an internal strengthening, the frozen statement is unchanged. -/
theorem uniformLocalizationJ1Full_holds_measurable (d : ℕ) (hd : 2 ≤ d) (Λ s δ ε : ℝ)
    (hΛ : 1 < Λ) (hs0 : 0 < s) (hs2 : s < 2) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ Jδ : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ,
      (∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∀ (z : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
          euclideanNorm p < 1 → euclideanNorm q < 1 →
          @Measurable (CoefficientField d Λ) ℝ (localSigma (ball z (r ^ (1 + δ))))
            inferInstance (fun a => Jδ a z r p q) ∧
          AEOsBound P (fun a => |J1Heat a z r p q - Jδ a z r p q|) s
            (C * r ^ (-(min ((d : ℝ) / s) ((d : ℝ) / 2 * (1 + δ) + δ) - ε)))) ∧
      ∀ (r : ℝ) (p q : Vec d) (U V : Set (Vec d)), MeasurableSet U →
        (∀ x ∈ U, ball x (r ^ (1 + δ)) ⊆ V) →
        @Measurable (CoefficientField d Λ × Vec d) ℝ
          (@Prod.instMeasurableSpace _ _ (localSigma V) _) _
          (fun w => U.indicator (fun x => Jδ w.1 x r p q) w.2) :=
  uniformLocalizationJ1Full_of_loc_pilotAll_measurable
    (fun _ hd' _ hΛ' => uniformLocalizationEstimates_of_flucApproximation hΛ'
      (flucApproximationEstimates_holds hd' hΛ'))
    (fun _ hd' _ hΛ' => pilotLocalizationEstimatesAll_of_flucApproximation hΛ'
      (flucApproximationEstimates_holds hd' hΛ')) d hd Λ s δ ε hΛ hs0 hs2 hδ hε

end QSH
