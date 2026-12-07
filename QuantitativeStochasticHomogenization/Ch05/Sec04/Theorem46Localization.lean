import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenProved
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizedFamilyMeasurability

/-!
# Theorem 4.6 (iv) in the book's ranges, except one corner

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Theorem 4.6 (iv), with constants chosen before the law.

The proof is a composition of results already proved, with no new mathematics. For `γ ≤ 0` the
localization `J₁^{(δ)} := 0` works, because `J₁` is bounded on the unit ball. For `γ > 0` the
localized family of Lemma 4.22 at a stochastic exponent `s' ∈ (1, 2)` with `s ≤ s'` and
`s' γ < d` (this is possible exactly outside the corner `s ≤ 1`, `d ≤ γ`) and the fluctuation
`Fluc(s', d/2)` that holds for every law (`exists_uniform_flucEstimateAt_half_dim`) give the
localization error `O_{s'}(C r^{-γ})` for `r ≥ 2`, hence `O_s(C' r^{-γ})`
(`AEOsBound.mono_exponent`); below `r = 2` the localization is `0` and `J₁` is bounded.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **A smaller exponent for almost surely measurable variables.** If `X ≤ O_s(θ)` and
`0 < s' ≤ s`, then `X ≤ O_{s'}((2e - 1)^(1/s') θ)`. -/
theorem AEOsBound.mono_exponent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {s s' θ : ℝ} (h : AEOsBound P X s θ) (hs' : 0 < s')
    (hss : s' ≤ s) : AEOsBound P X s' ((2 * Real.exp 1 - 1) ^ s'⁻¹ * θ) := by
  obtain ⟨Y, hXY, hY⟩ := h.exists_osBound
  exact (hY.mono_exponent hs' hss).aeOsBound_of_ae_eq hXY

/-- `J₁(Φ_{z,r}, p, q)` is `O_s(C)` for `p, q` in the open unit ball, with `C = (|Λ| + 1) /
(log 2)^{1/s}`. -/
theorem aeOsBound_abs_J1Heat_sub_zero (hd : 0 < d) (hΛ : 0 ≤ Λ) {s : ℝ} (hs : 0 < s)
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P] (z : Vec d) {r : ℝ}
    (hr : 0 < r) {p q : Vec d} (hp : euclideanNorm p < 1) (hq : euclideanNorm q < 1) :
    AEOsBound P (fun a => |J1Heat a z r p q - 0|) s ((|Λ| + 1) / Real.log 2 ^ s⁻¹) := by
  have hc : 0 < |Λ| + 1 := by positivity
  have hb : AEOsBound P (fun _ => |Λ| + 1) s ((|Λ| + 1) / Real.log 2 ^ s⁻¹) :=
    (osBound_of_le_const measurable_const hs hc
      (Filter.Eventually.of_forall fun _ => le_rfl)).aeOsBound_of_ae_eq Filter.EventuallyEq.rfl
  refine AEOsBound.of_le
    ((aestronglyMeasurable_J1Heat hΛ P z r hr p q).aemeasurable.sub measurable_const.aemeasurable
      |>.abs) hb (Filter.Eventually.of_forall fun a => ?_)
  simpa using abs_J1Heat_le_of_norm_lt_one hd a z r hp hq

/-- **Theorem 4.6 (iv)** in the book's ranges of `s ∈ (0, 2)`, `δ > 0` and
`ε > 0`, with constants chosen before the law, except for one corner. Put
`γ := d/s ∧ (d/2 (1 + δ) + δ) - ε`. There are `C(δ, ε, s, d, Λ)` and a function `J₁^{(δ)}` of the
coefficient field, which does not depend on the law, such that for every law satisfying the
assumptions, every `z`, `r ≥ 1` and `p, q` in the open unit ball `B₁`, `J₁^{(δ)}(z, r, p, q)` is
`F(B_{r^{1+δ}}(z))`-measurable and
`|J₁(Φ_{z,r}, p, q) - J₁^{(δ)}(z, r, p, q)| ≤ O_s(C r^{-γ})`, the difference being almost surely
measurable (Remark 5.17).

**The excluded corner**: `s ≤ 1` and `d ≤ γ`. It is excluded by the hypothesis
`¬ (s ≤ 1 ∧ d ≤ γ)`; it needs Lemma 4.22 at `s ≤ 1`, which is not available (the localization
estimate is proved for `s ∈ (1, 2)` and `s γ < d`, and the lower exponent `s ≤ 1` is reached by
`O_{s'} ⟹ O_s` only if `γ < d/s'` for some `s' > 1`, i.e. `γ < d`). -/
def UniformLocalizationJ1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s δ ε : ℝ, 1 < Λ → 0 < s → s < 2 → 0 < δ → 0 < ε →
    ¬ (s ≤ 1 ∧ (d : ℝ) ≤ min ((d : ℝ) / s) ((d : ℝ) / 2 * (1 + δ) + δ) - ε) →
    ∃ C : ℝ, 0 < C ∧ ∃ Jδ : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ,
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∀ (z : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
          euclideanNorm p < 1 → euclideanNorm q < 1 →
          @Measurable (CoefficientField d Λ) ℝ (localSigma (ball z (r ^ (1 + δ))))
            inferInstance (fun a => Jδ a z r p q) ∧
          AEOsBound P (fun a => |J1Heat a z r p q - Jδ a z r p q|) s
            (C * r ^ (-(min ((d : ℝ) / s) ((d : ℝ) / 2 * (1 + δ) + δ) - ε)))

/-- **Theorem 4.6 (iv)** in the book's ranges, except the corner `s ≤ 1`, `d ≤ γ`. -/
theorem uniformLocalizationJ1_holds : UniformLocalizationJ1 := by
  intro d hd Λ s δ ε hΛ hs0 hs2 hδ hε hcorner
  have hΛ0 : 0 ≤ Λ := by linarith
  have hd0 : 0 < d := by omega
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hb2 : 0 < (d : ℝ) / 2 := by linarith
  have hBpos : 0 < (|Λ| + 1) / Real.log 2 ^ s⁻¹ :=
    div_pos (by positivity) (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _)
  set γ : ℝ := min ((d : ℝ) / s) ((d : ℝ) / 2 * (1 + δ) + δ) - ε with hγdef
  have hγ1 : γ < (d : ℝ) / s := by
    have := min_le_left ((d : ℝ) / s) ((d : ℝ) / 2 * (1 + δ) + δ); linarith
  have hγ2 : γ < (d : ℝ) / 2 * (1 + δ) + δ := by
    have := min_le_right ((d : ℝ) / s) ((d : ℝ) / 2 * (1 + δ) + δ); linarith
  by_cases hγ0 : γ ≤ 0
  · -- `γ ≤ 0`: the localization `0` works, `J₁` being bounded on the unit ball
    refine ⟨(|Λ| + 1) / Real.log 2 ^ s⁻¹, hBpos, fun _ _ _ _ _ => 0,
      fun P hP z r hr p q hp hq => ⟨measurable_const, ?_⟩⟩
    have : IsProbabilityMeasure P := hP.1
    refine (aeOsBound_abs_J1Heat_sub_zero hd0 hΛ0 hs0 z (by linarith) hp hq).mono_scale ?_
    exact le_mul_of_one_le_right hBpos.le (Real.one_le_rpow hr (by linarith))
  · rw [not_le] at hγ0
    have hγd : γ < d := by
      by_cases hs1 : s ≤ 1
      · by_contra hcon
        exact hcorner ⟨hs1, not_lt.mp hcon⟩
      · have : (d : ℝ) / s < d := div_lt_self hdpos (not_le.mp hs1)
        linarith
    -- the exponent `s'' ∈ (1, 2)` with `s ≤ s''` and `s'' γ < d`
    set m : ℝ := min ((d : ℝ) / γ) 2 with hm
    have hm1 : 1 < m := lt_min ((one_lt_div hγ0).2 hγd) one_lt_two
    have hm2 : m ≤ 2 := min_le_right _ _
    have hmd : m ≤ (d : ℝ) / γ := min_le_left _ _
    have hsd : s < (d : ℝ) / γ := by
      rw [lt_div_iff₀ hγ0]
      have := (lt_div_iff₀ hs0).1 hγ1
      linarith
    set s'' : ℝ := max s ((1 + m) / 2) with hs''
    have hs''1 : 1 < s'' := lt_of_lt_of_le (by linarith) (le_max_right s ((1 + m) / 2))
    have hs''2 : s'' < 2 := max_lt hs2 (by linarith)
    have hss'' : s ≤ s'' := le_max_left _ _
    have hs''γ : s'' * γ < d := by
      have : s'' < (d : ℝ) / γ := max_lt hsd (by linarith)
      exact (lt_div_iff₀ hγ0).1 this
    have hs''0 : 0 < s'' := by linarith
    -- the inputs: `Fluc(s'', d/2)` for every law, the linear estimate and the slope estimate
    have hG := uniformGaussianInputs_holds hd hΛ
    obtain ⟨CF, hCF, hF⟩ := exists_uniform_flucEstimateAt_half_dim hd
      (hG.uniformBaseFluctuation hd hΛ) (uniformImprovementOfAdditivity_holds hd hΛ)
      (uniformLocalizationEstimates_holds hd hΛ) hs''0 hs''2
    obtain ⟨α, hα0, hαβ, hαγ⟩ := exists_construction_exponent hb2 hδ hγ2
    obtain ⟨Cc, Cl, hCc, hCl, hlin⟩ :=
      exists_uniform_commutator_linear_of_fluctuations hd hΛ hs''0 hs''2 hb2 le_rfl hCF
    obtain ⟨σ, θ, C₀, hσ, hσ2, hθ, hθ2, hC₀, hslope⟩ :=
      uniformLinearSlopeEstimates_holds d hd Λ hΛ s'' ((d : ℝ) / 2) α δ γ Cl hs''1 hs''2 hα0
        hαβ le_rfl hδ hγ0 hαγ hs''γ hCl
    obtain ⟨C, hC, hloc⟩ := localizationEstimateOn_of_slopeOn hd hΛ
      (L := LinearLaw s'' ((d : ℝ) / 2) Cl) (fun P hP => hP.1) hs''1.le hδ hα0 hαγ hγ0 hs''γ
      hσ hθ hC₀ hslope
    obtain ⟨W, hWm⟩ := exists_localizedFamily_measurable d hΛ0 δ γ α hσ hθ hC₀
    have hK1 : 0 < (2 * Real.exp 1 - 1) ^ s⁻¹ * C := by
      have : 1 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) hC
    have hK2 : 0 < (|Λ| + 1) / Real.log 2 ^ s⁻¹ * 2 ^ γ :=
      mul_pos hBpos (Real.rpow_pos_of_pos two_pos _)
    refine ⟨max ((2 * Real.exp 1 - 1) ^ s⁻¹ * C) ((|Λ| + 1) / Real.log 2 ^ s⁻¹ * 2 ^ γ),
      lt_max_of_lt_left hK1, familyJ1 W, fun P hP z r hr p q hp hq => ⟨?_, ?_⟩⟩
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
      · obtain ⟨S, hS⟩ := hlin P hP
        obtain ⟨J, hJ⟩ := (hG.hasJointHeatVersion hd hΛ P hP).exists_isBoundedJointVersion hd0
        have h1 := hloc P ⟨hP, S, (hS J hJ (hF P hP J hJ)).2⟩ W z r hr2 p q hp hq
        have h2 := h1.mono_exponent hs0 hss''
        have he : (fun a => |J1Heat a z r p q - familyJ1 W a z r p q|) =
            fun a => |J1Heat a z r p q - localizedJ1 (W a z r hr2) r p q| := by
          funext a
          simp [familyJ1, hr2]
        rw [he]
        rw [← mul_assoc] at h2
        refine h2.mono_scale ?_
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le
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

end QSH
