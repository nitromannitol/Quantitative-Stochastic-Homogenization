import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma416

/-!
# Lemma 4.17, Step 1: (4.61) and (4.60)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, Step 1 of the proof of Lemma 4.17. Notation: `(∇w)_{x,r} = ∫ Φ_{x,r} ∇w` and
`‖·‖ = ‖·‖_{L²(Φ_{x,r})}`.

* `euclideanNorm_integral_heatKernel_smul_le_smoothed` (pathwise): for `0 < ρ < r`,
  `|∫ Φ_{x,r} g| ≤ ‖g ∗ Φ_ρ‖_{L²(Φ_{x,√(r²-ρ²)})}`, from the semigroup property
  (`integral_heatKernel_smul_semigroup`) and Jensen's inequality for the probability density
  `Φ_{x,√(r²-ρ²)}` (`euclideanSq_integral_heatKernel_le`).
* `lemma_4_17_corrector_average`, (4.61): for `|ξ| ≤ 1` and `r ≥ √2`,
  `|∫ Φ_{x,r} ∇φ_ξ| ≤ O_s(C r^{-α})` (`∫ Φ_{x,r} ∇φ_ξ = (∇φ_ξ)_{x,r} - ξ` with
  `∇φ_ξ = ξ + ∇φ_ξ`), from the pathwise bound with `ρ = r/√2` (so `√(r² - ρ²) = ρ`) and
  `lemma_4_16` at `(R, r) = (r, r/√2)`. The left side is measurable (an integral of the jointly
  measurable corrector gradient), so the bound is an `OsBound`.
* `lemma_4_17_energy_average`, (4.60) in pointwise homogeneous form: there are `K` and, for every
  `x` and `r ≥ 1`, a random variable `Z = O_s(C r^{-α})` with, almost surely, for every `w ∈ A₁`,
  `‖∇w‖ ≤ K |(∇w)_{x,r}| + Z ‖∇w‖`. With `𝒴 = 𝒴_{sd/2}` the minimal scale (Definition 4.5)
  and `r₀` the deterministic scale above which the error `C r^{-μ}` of (3.101)–(3.103) is at
  most `1/2`: on `{𝒴(x) < r}`, `r ≥ r₀`, (4.12) gives `∇w = G_ξ` a.e. for some `ξ`, (3.103)
  gives `‖∇w‖ ≤ (Λ + 2C)^{1/2} |ξ|` and (3.101) gives `|ξ| ≤ 2 |(∇w)_{x,r}|`; so
  `Z = 1{r ≤ 𝒴(x)} ≤ (𝒴(x)/r)^{d/2} = O_s(C r^{-d/2}) ≤ O_s(C r^{-α})` (as in (4.24), `α ≤ d/2`),
  and `Z = 1` for `r < r₀`. On the event `{𝒴(x) < r}`, (3.101) already bounds `|ξ|` by
  `|(∇w)_{x,r}|`, so the comparison with `∇φ_ξ` through (4.61), used by the book at this point,
  is not needed for this form.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-! ## Deterministic part -/

section Deterministic

/-- The Gaussian average `y ↦ ∫ Φ_{y,r} f` is measurable. -/
private theorem aestronglyMeasurable_smoothed_l417 (r : ℝ) {f : Vec d → Vec d}
    (hfm : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (fun y => ∫ z, heatKernel y r z • f z) volume := by
  have hF : AEStronglyMeasurable (fun w : Vec d × Vec d => heatKernel w.1 r w.2 • f w.2)
      (volume.prod volume) :=
    (continuous_heatKernel_uncurry r).aestronglyMeasurable.smul (hfm.comp_snd (μ := volume))
  exact hF.integral_prod_right'

/-- **(4.61), pathwise**: if the Gaussian energies of `g` at `x` are finite, then for `0 < ρ < r`,
`|∫ Φ_{x,r} g| ≤ ‖g ∗ Φ_ρ‖_{L²(Φ_{x,√(r²-ρ²)})}` (semigroup property and Jensen's inequality). -/
theorem euclideanNorm_integral_heatKernel_smul_le_smoothed {g : Vec d → Vec d} {x : Vec d}
    (hgm : AEStronglyMeasurable g volume)
    (hg : ∀ ρ : ℝ, 0 < ρ → Integrable fun z => heatKernel x ρ z * euclideanSq (g z))
    {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r) :
    euclideanNorm (∫ z, heatKernel x r z • g z) ≤
      Real.sqrt (∫ y, heatKernel x (Real.sqrt (r ^ 2 - ρ ^ 2)) y *
        euclideanNorm (∫ z, heatKernel y ρ z • g z) ^ 2) := by
  have hT : 0 < Real.sqrt (r ^ 2 - ρ ^ 2) := sqrt_sq_sub_sq_pos hρr hρ.le
  have hv2 := integrable_heatKernel_mul_euclideanSq_smoothed hgm hg hρ hT 0
  simp only [sub_zero] at hv2
  have hv := integrable_heatKernel_smul_of_euclideanSq x hT
    (aestronglyMeasurable_smoothed_l417 ρ hgm) hv2
  rw [integral_heatKernel_smul_semigroup hgm hg x hρ hρr]
  simp only [euclideanNorm_sq]
  exact Real.sqrt_le_sqrt (euclideanSq_integral_heatKernel_le x hT hv hv2)

end Deterministic

/-! ## (4.61) -/

/-- **(4.61)**: under `Fluc(s, α)`, for every `ξ ∈ B₁`, `x ∈ ℝ^d` and `r ≥ √2`, the corrector
gradient `∇φ_ξ` (`(S.corrector ξ).grad`) satisfies `|∫ Φ_{x,r} ∇φ_ξ| = O_s(C r^{-α})`. -/
theorem lemma_4_17_corrector_average (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ}
    (hs0 : 0 < s) (hs2 : s < 2) (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2) (hCF : 0 < CF) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ ξ : Vec d, euclideanNorm ξ ≤ 1 → ∀ (x : Vec d) (r : ℝ), Real.sqrt 2 ≤ r →
          OsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y • (S.corrector ξ).grad a y))
            s (C * r ^ (-α)) := by
  obtain ⟨C, hC, h416⟩ := lemma_4_16 hd hΛ hs0 hs2 hα0 hα hCF
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hsd0 : 0 < s * d / 2 := by positivity
  have hsd : s * d / 2 < d := by nlinarith
  obtain ⟨δ, μ, CY, -, -, hμ, -, hex⟩ := exists_isMinimalScale hd hΛ hsd0 hsd
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hs21 : 1 < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨C * Real.sqrt 2 ^ α, by positivity, ?_⟩
  intro P hP S J hJ hF ξ hξ x r hr
  have : IsProbabilityMeasure P := hP.1
  have hU : ∀ (e : Vec d) (φ ψ : Corrector P e), ∀ᵐ a ∂P, φ.grad a =ᵐ[volume] ψ.grad a :=
    fun _ φ ψ => Corrector.ae_grad_eq hd hΛ.le hP φ ψ
  obtain ⟨S', Y, hY⟩ := hex P hP
  have hr0 : 0 < r := hs2pos.trans_le hr
  have hρ1 : 1 ≤ r / Real.sqrt 2 := by
    rw [le_div_iff₀ hs2pos, one_mul]
    exact hr
  have hρ0 : 0 < r / Real.sqrt 2 := by linarith
  have hρr : r / Real.sqrt 2 < r := div_lt_self hr0 hs21
  have hT : Real.sqrt (r ^ 2 - (r / Real.sqrt 2) ^ 2) = r / Real.sqrt 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [show r ^ 2 - (r / Real.sqrt 2) ^ 2 = (r / Real.sqrt 2) ^ 2 by rw [div_pow, h2]; ring]
    exact Real.sqrt_sq hρ0.le
  have hscale : C * (r / Real.sqrt 2) ^ (-α) = C * Real.sqrt 2 ^ α * r ^ (-α) := by
    rw [Real.div_rpow hr0.le hs2pos.le, Real.rpow_neg hs2pos.le, div_inv_eq_mul]
    ring
  have h := h416 P hP S J hJ hF ξ hξ x r (r / Real.sqrt 2) hρ1 le_rfl
  rw [hT, hscale] at h
  have hgrad := (S.corrector ξ).measurable_grad
  have hm : Measurable fun a => euclideanNorm (∫ y, heatKernel x r y • (S.corrector ξ).grad a y) := by
    have hf : StronglyMeasurable (Function.uncurry fun (a : CoefficientField d Λ) (y : Vec d) =>
        heatKernel x r y • (S.corrector ξ).grad a y) :=
      ((((continuous_heatKernel_uncurry r).comp (continuous_const.prodMk continuous_id)).measurable.comp
        measurable_snd).smul hgrad).stronglyMeasurable
    have hcont : Continuous (euclideanNorm (d := d)) := by
      unfold euclideanNorm euclideanSq dot
      fun_prop
    exact hcont.measurable.comp (hf.integral_prod_right (ν := (volume : Measure (Vec d)))).measurable
  obtain ⟨-, hs, hθ, hint⟩ := h.of_le_ae hm.aemeasurable (by
    filter_upwards [ae_corrector_gaussianEnergy (by linarith) hP hU S S' hY hμ.le ξ x] with a hgood
    have hgm : AEStronglyMeasurable ((S.corrector ξ).grad a) volume :=
      (hgrad.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hle := euclideanNorm_integral_heatKernel_smul_le_smoothed hgm hgood.2.2 hρ0 hρr
    rw [hT] at hle
    exact hle)
  exact ⟨hm, hs, hθ, hint⟩

/-! ## (4.60) -/

/-- A constant `c` is `O_s(θ)` when `(θ⁻¹ c₊)^s ≤ log 2`. -/
private theorem osBound_const_l417 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s θ c : ℝ} (hs : 0 < s) (hθ : 0 < θ)
    (hc : (θ⁻¹ * max c 0) ^ s ≤ Real.log 2) : OsBound P (fun _ => c) s θ := by
  refine ⟨measurable_const, hs, hθ, ?_⟩
  rw [lintegral_const, measure_univ, mul_one]
  calc ENNReal.ofReal (Real.exp ((θ⁻¹ * max c 0) ^ s)) ≤ ENNReal.ofReal 2 :=
        ENNReal.ofReal_le_ofReal ((Real.exp_le_exp.mpr hc).trans (Real.exp_log two_pos).le)
    _ = 2 := by norm_num

/-- **(4.60)**, in pointwise homogeneous form: under `Fluc(s, α)` there are `C` and `K` such that,
for every `x ∈ ℝ^d` and `r ≥ 1`, there is a random variable `Z = O_s(C r^{-α})` with, almost surely,
`‖∇w‖_{L²(Φ_{x,r})} ≤ K |∫ Φ_{x,r} ∇w| + Z ‖∇w‖_{L²(Φ_{x,r})}` for every `w ∈ A₁`. -/
theorem lemma_4_17_energy_average (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ}
    (hs0 : 0 < s) (hs2 : s < 2) (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2) (hCF : 0 < CF) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (_S : HomogenizationData P) J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∃ Z : CoefficientField d Λ → ℝ,
          OsBound P Z s (C * r ^ (-α)) ∧
          ∀ᵐ a ∂P, ∀ w : HarmonicA1 a,
            Real.sqrt (∫ y, heatKernel x r y * euclideanNorm (w.grad y) ^ 2) ≤
              K * euclideanNorm (∫ y, heatKernel x r y • w.grad y) +
                Z a * Real.sqrt (∫ y, heatKernel x r y * euclideanNorm (w.grad y) ^ 2) := by
  -- `C_F > 0` enters only through the standing hypotheses
  have _ := hCF
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hsd0 : 0 < s * d / 2 := by positivity
  have hsd : s * d / 2 < d := by nlinarith
  obtain ⟨δ, μ, CY, -, -, hμ, hCY, hex⟩ := exists_isMinimalScale hd hΛ hsd0 hsd
  set r₀ := max 1 ((2 * CY) ^ μ⁻¹) with hr₀
  have hr₀1 : 1 ≤ r₀ := le_max_left _ _
  have hL : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  have hr₀α : 0 < r₀ ^ α := Real.rpow_pos_of_pos (by linarith) _
  have hΛ2 : 0 < Λ + 2 * CY := by linarith
  refine ⟨CY ^ ((d : ℝ) / 2) + r₀ ^ α / Real.log 2 ^ s⁻¹, 2 * Real.sqrt (Λ + 2 * CY),
    by positivity, by positivity, ?_⟩
  intro P hP _ _ _ _ x r hr
  have : IsProbabilityMeasure P := hP.1
  have hr0 : 0 < r := by linarith
  have hrα : 0 < r ^ (-α) := Real.rpow_pos_of_pos hr0 _
  have hK : 0 ≤ 2 * Real.sqrt (Λ + 2 * CY) := by positivity
  obtain ⟨S', Y, hY⟩ := hex P hP
  by_cases hrr : r < r₀
  · -- below the deterministic scale `r₀`: `Z = 1`
    refine ⟨fun _ => 1, osBound_const_l417 hs0 (by positivity) ?_, Eventually.of_forall fun a w => ?_⟩
    · have hkey : 1 ≤ r₀ ^ α * r ^ (-α) := by
        rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hr0 _)]
        exact Real.rpow_le_rpow hr0.le hrr.le hα0.le
      have hθ : (Real.log 2 ^ s⁻¹)⁻¹ ≤ (CY ^ ((d : ℝ) / 2) + r₀ ^ α / Real.log 2 ^ s⁻¹) * r ^ (-α) := by
        have h1 : (Real.log 2 ^ s⁻¹)⁻¹ ≤ r₀ ^ α / Real.log 2 ^ s⁻¹ * r ^ (-α) := by
          rw [div_mul_eq_mul_div, inv_eq_one_div]
          exact div_le_div_of_nonneg_right hkey hL.le
        have h2 : 0 ≤ CY ^ ((d : ℝ) / 2) * r ^ (-α) := by positivity
        nlinarith
      have hθ0 : 0 < (CY ^ ((d : ℝ) / 2) + r₀ ^ α / Real.log 2 ^ s⁻¹) * r ^ (-α) := by positivity
      rw [max_eq_left zero_le_one, mul_one]
      calc ((CY ^ ((d : ℝ) / 2) + r₀ ^ α / Real.log 2 ^ s⁻¹) * r ^ (-α))⁻¹ ^ s
          ≤ (Real.log 2 ^ s⁻¹) ^ s :=
            Real.rpow_le_rpow (inv_nonneg.mpr hθ0.le) ((inv_le_comm₀ hθ0 hL).mpr hθ) hs0.le
        _ = Real.log 2 := Real.rpow_inv_rpow (Real.log_pos one_lt_two).le hs0.ne'
    · rw [one_mul]
      exact le_add_of_nonneg_left (mul_nonneg hK (Real.sqrt_nonneg _))
  · -- above `r₀`: `Z = 1{r ≤ 𝒴(x)}`
    replace hrr := not_lt.mp hrr
    refine ⟨Set.indicator {a | r ≤ Y a x} (fun _ => (1 : ℝ)), ?_, ?_⟩
    · have h := (hY.osBound x).indicator_le_of (fun a => zero_le_one.trans (hY.one_le a x)) hr0
        (by positivity : (0 : ℝ) < d / 2)
      rw [show s * d / 2 / (d / 2) = s by field_simp] at h
      refine h.mono_scale ?_
      have hY0 : 0 < CY := (hY.osBound x).scale_pos
      rw [Real.div_rpow hY0.le hr0.le, div_eq_mul_inv, ← Real.rpow_neg hr0.le]
      have h1 : r ^ (-((d : ℝ) / 2)) ≤ r ^ (-α) :=
        Real.rpow_le_rpow_of_exponent_le hr (by linarith)
      have h2 : 0 ≤ CY ^ ((d : ℝ) / 2) := by positivity
      have h3 : 0 ≤ r₀ ^ α / Real.log 2 ^ s⁻¹ * r ^ (-α) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 h2]
    · have hA := S'.homogenizedMatrixBounds (by linarith : (0 : ℝ) ≤ Λ)
      -- the error of (3.101)–(3.103) at `r ≥ r₀` is at most `1/2`
      have hε : CY * r ^ (-μ) ≤ 1 / 2 := by
        have h1 : (2 * CY) ^ μ⁻¹ ≤ r := (le_max_right _ _).trans hrr
        have h2 : 2 * CY ≤ r ^ μ := by
          calc 2 * CY = ((2 * CY) ^ μ⁻¹) ^ μ := (Real.rpow_inv_rpow (by linarith) hμ.ne').symm
            _ ≤ r ^ μ := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1 hμ.le
        have h3 : 0 < r ^ μ := Real.rpow_pos_of_pos hr0 _
        rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv, div_le_iff₀ h3]
        linarith
      filter_upwards [ae_gradientsOfA1AreCorrected_of_liouville firstOrderLiouville hd hΛ hP S',
        hY.prop321 x] with a hA1 hb w
      by_cases hYr : r ≤ Y a x
      · rw [Set.indicator_of_mem (show a ∈ {a | r ≤ Y a x} from hYr), one_mul]
        exact le_add_of_nonneg_left (mul_nonneg hK (Real.sqrt_nonneg _))
      rw [Set.indicator_of_notMem (show a ∉ {a | r ≤ Y a x} from hYr), zero_mul, add_zero]
      replace hYr := not_le.mp hYr
      obtain ⟨ξ, hξ⟩ := hA1.1 w
      -- (3.103): `‖∇w‖² ≤ (Λ + 2C) |ξ|²`
      have hE : ∫ y, heatKernel x r y * euclideanNorm (w.grad y) ^ 2 =
          ∫ y, heatKernel x r y * euclideanSq (correctedField S' a ξ y) :=
        integral_congr_ae (hξ.mono fun y hy => by simp only [hy, euclideanNorm_sq])
      obtain ⟨-, hEb⟩ := integral_heatKernel_mul_euclideanSq_correctedField_le S' a x
        (hY.one_le a x) hCY.le hμ.le hA hb ξ hr0
      rw [max_eq_right hYr.le, div_self hr0.ne', one_pow, one_mul] at hEb
      -- (3.101): `|ξ| ≤ 2 |(∇w)_{x,r}|`
      have hav : ∫ y, heatKernel x r y • w.grad y = ∫ y, heatKernel x r y • correctedField S' a ξ y :=
        integral_congr_ae (hξ.mono fun y hy => by simp only [hy])
      obtain ⟨-, -, -, h101, -, -⟩ := hb r hYr.le ξ
      set m := ∫ y, heatKernel x r y • correctedField S' a ξ y with hm
      have hξm : euclideanNorm ξ ≤ 2 * euclideanNorm m := by
        have e : ξ = m - (m - ξ) := by abel
        have h1 : euclideanNorm ξ ≤ euclideanNorm m + euclideanNorm (m - ξ) := by
          calc euclideanNorm ξ = euclideanNorm (m - (m - ξ)) := by rw [← e]
            _ ≤ _ := euclideanNorm_sub_le _ _
        have h2 : CY * r ^ (-μ) * euclideanNorm ξ ≤ 1 / 2 * euclideanNorm ξ :=
          mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _)
        linarith
      rw [hE, hav]
      calc Real.sqrt (∫ y, heatKernel x r y * euclideanSq (correctedField S' a ξ y))
          ≤ Real.sqrt ((Λ + 2 * CY) * euclideanSq ξ) := Real.sqrt_le_sqrt hEb
        _ = Real.sqrt (Λ + 2 * CY) * euclideanNorm ξ := by
            rw [Real.sqrt_mul hΛ2.le]
            rfl
        _ ≤ Real.sqrt (Λ + 2 * CY) * (2 * euclideanNorm m) :=
            mul_le_mul_of_nonneg_left hξm (Real.sqrt_nonneg _)
        _ = 2 * Real.sqrt (Λ + 2 * CY) * euclideanNorm m := by ring

end QSH

end
