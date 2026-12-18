import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma416

/-!
# Lemma 4.17, Step 1: (4.61)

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
* (4.60) is used in the proof of (4.62) in `Lemma417.lean`, in the pathwise form
  `sqrt_integral_sub_correctedField_le_l417`: above the minimal scale, (3.101) bounds `|ξ|` by
  `|(G_ξ)_{x,r}|` directly.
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

/-- **(4.61)** for `α < d/s` (Proposition 4.11 extension). -/
theorem lemma_4_17_corrector_average_ext (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ}
    (hs0 : 0 < s) (hs2 : s < 2) (hα0 : 0 < α) (hαs : α < (d : ℝ) / s) (hCF : 0 < CF) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ ξ : Vec d, euclideanNorm ξ ≤ 1 → ∀ (x : Vec d) (r : ℝ), Real.sqrt 2 ≤ r →
          OsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y • (S.corrector ξ).grad a y))
            s (C * r ^ (-α)) := by
  obtain ⟨C, hC, h416⟩ := lemma_4_16_ext hd hΛ hs0 hs2 hα0 hαs hCF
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

/-- **(4.61)**: under `Fluc(s, α)`, for every `|ξ| ≤ 1`, `x ∈ ℝ^d` and `r ≥ √2`, the corrector
gradient `∇φ_ξ` (`(S.corrector ξ).grad`) satisfies `|∫ Φ_{x,r} ∇φ_ξ| = O_s(C r^{-α})`. -/
theorem lemma_4_17_corrector_average (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ}
    (hs0 : 0 < s) (hs2 : s < 2) (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2) (hCF : 0 < CF) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ ξ : Vec d, euclideanNorm ξ ≤ 1 → ∀ (x : Vec d) (r : ℝ), Real.sqrt 2 ≤ r →
          OsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y • (S.corrector ξ).grad a y))
            s (C * r ^ (-α)) :=
  lemma_4_17_corrector_average_ext hd hΛ hs0 hs2 hα0 (lt_div_of_le_half_l411 (by omega) hs0 hs2 hα)
      hCF

end QSH

end
