import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma416Steps
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415
import QuantitativeStochasticHomogenization.Ch04.Sec02.Theorem46Uniform
import QuantitativeStochasticHomogenization.Ch04.Sec02.UniformBootstrap
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorGradAeEq
import QuantitativeStochasticHomogenization.Ch05.Sec04.UniformGaussianInputsHolds
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevLinearEstimates
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestFiniteBallProof
import QuantitativeStochasticHomogenization.Ch04.Sec04.SlopeEstimatesFromLinear
import QuantitativeStochasticHomogenization.Ch04.Sec04.FiniteBallObservationAbsorption

/-!
# Lemma 4.16 from the conclusion of Lemma 4.15

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, the end of the proof of Lemma 4.16. For the corrector gradient
`g = ∇φ_ξ`, `|ξ| ≤ 1`, and `f = g ∗ Φ_r`, `f(y) = ∫ Φ_{y,r}(z) g(z) dz`:

* at every centre `x'`, `∫ Φ_{x',2r} |f|² ≤ 2 ‖f - ξ_{x'}(r)‖²_{L²(Φ_{x',2r})} + 2 |ξ_{x'}(r)|²`
  (`integral_heatKernel_mul_euclideanSq_smoothed_le_defect`), and both terms are
  `O_{s/2}(C r^{-2α})` by (4.58) and the bound on `|ξ_{x'}(r)|` (Lemma416Steps), with constants
  independent of `x'`: Lemma 4.15 holds at every centre, so no stationarity is used;
* with `T = √(R² - r²) ≥ r` and `T' = √(T² + 4r²) ≤ √5 T`, `Φ_{x,T} ≤ (T'/T)^d Φ_{x,T'}` and the
  semigroup `Φ_{x,T'} = ∫ Φ_{x,T}(x') Φ_{x',2r} dx'` give
  `∫ Φ_{x,T} |f|² ≤ 5^{d/2} ∫ Φ_{x,T}(x') (∫ Φ_{x',2r} |f|²) dx'`
  (`integral_heatKernel_mul_euclideanSq_smoothed_le_average`);
* Lemma A.4 (`osBound_integral_of_lt_one`, as `s/2 < 1`) for the jointly measurable family
  `(x', a) ↦ Φ_{x,T}(x') ∫ Φ_{x',2r} |f|²`, then the square root (`OsBound.rpow`).

This covers both cases `T ≤ 2r` and `T > 2r` of the book at once. The uniqueness of corrector
gradients needed by Lemma416Steps is `Corrector.ae_grad_eq`.

`lemma_4_16_of_smoothingDefect` is the statement of `lemma_4_16` with the conclusion of
`lemma_4_15` (at the same `s, α, C_F`) as an additional hypothesis.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

private theorem continuous_euclideanSq_l416b : Continuous (euclideanSq (d := d)) := by
  unfold euclideanSq dot
  fun_prop

/-! ## Joint measurability -/

section Measurability

variable {Ω : Type*} [MeasurableSpace Ω] {G : Ω → Vec d → Vec d}

private theorem measurable_smoothed_uncurry_l416b (hG : Measurable fun p : Ω × Vec d => G p.1 p.2)
    (r : ℝ) : Measurable fun q : Ω × Vec d => ∫ z, heatKernel q.2 r z • G q.1 z := by
  have h : StronglyMeasurable fun p : (Ω × Vec d) × Vec d => heatKernel p.1.2 r p.2 • G p.1.1 p.2 :=
    (((continuous_heatKernel_uncurry r).measurable.comp
      (measurable_fst.snd.prodMk measurable_snd)).smul
      (hG.comp (measurable_fst.fst.prodMk measurable_snd))).stronglyMeasurable
  exact h.integral_prod_right'.measurable

/-- The Gaussian energy `∫ Φ_{x',ρ} |G_ω ∗ Φ_r|²` is jointly measurable in the centre `x'` and the
randomness `ω`, for a jointly measurable family of fields. -/
theorem measurable_integral_heatKernel_mul_euclideanSq_smoothed
    (hG : Measurable fun p : Ω × Vec d => G p.1 p.2) (r ρ : ℝ) :
    Measurable fun q : Vec d × Ω =>
      ∫ y, heatKernel q.1 ρ y * euclideanSq (∫ z, heatKernel y r z • G q.2 z) := by
  have hF := measurable_smoothed_uncurry_l416b hG r
  have h : StronglyMeasurable fun p : (Vec d × Ω) × Vec d =>
      heatKernel p.1.1 ρ p.2 * euclideanSq (∫ z, heatKernel p.2 r z • G p.1.2 z) :=
    (((continuous_heatKernel_uncurry ρ).measurable.comp
      (measurable_fst.fst.prodMk measurable_snd)).mul
      (continuous_euclideanSq_l416b.measurable.comp
        (hF.comp (measurable_fst.snd.prodMk measurable_snd)))).stronglyMeasurable
  exact h.integral_prod_right'.measurable

/-- The Gaussian energy `∫ Φ_{x',ρ} |G_ω ∗ Φ_r|²` at a fixed centre is measurable in `ω`. -/
theorem measurable_integral_heatKernel_mul_euclideanSq_smoothed_apply
    (hG : Measurable fun p : Ω × Vec d => G p.1 p.2) (x' : Vec d) (r ρ : ℝ) :
    Measurable fun ω => ∫ y, heatKernel x' ρ y * euclideanSq (∫ z, heatKernel y r z • G ω z) := by
  have hF := measurable_smoothed_uncurry_l416b hG r
  have hΦ : Measurable fun y : Vec d => heatKernel x' ρ y :=
    ((continuous_heatKernel_uncurry ρ).comp (continuous_const.prodMk continuous_id)).measurable
  have h : StronglyMeasurable fun q : Ω × Vec d =>
      heatKernel x' ρ q.2 * euclideanSq (∫ z, heatKernel q.2 r z • G q.1 z) :=
    ((hΦ.comp measurable_snd).mul (continuous_euclideanSq_l416b.measurable.comp hF)).stronglyMeasurable
  exact h.integral_prod_right'.measurable

end Measurability

/-! ## Deterministic part -/

section Deterministic

variable {g : Vec d → Vec d}

/-- **The smoothed field at a centre `x'`**: if the Gaussian energies of `g` at `x'` are finite,
`∫ Φ_{x',2r} |g ∗ Φ_r|² ≤ 2 ‖g ∗ Φ_r - ξ_{x'}(r)‖²_{L²(Φ_{x',2r})} + 2 |ξ_{x'}(r)|²`. -/
theorem integral_heatKernel_mul_euclideanSq_smoothed_le_defect (hgm : AEStronglyMeasurable g volume)
    {x' : Vec d} (hg : ∀ ρ : ℝ, 0 < ρ → Integrable fun z => heatKernel x' ρ z * euclideanSq (g z))
    {r : ℝ} (hr : 0 < r) :
    ∫ y, heatKernel x' (2 * r) y * euclideanSq (∫ z, heatKernel y r z • g z) ≤
      2 * gaussianSmoothedDefect g x' r ^ 2 + 2 * euclideanNorm (gaussianSmoothedMean g x' r) ^ 2 := by
  set m := gaussianSmoothedMean g x' r with hm
  have h2r : 0 < 2 * r := by linarith
  have hI := integrable_heatKernel_mul_euclideanSq_smoothed hgm hg hr h2r m
  have hD : gaussianSmoothedDefect g x' r ^ 2 =
      ∫ y, heatKernel x' (2 * r) y * euclideanSq ((∫ z, heatKernel y r z • g z) - m) := by
    rw [gaussianSmoothedDefect, Real.sq_sqrt (integral_nonneg fun y =>
      mul_nonneg (heatKernel_nonneg _ _ _) (sq_nonneg _))]
    simp only [euclideanNorm_sq, hm]
  rw [hD, euclideanNorm_sq]
  have hR : Integrable fun y => 2 * (heatKernel x' (2 * r) y *
      euclideanSq ((∫ z, heatKernel y r z • g z) - m)) +
        heatKernel x' (2 * r) y * (2 * euclideanSq m) :=
    (hI.const_mul 2).add ((integrable_heatKernel x' h2r).mul_const _)
  calc ∫ y, heatKernel x' (2 * r) y * euclideanSq (∫ z, heatKernel y r z • g z)
      ≤ ∫ y, (2 * (heatKernel x' (2 * r) y *
          euclideanSq ((∫ z, heatKernel y r z • g z) - m)) +
          heatKernel x' (2 * r) y * (2 * euclideanSq m)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
          mul_nonneg (heatKernel_nonneg _ _ _) (euclideanSq_nonneg _)) hR
          (Eventually.of_forall fun y => ?_)
        have h0 := heatKernel_nonneg x' (2 * r) y
        have h1 := mul_le_mul_of_nonneg_left
          (euclideanSq_add_le_two ((∫ z, heatKernel y r z • g z) - m) m) h0
        rw [sub_add_cancel] at h1
        simp only
        linarith
    _ = 2 * (∫ y, heatKernel x' (2 * r) y * euclideanSq ((∫ z, heatKernel y r z • g z) - m)) +
          2 * euclideanSq m := by
        rw [integral_add (hI.const_mul 2) ((integrable_heatKernel x' h2r).mul_const _),
          integral_const_mul, integral_mul_const, integral_heatKernel x' h2r, one_mul]

/-- **From the masks `Φ_{x',2r}` to `Φ_{x,T}`**, `r ≤ T`: with `T' = √(T² + 4r²) ≤ √5 T`,
`Φ_{x,T} ≤ (T'/T)^d Φ_{x,T'}` and the semigroup `Φ_{x,T'} = ∫ Φ_{x,T}(x') Φ_{x',2r} dx'` give
`∫ Φ_{x,T} |g ∗ Φ_r|² ≤ √5^d ∫ Φ_{x,T}(x') (∫ Φ_{x',2r} |g ∗ Φ_r|²) dx'`. -/
theorem integral_heatKernel_mul_euclideanSq_smoothed_le_average
    (hgm : AEStronglyMeasurable g volume) {x : Vec d}
    (hg : ∀ ρ : ℝ, 0 < ρ → Integrable fun z => heatKernel x ρ z * euclideanSq (g z))
    {r T : ℝ} (hr : 0 < r) (hrT : r ≤ T) :
    ∫ y, heatKernel x T y * euclideanSq (∫ z, heatKernel y r z • g z) ≤
      Real.sqrt 5 ^ d * ∫ x', heatKernel x T x' *
        ∫ y, heatKernel x' (2 * r) y * euclideanSq (∫ z, heatKernel y r z • g z) := by
  have hT : 0 < T := hr.trans_le hrT
  set T' := Real.sqrt (T ^ 2 + (2 * r) ^ 2) with hT'def
  have hT'sq : T' ^ 2 = T ^ 2 + (2 * r) ^ 2 := Real.sq_sqrt (by positivity)
  have hT' : 0 < T' := Real.sqrt_pos.mpr (by positivity)
  have hTT' : T ≤ T' := by
    rw [hT'def]
    calc T = Real.sqrt (T ^ 2) := (Real.sqrt_sq hT.le).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
  have h2rT' : 2 * r < T' := by nlinarith
  have hI : Integrable fun y => heatKernel x T' y * euclideanSq (∫ z, heatKernel y r z • g z) := by
    simpa only [sub_zero] using integrable_heatKernel_mul_euclideanSq_smoothed hgm hg hr hT' 0
  have hsemi := (integral_heatKernel_mul_eq_integral_integral x (by linarith : 0 < 2 * r) h2rT'
    hI).2.2
  have hsT : Real.sqrt (T' ^ 2 - (2 * r) ^ 2) = T := by
    rw [hT'sq, add_sub_cancel_right, Real.sqrt_sq hT.le]
  rw [hsT] at hsemi
  have hratio : (T' / T) ^ d ≤ Real.sqrt 5 ^ d := by
    refine pow_le_pow_left₀ (div_nonneg hT'.le hT.le) ?_ d
    rw [div_le_iff₀ hT]
    have h5 : Real.sqrt 5 * T = Real.sqrt (5 * T ^ 2) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hT.le]
    rw [h5, hT'def]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hnn : 0 ≤ ∫ x', heatKernel x T x' *
      ∫ y, heatKernel x' (2 * r) y * euclideanSq (∫ z, heatKernel y r z • g z) :=
    integral_nonneg fun x' => mul_nonneg (heatKernel_nonneg _ _ _) (integral_nonneg fun y =>
      mul_nonneg (heatKernel_nonneg _ _ _) (euclideanSq_nonneg _))
  calc ∫ y, heatKernel x T y * euclideanSq (∫ z, heatKernel y r z • g z)
      ≤ ∫ y, (T' / T) ^ d * (heatKernel x T' y * euclideanSq (∫ z, heatKernel y r z • g z)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
          mul_nonneg (heatKernel_nonneg _ _ _) (euclideanSq_nonneg _)) (hI.const_mul _)
          (Eventually.of_forall fun y => ?_)
        have h := mul_le_mul_of_nonneg_right (heatKernel_le_mul x hT hTT' y)
          (euclideanSq_nonneg (∫ z, heatKernel y r z • g z))
        simp only
        linarith
    _ = (T' / T) ^ d * ∫ x', heatKernel x T x' *
          ∫ y, heatKernel x' (2 * r) y * euclideanSq (∫ z, heatKernel y r z • g z) := by
        rw [integral_const_mul, hsemi]
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio hnn

end Deterministic

/-! ## Lemma 4.16 -/

/-- **Lemma 4.16** for `α < d/s` (Proposition 4.11 extension), given the conclusion of Lemma 4.15.
-/
theorem lemma_4_16_of_smoothingDefect_ext (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 <
    s) (hs2 : s < 2)
    (hα0 : 0 < α) (hαs : α < (d : ℝ) / s) (hCF : 0 < CF)
    (h415 : ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (z : Vec d) (R r : ℝ), 1 ≤ r → r ≤ R / Real.sqrt 2 →
          AEOsBound P (fun a => smoothingDefect a z R r) (s / 2) (C * r ^ (-2 * α))) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ ξ : Vec d, euclideanNorm ξ ≤ 1 → ∀ (x : Vec d) (R r : ℝ), 1 ≤ r → r ≤ R / Real.sqrt 2 →
          AEOsBound P (fun a => Real.sqrt (∫ y, heatKernel x (Real.sqrt (R ^ 2 - r ^ 2)) y *
              euclideanNorm (∫ z, heatKernel y r z • (S.corrector ξ).grad a z) ^ 2))
            s (C * r ^ (-α)) := by
  -- `C_F > 0` enters through `h415` only
  have _ := hCF
  obtain ⟨C₁₅, hC₁₅, h415⟩ := h415
  obtain ⟨C₀, hC₀, h458⟩ := osBound_gaussianSmoothedDefect_corrector_ext hd hΛ hs0 hs2 hαs hC₁₅
  obtain ⟨C₁, hC₁, hmean⟩ := osBound_gaussianSmoothedMean_corrector_ext hd hΛ hs0 hs2 hα0 hαs hC₁₅
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hsd0 : 0 < s * d / 2 := by positivity
  have hsd : s * d / 2 < d := by nlinarith
  obtain ⟨δ, μ, CY, -, -, hμ, -, hex⟩ := exists_isMinimalScale hd hΛ hsd0 hsd
  have hs1 : s / 2 < 1 := by linarith
  have hA : 0 < (1 + (1 - s / 2) / (s / 2 * Real.log 2)) ^ (s / 2)⁻¹ := by
    have : 0 < (1 - s / 2) / (s / 2 * Real.log 2) :=
      div_pos (by linarith) (mul_pos (by linarith) (Real.log_pos one_lt_two))
    exact Real.rpow_pos_of_pos (by linarith) _
  have hK₁ : 0 < 2 * (2 : ℝ) ^ (s / 2)⁻¹ * (2 * C₀ ^ 2 + 2 * C₁ ^ 2) := by positivity
  refine ⟨Real.sqrt (Real.sqrt 5 ^ d * ((1 + (1 - s / 2) / (s / 2 * Real.log 2)) ^ (s / 2)⁻¹ *
    (2 * (2 : ℝ) ^ (s / 2)⁻¹ * (2 * C₀ ^ 2 + 2 * C₁ ^ 2)))), Real.sqrt_pos.mpr (by positivity), ?_⟩
  intro P hP S J hJ hF ξ hξ x R r hr hrR
  have : IsProbabilityMeasure P := hP.1
  have hU : ∀ (e : Vec d) (φ ψ : Corrector P e), ∀ᵐ a ∂P, φ.grad a =ᵐ[volume] ψ.grad a :=
    fun _ φ ψ => Corrector.ae_grad_eq hd hΛ.le hP φ ψ
  have h25 : Real.sqrt 2 ≤ Real.sqrt 5 := Real.sqrt_le_sqrt (by norm_num)
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have h415' : ∀ (z : Vec d) (ρ : ℝ), 1 ≤ ρ →
      AEOsBound P (fun a => smoothingDefect a z (Real.sqrt 5 * ρ) ρ) (s / 2)
        (C₁₅ * ρ ^ (-2 * α)) := by
    intro z ρ hρ
    refine h415 P hP J hJ hF z _ ρ hρ ?_
    rw [le_div_iff₀ hs2pos]
    nlinarith
  have hr0 : 0 < r := by linarith
  obtain ⟨S', Y, hY⟩ := hex P hP
  -- `T = √(R² - r²) ≥ r`
  set T := Real.sqrt (R ^ 2 - r ^ 2) with hTdef
  have hrT : r ≤ T := by
    rw [le_div_iff₀ hs2pos] at hrR
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hR2 : 2 * r ^ 2 ≤ R ^ 2 := by
      have h0 : 0 ≤ r * Real.sqrt 2 := by positivity
      nlinarith [mul_self_le_mul_self h0 hrR]
    calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr0.le).symm
      _ ≤ T := Real.sqrt_le_sqrt (by linarith)
  have hT : 0 < T := hr0.trans_le hrT
  -- the energies `E(x') = ∫ Φ_{x',2r} |∇φ_ξ ∗ Φ_r|²`
  have hgrad := (S.corrector ξ).measurable_grad
  have hEm := measurable_integral_heatKernel_mul_euclideanSq_smoothed hgrad r (2 * r)
  have hE0 : ∀ (x' : Vec d) (a : CoefficientField d Λ), 0 ≤ ∫ y, heatKernel x' (2 * r) y *
      euclideanSq (∫ z, heatKernel y r z • (S.corrector ξ).grad a z) := fun _ _ =>
    integral_nonneg fun y => mul_nonneg (heatKernel_nonneg _ _ _) (euclideanSq_nonneg _)
  have hsq : ∀ C : ℝ, 0 ≤ C → (C * r ^ (-α)) ^ (2 : ℝ) = C ^ 2 * r ^ (-2 * α) := by
    intro C hC
    rw [Real.mul_rpow hC (Real.rpow_nonneg hr0.le _), ← Real.rpow_mul hr0.le, Real.rpow_two]
    congr 2
    ring
  have hEos : ∀ x' : Vec d, OsBound P (fun a => ∫ y, heatKernel x' (2 * r) y *
      euclideanSq (∫ z, heatKernel y r z • (S.corrector ξ).grad a z)) (s / 2)
        (2 * (2 : ℝ) ^ (s / 2)⁻¹ * (2 * C₀ ^ 2 + 2 * C₁ ^ 2) * r ^ (-2 * α)) := by
    intro x'
    have hD := h458 P hP hU S ξ hξ x' r hr (h415' x' r hr)
    have hM := hmean P hP hU S ξ hξ x' r hr (fun ρ hρ => h415' x' ρ hρ)
    have hD2 := (hD.rpow (fun a => Real.sqrt_nonneg _) two_pos).const_mul two_pos
    have hM2 := (hM.rpow (fun a => Real.sqrt_nonneg _) two_pos).const_mul two_pos
    have hsum := osBound_add_le_sum hD2 hM2
    rw [hsq C₀ hC₀.le, hsq C₁ hC₁.le] at hsum
    have hscale : 2 * (2 : ℝ) ^ (s / 2)⁻¹ * (2 * (C₀ ^ 2 * r ^ (-2 * α)) +
        2 * (C₁ ^ 2 * r ^ (-2 * α))) =
        2 * (2 : ℝ) ^ (s / 2)⁻¹ * (2 * C₀ ^ 2 + 2 * C₁ ^ 2) * r ^ (-2 * α) := by ring
    rw [hscale] at hsum
    have hEx : Measurable fun a : CoefficientField d Λ => ∫ y, heatKernel x' (2 * r) y *
        euclideanSq (∫ z, heatKernel y r z • (S.corrector ξ).grad a z) :=
      measurable_integral_heatKernel_mul_euclideanSq_smoothed_apply hgrad x' r (2 * r)
    refine hsum.of_le_ae hEx ?_
    filter_upwards [ae_corrector_gaussianEnergy (by linarith) hP hU S S' hY hμ.le ξ x'] with a hgood
    have hgm : AEStronglyMeasurable ((S.corrector ξ).grad a) volume :=
      (hgrad.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have h := integral_heatKernel_mul_euclideanSq_smoothed_le_defect hgm hgood.2.2 hr0
    simp only [Real.rpow_two]
    exact h
  -- Lemma A.4 for the probability measure `Φ_{x,T}(x') dx'`
  have hΦm : Measurable fun x' : Vec d => heatKernel x T x' :=
    ((continuous_heatKernel_uncurry T).comp (continuous_const.prodMk continuous_id)).measurable
  have hθint : ∫ x', heatKernel x T x' * (2 * (2 : ℝ) ^ (s / 2)⁻¹ * (2 * C₀ ^ 2 + 2 * C₁ ^ 2) *
      r ^ (-2 * α)) = 2 * (2 : ℝ) ^ (s / 2)⁻¹ * (2 * C₀ ^ 2 + 2 * C₁ ^ 2) * r ^ (-2 * α) := by
    rw [integral_mul_const, integral_heatKernel x hT, one_mul]
  obtain ⟨-, hA4⟩ := osBound_integral_of_lt_one (P := P) (μ := (volume : Measure (Vec d)))
    (X := fun x' a => heatKernel x T x' * ∫ y, heatKernel x' (2 * r) y *
      euclideanSq (∫ z, heatKernel y r z • (S.corrector ξ).grad a z))
    (θ := fun x' => heatKernel x T x' * (2 * (2 : ℝ) ^ (s / 2)⁻¹ * (2 * C₀ ^ 2 + 2 * C₁ ^ 2) *
      r ^ (-2 * α))) hs1
    ((hΦm.comp measurable_fst).mul hEm)
    (fun x' a => mul_nonneg (heatKernel_nonneg _ _ _) (hE0 x' a))
    (hΦm.mul_const _) ((integrable_heatKernel x hT).mul_const _)
    (by rw [hθint]; positivity)
    (fun x' => (hEos x').const_mul (heatKernel_pos x hT x'))
  rw [hθint] at hA4
  -- the square energy at `Φ_{x,T}`
  have hGm : Measurable fun a => ∫ y, heatKernel x T y *
      euclideanSq (∫ z, heatKernel y r z • (S.corrector ξ).grad a z) :=
    measurable_integral_heatKernel_mul_euclideanSq_smoothed_apply hgrad x r T
  have hG := (hA4.const_mul (pow_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)) d)).of_le_ae
    hGm (by
      filter_upwards [ae_corrector_gaussianEnergy (by linarith) hP hU S S' hY hμ.le ξ x]
        with a hgood
      have hgm : AEStronglyMeasurable ((S.corrector ξ).grad a) volume :=
        (hgrad.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      exact integral_heatKernel_mul_euclideanSq_smoothed_le_average hgm hgood.2.2 hr0 hrT)
  have hG0 : ∀ a : CoefficientField d Λ, 0 ≤ ∫ y, heatKernel x T y *
      euclideanSq (∫ z, heatKernel y r z • (S.corrector ξ).grad a z) := fun _ =>
    integral_nonneg fun y => mul_nonneg (heatKernel_nonneg _ _ _) (euclideanSq_nonneg _)
  -- the square root
  have hroot := hG.rpow hG0 (by norm_num : (0 : ℝ) < 1 / 2)
  have e1 : s / 2 / (1 / 2) = s := by ring
  have e2 : (Real.sqrt 5 ^ d * ((1 + (1 - s / 2) / (s / 2 * Real.log 2)) ^ (s / 2)⁻¹ *
      (2 * (2 : ℝ) ^ (s / 2)⁻¹ * (2 * C₀ ^ 2 + 2 * C₁ ^ 2) * r ^ (-2 * α)))) ^ (1 / 2 : ℝ) =
      Real.sqrt (Real.sqrt 5 ^ d * ((1 + (1 - s / 2) / (s / 2 * Real.log 2)) ^ (s / 2)⁻¹ *
        (2 * (2 : ℝ) ^ (s / 2)⁻¹ * (2 * C₀ ^ 2 + 2 * C₁ ^ 2)))) * r ^ (-α) := by
    rw [show Real.sqrt 5 ^ d * ((1 + (1 - s / 2) / (s / 2 * Real.log 2)) ^ (s / 2)⁻¹ *
      (2 * (2 : ℝ) ^ (s / 2)⁻¹ * (2 * C₀ ^ 2 + 2 * C₁ ^ 2) * r ^ (-2 * α))) =
      (Real.sqrt 5 ^ d * ((1 + (1 - s / 2) / (s / 2 * Real.log 2)) ^ (s / 2)⁻¹ *
        (2 * (2 : ℝ) ^ (s / 2)⁻¹ * (2 * C₀ ^ 2 + 2 * C₁ ^ 2)))) * r ^ (-2 * α) by ring,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hr0.le _), ← Real.rpow_mul hr0.le,
      ← Real.sqrt_eq_rpow]
    congr 2
    ring
  rw [e1, e2] at hroot
  refine hroot.aeOsBound_of_ae_eq (Eventually.of_forall fun a => ?_)
  simp only [euclideanNorm_sq, Real.sqrt_eq_rpow, hTdef]

-- The statement of `lemma_4_16` with the conclusion of
-- `lemma_4_15` at the same `s, α, C_F` as the additional hypothesis `h415`.
/-- **Lemma 4.16**: under `Fluc(s, α)`, for every `ξ ∈ B₁`, `x ∈ ℝ^d`, `R ≥ √2` and `r ∈ [1, R/√2]`, the corrector
gradient `∇φ_ξ` (zero mean; `(S.corrector ξ).grad`) satisfies
`‖∇φ_ξ ∗ Φ_r‖_{L²(Φ_{x, √(R²−r²)})} = O_s(C r^{-α})`. (`R ≥ √2` follows from `1 ≤ r ≤ R/√2`.) -/
theorem lemma_4_16_of_smoothingDefect (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2) (hCF : 0 < CF)
    (h415 : ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (z : Vec d) (R r : ℝ), 1 ≤ r → r ≤ R / Real.sqrt 2 →
          AEOsBound P (fun a => smoothingDefect a z R r) (s / 2) (C * r ^ (-2 * α))) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ ξ : Vec d, euclideanNorm ξ ≤ 1 → ∀ (x : Vec d) (R r : ℝ), 1 ≤ r → r ≤ R / Real.sqrt 2 →
          AEOsBound P (fun a => Real.sqrt (∫ y, heatKernel x (Real.sqrt (R ^ 2 - r ^ 2)) y *
              euclideanNorm (∫ z, heatKernel y r z • (S.corrector ξ).grad a z) ^ 2))
            s (C * r ^ (-α)) :=
  lemma_4_16_of_smoothingDefect_ext hd hΛ hs0 hs2 hα0 (lt_div_of_le_half_l411 (by omega) hs0 hs2 hα)
      hCF h415

/-- **Lemma 4.16**: under `Fluc(s, α)`, for every `ξ ∈ B₁`, `x ∈ ℝ^d`, `R ≥ √2` and `r ∈ [1, R/√2]`, the corrector
gradient `∇φ_ξ` (zero mean; `(S.corrector ξ).grad`) satisfies
`‖∇φ_ξ ∗ Φ_r‖_{L²(Φ_{x, √(R²−r²)})} = O_s(C r^{-α})`. (`R ≥ √2` follows from `1 ≤ r ≤ R/√2`.) -/
theorem lemma_4_16 (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    (hα0 : 0 < α) (hα : α ≤ (d : ℝ) / 2) (hCF : 0 < CF) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ ξ : Vec d, euclideanNorm ξ ≤ 1 → ∀ (x : Vec d) (R r : ℝ), 1 ≤ r → r ≤ R / Real.sqrt 2 →
          AEOsBound P (fun a => Real.sqrt (∫ y, heatKernel x (Real.sqrt (R ^ 2 - r ^ 2)) y *
              euclideanNorm (∫ z, heatKernel y r z • (S.corrector ξ).grad a z) ^ 2))
            s (C * r ^ (-α)) :=
  lemma_4_16_of_smoothingDefect hd hΛ hs0 hs2 hα0 hα hCF (lemma_4_15 hd hΛ hs0 hs2 hα0 hα hCF)

/-- **Lemma 4.16** for `α < d/s` (Proposition 4.11 extension). -/
theorem lemma_4_16_ext (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    (hα0 : 0 < α) (hαs : α < (d : ℝ) / s) (hCF : 0 < CF) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ ξ : Vec d, euclideanNorm ξ ≤ 1 → ∀ (x : Vec d) (R r : ℝ), 1 ≤ r → r ≤ R / Real.sqrt 2 →
          AEOsBound P (fun a => Real.sqrt (∫ y, heatKernel x (Real.sqrt (R ^ 2 - r ^ 2)) y *
              euclideanNorm (∫ z, heatKernel y r z • (S.corrector ξ).grad a z) ^ 2))
            s (C * r ^ (-α)) :=
  lemma_4_16_of_smoothingDefect_ext hd hΛ hs0 hs2 hα0 hαs hCF
    (lemma_4_15_ext hd hΛ hs0 hs2 hα0 hαs hCF)

end QSH

end
