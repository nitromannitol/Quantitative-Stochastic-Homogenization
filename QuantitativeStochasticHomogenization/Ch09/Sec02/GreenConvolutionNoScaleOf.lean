import QuantitativeStochasticHomogenization.Ch09.Sec02.GreenConvolutionNoScaleAverage
import QuantitativeStochasticHomogenization.Ch09.Sec02.GreenConvolutionNoScaleStatement
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820GreenInputs

/-!
# (8.60) without the scale, with `(t ∧ s)^{1/2}`: the proofs of b26 (FILL c95f)

Armstrong–Kuusi–Mourrat, proof of Lemma 8.19 (AKM.txt 20338-20603), used in Lemma 9.19, Step 1
(AKM.txt 23792-23794) for the weight times `t′ < X_σ(y)²`. Filled gap (c95f; checked by lc-chk2,
coord-check-c95f): the printed proof of Lemma 8.19 with Steps 1-2 unchanged ((8.61)-(8.62),
`heatKernel_layerCake`; (8.63), `heatKernel_div_le_of_mem_ball_left/right`), and in Steps 3-4 the
bound (8.52), which needs the scale, replaced by Lemma 8.2 (time slices) and (E.8) at radius
`ρ ≤ √t` (as in (8.67), Remark 8.18, (9.9)); in Step 4, for `s < t`, the balls `B_{√t/4}(z)` replaced
by `B_{√s/4}(z)`. The factor `t^{1/2}` of (8.60) becomes `(t ∧ s)^{1/2}`; for `s ≥ t` it is (8.60).

* `noScale_near_green`, `noScale_near_grad`: Step 3, the balls `B_{r√s}(y)` of `Γ_p` (the `P` term
  "using directly the Nash–Aronson bound", AKM 20461-20462; the gradient term by (8.64)-(8.65)
  with `average_near_grad_noScale`).
* `noScale_far_grad`: Step 4, the balls `B_{r√t}(x)`, the gradient term ((8.66)-(8.67) with
  `average_far_grad_noScale`); the `P` term is `lemma819_far_green` (main, as printed).
* `lemma_8_19_noScale_core`: the four combined by the minimum in `Γ_p`, with only the weak
  gradients of the time slices of `P` (the first two clauses of `IsParabolicGreenRegular`).
* `lemma_8_19_noScale_of : lemma_8_19_noScale_statement`.
* `greenConvolution_8_19_noScale_of`: the Section 9.2 form, from the core with Proposition E.1
  ((E.7), (E.8) for every Green function by uniqueness, `greenBounds_of_propositionE1`,
  `greenGradientEnergyBound_of_propositionE1`, with `α₁ = ½(β + Λ⁻¹)`) and the slice gradients of
  `IsGreenFamily`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Measurability and the split of the integrand -/

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d}

theorem aemeasurable_green_ns (hd : 0 < d)
    (hRy : ∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y))
    (x : Vec d) {t : ℝ} (ht : 0 < t) : AEMeasurable (fun z => P t x z) volume := by
  have h := ((hRy t x ht) ⟨0, hd⟩).1.aestronglyMeasurable
  rw [Measure.restrict_univ] at h
  exact h.aemeasurable

theorem aemeasurable_greenDyP_ns
    (hRy : ∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y))
    (x : Vec d) {t : ℝ} (ht : 0 < t) :
    AEMeasurable (fun w => euclideanNorm (DyP t x w)) volume := by
  refine continuous_euclideanNorm_ns.measurable.comp_aemeasurable
    (aemeasurable_pi_iff.2 fun i => ?_)
  have h := ((hRy t x ht) i).2.1.aestronglyMeasurable
  rw [Measure.restrict_univ] at h
  exact h.aemeasurable

end Green

/-- `ofReal(Φ |g| F) = ofReal Φ (‖g‖ₑ ofReal F)` for `Φ ≥ 0`. -/
theorem ofReal_heatKernel_mul_eq_ns {Φ F : ℝ} (hΦ : 0 ≤ Φ) (gz : ℝ) :
    ENNReal.ofReal (Φ * |gz| * F) = ENNReal.ofReal Φ * (‖gz‖ₑ * ENNReal.ofReal F) := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul hΦ,
    mul_assoc]

/-- The Gaussian of the closing step with the roles of the centres exchanged. -/
theorem gauss_comm_ns (α s t : ℝ) (x y : Vec d) :
    (s + t) ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (y - x)) / (4 * (s + t))) =
      (t + s) ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) := by
  rw [add_comm s t, euclideanSq_sub_comm_far y x]

/-- The exponent `q = p/(p - 1)` of the print for `p = p.toReal ∈ [2, ∞)`. -/
theorem holderConjugate_ns {p : ℝ} (hp : 2 ≤ p) :
    p.HolderConjugate (p / (p - 1)) ∧ 0 < p / (p - 1) ∧ p / (p - 1) ≤ 2 := by
  have hp1 : 1 < p := by linarith
  refine ⟨(Real.holderConjugate_iff_eq_conjExponent hp1).2 rfl, div_pos (by linarith)
    (by linarith), ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith

theorem toReal_ge_two_ns {p : ℝ≥0∞} (hp : 2 ≤ p) (hpt : p ≠ ∞) : 2 ≤ p.toReal := by
  have := ENNReal.toReal_mono hpt hp
  simpa using this

theorem greenTailLpNorm_of_ne_top_ns {p : ℝ≥0∞} (hpt : p ≠ ∞) (κ ρ : ℝ) (c : Vec d)
    (g : Vec d → ℝ) :
    greenTailLpNorm p κ ρ c g =
      (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
          Real.exp (-(p.toReal * κ * r ^ 2) / 8)) *
        normalizedLqNorm (ball c (r * ρ)) p.toReal (fun z => ‖g z‖ₑ) ^ p.toReal) ^
        (1 / p.toReal) := by
  unfold greenTailLpNorm
  simp only [hpt, ↓reduceIte]

theorem greenTailLpNorm_top_ns (κ ρ : ℝ) (c : Vec d) (g : Vec d → ℝ) :
    greenTailLpNorm ∞ κ ρ c g =
      ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-(κ * r ^ 2) / 8)) *
        eLpNorm g ∞ (volume.restrict (ball c (r * ρ))) := by
  unfold greenTailLpNorm
  simp only [↓reduceIte]

theorem prefactor_top_ns (u v : ℝ) :
    ENNReal.ofReal ((u / v) ^ ((d : ℝ) / (2 * (∞ : ℝ≥0∞).toReal))) = 1 := by
  simp

/-! ## Step 3: the balls `B_{r√s}(y)` -/

section Near

/-- **The `P` term, Step 3** ("the term involving `P(t, x, ·)` has the same estimate using directly
the Nash–Aronson bound", AKM 20461-20462): no scale is used. For `p ∈ [2, ∞]`,
`∫ Φ(s/β, y - z) |g(z)| |P(t, x, z)| dz ≤ C ((t+s)/t)^{d/(2p)} (t + s)^{-d/2}
  e^{-α|x-y|²/(4(t+s))} greenTailLpNorm p (β - α) √s y g`, by
`|P(t, x, w)| ≤ K (4π/α)^{d/2} Φ(t/α, x - w)` and the end of Step 3. -/
theorem noScale_near_green (hd : 1 ≤ d) {α β α₁ K : ℝ} {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hα : 0 < α)
    (hαβ : α < β) (hαα₁ : α ≤ α₁) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ → Vec d → Vec d → ℝ, NashAronsonUpperBound P α₁ K →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → 0 < s → AEMeasurable (fun z => P t x z) volume →
      ∀ g : Vec d → ℝ, Measurable g →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| * |P t x z|) ≤
        ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
          (ENNReal.ofReal (((t + s) / t) ^ ((d : ℝ) / (2 * p.toReal))) *
            greenTailLpNorm p (β - α) (Real.sqrt s) y g) := by
  have hβ : 0 < β := hα.trans hαβ
  set cP : ℝ := K * (4 * Real.pi / α) ^ ((d : ℝ) / 2) with hcP
  have hcP0 : 0 < cP := by positivity
  have hpt : ∀ (P : ℝ → Vec d → Vec d → ℝ), NashAronsonUpperBound P α₁ K → ∀ x w t, 0 < t →
      |P t x w| ≤ cP * euclideanHeatKernel (t / α) (x - w) := fun P hNA x w t ht =>
    abs_le_heatKernel_of_nashAronson_far hNA hK.le hα hαα₁ ht x w
  have hconv : ∀ (P : ℝ → Vec d → Vec d → ℝ) (x y : Vec d) (t s : ℝ) (g : Vec d → ℝ), 0 < s →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| * |P t x z|) =
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z)) *
          (‖g z‖ₑ * ENNReal.ofReal |P t x z|) := fun P x y t s g hs =>
    lintegral_congr fun z => ofReal_heatKernel_mul_eq_ns
      (euclideanHeatKernel_nonneg (div_pos hs hβ).le _) (g z)
  by_cases hpt' : p = ∞
  · subst hpt'
    obtain ⟨CG, hCG, hG⟩ := lintegral_heatKernel_mul_le_noScale_top hd hα hαβ
    refine ⟨CG * cP, by positivity, fun P hNA x y t s ht hs hPm g hg => ?_⟩
    rw [prefactor_top_ns, one_mul, greenTailLpNorm_top_ns, hconv P x y t s g hs]
    have h := hG s t hs ht y x g hg (fun z => ENNReal.ofReal |P t x z|)
      (continuous_abs.measurable.comp_aemeasurable hPm).ennreal_ofReal cP hcP0.le
      (fun r _ => by
        rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul' le_rfl (lintegral_mono fun w => ?_)
        rw [← ENNReal.ofReal_mul hcP0.le, euclideanHeatKernel_sub_comm_far _ w x]
        exact ENNReal.ofReal_le_ofReal (hpt P hNA x w t ht))
    rw [gauss_comm_ns] at h
    refine h.trans (le_of_eq ?_)
    congr 2
    ring
  · have hp := toReal_ge_two_ns hp2 hpt'
    obtain ⟨hpq, hq, -⟩ := holderConjugate_ns hp
    set q := p.toReal / (p.toReal - 1) with hqdef
    obtain ⟨CG, hCG, hG⟩ := lintegral_heatKernel_mul_le_noScale_finite hd hα hαβ hpq
    set M : ℝ := cP ^ q * q ^ (-(d : ℝ) / 2) * (4 * Real.pi / α) ^ (-((q - 1) * d) / 2) with hM
    have hM0 : 0 ≤ M := by positivity
    refine ⟨CG * M ^ (1 / q), by positivity, fun P hNA x y t s ht hs hPm g hg => ?_⟩
    rw [greenTailLpNorm_of_ne_top_ns hpt', hconv P x y t s g hs]
    have h := hG s t hs ht y x g hg (fun z => ENNReal.ofReal |P t x z|)
      (continuous_abs.measurable.comp_aemeasurable hPm).ennreal_ofReal M hM0
      (fun r _ => by
        rw [mul_left_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine mul_le_mul' le_rfl (lintegral_mono fun w => ?_)
        calc ENNReal.ofReal |P t x w| ^ q
            ≤ ENNReal.ofReal (cP * euclideanHeatKernel (t / α) (x - w)) ^ q :=
              ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hpt P hNA x w t ht)) hq.le
          _ = _ := by
              rw [ofReal_mul_heatKernel_rpow_ns hcP0.le ht hα hq x w, ← hM])
    rw [gauss_comm_ns, add_comm s t] at h
    refine h.trans (le_of_eq ?_)
    congr 2
    ring

/-- **The gradient term, Step 3, without the scale** (Filled gap (c95f)): for `p ∈ [2, ∞]`,
`∫ Φ(s/β, y - z) |g(z)| (t ∧ s)^{1/2} |∇_y P(t, x, z)| dz ≤ C ((t+s)/t)^{d/(2p)} (t + s)^{-d/2}
  e^{-α|x-y|²/(4(t+s))} greenTailLpNorm p (β - α) √s y g`: (8.64) and the end of Step 3 with
(8.65) in the form `average_near_grad_noScale` (Lemma 8.2 and (E.8) in place of (8.52)). -/
theorem noScale_near_grad {Λ α β α₁ K : ℝ} {p : ℝ≥0∞} (hd : 2 ≤ d) (hp2 : 2 ≤ p) (hα : 0 < α)
    (hαβ : α < β) (hαα₁ : α < α₁) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      GreenGradientEnergyBound DxP DyP α₁ K →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → 0 < s → ∀ g : Vec d → ℝ, Measurable g →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (Real.sqrt (min t s) * euclideanNorm (DyP t x z))) ≤
        ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
          (ENNReal.ofReal (((t + s) / t) ^ ((d : ℝ) / (2 * p.toReal))) *
            greenTailLpNorm p (β - α) (Real.sqrt s) y g) := by
  have hβ : 0 < β := hα.trans hαβ
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C₀, hC₀, hN⟩ := average_near_grad_noScale (d := d) (Λ := Λ) hd hα hαα₁ hK
  have hconv : ∀ (DyP : ℝ → Vec d → Vec d → Vec d) (x y : Vec d) (t s : ℝ) (g : Vec d → ℝ),
      0 < s →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (Real.sqrt (min t s) * euclideanNorm (DyP t x z))) =
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z)) *
          (‖g z‖ₑ * ENNReal.ofReal (Real.sqrt (min t s) * euclideanNorm (DyP t x z))) :=
    fun DyP x y t s g hs => lintegral_congr fun z => ofReal_heatKernel_mul_eq_ns
      (euclideanHeatKernel_nonneg (div_pos hs hβ).le _) (g z)
  have hR : ∀ s r : ℝ, 1 < r → Real.sqrt s ≤ r * Real.sqrt s := fun s r hr => by
    have := Real.sqrt_nonneg s
    nlinarith
  by_cases hpt' : p = ∞
  · subst hpt'
    obtain ⟨CG, hCG, hG⟩ := lintegral_heatKernel_mul_le_noScale_top hd1 hα hαβ
    refine ⟨CG * (2 ^ d * C₀), by positivity,
      fun a P DxP DyP hP hRx hRy hE8 x y t s ht hs g hg => ?_⟩
    have hDm := aemeasurable_greenDyP_ns hRy x ht
    rw [prefactor_top_ns, one_mul, greenTailLpNorm_top_ns, hconv DyP x y t s g hs]
    have h := hG s t hs ht y x g hg
      (fun z => ENNReal.ofReal (Real.sqrt (min t s) * euclideanNorm (DyP t x z)))
      ((continuous_const.measurable.aemeasurable.mul hDm).ennreal_ofReal) (2 ^ d * C₀)
      (by positivity)
      (fun r hr => by
        have h1 := hN a P DxP DyP hP hRx hRy hE8 x y t s 1 (r * Real.sqrt s) ht hs one_pos
          one_le_two (hR s r hr) hDm
        simp only [ENNReal.rpow_one, Real.rpow_one, one_mul, sub_self, zero_mul, neg_zero,
          zero_div, Real.rpow_zero, mul_one, Real.one_rpow] at h1
        exact h1)
    rw [gauss_comm_ns] at h
    refine h.trans (le_of_eq ?_)
    congr 2
    ring
  · have hp := toReal_ge_two_ns hp2 hpt'
    obtain ⟨hpq, hq, hq2⟩ := holderConjugate_ns hp
    set q := p.toReal / (p.toReal - 1) with hqdef
    obtain ⟨CG, hCG, hG⟩ := lintegral_heatKernel_mul_le_noScale_finite hd1 hα hαβ hpq
    set M : ℝ := 2 ^ d * (C₀ ^ q * q ^ (-(d : ℝ) / 2) * (4 * Real.pi / α) ^ (-((q - 1) * d) / 2))
      with hM
    have hM0 : 0 ≤ M := by positivity
    refine ⟨CG * M ^ (1 / q), by positivity,
      fun a P DxP DyP hP hRx hRy hE8 x y t s ht hs g hg => ?_⟩
    have hDm := aemeasurable_greenDyP_ns hRy x ht
    rw [greenTailLpNorm_of_ne_top_ns hpt', hconv DyP x y t s g hs]
    have h := hG s t hs ht y x g hg
      (fun z => ENNReal.ofReal (Real.sqrt (min t s) * euclideanNorm (DyP t x z)))
      ((continuous_const.measurable.aemeasurable.mul hDm).ennreal_ofReal) M hM0
      (fun r hr => hN a P DxP DyP hP hRx hRy hE8 x y t s q (r * Real.sqrt s) ht hs hq hq2
        (hR s r hr) hDm)
    rw [gauss_comm_ns, add_comm s t] at h
    refine h.trans (le_of_eq ?_)
    congr 2
    ring

end Near

/-! ## Step 4: the balls `B_{r√t}(x)`, the gradient term -/

section Far

/-- **The gradient term, Step 4, without the scale** (AKM 20538-20603; Filled gap (c95f) for
`s < t`): for `p ∈ [2, ∞]`,
`∫ Φ(s/β, y - z) |g(z)| (t ∧ s)^{1/2} |∇_y P(t, x, z)| dz ≤ C ((t+s)/s)^{d/(2p)} (t + s)^{-d/2}
  e^{-α|x-y|²/(4(t+s))} greenTailLpNorm p (β - α) √t x g`: the factorization of Step 4
(`heatKernel_mul_eq_far` with `α' = ½(α + β)`, `g̃ = e^{-(β-α')|· - y|²/(4s)} g ≤ g`), Hölder
(8.66), (8.67) in the form `average_far_grad_noScale`, and the end of Step 3. -/
theorem noScale_far_grad {Λ α β α₁ K : ℝ} {p : ℝ≥0∞} (hd : 2 ≤ d) (hp2 : 2 ≤ p) (hα : 0 < α)
    (hαβ : α < β) (hβα₁ : β < α₁) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      GreenGradientEnergyBound DxP DyP α₁ K →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → 0 < s → ∀ g : Vec d → ℝ, Measurable g →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (Real.sqrt (min t s) * euclideanNorm (DyP t x z))) ≤
        ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
          (ENNReal.ofReal (((t + s) / s) ^ ((d : ℝ) / (2 * p.toReal))) *
            greenTailLpNorm p (β - α) (Real.sqrt t) x g) := by
  have hβ : 0 < β := hα.trans hαβ
  have hd1 : 1 ≤ d := by omega
  set α' := (α + β) / 2 with hα'
  have hα'0 : 0 < α' := by rw [hα']; linarith
  have hα'β : α' < β := by rw [hα']; linarith
  obtain ⟨C₀, hC₀, hF⟩ := average_far_grad_noScale (d := d) (Λ := Λ) hd hα hαβ hβα₁ hK
  have hR : ∀ t r : ℝ, 1 < r → Real.sqrt t ≤ r * Real.sqrt t := fun t r hr => by
    have := Real.sqrt_nonneg t
    nlinarith
  -- the factorization of Step 4
  have hfac : ∀ (DyP : ℝ → Vec d → Vec d → Vec d) (x y : Vec d) (t s : ℝ) (g : Vec d → ℝ),
      0 < t → 0 < s →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (Real.sqrt (min t s) * euclideanNorm (DyP t x z))) =
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t / β) (x - z)) *
          (‖Real.exp (-((β - α') * euclideanSq (z - y)) / (4 * s)) * g z‖ₑ *
            ENNReal.ofReal ((β / α') ^ ((d : ℝ) / 2) * euclideanHeatKernel (s / α') (y - z) *
              (Real.sqrt (min t s) * euclideanNorm (DyP t x z)) /
              euclideanHeatKernel (t / β) (x - z))) := fun DyP x y t s g ht hs =>
    lintegral_congr fun z => heatKernel_mul_eq_far hα'0 hβ hs ht x y z (g z) _
  have hgt : ∀ (y : Vec d) (s : ℝ) (g : Vec d → ℝ), 0 < s → Measurable g →
      Measurable fun z => Real.exp (-((β - α') * euclideanSq (z - y)) / (4 * s)) * g z :=
    fun y s g _ hg => ((by unfold euclideanSq dot; fun_prop : Continuous fun z : Vec d =>
      Real.exp (-((β - α') * euclideanSq (z - y)) / (4 * s))).measurable).mul hg
  have hHm : ∀ (DyP : ℝ → Vec d → Vec d → Vec d) (x y : Vec d) (t s : ℝ),
      AEMeasurable (fun w => euclideanNorm (DyP t x w)) volume →
      AEMeasurable (fun w => ENNReal.ofReal ((β / α') ^ ((d : ℝ) / 2) *
        euclideanHeatKernel (s / α') (y - w) * (Real.sqrt (min t s) * euclideanNorm (DyP t x w)) /
        euclideanHeatKernel (t / β) (x - w))) volume := fun DyP x y t s hDm =>
    ((((continuous_const.mul (continuous_euclideanHeatKernel_sub_far (s / α') y)).measurable
      |>.aemeasurable).mul (continuous_const.measurable.aemeasurable.mul hDm)).div
      (continuous_euclideanHeatKernel_sub_far (t / β) x).measurable.aemeasurable).ennreal_ofReal
  by_cases hpt' : p = ∞
  · subst hpt'
    obtain ⟨CG, hCG, hG⟩ := lintegral_heatKernel_mul_le_noScale_top hd1 hα hαβ
    refine ⟨CG * (2 ^ d * C₀), by positivity,
      fun a P DxP DyP hP hRx hRy hE8 x y t s ht hs g hg => ?_⟩
    have hDm := aemeasurable_greenDyP_ns hRy x ht
    rw [prefactor_top_ns, one_mul, greenTailLpNorm_top_ns, hfac DyP x y t s g ht hs]
    have h := hG t s ht hs x y _ (hgt y s g hs hg) _ (hHm DyP x y t s hDm) (2 ^ d * C₀)
      (by positivity)
      (fun r hr => by
        have h1 := hF a P DxP DyP hP hRx hRy hE8 x y t s 1 (r * Real.sqrt t) ht hs one_pos
          one_le_two (hR t r hr) hDm
        simp only [ENNReal.rpow_one, Real.rpow_one, one_mul, sub_self, zero_mul, neg_zero,
          zero_div, Real.rpow_zero, mul_one, Real.one_rpow] at h1
        exact h1)
    have hS : (⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
          eLpNorm (fun z => Real.exp (-((β - α') * euclideanSq (z - y)) / (4 * s)) * g z) ∞
            (volume.restrict (ball x (r * Real.sqrt t)))) ≤
        ⨆ (r : ℝ) (_ : 1 ≤ r), ENNReal.ofReal (Real.exp (-((β - α) * r ^ 2) / 8)) *
          eLpNorm g ∞ (volume.restrict (ball x (r * Real.sqrt t))) :=
      iSup₂_mono fun r _ => mul_le_mul' le_rfl (eLpNorm_mono
        (hgt y s g hs hg).aestronglyMeasurable fun z => by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          exact abs_exp_mul_le_far (exponent_nonpos_far hα'β hs (z - y)) (g z))
    refine h.trans ((mul_le_mul' le_rfl hS).trans (le_of_eq ?_))
    congr 2
    ring
  · have hp := toReal_ge_two_ns hp2 hpt'
    obtain ⟨hpq, hq, hq2⟩ := holderConjugate_ns hp
    have hp0 : 0 < p.toReal := by linarith
    set q := p.toReal / (p.toReal - 1) with hqdef
    obtain ⟨CG, hCG, hG⟩ := lintegral_heatKernel_mul_le_noScale_finite hd1 hα hαβ hpq
    set M : ℝ := 2 ^ d * (C₀ ^ q * q ^ (-(d : ℝ) / 2) * (4 * Real.pi / α) ^ (-((q - 1) * d) / 2))
      with hM
    have hM0 : 0 ≤ M := by positivity
    refine ⟨CG * M ^ (1 / q), by positivity,
      fun a P DxP DyP hP hRx hRy hE8 x y t s ht hs g hg => ?_⟩
    have hDm := aemeasurable_greenDyP_ns hRy x ht
    rw [greenTailLpNorm_of_ne_top_ns hpt', hfac DyP x y t s g ht hs]
    have h := hG t s ht hs x y _ (hgt y s g hs hg) _ (hHm DyP x y t s hDm) M hM0
      (fun r hr => hF a P DxP DyP hP hRx hRy hE8 x y t s q (r * Real.sqrt t) ht hs hq hq2
        (hR t r hr) hDm)
    have hY : (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
          Real.exp (-(p.toReal * (β - α) * r ^ 2) / 8)) *
          normalizedLqNorm (ball x (r * Real.sqrt t)) p.toReal
            (fun z => ‖Real.exp (-((β - α') * euclideanSq (z - y)) / (4 * s)) * g z‖ₑ) ^
              p.toReal) ^ (1 / p.toReal) ≤
        (∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (r ^ (d + 1) *
          Real.exp (-(p.toReal * (β - α) * r ^ 2) / 8)) *
          normalizedLqNorm (ball x (r * Real.sqrt t)) p.toReal (fun z => ‖g z‖ₑ) ^ p.toReal) ^
            (1 / p.toReal) :=
      ENNReal.rpow_le_rpow (lintegral_mono fun r => mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
        (normalizedLqNorm_mono_far _ hp0.le fun z =>
          enorm_exp_mul_le_far (exponent_nonpos_far hα'β hs (z - y)) (g z)) hp0.le))
        (one_div_nonneg.2 hp0.le)
    refine h.trans ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hY)).trans (le_of_eq ?_))
    congr 2
    ring

end Far

/-! ## The assembly -/

/-- Two bounds with the same `Γ` add up. -/
theorem add_le_ofReal_mul_ns {A B X : ℝ≥0∞} {a b E : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hE : 0 ≤ E)
    (hA : A ≤ ENNReal.ofReal (a * E) * X) (hB : B ≤ ENNReal.ofReal (b * E) * X) :
    A + B ≤ ENNReal.ofReal ((a + b) * E) * X := by
  refine (add_le_add hA hB).trans (le_of_eq ?_)
  rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  ring_nf

/-- **(8.60) without the scale, with `(t ∧ s)^{1/2}`, from the weak gradients of the time slices**
(Filled gap (c95f), Lemma 9.19 Step 1 below `X_σ(y)²`; as in (8.67), Remark 8.18, (9.9)): the
printed proof of Lemma 8.19, Steps 1-2 unchanged, Steps 3-4 with Lemma 8.2 and (E.8) at radius
`ρ ≤ √t` in place of (8.52) (`noScale_near_green`, `noScale_near_grad`, `lemma819_far_green`,
`noScale_far_grad`), combined by the minimum in `Γ_p` (`lemma819Gamma`). Of
`IsParabolicGreenRegular` only the weak gradients of the slices are used, so that the form for the
data of Section 9.2 follows as well (`greenConvolution_8_19_noScale_of`). -/
theorem lemma_8_19_noScale_core (d : ℕ) (Λ α β α₁ K : ℝ) (p : ℝ≥0∞) (hd : 2 ≤ d) (hp : 2 ≤ p)
    (hα : 0 < α) (hαβ : α < β) (hβα₁ : β < α₁) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      NashAronsonUpperBound P α₁ K → GreenGradientEnergyBound DxP DyP α₁ K →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → 0 < s → ∀ g : Vec d → ℝ, Measurable g →
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
            (|P t x z| + Real.sqrt (min t s) * euclideanNorm (DyP t x z))) ≤
          ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
            lemma819Gamma p α β t s x y g := by
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ d := by omega
  have hβ : 0 < β := hα.trans hαβ
  have hαα₁ : α < α₁ := hαβ.trans hβα₁
  obtain ⟨C1, hC1, h1⟩ := noScale_near_green (d := d) hd1 hp hα hαβ hαα₁.le hK
  obtain ⟨C2, hC2, h2⟩ := noScale_near_grad (d := d) (Λ := Λ) hd hp hα hαβ hαα₁ hK
  obtain ⟨C3, hC3, h3⟩ := lemma819_far_green (d := d) hd1 hp hα hαβ hβα₁.le hK
  obtain ⟨C4, hC4, h4⟩ := noScale_far_grad (d := d) (Λ := Λ) hd hp hα hαβ hβα₁ hK
  refine ⟨C1 + C2 + C3 + C4, by positivity,
    fun a P DxP DyP hP hRx hRy hNA hE8 x y t s ht hs g hg => ?_⟩
  have hPm := aemeasurable_green_ns hd0 hRy x ht
  have hDm := aemeasurable_greenDyP_ns hRy x ht
  set E := (t + s) ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))
    with hE
  have hE0 : 0 ≤ E := by positivity
  have hrw : ∀ c : ℝ, c * (t + s) ^ (-(d : ℝ) / 2) *
      Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) = c * E := fun c => by
    rw [hE]; ring
  -- the split of the integrand
  have hsplit : ∀ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
      (|P t x z| + Real.sqrt (min t s) * euclideanNorm (DyP t x z))) =
      ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| * |P t x z|) +
        ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (Real.sqrt (min t s) * euclideanNorm (DyP t x z))) := by
    intro z
    have hΦ := euclideanHeatKernel_nonneg (div_pos hs hβ).le (y - z)
    rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hΦ (abs_nonneg (g z)))
        (abs_nonneg (P t x z)))
      (mul_nonneg (mul_nonneg hΦ (abs_nonneg (g z)))
        (mul_nonneg (Real.sqrt_nonneg (min t s)) (euclideanNorm_nonneg (DyP t x z))))]
    congr 1
    ring
  have hm1 : AEMeasurable (fun z =>
      ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| * |P t x z|)) volume :=
    ((((continuous_euclideanHeatKernel_sub_far (s / β) y).measurable.aemeasurable).mul
      (continuous_abs.measurable.comp hg).aemeasurable).mul
      (continuous_abs.measurable.comp_aemeasurable hPm)).ennreal_ofReal
  have hI : ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
      (|P t x z| + Real.sqrt (min t s) * euclideanNorm (DyP t x z))) =
      (∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| * |P t x z|)) +
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (Real.sqrt (min t s) * euclideanNorm (DyP t x z))) := by
    rw [lintegral_congr hsplit]
    exact lintegral_add_left' hm1 _
  set Γy := ENNReal.ofReal (((t + s) / t) ^ ((d : ℝ) / (2 * p.toReal))) *
    greenTailLpNorm p (β - α) (Real.sqrt s) y g with hΓy
  set Γx := ENNReal.ofReal (((t + s) / s) ^ ((d : ℝ) / (2 * p.toReal))) *
    greenTailLpNorm p (β - α) (Real.sqrt t) x g with hΓx
  have hy : ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
      (|P t x z| + Real.sqrt (min t s) * euclideanNorm (DyP t x z))) ≤
      ENNReal.ofReal ((C1 + C2 + C3 + C4) * E) * Γy := by
    rw [hI]
    have a1 := h1 P hNA x y t s ht hs hPm g hg
    have a2 := h2 a P DxP DyP hP hRx hRy hE8 x y t s ht hs g hg
    rw [hrw] at a1 a2
    refine (add_le_ofReal_mul_ns hC1.le hC2.le hE0 a1 a2).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_right (by linarith) hE0
  have hx : ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
      (|P t x z| + Real.sqrt (min t s) * euclideanNorm (DyP t x z))) ≤
      ENNReal.ofReal ((C1 + C2 + C3 + C4) * E) * Γx := by
    rw [hI]
    have a3 := h3 P hNA x y t s ht hs hPm g hg
    have a4 := h4 a P DxP DyP hP hRx hRy hE8 x y t s ht hs g hg
    rw [hrw] at a3 a4
    refine (add_le_ofReal_mul_ns hC3.le hC4.le hE0 a3 a4).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact mul_le_mul_of_nonneg_right (by linarith) hE0
  rw [hrw, lemma819Gamma, ← hΓy, ← hΓx]
  rcases le_total Γy Γx with hyx | hyx
  · rw [min_eq_left hyx]
    exact hy
  · rw [min_eq_right hyx]
    exact hx

/-- **`lemma_8_19_noScale_statement`** (batch b26; Filled gap (c95f)): (8.60) for every `t, s > 0`,
with no scale and `(t ∧ s)^{1/2}` in place of `t^{1/2}`, by the printed proof of Lemma 8.19 with
Lemma 8.2 and (E.8) in place of (8.52), as in (8.67), Remark 8.18, (9.9)
(`lemma_8_19_noScale_core`, with the weak gradients of the slices from `IsParabolicGreenRegular`). -/
theorem lemma_8_19_noScale_of : lemma_8_19_noScale_statement := by
  intro d Λ α β α₁ K p hd _ hp hα hαβ hβα₁ hK
  obtain ⟨C, hC, h⟩ := lemma_8_19_noScale_core d Λ α β α₁ K p hd hp hα hαβ hβα₁ hK
  exact ⟨C, hC, fun a P DxP DyP DDP hP hR hNA hE8 =>
    h a P DxP DyP hP (fun t y ht => hR.1 t y ht) (fun t x ht => hR.2.1 t x ht) hNA hE8⟩

/-! ## The data of Section 9.2 -/

/-- The constants of Proposition E.1 at the exponent `α₁`, combined into one `K > 0`. -/
theorem green_bounds_E1_ns {Λ : ℝ} (hE1 : propositionE1_statement d Λ) :
    ∃ KK : ℝ → ℝ, (∀ α₁, 0 < KK α₁) ∧ ∀ (a : CoefficientField d Λ)
      (G : ℝ → Vec d → Vec d → ℝ) (DxG DyG : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a G DxG DyG → ∀ α₁ : ℝ, 0 < α₁ → α₁ < Λ⁻¹ →
        NashAronsonUpperBound G α₁ (KK α₁) ∧ GreenGradientEnergyBound DxG DyG α₁ (KK α₁) := by
  obtain ⟨CN, hCN⟩ := greenBounds_of_propositionE1 hE1
  obtain ⟨CE, hCE0, hCE⟩ := greenGradientEnergyBound_of_propositionE1 hE1
  refine ⟨fun α₁ => |CN α₁| + CE α₁ + 1, fun α₁ => by have := hCE0 α₁; positivity,
    fun a G DxG DyG hG α₁ h0 h1 => ⟨fun t x y ht => ?_, fun t x y ht r hr hrt => ?_⟩⟩
  · have hb := (hCN a G DxG DyG hG α₁ ⟨h0, h1⟩ t ht x y).1
    have hS : 0 ≤ t ^ (-(d : ℝ) / 2) * Real.exp (-(α₁ * euclideanSq (x - y)) / (4 * t)) := by
      positivity
    rw [show -α₁ * euclideanSq (x - y) = -(α₁ * euclideanSq (x - y)) by ring] at hb
    calc |G t x y| ≤ CN α₁ * t ^ (-(d : ℝ) / 2) *
          Real.exp (-(α₁ * euclideanSq (x - y)) / (4 * t)) := hb
      _ = CN α₁ * (t ^ (-(d : ℝ) / 2) * Real.exp (-(α₁ * euclideanSq (x - y)) / (4 * t))) := by
          ring
      _ ≤ (|CN α₁| + CE α₁ + 1) * (t ^ (-(d : ℝ) / 2) *
            Real.exp (-(α₁ * euclideanSq (x - y)) / (4 * t))) :=
          mul_le_mul_of_nonneg_right (by have := hCE0 α₁; linarith [le_abs_self (CN α₁)]) hS
      _ = _ := by ring
  · have hb := hCE a G DxG DyG hG α₁ h0 h1 t x y ht r hr hrt
    have hS : 0 ≤ t ^ (-(d : ℝ) / 2) * Real.exp (-(α₁ * euclideanSq (x - y)) / (4 * t)) := by
      positivity
    refine hb.trans ?_
    calc CE α₁ * t ^ (-(d : ℝ) / 2) * Real.exp (-(α₁ * euclideanSq (x - y)) / (4 * t))
        = CE α₁ * (t ^ (-(d : ℝ) / 2) * Real.exp (-(α₁ * euclideanSq (x - y)) / (4 * t))) := by
          ring
      _ ≤ (|CN α₁| + CE α₁ + 1) * (t ^ (-(d : ℝ) / 2) *
            Real.exp (-(α₁ * euclideanSq (x - y)) / (4 * t))) :=
          mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (CN α₁)]) hS
      _ = _ := by ring

/-- **`greenConvolution_8_19_noScale` from Proposition E.1** (batch b26; Filled gap (c95f)): for the
data of Section 9.2, `lemma_8_19_noScale_core` at `α₁ = ½(β + Λ⁻¹)`, with (E.7) and (E.8) for every
Green function `G a` from Proposition E.1 and the uniqueness of the parabolic Green function
(`greenBounds_of_propositionE1`, `greenGradientEnergyBound_of_propositionE1`), and the weak
gradients of the time slices from `IsGreenFamily` (`sliceGradX`, `sliceGradY`). The bound holds for
every coefficient field, not only almost surely. Of `IsParabolicGreenRegular` (in the docstring of
the statement) only the slice gradients enter, and these are fields of `IsGreenFamily`; the case
`Λ = 1` needs nothing separate (no scale). Input open: Proposition E.1. -/
theorem greenConvolution_8_19_noScale_of
    (hE1 : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → propositionE1_statement d Λ) :
    greenConvolution_8_19_noScale := by
  intro d hd Λ hΛ
  obtain ⟨KK, hKK, hKb⟩ := green_bounds_E1_ns (hE1 d hd Λ hΛ)
  have hΛ0 : 0 < Λ⁻¹ := inv_pos.2 (by linarith)
  let ok : ℝ≥0∞ → ℝ → ℝ → Prop := fun p α β => 2 ≤ p ∧ 0 < α ∧ α < β ∧ β < Λ⁻¹
  have hex : ∀ p α β, ok p α β → ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ)
      (P : ℝ → Vec d → Vec d → ℝ) (DxP DyP : ℝ → Vec d → Vec d → Vec d),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      NashAronsonUpperBound P ((β + Λ⁻¹) / 2) (KK ((β + Λ⁻¹) / 2)) →
      GreenGradientEnergyBound DxP DyP ((β + Λ⁻¹) / 2) (KK ((β + Λ⁻¹) / 2)) →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → 0 < s → ∀ g : Vec d → ℝ, Measurable g →
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
            (|P t x z| + Real.sqrt (min t s) * euclideanNorm (DyP t x z))) ≤
          ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
            lemma819Gamma p α β t s x y g := fun p α β h =>
    lemma_8_19_noScale_core d Λ α β ((β + Λ⁻¹) / 2) (KK ((β + Λ⁻¹) / 2)) p hd h.1 h.2.1 h.2.2.1
      (by linarith [h.2.2.2]) (hKK _)
  classical
  refine ⟨fun p α β => if h : ok p α β then (hex p α β h).choose else 1,
    fun p α β => by
      by_cases h : ok p α β
      · simp only [ok, h]; exact (hex p α β h).choose_spec.1
      · simp only [ok, h, ↓reduceDIte]; exact one_pos,
    fun P G DxG DyG hdata p α β hp hα hαβ hβΛ => ae_of_all _ fun a x y t s ht hs g hg => ?_⟩
  have h : ok p α β := ⟨hp, hα, hαβ, hβΛ⟩
  have hα₁0 : 0 < (β + Λ⁻¹) / 2 := by linarith
  have hα₁Λ : (β + Λ⁻¹) / 2 < Λ⁻¹ := by linarith
  obtain ⟨hNA, hE8⟩ := hKb a (G a) (DxG a) (DyG a) (hdata.family.green a) _ hα₁0 hα₁Λ
  simp only [ok, h]
  exact (hex p α β h).choose_spec.2 a (G a) (DxG a) (DyG a) (hdata.family.green a)
    (fun t y ht => hdata.family.sliceGradX a t ht y) (fun t x ht => hdata.family.sliceGradY a t ht x)
    hNA hE8 x y t s ht hs g hg

end QSH
