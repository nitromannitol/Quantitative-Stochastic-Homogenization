import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevGaussian
import QuantitativeStochasticHomogenization.Front.Assumptions.MeasurableVersion

/-!
# Section 4.6: Gaussian averages of rescaled vector fields

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.6. If a jointly measurable random vector field `G` satisfies the estimate (4.2) in the
form `|∫ Φ_{z,r} G| ≤ O_1(C r^{-d/2})` at every center `z` and radius `r ≥ 1` (the form of the
frozen statement of Theorem 4.1), then the Gaussian averages of the components of `G(·/ε)` satisfy
`|A_t(G(·/ε)_j)(u)| ≤ O_1(C ε^{d/2} t^{-d/4})` for `t ≥ ε²` (`osBound_abs_heatAverage_rescaled`):
`A_t(G(·/ε)_j)(u)` is the `j`-th component of the average of `G` at the center `u/ε` and the radius
`√t/ε ≥ 1`. With the Gaussian moments and the Gaussian energy estimate of the rescaled fields
(`GaussianEnergyEstimate`), this gives the frozen statement (4.126) from (4.2) and (4.3) in the form
of the frozen statement of Theorem 4.1 (`negativeSobolevCorrector_of_averages`). The jointly
measurable version of the flux is obtained from the jointly measurable version of the coefficient
field (`coefficientVersion`), so that (4.3) and the energy estimate of the flux may be stated for
the flux itself (`negativeSobolevCorrector_of_flux_averages`).
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Joint measurability of the corrected flux minus a constant vector.
Use the measurable scalar entries of the coefficient version. -/
theorem measurable_correctorFlux_sub_const {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    {e : Vec d} (φ : Corrector P e) (b : Vec d) :
    Measurable (fun p : CoefficientField d Λ × Vec d =>
      (coefficientVersion p.1 p.2).mulVec (e + φ.grad p.1 p.2) - b) := by
  refine Measurable.sub (measurable_pi_iff.mpr fun i => ?_) measurable_const
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ ?_
  · exact measurable_coefficientVersionEntry i j
  · exact (measurable_pi_apply j).comp (measurable_const.add φ.measurable_grad)

theorem measurable_heatAverage_apply {Ω : Type*} [MeasurableSpace Ω] {F : Ω → Vec d → ℝ}
    (hFm : Measurable (Function.uncurry F)) (t : ℝ) (u : Vec d) :
    Measurable (fun a => heatAverage t (F a) u) := by
  have hK : Continuous (euclideanHeatKernel (d := d) t) :=
    (contDiff_euclideanHeatKernel t).continuous
  have h : StronglyMeasurable (fun p : Ω × Vec d => F p.1 p.2 * euclideanHeatKernel t (p.2 - u)) :=
    (hFm.mul (hK.measurable.comp (measurable_snd.sub_const u))).stronglyMeasurable
  exact h.integral_prod_right'.measurable

/-- **Gaussian averages of rescaled vector fields** from the estimate (4.2) at radii `r ≥ 1`, with
the stochastic exponent `s`. -/
theorem osBound_abs_heatAverage_rescaled_at {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : ℝ} {G : Ω → Vec d → Vec d} (hGm : Measurable (fun p : Ω × Vec d => G p.1 p.2)) {C : ℝ}
    (hE : ∀ (z : Vec d) (r : ℝ), 1 ≤ r →
      (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y • G a y)) ∧
      OsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • G a y)) s
        (C * r ^ (-(d : ℝ) / 2)))
    {ε : ℝ} (hε : 0 < ε) (j : Fin d) {t : ℝ} (ht : ε ^ 2 ≤ t) (u : Vec d) :
    OsBound P (fun a => |heatAverage t (fun x => G a (ε⁻¹ • x) j) u|) s
      (C * ε ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 4)) := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hεi : 0 < ε⁻¹ := inv_pos.mpr hε
  set r := ε⁻¹ * Real.sqrt t with hr
  have hr1 : 1 ≤ r := by
    rw [hr, inv_mul_eq_div, le_div_iff₀ hε, one_mul]
    calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
      _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
  obtain ⟨hint, hos⟩ := hE (ε⁻¹ • u) r hr1
  have hF : Measurable (Function.uncurry fun (a : Ω) (x : Vec d) => G a (ε⁻¹ • x) j) :=
    (measurable_pi_apply j).comp (hGm.comp (measurable_fst.prodMk
      (measurable_snd.const_smul ε⁻¹)))
  have hm : Measurable (fun a => |heatAverage t (fun x => G a (ε⁻¹ • x) j) u|) :=
    (measurable_heatAverage_apply hF t u).abs
  refine (hos.of_le_ae hm ?_).mono_scale (le_of_eq ?_)
  · filter_upwards [hint] with a ha
    have h2 := ha.comp_smul (μ := volume) hεi.ne'
    have h3 : (fun y => heatKernel u (Real.sqrt t) y • G a (ε⁻¹ • y)) = fun y =>
        ((ε⁻¹) ^ (-(d : ℝ)))⁻¹ • (heatKernel (ε⁻¹ • u) r (ε⁻¹ • y) • G a (ε⁻¹ • y)) := by
      funext y
      rw [hr, heatKernel_smul u y hεi hst, smul_smul, ← mul_assoc,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hεi _).ne', one_mul]
    have hint' : Integrable (fun y => heatKernel u (Real.sqrt t) y • G a (ε⁻¹ • y)) := by
      rw [h3]
      exact h2.smul ((ε⁻¹) ^ (-(d : ℝ)))⁻¹
    have h1 : heatAverage t (fun x => G a (ε⁻¹ • x) j) u =
        (∫ y, heatKernel u (Real.sqrt t) y • G a (ε⁻¹ • y)) j := by
      have h4 := ContinuousLinearMap.integral_comp_comm (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin d => ℝ) j) hint'
      simp only [ContinuousLinearMap.proj_apply] at h4
      rw [← h4]
      unfold heatAverage
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Pi.smul_apply, smul_eq_mul, heatKernel, Real.sq_sqrt ht0.le]
      ring
    rw [h1, integral_heatKernel_rescale (fun y => G a y) u hε hst]
    exact abs_apply_le_euclideanNorm _ j
  · rw [hr, Real.mul_rpow hεi.le hst.le, Real.inv_rpow hε.le, ← Real.rpow_neg hε.le,
      Real.sqrt_eq_rpow, ← Real.rpow_mul ht0.le,
      show -(-(d : ℝ) / 2) = (d : ℝ) / 2 by ring,
      show (1 : ℝ) / 2 * (-(d : ℝ) / 2) = -(d : ℝ) / 4 by ring]
    ring

/-- **Gaussian averages of rescaled vector fields** from the estimate (4.2) at radii `r ≥ 1`. -/
theorem osBound_abs_heatAverage_rescaled {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → Vec d → Vec d} (hGm : Measurable (fun p : Ω × Vec d => G p.1 p.2)) {C : ℝ}
    (hE : ∀ (z : Vec d) (r : ℝ), 1 ≤ r →
      (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y • G a y)) ∧
      OsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • G a y)) 1
        (C * r ^ (-(d : ℝ) / 2)))
    {ε : ℝ} (hε : 0 < ε) (j : Fin d) {t : ℝ} (ht : ε ^ 2 ≤ t) (u : Vec d) :
    OsBound P (fun a => |heatAverage t (fun x => G a (ε⁻¹ • x) j) u|) 1
      (C * ε ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) / 4)) :=
  osBound_abs_heatAverage_rescaled_at hGm hE hε j ht u

/-- **The Gaussian energy estimate** of a random field with the stochastic exponent `t`: a Gaussian
`L²` norm `O_t(C₁)` at the unit scale. -/
def GaussianEnergyEstimateAt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (t : ℝ)
    (F : Ω → Vec d → ℝ) (C₁ : ℝ) : Prop :=
  ∃ R : Ω → ℝ, OsBound P R t C₁ ∧ ∀ᵐ a ∂P, (∫⁻ x, ‖F a x‖ₑ ^ (2 : ℝ) *
    ENNReal.ofReal (Real.exp (-(‖x‖ ^ 2) / 32))) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (R a)

/-- The Gaussian energy estimate with the exponent `1` (`GaussianEnergyEstimateAt` at `t = 1`). -/
abbrev GaussianEnergyEstimate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : Ω → Vec d → ℝ)
    (C₁ : ℝ) : Prop :=
  GaussianEnergyEstimateAt P 1 F C₁

/-- **(4.126) from (4.2), (4.3) and the Gaussian energy estimates** of the rescaled corrector
gradient and flux, (4.3) being stated for a jointly measurable version of the flux, at the
stochastic exponent `t ∈ [1, 2)`. -/
theorem negativeSobolevCorrector_of_averagesAt {t : ℝ} (ht : 1 ≤ t) (ht2 : t < 2)
    (h : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → ∃ C C₁ : ℝ, 0 < C ∧ 0 < C₁ ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
          (∀ (z : Vec d) (r : ℝ), 1 ≤ r →
            (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y • (S.corrector e).grad a y)) ∧
            OsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • (S.corrector e).grad a y))
              t (C * r ^ (-(d : ℝ) / 2))) ∧
          ∃ Fl : CoefficientField d Λ → Vec d → Vec d,
            Measurable (fun p : CoefficientField d Λ × Vec d => Fl p.1 p.2) ∧
            (∀ a, ∀ᵐ y ∂volume,
              Fl a y = (a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e) ∧
            (∀ (z : Vec d) (r : ℝ), 1 ≤ r →
              (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y • Fl a y)) ∧
              OsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • Fl a y)) t
                (C * r ^ (-(d : ℝ) / 2))) ∧
            ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ j : Fin d,
              GaussianEnergyEstimateAt P t (fun a x => (S.corrector e).grad a (ε⁻¹ • x) j) C₁ ∧
              GaussianEnergyEstimateAt P t (fun a x => Fl a (ε⁻¹ • x) j) C₁) :
    NegativeSobolevCorrectorOs t := by
  refine negativeSobolevCorrector_of_gaussianAt ht ht2 fun d hd Λ hΛ => ?_
  obtain ⟨C, C₁, hC, hC₁, hP⟩ := h d hd Λ hΛ
  refine ⟨C₁, C, hC₁, hC, fun P hPl => ?_⟩
  obtain ⟨S, hS⟩ := hP P hPl
  refine ⟨S, fun e he ε hε hε2 j => ?_⟩
  obtain ⟨hE1, Fl, hFlm, hFl, hE3, hen⟩ := hS e he
  obtain ⟨hGe, hFe⟩ := hen ε hε hε2 j
  have hεi : ε⁻¹ ≠ 0 := inv_ne_zero hε.ne'
  constructor
  · refine ⟨fun a x => (S.corrector e).grad a (ε⁻¹ • x) j, ?_, fun a => ae_eq_refl _, hGe,
      fun τ hτ _ u =>
        osBound_abs_heatAverage_rescaled_at (S.corrector e).measurable_grad hE1 hε j hτ u⟩
    exact (measurable_pi_apply j).comp ((S.corrector e).measurable_grad.comp
      (measurable_fst.prodMk (measurable_snd.const_smul ε⁻¹)))
  · refine ⟨fun a x => Fl a (ε⁻¹ • x) j, ?_, fun a => ?_, hFe,
      fun τ hτ _ u => osBound_abs_heatAverage_rescaled_at hFlm hE3 hε j hτ u⟩
    · exact (measurable_pi_apply j).comp (hFlm.comp
        (measurable_fst.prodMk (measurable_snd.const_smul ε⁻¹)))
    · have h1 := (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure (Vec d))) hεi).ae
        (hFl a)
      filter_upwards [h1] with x hx
      simp only [hx]

/-- **(4.126) from (4.2), (4.3) and the Gaussian energy estimates** of the rescaled corrector
gradient and flux, (4.3) being stated for a jointly measurable version of the flux. -/
theorem negativeSobolevCorrector_of_averages
    (h : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → ∃ C C₁ : ℝ, 0 < C ∧ 0 < C₁ ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
          (∀ (z : Vec d) (r : ℝ), 1 ≤ r →
            (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y • (S.corrector e).grad a y)) ∧
            OsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • (S.corrector e).grad a y))
              1 (C * r ^ (-(d : ℝ) / 2))) ∧
          ∃ Fl : CoefficientField d Λ → Vec d → Vec d,
            Measurable (fun p : CoefficientField d Λ × Vec d => Fl p.1 p.2) ∧
            (∀ a, ∀ᵐ y ∂volume,
              Fl a y = (a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e) ∧
            (∀ (z : Vec d) (r : ℝ), 1 ≤ r →
              (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y • Fl a y)) ∧
              OsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • Fl a y)) 1
                (C * r ^ (-(d : ℝ) / 2))) ∧
            ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ j : Fin d,
              GaussianEnergyEstimate P (fun a x => (S.corrector e).grad a (ε⁻¹ • x) j) C₁ ∧
              GaussianEnergyEstimate P (fun a x => Fl a (ε⁻¹ • x) j) C₁) :
    QSH.Frozen.negativeSobolevCorrector :=
  negativeSobolevCorrector_of_averagesAt le_rfl one_lt_two h

/-- **(4.126) from (4.2), (4.3) and the Gaussian energy estimates** of the rescaled corrector
gradient and flux, all stated for the corrector gradient and the flux themselves, at the
stochastic exponent `t ∈ [1, 2)`. -/
theorem negativeSobolevCorrector_of_flux_averagesAt {t : ℝ} (ht : 1 ≤ t) (ht2 : t < 2)
    (h : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → ∃ C C₁ : ℝ, 0 < C ∧ 0 < C₁ ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
          (∀ (z : Vec d) (r : ℝ), 1 ≤ r →
            (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y • (S.corrector e).grad a y)) ∧
            OsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • (S.corrector e).grad a y))
              t (C * r ^ (-(d : ℝ) / 2))) ∧
          (∀ (z : Vec d) (r : ℝ), 1 ≤ r →
            (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y •
              ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e))) ∧
            OsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y •
              ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e))) t
                (C * r ^ (-(d : ℝ) / 2))) ∧
          ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ j : Fin d,
            GaussianEnergyEstimateAt P t (fun a x => (S.corrector e).grad a (ε⁻¹ • x) j) C₁ ∧
            GaussianEnergyEstimateAt P t (fun a x => ((a (ε⁻¹ • x)).mulVec
              (e + (S.corrector e).grad a (ε⁻¹ • x)) - S.homogenized.mulVec e) j) C₁) :
    NegativeSobolevCorrectorOs t := by
  refine negativeSobolevCorrector_of_averagesAt ht ht2 fun d hd Λ hΛ => ?_
  obtain ⟨C, C₁, hC, hC₁, hP⟩ := h d hd Λ hΛ
  refine ⟨C, C₁, hC, hC₁, fun P hPl => ?_⟩
  obtain ⟨S, hS⟩ := hP P hPl
  refine ⟨S, fun e he => ?_⟩
  obtain ⟨hE1, hE3, hen⟩ := hS e he
  set Fl : CoefficientField d Λ → Vec d → Vec d := fun a y =>
    (coefficientVersion a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e
    with hFldef
  have hFlm : Measurable (fun p : CoefficientField d Λ × Vec d => Fl p.1 p.2) :=
    measurable_correctorFlux_sub_const (S.corrector e) (S.homogenized.mulVec e)
  have hFl : ∀ a : CoefficientField d Λ, ∀ᵐ y ∂(volume : Measure (Vec d)),
      Fl a y = (a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e := fun a => by
    filter_upwards [ae_coefficientVersion_eq a] with y hy
    simp only [hFldef, hy]
  refine ⟨hE1, Fl, hFlm, hFl, fun z r hr => ?_, fun ε hε hε2 j => ?_⟩
  · obtain ⟨hint, hos⟩ := hE3 z r hr
    have heq : ∀ a : CoefficientField d Λ, (fun y => heatKernel z r y • Fl a y) =ᵐ[volume]
        fun y => heatKernel z r y •
          ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e) := fun a => by
      filter_upwards [hFl a] with y hy
      rw [hy]
    refine ⟨?_, ?_⟩
    · filter_upwards [hint] with a ha
      exact ha.congr (heq a).symm
    · have hfun : (fun a => euclideanNorm (∫ y, heatKernel z r y • Fl a y)) = fun a =>
          euclideanNorm (∫ y, heatKernel z r y •
            ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e)) := by
        funext a
        rw [integral_congr_ae (heq a)]
      rw [hfun]
      exact hos
  · obtain ⟨hG, R, hRo, hR⟩ := hen ε hε hε2 j
    have hεi : ε⁻¹ ≠ 0 := inv_ne_zero hε.ne'
    have heq : ∀ a : CoefficientField d Λ, (fun x => Fl a (ε⁻¹ • x) j) =ᵐ[volume] fun x =>
        ((a (ε⁻¹ • x)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • x)) -
          S.homogenized.mulVec e) j := fun a => by
      have h1 := (Measure.quasiMeasurePreserving_smul (μ := (volume : Measure (Vec d))) hεi).ae
        (hFl a)
      filter_upwards [h1] with x hx
      simp only [hx]
    refine ⟨hG, R, hRo, ?_⟩
    · filter_upwards [hR] with a ha
      refine le_of_eq_of_le ?_ ha
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [heq a] with x hx
      rw [hx]

/-- **(4.126) from (4.2), (4.3) and the Gaussian energy estimates** of the rescaled corrector
gradient and flux, all stated for the corrector gradient and the flux themselves. -/
theorem negativeSobolevCorrector_of_flux_averages
    (h : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → ∃ C C₁ : ℝ, 0 < C ∧ 0 < C₁ ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
          (∀ (z : Vec d) (r : ℝ), 1 ≤ r →
            (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y • (S.corrector e).grad a y)) ∧
            OsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y • (S.corrector e).grad a y))
              1 (C * r ^ (-(d : ℝ) / 2))) ∧
          (∀ (z : Vec d) (r : ℝ), 1 ≤ r →
            (∀ᵐ a ∂P, Integrable (fun y => heatKernel z r y •
              ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e))) ∧
            OsBound P (fun a => euclideanNorm (∫ y, heatKernel z r y •
              ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e))) 1
                (C * r ^ (-(d : ℝ) / 2))) ∧
          ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ j : Fin d,
            GaussianEnergyEstimate P (fun a x => (S.corrector e).grad a (ε⁻¹ • x) j) C₁ ∧
            GaussianEnergyEstimate P (fun a x => ((a (ε⁻¹ • x)).mulVec
              (e + (S.corrector e).grad a (ε⁻¹ • x)) - S.homogenized.mulVec e) j) C₁) :
    QSH.Frozen.negativeSobolevCorrector :=
  negativeSobolevCorrector_of_flux_averagesAt le_rfl one_lt_two h

end QSH
