import QuantitativeStochasticHomogenization.Ch04.Sec06.Remark428Pieces
import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Limit

/-!
# Remark 4.28, (4.169): the random part of the piece `t > T`

Armstrong–Kuusi–Mourrat, Section 4.6, Remark 4.28 (AKM.txt 12140–12176), in `d = 2`, printed
route: `∫ g F_T = −∫_T^∞ ∫ w(t/2, y) (∇Φ(t/2) ∗ ∇φ)(y) dy dt`, `w(t) = Φ(t) ∗ g`; the inner factor
`O_s(C t⁻¹)` (`osBound_heatGradConv_half`), `‖w(t/2)‖_{L¹} ≤ C t^{-1/2}` (the exercise estimate in
its `L¹` form, erratum E-4.28-f), Lemma A.4 in `(t, y)`
(`aeOsBound_pieceTwo`). Filled gaps (E-4.28-f): the limit `T' → ∞` of the identity
(`ae_tendsto_integral_mul_heatSmooth`), the split at `T = max(r², 4)`
(`aeOsBound_kernelDiff_heatSmooth_one`, which also adds the piece `t ∈ (1, T)`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

namespace Remark428

variable {Λ : ℝ} {P : Measure (CoefficientField 2 Λ)} {e : Vec 2}

/-! ## Measurability -/

/-- `(t, y) ↦ (Φ(t) ∗ u)(y)` is jointly measurable for an a.e. strongly measurable `u`. -/
theorem measurable_heatSmooth_of_aestronglyMeasurable {u : Vec 2 → ℝ}
    (hu : AEStronglyMeasurable u volume) :
    Measurable (fun p : ℝ × Vec 2 => heatSmooth p.1 u p.2) := by
  have h := measurable_heatSmooth_uncurry (α := Unit) (F := fun _ => hu.mk u)
    (hu.stronglyMeasurable_mk.measurable.comp measurable_snd)
  have e : (fun p : ℝ × Vec 2 => heatSmooth p.1 u p.2) =
      fun p => heatSmooth p.1 (hu.mk u) p.2 := by
    funext p
    rw [heatSmooth_eq_integral_sub, heatSmooth_eq_integral_sub]
    refine integral_congr_ae ?_
    filter_upwards [hu.ae_eq_mk] with y hy
    rw [hy]
  rw [e]
  exact h.comp (f := fun p : ℝ × Vec 2 => ((), p)) (by fun_prop)

/-- `(a, t, y) ↦ (∂ⱼΦ(t) ∗ ∂ⱼφ)(y)` is jointly measurable. -/
theorem measurable_heatGradConv_grad (φ : Corrector P e) (j : Fin 2) :
    Measurable (fun p : CoefficientField 2 Λ × ℝ × Vec 2 =>
      heatGradConv p.2.1 j (fun y => φ.grad p.1 y j) p.2.2) := by
  simp only [heatGradConv_eq_kernel]
  have hker : Measurable (fun q : (CoefficientField 2 Λ × ℝ × Vec 2) × Vec 2 =>
      heatGradKernel q.1.2.1 j (q.1.2.2 - q.2)) :=
    (measurable_heatGradKernel j).comp
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).sub measurable_snd))
  have hG : Measurable (fun q : (CoefficientField 2 Λ × ℝ × Vec 2) × Vec 2 =>
      φ.grad q.1.1 q.2 j) :=
    (measurable_pi_apply j).comp
      (φ.measurable_grad.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact ((hker.mul hG).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure (Vec 2)))).measurable

/-! ## The inner factor (AKM.txt 12160) -/

/-- **The inner factor of AKM.txt 12160** at `t ≥ 4`: `|(∂ⱼΦ(t/2) ∗ ∂ⱼφ)(y)| ≤ O_s(16 C₀ t⁻¹)`.
Through `∂ⱼΦ(t/2) = ∂ⱼΦ(t/4) ∗ Φ(t/4)` (`osBound_abs_heatGradConv_add`) and (4.2) at the scale
`√(t/4) ≥ 1` (`GradBound`), with the Gaussian moments of `∂ⱼφ` (`hasGaussianMoments_grad`). -/
theorem osBound_heatGradConv_half [IsProbabilityMeasure P] (hΛ : 1 ≤ Λ) (φ : Corrector P e)
    {s C₀ : ℝ} (hs : 1 ≤ s) (hG : GradBound φ s C₀) {t : ℝ} (ht : 4 ≤ t) (j : Fin 2)
    (y : Vec 2) :
    OsBound P (fun a => |heatGradConv (t / 2) j (fun z => φ.grad a z j) y|) s (16 * C₀ / t) := by
  have ht4 : 0 < t / 4 := by linarith
  have hr : 1 ≤ Real.sqrt (t / 4) := Real.one_le_sqrt.mpr (by linarith)
  have hr0 : 0 < Real.sqrt (t / 4) := lt_of_lt_of_le one_pos hr
  have hC₀ : 0 < C₀ := by
    have := (hG 0 1 le_rfl).2.2.2.1
    rwa [inv_one, mul_one] at this
  have hFm : Measurable (fun p : CoefficientField 2 Λ × Vec 2 => φ.grad p.1 p.2 j) :=
    (measurable_pi_apply j).comp φ.measurable_grad
  have hF : ∀ᵐ a ∂P, HasGaussianMoments (fun z => φ.grad a z j) :=
    (φ.ae_heatCalculusData hΛ).mono fun a H => hasGaussianMoments_grad H j
  have hθ : 0 < C₀ * (Real.sqrt (t / 4))⁻¹ := by positivity
  have havg : ∀ z : Vec 2, OsBound P (fun a => |heatConv (t / 4) (fun y => φ.grad a y j) z|) s
      (C₀ * (Real.sqrt (t / 4))⁻¹) := by
    intro z
    obtain ⟨hi, hb⟩ := hG z _ hr
    have e : ∀ a, heatConv (t / 4) (fun y => φ.grad a y j) z =
        heatSmooth (t / 4) (fun y => φ.grad a y j) z := fun a =>
      (heatSmooth_eq_integral_sub _ _ _).symm
    simp only [e]
    refine (hb.osBound_of_measurable
      (measurable_euclideanNorm_integral_heatKernel_grad φ z _)).of_le_ae
      ((measurable_heatSmooth_grad φ j).comp
        (f := fun a : CoefficientField 2 Λ => (a, t / 4, z)) (by fun_prop)).abs ?_
    filter_upwards [hi] with a ha
    exact abs_heatSmooth_le_euclideanNorm ht4.le z ha j
  have h := osBound_abs_heatGradConv_add hFm hF ht4 ht4 hs hθ havg j y
  rw [show t / 4 + t / 4 = t / 2 by ring] at h
  refine h.mono_scale (le_of_eq ?_)
  have hq : Real.sqrt (t / 4) * Real.sqrt (t / 4) = t / 4 := Real.mul_self_sqrt ht4.le
  rw [show (2 : ℝ) ^ (((2 : ℕ) : ℝ) / 2) = 2 by norm_num]
  field_simp
  nlinarith [hq]

/-! ## Deterministic inputs on the window `(T, T')` -/

/-- Integrability of `|v| (Φ(τ) ∗ |∂ⱼφ|)` from that at a time `τ' ≥ 2τ` (`Φ(τ) ≤ (τ'/τ) Φ(τ')`,
`euclideanHeatKernel_le_window`). -/
theorem integrable_mul_heatSmooth_absGrad_of_le {φ : Vec 2 → ℝ} {G : Vec 2 → Vec 2}
    (H : HeatCalculusData φ G) {v : Vec 2 → ℝ} (hv : AEStronglyMeasurable v volume) {τ τ' : ℝ}
    (hτ : 0 < τ) (hle : 2 * τ ≤ τ') (j : Fin 2)
    (h : Integrable (fun z => |v z| * ∫ y, euclideanHeatKernel τ' (z - y) * |G y j|)) :
    Integrable (fun z => |v z| * ∫ y, euclideanHeatKernel τ (z - y) * |G y j|) := by
  have hτ' : 0 < τ' := by linarith
  set c : ℝ := (2 * (τ' / 2) / τ) ^ (((2 : ℕ) : ℝ) / 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have hm := measurable_heatSmooth_of_aestronglyMeasurable (H.aestronglyMeasurable_grad j).norm
  have hI : AEStronglyMeasurable (fun z => ∫ y, euclideanHeatKernel τ (z - y) * |G y j|)
      volume := by
    refine (hm.comp (f := fun z : Vec 2 => (τ, z)) (by fun_prop)).aestronglyMeasurable.congr
      (Eventually.of_forall fun z => ?_)
    simp only [Function.comp, heatSmooth_eq_integral_sub, Real.norm_eq_abs]
  refine (h.const_mul c).mono' ((continuous_abs.comp_aestronglyMeasurable hv).mul hI)
    (Eventually.of_forall fun z => ?_)
  have hI0 : 0 ≤ ∫ y, euclideanHeatKernel τ (z - y) * |G y j| :=
    integral_nonneg fun y => mul_nonneg (euclideanHeatKernel_nonneg hτ.le _) (abs_nonneg _)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hI0, ← mul_assoc, mul_comm c, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← integral_const_mul]
  refine integral_mono (H.integrable_grad τ hτ z j) ((H.integrable_grad τ' hτ' z j).const_mul c)
    fun y => ?_
  have hw := euclideanHeatKernel_le_window (d := 2) (t₁ := τ) (t₂ := τ' / 2) hτ
    ⟨le_rfl, by linarith⟩ (z - y)
  rw [show 2 * (τ' / 2) = τ' by ring] at hw
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by rwa [hc, show 2 * (τ' / 2) = τ' by ring]) (abs_nonneg _)

/-- `∫_{(T, ∞)} t^{-3/2} dt = 2 T^{-1/2}`. -/
theorem integral_Ioi_rpow_neg_three_halves {T : ℝ} (hT : 0 < T) :
    ∫ t in Ioi T, t ^ (-(3 / 2 : ℝ)) = 2 / Real.sqrt T := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hT, show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num,
    Real.rpow_neg hT.le, Real.sqrt_eq_rpow]
  field_simp

/-- `8 (t/2)^{-1/2} ≤ 12 t^{-1/2}`. -/
theorem eight_div_sqrt_half_le {t : ℝ} (ht : 0 < t) :
    8 / Real.sqrt (t / 2) ≤ 12 / Real.sqrt t := by
  have h1 : 8 * Real.sqrt t ≤ 12 * Real.sqrt (t / 2) := by
    by_contra hcon
    rw [not_le] at hcon
    have := mul_self_lt_mul_self (by positivity) hcon
    nlinarith [Real.mul_self_sqrt ht.le, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ t / 2)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- **The weight of Lemma A.4 for the piece `t > T`**: with `t' = max(T, t)`,
`θ(t, y) = 32 C₀ t'⁻¹ (|(Φ(t'/2) ∗ u)(y)| + Φ(1, y) t'^{-1/2})` is integrable on `(T, ∞) × ℝ²` and
`∫ θ ≤ 32 C₀ (12 ∫ |z − x||u| + 1) · 2 T^{-1/2}`, by the exercise estimate in its `L¹` form
(erratum E-4.28-f; `lintegral_abs_heatSmooth_le`) and `∫_T^∞ t^{-3/2} dt = 2 T^{-1/2}`. -/
theorem integrable_pieceTwoWeight {u : Vec 2 → ℝ} (hu : Integrable u) (hu0 : ∫ z, u z = 0)
    {x : Vec 2} (hm : Integrable (fun z => euclideanNorm (z - x) * |u z|)) {T C₀ : ℝ}
    (hT : 0 < T) (hC₀ : 0 < C₀) :
    Integrable (fun p : ℝ × Vec 2 => 32 * C₀ / max T p.1 *
        (|heatSmooth (max T p.1 / 2) u p.2| +
          euclideanHeatKernel 1 p.2 / Real.sqrt (max T p.1)))
      ((volume.restrict (Ioi T)).prod volume) ∧
    ∫ p, 32 * C₀ / max T p.1 * (|heatSmooth (max T p.1 / 2) u p.2| +
          euclideanHeatKernel 1 p.2 / Real.sqrt (max T p.1))
        ∂((volume.restrict (Ioi T)).prod volume) ≤
      32 * C₀ * (12 * (∫ z, euclideanNorm (z - x) * |u z|) + 1) * (2 / Real.sqrt T) := by
  set M := ∫ z, euclideanNorm (z - x) * |u z| with hMdef
  have hM : 0 ≤ M := integral_nonneg fun z => mul_nonneg (euclideanNorm_nonneg _) (abs_nonneg _)
  set K : ℝ := 32 * C₀ * (12 * M + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  set θ : ℝ × Vec 2 → ℝ := fun p => 32 * C₀ / max T p.1 *
    (|heatSmooth (max T p.1 / 2) u p.2| + euclideanHeatKernel 1 p.2 / Real.sqrt (max T p.1))
    with hθ
  have hmax : ∀ t, 0 < max T t := fun t => lt_of_lt_of_le hT (le_max_left _ _)
  have hθ0 : ∀ p, 0 ≤ θ p := fun p => mul_nonneg (div_nonneg (by positivity) (hmax p.1).le)
    (add_nonneg (abs_nonneg _) (div_nonneg (euclideanHeatKernel_nonneg zero_le_one _)
      (Real.sqrt_nonneg _)))
  have hWm := measurable_heatSmooth_of_aestronglyMeasurable hu.1
  have hmx : Measurable (fun p : ℝ × Vec 2 => max T p.1) := measurable_const.max measurable_fst
  have hθm : Measurable θ :=
    ((measurable_const.div hmx).mul ((hWm.comp (f := fun p : ℝ × Vec 2 => (max T p.1 / 2, p.2))
      ((hmx.div_const 2).prodMk measurable_snd)).abs.add
        (((measurable_euclideanHeatKernel 1).comp measurable_snd).div
          (Real.continuous_sqrt.measurable.comp hmx))))
  have hin : ∀ t, T < t → ∫⁻ y, ENNReal.ofReal (θ (t, y)) ≤
      ENNReal.ofReal (K * t ^ (-(3 / 2 : ℝ))) := by
    intro t ht
    have ht0 : 0 < t := hT.trans ht
    have hmt : max T t = t := max_eq_right ht.le
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    set c : ℝ := 32 * C₀ / t with hc
    have hc0 : 0 ≤ c := by positivity
    have hsplit : ∀ y, ENNReal.ofReal (θ (t, y)) = ENNReal.ofReal c *
        ENNReal.ofReal |heatSmooth (t / 2) u y| +
        ENNReal.ofReal (c / Real.sqrt t) * ENNReal.ofReal (euclideanHeatKernel 1 (y - 0)) := by
      intro y
      simp only [hθ, hmt, sub_zero]
      rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity)
          (euclideanHeatKernel_nonneg zero_le_one _))]
      congr 1
      ring
    have hl1 := lintegral_abs_heatSmooth_le hu hu0 hm (by positivity : (0 : ℝ) < t / 2)
    have hΦm : Measurable (fun y : Vec 2 => ENNReal.ofReal (euclideanHeatKernel 1 (y - 0))) :=
      ((measurable_euclideanHeatKernel 1).comp (measurable_id.sub_const 0)).ennreal_ofReal
    have hWy : Measurable (fun y : Vec 2 => ENNReal.ofReal |heatSmooth (t / 2) u y|) :=
      (hWm.comp (f := fun y : Vec 2 => (t / 2, y)) (by fun_prop)).abs.ennreal_ofReal
    rw [lintegral_congr hsplit, lintegral_add_left (hWy.const_mul _), lintegral_const_mul _ hWy,
      lintegral_const_mul _ hΦm, lintegral_euclideanHeatKernel_sub one_pos 0, mul_one]
    calc _ ≤ ENNReal.ofReal c * ENNReal.ofReal (8 / Real.sqrt (t / 2) * M) +
          ENNReal.ofReal (c / Real.sqrt t) := by gcongr
      _ = ENNReal.ofReal (c * (8 / Real.sqrt (t / 2) * M) + c / Real.sqrt t) := by
          rw [← ENNReal.ofReal_mul hc0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal (K * t ^ (-(3 / 2 : ℝ))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h8 := eight_div_sqrt_half_le ht0
          have hr : t ^ (-(3 / 2 : ℝ)) = (t * Real.sqrt t)⁻¹ := by
            rw [Real.rpow_neg ht0.le, Real.sqrt_eq_rpow, ← Real.rpow_one_add' ht0.le (by norm_num)]
            norm_num
          rw [hr, hK, hc]
          calc 32 * C₀ / t * (8 / Real.sqrt (t / 2) * M) + 32 * C₀ / t / Real.sqrt t
              ≤ 32 * C₀ / t * (12 / Real.sqrt t * M) + 32 * C₀ / t / Real.sqrt t := by gcongr
            _ = 32 * C₀ * (12 * M + 1) * (t * Real.sqrt t)⁻¹ := by
                field_simp
  have hl : ∫⁻ p, ENNReal.ofReal (θ p) ∂((volume.restrict (Ioi T)).prod volume) ≤
      ENNReal.ofReal (K * (2 / Real.sqrt T)) := by
    rw [lintegral_prod _ hθm.ennreal_ofReal.aemeasurable]
    calc ∫⁻ t in Ioi T, ∫⁻ y, ENNReal.ofReal (θ (t, y))
        ≤ ∫⁻ t in Ioi T, ENNReal.ofReal (K * t ^ (-(3 / 2 : ℝ))) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact hin t ht
      _ = ENNReal.ofReal (K * (2 / Real.sqrt T)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal
            ((integrableOn_Ioi_rpow_of_lt (by norm_num) hT).const_mul K) ?_, integral_const_mul,
            integral_Ioi_rpow_neg_three_halves hT]
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg hK0 (Real.rpow_nonneg (hT.trans ht).le _)
  have hθi : Integrable θ ((volume.restrict (Ioi T)).prod volume) :=
    ⟨hθm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hθ0)).2
      (lt_of_le_of_lt hl ENNReal.ofReal_lt_top)⟩
  refine ⟨hθi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hθ0) hθm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hl

/-- **The piece `t ∈ (T, T')` pathwise** (AKM.txt 12156–12162): the identity of `Remark428Heat`,
`∫ ∂ⱼu (Φ(t) ∗ ∂ⱼφ) = −∫ u (∂ⱼΦ(t) ∗ ∂ⱼφ)` and `∇w(t) = w(t/2) ∗ ∇Φ(t/2)`
(`integral_mul_heatGradConv_eq_half`) give

  `|∫ u (φ ∗ Φ(T) − φ ∗ Φ(T'))| ≤ ∫_T^∞ ∫ |w(t/2, y)| ∑ⱼ |(∂ⱼΦ(t/2) ∗ ∂ⱼφ)(y)| dy dt`,

`w(t) = Φ(t) ∗ u`, when the right side is integrable; the identity itself is also returned. -/
theorem abs_integral_mul_heatSmooth_sub_le_half {φ : Vec 2 → ℝ} {G : Vec 2 → Vec 2}
    (H : HeatCalculusData φ G) {u : Vec 2 → ℝ} {Du : Vec 2 → Vec 2}
    (hw : HasWeakGradient univ u Du) (hu : Integrable u)
    (hDu : ∀ j, Integrable (fun z => Du z j)) {T T' : ℝ} (hT : 0 < T) (hTT : T ≤ T')
    (h1 : ∀ j, Integrable (fun z => |u z| * ∫ y, euclideanHeatKernel (4 * T') (z - y) * |G y j|))
    (h2 : ∀ j, Integrable (fun z => |Du z j| *
      ∫ y, euclideanHeatKernel (4 * T') (z - y) * |G y j|))
    (hX : Integrable (fun p : ℝ × Vec 2 => |heatSmooth (max T p.1 / 2) u p.2| *
      ∑ j, |heatGradConv (max T p.1 / 2) j (fun y => G y j) p.2|)
      ((volume.restrict (Ioi T)).prod volume)) :
    Integrable (fun z => u z * (heatSmooth T φ z - heatSmooth T' φ z)) ∧
      ∫ z, u z * (heatSmooth T φ z - heatSmooth T' φ z) =
        ∫ t in Ioc T T', ∫ z, ∑ j, Du z j * heatSmooth t (fun y => G y j) z ∧
      |∫ z, u z * (heatSmooth T φ z - heatSmooth T' φ z)| ≤
        ∫ p, |heatSmooth (max T p.1 / 2) u p.2| *
          ∑ j, |heatGradConv (max T p.1 / 2) j (fun y => G y j) p.2|
          ∂((volume.restrict (Ioi T)).prod volume) := by
  have hT' : 0 < T' := hT.trans_le hTT
  have h1' : ∀ j, Integrable (fun z => |u z| *
      ∫ y, euclideanHeatKernel (2 * T') (z - y) * |G y j|) := fun j =>
    integrable_mul_heatSmooth_absGrad_of_le H hu.1 (by positivity) (by linarith) j (h1 j)
  have h2' : ∀ j, Integrable (fun z => |Du z j| *
      ∫ y, euclideanHeatKernel (2 * T') (z - y) * |G y j|) := fun j =>
    integrable_mul_heatSmooth_absGrad_of_le H (hDu j).1 (by positivity) (by linarith) j (h2 j)
  obtain ⟨hint, heq⟩ := integral_mul_heatSmooth_sub_eq H hw hu hDu hT hTT h1' h2'
  rw [intervalIntegral.integral_of_le hTT] at heq
  refine ⟨hint, heq, ?_⟩
  rw [heq]
  set Xf : ℝ × Vec 2 → ℝ := fun p => |heatSmooth (max T p.1 / 2) u p.2| *
    ∑ j, |heatGradConv (max T p.1 / 2) j (fun y => G y j) p.2| with hXf
  have hXf0 : ∀ p, 0 ≤ Xf p := fun p =>
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hWm := measurable_heatSmooth_of_aestronglyMeasurable hu.1
  have hpt : ∀ᵐ t ∂(volume.restrict (Ioc T T')),
      ‖∫ z, ∑ j, Du z j * heatSmooth t (fun y => G y j) z‖ ≤ ∫ y, Xf (t, y) := by
    have hae := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioi_self : Ioc T T' ⊆ Ioi T)
      hX.prod_right_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hae] with t ht hXt
    have ht0 : 0 < t := hT.trans ht.1
    have hmax : max T t = t := max_eq_right ht.1.le
    have htI : t ∈ Icc T T' := ⟨ht.1.le, ht.2⟩
    simp only [hXf, hmax] at hXt ⊢
    have hs2 : ∀ j, Integrable (fun z => Du z j * heatSmooth t (fun y => G y j) z) := fun j =>
      ((h2' j).const_mul ((2 * T' / T) ^ (((2 : ℕ) : ℝ) / 2))).mono'
        ((hDu j).1.mul (H.continuous_heatSmooth_grad ht0 j).aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          calc |Du z j| * |heatSmooth t (fun y => G y j) z|
              ≤ |Du z j| * ((2 * T' / T) ^ (((2 : ℕ) : ℝ) / 2) *
                ∫ y, euclideanHeatKernel (2 * T') (z - y) * |G y j|) :=
                mul_le_mul_of_nonneg_left (abs_heatSmooth_grad_le H hT htI j z) (abs_nonneg _)
            _ = _ := by ring)
    have hb : ∀ j, Integrable (fun y => heatSmooth (t / 2) u y *
        heatGradConv (t / 2) j (fun y => G y j) y) := fun j =>
      hXt.mono' ((hWm.comp (f := fun y : Vec 2 => (t / 2, y))
        (by fun_prop)).aestronglyMeasurable.mul
        ((stronglyMeasurable_heatGradConv H j).comp_measurable
          (measurable_const.prodMk measurable_id :
            Measurable fun y : Vec 2 => (t / 2, y))).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
            (f := fun i => |heatGradConv (t / 2) i (fun y => G y i) y|)
            (fun i _ => abs_nonneg _) (Finset.mem_univ j)) (abs_nonneg _))
    have heach : ∀ j, ∫ z, Du z j * heatSmooth t (fun y => G y j) z =
        -∫ y, heatSmooth (t / 2) u y * heatGradConv (t / 2) j (fun y => G y j) y := fun j => by
      have h3 := integrable_mul_heatSmooth_absGrad_of_le H hu.1
        (by positivity : 0 < t / 2 + t) (by linarith [ht.2] : 2 * (t / 2 + t) ≤ 4 * T') j (h1 j)
      have e1 := integral_mul_heatGradConv_eq H hw hu hDu hT htI j (h1' j) (h2' j)
      rw [integral_mul_heatGradConv_eq_half H hu ht0 j h3] at e1
      linarith
    rw [integral_finsetSum _ fun j _ => hs2 j, Real.norm_eq_abs]
    simp only [heach]
    calc |∑ j, -∫ y, heatSmooth (t / 2) u y * heatGradConv (t / 2) j (fun y => G y j) y|
        ≤ ∑ j, |∫ y, heatSmooth (t / 2) u y * heatGradConv (t / 2) j (fun y => G y j) y| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp only [abs_neg]))
      _ ≤ ∑ j, ∫ y, |heatSmooth (t / 2) u y * heatGradConv (t / 2) j (fun y => G y j) y| :=
          Finset.sum_le_sum fun j _ => abs_integral_le_integral_abs
      _ = ∫ y, ∑ j, |heatSmooth (t / 2) u y * heatGradConv (t / 2) j (fun y => G y j) y| :=
          (integral_finsetSum _ fun j _ => (hb j).abs).symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun y => by
          simp only [abs_mul, Finset.mul_sum])
  have hXl := hX.integral_prod_left
  calc |∫ t in Ioc T T', ∫ z, ∑ j, Du z j * heatSmooth t (fun y => G y j) z|
      = ‖∫ t in Ioc T T', ∫ z, ∑ j, Du z j * heatSmooth t (fun y => G y j) z‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Ioc T T', ∫ y, Xf (t, y) :=
        norm_integral_le_of_norm_le
          (hXl.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)) hpt
    _ ≤ ∫ t in Ioi T, ∫ y, Xf (t, y) :=
        setIntegral_mono_set hXl (Eventually.of_forall fun t => integral_nonneg fun y => hXf0 _)
          Ioc_subset_Ioi_self.eventuallyLE
    _ = ∫ p, Xf p ∂((volume.restrict (Ioi T)).prod volume) := (integral_prod Xf hX).symm

/-! ## The limit `T' → ∞` (filled gap) -/

/-- **The limit `T' → ∞` of the identity.** Filled gap (E-4.28-f, qa-368f): the print integrates
the identity up to `t = ∞` (AKM.txt 12108–12116 and 12156) without saying why `∫ u (φ ∗ Φ(T'))`
vanishes as `T' → ∞`. Along `T' = 4ⁿ T`: mass zero gives
`∫ u (φ ∗ Φ(T')) = ∫ u(z) ((φ ∗ Φ(T'))(z) − (φ ∗ Φ(T'))(x)) dz`, (4.133)
(`HeatCalculusData.abs_heatAverage_sub_le`) bounds it by `∫ |u(z)||z − x| S_n(z) dz` with the
segment average `S_n` of `|∇φ ∗ Φ_{√T'}|`, which is `O_s(C₀ T'^{-1/2})` by (4.2) at the scale
`√T'` (`Corrector.osBound_segmentGrad`); Lemma A.4 in `z` and on `ℕ`
(`osBound_tsum_nat_of_summable_scale`, scales `∝ 2⁻ⁿ`) make the bounds almost surely summable,
so they tend to `0`. -/
theorem ae_tendsto_integral_mul_heatSmooth [IsProbabilityMeasure P] (hΛ : 1 ≤ Λ)
    (φ : Corrector P e) {s C₀ : ℝ} (hs : 1 ≤ s) (hG : GradBound φ s C₀) {u : Vec 2 → ℝ}
    (hu : Integrable u) (hu0 : ∫ z, u z = 0) {x : Vec 2}
    (hm : Integrable (fun z => euclideanNorm (z - x) * |u z|)) {T : ℝ} (hT : 1 ≤ T) :
    ∀ᵐ a ∂P, (∀ n : ℕ, Integrable (fun z => u z * heatSmooth (4 ^ n * T) (φ.potential a) z)) ∧
      Tendsto (fun n : ℕ => ∫ z, u z * heatSmooth (4 ^ n * T) (φ.potential a) z) atTop (𝓝 0) := by
  have hC₀ : 0 < C₀ := by
    have := (hG 0 1 le_rfl).2.2.2.1
    rwa [inv_one, mul_one] at this
  set v := hu.1.mk u with hvdef
  have hvm : Measurable v := hu.1.stronglyMeasurable_mk.measurable
  have hvu : u =ᵐ[volume] v := hu.1.ae_eq_mk
  set R : ℕ → ℝ := fun n => Real.sqrt (4 ^ n * T) with hRdef
  have hTn : ∀ n : ℕ, 1 ≤ (4 : ℝ) ^ n * T := fun n =>
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hT
  have hR : ∀ n, 1 ≤ R n := fun n => Real.one_le_sqrt.mpr (hTn n)
  have hR0 : ∀ n, 0 < R n := fun n => lt_of_lt_of_le one_pos (hR n)
  have hRsq : ∀ n, R n ^ 2 = 4 ^ n * T := fun n => Real.sq_sqrt (by linarith [hTn n])
  have hRinv : ∀ n, (R n)⁻¹ = (Real.sqrt T)⁻¹ * (1 / 2) ^ n := by
    intro n
    have h4 : Real.sqrt ((4 : ℝ) ^ n) = 2 ^ n := by
      rw [show (4 : ℝ) ^ n = (2 ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      exact Real.sqrt_sq (by positivity)
    simp only [hRdef]
    rw [Real.sqrt_mul (by positivity), h4, mul_inv, one_div, inv_pow]
    ring
  set M := ∫ z, euclideanNorm (z - x) * |u z| with hMdef
  have hM : 0 ≤ M := integral_nonneg fun z => mul_nonneg (euclideanNorm_nonneg _) (abs_nonneg _)
  have hnx : Measurable (fun z : Vec 2 => euclideanNorm (z - x)) :=
    (continuous_euclideanNorm.comp (continuous_id.sub continuous_const)).measurable
  have hmv : Integrable (fun z => |v z| * euclideanNorm (z - x)) :=
    hm.congr (by filter_upwards [hvu] with z hz; rw [hz, mul_comm])
  have hmvi : ∫ z, |v z| * euclideanNorm (z - x) = M :=
    integral_congr_ae (by filter_upwards [hvu] with z hz; rw [hz, mul_comm])
  set X : ℕ → Vec 2 → CoefficientField 2 Λ → ℝ := fun n z a =>
    |v z| * euclideanNorm (z - x) * φ.segmentGrad (R n) x z a with hXdef
  set θ : ℕ → Vec 2 → ℝ := fun n z =>
    (|v z| * euclideanNorm (z - x) + euclideanHeatKernel 1 z) * (C₀ * (R n)⁻¹) with hθdef
  have hXm : ∀ n, Measurable (Function.uncurry (X n)) := fun n =>
    ((hvm.abs.comp measurable_fst).mul (hnx.comp measurable_fst)).mul
      (φ.measurable_segmentGrad (R n) x)
  have hX0 : ∀ n z a, 0 ≤ X n z a := fun n z a =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (euclideanNorm_nonneg _)) (φ.segmentGrad_nonneg _ _ _ _)
  have hX : ∀ n z, OsBound P (X n z) s (θ n z) := by
    intro n z
    have hS := φ.osBound_segmentGrad hs (fun z' => (hG z' (R n) (hR n)).2.osBound_of_measurable
      (measurable_euclideanNorm_integral_heatKernel_grad φ z' _)) x z
    refine (hS.const_mul (add_pos_of_nonneg_of_pos (mul_nonneg (abs_nonneg _)
      (euclideanNorm_nonneg _)) (euclideanHeatKernel_pos one_pos z))).of_le
      ((hXm n).comp (f := fun a : CoefficientField 2 Λ => (z, a)) (by fun_prop)) fun a => ?_
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (euclideanHeatKernel_nonneg zero_le_one z))
      (φ.segmentGrad_nonneg _ _ _ _)
  have hθm : ∀ n, Measurable (θ n) := fun n =>
    ((hvm.abs.mul hnx).add (measurable_euclideanHeatKernel 1)).mul_const _
  have hθi : ∀ n, Integrable (θ n) := fun n =>
    (hmv.add (integrable_euclideanHeatKernel one_pos)).mul_const _
  have hθint : ∀ n, ∫ z, θ n z = (M + 1) * (C₀ * (R n)⁻¹) := fun n => by
    simp only [hθdef]
    rw [integral_mul_const, integral_add hmv (integrable_euclideanHeatKernel one_pos), hmvi,
      integral_euclideanHeatKernel one_pos]
  have hθpos : ∀ n, 0 < ∫ z, θ n z := fun n => by
    rw [hθint]
    have := hR0 n
    positivity
  have hA4 := fun n => osBound_integral (P := P) (μ := volume) hs (hXm n) (hX0 n) (hθm n)
    (hθi n) (hθpos n) (hX n)
  have hsum : Summable (fun n : ℕ => ∫ z, θ n z) := by
    simp only [hθint, hRinv]
    have := (summable_geometric_two).mul_left ((M + 1) * (C₀ * (Real.sqrt T)⁻¹))
    refine this.congr fun n => ?_
    ring
  obtain ⟨hYsum, -⟩ := WhiteNoise.osBound_tsum_nat_of_summable_scale hs
    (fun n a => integral_nonneg fun z => hX0 n z a) hsum fun n => (hA4 n).2
  filter_upwards [φ.ae_heatCalculusData hΛ, ae_all_iff.mpr fun n => (hA4 n).1, hYsum]
    with a H hint hY
  have key : ∀ n : ℕ, Integrable (fun z => u z * heatSmooth (4 ^ n * T) (φ.potential a) z) ∧
      ‖∫ z, u z * heatSmooth (4 ^ n * T) (φ.potential a) z‖ ≤ ∫ z, X n z a := by
    intro n
    set F := heatSmooth (4 ^ n * T) (φ.potential a) with hF
    have hFc : Continuous F := (H.differentiable_heatSmooth (by linarith [hTn n])).continuous
    have hdiff : ∀ z, |F z - F x| ≤ euclideanNorm (z - x) * φ.segmentGrad (R n) x z a := by
      intro z
      have h := H.abs_heatAverage_sub_le (hR0 n) x z
      rw [integral_heatKernel_mul_eq_heatSmooth, integral_heatKernel_mul_eq_heatSmooth,
        hRsq] at h
      exact h
    have hi1 : Integrable (fun z => u z * (F z - F x)) :=
      (hint n).mono' (hu.1.mul (hFc.sub continuous_const).aestronglyMeasurable)
        (by
          filter_upwards [hvu] with z hz
          rw [Real.norm_eq_abs, abs_mul]
          simp only [hXdef]
          rw [hz, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hdiff z) (abs_nonneg _))
    have hsplit : (fun z => u z * F z) = fun z => u z * (F z - F x) + F x * u z := by
      funext z
      ring
    refine ⟨by rw [hsplit]; exact hi1.add (hu.const_mul _), ?_⟩
    rw [hsplit, integral_add hi1 (hu.const_mul _), integral_const_mul, hu0, mul_zero, add_zero]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hi1.norm (hint n) ?_)
    filter_upwards [hvu] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    simp only [hXdef]
    rw [hz, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hdiff z) (abs_nonneg _)
  exact ⟨fun n => (key n).1, squeeze_zero_norm (fun n => (key n).2) hY.tendsto_atTop_zero⟩

/-- **`∫ u (φ ∗ Φ(T₀))` is almost surely defined and a.s. measurable** for `0 < T₀ ≤ T`, `T ≥ 1`:
`u (φ ∗ Φ(T₀)) = u (φ ∗ Φ(T₀) − φ ∗ Φ(T)) + u (φ ∗ Φ(T))`, and
`∫ u (φ ∗ Φ(T₀)) = lim_n ∫_{T₀}^{4ⁿT} ∫ ∇u · (Φ(t) ∗ ∇φ) dt` almost surely (the identity of
`Remark428Heat` and `ae_tendsto_integral_mul_heatSmooth`), a limit of measurable functions. -/
theorem integrable_aemeasurable_integral_mul_heatSmooth [IsProbabilityMeasure P] (hΛ : 1 ≤ Λ)
    (φ : Corrector P e) {s C₀ : ℝ} (hs : 1 ≤ s) (hG : GradBound φ s C₀) {u : Vec 2 → ℝ}
    {Du : Vec 2 → Vec 2} (hw : HasWeakGradient univ u Du) (hu : Integrable u)
    (hDu : ∀ j, Integrable (fun z => Du z j)) (hu0 : ∫ z, u z = 0) {x : Vec 2}
    (hm : Integrable (fun z => euclideanNorm (z - x) * |u z|)) {T₀ T : ℝ} (hT₀ : 0 < T₀)
    (hT : 1 ≤ T) (hT₀T : T₀ ≤ T)
    (hh : ∀ᵐ a ∂P, ∀ n : ℕ, ∀ j : Fin 2,
      Integrable (fun z => |u z| * ∫ y, euclideanHeatKernel (4 ^ n * T) (z - y) * |φ.grad a y j|) ∧
      Integrable (fun z => |Du z j| *
        ∫ y, euclideanHeatKernel (4 ^ n * T) (z - y) * |φ.grad a y j|)) :
    (∀ᵐ a ∂P, Integrable (fun z => u z * heatSmooth T₀ (φ.potential a) z)) ∧
      AEMeasurable (fun a => ∫ z, u z * heatSmooth T₀ (φ.potential a) z) P := by
  have hDv' : ∀ j : Fin 2, ∃ v : Vec 2 → ℝ, Measurable v ∧ (fun z => Du z j) =ᵐ[volume] v :=
    fun j => ⟨_, (hDu j).1.stronglyMeasurable_mk.measurable, (hDu j).1.ae_eq_mk⟩
  choose Dv hDvm hDv using hDv'
  set K : ℕ → CoefficientField 2 Λ → ℝ := fun n a =>
    ∫ t in Ioc T₀ (4 ^ n * T), ∫ z, ∑ j, Dv j z * heatSmooth t (fun y => φ.grad a y j) z
    with hKdef
  have hKm : ∀ n, Measurable (K n) := by
    intro n
    have h1 : Measurable (fun q : (CoefficientField 2 Λ × ℝ) × Vec 2 =>
        ∑ j, Dv j q.2 * heatSmooth q.1.2 (fun y => φ.grad q.1.1 y j) q.2) :=
      Finset.measurable_sum _ fun j _ => ((hDvm j).comp
        (f := fun q : (CoefficientField 2 Λ × ℝ) × Vec 2 => q.2) (by fun_prop)).mul
        ((measurable_heatSmooth_grad φ j).comp
          (f := fun q : (CoefficientField 2 Λ × ℝ) × Vec 2 => (q.1.1, q.1.2, q.2)) (by fun_prop))
    have h2 := (h1.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Vec 2)))).measurable
    exact (h2.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc T₀ (4 ^ n * T)))).measurable
  have hTn : ∀ n : ℕ, T ≤ (4 : ℝ) ^ n * T := fun n =>
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  have hpath : ∀ᵐ a ∂P, Integrable (fun z => u z * heatSmooth T₀ (φ.potential a) z) ∧
      Tendsto (fun n => K n a) atTop
        (𝓝 (∫ z, u z * heatSmooth T₀ (φ.potential a) z)) := by
    filter_upwards [φ.ae_heatCalculusData hΛ, hh,
      ae_tendsto_integral_mul_heatSmooth hΛ φ hs hG hu hu0 hm hT] with a H hha hlim
    have hid : ∀ n : ℕ, Integrable (fun z => u z * (heatSmooth T₀ (φ.potential a) z -
        heatSmooth (4 ^ n * T) (φ.potential a) z)) ∧
        ∫ z, u z * (heatSmooth T₀ (φ.potential a) z -
          heatSmooth (4 ^ n * T) (φ.potential a) z) = K n a := by
      intro n
      have e4 : (4 : ℝ) ^ (n + 1) * T = 2 * (2 * (4 ^ n * T)) := by ring
      have hTn0 : 0 < 2 * ((4 : ℝ) ^ n * T) := by linarith [hTn n]
      obtain ⟨hint, heq⟩ := integral_mul_heatSmooth_sub_eq H hw hu hDu hT₀
        (hT₀T.trans (hTn n))
        (fun j => integrable_mul_heatSmooth_absGrad_of_le H hu.1 hTn0 (le_of_eq e4.symm) j
          (hha (n + 1) j).1)
        (fun j => integrable_mul_heatSmooth_absGrad_of_le H (hDu j).1 hTn0 (le_of_eq e4.symm) j
          (hha (n + 1) j).2)
      refine ⟨hint, ?_⟩
      rw [heq, intervalIntegral.integral_of_le (hT₀T.trans (hTn n))]
      simp only [hKdef]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hDv] with z hz
      exact Finset.sum_congr rfl fun j _ => by rw [hz j]
    have hsplit : ∀ n : ℕ, (fun z => u z * heatSmooth T₀ (φ.potential a) z) =
        fun z => u z * (heatSmooth T₀ (φ.potential a) z -
          heatSmooth (4 ^ n * T) (φ.potential a) z) +
            u z * heatSmooth (4 ^ n * T) (φ.potential a) z := fun n => by
      funext z
      ring
    have hI : Integrable (fun z => u z * heatSmooth T₀ (φ.potential a) z) := by
      rw [hsplit 0]
      exact (hid 0).1.add (hlim.1 0)
    refine ⟨hI, ?_⟩
    have hKe : ∀ n, K n a = (∫ z, u z * heatSmooth T₀ (φ.potential a) z) -
        ∫ z, u z * heatSmooth (4 ^ n * T) (φ.potential a) z := fun n => by
      rw [← (hid n).2, hsplit n, integral_add (hid n).1 (hlim.1 n), add_sub_cancel_right]
    simp only [hKe]
    simpa using (tendsto_const_nhds (x := ∫ z, u z * heatSmooth T₀ (φ.potential a) z)).sub
      hlim.2
  exact ⟨hpath.mono fun a ha => ha.1, aemeasurable_of_tendsto_metrizable_ae'
    (fun n => (hKm n).aemeasurable) (hpath.mono fun a ha => ha.2)⟩

/-! ## The piece `t > T` (AKM.txt 12140–12176) -/

/-- **The piece `t > T`** (AKM.txt 12140–12176, printed route). Let `T ≥ 4`, `u ∈ L¹` with
`∫ u = 0`, `∫ |z − x||u| < ∞` and weak gradient `Du ∈ L¹`, (4.2) at every scale `≥ 1`
(`GradBound`, `s ≥ 1`), and the almost sure integrabilities of the identity at the times `4ⁿT`.
Then `u (φ ∗ Φ(T))` is almost surely integrable and

  `|∫ u (φ ∗ Φ(T))| ≤ O_s(32 C₀ (12 ∫ |z − x||u| + 1) · 2 T^{-1/2})`.

As printed: `∫ u (φ ∗ Φ(T)) = −∫_T^∞ ∫ w(t/2, y) ∑ⱼ (∂ⱼΦ(t/2) ∗ ∂ⱼφ)(y) dy dt` with
`w(t) = Φ(t) ∗ u`
(`abs_integral_mul_heatSmooth_sub_le_half` on `(T, 4ⁿT)` and the limit
`ae_tendsto_integral_mul_heatSmooth`), the inner factor `O_s(16 C₀ t⁻¹)` for each `j`
(`osBound_heatGradConv_half`, `t ≥ 4`), `‖w(t/2)‖_{L¹} ≤ 12 t^{-1/2} ∫ |z − x||u|` (the exercise
estimate in its `L¹` form, erratum E-4.28-f), and Lemma A.4 in `(t, y)` on `(T, ∞) × ℝ²` with the
weight of `integrable_pieceTwoWeight` (the term `Φ(1, y) t^{-1/2}` keeps it positive). -/
theorem aeOsBound_pieceTwo [IsProbabilityMeasure P] (hΛ : 1 ≤ Λ) (φ : Corrector P e)
    {s C₀ : ℝ} (hs : 1 ≤ s) (hG : GradBound φ s C₀) {u : Vec 2 → ℝ} {Du : Vec 2 → Vec 2}
    (hw : HasWeakGradient univ u Du) (hu : Integrable u)
    (hDu : ∀ j, Integrable (fun z => Du z j)) (hu0 : ∫ z, u z = 0) {x : Vec 2}
    (hm : Integrable (fun z => euclideanNorm (z - x) * |u z|)) {T : ℝ} (hT : 4 ≤ T)
    (hh : ∀ᵐ a ∂P, ∀ n : ℕ, ∀ j : Fin 2,
      Integrable (fun z => |u z| * ∫ y, euclideanHeatKernel (4 ^ n * T) (z - y) * |φ.grad a y j|) ∧
      Integrable (fun z => |Du z j| *
        ∫ y, euclideanHeatKernel (4 ^ n * T) (z - y) * |φ.grad a y j|)) :
    (∀ᵐ a ∂P, Integrable (fun z => u z * heatSmooth T (φ.potential a) z)) ∧
      AEOsBound P (fun a => |∫ z, u z * heatSmooth T (φ.potential a) z|) s
        (32 * C₀ * (12 * (∫ z, euclideanNorm (z - x) * |u z|) + 1) * (2 / Real.sqrt T)) := by
  have hT0 : 0 < T := by linarith
  have hC₀ : 0 < C₀ := by
    have := (hG 0 1 le_rfl).2.2.2.1
    rwa [inv_one, mul_one] at this
  set μ : Measure (ℝ × Vec 2) := (volume.restrict (Ioi T)).prod volume with hμ
  set X : ℝ × Vec 2 → CoefficientField 2 Λ → ℝ := fun p a =>
    |heatSmooth (max T p.1 / 2) u p.2| *
      ∑ j, |heatGradConv (max T p.1 / 2) j (fun y => φ.grad a y j) p.2| with hXdef
  set θ : ℝ × Vec 2 → ℝ := fun p => 32 * C₀ / max T p.1 *
    (|heatSmooth (max T p.1 / 2) u p.2| + euclideanHeatKernel 1 p.2 / Real.sqrt (max T p.1))
    with hθdef
  obtain ⟨hθi, hθle⟩ := integrable_pieceTwoWeight hu hu0 hm hT0 hC₀ (x := x)
  have hmx : Measurable (fun p : ℝ × Vec 2 => max T p.1) := measurable_const.max measurable_fst
  have hWm : Measurable (fun p : ℝ × Vec 2 => heatSmooth (max T p.1 / 2) u p.2) :=
    (measurable_heatSmooth_of_aestronglyMeasurable hu.1).comp
      (f := fun p : ℝ × Vec 2 => (max T p.1 / 2, p.2)) ((hmx.div_const 2).prodMk measurable_snd)
  have hθm : Measurable θ :=
    ((measurable_const.div hmx).mul (hWm.abs.add
      (((measurable_euclideanHeatKernel 1).comp measurable_snd).div
        (Real.continuous_sqrt.measurable.comp hmx))))
  have hθpos' : ∀ p, 0 < θ p := fun p => by
    have h1 : 0 < max T p.1 := lt_of_lt_of_le hT0 (le_max_left _ _)
    have h2 := euclideanHeatKernel_pos (d := 2) one_pos p.2
    have h3 : 0 < Real.sqrt (max T p.1) := Real.sqrt_pos.mpr h1
    exact mul_pos (div_pos (mul_pos (by norm_num) hC₀) h1)
      (add_pos_of_nonneg_of_pos (abs_nonneg _) (div_pos h2 h3))
  have hθpos : 0 < ∫ p, θ p ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun p => (hθpos' p).le) hθi,
      show Function.support θ = univ from eq_univ_of_forall fun p => (hθpos' p).ne',
      ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
    exact ENNReal.mul_pos (isOpen_Ioi.measure_pos volume nonempty_Ioi).ne'
      (isOpen_univ.measure_pos volume univ_nonempty).ne'
  have hXm : Measurable (Function.uncurry X) := by
    show Measurable (fun q : (ℝ × Vec 2) × CoefficientField 2 Λ =>
      |heatSmooth (max T q.1.1 / 2) u q.1.2| *
      ∑ j, |heatGradConv (max T q.1.1 / 2) j (fun y => φ.grad q.2 y j) q.1.2|)
    refine (hWm.comp (f := fun q : (ℝ × Vec 2) × CoefficientField 2 Λ => q.1)
      measurable_fst).abs.mul (Finset.measurable_sum _ fun j _ => ?_)
    exact ((measurable_heatGradConv_grad φ j).comp
      (f := fun q : (ℝ × Vec 2) × CoefficientField 2 Λ => (q.2, max T q.1.1 / 2, q.1.2))
      (by fun_prop)).abs
  have hX0 : ∀ p a, 0 ≤ X p a := fun p a =>
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ => abs_nonneg _)
  have hX : ∀ p, OsBound P (X p) s (θ p) := by
    intro p
    have h1 : 0 < max T p.1 := lt_of_lt_of_le hT0 (le_max_left _ _)
    have h4 : 4 ≤ max T p.1 := hT.trans (le_max_left _ _)
    have hS : OsBound P (fun a => ∑ j, |heatGradConv (max T p.1 / 2) j
        (fun y => φ.grad a y j) p.2|) s (16 * C₀ / max T p.1 + 16 * C₀ / max T p.1) := by
      simp only [Fin.sum_univ_two]
      exact osBound_add (osBound_heatGradConv_half hΛ φ hs hG h4 0 p.2)
        (osBound_heatGradConv_half hΛ φ hs hG h4 1 p.2) hs
    have hc : 0 < |heatSmooth (max T p.1 / 2) u p.2| +
        euclideanHeatKernel 1 p.2 / Real.sqrt (max T p.1) :=
      add_pos_of_nonneg_of_pos (abs_nonneg _)
        (div_pos (euclideanHeatKernel_pos one_pos _) (Real.sqrt_pos.mpr h1))
    refine ((hS.const_mul hc).of_le (hXm.comp (f := fun a : CoefficientField 2 Λ => (p, a))
      (by fun_prop)) fun a => mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (div_nonneg (euclideanHeatKernel_nonneg zero_le_one _)
          (Real.sqrt_nonneg _)))
        (Finset.sum_nonneg fun j _ => abs_nonneg _)).mono_scale (le_of_eq ?_)
    simp only [hθdef]
    ring
  obtain ⟨hae, hY⟩ := osBound_integral (P := P) (μ := μ) hs hXm hX0 hθm hθi hθpos hX
  have hT1 : (1 : ℝ) ≤ T := by linarith
  obtain ⟨hI, hAM⟩ := integrable_aemeasurable_integral_mul_heatSmooth hΛ φ hs hG hw hu hDu hu0
    hm hT0 hT1 le_rfl hh
  have hbound : ∀ᵐ a ∂P, |∫ z, u z * heatSmooth T (φ.potential a) z| ≤ ∫ p, X p a ∂μ := by
    filter_upwards [φ.ae_heatCalculusData hΛ, hh, hae,
      ae_tendsto_integral_mul_heatSmooth hΛ φ hs hG hu hu0 hm hT1, hI] with a H hha hXa hlim hIa
    have hn : ∀ n : ℕ, |∫ z, u z * heatSmooth T (φ.potential a) z| ≤
        (∫ p, X p a ∂μ) + |∫ z, u z * heatSmooth (4 ^ n * T) (φ.potential a) z| := by
      intro n
      have hTn : T ≤ (4 : ℝ) ^ n * T :=
        le_mul_of_one_le_left hT0.le (one_le_pow₀ (by norm_num))
      have e4 : (4 : ℝ) ^ (n + 1) * T = 4 * (4 ^ n * T) := by ring
      obtain ⟨hint, -, hle⟩ := abs_integral_mul_heatSmooth_sub_le_half H hw hu hDu hT0 hTn
        (fun j => by rw [← e4]; exact (hha (n + 1) j).1)
        (fun j => by rw [← e4]; exact (hha (n + 1) j).2) hXa
      have hsplit : (fun z => u z * heatSmooth T (φ.potential a) z) =
          fun z => u z * (heatSmooth T (φ.potential a) z -
            heatSmooth (4 ^ n * T) (φ.potential a) z) +
              u z * heatSmooth (4 ^ n * T) (φ.potential a) z := by
        funext z
        ring
      rw [hsplit, integral_add hint (hlim.1 n)]
      exact (abs_add_le _ _).trans (add_le_add hle le_rfl)
    have ht : Tendsto (fun n : ℕ => (∫ p, X p a ∂μ) +
        |∫ z, u z * heatSmooth (4 ^ n * T) (φ.potential a) z|) atTop
        (𝓝 ((∫ p, X p a ∂μ) + 0)) := by
      have := hlim.2.abs
      rw [abs_zero] at this
      exact tendsto_const_nhds.add this
    rw [add_zero] at ht
    exact ge_of_tendsto' ht hn
  refine ⟨hI, (AEOsBound.of_le_ae ⟨hY.1.aemeasurable, hY.2⟩
    (continuous_abs.measurable.comp_aemeasurable hAM) hbound).mono_scale hθle⟩

/-! ## The pieces `t ∈ (1, T)` and `t > T` for `g = f_r(x − ·) − Φ_{x,r}` -/

/-- **The pieces `t ∈ (1, T)` and `t > T` of (4.169)** for `g = f_r(x − ·) − Φ_{x,r}`
(`kernelDiff`), `T = max(r², 4)`, the correctors of `S` and (4.2) with the constant `C₀`
(`exists_gradBound`): `g (φ_e ∗ Φ(1))` is almost surely integrable and

  `|∫ g (φ_e ∗ Φ(1))| ≤ O_s(C₀ (4 (‖∇f‖_{L¹} + 9) + 64 (12 (∫ |y||f| + 4) + 1)))`,

from `∫ g (F₁ − F_T)` (`aeOsBound_pieceOne`, `ρ = r⁻¹`, `√T ≤ 2r`,
`‖∂ᵢg‖_{L¹} ≤ r⁻¹(‖∂ᵢf‖_{L¹} + 4)`)
and `∫ g F_T` (`aeOsBound_pieceTwo`, `∫ |z − x||g| ≤ r (∫ |y||f| + 4)`, `T^{-1/2} ≤ r⁻¹`). The
almost sure integrabilities come from `exists_absGradBound` and Lemma A.4
(`ae_integrable_mul_heatSmooth_absGrad`), for the identity of `Remark428Heat` (filled gap
E-4.28-f).

Filled gap (E-4.28-f, qa-368c, lc-chk2): the inner factor ∫∇Φ(t/2, x − y)·∇φ_e(x) dx of AKM 12160
is not justified in print; (4.2) holds only at scales ⩾ 1 (AKM 8250), and we bound the factor
through ∇Φ(t/2) = ∇Φ(t/4) ∗ Φ(t/4) and (4.2) at scale √(t/4), valid for t ⩾ 4. The time integral
is therefore split at T = max(r², 4) ∈ [r², 4r²] instead of r². The window (r², T), which is
nonempty only for r < 2, is bounded by the printed step of the piece t < r² (AKM 12118-12138),
with ∫_1^T t^{-1/2} dt ⩽ 2√T ⩽ 4r. -/
theorem aeOsBound_kernelDiff_heatSmooth_one (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) (he : euclideanNorm e < 1) {s C₀ : ℝ} (hs : 1 ≤ s)
    (hG : GradBound (S.corrector e) s C₀) {f : Vec 2 → ℝ} {g : List (Fin 2) → Vec 2 → ℝ}
    (hw : HasWeakGradient univ f (fun y i => g [i] y)) (hf : Integrable f)
    (hf1 : ∫ y, f y = 1) (hg : ∀ i : Fin 2, Integrable (g [i]))
    (hm : Integrable (fun y => euclideanNorm y * |f y|)) {r : ℝ} (hr : 1 ≤ r) (x : Vec 2) :
    (∀ᵐ a ∂P, Integrable (fun z =>
        kernelDiff f r x z * heatSmooth 1 ((S.corrector e).potential a) z)) ∧
      AEOsBound P (fun a => |∫ z,
          kernelDiff f r x z * heatSmooth 1 ((S.corrector e).potential a) z|) s
        (C₀ * (4 * ((∑ i : Fin 2, ∫ y, |g [i] y|) + 9) +
          64 * (12 * ((∫ y, euclideanNorm y * |f y|) + 4) + 1))) := by
  have := hP.1
  have hr0 : 0 < r := by linarith
  have hC₀ : 0 < C₀ := by
    have := (hG 0 1 le_rfl).2.2.2.1
    rwa [inv_one, mul_one] at this
  set φ := S.corrector e with hφ
  set T : ℝ := max (r ^ 2) 4 with hTdef
  have hT4 : 4 ≤ T := le_max_right _ _
  have hT1 : 1 ≤ T := by linarith
  have hsqT : Real.sqrt T ≤ 2 * r := by
    rw [show 2 * r = Real.sqrt ((2 * r) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_le_sqrt (max_le (by nlinarith) (by nlinarith))
  have hrsq : r ≤ Real.sqrt T := by
    rw [show r = Real.sqrt (r ^ 2) from (Real.sqrt_sq hr0.le).symm]
    exact Real.sqrt_le_sqrt (le_max_left _ _)
  have hwu := hasWeakGradient_kernelDiff hw hr0 x
  have hu := integrable_kernelDiff hf hr0 x
  have hDu : ∀ j, Integrable (fun z => kernelDiffGrad g r x z j) := fun j =>
    (integral_abs_kernelDiffGrad_le hg hr0 x j).1
  have hu0 := integral_kernelDiff hf hf1 hr0 x
  obtain ⟨hmu, hMle⟩ := integral_moment_kernelDiff_le hf hm hr0 x
  obtain ⟨σ, C₁, hσ, -, hB⟩ := exists_absGradBound hΛ
  have hint : ∀ {v : Vec 2 → ℝ}, Integrable v → ∀ τ : ℝ, 1 ≤ τ → ∀ j : Fin 2, ∀ᵐ a ∂P,
      Integrable (fun z => |v z| * ∫ y, euclideanHeatKernel τ (z - y) * |φ.grad a y j|) :=
    fun hv τ hτ j => ae_integrable_mul_heatSmooth_absGrad φ hσ (by linarith)
      (fun z => hB P hP S e he τ hτ z j) hv
  have hh : ∀ᵐ a ∂P, ∀ n : ℕ, ∀ j : Fin 2,
      Integrable (fun z => |kernelDiff f r x z| *
        ∫ y, euclideanHeatKernel (4 ^ n * T) (z - y) * |φ.grad a y j|) ∧
      Integrable (fun z => |kernelDiffGrad g r x z j| *
        ∫ y, euclideanHeatKernel (4 ^ n * T) (z - y) * |φ.grad a y j|) := by
    refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun j => ?_
    have hτ : (1 : ℝ) ≤ 4 ^ n * T :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hT1
    filter_upwards [hint hu _ hτ j, hint (hDu j) _ hτ j] with a h1 h2
    exact ⟨h1, h2⟩
  have hh1 : ∀ᵐ a ∂P, ∀ j : Fin 2,
      Integrable (fun z => |kernelDiff f r x z| *
        ∫ y, euclideanHeatKernel (2 * T) (z - y) * |φ.grad a y j|) ∧
      Integrable (fun z => |kernelDiffGrad g r x z j| *
        ∫ y, euclideanHeatKernel (2 * T) (z - y) * |φ.grad a y j|) := by
    refine ae_all_iff.mpr fun j => ?_
    filter_upwards [hint hu (2 * T) (by linarith) j, hint (hDu j) (2 * T) (by linarith) j]
      with a h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨hI1, hB1⟩ := aeOsBound_pieceOne hΛ.le φ hs hG hwu hu hDu (by linarith : 1 < T)
    (inv_pos.mpr hr0) hh1
  obtain ⟨hI2, hB2⟩ := aeOsBound_pieceTwo hΛ.le φ hs hG hwu hu hDu hu0 hmu hT4 hh
  obtain ⟨hI, hAM⟩ := integrable_aemeasurable_integral_mul_heatSmooth hΛ.le φ hs hG hwu hu hDu
    hu0 hmu one_pos hT1 hT1 hh
  refine ⟨hI, ?_⟩
  have hle : ∀ᵐ a ∂P, |∫ z, kernelDiff f r x z * heatSmooth 1 (φ.potential a) z| ≤
      |∫ z, kernelDiff f r x z * (heatSmooth 1 (φ.potential a) z - heatSmooth T (φ.potential a) z)|
        + |∫ z, kernelDiff f r x z * heatSmooth T (φ.potential a) z| := by
    filter_upwards [hI1, hI2] with a h1 h2
    have e : ∫ z, kernelDiff f r x z * heatSmooth 1 (φ.potential a) z =
        (∫ z, kernelDiff f r x z *
          (heatSmooth 1 (φ.potential a) z - heatSmooth T (φ.potential a) z)) +
        ∫ z, kernelDiff f r x z * heatSmooth T (φ.potential a) z := by
      rw [← integral_add h1 h2]
      congr 1
      funext z
      ring
    rw [e]
    exact abs_add_le _ _
  refine ((hB1.add hB2 hs).of_le_ae (continuous_abs.measurable.comp_aemeasurable hAM)
    hle).mono_scale ?_
  set Sg := ∑ i : Fin 2, ∫ y, |g [i] y| with hSg
  set m := ∫ y, euclideanNorm y * |f y| with hmdef
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun i _ => integral_nonneg fun y => abs_nonneg _
  have hm0 : 0 ≤ m := integral_nonneg fun y => mul_nonneg (euclideanNorm_nonneg _) (abs_nonneg _)
  have hA : (∑ j, ∫ z, |kernelDiffGrad g r x z j|) + r⁻¹ ≤ r⁻¹ * (Sg + 9) := by
    have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      (integral_abs_kernelDiffGrad_le hg hr0 x j).2
    simp only [Fin.sum_univ_two] at h ⊢
    rw [hSg, Fin.sum_univ_two]
    linarith
  have hsT : 0 < Real.sqrt T := lt_of_lt_of_le hr0 hrsq
  have h1 : 2 * C₀ * Real.sqrt T * ((∑ j, ∫ z, |kernelDiffGrad g r x z j|) + r⁻¹) ≤
      4 * C₀ * (Sg + 9) := by
    calc 2 * C₀ * Real.sqrt T * ((∑ j, ∫ z, |kernelDiffGrad g r x z j|) + r⁻¹)
        ≤ 2 * C₀ * (2 * r) * (r⁻¹ * (Sg + 9)) := by gcongr
      _ = 4 * C₀ * (Sg + 9) := by field_simp; norm_num
  have h2 : 32 * C₀ * (12 * (∫ z, euclideanNorm (z - x) * |kernelDiff f r x z|) + 1) *
      (2 / Real.sqrt T) ≤ 64 * C₀ * (12 * (m + 4) + 1) := by
    calc 32 * C₀ * (12 * (∫ z, euclideanNorm (z - x) * |kernelDiff f r x z|) + 1) *
          (2 / Real.sqrt T)
        ≤ 32 * C₀ * (12 * (r * (m + 4)) + 1) * (2 / r) := by gcongr
      _ = 64 * C₀ * (12 * (m + 4) + r⁻¹) := by field_simp; norm_num
      _ ≤ 64 * C₀ * (12 * (m + 4) + 1) := by
          gcongr
          exact inv_le_one_of_one_le₀ hr
  linarith

end Remark428

end QSH
