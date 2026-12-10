import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma97Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma92Of
import QuantitativeStochasticHomogenization.Ch04.Sec04.HeatKernelMass
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma68b
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianTestPairing
import QuantitativeStochasticHomogenization.Ch03.Sec03.TestMollification
import QuantitativeStochasticHomogenization.Ch03.Sec03.FirstOrderLiouvilleReduction
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakLocalization

/-!
# Lemma 9.7, Steps 2-4: library pieces

Armstrong–Kuusi–Mourrat, Lemma 9.7, AKM.txt 22165-22366. Step 1 ((9.32), (9.33)) is in
`Lemma97Of.lean`. This file has the pieces of Steps 2-4 that do not use the localization of
Lemma 9.3 in the integration variable:

* **Limits of stochastic bounds** (used for the series of Step 4 and for the sums over all of
  `rℤ^d` in Steps 2-3, which Lemma A.12 gives for finite sets only): if `X_n → Y` almost surely and
  `|X_n| ≤ O_s(θ)` for every `n`, then `|Y| ≤ O_s(θ)` (Fatou's lemma).
* **`L¹` bounds from local `L²` bounds with Gaussian weights**: the local bounds (9.14) of Lemma 9.3
  on the balls `B_{√t}(y)` give `‖∇P(t, x, ·) − ∇P_r(t, x, ·)‖_{L¹} ≤ C t^{-1/2} exp(-r²/(Ct))`;
  with (9.9) (`exists_lintegral_greenGradient_le`, from Proposition E.1) this is (9.36),
  `‖∇P_r(t, x, ·)‖_{L¹} ≤ C t^{-1/2}`, and its improvement in Step 3.
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

section Limits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Stochastic bounds pass to almost sure limits**: if `X_n → Y` almost surely, `Y` is measurable
and `|X_n| ≤ O_s(θ)` for every `n`, then `|Y| ≤ O_s(θ)`. Fatou's lemma for the integrand
`exp((θ⁻¹|X|)^s)` of (A.1). -/
theorem osBound_abs_of_tendsto {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} {s θ : ℝ} (hY : Measurable Y)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    (hX : ∀ n, OsBound P (fun ω => |X n ω|) s θ) :
    OsBound P (fun ω => |Y ω|) s θ := by
  obtain ⟨-, hs, hθ, -⟩ := hX 0
  set F : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (Real.exp ((θ⁻¹ * max v 0) ^ s)) with hF
  have hFc : Continuous F :=
    ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_id.max continuous_const)).rpow_const
        fun _ => Or.inr hs.le))
  refine ⟨hY.abs, hs, hθ, ?_⟩
  have hFX : ∀ n, AEMeasurable (fun ω => F |X n ω|) P := fun n =>
    (hFc.measurable.comp (hX n).1).aemeasurable
  calc ∫⁻ ω, F |Y ω| ∂P = ∫⁻ ω, liminf (fun n => F |X n ω|) atTop ∂P :=
        lintegral_congr_ae (hlim.mono fun ω h =>
          ((hFc.tendsto _).comp ((continuous_abs.tendsto _).comp h)).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ ω, F |X n ω| ∂P) atTop := lintegral_liminf_le' hFX
    _ ≤ 2 := Filter.liminf_le_of_frequently_le'
        (Frequently.of_forall fun n => (hX n).2.2.2)

/-- **Lemma A.12 over all of `ℤ^d`, for the absolute value**: let `X_k` (`k ∈ ℤ^d`) be
`F(□_{2R}(R k))`-measurable with `X_k = 𝒪_s(θ_k)`, let `I_N` be nonempty finite sets with
`∑_{k ∈ I_N} θ_k² ≤ S`, and let `∑_{k ∈ I_N} X_k → Y` almost surely. Then
`|Y| ≤ O_s(8^{1/s} 4 (2 · 4^d)^{1/2} S^{1/2})`. Lemma A.12 on each `I_N`, Lemma A.9
(`CenteredOsBound.osBound_abs`) and `osBound_abs_of_tendsto`; this is how the sums over all of
`rℤ^d` in Steps 2-3 (AKM.txt 22292-22339) are bounded. -/
theorem osBound_abs_of_tendsto_lattice_sum {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) {R : ℝ} (hR : 1 ≤ R) {X : LatticeIndex d → CoefficientField d Λ → ℝ}
    {s S : ℝ} {θ : LatticeIndex d → ℝ} (I : ℕ → Finset (LatticeIndex d)) (hI : ∀ N, (I N).Nonempty)
    (hXloc : ∀ k, Measurable[localSigma (cube (R • latticeShift k) (2 * R))] (X k))
    (hX : ∀ k, CenteredOsBound P (X k) s (θ k)) (hS : ∀ N, ∑ k ∈ I N, θ k ^ 2 ≤ S)
    {Y : CoefficientField d Λ → ℝ} (hY : Measurable Y)
    (hlim : ∀ᵐ a ∂P, Tendsto (fun N => ∑ k ∈ I N, X k a) atTop (𝓝 (Y a))) :
    OsBound P (fun a => |Y a|) s
      ((8 : ℝ) ^ s⁻¹ * (4 * (Real.sqrt (2 * 4 ^ d) * Real.sqrt S))) := by
  have : IsProbabilityMeasure P := hP.1
  refine osBound_abs_of_tendsto hY hlim fun N => ?_
  have h := (centeredOsBound_sum_of_localSigma_cube hP hR (I N) (hI N) (fun k _ => hXloc k)
    (fun k _ => hX k)).osBound_abs
  refine h.mono_scale ?_
  gcongr
  exact hS N

end Limits

section GradientL1

private theorem euclideanSq_nonneg_l (v : Vec d) : 0 ≤ euclideanSq v := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

private theorem measurable_euclideanNorm_comp' {f : Vec d → Vec d} (hf : Measurable f) :
    Measurable fun y => euclideanNorm (f y) := by
  unfold euclideanNorm euclideanSq dot
  exact (Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hf)).sqrt

/-- **`L¹` from normalized `L²` on the balls `B_{√t}(y)` with Gaussian weights**: if
`‖f‖_{L̲²(B_{√t}(y))} ≤ B exp(-(r² + |x - y|²)/(c t))` for every `y`, then
`∫ f ≤ B exp(-r²/(c t)) (π c t)^{d/2}`. Cauchy–Schwarz on each ball and the average over the
centres (`lintegral_le_of_ball_L2`), then the Gaussian integral. -/
theorem lintegral_le_of_normalizedLqNorm_le_gaussian {f : Vec d → ℝ≥0∞} (hf : Measurable f)
    {t c B r : ℝ} (ht : 0 < t) (hc : 0 < c) (hB : 0 ≤ B) (x : Vec d)
    (h : ∀ y, normalizedLqNorm (ball y (Real.sqrt t)) 2 f ≤
      ENNReal.ofReal (B * Real.exp (-(r ^ 2 + euclideanSq (x - y)) / (c * t)))) :
    ∫⁻ y, f y ≤
      ENNReal.ofReal (B * Real.exp (-(r ^ 2) / (c * t)) * (Real.pi * (c * t)) ^ ((d : ℝ) / 2)) := by
  set ρ := Real.sqrt t with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.2 ht
  set V := volume (ball (0 : Vec d) ρ) with hVdef
  have hV0 : V ≠ 0 := volume_ball_ne_zero' 0 hρ
  have hVt : V ≠ ⊤ := volume_ball_ne_top' 0 ρ
  have hA : ∀ y, (∫⁻ y' in ball y ρ, f y' ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      V ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (B * Real.exp (-(r ^ 2 + euclideanSq (x - y)) / (c * t))) := by
    intro y
    have hVy : volume (ball y ρ) = V := volume_ball_eq_of_radius y 0 hρ
    have e : (∫⁻ y' in ball y ρ, f y' ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
        V ^ (1 / 2 : ℝ) * normalizedLqNorm (ball y ρ) 2 f := by
      unfold normalizedLqNorm
      rw [hVy, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc,
        ENNReal.mul_inv_cancel hV0 hVt, one_mul]
    rw [e]
    exact mul_le_mul' le_rfl (h y)
  have key := lintegral_le_of_ball_L2 f hf hρ hA
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hVt), ← mul_assoc,
    ← ENNReal.rpow_add _ _ hV0 hVt, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    ENNReal.rpow_one] at key
  have h2 : ∫⁻ y, f y ≤
      ∫⁻ y, ENNReal.ofReal (B * Real.exp (-(r ^ 2 + euclideanSq (x - y)) / (c * t))) := by
    calc ∫⁻ y, f y = V⁻¹ * (V * ∫⁻ y, f y) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, one_mul]
      _ ≤ V⁻¹ * (V * ∫⁻ y, ENNReal.ofReal
            (B * Real.exp (-(r ^ 2 + euclideanSq (x - y)) / (c * t)))) := mul_le_mul' le_rfl key
      _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, one_mul]
  have hb : 0 < 1 / (c * t) := by positivity
  have hsplit : ∀ y, B * Real.exp (-(r ^ 2 + euclideanSq (x - y)) / (c * t)) =
      B * Real.exp (-(r ^ 2) / (c * t)) * Real.exp (-(1 / (c * t)) * euclideanSq (x - y)) := by
    intro y
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hint : Integrable fun y => B * Real.exp (-(r ^ 2) / (c * t)) *
      Real.exp (-(1 / (c * t)) * euclideanSq (x - y)) :=
    ((integrable_exp_neg_mul_euclideanSq hb).comp_sub_left x).const_mul _
  calc ∫⁻ y, f y
      ≤ ∫⁻ y, ENNReal.ofReal (B * Real.exp (-(r ^ 2 + euclideanSq (x - y)) / (c * t))) := h2
    _ = ∫⁻ y, ENNReal.ofReal (B * Real.exp (-(r ^ 2) / (c * t)) *
          Real.exp (-(1 / (c * t)) * euclideanSq (x - y))) :=
        lintegral_congr fun y => by rw [hsplit y]
    _ = ENNReal.ofReal (∫ y, B * Real.exp (-(r ^ 2) / (c * t)) *
          Real.exp (-(1 / (c * t)) * euclideanSq (x - y))) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y =>
          mul_nonneg (mul_nonneg hB (Real.exp_pos _).le) (Real.exp_pos _).le)).symm
    _ = _ := by
        rw [integral_const_mul,
          integral_sub_left_eq_self (fun z => Real.exp (-(1 / (c * t)) * euclideanSq z)) volume x,
          integral_exp_neg_mul_euclideanSq hb, one_div, div_inv_eq_mul]

/-- The Gaussian bound of (9.13)-(9.14) is monotone in the constant once it is replaced by
`max C 1`. -/
theorem ofReal_mul_exp_le_max_one {C τ v t : ℝ} (hτ : 0 ≤ τ) (hv : 0 ≤ v) (ht : 0 < t) :
    ENNReal.ofReal (C * τ * Real.exp (-v / (C * t))) ≤
      ENNReal.ofReal (max C 1 * τ * Real.exp (-v / (max C 1 * t))) := by
  rcases le_or_gt C 0 with hC | hC
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hC hτ) (Real.exp_pos _).le)]
    simp
  · refine ENNReal.ofReal_le_ofReal (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ)
      (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (mul_nonneg (by positivity) hτ))
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hv (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)

/-- **`‖∇P(t, x, ·) - ∇P_r(t, x, ·)‖_{L¹} ≤ K t^{-1/2} exp(-r²/(C' t))`** (from (9.14), AKM.txt
21706-21710; the `L¹` form used in (9.36) and in Step 3, AKM.txt 22286-22290, 22355-22360), with
`C' = max C 1` and `K = C' (π C')^{d/2}`. -/
theorem lintegral_gradY_sub_localized_le {C r : ℝ}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    {Pr : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DPr : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hL : IsLocalizedGreenFunction C r G DyG Pr DPr) (a : CoefficientField d Λ) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) (r ^ 2)) (x : Vec d)
    (hm : Measurable fun y => DyG a t x y - DPr a t x y) :
    ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG a t x y - DPr a t x y)) ≤
      ENNReal.ofReal (max C 1 * (Real.pi * max C 1) ^ ((d : ℝ) / 2) / Real.sqrt t *
        Real.exp (-(r ^ 2) / (max C 1 * t))) := by
  have ht0 := ht.1
  set C' := max C 1 with hC'
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h := lintegral_le_of_normalizedLqNorm_le_gaussian
    (f := fun y => ENNReal.ofReal (euclideanNorm (DyG a t x y - DPr a t x y)))
    (ENNReal.measurable_ofReal.comp (measurable_euclideanNorm_comp' hm)) ht0 hC'
    (B := C' * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2)) (r := r)
    (mul_nonneg hC'.le (Real.rpow_nonneg ht0.le _)) x fun y =>
      (hL.approxGrad a t ht x y).trans (ofReal_mul_exp_le_max_one (Real.rpow_nonneg ht0.le _)
        (add_nonneg (sq_nonneg r) (euclideanSq_nonneg_l _)) ht0)
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [show Real.pi * (C' * t) = Real.pi * C' * t by ring,
    Real.mul_rpow (mul_nonneg Real.pi_pos.le hC'.le) ht0.le,
    Real.sqrt_eq_rpow]
  have e : t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * t ^ ((d : ℝ) / 2) = (t ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_add ht0, ← Real.rpow_neg ht0.le]
    ring_nf
  calc C' * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * Real.exp (-(r ^ 2) / (C' * t)) *
        ((Real.pi * C') ^ ((d : ℝ) / 2) * t ^ ((d : ℝ) / 2))
      = C' * (Real.pi * C') ^ ((d : ℝ) / 2) *
          (t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 2) * t ^ ((d : ℝ) / 2)) *
          Real.exp (-(r ^ 2) / (C' * t)) := by ring
    _ = _ := by rw [e]; ring

/-- **(9.36)**, AKM.txt 22286-22290: `‖∇P_r(t, x, ·)‖_{L¹} ≤ (C₁ + K) t^{-1/2}`, from the `L¹` bound
(9.9) of `∇P(t, x, ·)` (`C₁ t^{-1/2}`; `exists_lintegral_greenGradient_le`, Proposition E.1) and
`lintegral_gradY_sub_localized_le` (the book: "by Lemma 9.3"; the bound (9.9) inside the proof of
Lemma 9.2 is a filled gap of the route). -/
theorem lintegral_gradY_localized_le {C r C₁ : ℝ}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    {Pr : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DPr : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hL : IsLocalizedGreenFunction C r G DyG Pr DPr) (a : CoefficientField d Λ) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) (r ^ 2)) (x : Vec d) (hC₁ : 0 ≤ C₁)
    (hmG : Measurable fun y => DyG a t x y)
    (hmP : Measurable fun y => DPr a t x y)
    (h99 : ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG a t x y)) ≤
      ENNReal.ofReal (C₁ / Real.sqrt t)) :
    ∫⁻ y, ENNReal.ofReal (euclideanNorm (DPr a t x y)) ≤
      ENNReal.ofReal ((C₁ + max C 1 * (Real.pi * max C 1) ^ ((d : ℝ) / 2)) / Real.sqrt t) := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht.1
  have hK : 0 ≤ max C 1 * (Real.pi * max C 1) ^ ((d : ℝ) / 2) :=
    mul_nonneg (zero_le_one.trans (le_max_right _ _))
      (Real.rpow_nonneg (mul_nonneg Real.pi_pos.le (zero_le_one.trans (le_max_right _ _))) _)
  have hdiff := lintegral_gradY_sub_localized_le hL a ht x (hmG.sub hmP)
  have hexp : Real.exp (-(r ^ 2) / (max C 1 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 < max C 1 * t := mul_pos (zero_lt_one.trans_le (le_max_right _ _)) ht.1
    rw [neg_div]
    exact neg_nonpos.2 (div_nonneg (sq_nonneg r) this.le))
  calc ∫⁻ y, ENNReal.ofReal (euclideanNorm (DPr a t x y))
      ≤ ∫⁻ y, (ENNReal.ofReal (euclideanNorm (DyG a t x y)) +
          ENNReal.ofReal (euclideanNorm (DyG a t x y - DPr a t x y))) := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_add (euclideanNorm_nonneg _) (euclideanNorm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h := euclideanNorm_sub_le' (DyG a t x y) (DyG a t x y - DPr a t x y)
        rwa [sub_sub_cancel] at h
    _ = (∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG a t x y))) +
          ∫⁻ y, ENNReal.ofReal (euclideanNorm (DyG a t x y - DPr a t x y)) :=
        lintegral_add_left (f := fun y => ENNReal.ofReal (euclideanNorm (DyG a t x y)))
          (ENNReal.measurable_ofReal.comp (measurable_euclideanNorm_comp' hmG)) _
    _ ≤ ENNReal.ofReal (C₁ / Real.sqrt t) +
          ENNReal.ofReal (max C 1 * (Real.pi * max C 1) ^ ((d : ℝ) / 2) / Real.sqrt t) :=
        add_le_add h99 (hdiff.trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right
          (div_nonneg hK hst.le) hexp)))
    _ = _ := by
        rw [← ENNReal.ofReal_add (div_nonneg hC₁ hst.le) (div_nonneg hK hst.le), add_div]

end GradientL1

section Localization

private theorem dot_sub_right_l (v x y : Vec d) : dot v (x - y) = dot v x - dot v y := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.sub_apply, mul_sub]

private theorem measurable_dot_l {f h : Vec d → Vec d} (hf : Measurable f) (hh : Measurable h) :
    Measurable fun y => dot (f y) (h y) := by
  unfold dot
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hh)

private theorem integrable_euclideanNorm_of_lintegral {D : Vec d → Vec d} (hD : Measurable D)
    (hi : ∫⁻ y, ENNReal.ofReal (euclideanNorm (D y)) ≠ ⊤) :
    Integrable fun y => euclideanNorm (D y) :=
  (integrable_toReal_of_lintegral_ne_top
    (ENNReal.measurable_ofReal.comp (measurable_euclideanNorm_comp' hD)).aemeasurable hi).congr
      (Eventually.of_forall fun _ => ENNReal.toReal_ofReal (Real.sqrt_nonneg _))

private theorem integrable_dot_of_lintegral {f D : Vec d → Vec d} (hf : Measurable f)
    (hfb : ∀ᵐ y, euclideanNorm (f y) ≤ 1) (hD : Measurable D)
    (hi : ∫⁻ y, ENNReal.ofReal (euclideanNorm (D y)) ≠ ⊤) :
    Integrable fun y => dot (f y) (D y) :=
  (integrable_euclideanNorm_of_lintegral hD hi).mono' (measurable_dot_l hf hD).aestronglyMeasurable
    (hfb.mono fun y hy => by
      rw [Real.norm_eq_abs]
      refine (abs_dot_le_euclideanNorm_mul_euclideanNorm _ _).trans ?_
      exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hy)

/-- **Changing the Green gradient in (9.2)**: `|u_{D₁}(t, x) - u_{D₂}(t, x)| ≤ ‖D₁ - D₂‖_{L¹}` for
`‖g‖_{L∞} ≤ 1`, where `u_D(t, x) = -∫ g(y)·D(t, x, y) dy` (`semigroupSolution`). With `D₂ = ∇P_r`
this compares `u` with its localization `u'(r, ·)` of (9.22) (the book's `lim_{r → ∞}` in
AKM.txt 22181-22182, and (9.23)). -/
theorem abs_semigroupSolution_sub_le {g : CoefficientField d Λ → Vec d → Vec d}
    {D₁ D₂ : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d} (a : CoefficientField d Λ) (t : ℝ)
    (x : Vec d) (hg : Measurable (g a)) (hgb : ∀ᵐ y, euclideanNorm (g a y) ≤ 1)
    (h₁ : Measurable fun y => D₁ a t x y) (h₂ : Measurable fun y => D₂ a t x y)
    (hi₁ : ∫⁻ y, ENNReal.ofReal (euclideanNorm (D₁ a t x y)) ≠ ⊤)
    (hi₂ : ∫⁻ y, ENNReal.ofReal (euclideanNorm (D₂ a t x y)) ≠ ⊤) :
    |semigroupSolution g D₁ a t x - semigroupSolution g D₂ a t x| ≤
      (∫⁻ y, ENNReal.ofReal (euclideanNorm (D₁ a t x y - D₂ a t x y))).toReal := by
  have hI₁ := integrable_dot_of_lintegral hg hgb h₁ hi₁
  have hI₂ := integrable_dot_of_lintegral hg hgb h₂ hi₂
  have hfin : ∫⁻ y, ENNReal.ofReal (euclideanNorm (D₁ a t x y - D₂ a t x y)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hi₁, hi₂⟩) ?_
    calc ∫⁻ y, ENNReal.ofReal (euclideanNorm (D₁ a t x y - D₂ a t x y))
        ≤ ∫⁻ y, (ENNReal.ofReal (euclideanNorm (D₁ a t x y)) +
            ENNReal.ofReal (euclideanNorm (D₂ a t x y))) := lintegral_mono fun y => by
          rw [← ENNReal.ofReal_add (euclideanNorm_nonneg _) (euclideanNorm_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (euclideanNorm_sub_le' _ _)
      _ = _ := lintegral_add_left (f := fun y => ENNReal.ofReal (euclideanNorm (D₁ a t x y)))
          (ENNReal.measurable_ofReal.comp (measurable_euclideanNorm_comp' h₁)) _
  have hN := integrable_euclideanNorm_of_lintegral (h₁.sub h₂) hfin
  unfold semigroupSolution
  rw [neg_sub_neg, ← integral_sub hI₂ hI₁]
  refine abs_integral_le_integral_abs.trans ?_
  calc ∫ y, |dot (g a y) (D₂ a t x y) - dot (g a y) (D₁ a t x y)|
      ≤ ∫ y, euclideanNorm (D₁ a t x y - D₂ a t x y) :=
        integral_mono_ae (hI₂.sub hI₁).abs hN (hgb.mono fun y hy => by
          beta_reduce
          rw [show dot (g a y) (D₂ a t x y) - dot (g a y) (D₁ a t x y) =
              -dot (g a y) (D₁ a t x y - D₂ a t x y) by rw [dot_sub_right_l]; ring, abs_neg]
          exact (abs_dot_le_euclideanNorm_mul_euclideanNorm _ _).trans
            (mul_le_of_le_one_left (Real.sqrt_nonneg _) hy))
    _ = _ := by
        rw [integral_eq_lintegral_of_nonneg_ae
          (f := fun y => euclideanNorm (D₁ a t x y - D₂ a t x y))
          (Eventually.of_forall fun y => euclideanNorm_nonneg _) hN.aestronglyMeasurable]

end Localization

section ZeroMean

/-- A section of a map measurable for `m ⊗ Borel` is Borel measurable. -/
theorem measurable_section_of_prod {m : MeasurableSpace (CoefficientField d Λ)} {β γ : Type*}
    [MeasurableSpace β] [MeasurableSpace γ] {F : CoefficientField d Λ × β → γ}
    (hF : Measurable[m.prod inferInstance] F) (a : CoefficientField d Λ) :
    Measurable fun q => F (a, q) := by
  let _ : MeasurableSpace (CoefficientField d Λ) := m
  exact hF.comp measurable_prodMk_left

private theorem isOpen_ball_l (c : Vec d) (ρ : ℝ) : IsOpen (ball c ρ) := by
  have h : Continuous fun y : Vec d => euclideanNorm (y - c) := by
    unfold euclideanNorm euclideanSq dot
    exact Real.continuous_sqrt.comp (by fun_prop)
  exact isOpen_lt h continuous_const

private theorem abs_apply_le_euclideanNorm_l (v : Vec d) (i : Fin d) : |v i| ≤ euclideanNorm v := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- **`∫ ∇_y P_r(t, y, z) dy = 0`** for almost every `z` (the book's `∫ w(r, t, y, z) dy =
g(z)·∇_z ∫ P_r(t, y, z) dy = 0`, AKM.txt 22261-22264, from (9.12)): on `z ∈ B_ρ`, with the
integral over `y ∈ B_{ρ + r}` (outside it `P_r(t, y, z) = 0`). Proof: test with `φ ∈ C_c^∞(B_ρ)`,
exchange the integrals (the joint measurability (9.10) of `P_r`, `∇P_r` in `(y, z)`), use the
weak gradient of `P_r(t, y, ·)` for each `y`, then (9.12) and `∫ ∂_iφ = 0`. -/
theorem ae_integral_gradY_localized_eq_zero {C r : ℝ}
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    {Pr : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DPr : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hL : IsLocalizedGreenFunction C r G DyG Pr DPr) (hr : 1 ≤ r) (a : CoefficientField d Λ)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (r ^ 2)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ y, ∫⁻ z, ENNReal.ofReal (euclideanNorm (DPr a t y z)) ≤ ENNReal.ofReal M)
    {ρ : ℝ} (hρ : 0 < ρ) (i : Fin d) :
    ∀ᵐ z ∂(volume : Measure (Vec d)), z ∈ ball (0 : Vec d) ρ →
      ∫ y, (ball (0 : Vec d) (ρ + r)).indicator (fun y => DPr a t y z) y i = 0 := by
  set R := ρ + r with hRdef
  have hR : 0 < R := by linarith
  set B := ball (0 : Vec d) R with hBdef
  set U := ball (0 : Vec d) ρ with hUdef
  have hBm : MeasurableSet B := (isOpen_ball_l 0 R).measurableSet
  have hBfin : volume B < ⊤ := (volume_ball_ne_top' 0 R).lt_top
  have hUB : U ⊆ B := fun z hz => by
    show euclideanNorm (z - 0) < R
    have : euclideanNorm (z - 0) < ρ := hz
    linarith
  -- the kernels, jointly measurable (9.10)
  have hmP : Measurable fun q : Vec d × Vec d => B.indicator (fun y => Pr a t y q.2) q.1 :=
    measurable_section_of_prod ((hL.measurable t ht 0).2.2 R hR).1 a
  have hmD : Measurable fun q : Vec d × Vec d => B.indicator (fun y => DPr a t y q.2) q.1 :=
    measurable_section_of_prod ((hL.measurable t ht 0).2.2 R hR).2 a
  have hmDy : ∀ y, Measurable fun z => DPr a t y z := fun y =>
    measurable_section_of_prod (hL.measurable t ht y).2.1 a
  have hDint : ∀ y, Integrable fun z => euclideanNorm (DPr a t y z) := fun y =>
    integrable_euclideanNorm_of_lintegral (hmDy y) ((hM y).trans_lt ENNReal.ofReal_lt_top).ne
  have hDle : ∀ y, ∫ z, euclideanNorm (DPr a t y z) ≤ M := fun y => by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => euclideanNorm_nonneg _)
      (hDint y).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hM0 (hM y)
  -- `K(y, z) = 1_B(y) ∂_iP_r(t, y, z)` is integrable on the product
  set K : Vec d × Vec d → ℝ := fun q => B.indicator (fun y => DPr a t y q.2) q.1 i with hKdef
  have hKm : Measurable K := (measurable_pi_apply i).comp hmD
  have hKb : ∀ y z, |K (y, z)| ≤ B.indicator (fun y => euclideanNorm (DPr a t y z)) y := by
    intro y z
    by_cases hy : y ∈ B
    · simp only [hKdef, Set.indicator_of_mem hy]
      exact abs_apply_le_euclideanNorm_l _ _
    · simp [hKdef, Set.indicator_of_notMem hy]
  have hKi : Integrable K (volume.prod volume) := by
    rw [integrable_prod_iff hKm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · by_cases hy : y ∈ B
      · refine (hDint y).mono' (hKm.comp measurable_prodMk_left).aestronglyMeasurable
          (Eventually.of_forall fun z => ?_)
        have := hKb y z
        rw [Set.indicator_of_mem hy] at this
        rwa [Real.norm_eq_abs]
      · refine (integrable_zero _ _ volume).congr (Eventually.of_forall fun z => ?_)
        simp [hKdef, Set.indicator_of_notMem hy]
    · refine ((integrable_indicator_iff hBm).2 (integrableOn_const (C := M) hBfin.ne)).mono'
        (hKm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun z => norm_nonneg _)]
      by_cases hy : y ∈ B
      · rw [Set.indicator_of_mem hy]
        refine (integral_mono_of_nonneg (Eventually.of_forall fun z => norm_nonneg _) (hDint y)
          (Eventually.of_forall fun z => ?_)).trans (hDle y)
        have := hKb y z
        rw [Set.indicator_of_mem hy] at this
        beta_reduce
        rwa [Real.norm_eq_abs]
      · rw [Set.indicator_of_notMem hy]
        refine le_of_eq (integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_))
        simp [hKdef, Set.indicator_of_notMem hy]
  -- the identity against test functions
  have key : ∀ φ : Vec d → ℝ, IsSpatialTest U φ →
      ∫ z, φ z • (∫ y, K (y, z)) = 0 := by
    intro φ hφ
    have hφu : IsSpatialTest univ φ := ⟨hφ.1, hφ.2.1, subset_univ _⟩
    have hφc : Continuous φ := hφ.1.continuous
    obtain ⟨Kφ, hKφ⟩ := hφc.bounded_above_of_compact_support hφ.2.1
    have hdφ := isSpatialTest_coordinateDerivative hφu i
    obtain ⟨Kd, hKd⟩ := hdφ.1.continuous.bounded_above_of_compact_support hdφ.2.1
    obtain ⟨Mb, hMb⟩ := hL.locallyBounded a t ht.1 R hR
    set F : Vec d × Vec d → ℝ := fun q => K q * φ q.2 with hFdef
    set H : Vec d × Vec d → ℝ := fun q =>
      B.indicator (fun y => Pr a t y q.2) q.1 * coordinateDerivative i φ q.2 with hHdef
    have hFm : Measurable F := hKm.mul (hφc.measurable.comp measurable_snd)
    have hHm : Measurable H := hmP.mul (hdφ.1.continuous.measurable.comp measurable_snd)
    have hFi : Integrable F (volume.prod volume) :=
      (hKi.norm.const_mul Kφ).mono' hFm.aestronglyMeasurable (Eventually.of_forall fun q => by
        rw [hFdef, norm_mul, mul_comm Kφ]
        exact mul_le_mul_of_nonneg_left (hKφ q.2) (norm_nonneg _))
    set Mb' := max Mb 0
    set Kd' := max Kd 0
    have hHb : ∀ q : Vec d × Vec d, ‖H q‖ ≤ (B ×ˢ U).indicator (fun _ => Mb' * Kd') q := by
      rintro ⟨y, z⟩
      by_cases hq : (y, z) ∈ B ×ˢ U
      · rw [Set.indicator_of_mem hq, hHdef]
        simp only [Set.indicator_of_mem hq.1, norm_mul, Real.norm_eq_abs]
        have h1 : |Pr a t y z| ≤ Mb' := (hMb t ⟨le_rfl, ht.2⟩ y hq.1 z (hUB hq.2)).trans
          (le_max_left _ _)
        have h2 : |coordinateDerivative i φ z| ≤ Kd' :=
          ((Real.norm_eq_abs _).symm.le.trans (hKd z)).trans (le_max_left _ _)
        exact mul_le_mul h1 h2 (abs_nonneg _) (le_max_right _ _)
      · rw [Set.indicator_of_notMem hq]
        have hH0 : H (y, z) = 0 := by
          rw [Set.mem_prod, not_and_or] at hq
          rcases hq with hy | hz
          · simp [hHdef, Set.indicator_of_notMem hy]
          · have h0 : coordinateDerivative i φ z = 0 :=
              coordinateDerivative_eq_zero_of_notMem_tsupport (fun h => hz (hφ.2.2 h)) i
            simp [hHdef, h0]
        rw [hH0, norm_zero]
    have hBU : volume (B ×ˢ U) < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top hBfin ((volume_ball_ne_top' 0 ρ).lt_top)
    have hUm : MeasurableSet U := (isOpen_ball_l 0 ρ).measurableSet
    have hHi : Integrable H (volume.prod volume) :=
      ((integrable_indicator_iff (hBm.prod hUm)).2
        (integrableOn_const (μ := volume.prod volume) (by
          rw [← Measure.volume_eq_prod]; exact hBU.ne))).mono' hHm.aestronglyMeasurable
        (Eventually.of_forall hHb)
    -- the weak gradient of `P_r(t, y, ·)` for each `y`
    have hweak : ∀ y, ∫ z, DPr a t y z i * φ z = -∫ z, Pr a t y z * coordinateDerivative i φ z :=
      fun y => by
        have h := (hL.weakGradient a t ht y i).2.2 φ hφu
        rw [Measure.restrict_univ] at h
        linarith
    -- the mass (9.12) on `B_ρ`
    have hmass : ∀ z ∈ U, ∫ y, B.indicator (fun y => Pr a t y z) y = 1 := by
      intro z hz
      rw [← hL.mass a t ht z]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ B
      · exact Set.indicator_of_mem hy _
      · rw [Set.indicator_of_notMem hy]
        refine (hL.support a t ht y z fun hzy => hy ?_).symm
        have hz' : euclideanNorm (z - 0) < ρ := hz
        have hzy' : euclideanNorm (z - y) < r - 1 := hzy
        show euclideanNorm (y - 0) < R
        rw [sub_zero] at hz' ⊢
        have := euclideanNorm_sub_le' z (z - y)
        rw [sub_sub_cancel] at this
        linarith
    calc ∫ z, φ z • (∫ y, K (y, z))
        = ∫ z, ∫ y, F (y, z) := integral_congr_ae (Eventually.of_forall fun z => by
          beta_reduce
          rw [smul_eq_mul, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          simp only [hFdef]
          ring)
      _ = ∫ y, ∫ z, F (y, z) := integral_integral_swap (f := fun z y => F (y, z)) hFi.swap
      _ = ∫ y, -∫ z, H (y, z) := integral_congr_ae (Eventually.of_forall fun y => by
          beta_reduce
          by_cases hy : y ∈ B
          · simp only [hFdef, hKdef, hHdef, Set.indicator_of_mem hy]
            exact hweak y
          · simp [hFdef, hKdef, hHdef, Set.indicator_of_notMem hy])
      _ = -∫ z, ∫ y, H (y, z) := by
          rw [integral_neg, integral_integral_swap (f := fun y z => H (y, z)) hHi]
      _ = -∫ z, coordinateDerivative i φ z := by
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          beta_reduce
          simp only [hHdef]
          rw [integral_mul_const]
          by_cases hz : z ∈ U
          · rw [hmass z hz, one_mul]
          · rw [coordinateDerivative_eq_zero_of_notMem_tsupport (fun h => hz (hφ.2.2 h)) i,
              mul_zero]
      _ = 0 := by rw [integral_coordinateDerivative_univ_eq_zero hφu i, neg_zero]
  -- the fundamental lemma on `B_ρ`
  have hloc : LocallyIntegrableOn (fun z => ∫ y, K (y, z)) U volume :=
    hKi.integral_prod_right.locallyIntegrable.locallyIntegrableOn U
  exact (isOpen_ball_l 0 ρ).ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    fun φ hφ hφc hφU => key φ ⟨hφ, hφc, hφU⟩

end ZeroMean

end QSH
