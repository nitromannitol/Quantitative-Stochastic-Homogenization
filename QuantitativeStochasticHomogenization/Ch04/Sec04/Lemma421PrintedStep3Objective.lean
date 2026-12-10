import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep3

/-!
# Lemma 4.21 by the printed route: Step 3, the objective of `ũ_j - v_j`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4, proof of Lemma 4.21, Step 3 (AKM.txt 10365-10368): `I[w_j - ũ_j] ≤ C (S/T)^{2m} S²`
(`objective_le_of_estimate_4_100`) and (4.94) bound `I[ũ_j - v_j]` by the triangle inequality
(`objective_sub_le_of_steps`). Conventions as in `Lemma421PrintedStep3`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `(ofReal x)^{1/2} = ofReal √x`. -/
private theorem ofReal_rpow_half (x : ℝ) :
    ENNReal.ofReal x ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt x) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num), Real.sqrt_eq_rpow]
  · rw [ENNReal.ofReal_of_nonpos hx.le, Real.sqrt_eq_zero'.mpr hx.le, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos (by norm_num)]

/-- `X ≤ (ofReal y)` from `X^{1/2} ≤ ofReal √y`, `y ≥ 0`. -/
private theorem le_of_rpow_half_le {X : ℝ≥0∞} {y : ℝ} (hy : 0 ≤ y)
    (h : X ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt y)) : X ≤ ENNReal.ofReal y := by
  have h2 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
    Real.sq_sqrt hy] at h2
  exact h2

/-- **Step 3 of the proof of Lemma 4.21, the objective of `ũ - v`** (AKM.txt 10365-10368): with
(4.100) and the layer-cake chain, `I[w - ũ] ≤ C_a K² (S/T)^{2m} S²`; the triangle inequality with
(4.94) bounds the localized objective of `ũ - v`; (4.93) of Step 1 for `ũ - v`, with remainder
`E`, removes the localization:
`⨍_{B_{S/θ}} |Φ_{σS} ∗ (ũ - v)|² ≤ 3 (B + C_a K² (S/T)^{2m} S² + c² E)`.
FILL: the last passage is the print's own (4.93), elided before Lemma 4.20 (AKM.txt 10374). -/
theorem objective_sub_le_of_steps {σ θ : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (m : ℕ) :
    ∃ Ca c : ℝ, 0 < Ca ∧ 0 < c ∧ ∀ (S T K B E : ℝ), 0 < S → S ≤ T → 0 ≤ B → 0 ≤ E →
      ∀ w u v : Vec d → ℝ, AEStronglyMeasurable w volume →
      AEStronglyMeasurable u volume → AEStronglyMeasurable v volume →
      ∫⁻ x in ball 0 T, ENNReal.ofReal (w x ^ 2) < ⊤ →
      ∫⁻ x in ball 0 T, ENNReal.ofReal (u x ^ 2) < ⊤ →
      ∫⁻ x in ball 0 T, ENNReal.ofReal (v x ^ 2) < ⊤ →
      -- (4.100)
      (∀ t, S ≤ t → t ≤ T → ∫⁻ x in ball 0 t, ENNReal.ofReal ((w x - u x) ^ 2) ≤
        ENNReal.ofReal (t ^ d * (K * (t / T) ^ (m + 1) * T) ^ 2)) →
      -- (4.94)
      (volume (ball (0 : Vec d) (S / θ)))⁻¹ * ∫⁻ y in ball 0 (S / θ),
          ENNReal.ofReal (heatSmooth ((σ * S) ^ 2)
            ((ball 0 T).indicator fun x => w x - v x) y ^ 2) ≤ ENNReal.ofReal B →
      ∫⁻ y, ENNReal.ofReal (expMask d S y * (u y - v y) ^ 2) < ⊤ →
      -- the remainder of (4.93) for `ũ - v`
      ∫⁻ t in Ioi (T / S), ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / c) *
          (t * S) ^ (-(d : ℝ))) * ∫⁻ x in ball 0 (t * S), ENNReal.ofReal ((u x - v x) ^ 2) ≤
        ENNReal.ofReal E →
      (volume (ball (0 : Vec d) (S / θ)))⁻¹ * ∫⁻ y in ball 0 (S / θ),
          ENNReal.ofReal (heatSmooth ((σ * S) ^ 2) (fun x => u x - v x) y ^ 2) ≤
        ENNReal.ofReal (3 * (B + Ca * (K ^ 2 * (S / T) ^ (2 * m) * S ^ 2) + c ^ 2 * E)) := by
  obtain ⟨Ca, hCa, hlayer⟩ := objective_le_of_estimate_4_100 (d := d) hσ hθ hθ1 m
  obtain ⟨c, hc, h493⟩ := estimate_4_93 (d := d) hσ hθ
  refine ⟨Ca, c, hCa, hc,
    fun S T K B E hS hST hB hE w u v hw hu hv hwT huT hvT h4100 h494 hfin htail => ?_⟩
  have hT : 0 < T := lt_of_lt_of_le hS hST
  set W : ℝ := K ^ 2 * (S / T) ^ (2 * m) * S ^ 2 with hW
  have hW0 : 0 ≤ W := by positivity
  set ρ : ℝ := σ * S with hρ
  have hρ0 : 0 < ρ := mul_pos hσ hS
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ0 2
  set V : ℝ≥0∞ := volume (ball (0 : Vec d) (S / θ)) with hV
  have hV0 : V ≠ 0 := volume_ball_ne_zero' 0 (by positivity)
  have hVtop : V ≠ ⊤ := volume_ball_ne_top' 0 _
  set μ : Measure (Vec d) := V⁻¹ • volume.restrict (ball (0 : Vec d) (S / θ)) with hμ
  have hN : ∀ h : Vec d → ℝ, AEStronglyMeasurable h volume →
      V⁻¹ * ∫⁻ y in ball 0 (S / θ), ENNReal.ofReal (heatSmooth (ρ ^ 2) h y ^ 2) =
        eLpNorm (heatSmooth (ρ ^ 2) h) 2 μ ^ (2 : ℝ) := by
    intro h hh
    rw [eLpNorm_two_eq_lintegral_ofReal_sq μ
      (stronglyMeasurable_heatSmooth_of_ae hh).aestronglyMeasurable, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, hμ, lintegral_smul_measure,
      smul_eq_mul]
  have hsqrt : ∀ X : ℝ≥0∞, (X ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = X := fun X => by
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  -- the functions
  have hwu : AEStronglyMeasurable (fun x => w x - u x) volume := hw.sub hu
  have hwv : AEStronglyMeasurable (fun x => w x - v x) volume := hw.sub hv
  have huv : AEStronglyMeasurable (fun x => u x - v x) volume := hu.sub hv
  have hTm := measurableSet_ball' (0 : Vec d) T
  have hsqT : ∀ p q : Vec d → ℝ, AEStronglyMeasurable p volume →
      ∫⁻ x in ball 0 T, ENNReal.ofReal (p x ^ 2) < ⊤ →
      ∫⁻ x in ball 0 T, ENNReal.ofReal (q x ^ 2) < ⊤ →
      ∫⁻ x in ball 0 T, ENNReal.ofReal ((p x - q x) ^ 2) < ⊤ := by
    intro p q hpm hp hq
    calc ∫⁻ x in ball 0 T, ENNReal.ofReal ((p x - q x) ^ 2)
        ≤ ∫⁻ x in ball 0 T, (2 * ENNReal.ofReal (p x ^ 2) + 2 * ENNReal.ofReal (q x ^ 2)) := by
          refine lintegral_mono fun x => ?_
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (p x + q x)])
      _ = 2 * (∫⁻ x in ball 0 T, ENNReal.ofReal (p x ^ 2)) +
            2 * ∫⁻ x in ball 0 T, ENNReal.ofReal (q x ^ 2) := by
          rw [lintegral_add_left'
              (((hpm.aemeasurable.pow_const 2).ennreal_ofReal.const_mul 2).restrict),
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      _ < ⊤ := by
          have h2 : (2 : ℝ≥0∞) < ⊤ := by norm_num
          exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top h2 hp, ENNReal.mul_lt_top h2 hq⟩
  have hfin' : ∀ h : Vec d → ℝ, ∫⁻ x in ball 0 T, ENNReal.ofReal (h x ^ 2) < ⊤ →
      ∫⁻ y, ENNReal.ofReal (expMask d S y * (ball 0 T).indicator h y ^ 2) < ⊤ :=
    fun h hh => lintegral_expMask_indicator_lt_top hS 0 hh
  -- `1_{B_T}(ũ - v) = 1_{B_T}(w - v) - 1_{B_T}(w - u)` and the linearity of the smoothing
  have hlin : heatSmooth (ρ ^ 2) ((ball 0 T).indicator fun x => u x - v x) =
      heatSmooth (ρ ^ 2) ((ball 0 T).indicator fun x => w x - v x) -
        heatSmooth (ρ ^ 2) ((ball 0 T).indicator fun x => w x - u x) := by
    funext y
    have e : ((ball (0 : Vec d) T).indicator fun x => u x - v x) =
        ((ball 0 T).indicator fun x => w x - v x) - (ball 0 T).indicator fun x => w x - u x := by
      funext x
      by_cases hx : x ∈ ball (0 : Vec d) T
      · simp only [Pi.sub_apply, indicator_of_mem hx]
        ring
      · simp only [Pi.sub_apply, indicator_of_notMem hx]
        ring
    rw [e, Pi.sub_apply]
    exact heatSmooth_sub hρ2 hS (hwv.indicator hTm) (hfin' _ (hsqT w v hw hwT hvT))
      (hwu.indicator hTm) (hfin' _ (hsqT w u hw hwT huT)) y
  -- (a) `I[w - ũ] ≤ Ca W`
  have ha : eLpNorm (heatSmooth (ρ ^ 2) ((ball 0 T).indicator fun x => w x - u x)) 2 μ ≤
      ENNReal.ofReal (Real.sqrt (Ca * W)) := by
    have h := hlayer 0 S T K hS hST (fun x => w x - u x) hwu h4100
    rw [← hV, ← hρ] at h
    rw [hN _ (hwu.indicator hTm)] at h
    have h2 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [hsqrt, ofReal_rpow_half] at h2
  -- (b) `I[w - v] ≤ B`
  have hb : eLpNorm (heatSmooth (ρ ^ 2) ((ball 0 T).indicator fun x => w x - v x)) 2 μ ≤
      ENNReal.ofReal (Real.sqrt B) := by
    have h := h494
    rw [hN _ (hwv.indicator hTm)] at h
    have h2 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [hsqrt, ofReal_rpow_half] at h2
  -- (c) the triangle inequality: `I[ũ - v]^{1/2} ≤ I[w - v]^{1/2} + I[w - ũ]^{1/2}`
  have hcc : eLpNorm (heatSmooth (ρ ^ 2) ((ball 0 T).indicator fun x => u x - v x)) 2 μ ≤
      ENNReal.ofReal (Real.sqrt B) + ENNReal.ofReal (Real.sqrt (Ca * W)) := by
    rw [hlin]
    refine (eLpNorm_sub_le (by norm_num)).trans ?_
    exact add_le_add hb ha
  -- (d) (4.93) for `ũ - v`: the average without the localization
  have hconv : ∀ y,
      Integrable fun x => euclideanHeatKernel ((σ * S) ^ 2) (x - y) * (u x - v x) := by
    intro y
    refine (integrable_euclideanHeatKernel_sub_mul (pow_pos hρ0 2) hS huv hfin y).congr
      (Eventually.of_forall fun x => ?_)
    simp only
    rw [← euclideanHeatKernel_neg, neg_sub]
  have hd' := (h493 0 S T hS hT (fun x => u x - v x) huv hconv).2
  rw [← hV, ← hρ] at hd'
  have hdd : eLpNorm (heatSmooth (ρ ^ 2) fun x => u x - v x) 2 μ ≤
      ENNReal.ofReal (Real.sqrt B + Real.sqrt (Ca * W) + c * Real.sqrt E) := by
    have h1 : (V⁻¹ * ∫⁻ y in ball 0 (S / θ), ENNReal.ofReal (heatSmooth (ρ ^ 2)
        (fun x => u x - v x) y ^ 2)) ^ (1 / 2 : ℝ) =
        eLpNorm (heatSmooth (ρ ^ 2) fun x => u x - v x) 2 μ := by
      rw [hN _ huv, hsqrt]
    have h2 : (V⁻¹ * ∫⁻ y in ball 0 (S / θ), ENNReal.ofReal (heatSmooth (ρ ^ 2)
        ((ball 0 T).indicator fun x => u x - v x) y ^ 2)) ^ (1 / 2 : ℝ) =
        eLpNorm (heatSmooth (ρ ^ 2) ((ball 0 T).indicator fun x => u x - v x)) 2 μ := by
      rw [hN _ (huv.indicator hTm), hsqrt]
    rw [hN _ huv, hN _ (huv.indicator hTm), hsqrt, hsqrt] at hd'
    refine hd'.trans ?_
    have htail' : (∫⁻ t in Ioi (T / S), ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / c) *
        (t * S) ^ (-(d : ℝ))) * ∫⁻ x in ball 0 (t * S), ENNReal.ofReal ((u x - v x) ^ 2)) ^
          (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt E) := by
      rw [← ofReal_rpow_half]
      exact ENNReal.rpow_le_rpow htail (by norm_num)
    calc eLpNorm (heatSmooth (ρ ^ 2) ((ball 0 T).indicator fun x => u x - v x)) 2 μ +
          ENNReal.ofReal c * (∫⁻ t in Ioi (T / S), ENNReal.ofReal (t ^ (d + 1) *
            Real.exp (-t ^ 2 / c) * (t * S) ^ (-(d : ℝ))) *
              ∫⁻ x in ball 0 (t * S), ENNReal.ofReal ((u x - v x) ^ 2)) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (Real.sqrt B) + ENNReal.ofReal (Real.sqrt (Ca * W))) +
            ENNReal.ofReal c * ENNReal.ofReal (Real.sqrt E) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_add (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  -- the square: `⨍ |Φ ∗ (ũ - v)|² ≤ 3 (B + Ca W + c² E)`
  have hsq : V⁻¹ * ∫⁻ y in ball 0 (S / θ), ENNReal.ofReal (heatSmooth (ρ ^ 2)
      (fun x => u x - v x) y ^ 2) ≤ ENNReal.ofReal (3 * (B + Ca * W + c ^ 2 * E)) := by
    refine le_of_rpow_half_le (by positivity) ?_
    rw [hN _ huv, hsqrt]
    refine hdd.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hB' := Real.sq_sqrt hB
    have hW' := Real.sq_sqrt (mul_nonneg hCa.le hW0)
    have hE' := Real.sq_sqrt hE
    nlinarith [sq_nonneg (Real.sqrt B - Real.sqrt (Ca * W)),
      sq_nonneg (Real.sqrt B - c * Real.sqrt E), sq_nonneg (Real.sqrt (Ca * W) - c * Real.sqrt E),
      Real.sqrt_nonneg B, Real.sqrt_nonneg (Ca * W), Real.sqrt_nonneg E]
  exact hsq

end QSH
