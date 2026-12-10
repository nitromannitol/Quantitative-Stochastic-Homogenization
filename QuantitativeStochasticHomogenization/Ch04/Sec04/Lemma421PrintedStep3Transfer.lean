import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep3

/-!
# Lemma 4.21 by the printed route: Step 3, the transfer by Lemma 4.20 to (4.99)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4, proof of Lemma 4.21, Step 3 (AKM.txt 10365-10377): from `I[w_j - ũ_j] ≤ C (S/T)^{2m} S²`
(`objective_le_of_estimate_4_100`) and (4.94), the triangle inequality bounds `I[ũ_j - v_j]`;
Lemma 4.20 applies to `ũ_j - v_j ∈ A_m`; the triangle inequality with (4.100) gives (4.99)
(`estimate_4_99_of_steps`). Conventions as in `Lemma421PrintedStep3`.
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

/-- **Step 3 of the proof of Lemma 4.21, (4.99)**, deterministic form, at the origin (where
Lemma 4.20 is stated). Let `σ, θ ∈ (0, 1]` and `m ∈ ℕ`. There are `C(d, m, σ, θ)` and the
constant `c(d, σ, θ)` of (4.93) such that, for `0 < S ≤ T`, functions `w = w_j`, `ũ = ũ_j`,
`v = v_j` in `L²(B_T)` and numbers `K, B, E, C₂ ≥ 0`:
* (4.100): `‖w - ũ‖²_{L̲²(B_t)} ≤ (K (t/T)^{m+1} T)²` for `t ∈ [S, T]`;
* (4.94): `I[w - v] ≤ B`;
* (4.73) (Lemma 4.20 at `r = S`, for `ũ - v ∈ A_m`):
  `‖ũ - v‖²_{L²(Ψ_S)} ≤ C₂ S^{-d} ∫_{B_{S/θ}} |Φ_{σS} ∗ (ũ - v)|² < ∞`;
* the remainder of (4.93) for `ũ - v`: `∫_{T/S}^∞ t^{d+1} e^{-t²/c} ‖ũ - v‖²_{L̲²(B_{tS})} dt ≤ E`;

then `‖w - v‖²_{L̲²(B_S)} ≤ C (1 + C₂) (B + K² (S/T)^{2m} S² + E)`, written
`∫_{B_S} (w - v)² ≤ C (1 + C₂) S^d (B + K² (S/T)^{2m} S² + E)`.

Proof as printed: by (4.100) and the layer-cake chain, `I[w - ũ] ≤ C K² (S/T)^{2m} S²`
(`objective_le_of_estimate_4_100`); the triangle inequality with (4.94) bounds `I[ũ - v]`;
Lemma 4.20 bounds `‖ũ - v‖_{L²(B_S)}` by the objective of `ũ - v`; the triangle inequality with
(4.100) at `t = S` gives (4.99). FILL: Lemma 4.20 bounds `‖ũ - v‖_{L²(Ψ_S)}` by the average of
`|Φ_{σS} ∗ (ũ - v)|²` without the localization `1_{B_T}` of `I`; the passage between the two is
(4.93) of Step 1 applied to `ũ - v`, whose remainder is the hypothesis `E`. The print writes
`I[ũ_j - v_j]` for both. -/
theorem estimate_4_99_of_steps {σ θ : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (m : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (S T K B E C₂ : ℝ), 0 < S → S ≤ T → 0 ≤ B → 0 ≤ E →
      0 ≤ C₂ → ∀ w u v : Vec d → ℝ, AEStronglyMeasurable w volume →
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
      -- (4.73) at `r = S` for `ũ - v`
      ∫⁻ y, ENNReal.ofReal (expMask d S y * (u y - v y) ^ 2) < ⊤ →
      ∫⁻ y, ENNReal.ofReal (expMask d S y * (u y - v y) ^ 2) ≤
        ENNReal.ofReal (C₂ * S ^ (-(d : ℝ))) * ∫⁻ y in ball 0 (S / θ),
          ENNReal.ofReal (heatSmooth ((σ * S) ^ 2) (fun x => u x - v x) y ^ 2) →
      -- the remainder of (4.93) for `ũ - v`
      ∫⁻ t in Ioi (T / S), ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / c) *
          (t * S) ^ (-(d : ℝ))) * ∫⁻ x in ball 0 (t * S), ENNReal.ofReal ((u x - v x) ^ 2) ≤
        ENNReal.ofReal E →
      ∫⁻ x in ball 0 S, ENNReal.ofReal ((w x - v x) ^ 2) ≤
        ENNReal.ofReal (C * (1 + C₂) * S ^ d * (B + K ^ 2 * (S / T) ^ (2 * m) * S ^ 2 + E)) := by
  obtain ⟨Ca, hCa, hlayer⟩ := objective_le_of_estimate_4_100 (d := d) hσ hθ hθ1 m
  obtain ⟨c, hc, h493⟩ := estimate_4_93 (d := d) hσ hθ
  set ω : ℝ := (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal with hω
  have hω0 : 0 ≤ ω := ENNReal.toReal_nonneg
  set D : ℝ := Real.exp 1 * ω * θ⁻¹ ^ d with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨2 + 6 * D * (1 + Ca + c ^ 2), c, by positivity, hc,
    fun S T K B E C₂ hS hST hB hE hC₂ w u v hw hu hv hwT huT hvT h4100 h494 hfin h473 htail => ?_⟩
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
    rw [eLpNorm_two_eq_lintegral_s3 μ
      (stronglyMeasurable_heatSmooth_s3 hh).aestronglyMeasurable, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, hμ, lintegral_smul_measure,
      smul_eq_mul]
  have hsqrt : ∀ X : ℝ≥0∞, (X ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = X := fun X => by
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  -- the functions
  have hwu : AEStronglyMeasurable (fun x => w x - u x) volume := hw.sub hu
  have hwv : AEStronglyMeasurable (fun x => w x - v x) volume := hw.sub hv
  have huv : AEStronglyMeasurable (fun x => u x - v x) volume := hu.sub hv
  have hTm := measurableSet_ball' (0 : Vec d) T
  have hsqT : ∀ p q : Vec d → ℝ, ∫⁻ x in ball 0 T, ENNReal.ofReal (p x ^ 2) < ⊤ →
      ∫⁻ x in ball 0 T, ENNReal.ofReal (q x ^ 2) < ⊤ →
      ∫⁻ x in ball 0 T, ENNReal.ofReal ((p x - q x) ^ 2) < ⊤ := by
    intro p q hp hq
    calc ∫⁻ x in ball 0 T, ENNReal.ofReal ((p x - q x) ^ 2)
        ≤ ∫⁻ x in ball 0 T, (2 * ENNReal.ofReal (p x ^ 2) + 2 * ENNReal.ofReal (q x ^ 2)) := by
          refine lintegral_mono fun x => ?_
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (p x + q x)])
      _ = 2 * ∫⁻ x in ball 0 T, ENNReal.ofReal (p x ^ 2) +
            2 * ∫⁻ x in ball 0 T, ENNReal.ofReal (q x ^ 2) := by
          rw [lintegral_add_left' (by fun_prop), lintegral_const_mul' _ _ (by simp),
            lintegral_const_mul' _ _ (by simp)]
      _ < ⊤ := by
          refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) hp,
            ENNReal.mul_lt_top (by simp) hq⟩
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
      rw [← indicator_sub]
      congr 1
      funext x
      ring
    rw [e, Pi.sub_apply]
    exact heatSmooth_sub hρ2 hS (hwv.indicator hTm) (hfin' _ (hsqT w v hwT hvT))
      (hwu.indicator hTm) (hfin' _ (hsqT w u hwT huT)) y
  -- (a) `I[w - ũ] ≤ Ca W`
  have ha : eLpNorm (heatSmooth (ρ ^ 2) ((ball 0 T).indicator fun x => w x - u x)) 2 μ ≤
      ENNReal.ofReal (Real.sqrt (Ca * W)) := by
    have h := hlayer 0 S T K hS hST (fun x => w x - u x) hwu h4100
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
    refine (eLpNorm_sub_le (stronglyMeasurable_heatSmooth_s3
      (hwv.indicator hTm)).aestronglyMeasurable.restrict.smul_measure
      (stronglyMeasurable_heatSmooth_s3 (hwu.indicator hTm)).aestronglyMeasurable.restrict.smul_measure
      (by norm_num)).trans ?_
    exact add_le_add hb ha
  -- (d) (4.93) for `ũ - v`: the average without the localization
  have hconv : ∀ y, Integrable fun x => euclideanHeatKernel ((σ * S) ^ 2) (x - y) * (u x - v x) := by
    intro y
    refine (integrable_euclideanHeatKernel_sub_mul (pow_pos hρ0 2) hS huv hfin y).congr
      (Eventually.of_forall fun x => ?_)
    simp only
    rw [← euclideanHeatKernel_neg, neg_sub]
  have hd' := (h493 0 S T hS hT (fun x => u x - v x) huv hconv).2
  rw [← hN _ huv, ← hN _ (huv.indicator hTm)] at hd'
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
  -- (e) Lemma 4.20: `∫_{B_S} (ũ - v)² ≤ e C₂ ω θ^{-d} S^d ⨍ |Φ ∗ (ũ - v)|²`
  have hV' : V = ENNReal.ofReal ((S / θ) ^ d) * ENNReal.ofReal ω := by
    rw [hV, volume_ball_eq_unit_mul 0 (by positivity), hω, ENNReal.ofReal_toReal]
    exact (PDE.volume_euclideanBall_lt_top _ _).ne
  have he : ∫⁻ x in ball 0 S, ENNReal.ofReal ((u x - v x) ^ 2) ≤
      ENNReal.ofReal (D * C₂ * S ^ d * (3 * (B + Ca * W + c ^ 2 * E))) := by
    calc ∫⁻ x in ball 0 S, ENNReal.ofReal ((u x - v x) ^ 2)
        ≤ ENNReal.ofReal (Real.exp 1 * S ^ (d : ℝ)) *
            ∫⁻ y, ENNReal.ofReal (expMask d S y * (u y - v y) ^ 2) :=
          ballMass_le_expMask_s3 hS fun x => u x - v x
      _ ≤ ENNReal.ofReal (Real.exp 1 * S ^ (d : ℝ)) * (ENNReal.ofReal (C₂ * S ^ (-(d : ℝ))) *
            (V * (V⁻¹ * ∫⁻ y in ball 0 (S / θ),
              ENNReal.ofReal (heatSmooth (ρ ^ 2) (fun x => u x - v x) y ^ 2)))) := by
          rw [← mul_assoc V, ENNReal.mul_inv_cancel hV0 hVtop, one_mul]
          exact mul_le_mul_of_nonneg_left h473 zero_le
      _ ≤ ENNReal.ofReal (Real.exp 1 * S ^ (d : ℝ)) * (ENNReal.ofReal (C₂ * S ^ (-(d : ℝ))) *
            (V * ENNReal.ofReal (3 * (B + Ca * W + c ^ 2 * E)))) := by
          gcongr
      _ = ENNReal.ofReal (D * C₂ * S ^ d * (3 * (B + Ca * W + c ^ 2 * E))) := by
          rw [hV', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hD, div_pow, Real.rpow_neg hS.le, Real.rpow_natCast, inv_pow]
          field_simp
  -- (f) the triangle inequality with (4.100) at `t = S`
  have hf : ∫⁻ x in ball 0 S, ENNReal.ofReal ((w x - u x) ^ 2) ≤ ENNReal.ofReal (S ^ d * W) := by
    refine (h4100 S le_rfl hST).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [hW]
    field_simp
    ring
  calc ∫⁻ x in ball 0 S, ENNReal.ofReal ((w x - v x) ^ 2)
      ≤ ∫⁻ x in ball 0 S, (2 * ENNReal.ofReal ((w x - u x) ^ 2) +
          2 * ENNReal.ofReal ((u x - v x) ^ 2)) := by
        refine lintegral_mono fun x => ?_
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (w x - 2 * u x + v x)])
    _ = 2 * ∫⁻ x in ball 0 S, ENNReal.ofReal ((w x - u x) ^ 2) +
          2 * ∫⁻ x in ball 0 S, ENNReal.ofReal ((u x - v x) ^ 2) := by
        rw [lintegral_add_left' (by fun_prop), lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ (by simp)]
    _ ≤ 2 * ENNReal.ofReal (S ^ d * W) +
          2 * ENNReal.ofReal (D * C₂ * S ^ d * (3 * (B + Ca * W + c ^ 2 * E))) := by
        gcongr
    _ ≤ ENNReal.ofReal ((2 + 6 * D * (1 + Ca + c ^ 2)) * (1 + C₂) * S ^ d * (B + W + E)) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hSd : 0 ≤ S ^ d := by positivity
        have hX : 0 ≤ S ^ d * (B + W + E) := by positivity
        have h1 : 2 * (S ^ d * W) ≤ 2 * (1 + C₂) * (S ^ d * (B + W + E)) := by
          nlinarith [mul_nonneg hSd hB, mul_nonneg hSd hE, mul_nonneg hC₂ hX]
        have h2 : B + Ca * W + c ^ 2 * E ≤ (1 + Ca + c ^ 2) * (B + W + E) := by
          nlinarith [mul_nonneg hCa.le hB, mul_nonneg hCa.le hE, mul_nonneg (sq_nonneg c) hB,
            mul_nonneg (sq_nonneg c) hW0]
        have h3 : 2 * (D * C₂ * S ^ d * (3 * (B + Ca * W + c ^ 2 * E))) ≤
            6 * D * (1 + Ca + c ^ 2) * (1 + C₂) * (S ^ d * (B + W + E)) := by
          have hDC : 0 ≤ D * C₂ * S ^ d := by positivity
          have := mul_le_mul_of_nonneg_left h2 hDC
          nlinarith [mul_nonneg (mul_nonneg hD0 hSd) (mul_nonneg (by positivity :
            (0 : ℝ) ≤ 1 + Ca + c ^ 2) (by positivity : (0 : ℝ) ≤ B + W + E))]
        nlinarith [h1, h3]

end QSH
