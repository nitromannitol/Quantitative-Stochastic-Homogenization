import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep3Objective
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectorHeatCalculus

/-!
# Lemma 4.21 by the printed route: Step 3, the transfer by Lemma 4.20 to (4.99)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4, proof of Lemma 4.21, Step 3 (AKM.txt 10365-10377): from
`I[w_j - ũ_j] ≤ C (S/T)^{2m} S²`
(`objective_le_of_estimate_4_100`) and (4.94), the triangle inequality bounds `I[ũ_j - v_j]`;
Lemma 4.20 applies to `ũ_j - v_j ∈ A_m`; the triangle inequality with (4.100) gives (4.99)
(`estimate_4_99_of_steps`). Conventions as in `Lemma421PrintedStep3`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## (4.94) in the form of Step 2 -/

/-- The objective `I` of p. 155 (`localizationObjective`, the form in which Step 2 proves (4.94))
is the localized average used here: `I[F] = |B_{S/θ}|⁻¹ ∫_{B_{S/θ}} |Φ_{σS} ∗ (F 1_{B_T})|²`, when
the square of the smoothing is integrable on `B_{S/θ}`. -/
theorem ofReal_localizationObjective_eq {T S σ θ : ℝ} (hS : 0 < S) (hθ : 0 < θ) {F : Vec d → ℝ}
    (hi : IntegrableOn (fun y => heatSmooth ((σ * S) ^ 2) ((ball 0 T).indicator F) y ^ 2)
      (ball (0 : Vec d) (S / θ))) :
    ENNReal.ofReal (localizationObjective 0 T S σ θ F) =
      (volume (ball (0 : Vec d) (S / θ)))⁻¹ * ∫⁻ y in ball 0 (S / θ),
        ENNReal.ofReal (heatSmooth ((σ * S) ^ 2) ((ball 0 T).indicator F) y ^ 2) := by
  have hs0 : volume (ball (0 : Vec d) (S / θ)) ≠ 0 := volume_ball_ne_zero' 0 (by positivity)
  have hst : volume (ball (0 : Vec d) (S / θ)) ≠ ⊤ := volume_ball_ne_top' 0 _
  have heq : ∀ y, (∫ x in ball 0 T, heatKernel y (σ * S) x * F x) =
      heatSmooth ((σ * S) ^ 2) ((ball 0 T).indicator F) y := fun y => by
    rw [← integral_heatKernel_mul_eq_heatSmooth, ← integral_indicator (measurableSet_ball' 0 T)]
    congr 1
    funext x
    by_cases hx : x ∈ ball (0 : Vec d) T <;> simp [hx]
  unfold localizationObjective
  simp_rw [heq]
  rw [setAverage_eq, smul_eq_mul, ENNReal.ofReal_mul (inv_nonneg.2 measureReal_nonneg),
    measureReal_def, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hs0 hst),
    ENNReal.ofReal_toReal hst, ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun y => sq_nonneg _)]

/-- (4.94) as Step 2 states it, `√I[F] ≤ X`, gives the hypothesis (4.94) of
`estimate_4_99_of_steps` with `B = X²`. -/
theorem objective_le_sq_of_sqrt_le {T S σ θ X : ℝ} (hS : 0 < S) (hθ : 0 < θ)
    {F : Vec d → ℝ}
    (hi : IntegrableOn (fun y => heatSmooth ((σ * S) ^ 2) ((ball 0 T).indicator F) y ^ 2)
      (ball (0 : Vec d) (S / θ)))
    (h : Real.sqrt (localizationObjective 0 T S σ θ F) ≤ X) :
    (volume (ball (0 : Vec d) (S / θ)))⁻¹ * ∫⁻ y in ball 0 (S / θ),
        ENNReal.ofReal (heatSmooth ((σ * S) ^ 2) ((ball 0 T).indicator F) y ^ 2) ≤
      ENNReal.ofReal (X ^ 2) := by
  rw [← ofReal_localizationObjective_eq hS hθ hi]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : 0 ≤ localizationObjective 0 T S σ θ F :=
    setAverage_nonneg_of_nonneg fun y => sq_nonneg _
  calc localizationObjective 0 T S σ θ F = Real.sqrt (localizationObjective 0 T S σ θ F) ^ 2 :=
        (Real.sq_sqrt h0).symm
    _ ≤ X ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2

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
  obtain ⟨Ca, c, hCa, hc, hobj⟩ := objective_sub_le_of_steps (d := d) hσ hθ hθ1 m
  set ω : ℝ := (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal with hω
  have hω0 : 0 ≤ ω := ENNReal.toReal_nonneg
  set D : ℝ := Real.exp 1 * ω * θ⁻¹ ^ d with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨2 + 6 * D * (1 + Ca + c ^ 2), c, by positivity, hc,
    fun S T K B E C₂ hS hST hB hE hC₂ w u v hw hu hv hwT huT hvT h4100 h494 hfin h473 htail => ?_⟩
  have hsq := hobj S T K B E hS hST hB hE w u v hw hu hv hwT huT hvT h4100 h494 hfin htail
  have hT : 0 < T := lt_of_lt_of_le hS hST
  set W : ℝ := K ^ 2 * (S / T) ^ (2 * m) * S ^ 2 with hW
  have hW0 : 0 ≤ W := by positivity
  set ρ : ℝ := σ * S with hρ
  set V : ℝ≥0∞ := volume (ball (0 : Vec d) (S / θ)) with hV
  have hV0 : V ≠ 0 := volume_ball_ne_zero' 0 (by positivity)
  have hVtop : V ≠ ⊤ := volume_ball_ne_top' 0 _
  -- (e) Lemma 4.20: `∫_{B_S} (ũ - v)² ≤ e C₂ ω θ^{-d} S^d ⨍ |Φ ∗ (ũ - v)|²`
  have hV' : V = ENNReal.ofReal ((S / θ) ^ d) * ENNReal.ofReal ω := by
    rw [hV, volume_ball_eq_unit_mul 0 (by positivity), hω, ENNReal.ofReal_toReal]
    exact PDE.volume_euclideanBall_ne_top _ zero_le_one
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
    have h1 : T ^ 2 * T⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hT.ne', one_pow]
    field_simp
    linear_combination (K ^ 2 * S ^ 2 * S ^ (m * 2) * T⁻¹ ^ (m * 2)) * h1
  calc ∫⁻ x in ball 0 S, ENNReal.ofReal ((w x - v x) ^ 2)
      ≤ ∫⁻ x in ball 0 S, (2 * ENNReal.ofReal ((w x - u x) ^ 2) +
          2 * ENNReal.ofReal ((u x - v x) ^ 2)) := by
        refine lintegral_mono fun x => ?_
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (w x - 2 * u x + v x)])
    _ = 2 * (∫⁻ x in ball 0 S, ENNReal.ofReal ((w x - u x) ^ 2)) +
          2 * ∫⁻ x in ball 0 S, ENNReal.ofReal ((u x - v x) ^ 2) := by
        rw [lintegral_add_left' (f := fun x => 2 * ENNReal.ofReal ((w x - u x) ^ 2)) ?_,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
        exact (((hw.sub hu).aemeasurable.pow_const 2).ennreal_ofReal.const_mul 2).restrict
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
