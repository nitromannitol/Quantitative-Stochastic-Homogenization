import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41OscillationSteps

/-!
# (4.131)-(4.135) in every dimension

Armstrong–Kuusi–Mourrat, proof of Theorem 4.1, Step 2, (4.131)-(4.135), for a fixed coefficient
field and in every dimension `d`. This is the step (c) machinery of Proposition 6.2, (6.13), which
the print obtains "by the same argument as Lemma 6.1" with the oscillation through Lemma 4.19, as
for (6.14)/(6.15) (AKM 15612-15620).

Filled gap: (approved lc-coord2 9 Dec 19:56Z). The deterministic bound
`⨍_{B_R} |φ - (φ ∗ Φ_R)(0)|² ≤ K (Y₁ + Y₂ + 1 + Y₃)` is `exists_ballOscillation_le`
(`Theorem41OscillationSteps.lean`), which is stated for `d = 2`; its terms `Y₁, Y₂, Y₃` and the
three estimates behind them are already stated there for every `d`. Only the last step changes:
`Ψ_R ≥ e^{-2} R^{-d}` on `B_R` (`one_le_mul_expMask_pow`) and `|B_R| = Rᵈ |B_1|`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `1 ≤ e² Rᵈ Ψ_R(x)` on the Euclidean ball `B_R`. -/
theorem one_le_mul_expMask_pow {R : ℝ} (hR : 0 < R) {x : Vec d} (hx : x ∈ ball (0 : Vec d) R) :
    1 ≤ Real.exp 2 * R ^ d * expMask d R x := by
  have hx' : euclideanNorm (x - 0) < R := hx
  rw [sub_zero] at hx'
  have hn : euclideanNorm x ≤ 2 * R := by linarith
  have he : Real.exp (-2) ≤ Real.exp (-euclideanNorm x / R) := by
    refine Real.exp_le_exp.mpr ?_
    rw [neg_div, neg_le_neg_iff, div_le_iff₀ hR]
    exact hn
  unfold expMask
  rw [Real.rpow_neg hR.le, Real.rpow_natCast]
  calc (1 : ℝ) = Real.exp 2 * R ^ d * ((R ^ d)⁻¹ * Real.exp (-2)) := by
        rw [show Real.exp 2 * R ^ d * ((R ^ d)⁻¹ * Real.exp (-2)) =
            Real.exp 2 * Real.exp (-2) * (R ^ d * (R ^ d)⁻¹) by ring,
          mul_inv_cancel₀ (by positivity), mul_one, ← Real.exp_add]
        norm_num
    _ ≤ _ := by gcongr

/-- **(4.131)-(4.135) for a fixed field, in every dimension**: there is `K` such that for every
`R ≥ 1`, every potential `φ` with measurable weak gradient `g` satisfying the hypotheses of the heat
calculus and every `|e| ≤ 1`, with `c = (φ ∗ Φ_R)(0)`,
`⨍_{B_R} |φ - c|² ≤ K (Y₁ + Y₂ + 1 + Y₃)`, where `Y₁ = ∫∫ Ψ_R(y)|y|²|∇φ ∗ Φ_R(τy)|²`,
`Y₂ = ∫ W_R(x) ∫ Φ_{x,1} |e + g|²` and `Y₃ = ∫₁^{R²} ∫ Ψ_R(y) |∇φ ∗ Φ_{√t}(y)|²`, provided these
integrands are integrable. -/
theorem exists_ballOscillation_le_general :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℝ, 1 ≤ R → ∀ (φ : Vec d → ℝ) (g : Vec d → Vec d),
      HeatCalculusData φ g → Measurable g → ∀ e : Vec d, euclideanSq e ≤ 1 →
      (∀ x, Integrable (fun y => heatKernel x 1 y * euclideanSq (e + g y))) →
      Integrable (firstIntegrand R g) (firstMeasure d) →
      Integrable (smallIntegrand R (fun y => e + g y)) →
      Integrable (largeIntegrand R g) (largeMeasure d R) →
      ⨍ x in ball (0 : Vec d) R, (φ x - ∫ y, heatKernel 0 R y * φ y) ^ 2 ≤
        K * ((∫ p, firstIntegrand R g p ∂firstMeasure d) +
          (∫ x, smallIntegrand R (fun y => e + g y) x) + 1 +
          ∫ p, largeIntegrand R g p ∂largeMeasure d R) := by
  obtain ⟨CP, hCP, hL⟩ := lemma_4_19 (d := d)
  set CJ : ℝ := 2 ^ ((d : ℝ) / 2) * Real.exp 2 with hCJ
  set κ : ℝ := expHeatMass d with hκ
  set m : ℝ := oscMass d with hm
  have hCJ0 : 0 < CJ := by positivity
  have hκ0 : 0 < κ := expHeatMass_pos
  have hm0 : 0 < m := oscMass_pos
  set a₀ : ℝ := 2 * CJ * κ⁻¹ with ha₀
  set b₀ : ℝ := 2 * CJ * m with hb₀
  have ha₀0 : 0 ≤ a₀ := by positivity
  have hb₀0 : 0 ≤ b₀ := by positivity
  set V : ℝ := volume.real (ball (0 : Vec d) 1) with hV
  have hV0 : 0 < V := ENNReal.toReal_pos (volume_ball_ne_zero one_pos) (volume_ball_ne_top one_pos)
  refine ⟨Real.exp 2 / V * CP * (1 + a₀ + b₀), by positivity, ?_⟩
  intro R hR φ g H hgm e he hZ h1 h2 h3
  have hR0 : 0 < R := by linarith
  set c : ℝ := ∫ y, heatKernel 0 R y * φ y with hc
  have Hf := H.sub_const c
  set Y₁ : ℝ := ∫ p, firstIntegrand R g p ∂firstMeasure d with hY₁
  set Y₂ : ℝ := ∫ x, smallIntegrand R (fun y => e + g y) x with hY₂
  set Y₃ : ℝ := ∫ p, largeIntegrand R g p ∂largeMeasure d R with hY₃
  have hF0 : ∀ p, 0 ≤ firstIntegrand R g p := fun p => by
    unfold firstIntegrand
    have := (expMask_pos hR0 p.1).le
    positivity
  have hZ0 : ∀ x, 0 ≤ ∫ y, heatKernel x 1 y * euclideanSq (e + g y) := fun x =>
    integral_nonneg fun y => mul_nonneg (heatKernel_nonneg x 1 y) (euclideanSq_nonneg _)
  have hS0 : ∀ x, 0 ≤ smallIntegrand R (fun y => e + g y) x := fun x =>
    mul_nonneg (oscWeight_pos hR0 x).le (hZ0 x)
  have hL0 : ∀ p, 0 ≤ largeIntegrand R g p := fun p => by
    unfold largeIntegrand
    have := (expMask_pos hR0 p.2).le
    positivity
  have hY₁0 : 0 ≤ Y₁ := integral_nonneg hF0
  have hY₂0 : 0 ≤ Y₂ := integral_nonneg hS0
  have hY₃0 : 0 ≤ Y₃ := integral_nonneg hL0
  -- (4.131): Lemma 4.19 at `σ = 1`
  have hL' := hL R 1 hR0 one_pos le_rfl (fun y => φ y - c) Hf.aestronglyMeasurable
    (Hf.lintegral_expMask_lt_top R hR0)
  rw [one_mul] at hL'
  have hsplit : Ioc (0 : ℝ) (R ^ 2) = Ioc 0 1 ∪ Ioc 1 (R ^ 2) :=
    (Ioc_union_Ioc_eq_Ioc zero_le_one (by nlinarith)).symm
  rw [hsplit, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)] at hL'
  -- the first term
  have hT1 := (H.lintegral_first_le hgm hR0).trans_eq
    (ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall hF0)).symm
  -- the small scales
  have hGm : Measurable (fun y => euclideanSq (e + g y)) := by
    unfold euclideanSq dot
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp (measurable_const.add hgm)).mul
        ((measurable_pi_apply i).comp (measurable_const.add hgm))
  have hk : ∫⁻ y, ENNReal.ofReal (expMask d R y * euclideanSq (e + g y)) ≤
      ENNReal.ofReal κ⁻¹ * ENNReal.ofReal Y₂ := by
    refine (lintegral_expMask_mul_le hR hGm).trans (mul_le_mul' le_rfl ?_)
    rw [hY₂, ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall hS0)]
    refine lintegral_mono fun x => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hZ x) (Eventually.of_forall fun y =>
      mul_nonneg (heatKernel_nonneg x 1 y) (euclideanSq_nonneg _)),
      ← ENNReal.ofReal_mul (expMask_pos hR0 x).le]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (expMask_le_oscWeight hR0 x) (hZ0 x))
  have hT2 := (H.lintegral_small_le hR c).trans
    (mul_le_mul' le_rfl ((HeatCalculusData.lintegral_grad_le hgm hR0 he).trans
      (add_le_add (mul_le_mul' le_rfl hk) le_rfl)))
  -- the large scales
  have hT3 := (H.lintegral_large_eq hgm R c).trans
    (ofReal_integral_eq_lintegral_ofReal h3 (Eventually.of_forall hL0)).symm
  -- (4.135)
  set M : ℝ := CP * (Y₁ + a₀ * Y₂ + b₀ + Y₃) with hM
  have hM0 : 0 ≤ M := by positivity
  have hA0 : 0 ≤ κ⁻¹ * Y₂ := by positivity
  have hB0 : 0 ≤ CJ * (2 * (κ⁻¹ * Y₂) + 2 * m) := by positivity
  have e1 : ENNReal.ofReal (CJ * (2 * (κ⁻¹ * Y₂) + 2 * m)) = ENNReal.ofReal CJ *
      (2 * (ENNReal.ofReal κ⁻¹ * ENNReal.ofReal Y₂) + 2 * ENNReal.ofReal m) := by
    rw [ENNReal.ofReal_mul hCJ0.le, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_mul (p := 2) (by norm_num),
      ENNReal.ofReal_mul (inv_pos.mpr hκ0).le, ENNReal.ofReal_ofNat]
  have hMeq : M = CP * Y₁ + CP * (CJ * (2 * (κ⁻¹ * Y₂) + 2 * m) + Y₃) := by
    rw [hM, ha₀, hb₀]
    ring
  have hΨf : ∫⁻ y, ENNReal.ofReal (expMask d R y * (φ y - c) ^ 2) ≤ ENNReal.ofReal M := by
    calc ∫⁻ y, ENNReal.ofReal (expMask d R y * (φ y - c) ^ 2)
        ≤ ENNReal.ofReal CP * ENNReal.ofReal Y₁ + ENNReal.ofReal CP *
            (ENNReal.ofReal (CJ * (2 * (κ⁻¹ * Y₂) + 2 * m)) + ENNReal.ofReal Y₃) := by
          refine hL'.trans ?_
          rw [e1]
          exact add_le_add (mul_le_mul' le_rfl hT1) (mul_le_mul' le_rfl (add_le_add hT2 hT3.le))
      _ = ENNReal.ofReal M := by
          rw [hMeq, ENNReal.ofReal_add (mul_nonneg hCP.le hY₁0)
              (mul_nonneg hCP.le (add_nonneg hB0 hY₃0)),
            ENNReal.ofReal_mul hCP.le, ENNReal.ofReal_mul hCP.le,
            ENNReal.ofReal_add hB0 hY₃0]
  -- `Ψ_R ≥ e^{-2} R^{-d}` on `B_R`
  have hint : Integrable (fun x => (φ x - c) ^ 2) (volume.restrict (ball (0 : Vec d) R)) :=
    (Hf.memLp_ball R hR0).integrable_sq
  have hball : ∫ x in ball (0 : Vec d) R, (φ x - c) ^ 2 ≤ Real.exp 2 * R ^ d * M := by
    have hK0 : 0 ≤ Real.exp 2 * R ^ d := by positivity
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK0 hM0)).mp ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => sq_nonneg _)]
    calc ∫⁻ x in ball (0 : Vec d) R, ENNReal.ofReal ((φ x - c) ^ 2)
        ≤ ∫⁻ x in ball (0 : Vec d) R, ENNReal.ofReal
            (Real.exp 2 * R ^ d * (expMask d R x * (φ x - c) ^ 2)) := by
          refine setLIntegral_mono' (measurableSet_ball 0 R) fun x hx => ENNReal.ofReal_le_ofReal ?_
          have := one_le_mul_expMask_pow hR0 hx
          have h2 := sq_nonneg (φ x - c)
          nlinarith
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp 2 * R ^ d * (expMask d R x * (φ x - c) ^ 2)) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (Real.exp 2 * R ^ d) *
            ∫⁻ x, ENNReal.ofReal (expMask d R x * (φ x - c) ^ 2) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun x => ?_
          rw [ENNReal.ofReal_mul hK0]
      _ ≤ ENNReal.ofReal (Real.exp 2 * R ^ d) * ENNReal.ofReal M := by gcongr
      _ = _ := (ENNReal.ofReal_mul hK0).symm
  have hvol : volume.real (ball (0 : Vec d) R) = R ^ d * V := by
    have h := volume_real_ball (d := d) hR0
    have h1 := volume_real_ball (d := d) (one_pos : (0 : ℝ) < 1)
    rw [h, hV, h1, one_pow, one_mul]
  rw [setAverage_eq, hvol, smul_eq_mul]
  calc (R ^ d * V)⁻¹ * ∫ x in ball (0 : Vec d) R, (φ x - c) ^ 2
      ≤ (R ^ d * V)⁻¹ * (Real.exp 2 * R ^ d * M) :=
        mul_le_mul_of_nonneg_left hball (by positivity)
    _ = Real.exp 2 / V * CP * (Y₁ + a₀ * Y₂ + b₀ + Y₃) := by
        rw [hM]
        field_simp
    _ ≤ _ := by
        rw [mul_assoc (Real.exp 2 / V * CP)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [mul_nonneg ha₀0 hY₁0, mul_nonneg ha₀0 hY₃0, mul_nonneg hb₀0 hY₁0,
          mul_nonneg hb₀0 hY₂0, mul_nonneg hb₀0 hY₃0, mul_nonneg ha₀0 hY₂0]

end QSH

end
