import QuantitativeStochasticHomogenization.Ch06.Sec01.Proposition62Y3Far
import QuantitativeStochasticHomogenization.Ch06.Sec01.Proposition62SmallScale
import QuantitativeStochasticHomogenization.Ch06.Sec01.BallOscillationGeneral
import QuantitativeStochasticHomogenization.Ch06.Sec01.HighContrastEnergyBounds
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGrowth
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianL2

/-!
# Proposition 6.2, (6.13): the assembly

Armstrong, Kuusi and Mourrat, Proposition 6.2, (6.13) (AKM 15582-15587; proof AKM 15618-15620:
"the same argument as Lemma 6.1, except that instead of appealing to Theorem 4.24 we instead use
the corrector bounds in Proposition 3.21").

Filled gap (fill (3) of rw09d, approved lc-coord2 9 Dec 19:56Z; route (A), approved lc-coord2
2026-12-12): the oscillation through Lemma 4.19 as for (6.14) and (6.15) (AKM 15612-15613), in the
form (4.131)-(4.135) (`exists_ballOscillation_le_general`), with `Y₂` from part (i)
(`exists_fluxCorrector_smallScale_bound`), `Y₃` from part (ii)
(`integrable_and_integral_largeIntegrand_le`) and `Y₁` here (the far points `|τy| ≥ R⁴` by the
change of variables `x = τy`). Parameters: C1 as amended (rw613c; lc-chk2 slip in C1, literal form
not reachable through fill (2)): `σ = (s + d)/2`, `s' = (5s + 3d)/8`, `ε = 16s/(5s + 3d)`,
`β_in = min(c/2, 1/(4d))`; see `exists_entry_oscillation_rate` and CORRESPONDENCE.md.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The bridge from the Gaussian energies of part (i) -/

/-- The constant of the `Ψ_{2R}` bridge. -/
def expMaskBridgeConst (d : ℕ) : ℝ := (expHeatMass d)⁻¹ * smallScaleWeightConst d

theorem expMaskBridgeConst_nonneg (d : ℕ) : 0 ≤ expMaskBridgeConst d :=
  mul_nonneg (inv_nonneg.mpr expHeatMass_pos.le) (smallScaleWeightConst_nonneg d)

/-- **The `hY2` bridge** (C1 of ra-rw613b2, at every radius `ρ ≥ R`): if
`∫ Φ(r, ·)|G|² ≤ B (1 + log r)²` for every `r ≥ R²`, then `∫ Ψ_ρ|G|² ≤ C B (1 + log ρ)²`:
`Ψ_ρ ≤ κ⁻¹ Ψ_ρ ∗ Φ(1)`, `Ψ_ρ ≤ W_ρ`, and the weighted small-scale bound of part (i) at the radius
`ρ` and the time `1`. -/
theorem lintegral_expMask_le_of_heatEnergy {R ρ B : ℝ} {G : Vec d → Vec d} (hR : 1 ≤ R)
    (hRρ : R ≤ ρ) (hB : 0 ≤ B) (hG : Measurable G)
    (hE : ∀ r, R ^ 2 ≤ r → ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel r y) *
      ENNReal.ofReal (euclideanSq (G y)) ≤ ENNReal.ofReal (B * (1 + Real.log r) ^ 2)) :
    ∫⁻ y, ENNReal.ofReal (expMask d ρ y * euclideanSq (G y)) ≤
      ENNReal.ofReal (expMaskBridgeConst d * B * (1 + Real.log ρ) ^ 2) := by
  have hρ1 : 1 ≤ ρ := hR.trans hRρ
  have hρ0 : 0 < ρ := by linarith
  have hsq : Measurable (fun y => euclideanSq (G y)) := measurable_euclideanSq_vec.comp hG
  have hF : Measurable (fun y => ENNReal.ofReal (euclideanSq (G y))) :=
    ENNReal.measurable_ofReal.comp hsq
  have hE' : ∀ r, ρ ^ 2 ≤ r → ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel r y) *
      ENNReal.ofReal (euclideanSq (G y)) ≤ ENNReal.ofReal (B * (1 + Real.log r) ^ 2) :=
    fun r hr => hE r (le_trans (pow_le_pow_left₀ (by linarith) hRρ 2) hr)
  have hW := lintegral_oscWeight_heat_le (d := d) hρ1 one_pos (by nlinarith) hB hF hE'
  have hκ : 0 ≤ (expHeatMass d)⁻¹ := inv_nonneg.mpr expHeatMass_pos.le
  calc ∫⁻ y, ENNReal.ofReal (expMask d ρ y * euclideanSq (G y))
      ≤ ENNReal.ofReal (expHeatMass d)⁻¹ * ∫⁻ x, ENNReal.ofReal (expMask d ρ x) *
          ∫⁻ y, ENNReal.ofReal (heatKernel x 1 y * euclideanSq (G y)) :=
        lintegral_expMask_mul_le hρ1 hsq
    _ ≤ ENNReal.ofReal (expHeatMass d)⁻¹ * ∫⁻ x, ENNReal.ofReal (oscWeight d ρ x) *
          ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel 1 (y - x)) *
            ENNReal.ofReal (euclideanSq (G y)) := by
        refine mul_le_mul' le_rfl (lintegral_mono fun x => mul_le_mul'
          (ENNReal.ofReal_le_ofReal (expMask_le_oscWeight hρ0 x))
          (le_of_eq (lintegral_congr fun y => ?_)))
        rw [← ENNReal.ofReal_mul (euclideanHeatKernel_nonneg zero_le_one _)]
        simp only [heatKernel, one_pow]
    _ ≤ ENNReal.ofReal (expHeatMass d)⁻¹ *
          ENNReal.ofReal (smallScaleWeightConst d * B * (1 + Real.log ρ) ^ 2) :=
        mul_le_mul' le_rfl hW
    _ = _ := by
        rw [← ENNReal.ofReal_mul hκ, expMaskBridgeConst]
        congr 1
        ring

/-- **The unit-scale integrability** that (4.131)-(4.135) asks for: if the Gaussian energy at
the scales `r ≥ R²` is finite, then `Φ_{x,1}|G|²` is integrable for every `x`, since
`Φ(1, y - x) ≤ 2^{d/2} e^{|x|²/4} Φ(2, y) ≤ 2^{d/2} e^{|x|²/4} R^d Φ(2R², y)`. -/
theorem integrable_heatKernel_one_mul_euclideanSq_of_heatEnergy {R B : ℝ} {G : Vec d → Vec d}
    (hR : 1 ≤ R) (hG : Measurable G)
    (hE : ∀ r, R ^ 2 ≤ r → ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel r y) *
      ENNReal.ofReal (euclideanSq (G y)) ≤ ENNReal.ofReal (B * (1 + Real.log r) ^ 2))
    (x : Vec d) : Integrable (fun y => heatKernel x 1 y * euclideanSq (G y)) := by
  set t : ℝ := 2 * R ^ 2 with ht
  have ht2 : 2 ≤ t := by rw [ht]; nlinarith
  have hsq : Measurable (fun y => euclideanSq (G y)) := measurable_euclideanSq_vec.comp hG
  have hΦ0 : ∀ y, 0 ≤ euclideanHeatKernel t y * euclideanSq (G y) := fun y =>
    mul_nonneg (euclideanHeatKernel_nonneg (by linarith) y) (euclideanSq_nonneg _)
  have hΦi : Integrable (fun y => euclideanHeatKernel t y * euclideanSq (G y)) := by
    refine ⟨((continuous_euclideanHeatKernel t).measurable.mul hsq).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hΦ0)).mpr ?_⟩
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun y =>
      ENNReal.ofReal_mul (euclideanHeatKernel_nonneg (by linarith) y)))
      ((hE t (by rw [ht]; nlinarith)).trans_lt ENNReal.ofReal_lt_top)
  set c : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (euclideanSq x / 4) *
    (t / 2) ^ ((d : ℝ) / 2) with hc
  refine (hΦi.const_mul c).mono' ((measurable_heatKernel x 1).mul hsq).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (heatKernel_nonneg x 1 y)
    (euclideanSq_nonneg _)), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (euclideanSq_nonneg _)
  have h1 := euclideanHeatKernel_le_shift (d := d) one_pos (y - x) x
  simp only [sub_add_cancel, mul_one] at h1
  have h2 := euclideanHeatKernel_le_mul (d := d) two_pos ht2 y
  have hk : heatKernel x 1 y = euclideanHeatKernel 1 (y - x) := by
    simp only [heatKernel, one_pow]
  rw [hk]
  calc euclideanHeatKernel 1 (y - x)
      ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (euclideanSq x / 4) * euclideanHeatKernel 2 y := h1
    _ ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (euclideanSq x / 4) *
          ((t / 2) ^ ((d : ℝ) / 2) * euclideanHeatKernel t y) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = c * euclideanHeatKernel t y := by rw [hc]; ring

/-! ## The first term `Y₁` -/

/-- The change of variables `x = τy` in `ℝ^d`, in `[0, ∞]`. -/
theorem lintegral_comp_smul_vec {τ : ℝ} (hτ : 0 < τ) (h : Vec d → ℝ≥0∞) :
    ∫⁻ y, h (τ • y) = ENNReal.ofReal ((τ ^ d)⁻¹) * ∫⁻ x, h x := by
  calc ∫⁻ y, h (τ • y) = ∫⁻ x, h x ∂Measure.map (fun y : Vec d => τ • y) volume :=
        (lintegral_map_equiv h
          (Homeomorph.smul (isUnit_iff_ne_zero.2 hτ.ne').unit).toMeasurableEquiv).symm
    _ = _ := by
        rw [Measure.map_addHaar_smul volume hτ.ne', lintegral_smul_measure,
          Module.finrank_fin_fun, abs_of_pos (inv_pos.mpr (pow_pos hτ d)), smul_eq_mul]

/-- The constant of the far points of `Y₁`. -/
def firstFarConst (d : ℕ) : ℝ := (2 : ℝ) ^ (2 * d + 2) * (Nat.factorial (d + 2) : ℝ)

theorem firstFarConst_pos (d : ℕ) : 0 < firstFarConst d := by
  unfold firstFarConst; positivity

/-- **The weight of `Y₁` at the far points**: for `0 < τ ≤ 1` and `τ|y| ≥ R⁴`,
`Ψ_R(y)|y|² ≤ C τ^d Ψ_{2R}(τy)`, since `|y|²e^{-|y|/(2R)} ≤ C R^{d+2} |y|^{-d}` and
`(τ|y|)^d ≥ R^{4d} ≥ R^{d+2}`. -/
theorem expMask_mul_sq_le_far (hd : 1 ≤ d) {R τ : ℝ} (hR : 1 ≤ R) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {y : Vec d} (hfar : R ^ 4 ≤ τ * euclideanNorm y) :
    expMask d R y * euclideanNorm y ^ 2 ≤
      firstFarConst d * τ ^ d * expMask d (2 * R) (τ • y) := by
  have hR0 : 0 < R := by linarith
  have hRne : R ≠ 0 := hR0.ne'
  have hτy : euclideanNorm (τ • y) = τ * euclideanNorm y := by
    rw [euclideanNorm_smul_abs, abs_of_pos hτ0]
  set n := euclideanNorm y
  have hn0 : 0 ≤ n := euclideanNorm_nonneg y
  have htn : 1 ≤ τ * n := (one_le_pow₀ hR).trans hfar
  have hnpos : 0 < n := lt_of_le_of_ne hn0 fun h => by
    rw [← h, mul_zero] at htn; linarith
  set u := n / (2 * R) with hu
  have hu0 : 0 ≤ u := by positivity
  have hnu : n = 2 * R * u := by
    rw [hu]
    field_simp
  -- `e^{-n/R} ≤ e^{-u} e^{-τn/(2R)}`
  have hexp : Real.exp (-n / R) ≤ Real.exp (-u) * Real.exp (-(τ * n) / (2 * R)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 : τ * n / (2 * R) ≤ n / (2 * R) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have h2 : -n / R = -u + -(n / (2 * R)) := by
      rw [hu]
      ring
    rw [h2, neg_div]
    linarith
  -- `e^{-u} n^{d+2} ≤ (d + 2)! (2R)^{d+2}`
  have hfact : Real.exp (-u) * n ^ (d + 2) ≤
      (Nat.factorial (d + 2) : ℝ) * (2 * R) ^ (d + 2) := by
    have h := Real.pow_div_factorial_le_exp u hu0 (d + 2)
    have hf : (0 : ℝ) < (Nat.factorial (d + 2) : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [div_le_iff₀ hf] at h
    have he : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [hnu, mul_pow]
    calc Real.exp (-u) * ((2 * R) ^ (d + 2) * u ^ (d + 2))
        = (2 * R) ^ (d + 2) * (Real.exp (-u) * u ^ (d + 2)) := by ring
      _ ≤ (2 * R) ^ (d + 2) *
            (Real.exp (-u) * (Real.exp u * (Nat.factorial (d + 2) : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
            (by positivity)
      _ = _ := by
          rw [← mul_assoc (Real.exp (-u)), he]
          ring
  -- `R^{2d+2} ≤ R^d (τn)^d`
  have hRpow : R ^ (2 * d + 2) ≤ R ^ d * (τ * n) ^ d := by
    have h1 : R ^ (d + 2) ≤ R ^ (4 * d) := pow_le_pow_right₀ hR (by omega)
    have h2 : R ^ (4 * d) ≤ (τ * n) ^ d := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hfar d
    calc R ^ (2 * d + 2) = R ^ d * R ^ (d + 2) := by
          rw [← pow_add]
          congr 1
          omega
      _ ≤ R ^ d * (τ * n) ^ d := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  -- the key inequality, multiplied by `R^d (2R)^d n^d`
  have hkey : Real.exp (-u) * n ^ 2 * (R ^ d)⁻¹ ≤
      firstFarConst d * τ ^ d * ((2 * R) ^ d)⁻¹ := by
    have hM : 0 < R ^ d * (2 * R) ^ d * n ^ d := by positivity
    refine le_of_mul_le_mul_right ?_ hM
    have hL : Real.exp (-u) * n ^ 2 * (R ^ d)⁻¹ * (R ^ d * (2 * R) ^ d * n ^ d) =
        (2 * R) ^ d * (Real.exp (-u) * n ^ (d + 2)) := by
      calc Real.exp (-u) * n ^ 2 * (R ^ d)⁻¹ * (R ^ d * (2 * R) ^ d * n ^ d)
          = Real.exp (-u) * n ^ 2 * ((R ^ d)⁻¹ * (R ^ d * ((2 * R) ^ d * n ^ d))) := by ring
        _ = _ := by
            rw [inv_mul_cancel_left₀ (pow_ne_zero _ hRne)]
            ring
    have hR' : firstFarConst d * τ ^ d * ((2 * R) ^ d)⁻¹ * (R ^ d * (2 * R) ^ d * n ^ d) =
        firstFarConst d * (R ^ d * (τ * n) ^ d) := by
      calc firstFarConst d * τ ^ d * ((2 * R) ^ d)⁻¹ * (R ^ d * (2 * R) ^ d * n ^ d)
          = firstFarConst d * τ ^ d * (((2 * R) ^ d)⁻¹ * ((2 * R) ^ d * (R ^ d * n ^ d))) := by
            ring
        _ = _ := by
            rw [inv_mul_cancel_left₀ (pow_ne_zero _ (by positivity))]
            ring
    rw [hL, hR']
    calc (2 * R) ^ d * (Real.exp (-u) * n ^ (d + 2))
        ≤ (2 * R) ^ d * ((Nat.factorial (d + 2) : ℝ) * (2 * R) ^ (d + 2)) :=
          mul_le_mul_of_nonneg_left hfact (by positivity)
      _ = firstFarConst d * R ^ (2 * d + 2) := by
          unfold firstFarConst
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hRpow (firstFarConst_pos d).le
  unfold expMask
  rw [hτy, Real.rpow_neg hR0.le, Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * R), Real.rpow_natCast,
    Real.rpow_natCast]
  calc (R ^ d)⁻¹ * Real.exp (-n / R) * n ^ 2
      ≤ (R ^ d)⁻¹ * (Real.exp (-u) * Real.exp (-(τ * n) / (2 * R))) * n ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by positivity))
          (by positivity)
    _ = Real.exp (-u) * n ^ 2 * (R ^ d)⁻¹ * Real.exp (-(τ * n) / (2 * R)) := by ring
    _ ≤ firstFarConst d * τ ^ d * ((2 * R) ^ d)⁻¹ * Real.exp (-(τ * n) / (2 * R)) :=
        mul_le_mul_of_nonneg_right hkey (Real.exp_pos _).le
    _ = _ := by ring

/-- **The first term `Y₁` of (4.131)**, deterministic: if `|g_l ∗ Φ(R²)(y)| ≤ C_b R^{-b}` for
`1 + |y| ≤ 2R⁴` and `∫ Ψ_{2R}|g|² ≤ K`, then `Y₁ ≤ C(d)(C_b² R^{2-2b} + K)`. The far points
`1 + |τy| > 2R⁴` by `expMask_mul_sq_le_far`, the change of variables `x = τy` and Jensen at the time
`R²`. Filled gap (fill (3) of rw09d): the far points of `Y₁` (C4 of fc-rw613b2). -/
theorem integrable_and_integral_firstIntegrand_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R b Cb K : ℝ) (g : Vec d → Vec d), 1 ≤ R → 0 ≤ Cb → 0 ≤ K →
      Measurable g →
      (∀ (y : Vec d) (l : Fin d), 1 + euclideanNorm y ≤ 2 * R ^ 4 →
        |heatConv (R ^ 2) (fun z => g z l) y| ≤ Cb * R ^ (-b)) →
      ∫⁻ y, ENNReal.ofReal (expMask d (2 * R) y * euclideanSq (g y)) ≤ ENNReal.ofReal K →
      Integrable (firstIntegrand R g) (firstMeasure d) ∧
        ∫ p, firstIntegrand R g p ∂firstMeasure d ≤ C * (Cb ^ 2 * R ^ (2 - 2 * b) + K) := by
  set κ : ℝ := Real.exp 2 * (2 : ℝ) ^ ((d : ℝ) / 2)
  set m : ℝ := oscMass d with hm
  have hm0 : 0 < m := oscMass_pos
  have hc₁ := firstFarConst_pos d
  have hκ0 : 0 < κ := by positivity
  refine ⟨m * d + firstFarConst d * κ, by positivity, ?_⟩
  intro R b Cb K g hR hCb hK hg hnear hY2
  have hR0 : 0 < R := by linarith
  set v : Vec d → Vec d := fun x => ∫ z, heatKernel x R z • g z with hv
  have hvm : Measurable v := measurable_integral_heatKernel_smul (α := Vec d)
    (G := fun _ => g) (hg.comp measurable_snd) measurable_id measurable_const
  have hF : ∀ p : Vec d × ℝ, firstIntegrand R g p =
      expMask d R p.1 * euclideanNorm p.1 ^ 2 * euclideanSq (v (p.2 • p.1)) := by
    intro p
    simp only [firstIntegrand, smul_zero, add_zero, hv]
    rw [euclideanNorm_sq_eq (∫ z, heatKernel (p.2 • p.1) R z • g z)]
  have hFm : Measurable (firstIntegrand R g) := by
    rw [show firstIntegrand R g = fun p : Vec d × ℝ =>
      expMask d R p.1 * euclideanNorm p.1 ^ 2 * euclideanSq (v (p.2 • p.1)) from funext hF]
    exact (((continuous_expMask R).measurable.comp measurable_fst).mul
      ((continuous_euclideanNorm_weight.measurable.comp measurable_fst).pow_const 2)).mul
      (measurable_euclideanSq_vec.comp (hvm.comp (measurable_snd.smul measurable_fst)))
  have hF0 : ∀ p, 0 ≤ firstIntegrand R g p := fun p => by
    rw [hF]
    have := (expMask_pos hR0 p.1).le
    have := euclideanSq_nonneg (v (p.2 • p.1))
    positivity
  set D : ℝ := d * (Cb * R ^ (-b)) ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  set h : Vec d → ℝ≥0∞ := fun x => ENNReal.ofReal (expMask d (2 * R) x * euclideanSq (v x))
    with hh
  -- the pointwise bound at `τ ∈ (0, 1]`
  have hpt : ∀ (τ : ℝ), 0 < τ → τ ≤ 1 → ∀ y : Vec d,
      ENNReal.ofReal (firstIntegrand R g (y, τ)) ≤
        ENNReal.ofReal (expMask d R y * euclideanNorm y ^ 2 * D) +
          ENNReal.ofReal (firstFarConst d * τ ^ d) * h (τ • y) := by
    intro τ hτ0 hτ1 y
    rw [hF]
    have hE0 := (expMask_pos hR0 y).le
    by_cases hn : 1 + euclideanNorm (τ • y) ≤ 2 * R ^ 4
    · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_left
        (euclideanSq_heatAverage_le_of_near hCb hR0 hnear hn) (by positivity)
    · push Not at hn
      have hfar : R ^ 4 ≤ τ * euclideanNorm y := by
        rw [euclideanNorm_smul_abs, abs_of_pos hτ0] at hn
        have : 1 ≤ R ^ 4 := one_le_pow₀ hR
        linarith
      refine le_add_left ?_
      simp only [hh]
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      exact (mul_le_mul_of_nonneg_right (expMask_mul_sq_le_far hd hR hτ0 hτ1 hfar)
        (euclideanSq_nonneg _)).trans_eq (by ring)
  -- the `y`-integral at `τ ∈ (0, 1]`
  have hA : ∫⁻ y, ENNReal.ofReal (expMask d R y * euclideanNorm y ^ 2 * D) ≤
      ENNReal.ofReal (R ^ 2 * m * D) := by
    calc ∫⁻ y, ENNReal.ofReal (expMask d R y * euclideanNorm y ^ 2 * D)
        ≤ ∫⁻ y, ENNReal.ofReal (R ^ 2 * D) * ENNReal.ofReal (oscWeight d R y) := by
          refine lintegral_mono fun y => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right
            (expMask_mul_sq_le_oscWeight hR0 y) hD0).trans_eq (by ring))
      _ = ENNReal.ofReal (R ^ 2 * D) * ENNReal.ofReal m := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hm, ← integral_oscWeight hR0,
            ofReal_integral_eq_lintegral_ofReal (integrable_oscWeight hR0)
              (Eventually.of_forall fun y => (oscWeight_pos hR0 y).le)]
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  have hJ : ∫⁻ x, h x ≤ ENNReal.ofReal κ * ENNReal.ofReal K := by
    have hJ0 := lintegral_expMask_mul_euclideanSq_heatAverage_le hg (ρ := 2 * R) (t := R ^ 2)
      (by positivity) (by positivity) (by nlinarith)
    rw [Real.sqrt_sq hR0.le] at hJ0
    exact hJ0.trans (mul_le_mul' le_rfl hY2)
  have hAm : Measurable (fun y : Vec d =>
      ENNReal.ofReal (expMask d R y * euclideanNorm y ^ 2 * D)) :=
    ENNReal.measurable_ofReal.comp (((continuous_expMask R).measurable.mul
      (continuous_euclideanNorm_weight.measurable.pow_const 2)).mul_const D)
  set M : ℝ := R ^ 2 * m * D + firstFarConst d * (κ * K) with hM
  have hslice : ∀ τ ∈ Ioc (0 : ℝ) 1,
      ∫⁻ y, ENNReal.ofReal (firstIntegrand R g (y, τ)) ≤ ENNReal.ofReal M := by
    intro τ hτ
    have hcv := lintegral_comp_smul_vec (d := d) hτ.1 h
    calc ∫⁻ y, ENNReal.ofReal (firstIntegrand R g (y, τ))
        ≤ ∫⁻ y, (ENNReal.ofReal (expMask d R y * euclideanNorm y ^ 2 * D) +
            ENNReal.ofReal (firstFarConst d * τ ^ d) * h (τ • y)) :=
          lintegral_mono fun y => hpt τ hτ.1 hτ.2 y
      _ = (∫⁻ y, ENNReal.ofReal (expMask d R y * euclideanNorm y ^ 2 * D)) +
            ENNReal.ofReal (firstFarConst d * τ ^ d) * ∫⁻ y, h (τ • y) := by
          rw [lintegral_add_left hAm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = (∫⁻ y, ENNReal.ofReal (expMask d R y * euclideanNorm y ^ 2 * D)) +
            ENNReal.ofReal (firstFarConst d) * ∫⁻ x, h x := by
          rw [hcv, ← mul_assoc, ← ENNReal.ofReal_mul (by have := hτ.1; positivity)]
          congr 3
          exact mul_inv_cancel_right₀ (pow_ne_zero _ hτ.1.ne') _
      _ ≤ ENNReal.ofReal (R ^ 2 * m * D) +
            ENNReal.ofReal (firstFarConst d) * (ENNReal.ofReal κ * ENNReal.ofReal K) :=
          add_le_add hA (mul_le_mul' le_rfl hJ)
      _ = ENNReal.ofReal M := by
          rw [hM, ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul hc₁.le, ENNReal.ofReal_mul hκ0.le]
  have hprod : ∫⁻ p, ENNReal.ofReal (firstIntegrand R g p) ∂firstMeasure d ≤
      ENNReal.ofReal M := by
    show ∫⁻ p, ENNReal.ofReal (firstIntegrand R g p)
        ∂((volume : Measure (Vec d)).prod (volume.restrict (Ioc (0 : ℝ) 1))) ≤ _
    rw [lintegral_prod_symm _ hFm.ennreal_ofReal.aemeasurable]
    calc ∫⁻ τ in Ioc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (firstIntegrand R g (y, τ))
        ≤ ∫⁻ _τ in Ioc (0 : ℝ) 1, ENNReal.ofReal M := setLIntegral_mono' measurableSet_Ioc hslice
      _ = ENNReal.ofReal M := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
  have hint : Integrable (firstIntegrand R g) (firstMeasure d) :=
    ⟨hFm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hF0)).mpr (hprod.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  have hM0 : 0 ≤ M := by positivity
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hF0) hFm.aestronglyMeasurable]
  refine (ENNReal.toReal_le_of_le_ofReal hM0 hprod).trans ?_
  have hRb : R ^ 2 * (R ^ (-b)) ^ 2 = R ^ (2 - 2 * b) := by
    rw [← Real.rpow_natCast (R ^ (-b)) 2, ← Real.rpow_mul hR0.le, ← Real.rpow_natCast R 2,
      ← Real.rpow_add hR0]
    congr 1
    push_cast
    ring
  have hMeq : M = m * d * (Cb ^ 2 * R ^ (2 - 2 * b)) + firstFarConst d * κ * K := by
    rw [hM, hD, ← hRb]
    ring
  rw [hMeq]
  have hP0 : 0 ≤ Cb ^ 2 * R ^ (2 - 2 * b) := by positivity
  have h1 : 0 ≤ m * d := by positivity
  have h2 : 0 ≤ firstFarConst d * κ := by positivity
  nlinarith [mul_nonneg h1 hK, mul_nonneg h2 hP0]

/-! ## (6.13) for one entry, deterministic -/

/-- **(6.13) for one scalar potential, deterministic** (fill (3)): if `φ` has measurable weak
gradient `g` with the heat calculus, the heat averages of `g` decay like `C_b r^{-b}` at the
points `1 + |y| ≤ 2r⁴` for `r ≥ X'`, `X' ≤ R`, and `∫ Φ(r, ·)|g|² ≤ B (1 + log r)²` for every
`r ≥ R²`, then `⨍_{B_R} |φ - (φ)_R|² ≤ C (C_b² R^{2-2b}/(1 - b) + B (1 + log R)² (X'² + R) + 1)`:
(4.131)-(4.135) at `e = 0` (`exists_ballOscillation_le_general`), `Y₁`, `Y₂` and `Y₃` as above,
and the mean minimizes the square deviation. -/
theorem exists_ballOscillation_le_of_heatRate (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R X' b Cb B : ℝ) (φ : Vec d → ℝ) (g : Vec d → Vec d), 1 ≤ R →
      0 ≤ b → b < 1 → 0 ≤ Cb → 0 ≤ B → HeatCalculusData φ g → Measurable g →
      (∀ (r : ℝ) (y : Vec d) (l : Fin d), X' ≤ r → 1 + euclideanNorm y ≤ 2 * r ^ 4 →
        |heatConv (r ^ 2) (fun z => g z l) y| ≤ Cb * r ^ (-b)) →
      X' ≤ R →
      (∀ r, R ^ 2 ≤ r → ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel r y) *
        ENNReal.ofReal (euclideanSq (g y)) ≤ ENNReal.ofReal (B * (1 + Real.log r) ^ 2)) →
      ballOscillation φ R ≤
        C * (Cb ^ 2 * R ^ (2 - 2 * b) / (1 - b) + B * (1 + Real.log R) ^ 2 * (X' ^ 2 + R) + 1) := by
  obtain ⟨K4, hK4, hosc⟩ := exists_ballOscillation_le_general (d := d)
  obtain ⟨C1, hC1, hY1⟩ := integrable_and_integral_firstIntegrand_le hd
  obtain ⟨C3, hC3, hY3⟩ := integrable_and_integral_largeIntegrand_le (d := d)
  set cB := expMaskBridgeConst d
  set cY := smallScaleWeightConst d with hcY
  have hcB0 : 0 ≤ cB := expMaskBridgeConst_nonneg d
  have hcY0 : 0 ≤ cY := smallScaleWeightConst_nonneg d
  set A : ℝ := C1 + C3
  set Bc : ℝ := 4 * cB * (C1 + C3) + cY
  have hA0 : 0 ≤ A := by positivity
  have hBc0 : 0 ≤ Bc := by positivity
  refine ⟨K4 * (A + Bc + 1), by positivity, ?_⟩
  intro R X' b Cb B φ g hR hb0 hb1 hCb hB H hg hnear hXR hE
  have hR0 : 0 < R := by linarith
  set L : ℝ := (1 + Real.log R) ^ 2 with hL
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  set K : ℝ := cB * B * (1 + Real.log (2 * R)) ^ 2 with hKdef
  have hK0 : 0 ≤ K := by positivity
  have hKb := lintegral_expMask_le_of_heatEnergy hR (by linarith : R ≤ 2 * R) hB hg hE
  obtain ⟨hI1, hY1b⟩ := hY1 R b Cb K g hR hCb hK0 hg (fun y l hy => hnear R y l hXR hy) hKb
  obtain ⟨hI3, hY3b⟩ := hY3 R X' b Cb K g hR hb1 hCb hK0 hg hnear hKb
  obtain ⟨hI2, hY2b⟩ := integrable_smallIntegrand_and_le hg hR hB hE
  have hZ := integrable_heatKernel_one_mul_euclideanSq_of_heatEnergy hR hg hE
  have hz : (fun y => (0 : Vec d) + g y) = g := funext fun y => zero_add _
  have hmain := hosc R hR φ g H hg 0 (by simp [euclideanSq, dot])
    (by simpa only [zero_add] using hZ) hI1 (by rw [hz]; exact hI2) hI3
  rw [hz] at hmain
  have hmean : ballOscillation φ R ≤
      ⨍ x in ball (0 : Vec d) R, (φ x - ∫ y, heatKernel 0 R y * φ y) ^ 2 :=
    setAverage_sq_sub_setAverage_le (volume_ball_ne_zero' 0 hR0) (volume_ball_ne_top' 0 R)
      (H.memLp_ball R hR0) _
  refine hmean.trans (hmain.trans ?_)
  -- the arithmetic
  have hlog2 : (1 + Real.log (2 * R)) ^ 2 ≤ 4 * L := by
    have h2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hl : Real.log (2 * R) = Real.log 2 + Real.log R :=
      Real.log_mul two_ne_zero hR0.ne'
    have h0 : 0 ≤ 1 + Real.log (2 * R) := by
      rw [hl]
      have := Real.log_nonneg one_le_two
      linarith
    calc (1 + Real.log (2 * R)) ^ 2 ≤ (2 * (1 + Real.log R)) ^ 2 :=
          pow_le_pow_left₀ h0 (by rw [hl]; linarith) 2
      _ = 4 * L := by rw [hL]; ring
  set P : ℝ := Cb ^ 2 * R ^ (2 - 2 * b) with hP
  have hP0 : 0 ≤ P := by positivity
  set Q : ℝ := P / (1 - b) with hQ
  have hPQ : P ≤ Q := by
    rw [hQ, le_div_iff₀ (by linarith)]
    nlinarith
  set W : ℝ := X' ^ 2 + R with hW
  have hW1 : 1 ≤ W := by have := sq_nonneg X'; linarith
  have hL0 : 0 ≤ L := sq_nonneg _
  have hBLW : 0 ≤ B * L * W := by positivity
  have hKL : K ≤ 4 * cB * (B * L) := by
    rw [hKdef]
    calc cB * B * (1 + Real.log (2 * R)) ^ 2 ≤ cB * B * (4 * L) :=
          mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = _ := by ring
  have hKW : K * W ≤ 4 * cB * (B * L * W) := by
    calc K * W ≤ 4 * cB * (B * L) * W := mul_le_mul_of_nonneg_right hKL (by linarith)
      _ = _ := by ring
  have hKKW : K ≤ K * W := le_mul_of_one_le_right hK0 hW1
  have hBL : B * L ≤ B * L * W := le_mul_of_one_le_right (by positivity) hW1
  have a1 : C1 * P ≤ C1 * Q := mul_le_mul_of_nonneg_left hPQ hC1.le
  have a2 : C1 * K ≤ C1 * (4 * cB * (B * L * W)) :=
    mul_le_mul_of_nonneg_left (hKKW.trans hKW) hC1.le
  have a3 : cY * (B * L) ≤ cY * (B * L * W) := mul_le_mul_of_nonneg_left hBL hcY0
  have a4 : C3 * (K * W) ≤ C3 * (4 * cB * (B * L * W)) := mul_le_mul_of_nonneg_left hKW hC3.le
  have hY2' : ∫ x, smallIntegrand R g x ≤ cY * (B * L) := by
    rw [hcY, hL]
    linarith
  have hQ0 : 0 ≤ Q := hP0.trans hPQ
  have e1 : C1 * (P + K) = C1 * P + C1 * K := by ring
  have e3 : C3 * (Q + K * W) = C3 * Q + C3 * (K * W) := by ring
  rw [e1] at hY1b
  rw [e3] at hY3b
  have hsum : (∫ p, firstIntegrand R g p ∂firstMeasure d) + (∫ x, smallIntegrand R g x) + 1 +
      ∫ p, largeIntegrand R g p ∂largeMeasure d R ≤ (A + Bc + 1) * (Q + B * L * W + 1) := by
    have h1 := mul_nonneg hA0 hBLW
    have h2 := mul_nonneg hBc0 hQ0
    have ex : (A + Bc + 1) * (Q + B * L * W + 1) = (C1 * Q + C3 * Q + C1 * (4 * cB * (B * L * W))
        + C3 * (4 * cB * (B * L * W)) + cY * (B * L * W) + 1) +
        (A * (B * L * W) + Bc * Q + A + Bc + Q + B * L * W) := by ring
    rw [ex]
    linarith
  calc K4 * ((∫ p, firstIntegrand R g p ∂firstMeasure d) + (∫ x, smallIntegrand R g x) + 1 +
        ∫ p, largeIntegrand R g p ∂largeMeasure d R)
      ≤ K4 * ((A + Bc + 1) * (Q + B * L * W + 1)) := mul_le_mul_of_nonneg_left hsum hK4.le
    _ = K4 * (A + Bc + 1) * (Cb ^ 2 * R ^ (2 - 2 * b) / (1 - b) +
          B * (1 + Real.log R) ^ 2 * (X' ^ 2 + R) + 1) := by
        rw [hQ, hP, hL, hW]
        ring

/-! ## (6.13) above the random scale -/

/-- **The absorption of the logarithms and of `X'`** (deterministic): for `r ≥ 1`, `X'² ≤ r^ε`
and the margins `ε + m ≤ 2 - 2b`, `1 + m ≤ 2 - 2b`, the bound of
`exists_ballOscillation_le_of_heatRate` is at most `C' r^{2-2b}`, with
`(1 + log r)² ≤ (1 + 2/m)² r^m`. -/
theorem le_mul_rpow_of_oscillation_bound {r b ε m Cb B C V X' : ℝ} (hr : 1 ≤ r)
    (hm : 0 < m) (h1 : ε + m ≤ 2 - 2 * b)
    (h2 : 1 + m ≤ 2 - 2 * b) (hB : 0 ≤ B) (hC : 0 ≤ C) (hX : X' ^ 2 ≤ r ^ ε)
    (hV : V ≤ C * (Cb ^ 2 * r ^ (2 - 2 * b) / (1 - b) +
      B * (1 + Real.log r) ^ 2 * (X' ^ 2 + r) + 1)) :
    V ≤ C * (2 * Cb ^ 2 + 2 * B * (1 + 2 / m) ^ 2 + 1) * r ^ (2 - 2 * b) := by
  have hr0 : 0 < r := by linarith
  set T : ℝ := r ^ (2 - 2 * b)
  have hT1 : 1 ≤ T := Real.one_le_rpow hr (by linarith)
  -- `(1 + log r)² ≤ (1 + 2/m)² r^m`
  have hlog : (1 + Real.log r) ^ 2 ≤ (1 + 2 / m) ^ 2 * r ^ m := by
    have hl := Real.log_le_rpow_div hr0.le (half_pos hm)
    have hp : 1 ≤ r ^ (m / 2) := Real.one_le_rpow hr (by positivity)
    have e : r ^ (m / 2) / (m / 2) = 2 / m * r ^ (m / 2) := by
      rw [div_div_eq_mul_div]
      ring
    have hl0 : 0 ≤ Real.log r := Real.log_nonneg hr
    have h3 : 1 + Real.log r ≤ (1 + 2 / m) * r ^ (m / 2) := by
      rw [e] at hl
      linarith
    calc (1 + Real.log r) ^ 2 ≤ ((1 + 2 / m) * r ^ (m / 2)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h3 2
      _ = (1 + 2 / m) ^ 2 * r ^ m := by
          rw [mul_pow, ← Real.rpow_natCast (r ^ (m / 2)) 2, ← Real.rpow_mul hr0.le]
          congr 2
          push_cast
          ring
  have hA : Cb ^ 2 * T / (1 - b) ≤ 2 * Cb ^ 2 * T := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ Cb ^ 2 * T := by positivity
    nlinarith [mul_nonneg this (by linarith : (0 : ℝ) ≤ 1 - 2 * b)]
  have hB' : (1 + Real.log r) ^ 2 * (X' ^ 2 + r) ≤ (1 + 2 / m) ^ 2 * (2 * T) := by
    have hrm : r ^ m * (X' ^ 2 + r) ≤ 2 * T := by
      have e1 : r ^ m * r ^ ε = r ^ (ε + m) := by rw [Real.rpow_add hr0]; ring
      have e2 : r ^ m * r = r ^ (1 + m) := by
        rw [Real.rpow_add hr0, Real.rpow_one]
        ring
      have f1 : r ^ (ε + m) ≤ T := Real.rpow_le_rpow_of_exponent_le hr h1
      have f2 : r ^ (1 + m) ≤ T := Real.rpow_le_rpow_of_exponent_le hr h2
      have hrm0 : 0 ≤ r ^ m := by positivity
      calc r ^ m * (X' ^ 2 + r) ≤ r ^ m * (r ^ ε + r) :=
            mul_le_mul_of_nonneg_left (by linarith) hrm0
        _ = r ^ (ε + m) + r ^ (1 + m) := by rw [mul_add, e1, e2]
        _ ≤ 2 * T := by linarith
    have hX0 : 0 ≤ X' ^ 2 + r := by positivity
    calc (1 + Real.log r) ^ 2 * (X' ^ 2 + r) ≤ (1 + 2 / m) ^ 2 * r ^ m * (X' ^ 2 + r) :=
          mul_le_mul_of_nonneg_right hlog hX0
      _ = (1 + 2 / m) ^ 2 * (r ^ m * (X' ^ 2 + r)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrm (by positivity)
  refine hV.trans ?_
  have hsum : Cb ^ 2 * T / (1 - b) + B * (1 + Real.log r) ^ 2 * (X' ^ 2 + r) + 1 ≤
      (2 * Cb ^ 2 + 2 * B * (1 + 2 / m) ^ 2 + 1) * T := by
    have hBB : B * ((1 + Real.log r) ^ 2 * (X' ^ 2 + r)) ≤ B * ((1 + 2 / m) ^ 2 * (2 * T)) :=
      mul_le_mul_of_nonneg_left hB' hB
    linarith
  calc C * (Cb ^ 2 * T / (1 - b) + B * (1 + Real.log r) ^ 2 * (X' ^ 2 + r) + 1)
      ≤ C * ((2 * Cb ^ 2 + 2 * B * (1 + 2 / m) ^ 2 + 1) * T) :=
        mul_le_mul_of_nonneg_left hsum hC
    _ = _ := by ring

/-- **(6.13) for the entries, above a random scale `O_s`**, with the rate of Proposition 3.21:
for each `s ∈ (0, d)` there is `θ`, chosen before the law, such that for every `H` with the rate
of `proposition_3_21_printed_rate` there is `X = O_s(θ)`, `X ≥ 1`, with
`⨍_{B_r} |S_{e,jk} - (S_{e,jk})_r|² ≤ r^{2-β_in(d-s)}` for `r ≥ X`, every unit `e` and every flux
corrector `S`, `β_in = min(c/2, 1/(4d))`. Parameters: C1 as amended (see the module docstring);
part (i) at `(s, σ)`, step (b) at `(s', σ)`. -/
theorem exists_entry_oscillation_rate (hd : 2 ≤ d) (K : ℝ) (hK : 1 < K) {c : ℝ} (hc : 0 < c)
    {Cr : ℝ → ℝ} (hCr : ∀ τ : ℝ, 0 < τ → τ < d → 0 < Cr τ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) :
    ∃ θ : ℝ, 0 < θ ∧
      ∀ P : Measure (CoefficientField d K), LawHypotheses P → ∀ H : HomogenizationData P,
        (∀ τ : ℝ, 0 < τ → τ < d → GaussianCorrectorRate P H τ (Cr τ) (c * ((d : ℝ) - τ))) →
        ∃ X : CoefficientField d K → ℝ, OsBound P X s θ ∧ (∀ᵐ a ∂P, 1 ≤ X a) ∧
          ∀ e : Vec d, euclideanNorm e = 1 → ∀ S : FluxCorrector (H.linearize.corrector e),
            ∀ᵐ a ∂P, ∀ r : ℝ, X a ≤ r → ∀ j k : Fin d,
              ballOscillation (fun x => S.potential a x j k) r ≤
                r ^ (2 - min (c / 2) (1 / (4 * (d : ℝ))) * ((d : ℝ) - s)) := by
  set dd : ℝ := (d : ℝ) with hdd
  have hd2 : (2 : ℝ) ≤ dd := by rw [hdd]; exact_mod_cast hd
  have hdpos : 0 < dd := by linarith
  -- the parameters (C1 as amended)
  set σ : ℝ := (s + dd) / 2 with hσ
  set s' : ℝ := (5 * s + 3 * dd) / 8 with hs'
  set ε : ℝ := 16 * s / (5 * s + 3 * dd) with hε
  set βi : ℝ := min (c / 2) (1 / (4 * dd))
  set b : ℝ := βi * (dd - s) with hb
  set m : ℝ := (dd - s) / (4 * dd) with hm
  have h53 : 0 < 5 * s + 3 * dd := by linarith
  have hσ0 : 0 < σ := by rw [hσ]; linarith
  have hsσ : s < σ := by rw [hσ]; linarith
  have hσd : σ < dd := by rw [hσ]; linarith
  have hs'0 : 0 < s' := by rw [hs']; linarith
  have hs'σ : s' < σ := by rw [hs', hσ]; linarith
  have hε0 : 0 < ε := by rw [hε]; exact div_pos (by linarith) h53
  have hεne : ε ≠ 0 := hε0.ne'
  have hε2 : ε ≤ 2 := by rw [hε, div_le_iff₀ h53]; linarith
  have hs'ε : s' / (2 / ε) = s := by
    rw [hs', hε]
    field_simp
    ring
  have hβi0 : 0 < βi := lt_min (by linarith) (one_div_pos.mpr (by linarith))
  have hβic : βi ≤ c / 2 := min_le_left _ _
  have hβid : βi ≤ 1 / (4 * dd) := min_le_right _ _
  have hb0 : 0 < b := mul_pos hβi0 (by linarith)
  have hm0 : 0 < m := by rw [hm]; exact div_pos (by linarith) (by linarith)
  have hbm : b ≤ m := by
    calc b ≤ 1 / (4 * dd) * (dd - s) := mul_le_mul_of_nonneg_right hβid (by linarith)
      _ = m := by rw [hm]; ring
  have hm14 : m ≤ 1 / 4 := by
    rw [hm, div_le_iff₀ (by linarith)]
    linarith
  have hb14 : b ≤ 1 / 4 := hbm.trans hm14
  have h2ε : 3 * m ≤ 2 - ε := by
    have e : 2 - ε = 6 * (dd - s) / (5 * s + 3 * dd) := by
      rw [hε]
      field_simp
      ring
    rw [e, hm, le_div_iff₀ h53]
    have hds : 0 ≤ dd - s := by linarith
    have : 3 * ((dd - s) / (4 * dd)) * (5 * s + 3 * dd) =
        (dd - s) * (15 * s + 9 * dd) / (4 * dd) := by ring
    rw [this, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg hds hds]
  have hmarg1 : ε + m ≤ 2 - 2 * b := by linarith
  have hmarg2 : 1 + m ≤ 2 - 2 * b := by linarith
  have hbmin : b ≤ min (c * (dd - σ)) 1 := by
    refine le_min ?_ (by linarith)
    calc b ≤ c / 2 * (dd - s) := mul_le_mul_of_nonneg_right hβic (by linarith)
      _ = c * (dd - σ) := by rw [hσ]; ring
  -- the inputs
  obtain ⟨Cf, Csf, hCf, hfar⟩ := exists_fluxCorrector_heatGradient_rate_far d hd K hK hc hCr
  obtain ⟨hCf0, hCsf0⟩ := hCf s' σ hs'0 hs'σ hσd
  obtain ⟨Ci, Csi, hCi, hCsi, hpart⟩ := exists_fluxCorrector_smallScale_bound (d := d) hd hK
    (C₀ := Cr σ) (μ₀ := c * (dd - σ)) (hCr σ hσ0 hσd) (mul_pos hc (by linarith)) hs hsσ
  obtain ⟨C4, hC4, hA4⟩ := exists_ballOscillation_le_of_heatRate (d := d) (by omega)
  set Cb : ℝ := Cf s' σ
  set C' : ℝ := C4 * (2 * Cb ^ 2 + 2 * Ci * (1 + 2 / m) ^ 2 + 1)
  set Rs : ℝ := max 1 C' ^ (1 / b) with hRs
  have hmax0 : (0 : ℝ) ≤ max 1 C' := le_trans zero_le_one (le_max_left _ _)
  have hRs1 : 1 ≤ Rs := Real.one_le_rpow (le_max_left _ _) (one_div_pos.mpr hb0).le
  have hRs0 : 0 < Rs := by linarith
  set θf : ℝ := (2 : ℝ) ^ s'⁻¹ * max (Csf s' σ) (1 / Real.log 2 ^ s'⁻¹)
  have hθf0 : 0 < θf := mul_pos (by positivity) (lt_of_lt_of_le hCsf0 (le_max_left _ _))
  refine ⟨(2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max Csi (θf ^ (2 / ε)))
      (Rs / Real.log 2 ^ s⁻¹),
    mul_pos (by positivity) (lt_of_lt_of_le (mul_pos (by positivity)
      (lt_of_lt_of_le hCsi (le_max_left _ _))) (le_max_left _ _)), ?_⟩
  intro P hP H hH
  have hprob : IsProbabilityMeasure P := hP.1
  obtain ⟨Xi, hXi, -, hXiS⟩ := hpart P hP H (hH σ hσ0 hσd)
  obtain ⟨Xf, hXf, hXf1, hXfS⟩ := hfar P hP H hH s' σ hs'0 hs'σ hσd
  have h1 : OsBound P (fun _ => (1 : ℝ)) s' (1 / Real.log 2 ^ s'⁻¹) :=
    osBound_of_le_const measurable_const hs'0 one_pos (ae_of_all _ fun _ => le_rfl)
  have hXfe := (osBound_max hXf h1).rpow (fun a => le_max_of_le_right zero_le_one)
    (div_pos two_pos hε0)
  rw [hs'ε] at hXfe
  have hR := osBound_of_le_const (P := P) measurable_const hs hRs0
    (ae_of_all _ fun _ => le_rfl)
  refine ⟨fun a => max (max (Xi a) (max (Xf a) 1 ^ (2 / ε))) Rs,
    osBound_max (osBound_max hXi hXfe) hR,
    ae_of_all _ fun a => hRs1.trans (le_max_right _ _), ?_⟩
  intro e he S
  filter_upwards [hXiS e he S, hXfS e he S, hXf1, S.ae_heatCalculusData hd hK.le hP he]
    with a hia hfa hf1 hHa
  intro r hr j k
  have hXir : Xi a ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hMr : max (Xf a) 1 ^ (2 / ε) ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hRsr : Rs ≤ r := (le_max_right _ _).trans hr
  have hr1 : 1 ≤ r := hRs1.trans hRsr
  have hr0 : 0 < r := by linarith
  set M := max (Xf a) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMM : M ≤ M ^ (2 / ε) :=
    Real.self_le_rpow_of_one_le hM1 (by rw [le_div_iff₀ hε0]; linarith)
  have hXfr : Xf a ≤ r := (le_max_left _ _).trans (hMM.trans hMr)
  -- `X'² ≤ r^ε`
  have hXf2 : Xf a ^ 2 ≤ r ^ ε := by
    have hMr' : M ≤ r ^ (ε / 2) := by
      have e : M = (M ^ (2 / ε)) ^ (ε / 2) := by
        rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ M),
          show 2 / ε * (ε / 2) = 1 by field_simp, Real.rpow_one]
      rw [e]
      exact Real.rpow_le_rpow (by positivity) hMr (by positivity)
    calc Xf a ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (by linarith) (le_max_left _ _) 2
      _ ≤ (r ^ (ε / 2)) ^ 2 := pow_le_pow_left₀ (by linarith) hMr' 2
      _ = r ^ ε := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
          congr 1
          push_cast
          ring
  -- the decay of step (b) at the rate `b`
  have hnear : ∀ (r' : ℝ) (y : Vec d) (l : Fin d), Xf a ≤ r' → 1 + euclideanNorm y ≤ 2 * r' ^ 4 →
      |heatConv (r' ^ 2) (fun z => S.grad a j k z l) y| ≤ Cb * r' ^ (-b) := by
    intro r' y l hr' hy
    refine (hfa j k l r' y hr' hy).trans (mul_le_mul_of_nonneg_left ?_ hCf0.le)
    exact Real.rpow_le_rpow_of_exponent_le (hf1.trans hr') (by linarith)
  have hgm : Measurable (S.grad a j k) :=
    (S.measurable_grad j k).comp (measurable_const.prodMk measurable_id)
  have hosc := hA4 r (Xf a) b Cb Ci (fun x => S.potential a x j k) (S.grad a j k) hr1
    hb0.le (by linarith) hCf0.le hCi.le (hHa j k) hgm hnear hXfr (hia j k r hXir).1
  have hC'b := le_mul_rpow_of_oscillation_bound hr1 hm0 hmarg1
    hmarg2 hCi.le hC4.le hXf2 hosc
  -- the constant `C'` is absorbed into the scale `R_s`
  have hrb : max 1 C' ≤ r ^ b := by
    have e : max 1 C' = Rs ^ b := by
      rw [hRs, ← Real.rpow_mul hmax0, one_div, inv_mul_cancel₀ hb0.ne',
        Real.rpow_one]
    rw [e]
    exact Real.rpow_le_rpow hRs0.le hRsr hb0.le
  calc ballOscillation (fun x => S.potential a x j k) r ≤ C' * r ^ (2 - 2 * b) := hC'b
    _ ≤ r ^ b * r ^ (2 - 2 * b) :=
        mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hrb) (by positivity)
    _ = r ^ (2 - βi * (dd - s)) := by
        rw [← Real.rpow_add hr0]
        congr 1
        rw [hb]
        ring

/-- The normalized Frobenius oscillation is the sum of the oscillations of the entries. -/
theorem setAverage_frobeniusNorm_sq_eq_sum_ballOscillation {r : ℝ} (V : Vec d → Mat d)
    (hV : ∀ j k, MemLp (fun x => V x j k) 2 (volume.restrict (ball 0 r))) :
    (⨍ x in ball 0 r, frobeniusNorm (V x -
      Matrix.of fun j k => ⨍ y in ball 0 r, V y j k) ^ 2) =
        ∑ j, ∑ k, ballOscillation (fun x => V x j k) r := by
  have hint : ∀ j k, Integrable (fun x => (V x j k - ⨍ y in ball 0 r, V y j k) ^ 2)
      (volume.restrict (ball 0 r)) := fun j k =>
    ((hV j k).sub (memLp_const _)).integrable_sq
  have hpt : ∀ x, frobeniusNorm (V x -
      Matrix.of fun j k => ⨍ y in ball 0 r, V y j k) ^ 2 =
      ∑ j, ∑ k, (V x j k - ⨍ y in ball 0 r, V y j k) ^ 2 := by
    intro x
    rw [frobeniusNorm, Real.sq_sqrt (frobeniusSq_nonneg _), frobeniusSq]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.sub_apply, Matrix.of_apply]
    ring
  simp_rw [hpt]
  rw [setAverage_eq volume _ (ball 0 r),
    integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hint j k,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => hint j k, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact (setAverage_eq volume _ (ball 0 r)).symm

/-- **(6.13) at the origin for every flux corrector of homogenization data with the rate of
Proposition 3.21**: `β, C` independent of `s`; for each `s ∈ (0, d)` one scale `X = O_s(C_s)`,
`X ≥ 1`, for all unit slopes and all flux correctors, above which
`‖S - (S)_r‖_{L̲²(B_r)} ≤ C r^{1-β(d-s)}`. Here `β = β_in/2`, `β_in = min(c/2, 1/(4d))`
(`exists_entry_oscillation_rate`), `C = d` from the `d²` entries; `H` has the rate of
`proposition_3_21_printed_rate`. Filled gap (fill (3) of rw09d), see the module docstring. -/
theorem exists_fluxCorrector_oscillation_rate (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (hK : 1 < K)
    {c : ℝ} (hc : 0 < c) {Cr : ℝ → ℝ} (hCr : ∀ τ : ℝ, 0 < τ → τ < d → 0 < Cr τ) :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧ ∃ Cs : ℝ → ℝ, (∀ s : ℝ, 0 < s → s < d → 0 < Cs s) ∧
      ∀ P : Measure (CoefficientField d K), LawHypotheses P → ∀ H : HomogenizationData P,
        (∀ τ : ℝ, 0 < τ → τ < d → GaussianCorrectorRate P H τ (Cr τ) (c * ((d : ℝ) - τ))) →
        ∀ s : ℝ, 0 < s → s < d → ∃ X : CoefficientField d K → ℝ,
          OsBound P X s (Cs s) ∧ (∀ᵐ a ∂P, 1 ≤ X a) ∧
          ∀ e : Vec d, euclideanNorm e = 1 → ∀ S : FluxCorrector (H.linearize.corrector e),
            ∀ᵐ a ∂P, ∀ r : ℝ, X a ≤ r →
              Real.sqrt (⨍ x in ball 0 r,
                frobeniusNorm (S.potential a x -
                  (Matrix.of fun j k => ⨍ y in ball 0 r, S.potential a y j k)) ^ 2) ≤
                    C * r ^ (1 - β * ((d : ℝ) - s)) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set βi : ℝ := min (c / 2) (1 / (4 * (d : ℝ)))
  have hβi0 : 0 < βi := lt_min (by linarith) (one_div_pos.mpr (by linarith))
  choose! θ hθ hθX using fun (s : ℝ) (hs : 0 < s) (hsd : s < d) =>
    exists_entry_oscillation_rate hd K hK hc hCr hs hsd
  refine ⟨βi / 2, d, half_pos hβi0, hdpos, θ, hθ, ?_⟩
  intro P hP H hH s hs hsd
  obtain ⟨X, hX, hX1, hXS⟩ := hθX s hs hsd P hP H hH
  refine ⟨X, hX, hX1, fun e he S => ?_⟩
  filter_upwards [hXS e he S, S.locally_square_integrable, hX1] with a ha hl ha1
  intro r hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos (ha1.trans hr)
  rw [setAverage_frobeniusNorm_sq_eq_sum_ballOscillation (S.potential a)
    (fun j k => (hl r hr0 j k).1)]
  have hsum : ∑ j : Fin d, ∑ k : Fin d, ballOscillation (fun x => S.potential a x j k) r ≤
      (d : ℝ) * (d : ℝ) * r ^ (2 - βi * ((d : ℝ) - s)) := by
    calc ∑ j : Fin d, ∑ k : Fin d, ballOscillation (fun x => S.potential a x j k) r
        ≤ ∑ _j : Fin d, ∑ _k : Fin d, r ^ (2 - βi * ((d : ℝ) - s)) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ha r hr j k
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc Real.sqrt (∑ j : Fin d, ∑ k : Fin d, ballOscillation (fun x => S.potential a x j k) r)
      ≤ Real.sqrt ((d : ℝ) * (d : ℝ) * r ^ (2 - βi * ((d : ℝ) - s))) := Real.sqrt_le_sqrt hsum
    _ = (d : ℝ) * r ^ (1 - βi / 2 * ((d : ℝ) - s)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul_self hdpos.le, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hr0.le]
        congr 2
        ring

end QSH

end
