import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Display97

/-!
# Lemma 9.19, Step 1: Lemma 8.19 with `Γ₂` for the first term of (9.87), and (9.98)

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 1, AKM.txt 23940-23965:

"We turn finally to the estimate of the first term on the right-hand side of (9.87). By (9.90)
and (9.94), |g(t′, z, y)| |∇²_z Q(t′, z, y)| ⩽ O_{2+δ}(C(t′)^{−1}Φ(t′/β, z − y)) if d > 2,
O_σ(C log^{1/2}(1 + t′)(t′)^{−1}Φ(t′/β, z − y)) if d = 2. Therefore an application of Lemmas 8.19
and A.4 yields (9.98)."

* `aeOsBound_rpow`: `X ≤ O_s(θ)`, `X ≥ 0` give `X^t ≤ O_{s/t}(θ^t)`.
* `tailMeasure`, `lintegral_tailMeasure`, `greenTailLpNorm_two_eq`: the Gaussian-weighted `L²` tail
  `greenTailLpNorm 2` of `Γ₂` (Lemma 8.19) as the `L²` norm for one measure on `(1, ∞) × ℝ^d`
  (Tonelli), so that Lemma A.4 applies to it.
* `aeOsBound_greenTailLpNorm_two`: Lemma A.4 for that tail: a pointwise bound
  `H(z) ≤ O_s(θ(z))` with `θ ≤ B(1 + r)` on the balls `B_{rρ}(c)` gives the tail `≤ O_s(C B)`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-! ## Powers of `O_s` bounds -/

/-- `X ≤ O_s(θ)` and `X ≥ 0` give `X^t ≤ O_{s/t}(θ^t)` (as `AEOsBound.sq`, for every `t > 0`). -/
theorem aeOsBound_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {s θ t : ℝ} (h : AEOsBound P X s θ) (hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω) (ht : 0 < t) :
    AEOsBound P (fun ω => X ω ^ t) (s / t) (θ ^ t) := by
  obtain ⟨Y, hXY, hY⟩ := h.exists_osBound
  have hY' : OsBound P (fun ω => max (Y ω) 0) s θ := by
    refine ⟨hY.1.max measurable_const, hY.2.1, hY.2.2.1, ?_⟩
    calc (∫⁻ ω, ENNReal.ofReal (Real.exp ((θ⁻¹ * max (max (Y ω) 0) 0) ^ s)) ∂P)
        = ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ⁻¹ * max (Y ω) 0) ^ s)) ∂P := by
          simp only [max_eq_left (le_max_right _ (0 : ℝ))]
      _ ≤ 2 := hY.2.2.2
  refine (hY'.rpow (fun ω => le_max_right _ _) ht).aeOsBound_of_ae_eq ?_
  filter_upwards [hXY, hX0] with ω h1 h2
  rw [← h1, max_eq_left h2]

/-! ## The tail of `Γ₂` as an `L²` norm -/

/-- The weight `r^{d+1} exp(−2κr²/8)` of `Γ₂` (`greenTailLpNorm` at `p = 2`). -/
def tailW (d : ℕ) (κ r : ℝ) : ℝ := r ^ (d + 1) * Real.exp (-(2 * κ * r ^ 2) / 8)

/-- The density of `tailMeasure` on `ℝ × ℝ^d`:
`1_{r > 1} r^{d+1} exp(−2κr²/8) |B_{rρ}(c)|⁻¹ 1_{z ∈ B_{rρ}(c)}`. -/
def tailDensity (κ ρ : ℝ) (c : Vec d) (q : ℝ × Vec d) : ℝ≥0∞ :=
  (Ioi (1 : ℝ)).indicator
      (fun r => ENNReal.ofReal (tailW d κ r) * (volume (ball c (r * ρ)))⁻¹) q.1 *
    {q : ℝ × Vec d | euclideanNorm (q.2 - c) < q.1 * ρ}.indicator 1 q

/-- The measure on `ℝ × ℝ^d` whose `L²` norm is the tail of `Γ₂`. -/
def tailMeasure (κ ρ : ℝ) (c : Vec d) : Measure (ℝ × Vec d) :=
  (volume.prod volume).withDensity (tailDensity κ ρ c)

theorem measurable_tailDensity {κ ρ : ℝ} (hρ : 0 < ρ) (c : Vec d) :
    Measurable (tailDensity κ ρ c) := by
  have hvol : Measurable fun r : ℝ => volume (ball c (r * ρ)) := by
    refine Monotone.measurable fun r r' hrr => measure_mono fun z hz => ?_
    exact lt_of_lt_of_le hz (mul_le_mul_of_nonneg_right hrr hρ.le)
  have h1 : Measurable fun r : ℝ => ENNReal.ofReal (tailW d κ r) * (volume (ball c (r * ρ)))⁻¹ := by
    refine (ENNReal.measurable_ofReal.comp ?_).mul hvol.inv
    unfold tailW
    fun_prop
  have hS : MeasurableSet {q : ℝ × Vec d | euclideanNorm (q.2 - c) < q.1 * ρ} :=
    measurableSet_lt ((continuous_euclideanNorm_vec.comp (by fun_prop)).measurable) (by fun_prop)
  exact ((h1.indicator measurableSet_Ioi).comp measurable_fst).mul
    (measurable_one.indicator hS)

/-- Tonelli for `tailMeasure`:
`∫ F(z) dμ = ∫_1^∞ r^{d+1}e^{−2κr²/8} ⨍_{B_{rρ}(c)} F dr`. -/
theorem lintegral_tailMeasure {κ ρ : ℝ} (hρ : 0 < ρ) (c : Vec d) {F : Vec d → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ q, F q.2 ∂(tailMeasure κ ρ c) =
      ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (tailW d κ r) *
        ((volume (ball c (r * ρ)))⁻¹ * ∫⁻ z in ball c (r * ρ), F z) := by
  have hD := measurable_tailDensity (κ := κ) hρ c
  rw [tailMeasure, lintegral_withDensity_eq_lintegral_mul _ hD
      (show Measurable (fun q : ℝ × Vec d => F q.2) from hF.comp measurable_snd),
    lintegral_prod (tailDensity κ ρ c * fun q : ℝ × Vec d => F q.2)
      (hD.mul (hF.comp measurable_snd)).aemeasurable,
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun r => ?_
  by_cases hr : r ∈ Ioi (1 : ℝ)
  · rw [indicator_of_mem hr]
    have e : ∀ z, (tailDensity κ ρ c * fun q : ℝ × Vec d => F q.2) (r, z) =
        (ENNReal.ofReal (tailW d κ r) * (volume (ball c (r * ρ)))⁻¹) *
          (ball c (r * ρ)).indicator F z := by
      intro z
      simp only [Pi.mul_apply, tailDensity, indicator_of_mem hr]
      by_cases hz : z ∈ ball c (r * ρ)
      · rw [indicator_of_mem hz, indicator_of_mem (show (r, z) ∈
          {q : ℝ × Vec d | euclideanNorm (q.2 - c) < q.1 * ρ} from hz)]
        simp
      · rw [indicator_of_notMem hz, indicator_of_notMem (show (r, z) ∉
          {q : ℝ × Vec d | euclideanNorm (q.2 - c) < q.1 * ρ} from fun h => hz h)]
        simp
    simp only [e]
    rw [lintegral_const_mul _ (hF.indicator (measurableSet_ball c (r * ρ))),
      lintegral_indicator (measurableSet_ball c (r * ρ)), mul_assoc]
  · rw [indicator_of_notMem hr]
    simp [Pi.mul_apply, tailDensity, indicator_of_notMem hr]

/-- `greenTailLpNorm 2 κ ρ c g = (∫ g(z)² dμ)^{1/2}` for `μ = tailMeasure κ ρ c`. -/
theorem greenTailLpNorm_two_eq {κ ρ : ℝ} (hρ : 0 < ρ) (c : Vec d) {g : Vec d → ℝ}
    (hg : Measurable g) :
    greenTailLpNorm 2 κ ρ c g =
      (∫⁻ q, ENNReal.ofReal (g q.2 ^ 2) ∂(tailMeasure κ ρ c)) ^ (1 / 2 : ℝ) := by
  have h2 : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  unfold greenTailLpNorm
  simp only [h2, ↓reduceIte]
  rw [lintegral_tailMeasure hρ c
    (show Measurable (fun z => ENNReal.ofReal (g z ^ 2)) from
      ENNReal.measurable_ofReal.comp (hg.pow_const 2))]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  refine lintegral_congr fun r => ?_
  have e1 : ∀ z, ‖g z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (g z ^ 2) := by
    intro z
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  unfold normalizedLqNorm tailW
  simp only [e1]
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one]

/-! ## Lemma A.4 for the tail of `Γ₂` -/

/-- The constant of `aeOsBound_greenTailLpNorm_two` (Lemma A.4 at the exponent `s/2`, and
`4∫_0^∞ r^{d+3}e^{−κr²/4} dr`). -/
def tailConst (d : ℕ) (κ s : ℝ) : ℝ :=
  Real.sqrt ((|(if s / 2 < 1 then (1 + (1 - s / 2) / (s / 2 * Real.log 2)) ^ (s / 2)⁻¹ else 1)| + 1) *
    (4 * ∫ r in Ioi (0 : ℝ), r ^ ((d : ℝ) + 3) * Real.exp (-(κ / 4) * r ^ 2)) + 1)

theorem tailConst_pos (d : ℕ) (κ s : ℝ) : 0 < tailConst d κ s := by
  unfold tailConst
  refine Real.sqrt_pos.2 ?_
  have hI : 0 ≤ ∫ r in Ioi (0 : ℝ), r ^ ((d : ℝ) + 3) * Real.exp (-(κ / 4) * r ^ 2) :=
    setIntegral_nonneg measurableSet_Ioi fun r hr =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le
  positivity

/-- **Lemma A.4 for the tail of `Γ₂`** (the step "an application of Lemmas 8.19 and A.4" of
(9.98), (9.100), AKM.txt 23951, 23999): if `0 ≤ H(z) ≤ O_s(θ(z))` for every `z` and
`θ ≤ B(1 + r)` on the balls `B_{rρ}(c)`, `r > 1`, then almost surely
`greenTailLpNorm 2 κ ρ c H = (∫ H² dμ)^{1/2}` (`μ = tailMeasure κ ρ c`) and
`(∫ H² dμ)^{1/2} ≤ O_s(C(d, κ, s) B)`. -/
theorem aeOsBound_greenTailLpNorm_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : Ω → Vec d → ℝ}
    (hH : Measurable (fun p : Ω × Vec d => H p.1 p.2)) (hH0 : ∀ a z, 0 ≤ H a z)
    {θ : Vec d → ℝ} (hθm : Measurable θ) (hθ0 : ∀ z, 0 < θ z) {s : ℝ}
    (hb : ∀ z, AEOsBound P (fun a => H a z) s (θ z)) {κ ρ B : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hB : 0 < B) (c : Vec d)
    (hθB : ∀ r : ℝ, 1 < r → ∀ z ∈ ball c (r * ρ), θ z ≤ B * (1 + r)) :
    (∀ᵐ a ∂P, greenTailLpNorm 2 κ ρ c (H a) =
      ENNReal.ofReal (Real.sqrt (∫ q, H a q.2 ^ 2 ∂(tailMeasure κ ρ c)))) ∧
    AEOsBound P (fun a => Real.sqrt (∫ q, H a q.2 ^ 2 ∂(tailMeasure κ ρ c))) s
      (tailConst d κ s * B) := by
  set μ := tailMeasure (d := d) κ ρ c with hμ
  set I := ∫ r in Ioi (0 : ℝ), r ^ ((d : ℝ) + 3) * Real.exp (-(κ / 4) * r ^ 2) with hI
  have hs : 0 < s := (hb 0).2.1
  have hIi : IntegrableOn (fun r : ℝ => r ^ ((d : ℝ) + 3) * Real.exp (-(κ / 4) * r ^ 2))
      (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq (by linarith)
      (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  have hθ2m : Measurable fun z => ENNReal.ofReal (θ z ^ 2) :=
    ENNReal.measurable_ofReal.comp (hθm.pow_const 2)
  have : SFinite μ := by rw [hμ]; unfold tailMeasure; infer_instance
  -- `∫ θ² dμ ≤ 4B²I`
  have hlin : ∫⁻ q, ENNReal.ofReal (θ q.2 ^ 2) ∂μ ≤ ENNReal.ofReal (4 * B ^ 2 * I) := by
    rw [hμ, lintegral_tailMeasure hρ c hθ2m]
    calc ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal (tailW d κ r) *
          ((volume (ball c (r * ρ)))⁻¹ * ∫⁻ z in ball c (r * ρ), ENNReal.ofReal (θ z ^ 2))
        ≤ ∫⁻ r in Ioi (1 : ℝ), ENNReal.ofReal
            (4 * B ^ 2 * (r ^ ((d : ℝ) + 3) * Real.exp (-(κ / 4) * r ^ 2))) := by
          refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
          have hr1 : 1 < r := hr
          have hr0 : 0 < r := by linarith
          have hrρ : 0 < r * ρ := mul_pos hr0 hρ
          have hv := volume_ball_ne_zero' c hrρ
          have hvt := volume_ball_ne_top' c (r * ρ)
          have hin : ∫⁻ z in ball c (r * ρ), ENNReal.ofReal (θ z ^ 2) ≤
              ENNReal.ofReal ((B * (1 + r)) ^ 2) * volume (ball c (r * ρ)) := by
            rw [← setLIntegral_const]
            exact setLIntegral_mono' (measurableSet_ball c (r * ρ)) fun z hz =>
              ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hθ0 z).le (hθB r hr1 z hz) 2)
          have hin' : (volume (ball c (r * ρ)))⁻¹ * ∫⁻ z in ball c (r * ρ), ENNReal.ofReal (θ z ^ 2) ≤
              ENNReal.ofReal ((B * (1 + r)) ^ 2) := by
            calc (volume (ball c (r * ρ)))⁻¹ * ∫⁻ z in ball c (r * ρ), ENNReal.ofReal (θ z ^ 2)
                ≤ (volume (ball c (r * ρ)))⁻¹ *
                    (ENNReal.ofReal ((B * (1 + r)) ^ 2) * volume (ball c (r * ρ))) :=
                  mul_le_mul' le_rfl hin
              _ = ENNReal.ofReal ((B * (1 + r)) ^ 2) := by
                  rw [mul_comm (ENNReal.ofReal _), ← mul_assoc, ENNReal.inv_mul_cancel hv hvt,
                    one_mul]
          have hpow : r ^ ((d : ℝ) + 3) = r ^ (d + 1) * r ^ 2 := by
            rw [show (d : ℝ) + 3 = ((d + 3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
            ring
          have hw : tailW d κ r * (B * (1 + r)) ^ 2 ≤
              4 * B ^ 2 * (r ^ ((d : ℝ) + 3) * Real.exp (-(κ / 4) * r ^ 2)) := by
            have he : -(2 * κ * r ^ 2) / 8 = -(κ / 4) * r ^ 2 := by ring
            have hq : (1 + r) ^ 2 ≤ 4 * r ^ 2 := by nlinarith
            have h0 : 0 ≤ r ^ (d + 1) * Real.exp (-(κ / 4) * r ^ 2) * B ^ 2 := by positivity
            calc tailW d κ r * (B * (1 + r)) ^ 2
                = (r ^ (d + 1) * Real.exp (-(κ / 4) * r ^ 2) * B ^ 2) * (1 + r) ^ 2 := by
                  unfold tailW; rw [he]; ring
              _ ≤ (r ^ (d + 1) * Real.exp (-(κ / 4) * r ^ 2) * B ^ 2) * (4 * r ^ 2) :=
                  mul_le_mul_of_nonneg_left hq h0
              _ = _ := by rw [hpow]; ring
          have hW0 : 0 ≤ tailW d κ r := by unfold tailW; positivity
          calc ENNReal.ofReal (tailW d κ r) * ((volume (ball c (r * ρ)))⁻¹ *
                ∫⁻ z in ball c (r * ρ), ENNReal.ofReal (θ z ^ 2))
              ≤ ENNReal.ofReal (tailW d κ r) * ENNReal.ofReal ((B * (1 + r)) ^ 2) :=
                mul_le_mul' le_rfl hin'
            _ = ENNReal.ofReal (tailW d κ r * (B * (1 + r)) ^ 2) :=
                (ENNReal.ofReal_mul hW0).symm
            _ ≤ _ := ENNReal.ofReal_le_ofReal hw
      _ ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal
            (4 * B ^ 2 * (r ^ ((d : ℝ) + 3) * Real.exp (-(κ / 4) * r ^ 2))) :=
          lintegral_mono_set (Ioi_subset_Ioi zero_le_one)
      _ = ENNReal.ofReal (4 * B ^ 2 * I) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hIi.const_mul _)
            ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr =>
              mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _)
                (Real.exp_pos _).le))), integral_const_mul]
  have hθ2 : Measurable fun q : ℝ × Vec d => θ q.2 ^ 2 := (hθm.comp measurable_snd).pow_const 2
  have hθi : Integrable (fun q : ℝ × Vec d => θ q.2 ^ 2) μ := by
    refine ⟨hθ2.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q => sq_nonneg _)]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  have hθle : ∫ q, θ q.2 ^ 2 ∂μ ≤ 4 * B ^ 2 * I := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun q => sq_nonneg _)
      hθ2.aestronglyMeasurable]
    have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun r hr =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin
  -- `μ ≠ 0`
  have hμpos : 0 < μ univ := by
    rw [← lintegral_one, show (fun _ : ℝ × Vec d => (1 : ℝ≥0∞)) =
      fun q : ℝ × Vec d => (fun _ : Vec d => (1 : ℝ≥0∞)) q.2 from rfl, hμ,
      lintegral_tailMeasure hρ c measurable_const]
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-κ)) * volume (Ioc (1 : ℝ) 2) := by
          rw [Real.volume_Ioc]
          refine ENNReal.mul_pos ?_ ?_
          · exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
          · norm_num
      _ = ∫⁻ r in Ioc (1 : ℝ) 2, ENNReal.ofReal (Real.exp (-κ)) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ r in Ioc (1 : ℝ) 2, ENNReal.ofReal (tailW d κ r) *
            ((volume (ball c (r * ρ)))⁻¹ * ∫⁻ z in ball c (r * ρ), (fun _ : Vec d => (1 : ℝ≥0∞)) z) := by
          refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
          have hr0 : 0 < r := by linarith [hr.1]
          have hrρ : 0 < r * ρ := mul_pos hr0 hρ
          rw [setLIntegral_const, one_mul,
            ENNReal.inv_mul_cancel (volume_ball_ne_zero' c hrρ) (volume_ball_ne_top' c _), mul_one]
          refine ENNReal.ofReal_le_ofReal ?_
          unfold tailW
          have h1 : 1 ≤ r ^ (d + 1) := one_le_pow₀ hr.1.le
          have h2 : Real.exp (-κ) ≤ Real.exp (-(2 * κ * r ^ 2) / 8) := by
            refine Real.exp_le_exp.2 ?_
            have : r ^ 2 ≤ 4 := by nlinarith [hr.2]
            nlinarith
          calc Real.exp (-κ) = 1 * Real.exp (-κ) := (one_mul _).symm
            _ ≤ _ := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ ≤ _ := lintegral_mono_set Ioc_subset_Ioi_self
  have hθpos : 0 < ∫ q, θ q.2 ^ 2 ∂μ := by
    have hsupp : Function.support (fun q : ℝ × Vec d => θ q.2 ^ 2) = univ := by
      ext q
      simp [(hθ0 q.2).ne']
    rw [integral_pos_iff_support_of_nonneg (fun q => sq_nonneg _) hθi, hsupp]
    exact hμpos
  -- Lemma A.4 at the exponent `s/2`
  have hXm : Measurable (fun w : Ω × (ℝ × Vec d) => H w.1 w.2.2 ^ 2) :=
    (hH.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).pow_const 2
  have hX : ∀ q : ℝ × Vec d, AEOsBound P (fun a => H a q.2 ^ 2) (s / 2) (θ q.2 ^ 2) := by
    intro q
    have h := aeOsBound_rpow (hb q.2) (ae_of_all _ fun a => hH0 a q.2) two_pos
    simp only [Real.rpow_two] at h
    exact h
  have hA4 := Induction973.lemmaA4 (P := P) (μ := μ) (X := fun q a => H a q.2 ^ 2)
    (θ := fun q => θ q.2 ^ 2) (σ := s / 2) hXm (fun q a => sq_nonneg _) hθ2 hθi hθpos hX
  set Kc := (if s / 2 < 1 then (1 + (1 - s / 2) / (s / 2 * Real.log 2)) ^ (s / 2)⁻¹ else 1)
    with hKc
  have hKc0 : 0 ≤ Kc := by
    rw [hKc]
    split_ifs with h
    · have hl := Real.log_pos one_lt_two
      have h1 : 0 < 1 - s / 2 := by linarith
      have h2 : 0 ≤ (1 - s / 2) / (s / 2 * Real.log 2) :=
        div_nonneg h1.le (mul_pos (half_pos hs) hl).le
      exact (Real.rpow_pos_of_pos (by linarith) _).le
    · exact zero_le_one
  refine ⟨?_, ?_⟩
  · filter_upwards [hA4.1] with a ha
    rw [greenTailLpNorm_two_eq hρ c (show Measurable (H a) from
        hH.comp (measurable_const.prodMk measurable_id)),
      ← ofReal_integral_eq_lintegral_ofReal ha (ae_of_all _ fun q => sq_nonneg _),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun q => sq_nonneg _) (by norm_num),
      Real.sqrt_eq_rpow]
  · have hC0 := tailConst_pos d κ s
    have hsq : (tailConst d κ s * B) ^ 2 = ((|Kc| + 1) * (4 * I) + 1) * B ^ 2 := by
      rw [mul_pow, tailConst, Real.sq_sqrt (by
        have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun r hr =>
          mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le
        positivity)]
    have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun r hr =>
      mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le
    have h2 : AEOsBound P (fun a => ∫ q, H a q.2 ^ 2 ∂μ) (s / 2) ((tailConst d κ s * B) ^ 2) := by
      refine hA4.2.mono_scale ?_
      rw [hsq]
      calc Kc * ∫ q, θ q.2 ^ 2 ∂μ ≤ Kc * (4 * B ^ 2 * I) := mul_le_mul_of_nonneg_left hθle hKc0
        _ ≤ ((|Kc| + 1) * (4 * I) + 1) * B ^ 2 := by
          have hK := le_abs_self Kc
          have h4 : 0 ≤ 4 * B ^ 2 * I := by positivity
          nlinarith [sq_nonneg B, mul_le_mul_of_nonneg_right hK h4]
    have h3 := aeOsBound_rpow h2 (ae_of_all _ fun a => integral_nonneg fun q => sq_nonneg _)
      (t := 1 / 2) (by norm_num)
    rw [show s / 2 / (1 / 2) = s by ring, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (mul_pos hC0 hB).le] at h3
    simpa only [Real.sqrt_eq_rpow] using h3

/-! ## Lemma 8.19 for the gradient term, on both sides of the scale -/

/-- **Lemma 8.19 for `|h| |∇_yP|`** (AKM.txt 23792-23794, 23951, 23999), `p = 2`: almost surely,
for all `x, y`, `r, t′ > 0` and measurable `h`,
`(Φ(t′/β, ·) ∗ (|h| |∇_yP(r, x, ·)|))(y) ≤ C (r ∧ t′)^{−1/2}(r + t′)^{−d/2}exp(−α|x − y|²/(4(r + t′))) Γ₂[h]`.
By (8.60) in the form `greenConvolution_8_19` (b25) where `t′ ≥ X(y)²` (with `r^{1/2} ≥ (r ∧ t′)^{1/2}`)
and in the form `greenConvolution_8_19_noScale` (b26) where `t′ < X(y)²`.
FILLED GAP: on {t' < X_sigma(y)^2} only (b26); Lemma 8.19 (b25) as printed for t' >= X_sigma(y)^2. -/
theorem lintegral_gradGreen_le (hb25 : greenConvolution_8_19)
    (hb26 : greenConvolution_8_19_noScale) (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {α β : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hβ : β < Λ⁻¹) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG →
      ∀ᵐ a ∂P, ∀ (x y : Vec d) (r t' : ℝ), 0 < r → 0 < t' → ∀ h : Vec d → ℝ, Measurable h →
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t' / β) (y - z) * |h z| *
            euclideanNorm (DyG a r x z)) ≤
          ENNReal.ofReal (C * (Real.sqrt (min r t'))⁻¹ * (r + t') ^ (-(d : ℝ) / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * (r + t')))) *
            lemma819Gamma 2 α β r t' x y h := by
  have hσ : (1 : ℝ) ∈ Ioo (0 : ℝ) d := ⟨one_pos, by exact_mod_cast (by omega : 1 < d)⟩
  obtain ⟨_C₀, _hC₀, C1, hC1, h1⟩ := hb25 d hd Λ hΛ 1 hσ
  obtain ⟨C2, hC2, h2⟩ := hb26 d hd Λ hΛ
  refine ⟨max (C1 2 α β) (C2 2 α β), lt_max_of_lt_left (hC1 _ _ _),
    fun P G DxG DyG hG => ?_⟩
  obtain ⟨X, -, -, -, -, hX⟩ := h1 P G DxG DyG hG
  have h2le : (2 : ℝ≥0∞) ≤ 2 := le_rfl
  filter_upwards [hX 2 α β h2le hα hαβ hβ, h2 P G DxG DyG hG 2 α β h2le hα hαβ hβ] with
    a ha1 ha2 x y r t' hr ht' h hh
  set m := Real.sqrt (min r t') with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 (lt_min hr ht')
  have hA0 : 0 ≤ (r + t') ^ (-(d : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  have hB0 : 0 ≤ Real.exp (-(α * euclideanSq (x - y)) / (4 * (r + t'))) := (Real.exp_pos _).le
  have hK : ∀ z, 0 ≤ euclideanHeatKernel (t' / β) (y - z) := fun z => by
    unfold euclideanHeatKernel
    exact mul_nonneg (Real.rpow_nonneg
      (mul_nonneg (by positivity) (div_pos ht' (hα.trans hαβ)).le) _) (Real.exp_pos _).le
  have hmono : ∀ c : ℝ, m ≤ c →
      ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t' / β) (y - z) * |h z| *
          euclideanNorm (DyG a r x z)) ≤
        ENNReal.ofReal m⁻¹ * ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t' / β) (y - z) *
          |h z| * (|G a r x z| + c * euclideanNorm (DyG a r x z))) := by
    intro c hc
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hm0.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn : 0 ≤ euclideanNorm (DyG a r x z) := Real.sqrt_nonneg _
    have hKh : 0 ≤ euclideanHeatKernel (t' / β) (y - z) * |h z| :=
      mul_nonneg (hK z) (abs_nonneg _)
    calc euclideanHeatKernel (t' / β) (y - z) * |h z| * euclideanNorm (DyG a r x z)
        = m⁻¹ * (euclideanHeatKernel (t' / β) (y - z) * |h z| *
            (m * euclideanNorm (DyG a r x z))) := by
          field_simp
      _ ≤ m⁻¹ * (euclideanHeatKernel (t' / β) (y - z) * |h z| *
            (|G a r x z| + c * euclideanNorm (DyG a r x z))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hKh)
            (inv_nonneg.2 hm0.le)
          nlinarith [abs_nonneg (G a r x z), mul_le_mul_of_nonneg_right hc hn]
  have hfin : ∀ Ci : ℝ, Ci ≤ max (C1 2 α β) (C2 2 α β) →
      ENNReal.ofReal m⁻¹ * (ENNReal.ofReal (Ci * (r + t') ^ (-(d : ℝ) / 2) *
          Real.exp (-(α * euclideanSq (x - y)) / (4 * (r + t')))) *
        lemma819Gamma 2 α β r t' x y h) ≤
      ENNReal.ofReal (max (C1 2 α β) (C2 2 α β) * m⁻¹ * (r + t') ^ (-(d : ℝ) / 2) *
          Real.exp (-(α * euclideanSq (x - y)) / (4 * (r + t')))) *
        lemma819Gamma 2 α β r t' x y h := by
    intro Ci hCi
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hm0.le)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have h0 : 0 ≤ m⁻¹ * (r + t') ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * euclideanSq (x - y)) / (4 * (r + t'))) :=
      mul_nonneg (mul_nonneg (inv_nonneg.2 hm0.le) hA0) hB0
    calc m⁻¹ * (Ci * (r + t') ^ (-(d : ℝ) / 2) *
          Real.exp (-(α * euclideanSq (x - y)) / (4 * (r + t'))))
        = Ci * (m⁻¹ * (r + t') ^ (-(d : ℝ) / 2) *
          Real.exp (-(α * euclideanSq (x - y)) / (4 * (r + t')))) := by ring
      _ ≤ max (C1 2 α β) (C2 2 α β) * (m⁻¹ * (r + t') ^ (-(d : ℝ) / 2) *
          Real.exp (-(α * euclideanSq (x - y)) / (4 * (r + t')))) :=
          mul_le_mul_of_nonneg_right hCi h0
      _ = _ := by ring
  by_cases hXy : X y a ^ 2 ≤ t'
  · have hc : m ≤ Real.sqrt r := Real.sqrt_le_sqrt (min_le_left _ _)
    exact (hmono _ hc).trans ((mul_le_mul' le_rfl (ha1 x y r t' hr hXy h hh)).trans
      (hfin _ (le_max_left _ _)))
  · exact (hmono _ le_rfl).trans ((mul_le_mul' le_rfl (ha2 x y r t' hr ht' h hh)).trans
      (hfin _ (le_max_right _ _)))

/-- `Γ₂[h] ≤ 2^{d/4}` times the tail at the side of the book's `E_{t′,r}` (AKM.txt 23992-23996):
the balls `B_{r′√t′}(y)` if `t′ < r`, the balls `B_{r′√r}(x)` if `r ≤ t′`, `r = t + s − t′`. -/
theorem lemma819Gamma_two_le {α β r t' : ℝ} (hr : 0 < r) (ht' : 0 < t') (x y : Vec d)
    (h : Vec d → ℝ) :
    lemma819Gamma 2 α β r t' x y h ≤ ENNReal.ofReal (2 ^ ((d : ℝ) / 4)) *
      greenTailLpNorm 2 (β - α) (if t' < r then Real.sqrt t' else Real.sqrt r)
        (if t' < r then y else x) h := by
  unfold lemma819Gamma
  simp only [ENNReal.toReal_ofNat]
  have e : (d : ℝ) / (2 * 2) = (d : ℝ) / 4 := by ring
  rw [e]
  split_ifs with hlt
  · refine (min_le_left _ _).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [div_le_iff₀ hr]; linarith
  · refine (min_le_right _ _).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    rw [div_le_iff₀ ht']; have := not_lt.1 hlt; linarith

/-! ## (9.98) -/


/-- The factor `1 + |z − y|/√t′` of (9.94) on the balls of `E_{t′,r}`: at most
`(1 + √2|x − y|/√T)(1 + r′)` on `B_{r′√t′}(y)` (`t′ < T − t′`) and on `B_{r′√(T−t′)}(x)`
(`T − t′ ≤ t′`, where `T ≤ 2t′`). -/
theorem one_add_div_le_98 {x y z : Vec d} {t' T r' : ℝ} (ht'0 : 0 < t') (htT : t' < T)
    (hr' : 1 < r')
    (hz : z ∈ ball (if t' < T - t' then y else x)
      (r' * (if t' < T - t' then Real.sqrt t' else Real.sqrt (T - t')))) :
    1 + euclideanNorm (z - y) / Real.sqrt t' ≤
      (1 + Real.sqrt 2 * euclideanNorm (x - y) / Real.sqrt T) * (1 + r') := by
  have hst : 0 < Real.sqrt t' := Real.sqrt_pos.2 ht'0
  have hT0 : 0 < T := by linarith
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.2 hT0
  have hxy0 : 0 ≤ euclideanNorm (x - y) := Real.sqrt_nonneg _
  have h3 : 0 ≤ Real.sqrt 2 * euclideanNorm (x - y) / Real.sqrt T :=
    div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hxy0) hsT.le
  have h4 : 0 ≤ Real.sqrt 2 * euclideanNorm (x - y) / Real.sqrt T * r' :=
    mul_nonneg h3 (by linarith)
  have e : (1 + Real.sqrt 2 * euclideanNorm (x - y) / Real.sqrt T) * (1 + r') =
      1 + r' + Real.sqrt 2 * euclideanNorm (x - y) / Real.sqrt T +
        Real.sqrt 2 * euclideanNorm (x - y) / Real.sqrt T * r' := by ring
  rw [e]
  split_ifs at hz with hlt
  · have hz' : euclideanNorm (z - y) / Real.sqrt t' < r' := by
      rw [div_lt_iff₀ hst]; exact hz
    linarith
  · have hrt' : T - t' ≤ t' := not_lt.1 hlt
    have hzx : euclideanNorm (z - x) < r' * Real.sqrt t' :=
      lt_of_lt_of_le hz (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrt') (by linarith))
    have htri := euclideanNorm_sub_le_sub_add z y x
    have hTt : Real.sqrt T ≤ Real.sqrt 2 * Real.sqrt t' := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have h1 : euclideanNorm (x - y) / Real.sqrt t' ≤
        Real.sqrt 2 * euclideanNorm (x - y) / Real.sqrt T := by
      rw [div_le_div_iff₀ hst hsT]
      calc euclideanNorm (x - y) * Real.sqrt T
          ≤ euclideanNorm (x - y) * (Real.sqrt 2 * Real.sqrt t') :=
            mul_le_mul_of_nonneg_left hTt hxy0
        _ = _ := by ring
    have h2 : euclideanNorm (z - y) / Real.sqrt t' ≤
        r' + euclideanNorm (x - y) / Real.sqrt t' := by
      rw [div_le_iff₀ hst, add_mul, div_mul_cancel₀ _ hst.ne']
      linarith
    linarith

/-- `Σ_{k,i,j}|a_{ij}(z)u_k| ≤ d²Λ Σ_k|u_k|`. -/
theorem sum_abs_entry_mul_le {Λ : ℝ} (a : CoefficientField d Λ) (z : Vec d) (u : Fin d → ℝ) :
    ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, |a z i j * u k| ≤
      (d : ℝ) ^ 2 * Λ * ∑ k : Fin d, |u k| := by
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  calc ∑ i : Fin d, ∑ j : Fin d, |a z i j * u k|
      ≤ ∑ _i : Fin d, ∑ _j : Fin d, Λ * |u k| := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have he : |a z i j| ≤ Λ := abs_entry_le_91 (a.symmetric z) (a.elliptic z) i j
        exact mul_le_mul_of_nonneg_right he (abs_nonneg _)
    _ = (d : ℝ) ^ 2 * Λ * |u k| := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- From the first display of (9.90) for `Q` (`display_9_90_Q`, first conjunct) to
`|∇²Q| ≤ (C + 1)(t′)^{−1}(4π/β)^{d/2}Φ_{t′/β}(y − z)`. -/
theorem hess_le_98 {h D C t' β : ℝ} (ht'0 : 0 < t') (hβ0 : 0 < β) (y z : Vec d) (hD : 0 ≤ D)
    (hle : t' * D + t' * h ≤ C * phiShort β t' (z - y)) :
    h ≤ (C + 1) * t'⁻¹ * ((4 * Real.pi / β) ^ ((d : ℝ) / 2) *
      euclideanHeatKernel (t' / β) (y - z)) := by
  have hΦ := phiShort_nonneg β ht'0 (z - y)
  have h1 : t' * h ≤ (C + 1) * phiShort β t' (z - y) := by nlinarith [mul_nonneg ht'0.le hD]
  rw [phiShort_eq_heatKernel hβ0 ht'0, show z - y = -(y - z) by abel,
    euclideanHeatKernel_neg] at h1
  calc h = t'⁻¹ * (t' * h) := by field_simp
    _ ≤ t'⁻¹ * ((C + 1) * ((4 * Real.pi / β) ^ ((d : ℝ) / 2) *
          euclideanHeatKernel (t' / β) (y - z))) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 ht'0.le)
    _ = _ := by ring

/-- `(1 + √2|x − y|/√T)exp(−α′|x − y|²/(4T)) ≤ √2 max(2, (α′ − α)⁻¹)exp(−α|x − y|²/(4T))`
(`Lemma915.one_add_mul_exp_le`). -/
theorem exp_absorb_98 {α α' T : ℝ} (hαα' : α < α') (hT0 : 0 < T) (x y : Vec d) :
    (1 + Real.sqrt 2 * euclideanNorm (x - y) / Real.sqrt T) *
        Real.exp (-(α' * euclideanSq (x - y)) / (4 * T)) ≤
      Real.sqrt 2 * max 2 (α' - α)⁻¹ * Real.exp (-α * euclideanSq (x - y) / (4 * T)) := by
  have h1 := Lemma915.one_add_mul_exp_le hαα' hT0 (x - y)
  have e1 : -(α' * euclideanSq (x - y)) / (4 * T) = -α' * euclideanSq (x - y) / (4 * T) := by
    ring
  rw [e1]
  have hs2 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  have hv : 0 ≤ euclideanNorm (x - y) / Real.sqrt T :=
    div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hF : 1 + Real.sqrt 2 * euclideanNorm (x - y) / Real.sqrt T ≤
      Real.sqrt 2 * (1 + euclideanNorm (x - y) / Real.sqrt T) := by
    rw [mul_add, mul_one, mul_div_assoc]
    linarith
  calc (1 + Real.sqrt 2 * euclideanNorm (x - y) / Real.sqrt T) *
        Real.exp (-α' * euclideanSq (x - y) / (4 * T))
      ≤ Real.sqrt 2 * (1 + euclideanNorm (x - y) / Real.sqrt T) *
          Real.exp (-α' * euclideanSq (x - y) / (4 * T)) :=
        mul_le_mul_of_nonneg_right hF (Real.exp_pos _).le
    _ = Real.sqrt 2 * ((1 + euclideanNorm (x - y) / Real.sqrt T) *
          Real.exp (-α' * euclideanSq (x - y) / (4 * T))) := by ring
    _ ≤ Real.sqrt 2 * (max 2 (α' - α)⁻¹ * Real.exp (-α * euclideanSq (x - y) / (4 * T))) :=
        mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- Bookkeeping of the constants of `display_9_98`. -/
theorem scalar_9_98_a {A c Cs q tC dd M ti mi L Tp F e k0 B E : ℝ}
    (hk0 : k0 = c * ti * (Cs * mi * E) * q) (hB : B = dd * M * L * F) (hE : E = Tp * e) :
    A * (k0 * (tC * B)) = (A * c * Cs * q * tC * dd * M * (ti * mi * L * Tp)) * (F * e) := by
  subst hk0 hB hE; ring

/-- Bookkeeping of the constants of `display_9_98`. -/
theorem scalar_9_98_b {A c Cs q tC dd M ti mi L Tp e s2 mx Ct : ℝ}
    (hC : Ct = A * (c * Cs * q * tC * dd * M * s2 * mx)) :
    (A * c * Cs * q * tC * dd * M * (ti * mi * L * Tp)) * (s2 * mx * e) =
      Ct * L * ti * mi * Tp * e := by
  subst hC; ring

/-- **(9.98)** (AKM.txt 23940-23965), in the book's sense `|Y| ⩽ O_σ(θ)`, with `T = t + s`: for
`1 ≤ t′ < T`, the `g`-part of the first term of (9.87) (`g` of (9.89)),
`∫|g(t′, z, y)| |∇²_z Q(t′, z, y)| |∇_y P(T − t′, x, z)| dz`, is almost surely at most a random
variable `X ≤ O_σ(C dimLog(1 + t′)(t′)^{−1}(t′ ∧ (T − t′))^{−1/2}T^{−d/2}exp(−α|x − y|²/(4T)))`.
"By (9.90) and (9.94)": `|g||∇²Q| ≤ C(t′)^{−1}Φ(t′/β, z − y)Σ_k|φ_{e_k}(z) − (φ_{e_k} ∗ Φ(t′, ·))(y)|`
(`display_9_90_Q`, first conjunct); "an application of Lemmas 8.19 and A.4": Lemma 8.19 with `p = 2`
(`lintegral_gradGreen_le`, b25 / b26), `Γ₂` at the side of `E_{t′,r}` (`lemma819Gamma_two_le`), and
Lemma A.4 for `Γ₂` (`aeOsBound_greenTailLpNorm_two`) with the pointwise bound (9.94) (`display_9_94`).
FILLED GAP: on {t' < X_sigma(y)^2} only (b26); Lemma 8.19 (b25) as printed for t' >= X_sigma(y)^2:
the factor is `(t′ ∧ (T − t′))^{−1/2}` in place of the printed `(T − t′)^{−1/2}` (they agree for
`t′ ≥ T − t′`; `∫ t′^{−1}(t′ ∧ (T − t′))^{−1/2} dt′ ≤ 5 t^{−1/2}`, c95f). On the balls `B_{r√(T−t′)}(x)`
the factor `1 + |z − y|/√t′` of (9.94) is at most `(1 + r)(1 + √2|x − y|/√T)`, absorbed by the
Gaussian (`Lemma915.one_add_mul_exp_le`, as the display before (9.98) absorbs it into `Φ`). For
`d > 2` the exponent is `σ` (RULING c95h, Q2); for `d = 2` the factor `dimLog 2 (1 + t′)` is
`log^{1/2}(1 + t′)`, as printed. The potentials are almost surely continuous (as in Lemma 9.15). -/
theorem display_9_98 (h914 : lemma_9_14_statement) (hb25 : greenConvolution_8_19)
    (hb26 : greenConvolution_8_19_noScale)
    (h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r))))
    (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 2) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) :
    ∃ C : ℝ, ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (φ : (k : Fin d) → Corrector P (unitVector k)),
      IsGreenFunctionData P G DxG DyG →
      (∀ k : Fin d, Measurable
        (fun p : CoefficientField d Λ × Vec d => (φ k).potential p.1 p.2)) →
      (∀ k : Fin d, ∀ᵐ a ∂P, Continuous ((φ k).potential a)) →
      ∀ (x y : Vec d) (T t' : ℝ), 1 ≤ t' → t' < T →
        ∃ X : CoefficientField d Λ → ℝ,
          (∀ᵐ a ∂P, ∫⁻ z, ENNReal.ofReal ((∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
                |a z i j * ((φ k).potential a z -
                  correctorHeatAverage ((φ k).potential a) t' y)|) *
              hessianNorm (fun x' => firstMomentHeatKernel (homogenizedMatrix P) (G a) t' x' y) z *
              euclideanNorm (DyG a (T - t') x z)) ≤ ENNReal.ofReal (X a)) ∧
          AEOsBound P X σ (C * dimLog d (1 + t') * t'⁻¹ * (Real.sqrt (min (T - t') t'))⁻¹ *
            T ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * T))) := by
  -- the exponents
  set s := max σ 1 with hsdef
  have hs1 : 1 ≤ s := le_max_right _ _
  set β := (α + Λ⁻¹) / 2 with hβdef
  have hαβ : α < β := by rw [hβdef]; linarith [hα.2]
  have hβ' : β < Λ⁻¹ := by rw [hβdef]; linarith [hα.2]
  have hβ0 : 0 < β := hα.1.trans hαβ
  set α' := (α + β) / 2 with hα'def
  have hαα' : α < α' := by rw [hα'def]; linarith
  have hα'β : α' < β := by rw [hα'def]; linarith
  have hα'0 : 0 < α' := hα.1.trans hαα'
  have hΛ0 : 0 < Λ := by linarith
  -- the inputs
  obtain ⟨C9, hC90, hC9⟩ := display_9_90_Q h914 hd hΛ ⟨hβ0, hβ'⟩
  obtain ⟨Cs, hCs0, hCs⟩ := lintegral_gradGreen_le hb25 hb26 hd hΛ hα'0 hα'β hβ'
  obtain ⟨M, hM, hb⟩ := display_9_94 h427 hd hΛ hs1 (max_lt hσ.2 (by norm_num))
  -- the constants
  set κ := β - α' with hκdef
  have hκ : 0 < κ := by rw [hκdef]; linarith
  set K0 := (4 * Real.pi / β) ^ ((d : ℝ) / 2) with hK0
  have hK00 : 0 < K0 := by rw [hK0]; positivity
  set c := (d : ℝ) ^ 2 * Λ * (C9 + 1) * K0 with hcdef
  have hc0 : 0 < c := by
    rw [hcdef]
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  set q := (2 : ℝ) ^ ((d : ℝ) / 4) with hqdef
  have hq0 : 0 < q := by rw [hqdef]; positivity
  set Ctot := (2 * Real.exp 1 - 1) ^ σ⁻¹ * (c * Cs * q * tailConst d κ s * d * M *
    Real.sqrt 2 * max 2 (α' - α)⁻¹) with hCtot
  refine ⟨Ctot, fun P G DxG DyG φ hG hφm hφc x y T t' ht' htT => ?_⟩
  have hP := hG.law
  have := hP.1
  have ht'0 : 0 < t' := by linarith
  have hT0 : 0 < T := by linarith
  set r := T - t' with hrdef
  have hr : 0 < r := by rw [hrdef]; linarith
  have hrt : r + t' = T := by rw [hrdef]; ring
  set m := Real.sqrt (min r t') with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 (lt_min hr ht'0)
  set L := dimLog d (1 + t') with hLdef
  have hL : 0 < L := dimLog_one_add_pos ht'
  set E' := T ^ (-(d : ℝ) / 2) * Real.exp (-(α' * euclideanSq (x - y)) / (4 * T)) with hE'
  have hE'0 : 0 < E' := mul_pos (Real.rpow_pos_of_pos hT0 _) (Real.exp_pos _)
  set F := 1 + Real.sqrt 2 * euclideanNorm (x - y) / Real.sqrt T with hFdef
  have hF1 : 1 ≤ F := by
    rw [hFdef]
    have : 0 ≤ Real.sqrt 2 * euclideanNorm (x - y) / Real.sqrt T :=
      div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    linarith
  -- the side of `E_{t′,r}`
  set c0 := if t' < r then y else x with hc0def
  set ρ0 := if t' < r then Real.sqrt t' else Real.sqrt r with hρ0def
  have hρ0 : 0 < ρ0 := by
    rw [hρ0def]; split_ifs
    · exact Real.sqrt_pos.2 ht'0
    · exact Real.sqrt_pos.2 hr
  -- the random function `H = Σ_k |φ_k − (φ_k ∗ Φ(t′))(y)|`
  set hk := fun (k : Fin d) (a : CoefficientField d Λ) =>
    correctorHeatAverage ((φ k).potential a) t' y with hhk
  set H := fun (a : CoefficientField d Λ) (z : Vec d) =>
    ∑ k : Fin d, |(φ k).potential a z - hk k a| with hHdef
  have hHm : Measurable (fun p : CoefficientField d Λ × Vec d => H p.1 p.2) := by
    refine Finset.measurable_sum _ fun k _ => ((hφm k).sub ?_).abs
    exact (measurable_correctorHeatAverage (hφm k) t' y).comp measurable_fst
  have hH0 : ∀ a z, 0 ≤ H a z := fun a z => Finset.sum_nonneg fun k _ => abs_nonneg _
  set θ := fun z : Vec d => ∑ _k : Fin d, M * L * (1 + euclideanNorm (z - y) / Real.sqrt t')
    with hθdef
  have hθ1 : ∀ z, θ z = d * (M * L * (1 + euclideanNorm (z - y) / Real.sqrt t')) := by
    intro z
    simp only [hθdef, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hθm : Measurable θ :=
    Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_const.add
      ((Lemma915.continuous_euclideanNorm_915.comp
        (continuous_id.sub continuous_const)).measurable.div_const _))
  have hθ0 : ∀ z, 0 < θ z := by
    intro z
    rw [hθ1]
    have : 0 ≤ euclideanNorm (z - y) / Real.sqrt t' :=
      div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    exact mul_pos hd0 (mul_pos (mul_pos hM hL) (by linarith))
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hbH : ∀ z, AEOsBound P (fun a => H a z) s (θ z) := fun z =>
    aeOsBound_finset_sum Finset.univ hne hs1 fun k _ => hb P hP φ hφm hφc k z y t' ht'
  set B := d * M * L * F with hBdef
  have hB : 0 < B := by rw [hBdef]; have := hM; positivity
  have hθB : ∀ r' : ℝ, 1 < r' → ∀ z ∈ ball c0 (r' * ρ0), θ z ≤ B * (1 + r') := by
    intro r' hr' z hz
    rw [hθ1, hBdef]
    have hst : 0 < Real.sqrt t' := Real.sqrt_pos.2 ht'0
    have key : 1 + euclideanNorm (z - y) / Real.sqrt t' ≤ F * (1 + r') := by
      rw [hc0def, hρ0def, hrdef] at hz
      rw [hFdef]
      exact one_add_div_le_98 ht'0 htT hr' hz
    have h0 : 0 ≤ (d : ℝ) * (M * L) := by have := hM; positivity
    calc (d : ℝ) * (M * L * (1 + euclideanNorm (z - y) / Real.sqrt t'))
        = (d * (M * L)) * (1 + euclideanNorm (z - y) / Real.sqrt t') := by ring
      _ ≤ (d * (M * L)) * (F * (1 + r')) := mul_le_mul_of_nonneg_left key h0
      _ = _ := by ring
  obtain ⟨hEq, hY⟩ := aeOsBound_greenTailLpNorm_two hHm hH0 hθm hθ0 hbH hκ hρ0 hB c0 hθB
  set Y := fun a => Real.sqrt (∫ q, H a q.2 ^ 2 ∂(tailMeasure κ ρ0 c0)) with hYdef
  set κ0 := c * t'⁻¹ * (Cs * m⁻¹ * E') * q with hκ0def
  have hκ00 : 0 < κ0 := by rw [hκ0def]; have := hm0; positivity
  refine ⟨fun a => κ0 * Y a, ?_, ?_⟩
  · -- the pathwise bound
    filter_upwards [hCs P G DxG DyG hG, hEq] with a ha haY
    have hpt : ∀ z, (∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          |a z i j * ((φ k).potential a z - correctorHeatAverage ((φ k).potential a) t' y)|) *
          hessianNorm (fun x' => firstMomentHeatKernel (homogenizedMatrix P) (G a) t' x' y) z *
          euclideanNorm (DyG a (T - t') x z) ≤
        (c * t'⁻¹) * (euclideanHeatKernel (t' / β) (y - z) * |H a z| *
          euclideanNorm (DyG a r x z)) := by
      intro z
      have hn : 0 ≤ euclideanNorm (DyG a r x z) := Real.sqrt_nonneg _
      have hg : (∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          |a z i j * ((φ k).potential a z - correctorHeatAverage ((φ k).potential a) t' y)|) ≤
          (d : ℝ) ^ 2 * Λ * H a z :=
        sum_abs_entry_mul_le a z (fun k => (φ k).potential a z - hk k a)
      have hhess : hessianNorm (fun x' => firstMomentHeatKernel (homogenizedMatrix P) (G a) t' x' y)
          z ≤ (C9 + 1) * t'⁻¹ * (K0 * euclideanHeatKernel (t' / β) (y - z)) :=
        hess_le_98 ht'0 hβ0 y z (abs_nonneg _) (hC9 P G DxG DyG hG a t' ht'0 y z).1
      have hhess0 : 0 ≤ hessianNorm (fun x' => firstMomentHeatKernel (homogenizedMatrix P) (G a)
          t' x' y) z := Real.sqrt_nonneg _
      have hHz : |H a z| = H a z := abs_of_nonneg (hH0 a z)
      rw [hHz, show T - t' = r from rfl]
      have hK : 0 ≤ euclideanHeatKernel (t' / β) (y - z) := by
        unfold euclideanHeatKernel
        exact mul_nonneg (Real.rpow_nonneg
          (mul_nonneg (by positivity) (div_pos ht'0 hβ0).le) _) (Real.exp_pos _).le
      have hgs0 : 0 ≤ ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          |a z i j * ((φ k).potential a z - correctorHeatAverage ((φ k).potential a) t' y)| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          abs_nonneg _
      calc _ ≤ ((d : ℝ) ^ 2 * Λ * H a z) *
            ((C9 + 1) * t'⁻¹ * (K0 * euclideanHeatKernel (t' / β) (y - z))) *
            euclideanNorm (DyG a r x z) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hg hhess hhess0 (by
              have := hH0 a z; positivity)) hn
        _ = _ := by rw [hcdef]; ring
    have hHm' : Measurable (H a) := hHm.comp (measurable_const.prodMk measurable_id)
    have hc1 : 0 ≤ c * t'⁻¹ := mul_nonneg hc0.le (inv_nonneg.2 ht'0.le)
    calc ∫⁻ z, ENNReal.ofReal ((∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
            |a z i j * ((φ k).potential a z - correctorHeatAverage ((φ k).potential a) t' y)|) *
          hessianNorm (fun x' => firstMomentHeatKernel (homogenizedMatrix P) (G a) t' x' y) z *
          euclideanNorm (DyG a (T - t') x z))
        ≤ ∫⁻ z, ENNReal.ofReal (c * t'⁻¹) * ENNReal.ofReal (euclideanHeatKernel (t' / β) (y - z) *
            |H a z| * euclideanNorm (DyG a r x z)) := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_mul hc1]
          exact ENNReal.ofReal_le_ofReal (hpt z)
      _ = ENNReal.ofReal (c * t'⁻¹) * ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t' / β) (y - z) *
            |H a z| * euclideanNorm (DyG a r x z)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (c * t'⁻¹) * (ENNReal.ofReal (Cs * m⁻¹ * (r + t') ^ (-(d : ℝ) / 2) *
            Real.exp (-(α' * euclideanSq (x - y)) / (4 * (r + t')))) *
            lemma819Gamma 2 α' β r t' x y (H a)) :=
          mul_le_mul' le_rfl (ha x y r t' hr ht'0 (H a) hHm')
      _ ≤ ENNReal.ofReal (c * t'⁻¹) * (ENNReal.ofReal (Cs * m⁻¹ * E') *
            (ENNReal.ofReal q * ENNReal.ofReal (Y a))) := by
          rw [hrt]
          refine mul_le_mul' le_rfl (mul_le_mul' (le_of_eq (by rw [hE']; ring_nf)) ?_)
          refine (lemma819Gamma_two_le hr ht'0 x y (H a)).trans (le_of_eq ?_)
          rw [← hc0def, ← hρ0def, ← hκdef, haY]
      _ = ENNReal.ofReal (κ0 * Y a) := by
          have h1 : 0 ≤ Cs * m⁻¹ * E' := by have := hm0; positivity
          rw [← ENNReal.ofReal_mul hq0.le, ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul hc1,
            hκ0def]
          ring_nf
  · -- the stochastic bound
    have h1 := (hY.const_mul hκ00).mono_exponent hσ.1 (le_max_left σ 1)
    refine h1.mono_scale ?_
    have hexp : F * Real.exp (-(α' * euclideanSq (x - y)) / (4 * T)) ≤
        Real.sqrt 2 * max 2 (α' - α)⁻¹ * Real.exp (-α * euclideanSq (x - y) / (4 * T)) := by
      rw [hFdef]; exact exp_absorb_98 hαα' hT0 x y
    have hA0 : 0 ≤ (2 * Real.exp 1 - 1) ^ σ⁻¹ * c * Cs * q * tailConst d κ s * d * M := by
      have he := Real.add_one_le_exp 1
      have := tailConst_pos d κ s
      have := hM
      have : 0 ≤ (2 * Real.exp 1 - 1) ^ σ⁻¹ := Real.rpow_nonneg (by linarith) _
      positivity
    have hW0 : 0 ≤ t'⁻¹ * m⁻¹ * L * T ^ (-(d : ℝ) / 2) := by
      have := Real.rpow_pos_of_pos hT0 (-(d : ℝ) / 2)
      have := hm0
      positivity
    calc (2 * Real.exp 1 - 1) ^ σ⁻¹ * (κ0 * (tailConst d κ s * B))
        = ((2 * Real.exp 1 - 1) ^ σ⁻¹ * c * Cs * q * tailConst d κ s * d * M *
            (t'⁻¹ * m⁻¹ * L * T ^ (-(d : ℝ) / 2))) *
            (F * Real.exp (-(α' * euclideanSq (x - y)) / (4 * T))) := by
          exact scalar_9_98_a hκ0def hBdef hE'
      _ ≤ ((2 * Real.exp 1 - 1) ^ σ⁻¹ * c * Cs * q * tailConst d κ s * d * M *
            (t'⁻¹ * m⁻¹ * L * T ^ (-(d : ℝ) / 2))) *
            (Real.sqrt 2 * max 2 (α' - α)⁻¹ * Real.exp (-α * euclideanSq (x - y) / (4 * T))) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg hA0 hW0)
      _ = _ := scalar_9_98_b hCtot

/-! ## (9.100) from (9.99) -/

/-- The book's `(S_{e_k,ji})_{E}` of (9.88): the averages of the entries of `S_k` over the ball
`E = B_ρ(c)` (AKM.txt 23784-23790; `E_{t′} = B_{√(T−t′)}(x)` if `T − t′ ≤ t′`, `B_{√t′}(y)` else). -/
def fluxAverage919 {Λ : ℝ} (S : CoefficientField d Λ → Fin d → Vec d → Mat d)
    (a : CoefficientField d Λ) (c : Vec d) (ρ : ℝ) : Fin d → Mat d :=
  fun k => Matrix.of fun i j => ⨍ w in ball c ρ, S a k w i j

/-- **(9.100) from (9.99)** (AKM.txt 23992-24016), in the book's sense, with `T = t + s`: for
`1 ≤ t′` and `t′ + 1 ≤ T`, the `f`-part of the first term of (9.87) (`f` of (9.88), centred at the
averages over `E_{t′}`), `∫|f(t′, z, y)| |∇²_z Q(t′, z, y)| |∇_y P(T − t′, x, z)| dz`, is almost surely
at most a random variable
`X ≤ O_σ(C dimLog(1 + t′)(t′)^{−1}(t′ ∧ (T − t′))^{−1/2}T^{−d/2}exp(−α|x − y|²/(4T)))`, given (9.99)
in the form `h99`: the Gaussian-weighted `L²` tail of `f` on the balls `E_{t′,r}` is
`O_σ(C₉₉ dimLog(1 + t′))`, with the weight of `Γ₂` (RULING c95e, Q4: "(9.99) proved with the Gamma_2
weight of (8.60); printed proof verbatim"). "Using Lemmas 8.19 and A.4 again": (9.90)
(`display_9_90_Q`), Lemma 8.19 with `p = 2` (`lintegral_gradGreen_le`, b25 / b26) and `Γ₂` at the
side of `E_{t′,r}` (`lemma819Gamma_two_le`).
FILLED GAP: on {t' < X_sigma(y)^2} only (b26); Lemma 8.19 (b25) as printed for t' >= X_sigma(y)^2. -/
theorem display_9_100 (h914 : lemma_9_14_statement) (hb25 : greenConvolution_8_19)
    (hb26 : greenConvolution_8_19_noScale) (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {σ : ℝ}
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) Λ⁻¹) (C99 : ℝ → ℝ) :
    ∃ C : ℝ, ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
      (S : CoefficientField d Λ → Fin d → Vec d → Mat d),
      IsGreenFunctionData P G DxG DyG →
      (∀ᵐ a ∂P, ∀ k i j, Measurable fun z => S a k z i j) →
      (∀ κ : ℝ, 0 < κ → ∀ (x y : Vec d) (T t' : ℝ), 1 ≤ t' → t' + 1 ≤ T →
        ∃ Yf : CoefficientField d Λ → ℝ,
          (∀ᵐ a ∂P, greenTailLpNorm 2 κ
              (if t' < T - t' then Real.sqrt t' else Real.sqrt (T - t'))
              (if t' < T - t' then y else x)
              (fun z => ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
                |S a k z i j - fluxAverage919 S a (if t' < T - t' then y else x)
                  (if t' < T - t' then Real.sqrt t' else Real.sqrt (T - t')) k i j|) ≤
              ENNReal.ofReal (Yf a)) ∧
          AEOsBound P Yf σ (C99 κ * dimLog d (1 + t'))) →
      ∀ (x y : Vec d) (T t' : ℝ), 1 ≤ t' → t' + 1 ≤ T →
        ∃ X : CoefficientField d Λ → ℝ,
          (∀ᵐ a ∂P, ∫⁻ z, ENNReal.ofReal ((∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
                |S a k z i j - fluxAverage919 S a (if t' < T - t' then y else x)
                  (if t' < T - t' then Real.sqrt t' else Real.sqrt (T - t')) k i j|) *
              hessianNorm (fun x' => firstMomentHeatKernel (homogenizedMatrix P) (G a) t' x' y) z *
              euclideanNorm (DyG a (T - t') x z)) ≤ ENNReal.ofReal (X a)) ∧
          AEOsBound P X σ (C * dimLog d (1 + t') * t'⁻¹ * (Real.sqrt (min (T - t') t'))⁻¹ *
            T ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * T))) := by
  -- the exponents
  set β := (α + Λ⁻¹) / 2 with hβdef
  have hαβ : α < β := by rw [hβdef]; linarith [hα.2]
  have hβ' : β < Λ⁻¹ := by rw [hβdef]; linarith [hα.2]
  have hβ0 : 0 < β := hα.1.trans hαβ
  set α' := (α + β) / 2 with hα'def
  have hαα' : α < α' := by rw [hα'def]; linarith
  have hα'β : α' < β := by rw [hα'def]; linarith
  have hα'0 : 0 < α' := hα.1.trans hαα'
  -- the inputs
  obtain ⟨C9, hC90, hC9⟩ := display_9_90_Q h914 hd hΛ ⟨hβ0, hβ'⟩
  obtain ⟨Cs, hCs0, hCs⟩ := lintegral_gradGreen_le hb25 hb26 hd hΛ hα'0 hα'β hβ'
  -- the constants
  set κ := β - α' with hκdef
  have hκ : 0 < κ := by rw [hκdef]; linarith
  set K0 := (4 * Real.pi / β) ^ ((d : ℝ) / 2) with hK0
  have hK00 : 0 < K0 := by rw [hK0]; positivity
  set c := (C9 + 1) * K0 with hcdef
  have hc0 : 0 < c := by rw [hcdef]; positivity
  set q := (2 : ℝ) ^ ((d : ℝ) / 4) with hqdef
  have hq0 : 0 < q := by rw [hqdef]; positivity
  refine ⟨c * Cs * q * C99 κ, fun P G DxG DyG S hG hSm h99 x y T t' ht' htT => ?_⟩
  have ht'0 : 0 < t' := by linarith
  have hT0 : 0 < T := by linarith
  have htT' : t' < T := by linarith
  set r := T - t' with hrdef
  have hr : 0 < r := by rw [hrdef]; linarith
  have hrt : r + t' = T := by rw [hrdef]; ring
  set m := Real.sqrt (min r t') with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 (lt_min hr ht'0)
  set E' := T ^ (-(d : ℝ) / 2) * Real.exp (-(α' * euclideanSq (x - y)) / (4 * T)) with hE'
  have hE'0 : 0 < E' := mul_pos (Real.rpow_pos_of_pos hT0 _) (Real.exp_pos _)
  obtain ⟨Yf, hYf, hYfO⟩ := h99 κ hκ x y T t' ht' htT
  set κ0 := c * t'⁻¹ * (Cs * m⁻¹ * E') * q with hκ0def
  have hκ00 : 0 < κ0 := by rw [hκ0def]; have := hm0; positivity
  refine ⟨fun a => κ0 * Yf a, ?_, ?_⟩
  · filter_upwards [hCs P G DxG DyG hG, hYf, hSm] with a ha haY haS
    set f := fun z => ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
      |S a k z i j - fluxAverage919 S a (if t' < r then y else x)
        (if t' < r then Real.sqrt t' else Real.sqrt r) k i j| with hfdef
    have hfm : Measurable f :=
      Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun i _ =>
        Finset.measurable_sum _ fun j _ => ((haS k i j).sub measurable_const).abs
    have hf0 : ∀ z, 0 ≤ f z := fun z => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hpt : ∀ z, f z *
          hessianNorm (fun x' => firstMomentHeatKernel (homogenizedMatrix P) (G a) t' x' y) z *
          euclideanNorm (DyG a (T - t') x z) ≤
        (c * t'⁻¹) * (euclideanHeatKernel (t' / β) (y - z) * |f z| *
          euclideanNorm (DyG a r x z)) := by
      intro z
      have hn : 0 ≤ euclideanNorm (DyG a r x z) := Real.sqrt_nonneg _
      have hhess := hess_le_98 ht'0 hβ0 y z (abs_nonneg _) (hC9 P G DxG DyG hG a t' ht'0 y z).1
      rw [abs_of_nonneg (hf0 z), show T - t' = r from rfl]
      calc f z * hessianNorm (fun x' => firstMomentHeatKernel (homogenizedMatrix P) (G a) t' x' y)
            z * euclideanNorm (DyG a r x z)
          ≤ f z * ((C9 + 1) * t'⁻¹ * (K0 * euclideanHeatKernel (t' / β) (y - z))) *
            euclideanNorm (DyG a r x z) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhess (hf0 z)) hn
        _ = _ := by rw [hcdef]; ring
    have hc1 : 0 ≤ c * t'⁻¹ := mul_nonneg hc0.le (inv_nonneg.2 ht'0.le)
    calc ∫⁻ z, ENNReal.ofReal (f z *
          hessianNorm (fun x' => firstMomentHeatKernel (homogenizedMatrix P) (G a) t' x' y) z *
          euclideanNorm (DyG a (T - t') x z))
        ≤ ∫⁻ z, ENNReal.ofReal (c * t'⁻¹) * ENNReal.ofReal (euclideanHeatKernel (t' / β) (y - z) *
            |f z| * euclideanNorm (DyG a r x z)) := by
          refine lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_mul hc1]
          exact ENNReal.ofReal_le_ofReal (hpt z)
      _ = ENNReal.ofReal (c * t'⁻¹) * ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (t' / β) (y - z) *
            |f z| * euclideanNorm (DyG a r x z)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (c * t'⁻¹) * (ENNReal.ofReal (Cs * m⁻¹ * (r + t') ^ (-(d : ℝ) / 2) *
            Real.exp (-(α' * euclideanSq (x - y)) / (4 * (r + t')))) *
            lemma819Gamma 2 α' β r t' x y f) :=
          mul_le_mul' le_rfl (ha x y r t' hr ht'0 f hfm)
      _ ≤ ENNReal.ofReal (c * t'⁻¹) * (ENNReal.ofReal (Cs * m⁻¹ * E') *
            (ENNReal.ofReal q * ENNReal.ofReal (Yf a))) := by
          rw [hrt]
          refine mul_le_mul' le_rfl (mul_le_mul' (le_of_eq (by rw [hE']; ring_nf)) ?_)
          refine (lemma819Gamma_two_le hr ht'0 x y f).trans (mul_le_mul' le_rfl ?_)
          rw [← hκdef]
          exact haY
      _ = ENNReal.ofReal (κ0 * Yf a) := by
          have h1 : 0 ≤ Cs * m⁻¹ * E' := by have := hm0; positivity
          rw [← ENNReal.ofReal_mul hq0.le, ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul hc1,
            hκ0def]
          ring_nf
  · refine (hYfO.const_mul hκ00).mono_scale ?_
    have hL : 0 < dimLog d (1 + t') := dimLog_one_add_pos ht'
    have hC99 : 0 < C99 κ := (hYfO.2.2.1).trans_le' le_rfl |> fun h =>
      (pos_of_mul_pos_left h hL.le)
    have hexp : Real.exp (-(α' * euclideanSq (x - y)) / (4 * T)) ≤
        Real.exp (-α * euclideanSq (x - y) / (4 * T)) := by
      refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by linarith))
      have : 0 ≤ euclideanSq (x - y) := by
        unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
      nlinarith
    have hW0 : 0 ≤ c * Cs * q * C99 κ * dimLog d (1 + t') * t'⁻¹ * m⁻¹ * T ^ (-(d : ℝ) / 2) := by
      have := Real.rpow_pos_of_pos hT0 (-(d : ℝ) / 2)
      have := hm0
      positivity
    calc κ0 * (C99 κ * dimLog d (1 + t'))
        = (c * Cs * q * C99 κ * dimLog d (1 + t') * t'⁻¹ * m⁻¹ * T ^ (-(d : ℝ) / 2)) *
            Real.exp (-(α' * euclideanSq (x - y)) / (4 * T)) := by
          rw [hκ0def, hE']; ring
      _ ≤ (c * Cs * q * C99 κ * dimLog d (1 + t') * t'⁻¹ * m⁻¹ * T ^ (-(d : ℝ) / 2)) *
            Real.exp (-α * euclideanSq (x - y) / (4 * T)) :=
          mul_le_mul_of_nonneg_left hexp hW0
      _ = _ := by ring

end Lemma919

end QSH
