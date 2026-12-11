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
    rw [div_le_iff₀ ht']; push_neg at hlt; linarith

end Lemma919

end QSH
