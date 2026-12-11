import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919TimeWeights
import QuantitativeStochasticHomogenization.Ch09.Sec02.Induction973Of
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma915Local

/-!
# Lemma 9.19, Step 1: Lemma A.4 in time and the weighted time integral

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 1, AKM.txt 24035-24037: "Combining (9.101),
(9.91), (9.97), integrating over time and applying Lemma A.4, we obtain (9.86)."

* `lemmaA4_time`: "integrating over time and applying Lemma A.4" (RULING c95-A4t, form (a′)).
  Lemma A.4 (`lemmaA4`) is applied with `μ` the Lebesgue measure on `(t, b)` to
  `X(t′, a) = 1_N(t′)|Ĩ(a, t′)|`, where `Ĩ` is a jointly measurable version of the space integral
  `I(a, t′)` and `N` is a measurable set of times of full measure on which the per-time bound holds.
  Filled gap (the measurability row of `exists_measurable_integrand_9_19`): Lemma A.4 is applied to
  `1_N|Ĩ|`, with `N` a measurable full-measure set of times on which (9.87) holds a.s.;
  `∫|I| = ∫1_N|Ĩ|` a.s. Off `N`, `X = 0` satisfies the hypothesis of Lemma A.4 trivially.
* `integral_weight_9_86_le`: the time integral of the weight of (9.101), (9.91) and (9.97) with the
  factor `dimLog(1 + t′)` kept inside, `≤ 42 dimLog(1 + t)t^{−1/2}`: the printed `log^{1/2}(1 + t)` of
  (9.86) (c95f §2: `log(1 + t′) ≤ log(1 + t) + log(t′/t)` for `t′ ≥ t`; the second part is paid by
  the decay in `t′`).
-/

open MeasureTheory Set Filter intervalIntegral

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-- The constant of Lemma A.4 (`lemmaA4`). -/
def cA4 (σ : ℝ) : ℝ := if σ < 1 then (1 + (1 - σ) / (σ * Real.log 2)) ^ σ⁻¹ else 1

theorem cA4_pos {σ : ℝ} (hσ : 0 < σ) : 0 < cA4 σ := by
  unfold cA4
  split_ifs with h
  · refine Real.rpow_pos_of_pos ?_ _
    have : 0 < (1 - σ) / (σ * Real.log 2) :=
      div_pos (by linarith) (mul_pos hσ (Real.log_pos (by norm_num)))
    linarith
  · exact one_pos

/-- **"Integrating over time and applying Lemma A.4"** (AKM.txt 24035-24037), form (a′) of RULING
c95-A4t. `Ĩ` is a jointly measurable version of the space integral `I(a, ·)` on `(t, b)` (almost
surely), and for every time `t′` of a measurable set `N` of full measure in `(t, b)` the bound
`|Ĩ(·, t′)| ⩽ O_σ(θ(t′))` holds. Lemma A.4 is applied to `X(t′, a) = 1_N(t′)|Ĩ(a, t′)|` and the
Lebesgue measure on `(t, b)`; almost surely `∫_t^b |I(a, t′)| dt′ = ∫ X(t′, a) dt′`. Filled gap
(measurability, as in `exists_measurable_integrand_9_19`). -/
theorem lemmaA4_time {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {It : Ω × ℝ → ℝ} (hIt : Measurable It) {I : Ω → ℝ → ℝ} {t b σ : ℝ} (htb : t < b)
    (hσ : 0 < σ) {N : Set ℝ} (hN : MeasurableSet N) (hNc : volume (Ioo t b \ N) = 0)
    {θ : ℝ → ℝ} (hθc : ContinuousOn θ (Icc t b)) (hθpos : ∀ t' ∈ Icc t b, 0 < θ t')
    (hagree : ∀ᵐ a ∂P, ∀ t' ∈ Ioo t b, I a t' = It (a, t'))
    (hbound : ∀ t' ∈ N ∩ Ioo t b, AEOsBound P (fun a => |It (a, t')|) σ (θ t')) :
    AEOsBound P (fun a => ∫ t' in t..b, |I a t'|) σ (cA4 σ * ∫ t' in t..b, θ t') := by
  set M := N ∩ Ioo t b with hMdef
  have hM : MeasurableSet M := hN.inter measurableSet_Ioo
  set X : ℝ → Ω → ℝ := fun t' a => M.indicator (fun t'' => |It (a, t'')|) t' with hXdef
  have hXm : Measurable (fun w : Ω × ℝ => X w.2 w.1) := by
    have e : (fun w : Ω × ℝ => X w.2 w.1) =
        (Prod.snd ⁻¹' M : Set (Ω × ℝ)).indicator (fun w => |It w|) := by
      funext w
      by_cases h : w.2 ∈ M
      · simp [hXdef, Set.indicator, h]
      · simp [hXdef, Set.indicator, h]
    rw [e]
    exact hIt.abs.indicator (measurable_snd hM)
  have hX0 : ∀ z ω, 0 ≤ X z ω := fun z ω =>
    Set.indicator_nonneg (fun _ _ => abs_nonneg _) z
  set θ' : ℝ → ℝ := (Icc t b).piecewise θ (fun _ => 1) with hθ'def
  have hθ'm : Measurable θ' := hθc.measurable_piecewise continuousOn_const measurableSet_Icc
  have hθ'pos : ∀ z, 0 < θ' z := by
    intro z
    by_cases h : z ∈ Icc t b
    · simp only [hθ'def, Set.piecewise, h, ↓reduceIte]; exact hθpos z h
    · simp only [hθ'def, Set.piecewise, h, ↓reduceIte]; exact one_pos
  have heq : EqOn θ θ' (Ioo t b) := fun z hz => by
    simp only [hθ'def, Set.piecewise, Ioo_subset_Icc_self hz, ↓reduceIte]
  set μ : Measure ℝ := volume.restrict (Ioo t b) with hμ
  have hθi : Integrable θ' μ :=
    ((hθc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun heq
      measurableSet_Ioo)
  have hθint : ∫ z, θ' z ∂μ = ∫ t' in t..b, θ t' := by
    rw [intervalIntegral.integral_of_le htb.le, integral_Ioc_eq_integral_Ioo, hμ]
    exact (setIntegral_congr_fun measurableSet_Ioo heq).symm
  have hθpos' : 0 < ∫ z, θ' z ∂μ := by
    rw [hθint]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hθc.intervalIntegrable_of_Icc htb.le) (fun z hz => hθpos z (Ioo_subset_Icc_self hz)) htb
  have hX : ∀ z, AEOsBound P (X z) σ (θ' z) := by
    intro z
    by_cases h : z ∈ M
    · have e : X z = fun a => |It (a, z)| := by
        funext a; simp [hXdef, Set.indicator, h]
      rw [e, show θ' z = θ z from (heq h.2).symm]
      exact hbound z h
    · have e : X z = fun _ => 0 := by
        funext a; simp [hXdef, Set.indicator, h]
      rw [e]
      exact Lemma915.aeOsBound_of_ae_eq_zero (Eventually.of_forall fun _ => rfl) hσ (hθ'pos z)
  obtain ⟨-, hA⟩ := Induction973.lemmaA4 (μ := μ) hXm hX0 hθ'm hθi hθpos' hX
  rw [hθint] at hA
  have hN' : ∀ᵐ z ∂(volume : Measure ℝ), z ∉ Ioo t b \ N := measure_eq_zero_iff_ae_notMem.1 hNc
  have hae : ∀ᵐ a ∂P, ∫ z, X z a ∂μ = ∫ t' in t..b, |I a t'| := by
    filter_upwards [hagree] with a ha
    rw [intervalIntegral.integral_of_le htb.le, integral_Ioc_eq_integral_Ioo, hμ]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hN'] with z hz hzI
    have hzN : z ∈ N := by
      by_contra hc; exact hz ⟨hzI, hc⟩
    simp [hXdef, Set.indicator, show z ∈ M from ⟨hzN, hzI⟩, ha z hzI]
  have hcA : cA4 σ = (if σ < 1 then (1 + (1 - σ) / (σ * Real.log 2)) ^ σ⁻¹ else 1) := rfl
  rw [hcA]
  exact hA.of_le_ae (hA.1.congr hae) (hae.mono fun a h => h.symm.le)

/-! ## The weighted time integral -/

/-- `log(1 + t′)^{1/2} ⩽ log(1 + t)^{1/2}(1 + 2(t′/t)^{1/4})` for `1 ≤ t ≤ t′`, and the same for
`dimLog`: `log(1 + t′) ⩽ log(1 + t) + log(t′/t)` and `log u ⩽ 2u^{1/2}`. -/
theorem dimLog_le_mul {t t' : ℝ} (ht : 1 ≤ t) (htt : t ≤ t') :
    dimLog d (1 + t') ≤ dimLog d (1 + t) * (1 + 2 * (t' / t) ^ (1 / 4 : ℝ)) := by
  have ht0 : 0 < t := by linarith
  have hu : 1 ≤ t' / t := (one_le_div ht0).2 htt
  have hq : 0 ≤ (t' / t) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  unfold dimLog
  split_ifs with h
  · nlinarith
  · -- d = 2: square roots
    set u := t' / t with hudef
    set L := Real.log (1 + t) with hL
    have hL2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith)
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hL0 : 0 < L := by linarith
    -- log(1 + t′) ≤ L + log u
    have h1 : Real.log (1 + t') ≤ L + Real.log u := by
      rw [hL, ← Real.log_mul (by linarith) (by linarith)]
      refine Real.log_le_log (by linarith) ?_
      rw [hudef, mul_div_assoc', le_div_iff₀ ht0]
      nlinarith
    -- log u ≤ 2u^{1/2}
    have hsq : 0 < u ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h2 : Real.log u ≤ 2 * u ^ (1 / 2 : ℝ) := by
      have e : Real.log u = 2 * Real.log (u ^ (1 / 2 : ℝ)) := by
        rw [Real.log_rpow (by linarith)]; ring
      rw [e]
      have := Real.log_le_sub_one_of_pos hsq
      linarith
    have hlu0 : 0 ≤ Real.log u := Real.log_nonneg hu
    -- (u^{1/2})^{1/2} = u^{1/4}
    have hq2 : (u ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = u ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul (by linarith)]; norm_num
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hs1 : Real.sqrt (Real.log (1 + t')) ≤ Real.sqrt L + Real.sqrt (Real.log u) := by
      calc Real.sqrt (Real.log (1 + t')) ≤ Real.sqrt (L + Real.log u) := Real.sqrt_le_sqrt h1
        _ ≤ Real.sqrt ((Real.sqrt L + Real.sqrt (Real.log u)) ^ 2) := by
            refine Real.sqrt_le_sqrt ?_
            nlinarith [Real.sq_sqrt hL0.le, Real.sq_sqrt hlu0, Real.sqrt_nonneg L,
              Real.sqrt_nonneg (Real.log u)]
        _ = Real.sqrt L + Real.sqrt (Real.log u) :=
            Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hs2 : Real.sqrt (Real.log u) ≤ Real.sqrt 2 * u ^ (1 / 4 : ℝ) := by
      calc Real.sqrt (Real.log u) ≤ Real.sqrt (2 * u ^ (1 / 2 : ℝ)) := Real.sqrt_le_sqrt h2
        _ = Real.sqrt 2 * u ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (u ^ (1 / 2 : ℝ)), hq2]
    have hs3 : Real.sqrt 2 ≤ 2 * Real.sqrt L := by
      rw [show (2 : ℝ) * Real.sqrt L = Real.sqrt (4 * L) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hs4 : Real.sqrt 2 * u ^ (1 / 4 : ℝ) ≤ 2 * Real.sqrt L * u ^ (1 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_right hs3 hq
    nlinarith

/-- `∫_t^b (t′)^{−5/4} dt′ ≤ 4t^{−1/4}`. -/
theorem integral_rpow_neg_five_quarters_le {t b : ℝ} (ht : 0 < t) (htb : t ≤ b) :
    ∫ t' in t..b, t' ^ (-(5 / 4 : ℝ)) ≤ 4 * t ^ (-(1 / 4 : ℝ)) := by
  have h0 : (0 : ℝ) ∉ uIcc t b := by
    rw [uIcc_of_le htb]; intro h; linarith [h.1]
  rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
  have hb : 0 ≤ b ^ (-(5 / 4 : ℝ) + 1) := Real.rpow_nonneg (ht.trans_le htb).le _
  have e : (-(5 / 4 : ℝ) + 1) = -(1 / 4 : ℝ) := by norm_num
  rw [e] at hb ⊢
  rw [div_le_iff_of_neg (by norm_num : (-(1 / 4 : ℝ)) < 0)]
  nlinarith [Real.rpow_nonneg ht.le (-(1 / 4 : ℝ))]

/-- The weight of (9.101) + (9.91) + (9.97) in `t′`, `T = t + s`, with the factor
`dimLog(1 + t′)` (RULING c95-A4t: not coarsened to `dimLog(1 + T)`). -/
def weight986 (d : ℕ) (T t' : ℝ) : ℝ :=
  dimLog d (1 + t') * (t'⁻¹ * (Real.sqrt (min (T - t') t'))⁻¹ + 2 * t' ^ (-(3 / 2 : ℝ)))

theorem dimLog_pos {r : ℝ} (hr : 1 < r) : 0 < dimLog d r := by
  unfold dimLog
  split_ifs
  · exact one_pos
  · exact Real.rpow_pos_of_pos (Real.log_pos hr) _

theorem continuousOn_dimLog : ContinuousOn (fun r => dimLog d r) (Ioi 1) := by
  unfold dimLog
  split_ifs
  · exact continuousOn_const
  · intro r hr
    exact ((Real.continuousAt_log (by linarith [mem_Ioi.1 hr])).rpow_const
      (Or.inr (by norm_num))).continuousWithinAt

theorem weight986_pos {T t' : ℝ} (ht' : 0 < t') (htT : t' < T) : 0 < weight986 d T t' := by
  unfold weight986
  refine mul_pos (dimLog_pos (by linarith)) (add_pos (mul_pos (inv_pos.2 ht')
    (inv_pos.2 (Real.sqrt_pos.2 (lt_min (by linarith) ht')))) ?_)
  exact mul_pos two_pos (Real.rpow_pos_of_pos ht' _)

theorem continuousOn_weight986 {t b T : ℝ} (ht : 0 < t) (hbT : b < T) :
    ContinuousOn (weight986 d T) (Icc t b) := by
  have hpos : ∀ t' ∈ Icc t b, 0 < t' ∧ 0 < T - t' := fun t' h =>
    ⟨by linarith [h.1], by linarith [h.2]⟩
  refine ((continuousOn_dimLog (d := d)).comp (continuousOn_const.add continuousOn_id)
    fun t' h => ?_).mul ?_
  · show 1 < 1 + t'; linarith [(hpos t' h).1]
  refine ((continuousOn_id.inv₀ fun t' h => (hpos t' h).1.ne').mul ?_).add ?_
  · refine ((Real.continuous_sqrt.comp ((continuous_const.sub continuous_id).min
      continuous_id)).continuousOn).inv₀ fun t' h => ?_
    exact (Real.sqrt_pos.2 (lt_min (hpos t' h).2 (hpos t' h).1)).ne'
  · exact continuousOn_const.mul fun t' h =>
      (Real.continuousAt_rpow_const _ _ (Or.inl (hpos t' h).1.ne')).continuousWithinAt

/-- **The time integral of the weights of (9.101), (9.91), (9.97)** with the factor
`dimLog(1 + t′)`: `∫_t^b dimLog(1 + t′)((t′)^{−1}(t′ ∧ (T − t′))^{−1/2} + 2(t′)^{−3/2}) dt′ ≤
42 dimLog(1 + t)t^{−1/2}` for `1 ≤ t ≤ b < T`; this is the printed factor `log^{1/2}(1 + t)` of
(9.86) (c95f §2; RULING c95-A4t). -/
theorem integral_weight_9_86_le {t b T : ℝ} (ht : 1 ≤ t) (htb : t ≤ b) (hbT : b < T) :
    ∫ t' in t..b, weight986 d T t' ≤ 42 * dimLog d (1 + t) * t ^ (-(1 / 2 : ℝ)) := by
  have ht0 : 0 < t := by linarith
  have hT : 0 < T := by linarith
  set L := dimLog d (1 + t) with hL
  have hL0 : 0 < L := dimLog_pos (by linarith)
  set q := (T / t) ^ (1 / 4 : ℝ) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by positivity) _
  set g : ℝ → ℝ := fun t' => L * (3 * t' ^ (-(3 / 2 : ℝ)) + 2 * t ^ (-(1 / 4 : ℝ)) *
    (3 * t' ^ (-(5 / 4 : ℝ))) + (2 / T * (1 + 2 * q)) * (T - t') ^ (-(1 / 2 : ℝ))) with hg
  have hpos : ∀ t' ∈ uIcc t b, 0 < t' ∧ 0 < T - t' := by
    rw [uIcc_of_le htb]; intro t' h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hc1 : ContinuousOn (fun t' : ℝ => t' ^ (-(3 / 2 : ℝ))) (uIcc t b) := fun t' h =>
    (Real.continuousAt_rpow_const _ _ (Or.inl (hpos t' h).1.ne')).continuousWithinAt
  have hc5 : ContinuousOn (fun t' : ℝ => t' ^ (-(5 / 4 : ℝ))) (uIcc t b) := fun t' h =>
    (Real.continuousAt_rpow_const _ _ (Or.inl (hpos t' h).1.ne')).continuousWithinAt
  have hc2 : ContinuousOn (fun t' : ℝ => (T - t') ^ (-(1 / 2 : ℝ))) (uIcc t b) := fun t' h =>
    ((Real.continuousAt_rpow_const _ _ (Or.inl (hpos t' h).2.ne')).comp
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  -- the pointwise bound
  have hpt : ∀ t' ∈ Icc t b, weight986 d T t' ≤ g t' := by
    intro t' h
    have ht'0 : 0 < t' := by linarith [h.1]
    have htT : t' < T := by linarith [h.2]
    have hr : 0 < T - t' := by linarith
    have hw := weight_101_le ht'0 htT
    have hdl := dimLog_le_mul (d := d) ht h.1
    have hu : (t' / t) ^ (1 / 4 : ℝ) ≤ q :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right htT.le ht0.le) (by norm_num)
    have hu0 : 0 ≤ (t' / t) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by positivity) _
    -- (t′/t)^{1/4} t′^{−3/2} = t^{−1/4} t′^{−5/4}
    have e : (t' / t) ^ (1 / 4 : ℝ) * t' ^ (-(3 / 2 : ℝ)) =
        t ^ (-(1 / 4 : ℝ)) * t' ^ (-(5 / 4 : ℝ)) := by
      rw [Real.div_rpow ht'0.le ht0.le, Real.rpow_neg ht0.le, div_eq_mul_inv, mul_comm _ (t ^ _)⁻¹,
        mul_assoc, ← Real.rpow_add ht'0]
      norm_num
    have hA : 0 ≤ t' ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg ht'0.le _
    have hB : 0 ≤ 2 / T * (T - t') ^ (-(1 / 2 : ℝ)) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hr.le _)
    have hW0 : 0 ≤ t'⁻¹ * (Real.sqrt (min (T - t') t'))⁻¹ + 2 * t' ^ (-(3 / 2 : ℝ)) :=
      add_nonneg (mul_nonneg (inv_nonneg.2 ht'0.le) (inv_nonneg.2 (Real.sqrt_nonneg _)))
        (by positivity)
    unfold weight986
    calc dimLog d (1 + t') * (t'⁻¹ * (Real.sqrt (min (T - t') t'))⁻¹ + 2 * t' ^ (-(3 / 2 : ℝ)))
        ≤ L * (1 + 2 * (t' / t) ^ (1 / 4 : ℝ)) *
            (3 * t' ^ (-(3 / 2 : ℝ)) + 2 / T * (T - t') ^ (-(1 / 2 : ℝ))) := by
          refine mul_le_mul hdl (by linarith) hW0 (by positivity)
      _ = L * (3 * t' ^ (-(3 / 2 : ℝ)) + 2 * (3 * ((t' / t) ^ (1 / 4 : ℝ) * t' ^ (-(3 / 2 : ℝ)))) +
            (2 / T * (1 + 2 * (t' / t) ^ (1 / 4 : ℝ))) * (T - t') ^ (-(1 / 2 : ℝ))) := by ring
      _ ≤ g t' := by
          rw [e, hg]
          refine mul_le_mul_of_nonneg_left ?_ hL0.le
          have : (2 / T * (1 + 2 * (t' / t) ^ (1 / 4 : ℝ))) * (T - t') ^ (-(1 / 2 : ℝ)) ≤
              (2 / T * (1 + 2 * q)) * (T - t') ^ (-(1 / 2 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hr.le _)
            refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
  have hgi : IntervalIntegrable g volume t b := by
    refine (ContinuousOn.intervalIntegrable ?_)
    exact continuousOn_const.mul (((hc1.const_smul (3 : ℝ)).add
      ((hc5.const_smul (3 : ℝ)).const_smul (2 * t ^ (-(1 / 4 : ℝ))))).add
      (hc2.const_smul (2 / T * (1 + 2 * q))))
  have hwi : IntervalIntegrable (weight986 d T) volume t b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le htb]; exact continuousOn_weight986 ht0 hbT
  have hle := integral_mono_on htb hwi hgi hpt
  -- the integral of g
  have hI : ∫ t' in t..b, g t' = L * (3 * (∫ t' in t..b, t' ^ (-(3 / 2 : ℝ))) +
      2 * t ^ (-(1 / 4 : ℝ)) * (3 * ∫ t' in t..b, t' ^ (-(5 / 4 : ℝ))) +
      (2 / T * (1 + 2 * q)) * ∫ t' in t..b, (T - t') ^ (-(1 / 2 : ℝ))) := by
    have i1 : IntervalIntegrable (fun t' : ℝ => 3 * t' ^ (-(3 / 2 : ℝ))) volume t b :=
      (hc1.intervalIntegrable).const_mul _
    have i5 : IntervalIntegrable (fun t' : ℝ => 2 * t ^ (-(1 / 4 : ℝ)) *
        (3 * t' ^ (-(5 / 4 : ℝ)))) volume t b :=
      ((hc5.intervalIntegrable).const_mul _).const_mul _
    have i2 : IntervalIntegrable (fun t' : ℝ => (2 / T * (1 + 2 * q)) *
        (T - t') ^ (-(1 / 2 : ℝ))) volume t b :=
      (hc2.intervalIntegrable).const_mul _
    rw [hg, intervalIntegral.integral_const_mul, intervalIntegral.integral_add (i1.add i5) i2,
      intervalIntegral.integral_add i1 i5]
    simp only [intervalIntegral.integral_const_mul]
  have h1 := integral_rpow_neg_three_halves_le ht0 htb
  have h5 := integral_rpow_neg_five_quarters_le ht0 htb
  have h2 := integral_sub_rpow_neg_half_le ht0 htb hbT
  -- the constants
  have ht14 : 0 ≤ t ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ht0.le _
  have hsq : t ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 4 : ℝ)) = t ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add ht0]; norm_num
  -- 2/T · 2√T = 4T^{−1/2} ≤ 4t^{−1/2};  2/T · 2q · 2√T = 8 T^{−1/4}t^{−1/4} ≤ 8t^{−1/2}
  have hTq : 2 / T * (1 + 2 * q) * (2 * Real.sqrt T) ≤ 12 * t ^ (-(1 / 2 : ℝ)) := by
    have hsT : Real.sqrt T = T ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow T
    have e1 : 2 / T * (2 * Real.sqrt T) = 4 * T ^ (-(1 / 2 : ℝ)) := by
      rw [hsT, Real.rpow_neg hT.le, div_eq_mul_inv]
      have : T ^ (1 / 2 : ℝ) * (T ^ (1 / 2 : ℝ))⁻¹ = 1 :=
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hT _).ne'
      have e2 : T⁻¹ = (T ^ (1 / 2 : ℝ))⁻¹ * (T ^ (1 / 2 : ℝ))⁻¹ := by
        rw [← mul_inv, ← Real.rpow_add hT]; norm_num
      rw [e2]
      field_simp
      ring
    have e3 : T ^ (-(1 / 2 : ℝ)) * q = T ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 4 : ℝ)) := by
      rw [hq, Real.div_rpow hT.le ht0.le, mul_div_assoc', ← Real.rpow_add hT,
        Real.rpow_neg ht0.le (1 / 4 : ℝ), div_eq_mul_inv]
      norm_num
    have hT1 : T ^ (-(1 / 2 : ℝ)) ≤ t ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by norm_num)
    have hT2 : T ^ (-(1 / 4 : ℝ)) ≤ t ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by norm_num)
    have hT20 : 0 ≤ T ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hT.le _
    calc 2 / T * (1 + 2 * q) * (2 * Real.sqrt T) = (1 + 2 * q) * (2 / T * (2 * Real.sqrt T)) := by
          ring
      _ = 4 * T ^ (-(1 / 2 : ℝ)) + 8 * (T ^ (-(1 / 2 : ℝ)) * q) := by rw [e1]; ring
      _ = 4 * T ^ (-(1 / 2 : ℝ)) + 8 * (T ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 4 : ℝ))) := by rw [e3]
      _ ≤ 4 * t ^ (-(1 / 2 : ℝ)) + 8 * (t ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 4 : ℝ))) := by
          gcongr
      _ = 12 * t ^ (-(1 / 2 : ℝ)) := by rw [hsq]; ring
  have hcoef : 0 ≤ 2 / T * (1 + 2 * q) := by positivity
  have h2' := mul_le_mul_of_nonneg_left h2 hcoef
  have h5' : 2 * t ^ (-(1 / 4 : ℝ)) * (3 * ∫ t' in t..b, t' ^ (-(5 / 4 : ℝ))) ≤
      24 * t ^ (-(1 / 2 : ℝ)) := by
    rw [← hsq]
    have := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 6 * t ^ (-(1 / 4 : ℝ)))
    nlinarith
  have hsum : 3 * (∫ t' in t..b, t' ^ (-(3 / 2 : ℝ))) +
      2 * t ^ (-(1 / 4 : ℝ)) * (3 * ∫ t' in t..b, t' ^ (-(5 / 4 : ℝ))) +
      (2 / T * (1 + 2 * q)) * ∫ t' in t..b, (T - t') ^ (-(1 / 2 : ℝ)) ≤
      42 * t ^ (-(1 / 2 : ℝ)) := by linarith
  calc ∫ t' in t..b, weight986 d T t' ≤ ∫ t' in t..b, g t' := hle
    _ = _ := hI
    _ ≤ L * (42 * t ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hsum hL0.le
    _ = 42 * L * t ^ (-(1 / 2 : ℝ)) := by ring

end Lemma919

end QSH
