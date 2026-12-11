import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Display101

/-!
# Lemma 9.19, Step 1: the time integrals of the weights

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, AKM.txt 24035-24037: "integrating over time and
applying Lemma A.4, we obtain (9.86)". The weights of (9.101), (9.91) and (9.97) in `t′`, with
`T = t + s`, are `(t′)^{−1}(t′ ∧ (T − t′))^{−1/2}` and `(t′)^{−3/2}`; their integrals over
`(t, b)`, `b < T`, are at most `6t^{−1/2}` and `2t^{−1/2}` (c95f §3: `∫ t′^{−1}(t′ ∧ (T − t′))^{−1/2}
dt′ ≲ t^{−1/2}`, split at `T/2`). The factor `dimLog(1 + t′)` is at most `dimLog(1 + T)`
(`dimLog_mono`).
-/

open MeasureTheory Set Filter intervalIntegral

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-- `(t′)^{−1}(t′ ∧ (T − t′))^{−1/2} ≤ (t′)^{−3/2} + (2/T)(T − t′)^{−1/2}` on `(0, T)`. -/
theorem weight_101_le {T t' : ℝ} (ht' : 0 < t') (htT : t' < T) :
    t'⁻¹ * (Real.sqrt (min (T - t') t'))⁻¹ ≤
      t' ^ (-(3 / 2 : ℝ)) + 2 / T * (T - t') ^ (-(1 / 2 : ℝ)) := by
  have hr : 0 < T - t' := by linarith
  have hT : 0 < T := by linarith
  have h1 : 0 ≤ t' ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg ht'.le _
  have h2 : 0 ≤ 2 / T * (T - t') ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hr.le _)
  rcases le_or_gt t' (T - t') with h | h
  · rw [min_eq_right h]
    have e : t'⁻¹ * (Real.sqrt t')⁻¹ = t' ^ (-(3 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_neg ht'.le, ← Real.rpow_add ht']
      norm_num
    rw [e]; linarith
  · rw [min_eq_left h.le]
    have e : (Real.sqrt (T - t'))⁻¹ = (T - t') ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hr.le]
    rw [e]
    have hi : t'⁻¹ ≤ 2 / T := by
      rw [inv_le_comm₀ ht' (by positivity), inv_div]; linarith
    have := mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg hr.le (-(1 / 2 : ℝ)))
    linarith

/-- `∫_t^b (t′)^{−3/2} dt′ ≤ 2t^{−1/2}`. -/
theorem integral_rpow_neg_three_halves_le {t b : ℝ} (ht : 0 < t) (htb : t ≤ b) :
    ∫ t' in t..b, t' ^ (-(3 / 2 : ℝ)) ≤ 2 * t ^ (-(1 / 2 : ℝ)) := by
  have h0 : (0 : ℝ) ∉ uIcc t b := by
    rw [uIcc_of_le htb]; intro h; linarith [h.1]
  rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
  have hb : 0 ≤ b ^ (-(3 / 2 : ℝ) + 1) := Real.rpow_nonneg (ht.trans_le htb).le _
  have e : (-(3 / 2 : ℝ) + 1) = -(1 / 2 : ℝ) := by norm_num
  rw [e] at hb ⊢
  rw [div_le_iff_of_neg (by norm_num : (-(1 / 2 : ℝ)) < 0)]
  nlinarith [Real.rpow_nonneg ht.le (-(1 / 2 : ℝ))]

/-- `∫_t^b (T − t′)^{−1/2} dt′ ≤ 2T^{1/2}`, `0 < t ≤ b < T`. -/
theorem integral_sub_rpow_neg_half_le {t b T : ℝ} (ht : 0 < t) (htb : t ≤ b) (hbT : b < T) :
    ∫ t' in t..b, (T - t') ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt T := by
  rw [intervalIntegral.integral_comp_sub_left (fun u => u ^ (-(1 / 2 : ℝ))) T]
  have h0 : (0 : ℝ) ∉ uIcc (T - b) (T - t) := by
    rw [uIcc_of_le (by linarith)]; intro h; linarith [h.1]
  rw [integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
  have e : (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) := by norm_num
  rw [e, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have h1 : Real.sqrt (T - t) ≤ Real.sqrt T := Real.sqrt_le_sqrt (by linarith)
  have h2 : 0 ≤ Real.sqrt (T - b) := Real.sqrt_nonneg _
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

/-- **The time integral of the weight of (9.101)**: `∫_t^b (t′)^{−1}(t′ ∧ (T − t′))^{−1/2} dt′ ≤
6t^{−1/2}` for `0 < t ≤ b < T` and `t ≤ T` (c95f §3). -/
theorem integral_weight_101_le {t b T : ℝ} (ht : 0 < t) (htb : t ≤ b) (hbT : b < T) :
    ∫ t' in t..b, t'⁻¹ * (Real.sqrt (min (T - t') t'))⁻¹ ≤ 6 * t ^ (-(1 / 2 : ℝ)) := by
  have hT : 0 < T := by linarith
  have hpos : ∀ t' ∈ uIcc t b, 0 < t' ∧ 0 < T - t' := by
    rw [uIcc_of_le htb]; intro t' h; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hc1 : ContinuousOn (fun t' : ℝ => t' ^ (-(3 / 2 : ℝ))) (uIcc t b) := fun t' h =>
    (Real.continuousAt_rpow_const _ _ (Or.inl (hpos t' h).1.ne')).continuousWithinAt
  have hc2 : ContinuousOn (fun t' : ℝ => (T - t') ^ (-(1 / 2 : ℝ))) (uIcc t b) := fun t' h =>
    ((Real.continuousAt_rpow_const _ _ (Or.inl (hpos t' h).2.ne')).comp
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have hcf : ContinuousOn (fun t' : ℝ => t'⁻¹ * (Real.sqrt (min (T - t') t'))⁻¹) (uIcc t b) := by
    refine (continuousOn_id.inv₀ fun t' h => (hpos t' h).1.ne').mul ?_
    refine ((Real.continuous_sqrt.comp ((continuous_const.sub continuous_id).min
      continuous_id)).continuousOn).inv₀ fun t' h => ?_
    exact (Real.sqrt_pos.2 (lt_min (hpos t' h).2 (hpos t' h).1)).ne'
  have hle : ∫ t' in t..b, t'⁻¹ * (Real.sqrt (min (T - t') t'))⁻¹ ≤
      ∫ t' in t..b, (t' ^ (-(3 / 2 : ℝ)) + 2 / T * (T - t') ^ (-(1 / 2 : ℝ))) := by
    refine integral_mono_on htb (hcf.intervalIntegrable) ((hc1.add (hc2.const_smul (2 / T))).intervalIntegrable) ?_
    intro t' h
    have h' : t' ∈ uIcc t b := by rw [uIcc_of_le htb]; exact h
    exact weight_101_le (hpos t' h').1 (by linarith [(hpos t' h').2])
  have hc2' : IntervalIntegrable (fun t' : ℝ => 2 / T * (T - t') ^ (-(1 / 2 : ℝ))) volume t b :=
    (hc2.intervalIntegrable).const_mul _
  rw [integral_add hc1.intervalIntegrable hc2', intervalIntegral.integral_const_mul] at hle
  have h1 := integral_rpow_neg_three_halves_le ht htb
  have h2 := integral_sub_rpow_neg_half_le ht htb hbT
  have h3 : 2 / T * (2 * Real.sqrt T) ≤ 4 * t ^ (-(1 / 2 : ℝ)) := by
    have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
    have e : 2 / T * (2 * Real.sqrt T) = 4 * (Real.sqrt T)⁻¹ := by
      calc 2 / T * (2 * Real.sqrt T) = 4 * (Real.sqrt T / T) := by ring
        _ = 4 * (Real.sqrt T)⁻¹ := by
            rw [Real.sqrt_div_self', one_div]
    rw [e, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (Real.sqrt_pos.2 ht) (Real.sqrt_le_sqrt (by linarith))) (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 / T)
  linarith

/-- `dimLog d` is monotone on `[1, ∞)`. -/
theorem dimLog_mono {r r' : ℝ} (hr : 1 ≤ r) (hrr : r ≤ r') : dimLog d r ≤ dimLog d r' := by
  unfold dimLog
  split_ifs
  · exact le_rfl
  · exact Real.rpow_le_rpow (Real.log_nonneg hr) (Real.log_le_log (by linarith) hrr)
      (by norm_num)

end Lemma919

end QSH
