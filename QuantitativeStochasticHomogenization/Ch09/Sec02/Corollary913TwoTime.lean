import QuantitativeStochasticHomogenization.Ch09.Sec02.Corollary913Of

/-!
# Corollary 9.13 for `d = 2`: the time integral with the factor `log^{1/2}(1 + t)`

Armstrong–Kuusi–Mourrat, Corollary 9.13, AKM.txt 22937–22948, the case `d = 2`. Integrating the
bound (9.51) of Theorem 9.12 for `d = 2` in time needs, for `r = |x − y| ⩾ 1`,

`∫_0^∞ log^{1/2}(1 + t) t^{-3/2} exp(−α r²/(4t)) dt ⩽ C r^{-1} log^{1/2}(2 + r)`.

It follows from the pointwise bound `log^{1/2}(1 + t) ⩽ log^{1/2}(1 + r²) + 2 (t/r²)^{1/4}` (for
`t > r²`, `log(1 + t) ⩽ log(1 + r²) + log(t/r²)` and `log u ⩽ 2u^{1/2}`; the square root is
subadditive) and two uses of `gaussTime_integral` (`m = 3/2` and `m = 5/4`).
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

namespace Corollary913

/-- `log^{1/2}(1 + t) ⩽ log^{1/2}(1 + r²) + 2 (t/r²)^{1/4}` for `r > 0` and `t ⩾ 0`. -/
theorem log_rpow_half_le {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    Real.log (1 + t) ^ (1 / 2 : ℝ) ≤
      Real.log (1 + r ^ 2) ^ (1 / 2 : ℝ) + 2 * (t / r ^ 2) ^ (1 / 4 : ℝ) := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hL0 : 0 ≤ Real.log (1 + r ^ 2) := Real.log_nonneg (by linarith)
  have hl0 : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  have hu0 : 0 ≤ t / r ^ 2 := div_nonneg ht hr2.le
  have h4 : 0 ≤ 2 * (t / r ^ 2) ^ (1 / 4 : ℝ) := by positivity
  rcases le_or_gt t (r ^ 2) with h | h
  · have : Real.log (1 + t) ≤ Real.log (1 + r ^ 2) := Real.log_le_log (by linarith) (by linarith)
    have := Real.rpow_le_rpow hl0 this (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  · set u := t / r ^ 2 with hu
    have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hr2]; linarith
    have hlog : Real.log (1 + t) ≤ Real.log (1 + r ^ 2) + 2 * u ^ (1 / 2 : ℝ) := by
      have h1 : 1 + t ≤ (1 + r ^ 2) * u := by
        rw [hu, mul_div_assoc', le_div_iff₀ hr2]
        nlinarith
      have h2 : Real.log (1 + t) ≤ Real.log (1 + r ^ 2) + Real.log u := by
        rw [← Real.log_mul (by positivity) (by linarith)]
        exact Real.log_le_log (by linarith) h1
      have h3 := Real.log_le_rpow_div hu0 (by norm_num : (0 : ℝ) < 1 / 2)
      have h3' : u ^ (1 / 2 : ℝ) / (1 / 2) = 2 * u ^ (1 / 2 : ℝ) := by ring
      linarith
    have hb0 : 0 ≤ 2 * u ^ (1 / 2 : ℝ) := by positivity
    calc Real.log (1 + t) ^ (1 / 2 : ℝ)
        ≤ (Real.log (1 + r ^ 2) + 2 * u ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hl0 hlog (by norm_num)
      _ ≤ Real.log (1 + r ^ 2) ^ (1 / 2 : ℝ) + (2 * u ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_add_le_add_rpow hL0 hb0 (by norm_num) (by norm_num)
      _ ≤ Real.log (1 + r ^ 2) ^ (1 / 2 : ℝ) + 2 * u ^ (1 / 4 : ℝ) := by
          have e : (2 * u ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) =
              (2 : ℝ) ^ (1 / 2 : ℝ) * u ^ (1 / 4 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hu0]
            norm_num
          have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
            calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          rw [e]
          have := Real.rpow_nonneg hu0 (1 / 4 : ℝ)
          nlinarith

/-- `1 ⩽ log^{1/2}(2 + r)` for `r ⩾ 1` (`log 3 ⩾ 1`). -/
theorem one_le_log_two_add_rpow {r : ℝ} (hr : 1 ≤ r) : 1 ≤ Real.log (2 + r) ^ (1 / 2 : ℝ) := by
  have h : 1 ≤ Real.log (2 + r) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  exact Real.one_le_rpow h (by norm_num)

/-- `log^{1/2}(1 + r²) ⩽ 2 log^{1/2}(2 + r)` for `r ⩾ 0`. -/
theorem log_one_add_sq_rpow_le {r : ℝ} (hr : 0 ≤ r) :
    Real.log (1 + r ^ 2) ^ (1 / 2 : ℝ) ≤ 2 * Real.log (2 + r) ^ (1 / 2 : ℝ) := by
  have hl : 0 ≤ Real.log (2 + r) := Real.log_nonneg (by linarith)
  have h1 : Real.log (1 + r ^ 2) ≤ 4 * Real.log (2 + r) := by
    have : Real.log (1 + r ^ 2) ≤ Real.log ((2 + r) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  calc Real.log (1 + r ^ 2) ^ (1 / 2 : ℝ) ≤ (4 * Real.log (2 + r)) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (Real.log_nonneg (by nlinarith)) h1 (by norm_num)
    _ = 2 * Real.log (2 + r) ^ (1 / 2 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hl, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num)]
        norm_num

/-- The constant of `logGaussTime_integral`. -/
def logGaussTimeConst (α : ℝ) : ℝ :=
  2 * gaussTimeConst (3 / 2) α 2 + 2 * gaussTimeConst (5 / 4) α 2

/-- The constant of `logGaussTime_integral` is positive. -/
theorem logGaussTimeConst_pos {α : ℝ} (hα : 0 < α) : 0 < logGaussTimeConst α := by
  have h1 := gaussTimeConst_pos (m := 3 / 2) (n := 2) (by norm_num) (by norm_num) hα
  have h2 := gaussTimeConst_pos (m := 5 / 4) (n := 2) (by norm_num) (by norm_num) hα
  unfold logGaussTimeConst
  linarith

/-- **`∫_0^∞ log^{1/2}(1 + t) t^{-3/2} e^{−α r²/(4t)} dt ⩽ C(α) r^{-1} log^{1/2}(2 + r)`**
for `r ⩾ 1`. -/
theorem logGaussTime_integral {α r : ℝ} (hα : 0 < α) (hr : 1 ≤ r) :
    IntegrableOn (fun t => Real.log (1 + t) ^ (1 / 2 : ℝ) * gaussTime (3 / 2) α r t) (Ioi 0) ∧
      ∫ t in Ioi 0, Real.log (1 + t) ^ (1 / 2 : ℝ) * gaussTime (3 / 2) α r t ≤
        logGaussTimeConst α * r ^ (-1 : ℝ) * Real.log (2 + r) ^ (1 / 2 : ℝ) := by
  have hr0 : 0 < r := by linarith
  set L := Real.log (1 + r ^ 2) ^ (1 / 2 : ℝ) with hL
  set c := 2 * r ^ (-(1 / 2 : ℝ)) with hc
  have hL0 : 0 ≤ L := Real.rpow_nonneg (Real.log_nonneg (by nlinarith)) _
  have hc0 : 0 ≤ c := by positivity
  obtain ⟨hi1, hb1⟩ := gaussTime_integral (m := 3 / 2) (α := α) (r := r) 2 (by norm_num)
    (by norm_num) hα hr0
  obtain ⟨hi2, hb2⟩ := gaussTime_integral (m := 5 / 4) (α := α) (r := r) 2 (by norm_num)
    (by norm_num) hα hr0
  set g := fun t => L * gaussTime (3 / 2) α r t + c * gaussTime (5 / 4) α r t with hg
  have hgi : IntegrableOn g (Ioi 0) := (hi1.const_mul L).add (hi2.const_mul c)
  have hpt : ∀ t, 0 < t → Real.log (1 + t) ^ (1 / 2 : ℝ) * gaussTime (3 / 2) α r t ≤ g t := by
    intro t ht
    have hp := log_rpow_half_le hr0 ht.le
    have hG := gaussTime_nonneg (3 / 2) α r ht.le
    have e : 2 * (t / r ^ 2) ^ (1 / 4 : ℝ) * gaussTime (3 / 2) α r t =
        c * gaussTime (5 / 4) α r t := by
      rw [hc, Real.div_rpow ht.le (by positivity), sq_rpow hr0]
      unfold gaussTime
      rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, Real.rpow_neg hr0.le]
      have e2 : t ^ (1 / 4 : ℝ) * t ^ (-(3 / 2 : ℝ)) = t ^ (-(5 / 4 : ℝ)) := by
        rw [← Real.rpow_add ht]; norm_num
      rw [← e2]
      field_simp
    calc Real.log (1 + t) ^ (1 / 2 : ℝ) * gaussTime (3 / 2) α r t
        ≤ (L + 2 * (t / r ^ 2) ^ (1 / 4 : ℝ)) * gaussTime (3 / 2) α r t :=
          mul_le_mul_of_nonneg_right hp hG
      _ = g t := by rw [add_mul, e]
  have hmeas : Measurable fun t : ℝ => Real.log (1 + t) ^ (1 / 2 : ℝ) * gaussTime (3 / 2) α r t :=
    by unfold gaussTime; fun_prop
  have hfi : IntegrableOn (fun t => Real.log (1 + t) ^ (1 / 2 : ℝ) * gaussTime (3 / 2) α r t)
      (Ioi 0) := by
    refine Integrable.mono' hgi hmeas.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
    have h0 : 0 ≤ Real.log (1 + t) ^ (1 / 2 : ℝ) * gaussTime (3 / 2) α r t :=
      mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith [mem_Ioi.mp ht])) _)
        (gaussTime_nonneg _ _ _ (mem_Ioi.mp ht).le)
    rw [Real.norm_of_nonneg h0]
    exact hpt t ht
  refine ⟨hfi, ?_⟩
  have hmono := setIntegral_mono_on hfi hgi measurableSet_Ioi hpt
  have hgv : ∫ t in Ioi 0, g t ≤ L * (gaussTimeConst (3 / 2) α 2 * r ^ (2 - 2 * (3 / 2 : ℝ))) +
      c * (gaussTimeConst (5 / 4) α 2 * r ^ (2 - 2 * (5 / 4 : ℝ))) := by
    rw [hg, integral_add (hi1.const_mul L) (hi2.const_mul c), integral_const_mul,
      integral_const_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hb1 hL0) (mul_le_mul_of_nonneg_left hb2 hc0)
  have hK1 := gaussTimeConst_pos (m := 3 / 2) (n := 2) (by norm_num) (by norm_num) hα
  have hK2 := gaussTimeConst_pos (m := 5 / 4) (n := 2) (by norm_num) (by norm_num) hα
  have hrr : r ^ (-(1 / 2 : ℝ)) * r ^ (2 - 2 * (5 / 4 : ℝ)) = r ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hr0]; norm_num
  have hLb := log_one_add_sq_rpow_le hr0.le
  have hl1 := one_le_log_two_add_rpow hr
  have hrp : 0 < r ^ (-1 : ℝ) := Real.rpow_pos_of_pos hr0 _
  have e3 : (2 : ℝ) - 2 * (3 / 2) = -1 := by norm_num
  rw [e3] at hgv
  calc _ ≤ _ := hmono
    _ ≤ _ := hgv
    _ = gaussTimeConst (3 / 2) α 2 * L * r ^ (-1 : ℝ) +
        2 * gaussTimeConst (5 / 4) α 2 * (r ^ (-(1 / 2 : ℝ)) * r ^ (2 - 2 * (5 / 4 : ℝ))) := by
        rw [hc]; ring
    _ = gaussTimeConst (3 / 2) α 2 * L * r ^ (-1 : ℝ) +
        2 * gaussTimeConst (5 / 4) α 2 * r ^ (-1 : ℝ) := by rw [hrr]
    _ ≤ gaussTimeConst (3 / 2) α 2 * (2 * Real.log (2 + r) ^ (1 / 2 : ℝ)) * r ^ (-1 : ℝ) +
        2 * gaussTimeConst (5 / 4) α 2 * r ^ (-1 : ℝ) * Real.log (2 + r) ^ (1 / 2 : ℝ) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLb hK1.le) hrp.le
        · exact le_mul_of_one_le_right (by positivity) hl1
    _ = logGaussTimeConst α * r ^ (-1 : ℝ) * Real.log (2 + r) ^ (1 / 2 : ℝ) := by
        unfold logGaussTimeConst; ring

/-- `t ↦ log^{1/2}(1 + t) t^{-3/2}` is integrable on `(1, ∞)`. -/
theorem integrableOn_log_rpow_Ioi_one :
    IntegrableOn (fun t : ℝ => Real.log (1 + t) ^ (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) (Ioi 1) := by
  have hi1 : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have hi2 : IntegrableOn (fun t : ℝ => t ^ (-(5 / 4 : ℝ))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have hmeas : Measurable fun t : ℝ => Real.log (1 + t) ^ (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) := by
    fun_prop
  refine Integrable.mono' ((hi1.const_mul (Real.log 2 ^ (1 / 2 : ℝ))).add (hi2.const_mul 2))
    hmeas.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_))
  have ht : 0 < t := zero_lt_one.trans ht
  have hp := log_rpow_half_le (r := 1) one_pos ht.le
  norm_num at hp
  have h0 : 0 ≤ Real.log (1 + t) ^ (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (Real.rpow_nonneg ht.le _)
  rw [Real.norm_of_nonneg h0]
  have e : t ^ (1 / 4 : ℝ) * t ^ (-(3 / 2 : ℝ)) = t ^ (-(5 / 4 : ℝ)) := by
    rw [← Real.rpow_add ht]; norm_num
  have hP := Real.rpow_nonneg ht.le (-(3 / 2 : ℝ))
  calc Real.log (1 + t) ^ (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))
      ≤ (Real.log 2 ^ (1 / 2 : ℝ) + 2 * t ^ (1 / 4 : ℝ)) * t ^ (-(3 / 2 : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ hP
        norm_num
        linarith
    _ = Real.log 2 ^ (1 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ)) + 2 * t ^ (-(5 / 4 : ℝ)) := by
        rw [← e]; ring

end Corollary913

end QSH
