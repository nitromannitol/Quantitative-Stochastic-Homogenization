import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# The finite heat-scale sum for Proposition 5.14

The dyadic time sum in Step 2e decays at a positive rate for every `α > d/2`.
Taking a smaller rate absorbs the number of terms, including the case
`α = d/2 + 1`.
-/

noncomputable section

namespace QSH.WhiteNoise

/-- The time-scale sum of Step 2e, using the rate
`min (α - d/2) 1 / 2` and an explicit dimension- and order-dependent constant. -/
theorem heatScaleSum_le (d : ℕ) (α : ℝ) (hα : (d : ℝ) / 2 < α) (n : ℕ) :
    let β : ℝ := min (α - (d : ℝ) / 2) 1
    (2 : ℝ) ^ (-(n : ℝ)) *
      (∑ k ∈ Finset.range (2 * n),
        (2 : ℝ) ^ ((1 + (d : ℝ) / 2 - α) * ((k : ℝ) + 1) / 2)) ≤
      4 / (β * Real.log 2) * (2 : ℝ) ^ (-(β / 2) * (n : ℝ)) := by
  let β := min (α - (d : ℝ) / 2) 1
  change (2 : ℝ) ^ (-(n : ℝ)) * _ ≤
    4 / (β * Real.log 2) * (2 : ℝ) ^ (-(β / 2) * (n : ℝ))
  have hβ : 0 < β := lt_min (sub_pos.mpr hα) one_pos
  have hβa : β ≤ α - (d : ℝ) / 2 := min_le_left _ _
  have hβ₁ : β ≤ 1 := min_le_right _ _
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm (k : ℕ) (hk : k ∈ Finset.range (2 * n)) :
      (2 : ℝ) ^ ((1 + (d : ℝ) / 2 - α) * ((k : ℝ) + 1) / 2) ≤
        (2 : ℝ) ^ ((1 - β) * (n : ℝ)) := by
    have hkn : k + 1 ≤ 2 * n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hkn' : (k : ℝ) + 1 ≤ 2 * n := by exact_mod_cast hkn
    have hk₀ : 0 ≤ (k : ℝ) + 1 := by positivity
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    calc (1 + (d : ℝ) / 2 - α) * ((k : ℝ) + 1) / 2
        ≤ (1 - β) * ((k : ℝ) + 1) / 2 := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) hk₀) (by norm_num)
      _ ≤ (1 - β) * (n : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hkn' (sub_nonneg.mpr hβ₁)
          linarith
  have hsum :
      (∑ k ∈ Finset.range (2 * n),
        (2 : ℝ) ^ ((1 + (d : ℝ) / 2 - α) * ((k : ℝ) + 1) / 2)) ≤
      2 * (n : ℝ) * (2 : ℝ) ^ ((1 - β) * (n : ℝ)) := by
    simpa [Nat.cast_mul, nsmul_eq_mul] using Finset.sum_le_sum hterm
  let C := 4 / (β * Real.log 2)
  have hCn : 2 * (n : ℝ) ≤ C * (2 : ℝ) ^ (β * (n : ℝ) / 2) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hscale : C * (Real.log 2 * (β * (n : ℝ) / 2)) = 2 * (n : ℝ) := by
      dsimp [C]
      field_simp [hlog.ne', hβ.ne']
      ring
    rw [← hscale]
    exact mul_le_mul_of_nonneg_left
      (le_trans (by linarith) (Real.add_one_le_exp _)) (by dsimp [C]; positivity)
  calc
    _ ≤ (2 : ℝ) ^ (-(n : ℝ)) *
        (2 * (n : ℝ) * (2 : ℝ) ^ ((1 - β) * (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 * (n : ℝ) * (2 : ℝ) ^ (-β * (n : ℝ)) := by
        rw [mul_left_comm, ← Real.rpow_add (by norm_num)]
        congr 2
        ring
    _ ≤ (C * (2 : ℝ) ^ (β * (n : ℝ) / 2)) * (2 : ℝ) ^ (-β * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hCn (by positivity)
    _ = _ := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num)]
        congr 2
        ring

end QSH.WhiteNoise
