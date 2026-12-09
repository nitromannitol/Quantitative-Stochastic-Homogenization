import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421Printed

/-!
# Lemma 4.21 by the printed route: Step 2

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4, proof of Lemma 4.21, Step 2 ((4.94)-(4.98), p. 158-159).

* `lintegral_tail_le_of_growth`: the second term on the right of (4.93) for `v_j - ℓ_{e_j}`. The
  book bounds `‖v_j - ℓ_{e_j}‖²_{L̲²(B_{tS})} ≤ C (tS)²` for `t ≥ 1` by (4.27) and then
  `∫_{T/S}^∞ t^{d+1} exp(-t²/C) ‖v_j - ℓ_{e_j}‖²_{L̲²(B_{tS})} dt ≤ C S² (T/S)^{d+3} exp(-(T/S)²/C)`.
  Here the growth hypothesis is `∫_{B_{tS}} f² ≤ A (tS)^{d+2}` (the normalized form up to `|B_1|`),
  and the bound is `M A S² exp(-τ²/(2C))` at `τ = T/S`, from
  `exp(-t²/C) ≤ exp(-τ²/(2C)) exp(-t²/(2C))` for `t ≥ τ` and the finite moment
  `M = ∫_0^∞ t^{d+3} exp(-t²/(2C)) dt`; it implies the printed bound.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The tail term of Step 2 of the proof of Lemma 4.21** (p. 159): if
`∫_{B_{tS}} f² ≤ A (tS)^{d+2}` for `t > τ`, then
`∫_τ^∞ t^{d+1} exp(-t²/C) (tS)^{-d} ∫_{B_{tS}} f² dt ≤ M A S² exp(-τ²/(2C))` with `M(d, C)`. The
inner integral is any `F(t)` with that bound. -/
theorem lintegral_tail_le_of_growth {C : ℝ} (hC : 0 < C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (S A τ : ℝ), 0 < S → 0 ≤ A → 0 ≤ τ → ∀ F : ℝ → ℝ≥0∞,
      (∀ t, τ < t → F t ≤ ENNReal.ofReal (A * (t * S) ^ (d + 2))) →
      ∫⁻ t in Ioi τ, ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / C) *
          (t * S) ^ (-(d : ℝ))) * F t ≤
        ENNReal.ofReal (M * A * S ^ 2 * Real.exp (-τ ^ 2 / (2 * C))) := by
  set b : ℝ := 1 / (2 * C) with hbdef
  have hb : 0 < b := by positivity
  have hint : IntegrableOn (fun t : ℝ => t ^ ((d : ℝ) + 3) * Real.exp (-b * t ^ 2)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_sq hb (by have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d); linarith)
  set M : ℝ := ∫ t in Ioi (0 : ℝ), t ^ ((d : ℝ) + 3) * Real.exp (-b * t ^ 2) with hMdef
  have hM : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have ht0 : 0 < t := ht
    positivity
  refine ⟨M, hM, fun S A τ hS hA hτ F hF => ?_⟩
  set K : ℝ := A * S ^ 2 * Real.exp (-τ ^ 2 / (2 * C)) with hKdef
  have hK : 0 ≤ K := by positivity
  calc ∫⁻ t in Ioi τ, ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / C) *
          (t * S) ^ (-(d : ℝ))) * F t
      ≤ ∫⁻ t in Ioi τ, ENNReal.ofReal (K * (t ^ ((d : ℝ) + 3) * Real.exp (-b * t ^ 2))) := by
        refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := lt_of_le_of_lt hτ ht
        have htS : 0 < t * S := mul_pos ht0 hS
        have hW : 0 ≤ t ^ (d + 1) * Real.exp (-t ^ 2 / C) * (t * S) ^ (-(d : ℝ)) := by positivity
        refine (mul_le_mul_of_nonneg_left (hF t ht) zero_le).trans ?_
        rw [← ENNReal.ofReal_mul hW]
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : (t * S) ^ (-(d : ℝ)) * (t * S) ^ (d + 2) = (t * S) ^ 2 := by
          rw [← Real.rpow_natCast (t * S) (d + 2), ← Real.rpow_add htS,
            show (-(d : ℝ)) + ((d + 2 : ℕ) : ℝ) = 2 by push_cast; ring, Real.rpow_two]
        have e2 : t ^ ((d : ℝ) + 3) = t ^ (d + 1) * t ^ 2 := by
          rw [show (d : ℝ) + 3 = ((d + 3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
          ring
        have e3 : Real.exp (-t ^ 2 / C) =
            Real.exp (-t ^ 2 / (2 * C)) * Real.exp (-b * t ^ 2) := by
          rw [← Real.exp_add, hbdef]
          congr 1
          field_simp
          ring
        have e4 : Real.exp (-t ^ 2 / (2 * C)) ≤ Real.exp (-τ ^ 2 / (2 * C)) := by
          refine Real.exp_le_exp.mpr ?_
          have htτ : τ < t := ht
          have h1 : τ ^ 2 ≤ t ^ 2 := by nlinarith
          have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * C)
          rw [neg_div, neg_div]
          linarith
        have hX : 0 ≤ A * S ^ 2 * (t ^ ((d : ℝ) + 3) * Real.exp (-b * t ^ 2)) := by positivity
        calc t ^ (d + 1) * Real.exp (-t ^ 2 / C) * (t * S) ^ (-(d : ℝ)) * (A * (t * S) ^ (d + 2))
            = t ^ (d + 1) * Real.exp (-t ^ 2 / C) * A *
                ((t * S) ^ (-(d : ℝ)) * (t * S) ^ (d + 2)) := by ring
          _ = A * S ^ 2 * (t ^ ((d : ℝ) + 3) * Real.exp (-b * t ^ 2)) *
                Real.exp (-t ^ 2 / (2 * C)) := by
              rw [e1, e3, e2]
              ring
          _ ≤ A * S ^ 2 * (t ^ ((d : ℝ) + 3) * Real.exp (-b * t ^ 2)) *
                Real.exp (-τ ^ 2 / (2 * C)) := mul_le_mul_of_nonneg_left e4 hX
          _ = K * (t ^ ((d : ℝ) + 3) * Real.exp (-b * t ^ 2)) := by rw [hKdef]; ring
    _ ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (K * (t ^ ((d : ℝ) + 3) * Real.exp (-b * t ^ 2))) :=
        lintegral_mono_set (Ioi_subset_Ioi hτ)
    _ = ENNReal.ofReal (K * M) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul K)
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => by
            have ht0 : 0 < t := ht
            positivity)), integral_const_mul]
    _ = _ := by rw [hKdef]; ring_nf

end QSH
