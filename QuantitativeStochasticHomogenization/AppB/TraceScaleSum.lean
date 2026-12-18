import QuantitativeStochasticHomogenization.AppB.TraceKernelSum

/-!
# Summing the scales into the kernel

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.15 (Sobolev trace theorem, (B.10) with the Besov norm). No printed proof
(p. 470: a special case of [82, Chap. VII, Theorem 1], see also [94]; neither source
available); the proof formalized here is a standard argument, reconstructed, not compared with the
sources (no deviation row).

* `ofReal_mul_inv_two_pow_rpow`: `(c 2^{-k})^e = c^e (2^{-e})^k`, the form of every scale factor;
* `tsum_rpow_mul_lintegral_indicator_le`: for `G ≥ 0` measurable, vanishing on the diagonal,
  `∑_j 2^{jr} ∫_U ∫_U 1_{|z − w| ≤ c 2^{-j}} G(z, w) ≤ (1 − 2^{-r})⁻¹ ∫_U ∫_U G(z, w) (c/|z − w|)^r`
  (sup distance), from the geometric kernel sum.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `(c 2^{-k})^e = c^e (2^{-e})^k` for `c > 0`. -/
theorem ofReal_mul_inv_two_pow_rpow {c : ℝ} (hc : 0 < c) (e : ℝ) (k : ℕ) :
    ENNReal.ofReal (c * (2⁻¹ : ℝ) ^ k) ^ e = ENNReal.ofReal c ^ e * ((2 : ℝ≥0∞) ^ (-e)) ^ k := by
  have h2 : ENNReal.ofReal ((2⁻¹ : ℝ) ^ k) = (2⁻¹ : ℝ≥0∞) ^ k := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat]
  have h3 : ((2⁻¹ : ℝ≥0∞) ^ k) ^ e = ((2 : ℝ≥0∞) ^ (-e)) ^ k := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm, ENNReal.rpow_mul,
      ENNReal.rpow_natCast, ENNReal.inv_rpow, ENNReal.rpow_neg]
  rw [ENNReal.ofReal_mul hc.le, h2, ENNReal.mul_rpow_of_ne_zero (ENNReal.ofReal_pos.2 hc).ne'
    (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)), h3]

/-- **Summing the scales.** For a measurable `G ≥ 0` vanishing on the diagonal, `r > 0`, `c > 0`:
`∑_j 2^{jr} ∫_U ∫_U 1_{|z − w| ≤ c 2^{-j}} G(z, w) ≤ (1 − 2^{-r})⁻¹ ∫_U ∫_U G(z, w) (c/|z − w|)^r`
(sup distance). -/
theorem tsum_rpow_mul_lintegral_indicator_le {U : Set (Vec d)} {G : Vec d × Vec d → ℝ≥0∞}
    (hG : Measurable G) (hdiag : ∀ z, G (z, z) = 0) {r : ℝ} (hr : 0 < r) {c : ℝ} (hc : 0 < c) :
    ∑' j : ℕ, ((2 : ℝ≥0∞) ^ r) ^ j * ∫⁻ z in U, ∫⁻ w in U,
        {p : Vec d × Vec d | dist p.1 p.2 ≤ c * (2⁻¹ : ℝ) ^ j}.indicator G (z, w) ≤
      (1 - ((2 : ℝ≥0∞) ^ r)⁻¹)⁻¹ *
        ∫⁻ z in U, ∫⁻ w in U, G (z, w) * ENNReal.ofReal (c / dist z w) ^ r := by
  set x : ℝ≥0∞ := (2 : ℝ≥0∞) ^ r with hx
  have hxt : x ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hr.le (by norm_num)
  set H : ℕ → Vec d × Vec d → ℝ≥0∞ := fun j p =>
    x ^ j * {p : Vec d × Vec d | dist p.1 p.2 ≤ c * (2⁻¹ : ℝ) ^ j}.indicator G p with hH
  have hHm : ∀ j, Measurable (H j) := fun j => (hG.indicator
    (isClosed_le continuous_dist continuous_const).measurableSet).const_mul _
  have hK : Measurable fun p : Vec d × Vec d => G p * ENNReal.ofReal (c / dist p.1 p.2) ^ r :=
    hG.mul ((ENNReal.measurable_ofReal.comp (measurable_const.div
      continuous_dist.measurable)).pow_const _)
  calc ∑' j : ℕ, x ^ j * ∫⁻ z in U, ∫⁻ w in U,
        {p : Vec d × Vec d | dist p.1 p.2 ≤ c * (2⁻¹ : ℝ) ^ j}.indicator G (z, w)
      = ∑' j : ℕ, ∫⁻ z in U, ∫⁻ w in U, H j (z, w) := by
        refine tsum_congr fun j => ?_
        rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hxt)]
        refine lintegral_congr fun z => ?_
        rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hxt)]
    _ = ∫⁻ z in U, ∫⁻ w in U, ∑' j, H j (z, w) := by
        rw [← lintegral_tsum fun j => ((hHm j).lintegral_prod_right').aemeasurable]
        refine lintegral_congr fun z => ?_
        rw [lintegral_tsum (f := fun j w => H j (z, w))
          fun j => ((hHm j).comp measurable_prodMk_left).aemeasurable]
    _ ≤ ∫⁻ z in U, ∫⁻ w in U, (1 - x⁻¹)⁻¹ *
          (G (z, w) * ENNReal.ofReal (c / dist z w) ^ r) := by
        refine lintegral_mono fun z => lintegral_mono fun w => ?_
        by_cases hzw : z = w
        · subst hzw
          have h0 : ∀ j, H j (z, z) = 0 := fun j => by
            rw [hH]
            dsimp only
            rw [le_antisymm ((indicator_le_self _ _ _).trans (hdiag z).le) bot_le, mul_zero]
          rw [tsum_congr h0, tsum_zero]
          exact bot_le
        have hδ : 0 < dist z w := dist_pos.2 hzw
        have e : ∀ j, H j (z, w) = G (z, w) *
            {j : ℕ | dist z w ≤ c * (2⁻¹ : ℝ) ^ j}.indicator (fun j => x ^ j) j := fun j => by
          by_cases h : dist z w ≤ c * (2⁻¹ : ℝ) ^ j
          · rw [hH]
            dsimp only
            rw [indicator_of_mem (show (z, w) ∈ {p : Vec d × Vec d |
              dist p.1 p.2 ≤ c * (2⁻¹ : ℝ) ^ j} from h), indicator_of_mem
              (show j ∈ {j : ℕ | dist z w ≤ c * (2⁻¹ : ℝ) ^ j} from h), mul_comm]
          · rw [hH]
            dsimp only
            rw [indicator_of_notMem (show (z, w) ∉ {p : Vec d × Vec d |
              dist p.1 p.2 ≤ c * (2⁻¹ : ℝ) ^ j} from h), indicator_of_notMem
              (show j ∉ {j : ℕ | dist z w ≤ c * (2⁻¹ : ℝ) ^ j} from h), mul_zero, mul_zero]
        rw [tsum_congr e, ENNReal.tsum_mul_left, mul_left_comm]
        gcongr
        exact tsum_indicator_rpow_two_pow_le hr hc hδ
    _ = (1 - x⁻¹)⁻¹ * ∫⁻ z in U, ∫⁻ w in U, G (z, w) * ENNReal.ofReal (c / dist z w) ^ r := by
        rw [← lintegral_const_mul _ (hK.lintegral_prod_right')]
        refine lintegral_congr fun z => ?_
        rw [← lintegral_const_mul (f := fun w => G (z, w) * ENNReal.ofReal (c / dist z w) ^ r) _
          (hK.comp measurable_prodMk_left)]

end QSH
