import QuantitativeStochasticHomogenization.Ch07.Sec01.Theorem71Deterministic
import QuantitativeStochasticHomogenization.Ch07.Sec01.Theorem71Link

/-!
# Section 7.1: Theorem 7.1, the printed form

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 7, Section 7.1, Theorem 7.1 and its proof.

`theorem_7_1` proves `theorem_7_1_statement`. The scale `X` of Remark 3.13 with exponent `s d / 2`
(`lipschitzScale_exists`; `0 < s < 2` gives `0 < s d / 2 < d`) fixes the constants `CX`, `CL`. For
almost every `a`, the Lipschitz estimate holds above `X(a, ·)`, hence for `a(·/ε)` above
`ρ = ε X(a, ·/ε)` (`LipschitzEstimateAbove.rescaledCoefficientField`), and `ρ` is positive,
2-Lipschitz and at least `ε`. Then:

* (7.4) is `theorem_7_1_maximal` applied to `a(·/ε)` and `ρ`;
* (7.5) is `theorem_7_1_mollified` applied to `a(·/ε)` and `ρ`, where
  `(ρ/ε)^d = X(·/ε)^d` (`rescaledScale_div_pow`), and the factor
  `‖X(·/ε)^d‖_{L̲^m(B_{1/2})}`, `1/m = 2/q - 2/p`, is `O_{s/2}(C)` by
  `exists_osBound_normalizedLqNorm_rescaledScale`; the random variable is
  `Y_ε = C ‖X(·/ε)^d‖_{L̲^m(B_{1/2})}`.

The a.s. set of the statement does not depend on `ε`: it is the set where the Lipschitz estimate
holds above `X(a, ·)`. The factor is finite for every `a` and `ε`, since `X(a, ·)` is 2-Lipschitz,
hence bounded on `B_{1/(2ε)}` (`normalizedLqNorm_rescaledScale_ne_top`).

## Main results

* `normalizedLqNorm_rescaledScale_ne_top`;
* `theorem_7_1`: `theorem_7_1_statement`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- For a 2-Lipschitz `X` and `ε > 0`, the normalized norm `‖X(·/ε)^d‖_{L̲^m(B_{1/2})}` is finite:
`|X(x/ε)| ≤ |X(0)| + ε⁻¹` on `B_{1/2}`. -/
theorem normalizedLqNorm_rescaledScale_ne_top {X : Vec d → ℝ}
    (hX : ∀ x y, |X x - X y| ≤ 2 * euclideanNorm (x - y)) {ε : ℝ} (hε : 0 < ε) {m : ℝ}
    (hm : 0 < m) :
    normalizedLqNorm (ball (0 : Vec d) (1 / 2)) m
      (fun x => ENNReal.ofReal (X (ε⁻¹ • x) ^ d)) ≠ ∞ := by
  have hK : ∀ x ∈ ball (0 : Vec d) (1 / 2), X (ε⁻¹ • x) ^ d ≤ (|X 0| + ε⁻¹) ^ d := by
    intro x hx
    have hx' : euclideanNorm x < 1 / 2 := by
      have h : euclideanNorm (x - 0) < 1 / 2 := hx
      rwa [sub_zero] at h
    have h1 := hX (ε⁻¹ • x) 0
    rw [sub_zero, euclideanNorm_smul_of_zero_le ε⁻¹ (inv_nonneg.2 hε.le)] at h1
    have hεi : 0 < ε⁻¹ := inv_pos.2 hε
    have h2 : 2 * (ε⁻¹ * euclideanNorm x) ≤ ε⁻¹ := by nlinarith
    have h3 : |X (ε⁻¹ • x)| ≤ |X 0| + ε⁻¹ := by
      rcases abs_le.1 h1 with ⟨h4, h5⟩
      refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [le_abs_self (X 0), neg_abs_le (X 0)]
    calc X (ε⁻¹ • x) ^ d ≤ |X (ε⁻¹ • x) ^ d| := le_abs_self _
      _ = |X (ε⁻¹ • x)| ^ d := abs_pow _ _
      _ ≤ (|X 0| + ε⁻¹) ^ d := pow_le_pow_left₀ (abs_nonneg _) h3 d
  have hle : ∫⁻ x in ball (0 : Vec d) (1 / 2), ENNReal.ofReal (X (ε⁻¹ • x) ^ d) ^ m ≤
      ∫⁻ _ in ball (0 : Vec d) (1 / 2), ENNReal.ofReal ((|X 0| + ε⁻¹) ^ d) ^ m :=
    setLIntegral_mono measurable_const fun x hx =>
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hK x hx)) hm.le
  rw [setLIntegral_const] at hle
  unfold normalizedLqNorm
  refine ENNReal.rpow_ne_top_of_nonneg (by positivity)
    (ENNReal.mul_ne_top ?_ (ne_top_of_le_ne_top ?_ hle))
  · exact ENNReal.inv_ne_top.2 (volume_ball_ne_zero' 0 (by norm_num))
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hm.le ENNReal.ofReal_ne_top)
      (volume_ball_ne_top' 0 _)

/-- Departure from the printed proof (erratum E-f): p. 276 prints `p ∈ [2, ∞)`; (7.4) at `p = 2` does not hold
with a constant independent of `ε` (CORRESPONDENCE.md, Section 7.1), and Lemma 7.6 needs `p > 2`.
Here `p ∈ (2, ∞)`.

Departure from the printed proof (erratum E-g): (7.5) (pp. 276, 287) is printed with `C` on
`‖∇u^ε‖²_{L̲²(B_1)}` and `Y_{ε,s} = O_s(C)` on the second term. The Hölder display puts the factor
`‖X(·/ε)^d‖_{L̲^m(B_{1/2})}` on both terms, and `X ≤ O_{sd/2}(C)` gives `X^d ≤ O_{s/2}(C)` (Lemma A.4
keeps the exponent), not `O_s(C)`. Here `Y_ε ≤ O_{s/2}(C)` multiplies both terms.

**Theorem 7.1** (7.4)-(7.5), the printed form (`theorem_7_1_statement`): the deterministic
forms `theorem_7_1_maximal`, `theorem_7_1_mollified` applied to `a(·/ε)` with the scale
`ε X(·/ε)`, and `Y_ε = C ‖X(·/ε)^d‖_{L̲^m(B_{1/2})} ≤ O_{s/2}(C')`. -/
theorem theorem_7_1 : theorem_7_1_statement := by
  intro d Λ s hd hΛ hs hs2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hsd0 : 0 < s * d / 2 := by positivity
  have hsdd : s * d / 2 < d := by nlinarith
  obtain ⟨CX, CL, hCX, hCL, hX⟩ := lipschitzScale_exists d Λ (s * d / 2) hd hΛ hsd0 hsdd
  refine ⟨CX, CL, hCX, hCL, hX, fun p hp => ⟨?_, fun q hq hqp => ?_⟩⟩
  · obtain ⟨C, hC, hmax⟩ := theorem_7_1_maximal d Λ CL p (by omega) hΛ.le hCL hp
    refine ⟨C, hC, fun P _ X hXs => ?_⟩
    filter_upwards [hXs.2.2.2.2] with a ha ε hε _ u g F hsol
    exact hmax (rescaledCoefficientField a hε.ne') (fun x => ε * X a (ε⁻¹ • x))
      (rescaledScale_pos (fun x => zero_lt_one.trans_le (hXs.2.2.1 a x)) hε)
      (abs_rescaledScale_sub_le (hXs.2.2.2.1 a) hε)
      (ha.rescaledCoefficientField hε) u g F hsol
  · obtain ⟨C₁, hC₁, hmol⟩ := theorem_7_1_mollified d Λ CL p q (by omega) hΛ.le hCL hq hqp
    have hm : 0 < p * q / (2 * (p - q)) := by
      have : 0 < p - q := by linarith
      have : 0 < q := by linarith
      positivity
    obtain ⟨C₂, hC₂, hY⟩ :=
      exists_osBound_normalizedLqNorm_rescaledScale d s (p * q / (2 * (p - q))) CX hs hm
    refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun P hP X hXs => ?_⟩
    have : IsProbabilityMeasure P := hP.1
    refine ⟨fun ε a => C₁ * (normalizedLqNorm (ball (0 : Vec d) (1 / 2)) (p * q / (2 * (p - q)))
        (fun x => ENNReal.ofReal (X a (ε⁻¹ • x) ^ d))).toReal, fun ε hε _ => ?_, ?_⟩
    · exact (hY Λ CL P X hXs ε hε).2.2.const_mul hC₁
    · filter_upwards [hXs.2.2.2.2] with a ha ε hε hε2 u g F hsol
      have h := hmol (rescaledCoefficientField a hε.ne') (fun x => ε * X a (ε⁻¹ • x))
        (rescaledScale_pos (fun x => zero_lt_one.trans_le (hXs.2.2.1 a x)) hε)
        (abs_rescaledScale_sub_le (hXs.2.2.2.1 a) hε)
        (ha.rescaledCoefficientField hε) ε hε hε2 (le_rescaledScale (hXs.2.2.1 a) hε) u g F hsol
      beta_reduce at h ⊢
      rw [rescaledScale_div_pow (X a) hε] at h
      rwa [ENNReal.ofReal_mul hC₁.le, ENNReal.ofReal_toReal
        (normalizedLqNorm_rescaledScale_ne_top (hXs.2.2.2.1 a) hε hm)]

end QSH
