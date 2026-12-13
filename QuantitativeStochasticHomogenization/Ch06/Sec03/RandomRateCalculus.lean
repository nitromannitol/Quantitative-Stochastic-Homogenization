import QuantitativeStochasticHomogenization.Ch06.Sec03.Statements
import QuantitativeStochasticHomogenization.Ch04.Sec03.TrialGapCore
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevCorrector

/-!
# Sections 6.3 and 7.3: the rate calculus of the printed (random) forms

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Sections 6.3, 6.4 and 7.3. The printed forms of Lemma 6.13, Theorems 6.11, 6.15, 7.16,
Proposition 7.17 and Lemma 7.18 are derived from their deterministic forms and the stochastic
inputs by the same two computations, collected here:

* the `O_s` calculus of Appendix A on positive parts and positive combinations
  (`osBound_linear`, `osBound_one_add_posPart`), from `osBound_add_le_sum` and
  `OsBound.max_zero`: a constant is `O_s(C)` and, since `|log ε| ≥ log 2`,
  `O_s(C |log ε|^{1/2})`;
* the comparison of the rates on `(0, 1/2]`: `ε^t |log ε|^c ≤ C(t, c)` for `t > 0`, or `t = 0`
  and `c ≤ 0` (`exists_rpow_mul_abs_log_rpow_le`), hence of two monomials
  `ε^e |log ε|^b ≤ K ε^{e'} |log ε|^{b'}` (`exists_monomial_le`), with `R(ε)` and the size of
  the correctors written as such monomials (`boundaryLayerWidth_eq`, `correctorSizeFactor_eq`,
  `boundaryLayerWidth_rpow`, through `layerLogExponent d`, which is `1` if `d = 2` and `0`
  otherwise).

The coefficients of `X¹_ε`, `X²_ε` in the bound `boundaryLayerBound` of Lemma 6.13, shared by the
printed forms of Sections 6.3 and 6.4, are in the namespace `RandomRateCalculus`
(`RandomRateCalculus.layerCoeffX`, `RandomRateCalculus.boundaryLayerBound_le_ofReal`).
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## `O_s` calculus -/

section OsCalculus

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A positive combination of the positive parts of two variables. -/
theorem osBound_linear {X Y : Ω → ℝ} {s θX θY a b : ℝ} (hX : OsBound P X s θX)
    (hY : OsBound P Y s θY) (ha : 0 < a) (hb : 0 < b) :
    OsBound P (fun ω => a * max (X ω) 0 + b * max (Y ω) 0) s
      (2 * 2 ^ s⁻¹ * (a * θX + b * θY)) :=
  osBound_add_le_sum (hX.max_zero.const_mul ha) (hY.max_zero.const_mul hb)

/-- `1 + X₊ ≤ O_s(K C cs)` for `X ≤ O_s(C cs)` and `cs ≥ min(1, (log 2)^{1/2})`: the constant `1`
is `O_s(C cs)` (`osBound_of_le_const`). -/
theorem osBound_one_add_posPart [IsProbabilityMeasure P] {X : Ω → ℝ} {s C cs : ℝ}
    (hs : 0 < s) (hcs : min 1 (Real.sqrt (Real.log 2)) ≤ cs) (h : OsBound P X s (C * cs)) :
    OsBound P (fun ω => 1 + max (X ω) 0) s
      (2 * 2 ^ s⁻¹ * (1 / Real.log 2 ^ s⁻¹ / min 1 (Real.sqrt (Real.log 2)) + C) * cs) := by
  have hc := osBound_of_le_const (P := P) (X := fun _ => (1 : ℝ)) measurable_const hs one_pos
    (Filter.Eventually.of_forall fun _ => le_rfl)
  refine (osBound_add_le_sum hc h.max_zero).mono_scale ?_
  have hκ : 0 < min 1 (Real.sqrt (Real.log 2)) :=
    lt_min one_pos (Real.sqrt_pos.2 (Real.log_pos one_lt_two))
  have hl : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  have h2s : 0 < (2 : ℝ) ^ s⁻¹ := Real.rpow_pos_of_pos two_pos _
  have h1 : 1 / Real.log 2 ^ s⁻¹ ≤
      1 / Real.log 2 ^ s⁻¹ / min 1 (Real.sqrt (Real.log 2)) * cs := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
    exact mul_le_mul_of_nonneg_left hcs (by positivity)
  rw [mul_assoc (2 * 2 ^ s⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [add_mul]
  linarith

end OsCalculus

/-! ## Rates on `(0, 1/2]` -/

/-- `|log ε| ≥ log 2` on `(0, 1/2]`. -/
theorem log_two_le_abs_log {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    Real.log 2 ≤ |Real.log ε| := by
  have h1 : Real.log ε ≤ Real.log (1 / 2) := Real.log_le_log hε hε2
  rw [one_div, Real.log_inv] at h1
  rw [abs_of_neg (by linarith [Real.log_pos (one_lt_two : (1 : ℝ) < 2)])]
  linarith

/-- `|log ε| > 0` on `(0, 1/2]`. -/
theorem abs_log_pos {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) : 0 < |Real.log ε| :=
  lt_of_lt_of_le (Real.log_pos one_lt_two) (log_two_le_abs_log hε hε2)

/-- `ε^t |log ε|^c` is bounded on `(0, 1/2]` for `t > 0`, or `t = 0` and `c ≤ 0`. -/
theorem exists_rpow_mul_abs_log_rpow_le {t c : ℝ} (ht : 0 ≤ t) (htc : t = 0 → c ≤ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ε ^ t * |Real.log ε| ^ c ≤ K := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  by_cases hc : c ≤ 0
  · refine ⟨Real.log 2 ^ c, Real.rpow_pos_of_pos hl _, fun ε h0 h1 => ?_⟩
    have h1' : ε ^ t ≤ 1 := Real.rpow_le_one h0.le (by linarith) ht
    have h2' : |Real.log ε| ^ c ≤ Real.log 2 ^ c :=
      Real.rpow_le_rpow_of_nonpos hl (log_two_le_abs_log h0 h1) hc
    calc ε ^ t * |Real.log ε| ^ c ≤ 1 * Real.log 2 ^ c :=
          mul_le_mul h1' h2' (Real.rpow_nonneg (abs_nonneg _) _) zero_le_one
      _ = Real.log 2 ^ c := one_mul _
  · push Not at hc
    have ht0 : 0 < t := lt_of_le_of_ne ht fun h => absurd (htc h.symm) (not_le.2 hc)
    refine ⟨(c / t) ^ c, Real.rpow_pos_of_pos (div_pos hc ht0) _, fun ε h0 h1 => ?_⟩
    have key := Real.abs_log_mul_self_rpow_lt ε (t / c) h0 (by linarith) (div_pos ht0 hc)
    rw [one_div_div] at key
    have e1 : ε ^ t * |Real.log ε| ^ c = (ε ^ (t / c) * |Real.log ε|) ^ c := by
      rw [Real.mul_rpow (Real.rpow_nonneg h0.le _) (abs_nonneg _), ← Real.rpow_mul h0.le,
        div_mul_cancel₀ t hc.ne']
    have e2 : ε ^ (t / c) * |Real.log ε| = |Real.log ε * ε ^ (t / c)| := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos h0 _), mul_comm]
    rw [e1, e2]
    exact Real.rpow_le_rpow (abs_nonneg _) key.le hc.le

/-- Comparison of two monomials `ε^e |log ε|^b ≤ K ε^{e'} |log ε|^{b'}` on `(0, 1/2]`. -/
theorem exists_monomial_le {e b e' b' : ℝ} (he : e' ≤ e) (hb : e = e' → b ≤ b') :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ε ^ e * |Real.log ε| ^ b ≤ K * (ε ^ e' * |Real.log ε| ^ b') := by
  obtain ⟨K, hK, hle⟩ := exists_rpow_mul_abs_log_rpow_le (t := e - e') (c := b - b')
    (sub_nonneg.2 he) fun h => by have := hb (by linarith); linarith
  refine ⟨K, hK, fun ε h0 h1 => ?_⟩
  have hL := abs_log_pos h0 h1
  have e1 : ε ^ e * |Real.log ε| ^ b =
      (ε ^ (e - e') * |Real.log ε| ^ (b - b')) * (ε ^ e' * |Real.log ε| ^ b') := by
    rw [show ε ^ e = ε ^ (e - e') * ε ^ e' by rw [← Real.rpow_add h0, sub_add_cancel],
      show |Real.log ε| ^ b = |Real.log ε| ^ (b - b') * |Real.log ε| ^ b' by
        rw [← Real.rpow_add hL, sub_add_cancel]]
    ring
  rw [e1]
  exact mul_le_mul_of_nonneg_right (hle ε h0 h1)
    (mul_nonneg (Real.rpow_nonneg h0.le _) (Real.rpow_nonneg (abs_nonneg _) _))

/-- The exponent of `|log ε|` in `R(ε)` and in the size of the correctors: `1` if `d = 2`. -/
def layerLogExponent (d : ℕ) : ℝ := if d = 2 then 1 else 0

/-- `R(ε) = ε |log ε|^{λ/2}` with `λ = layerLogExponent d`. -/
theorem boundaryLayerWidth_eq {ε : ℝ} :
    boundaryLayerWidth d ε = ε * |Real.log ε| ^ (layerLogExponent d / 2) := by
  unfold boundaryLayerWidth layerLogExponent
  split_ifs
  · rw [Real.sqrt_eq_rpow]
  · simp

/-- The size of the correctors is `|log ε|^{λ/2}` with `λ = layerLogExponent d`. -/
theorem correctorSizeFactor_eq {ε : ℝ} :
    correctorSizeFactor d ε = |Real.log ε| ^ (layerLogExponent d / 2) := by
  unfold correctorSizeFactor layerLogExponent
  split_ifs
  · rw [Real.sqrt_eq_rpow]
  · simp

/-- The size of the correctors is at least `min(1, (log 2)^{1/2})` on `(0, 1/2]`. -/
theorem correctorSizeFactor_ge {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    min 1 (Real.sqrt (Real.log 2)) ≤ correctorSizeFactor d ε := by
  unfold correctorSizeFactor
  split_ifs
  · exact (min_le_right _ _).trans (Real.sqrt_le_sqrt (log_two_le_abs_log hε hε2))
  · exact min_le_left _ _

/-- The size of the correctors is nonnegative. -/
theorem correctorSizeFactor_nonneg {ε : ℝ} : 0 ≤ correctorSizeFactor d ε := by
  rw [correctorSizeFactor_eq]
  exact Real.rpow_nonneg (abs_nonneg _) _

/-- `R(ε)^x = ε^x |log ε|^{λx/2}` with `λ = layerLogExponent d`. -/
theorem boundaryLayerWidth_rpow {ε x : ℝ} (hε : 0 < ε) :
    boundaryLayerWidth d ε ^ x =
      ε ^ x * |Real.log ε| ^ (layerLogExponent d / 2 * x) := by
  rw [boundaryLayerWidth_eq, Real.mul_rpow hε.le (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _)]

/-- The integrability exponent of the two-scale bounds is positive. -/
theorem twoScaleIntegrabilityExponent_pos {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    0 < twoScaleIntegrabilityExponent d s δ := by
  unfold twoScaleIntegrabilityExponent
  split_ifs <;> linarith

/-- The integrability exponent of the two-scale bounds is at most `2 + δ`. -/
theorem twoScaleIntegrabilityExponent_le {s δ : ℝ} (hs : s < 2) (hδ : 0 < δ) :
    twoScaleIntegrabilityExponent d s δ ≤ 2 + δ := by
  unfold twoScaleIntegrabilityExponent
  split_ifs <;> linarith

/-! ## The coefficients of the boundary layer bound of Lemma 6.13 -/

namespace RandomRateCalculus

open scoped ENNReal

/-- The coefficient of `X¹_ε` in `boundaryLayerBound` (`t = 1/p`). -/
def layerCoeffX (d : ℕ) (ε t α γ : ℝ) : ℝ :=
  boundaryLayerWidth d ε ^ (1 / 2 : ℝ) * ε ^ α * boundaryLayerWidth d ε ^ (-t) +
    boundaryLayerWidth d ε ^ ((1 / 2 : ℝ) + γ - t) * (ε / boundaryLayerWidth d ε)

/-- The coefficient of `X²_ε` in `boundaryLayerBound` (`t = 1/p`). -/
def layerCoeffY (d : ℕ) (ε t γ : ℝ) : ℝ :=
  boundaryLayerWidth d ε ^ ((1 / 2 : ℝ) + γ - t)

theorem layerCoeffX_pos {ε t α γ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    0 < layerCoeffX d ε t α γ := by
  have hR := boundaryLayerWidth_pos (d := d) hε hε2
  unfold layerCoeffX
  have h1 := Real.rpow_pos_of_pos hR (1 / 2 : ℝ)
  have h2 := Real.rpow_pos_of_pos hε α
  have h3 := Real.rpow_pos_of_pos hR (-t)
  have h4 := Real.rpow_pos_of_pos hR ((1 / 2 : ℝ) + γ - t)
  have h5 := div_pos hε hR
  positivity

theorem layerCoeffY_pos {ε t γ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    0 < layerCoeffY d ε t γ :=
  Real.rpow_pos_of_pos (boundaryLayerWidth_pos hε hε2) _

/-- `boundaryLayerBound` of real layer norms is at most the combination `cX x + cY y`. -/
theorem boundaryLayerBound_le_ofReal {ε α γ : ℝ} {p : ℝ≥0∞} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) {A B : ℝ≥0∞} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : A ≤ ENNReal.ofReal x) (hB : B ≤ ENNReal.ofReal y) :
    boundaryLayerBound d ε p α γ A B ≤ ENNReal.ofReal
      (layerCoeffX d ε (1 / p.toReal) α γ * x + layerCoeffY d ε (1 / p.toReal) γ * y) := by
  have hR := boundaryLayerWidth_pos (d := d) hε hε2
  have h1 := Real.rpow_pos_of_pos hR (1 / 2 : ℝ)
  have h2 := Real.rpow_pos_of_pos hε α
  have h3 := Real.rpow_pos_of_pos hR (-(1 / p.toReal))
  have h4 := Real.rpow_pos_of_pos hR ((1 / 2 : ℝ) + γ - 1 / p.toReal)
  have h5 := div_pos hε hR
  unfold boundaryLayerBound layerCoeffX layerCoeffY
  calc _ ≤ ENNReal.ofReal (boundaryLayerWidth d ε ^ (1 / 2 : ℝ) * ε ^ α *
          boundaryLayerWidth d ε ^ (-(1 / p.toReal))) * ENNReal.ofReal x +
        ENNReal.ofReal (boundaryLayerWidth d ε ^ ((1 / 2 : ℝ) + γ - 1 / p.toReal)) *
          (ENNReal.ofReal (ε / boundaryLayerWidth d ε) * ENNReal.ofReal x +
            ENNReal.ofReal y) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) hy, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end RandomRateCalculus

end QSH
