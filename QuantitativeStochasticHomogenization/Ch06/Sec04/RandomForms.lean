import QuantitativeStochasticHomogenization.Ch06.Sec04.Proposition618
import QuantitativeStochasticHomogenization.Ch06.Sec02.Bridge
import QuantitativeStochasticHomogenization.Ch06.Sec03.RandomRateCalculus
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevCorrector
import QuantitativeStochasticHomogenization.Ch04.Sec03.TrialGapCore

/-!
# Section 6.4: the printed form of Proposition 6.18 from the stochastic input

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.4, the bound (6.63) on the random variable `Y_{r,ε}` of Proposition 6.18.

For `d ≥ 2` and `Λ ≥ 1`, the printed (random) form at `(d, Λ)` follows from the deterministic form
`proposition_6_18` and the stochastic input of Section 6.4 at `(d, Λ)`
(`section64StochasticInputAt`): `proposition618RandomAt_of_section64StochasticInputAt`, and the
`∀ d` statement follows (`proposition_6_18_random_of_stochastic_input`). `Y_{r,ε}` is `C` times
the majorant of `dirichletLayerY` in which every layer norm is replaced by the bound of the input,
with the layer norms of width `2r` and `X_ε` of Theorem 6.11: "The estimates (3.87), (4.5), (4.6)
and (6.37) imply that `Y_{r,ε}` satisfies (6.63)" (AKM 16894-16895). (6.37) is the rate of `X_ε`,
from (6.25) and (6.44), and `R(ε)^{-(α ∧ 1/2)}` times it is `O(dirichletLayerRate)`.

The namespace `QSH.Sec64Random` holds the calculus shared with `RandomFormsConvex.lean`
(Proposition 6.19 and Theorem 6.17), on top of the shared rate calculus of
`Ch06/Sec03/RandomRateCalculus.lean` (`exists_monomial_le`, `boundaryLayerWidth_rpow`,
`correctorSizeFactor_eq`, ...) and the `O_s` calculus of Appendix A (`OsBound.const_mul`,
`OsBound.mono_exponent`, `OsBound.max_zero`, `osBound_of_le_const`, and `osBound_add_le_sum` for
sums at every exponent): the exponent `γ` of Lemma 6.14 (`layerGamma`), the rates in the notation
`logMonomial ε e b = ε^e |log ε|^b`, and the majorant of `dirichletLayerY` with its `O_s` bound.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

/-! ## The forms at fixed `(d, Λ)` -/

/-- The body of `section_6_4_stochastic_input_statement` at `(d, Λ)`. -/
def section64StochasticInputAt (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
  ∀ s : ℝ, 0 < s → s < 2 →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ≥0∞ → ℝ, (∀ p : ℝ≥0∞, 0 < C p) ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X Y : ℝ≥0∞ → ℝ → ℝ → CoefficientField d Λ → ℝ,
    (∀ p : ℝ≥0∞, 2 < p → ∀ ε ρ : ℝ, 0 < ε → ε ≤ 1 / 2 → boundaryLayerWidth d ε ≤ ρ →
      OsBound P (X p ε ρ) (twoScaleIntegrabilityExponent d s δ)
          (C p * correctorSizeFactor d ε) ∧
        OsBound P (Y p ε ρ) (2 + δ) (C p)) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ p : ℝ≥0∞, 2 < p →
      ∀ ε ρ : ℝ, 0 < ε → ε ≤ 1 / 2 → boundaryLayerWidth d ε ≤ ρ →
      twoScaleXOn U ε p D.φ D.S ≤ ENNReal.ofReal (X p ε ρ a) ∧
      boundaryLayerCorrectorX U ε p D.φ ≤ ENNReal.ofReal (X p ε ρ a) ∧
      layerCorrectorX U ρ ε p D.φ ≤ ENNReal.ofReal (X p ε ρ a) ∧
      boundaryLayerCorrectorGradX U ε p D.Dφ ≤ ENNReal.ofReal (Y p ε ρ a) ∧
      layerCorrectorGradX U ρ ε p D.Dφ ≤ ENNReal.ofReal (Y p ε ρ a)

/-- The body of `proposition_6_18_random_statement` at `(d, Λ)`. -/
def proposition618RandomAt (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
  ∀ (s α : ℝ) (p : ℝ≥0∞), 0 < s → s < 2 → 0 < α → α ≤ 1 → 2 < p →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ Y : ℝ → ℝ → CoefficientField d Λ → ℝ,
    (∀ ε r : ℝ, 0 < ε → ε ≤ 1 / 2 → boundaryLayerWidth d ε ≤ r → r ≤ 1 →
      OsBound P (Y r ε) (twoScaleIntegrabilityExponent d s δ) (C * dirichletLayerRate d α ε)) ∧
    ∀ᵐ a ∂P, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ r : ℝ, boundaryLayerWidth d ε ≤ r → r ≤ 1 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ p u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
    ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d),
    H01 U (fun x => uε x - u x) (fun x => gε x - Du x) →
    HasWeakDivergence U
      (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - (homogenizedMatrix P).mulVec (Du x)) (fun _ => 0) →
      eLpNorm (fun x => euclideanNorm (gε x)) 2 (volume.restrict (U \ innerParallelSet U r)) ≤
        ENNReal.ofReal (r ^ min α (1 / 2) * Y r ε a) * sobolevOnePlusNorm α p u Du D2u

theorem section_6_4_stochastic_input_statement_iff_forall :
    section_6_4_stochastic_input_statement ↔
      ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → section64StochasticInputAt d Λ :=
  Iff.rfl

theorem proposition_6_18_random_statement_iff_forall :
    proposition_6_18_random_statement ↔
      ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → proposition618RandomAt d Λ :=
  Iff.rfl

/-! ## The calculus shared with Proposition 6.19 and Theorem 6.17 -/

namespace Sec64Random

variable {d : ℕ}

/-! ## `O_s` calculus -/

section OsCalculus

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The quasi-triangle inequality with scales proportional to `ρ`. -/
theorem osBound_add_rate {X Y : Ω → ℝ} {s a b ρ : ℝ} (hX : OsBound P X s (a * ρ))
    (hY : OsBound P Y s (b * ρ)) :
    OsBound P (fun ω => X ω + Y ω) s (2 * 2 ^ s⁻¹ * (a + b) * ρ) :=
  (osBound_add_le_sum hX hY).mono_scale (le_of_eq (by ring))

/-- A positive multiple of the positive part, with a larger scale. -/
theorem osBound_coeff_posPart {X : Ω → ℝ} {s θ c K ρ : ℝ} (h : OsBound P X s θ)
    (hc : 0 < c) (hle : c * θ ≤ K * ρ) :
    OsBound P (fun ω => c * max (X ω) 0) s (K * ρ) :=
  (h.max_zero.const_mul hc).mono_scale hle

/-- A positive constant `c ≤ K ρ` is `O_s(K ρ / (log 2)^{1/s})`. -/
theorem osBound_const_rate [IsProbabilityMeasure P] {s c K ρ : ℝ} (hs : 0 < s)
    (hc : 0 < c) (hle : c ≤ K * ρ) :
    OsBound P (fun _ => c) s (K / Real.log 2 ^ s⁻¹ * ρ) := by
  have hl : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  refine (osBound_of_le_const (P := P) (X := fun _ => c) measurable_const hs hc
    (Filter.Eventually.of_forall fun _ => le_rfl)).mono_scale ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hle hl.le

end OsCalculus

/-! ## Exponents -/

theorem one_div_toReal_nonneg (p : ℝ≥0∞) : 0 ≤ 1 / p.toReal :=
  one_div_nonneg.2 ENNReal.toReal_nonneg

/-- **The exponent of Lemma 6.14** in Step 1 of the proof of Lemma 6.13 (AKM 16402-16438):
`1/p ∧ (α - σ)`, with `σ = α - 1/p` if `α > 1/p` (16402) and `β = 1/2 + α - 1/p - 3σ` otherwise
(16425-16438), clamped at `0` (then `α - σ < α ≤ 1/p`); `ip = 1/p`.

Difference of form (DEVIATIONS row "Lemma 6.13, Theorems 6.11, 6.15 (and, with R56, Propositions
6.18, 6.19, Theorem 6.17), printed forms", lc-chk3 coord-check-wcR4-form.md (a)): "selecting
`σ > 0` such that `β = 1/2 + α - 1/p - 3σ`" (AKM 16433-16436) can give `α - σ ≤ 0`, where (6.49)
is not "by Lemma 6.14"; the exponent is clamped at `0`, the trivial bound of the deterministic
form, which is at least as good since `R(ε) ≤ 1`. -/
def layerGamma (ip α β : ℝ) : ℝ :=
  if ip < α then ip else max 0 (α - (1 / 2 + α - ip - β) / 3)

theorem layerGamma_admissible {ip α β : ℝ} (hip : 0 ≤ ip) (hα : 0 < α)
    (hβ : β < 1 / 2 + α - ip) :
    0 ≤ layerGamma ip α β ∧ layerGamma ip α β ≤ ip ∧ layerGamma ip α β < α := by
  unfold layerGamma
  split_ifs with h
  · exact ⟨hip, le_rfl, h⟩
  · have h' := not_lt.1 h
    exact ⟨le_max_left _ _, max_le hip (by linarith), max_lt hα (by linarith)⟩

/-- With `β = α ∧ 1/2` (Theorem 6.11, (6.37)), the exponent is at least `α ∧ 1/2 + 1/p - 1/2`. -/
theorem layerGamma_dirichlet {ip α : ℝ} (hip : ip < 1 / 2) :
    min α (1 / 2) + ip - 1 / 2 ≤ layerGamma ip α (min α (1 / 2)) := by
  unfold layerGamma
  split_ifs with h
  · linarith [min_le_right α (1 / 2)]
  · have h' := not_lt.1 h
    have hm : min α (1 / 2) = α := min_eq_left (by linarith)
    rw [hm]
    exact le_trans (by linarith) (le_max_right _ _)

/-! ## Rates on `(0, 1/2]` -/

/-- The monomial `ε^e |log ε|^b`. -/
def logMonomial (ε e b : ℝ) : ℝ := ε ^ e * |Real.log ε| ^ b

theorem logMonomial_nonneg {ε e b : ℝ} (hε : 0 ≤ ε) : 0 ≤ logMonomial ε e b :=
  mul_nonneg (Real.rpow_nonneg hε _) (Real.rpow_nonneg (abs_nonneg _) _)

theorem logMonomial_mul {ε e b e' b' : ℝ} (hε : 0 < ε) (hL : 0 < |Real.log ε|) :
    logMonomial ε e b * logMonomial ε e' b' = logMonomial ε (e + e') (b + b') := by
  unfold logMonomial
  rw [Real.rpow_add hε, Real.rpow_add hL]
  ring

theorem logMonomial_congr {ε e b e' b' : ℝ} (he : e = e') (hb : b = b') :
    logMonomial ε e b = logMonomial ε e' b' := by
  rw [he, hb]

theorem logMonomial_zero_zero (ε : ℝ) : logMonomial ε 0 0 = 1 := by
  simp [logMonomial]

/-- Comparison of two monomials `ε^e |log ε|^b ≤ K ε^{e'} |log ε|^{b'}` on `(0, 1/2]`
(`exists_monomial_le` in the notation `logMonomial`). -/
theorem exists_logMonomial_le {e b e' b' : ℝ} (he : e' ≤ e) (hb : e = e' → b ≤ b') :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      logMonomial ε e b ≤ K * logMonomial ε e' b' :=
  exists_monomial_le he hb

theorem layerLogExponent_half_nonneg : 0 ≤ layerLogExponent d / 2 := by
  unfold layerLogExponent
  split_ifs <;> norm_num

theorem boundaryLayerWidth_rpow_eq {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    boundaryLayerWidth d ε ^ x = logMonomial ε x (layerLogExponent d / 2 * x) :=
  boundaryLayerWidth_rpow hε

theorem rpow_eq_logMonomial (ε x : ℝ) : ε ^ x = logMonomial ε x 0 := by
  rw [logMonomial, Real.rpow_zero, mul_one]

theorem correctorSizeFactor_eq_logMonomial (ε : ℝ) :
    correctorSizeFactor d ε = logMonomial ε 0 (layerLogExponent d / 2) := by
  rw [correctorSizeFactor_eq, logMonomial, Real.rpow_zero, one_mul]

theorem div_boundaryLayerWidth_eq {ε : ℝ} (hε : 0 < ε) (hL : 0 < |Real.log ε|) :
    ε / boundaryLayerWidth d ε = logMonomial ε 0 (-(layerLogExponent d / 2)) := by
  have h1 : ε = logMonomial ε 1 0 := by rw [← rpow_eq_logMonomial, Real.rpow_one]
  calc ε / boundaryLayerWidth d ε =
        logMonomial ε 1 0 * logMonomial ε (-1) ((layerLogExponent d / 2) * (-1)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, boundaryLayerWidth_rpow_eq hε, ← h1]
    _ = _ := by
        rw [logMonomial_mul hε hL]
        exact logMonomial_congr (by ring) (by ring)

/-- The power of `|log ε|` in the rate of (6.63). -/
def dirichletLayerLogPower (d : ℕ) (α : ℝ) : ℝ :=
  if d = 2 ∧ α ≤ 1 / 2 then (1 - α) / 2 else 0

theorem dirichletLayerLogPower_nonneg {α : ℝ} : 0 ≤ dirichletLayerLogPower d α := by
  unfold dirichletLayerLogPower
  split_ifs with h
  · linarith [h.2]
  · exact le_rfl

theorem dirichletLayerRate_eq {α ε : ℝ} :
    dirichletLayerRate d α ε = logMonomial ε 0 (dirichletLayerLogPower d α) := by
  unfold dirichletLayerRate dirichletLayerLogPower logMonomial
  split_ifs <;> simp

theorem dirichletLayerRate_of_half_lt {α ε : ℝ} (h : 1 / 2 < α) :
    dirichletLayerRate d α ε = 1 := by
  unfold dirichletLayerRate
  rw [ite_eq_right fun h' => absurd h'.2 (not_le.2 h)]

/-! ## The coefficients of the boundary layer bound of Lemma 6.13 -/

/-- The coefficient of `X¹_ε` in `boundaryLayerBound`; `ip = 1/p`. -/
def layerCoeffX (d : ℕ) (ε ip α γ : ℝ) : ℝ :=
  boundaryLayerWidth d ε ^ (1 / 2 : ℝ) * ε ^ α * boundaryLayerWidth d ε ^ (-ip) +
    boundaryLayerWidth d ε ^ ((1 / 2 : ℝ) + γ - ip) * (ε / boundaryLayerWidth d ε)

/-- The coefficient of `X²_ε` in `boundaryLayerBound`; `ip = 1/p`. -/
def layerCoeffY (d : ℕ) (ε ip γ : ℝ) : ℝ :=
  boundaryLayerWidth d ε ^ ((1 / 2 : ℝ) + γ - ip)

theorem layerCoeffX_pos {ε ip α γ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    0 < layerCoeffX d ε ip α γ := by
  have hR := boundaryLayerWidth_pos (d := d) hε hε2
  unfold layerCoeffX
  have h1 := Real.rpow_pos_of_pos hR (1 / 2 : ℝ)
  have h2 := Real.rpow_pos_of_pos hε α
  have h3 := Real.rpow_pos_of_pos hR (-ip)
  have h4 := Real.rpow_pos_of_pos hR ((1 / 2 : ℝ) + γ - ip)
  have h5 := div_pos hε hR
  positivity

theorem layerCoeffY_pos {ε ip γ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    0 < layerCoeffY d ε ip γ :=
  Real.rpow_pos_of_pos (boundaryLayerWidth_pos hε hε2) _

/-- The bound of Lemma 6.13 for real layer norms. -/
theorem boundaryLayerBound_le_ofReal {ε : ℝ} {p : ℝ≥0∞} {α γ : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) {A B : ℝ≥0∞} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hA : A ≤ ENNReal.ofReal x) (hB : B ≤ ENNReal.ofReal y) :
    boundaryLayerBound d ε p α γ A B ≤
      ENNReal.ofReal (layerCoeffX d ε (1 / p.toReal) α γ * x +
        layerCoeffY d ε (1 / p.toReal) γ * y) := by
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

/-! ## The rates -/

/-- **The rate of (6.63)**: `R(ε)^{-(α ∧ 1/2)}` times the coefficients of `X_ε` (Theorem 6.11), the
constants and `ε^{α ∧ (1/2 - 1/p)} X_{ε,p}` are `O(dirichletLayerRate)`, for every exponent
`γ ≥ α ∧ 1/2 + 1/p - 1/2` of Lemma 6.14. -/
theorem exists_dirichletLayer_rate {ip α γ : ℝ} (hip : ip < 1 / 2)
    (hα : 0 < α) (hγ : min α (1 / 2) + ip - 1 / 2 ≤ γ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      boundaryLayerWidth d ε ^ (-min α (1 / 2)) * ε ^ α ≤ K * dirichletLayerRate d α ε ∧
      boundaryLayerWidth d ε ^ (-min α (1 / 2)) * ε ^ α * correctorSizeFactor d ε ≤
        K * dirichletLayerRate d α ε ∧
      boundaryLayerWidth d ε ^ (-min α (1 / 2)) * layerCoeffX d ε ip α γ *
          correctorSizeFactor d ε ≤ K * dirichletLayerRate d α ε ∧
      boundaryLayerWidth d ε ^ (-min α (1 / 2)) * layerCoeffY d ε ip γ ≤
        K * dirichletLayerRate d α ε ∧
      1 ≤ K * dirichletLayerRate d α ε ∧
      ε ^ min α (1 / 2 - ip) * correctorSizeFactor d ε ≤ K * dirichletLayerRate d α ε := by
  have hm0 : 0 < min α (1 / 2) := lt_min hα (by norm_num)
  have hmα : min α (1 / 2) ≤ α := min_le_left _ _
  have hm2 : min α (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hl0 : 0 ≤ layerLogExponent d / 2 := layerLogExponent_half_nonneg
  have hb0 : 0 ≤ dirichletLayerLogPower d α := dirichletLayerLogPower_nonneg
  have hc0 : 0 < min α (1 / 2 - ip) := lt_min hα (by linarith)
  -- `R^{-m} ε^α`
  obtain ⟨K₁, hK₁, h₁⟩ := exists_logMonomial_le (e := α - min α (1 / 2))
    (b := -((layerLogExponent d / 2) * min α (1 / 2))) (e' := 0) (b' := dirichletLayerLogPower d α)
    (by linarith) fun _ => by
      have := mul_nonneg hl0 hm0.le
      linarith
  -- `R^{-m} ε^α |log ε|^{1/2}`: equality in `d = 2`, `α ≤ 1/2`
  obtain ⟨K₂, hK₂, h₂⟩ := exists_logMonomial_le (e := α - min α (1 / 2))
    (b := (layerLogExponent d / 2) - (layerLogExponent d / 2) * min α (1 / 2)) (e' := 0)
    (b' := dirichletLayerLogPower d α) (by linarith) fun h => by
      have hαm : min α (1 / 2) = α := by linarith
      have hα2 : α ≤ 1 / 2 := by rw [← hαm]; exact hm2
      by_cases hd : d = 2
      · rw [layerLogExponent, ite_eq_left hd, dirichletLayerLogPower, ite_eq_left ⟨hd, hα2⟩, hαm]
        linarith
      · rw [layerLogExponent, ite_eq_right hd, dirichletLayerLogPower,
          ite_eq_right fun h' => hd h'.1]
        simp
  -- the term `ε^α R^{1/2 - 1/p}` of `X¹_ε`
  obtain ⟨K₃, hK₃, h₃⟩ := exists_logMonomial_le (e := α + 1 / 2 - ip - min α (1 / 2))
    (b := (layerLogExponent d / 2) * (3 / 2 - ip - min α (1 / 2))) (e' := 0)
    (b' := dirichletLayerLogPower d α) (by linarith) fun h => by exfalso; linarith
  -- the terms `R^{1/2 + γ - 1/p}` of `X¹_ε` and `X²_ε`
  obtain ⟨K₄, hK₄, h₄⟩ := exists_logMonomial_le (e := 1 / 2 + γ - ip - min α (1 / 2))
    (b := (layerLogExponent d / 2) * (1 / 2 + γ - ip - min α (1 / 2))) (e' := 0)
    (b' := dirichletLayerLogPower d α) (by linarith) fun h => by rw [h, mul_zero]; exact hb0
  -- the constants
  obtain ⟨K₅, hK₅, h₅⟩ := exists_logMonomial_le (e := 0) (b := 0) (e' := 0)
    (b' := dirichletLayerLogPower d α) le_rfl fun _ => hb0
  -- `ε^{α ∧ (1/2 - 1/p)} X_{ε,p}`
  obtain ⟨K₆, hK₆, h₆⟩ := exists_logMonomial_le (e := min α (1 / 2 - ip))
    (b := layerLogExponent d / 2) (e' := 0) (b' := dirichletLayerLogPower d α) hc0.le
    fun h => by exfalso; linarith
  refine ⟨K₁ + K₂ + K₃ + K₄ + K₅ + K₆, by positivity, fun ε h0 h1 => ?_⟩
  have hL := abs_log_pos h0 h1
  rw [dirichletLayerRate_eq]
  have hr0 : 0 ≤ logMonomial ε 0 (dirichletLayerLogPower d α) := logMonomial_nonneg h0.le
  have k1 := mul_nonneg hK₁.le hr0
  have k2 := mul_nonneg hK₂.le hr0
  have k3 := mul_nonneg hK₃.le hr0
  have k4 := mul_nonneg hK₄.le hr0
  have k5 := mul_nonneg hK₅.le hr0
  have k6 := mul_nonneg hK₆.le hr0
  have i1 : boundaryLayerWidth d ε ^ (-min α (1 / 2)) * ε ^ α =
      logMonomial ε (α - min α (1 / 2)) (-((layerLogExponent d / 2) * min α (1 / 2))) := by
    simp only [boundaryLayerWidth_rpow_eq h0, rpow_eq_logMonomial ε, logMonomial_mul h0 hL]
    exact logMonomial_congr (by ring) (by ring)
  have i2 : boundaryLayerWidth d ε ^ (-min α (1 / 2)) * ε ^ α * correctorSizeFactor d ε =
      logMonomial ε (α - min α (1 / 2))
        ((layerLogExponent d / 2) - (layerLogExponent d / 2) * min α (1 / 2)) := by
    simp only [boundaryLayerWidth_rpow_eq h0, rpow_eq_logMonomial ε,
      correctorSizeFactor_eq_logMonomial (d := d) ε, logMonomial_mul h0 hL]
    exact logMonomial_congr (by ring) (by ring)
  have i3a : boundaryLayerWidth d ε ^ (-min α (1 / 2)) * (boundaryLayerWidth d ε ^ (1 / 2 : ℝ) *
      ε ^ α * boundaryLayerWidth d ε ^ (-ip)) * correctorSizeFactor d ε =
      logMonomial ε (α + 1 / 2 - ip - min α (1 / 2))
        ((layerLogExponent d / 2) * (3 / 2 - ip - min α (1 / 2))) := by
    simp only [boundaryLayerWidth_rpow_eq h0, rpow_eq_logMonomial ε,
      correctorSizeFactor_eq_logMonomial (d := d) ε, logMonomial_mul h0 hL]
    exact logMonomial_congr (by ring) (by ring)
  have i3b : boundaryLayerWidth d ε ^ (-min α (1 / 2)) *
      (boundaryLayerWidth d ε ^ ((1 / 2 : ℝ) + γ - ip) * (ε / boundaryLayerWidth d ε)) *
      correctorSizeFactor d ε =
      logMonomial ε (1 / 2 + γ - ip - min α (1 / 2))
        ((layerLogExponent d / 2) * (1 / 2 + γ - ip - min α (1 / 2))) := by
    simp only [div_boundaryLayerWidth_eq h0 hL, boundaryLayerWidth_rpow_eq h0,
      correctorSizeFactor_eq_logMonomial (d := d) ε, logMonomial_mul h0 hL]
    exact logMonomial_congr (by ring) (by ring)
  have i4 : boundaryLayerWidth d ε ^ (-min α (1 / 2)) * layerCoeffY d ε ip γ =
      logMonomial ε (1 / 2 + γ - ip - min α (1 / 2))
        ((layerLogExponent d / 2) * (1 / 2 + γ - ip - min α (1 / 2))) := by
    unfold layerCoeffY
    simp only [boundaryLayerWidth_rpow_eq h0, logMonomial_mul h0 hL]
    exact logMonomial_congr (by ring) (by ring)
  have i6 : ε ^ min α (1 / 2 - ip) * correctorSizeFactor d ε =
      logMonomial ε (min α (1 / 2 - ip)) (layerLogExponent d / 2) := by
    rw [correctorSizeFactor_eq]
    rfl
  have e3 : boundaryLayerWidth d ε ^ (-min α (1 / 2)) * layerCoeffX d ε ip α γ *
      correctorSizeFactor d ε =
      boundaryLayerWidth d ε ^ (-min α (1 / 2)) * (boundaryLayerWidth d ε ^ (1 / 2 : ℝ) *
        ε ^ α * boundaryLayerWidth d ε ^ (-ip)) * correctorSizeFactor d ε +
      boundaryLayerWidth d ε ^ (-min α (1 / 2)) *
        (boundaryLayerWidth d ε ^ ((1 / 2 : ℝ) + γ - ip) * (ε / boundaryLayerWidth d ε)) *
        correctorSizeFactor d ε := by
    unfold layerCoeffX
    ring
  have b1 := h₁ ε h0 h1
  have b2 := h₂ ε h0 h1
  have b3 := h₃ ε h0 h1
  have b4 := h₄ ε h0 h1
  have b5 := h₅ ε h0 h1
  have b6 := h₆ ε h0 h1
  rw [logMonomial_zero_zero] at b5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [i1]; linarith
  · rw [i2]; linarith
  · rw [e3, i3a, i3b]; linarith
  · rw [i4]; linarith
  · linarith
  · rw [i6]; linarith

/-! ## The majorants of the random variables -/

/-- The majorant of `dirichletTwoScaleX` (Theorem 6.11), with `x` a bound of `X_{ε,p}(U)` and of
`X¹_ε` and `y` a bound of `X²_ε`; `ip = 1/p`. -/
def dirichletTwoScaleMajorant (d : ℕ) (ε ip α γ x y : ℝ) : ℝ :=
  ε ^ α * (1 + x) + (layerCoeffX d ε ip α γ * x + layerCoeffY d ε ip γ * y)

/-- The majorant of `dirichletLayerY` (Proposition 6.18), with moreover `yq` a bound of the layer
norm of the corrector gradients at `q = (p + 2)/2` and `x` a bound of that of the correctors. -/
def layerYMajorant (d : ℕ) (ε ip α γ x y yq : ℝ) : ℝ :=
  boundaryLayerWidth d ε ^ (-min α (1 / 2)) * dirichletTwoScaleMajorant d ε ip α γ x y + 1 + yq +
    ε ^ min α (1 / 2 - ip) * x

theorem dirichletTwoScaleMajorant_nonneg {ε ip α γ x y : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ dirichletTwoScaleMajorant d ε ip α γ x y := by
  have := layerCoeffX_pos (d := d) (ip := ip) (α := α) (γ := γ) hε hε2
  have := layerCoeffY_pos (d := d) (ip := ip) (γ := γ) hε hε2
  have := Real.rpow_pos_of_pos hε α
  unfold dirichletTwoScaleMajorant
  positivity

theorem layerYMajorant_nonneg {ε ip α γ x y yq : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hyq : 0 ≤ yq) : 0 ≤ layerYMajorant d ε ip α γ x y yq := by
  have := dirichletTwoScaleMajorant_nonneg (d := d) (ip := ip) (α := α) (γ := γ) hε hε2 hx hy
  have := Real.rpow_pos_of_pos (boundaryLayerWidth_pos (d := d) hε hε2) (-min α (1 / 2))
  have := Real.rpow_pos_of_pos hε (min α (1 / 2 - ip))
  unfold layerYMajorant
  positivity

theorem dirichletTwoScaleX_le {U : Set (Vec d)} {ε : ℝ} {p : ℝ≥0∞} {α γ : ℝ}
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} {S : Vec d → Vec d → Mat d}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hT : twoScaleXOn U ε p φ S ≤ ENNReal.ofReal x)
    (h1 : boundaryLayerCorrectorX U ε p φ ≤ ENNReal.ofReal x)
    (h2 : boundaryLayerCorrectorGradX U ε p Dφ ≤ ENNReal.ofReal y) :
    dirichletTwoScaleX U ε p α γ φ Dφ S ≤
      ENNReal.ofReal (dirichletTwoScaleMajorant d ε (1 / p.toReal) α γ x y) := by
  have hcX := layerCoeffX_pos (d := d) (ip := 1 / p.toReal) (α := α) (γ := γ) hε hε2
  have hcY := layerCoeffY_pos (d := d) (ip := 1 / p.toReal) (γ := γ) hε hε2
  have hεα := Real.rpow_pos_of_pos hε α
  have hZ := boundaryLayerBound_le_ofReal (d := d) (p := p) (α := α) (γ := γ) hε hε2 hx hy h1 h2
  unfold dirichletTwoScaleX boundaryLayerZ dirichletTwoScaleMajorant
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hεα.le,
    ENNReal.ofReal_add zero_le_one hx, ENNReal.ofReal_one]
  gcongr

theorem dirichletLayerY_le {U : Set (Vec d)} {r ε : ℝ} {p : ℝ≥0∞} {α γ : ℝ}
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} {S : Vec d → Vec d → Mat d}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {x y yq : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hyq : 0 ≤ yq)
    (hT : twoScaleXOn U ε p φ S ≤ ENNReal.ofReal x)
    (h1 : boundaryLayerCorrectorX U ε p φ ≤ ENNReal.ofReal x)
    (h2 : boundaryLayerCorrectorGradX U ε p Dφ ≤ ENNReal.ofReal y)
    (h3 : layerCorrectorGradX U (2 * r) ε ((p + 2) / 2) Dφ ≤ ENNReal.ofReal yq)
    (h4 : layerCorrectorX U (2 * r) ε p φ ≤ ENNReal.ofReal x) :
    dirichletLayerY U r ε p α γ φ Dφ S ≤
      ENNReal.ofReal (layerYMajorant d ε (1 / p.toReal) α γ x y yq) := by
  have hM := dirichletTwoScaleMajorant_nonneg (d := d) (ip := 1 / p.toReal) (α := α) (γ := γ) hε hε2
    hx hy
  have hRm := Real.rpow_pos_of_pos (boundaryLayerWidth_pos (d := d) hε hε2) (-min α (1 / 2))
  have hεc := Real.rpow_pos_of_pos hε (min α (1 / 2 - 1 / p.toReal))
  have hX := dirichletTwoScaleX_le (α := α) (γ := γ) hε hε2 hx hy hT h1 h2
  unfold dirichletLayerY layerYMajorant
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) hyq, ENNReal.ofReal_add (by positivity) zero_le_one,
    ENNReal.ofReal_mul hRm.le, ENNReal.ofReal_mul hεc.le, ENNReal.ofReal_one]
  gcongr

/-! ## The stochastic bounds of the majorants -/

section Assembly

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The scale of the majorant of `dirichletLayerY`. -/
def layerYScale (t Cp Cq K : ℝ) : ℝ :=
  2 * 2 ^ t⁻¹ * (2 * 2 ^ t⁻¹ * (2 * 2 ^ t⁻¹ * (2 * K / Real.log 2 ^ t⁻¹ + Cp * (3 * K)) +
    (2 * Real.exp 1 - 1) ^ t⁻¹ * Cp * K) + (2 * Real.exp 1 - 1) ^ t⁻¹ * Cq * K)

theorem layerYScale_pos {t Cp Cq K : ℝ} (hCp : 0 < Cp) (hCq : 0 < Cq) (hK : 0 < K) :
    0 < layerYScale t Cp Cq K := by
  have hl : 0 < Real.log 2 ^ t⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  have h2 : 0 < (2 : ℝ) ^ t⁻¹ := Real.rpow_pos_of_pos two_pos _
  have he : 0 < (2 * Real.exp 1 - 1) ^ t⁻¹ :=
    Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  unfold layerYScale
  positivity

/-- **(6.63) for the majorant**: the majorant of `dirichletLayerY` is `O_t(C ρ)` when its
coefficients are `O(ρ)`. -/
theorem osBound_layerYMajorant {t δ ε ip α γ Cp Cq K ρ : ℝ} {X Y Yq : Ω → ℝ}
    (ht : 0 < t) (htδ : t ≤ 2 + δ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hX : OsBound P X t (Cp * correctorSizeFactor d ε)) (hY : OsBound P Y (2 + δ) Cp)
    (hYq : OsBound P Yq (2 + δ) Cq)
    (h₁ : boundaryLayerWidth d ε ^ (-min α (1 / 2)) * ε ^ α ≤ K * ρ)
    (h₂ : boundaryLayerWidth d ε ^ (-min α (1 / 2)) * ε ^ α * correctorSizeFactor d ε ≤ K * ρ)
    (h₃ : boundaryLayerWidth d ε ^ (-min α (1 / 2)) * layerCoeffX d ε ip α γ *
      correctorSizeFactor d ε ≤ K * ρ)
    (h₄ : boundaryLayerWidth d ε ^ (-min α (1 / 2)) * layerCoeffY d ε ip γ ≤ K * ρ)
    (h₅ : 1 ≤ K * ρ) (h₆ : ε ^ min α (1 / 2 - ip) * correctorSizeFactor d ε ≤ K * ρ) :
    OsBound P (fun ω => layerYMajorant d ε ip α γ (max (X ω) 0) (max (Y ω) 0) (max (Yq ω) 0))
      t (layerYScale t Cp Cq K * ρ) := by
  have hCp := hY.scale_pos
  have hCq := hYq.scale_pos
  have hRm := Real.rpow_pos_of_pos (boundaryLayerWidth_pos (d := d) hε hε2) (-min α (1 / 2))
  have hεα := Real.rpow_pos_of_pos hε α
  have hεc := Real.rpow_pos_of_pos hε (min α (1 / 2 - ip))
  have hcX := layerCoeffX_pos (d := d) (ip := ip) (α := α) (γ := γ) hε hε2
  have hcY := layerCoeffY_pos (d := d) (ip := ip) (γ := γ) hε hε2
  have hκ : 0 < (2 * Real.exp 1 - 1) ^ t⁻¹ :=
    Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  -- the constant term
  have T0 : OsBound P (fun _ => boundaryLayerWidth d ε ^ (-min α (1 / 2)) * ε ^ α + 1) t
      (2 * K / Real.log 2 ^ t⁻¹ * ρ) :=
    osBound_const_rate ht (by positivity) (by linarith)
  -- the terms in `X`
  have T1 : OsBound P (fun ω => (boundaryLayerWidth d ε ^ (-min α (1 / 2)) * ε ^ α +
      boundaryLayerWidth d ε ^ (-min α (1 / 2)) * layerCoeffX d ε ip α γ +
      ε ^ min α (1 / 2 - ip)) * max (X ω) 0) t (Cp * (3 * K) * ρ) := by
    refine osBound_coeff_posPart hX (by positivity) ?_
    have k2 := mul_le_mul_of_nonneg_left h₂ hCp.le
    have k3 := mul_le_mul_of_nonneg_left h₃ hCp.le
    have k6 := mul_le_mul_of_nonneg_left h₆ hCp.le
    linarith
  -- the term in `Y`
  have T2 : OsBound P (fun ω => boundaryLayerWidth d ε ^ (-min α (1 / 2)) *
      layerCoeffY d ε ip γ * max (Y ω) 0) t ((2 * Real.exp 1 - 1) ^ t⁻¹ * Cp * K * ρ) := by
    refine osBound_coeff_posPart (hY.mono_exponent ht htδ) (by positivity) ?_
    have := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ (2 * Real.exp 1 - 1) ^ t⁻¹ * Cp)
    linarith
  -- the term in `Y_q`
  have T3 : OsBound P (fun ω => max (Yq ω) 0) t ((2 * Real.exp 1 - 1) ^ t⁻¹ * Cq * K * ρ) := by
    refine (hYq.mono_exponent ht htδ).max_zero.mono_scale ?_
    have := mul_le_mul_of_nonneg_left h₅ (by positivity : 0 ≤ (2 * Real.exp 1 - 1) ^ t⁻¹ * Cq)
    linarith
  have hsum := osBound_add_rate (osBound_add_rate (osBound_add_rate T0 T1) T2) T3
  have e : (fun ω => layerYMajorant d ε ip α γ (max (X ω) 0) (max (Y ω) 0) (max (Yq ω) 0)) =
      fun ω => boundaryLayerWidth d ε ^ (-min α (1 / 2)) * ε ^ α + 1 +
        (boundaryLayerWidth d ε ^ (-min α (1 / 2)) * ε ^ α +
          boundaryLayerWidth d ε ^ (-min α (1 / 2)) * layerCoeffX d ε ip α γ +
          ε ^ min α (1 / 2 - ip)) * max (X ω) 0 +
        boundaryLayerWidth d ε ^ (-min α (1 / 2)) * layerCoeffY d ε ip γ * max (Y ω) 0 +
        max (Yq ω) 0 := by
    funext ω
    unfold layerYMajorant dirichletTwoScaleMajorant
    ring
  rw [e]
  exact hsum.mono_scale (le_of_eq (by unfold layerYScale; ring))

end Assembly

end Sec64Random

open Sec64Random

variable {d : ℕ}

/-! ## The printed form at fixed `(d, Λ)` -/

/-- **Proposition 6.18**, the printed form (6.63)-(6.64) at `(d, Λ)`, from the deterministic form
and the stochastic input: `Y_{r,ε}` is `C` times the majorant of `dirichletLayerY`, with the layer
norms of width `2r` and the exponent `γ` of Lemma 6.13 run with `β = α ∧ 1/2` (AKM 16880-16895).

The `β` of Lemma 6.13 behind (6.37) is taken as `α ∧ 1/2` (the print leaves it implicit; it is
in (6.43) since `1/p < 1/2`).

Difference of form (DEVIATIONS row "Lemma 6.13, Theorems 6.11, 6.15 (and, with R56, Propositions
6.18, 6.19, Theorem 6.17), printed forms", coord-check-wcR4-form.md (a)): "The estimates (3.87),
(4.5), (4.6) and (6.37) imply that `Y_{r,ε}` satisfies (6.63)" (AKM 16894-16895) uses (6.37)
through Step 1 of Lemma 6.13 (AKM 16433-16436), whose exponent of Lemma 6.14 is clamped at `0`
(`layerGamma`).

Difference of form (DEVIATIONS row "Sections 6.3, 6.4, printed forms", coord-check-wcR4-form.md
(b)): the printed `Y_{r,ε}` (AKM 16888-16893) is a sum of norms; the input's real-valued
variables enter through `max (·) 0` (`OsBound.max_zero`). -/
theorem proposition618RandomAt_of_section64StochasticInputAt {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hin : section64StochasticInputAt d Λ) : proposition618RandomAt d Λ := by
  obtain ⟨δ, hδ, hin⟩ := hin
  refine ⟨δ, hδ, fun s α p hs0 hs2 hα hα1 hp U hU hUb => ?_⟩
  have hip0 := one_div_toReal_nonneg p
  have hip2 := one_div_toReal_lt_half hp
  have hγ := layerGamma_admissible (β := min α (1 / 2)) hip0 hα
    (by linarith [min_le_left α (1 / 2)])
  have hγm := layerGamma_dirichlet (α := α) hip2
  generalize layerGamma (1 / p.toReal) α (min α (1 / 2)) = γ at hγ hγm
  obtain ⟨hγ0, hγp, hγα⟩ := hγ
  obtain ⟨K, hK, hrate⟩ := exists_dirichletLayer_rate (d := d) hip2 hα hγm
  obtain ⟨C₁, hC₁, hdet⟩ := proposition_6_18 d Λ α γ p hd hα hα1 hp hγ0 hγp hγα U hU hUb
  obtain ⟨C, hC, hX⟩ := hin s hs0 hs2 U hU hUb
  have ht := twoScaleIntegrabilityExponent_pos (d := d) hs0 hδ
  have htδ := twoScaleIntegrabilityExponent_le (d := d) hs2 hδ
  have hq := two_lt_half_add_two hp
  have hS := layerYScale_pos (t := twoScaleIntegrabilityExponent d s δ) (hC p) (hC ((p + 2) / 2))
    hK
  refine ⟨C₁ * layerYScale (twoScaleIntegrabilityExponent d s δ) (C p) (C ((p + 2) / 2)) K,
    by positivity, fun P hP => ?_⟩
  have := hP.1
  obtain ⟨X, Y, hXY, hae⟩ := hX P hP
  refine ⟨fun r ε a => C₁ * layerYMajorant d ε (1 / p.toReal) α γ (max (X p ε (2 * r) a) 0)
    (max (Y p ε (2 * r) a) 0) (max (Y ((p + 2) / 2) ε (2 * r) a) 0),
    fun ε r hε0 hε1 hr1 _ => ?_, ?_⟩
  · have hR := boundaryLayerWidth_pos (d := d) hε0 hε1
    have h2r : boundaryLayerWidth d ε ≤ 2 * r := by linarith
    obtain ⟨hXp, hYp⟩ := hXY p hp ε (2 * r) hε0 hε1 h2r
    have hYq := (hXY ((p + 2) / 2) hq ε (2 * r) hε0 hε1 h2r).2
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrate ε hε0 hε1
    have h := (osBound_layerYMajorant ht htδ hε0 hε1 hXp hYp hYq r1 r2 r3 r4 r5 r6).const_mul
      hC₁
    exact h.mono_scale (le_of_eq (by ring))
  · have hsym := homogenizedMatrix_symmetric_elliptic hΛ hP
    filter_upwards [hae] with a ⟨D, hD⟩
    intro ε hε0 hε1 r hr1 hr2 u Du D2u hu hu2 uε gε hH hdiv
    have hR := boundaryLayerWidth_pos (d := d) hε0 hε1
    have h2r : boundaryLayerWidth d ε ≤ 2 * r := by linarith
    obtain ⟨hT, h1, h4, h2, -⟩ := hD p hp ε (2 * r) hε0 hε1 h2r
    have h3 := (hD ((p + 2) / 2) hq ε (2 * r) hε0 hε1 h2r).2.2.2.2
    have hY := dirichletLayerY_le (α := α) (γ := γ) hε0 hε1 (le_max_right _ _)
      (le_max_right _ _) (le_max_right _ _)
      (hT.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      (h1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      (h2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      (h3.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      (h4.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    have hrm : 0 ≤ r ^ min α (1 / 2) := Real.rpow_nonneg (by linarith) _
    calc _ ≤ ENNReal.ofReal (C₁ * r ^ min α (1 / 2)) *
          dirichletLayerY U r ε p α γ D.φ D.Dφ D.S * sobolevOnePlusNorm α p u Du D2u :=
          hdet a (homogenizedMatrix P) hsym.1 hsym.2 D ε hε0 hε1 r hr1 hr2 u Du D2u hu hu2 uε gε
            hH hdiv
      _ ≤ ENNReal.ofReal (C₁ * r ^ min α (1 / 2)) *
          ENNReal.ofReal (layerYMajorant d ε (1 / p.toReal) α γ (max (X p ε (2 * r) a) 0)
            (max (Y p ε (2 * r) a) 0) (max (Y ((p + 2) / 2) ε (2 * r) a) 0)) *
          sobolevOnePlusNorm α p u Du D2u := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring

/-! ## The printed form -/

/-- **Proposition 6.18**, the printed form, from the stochastic input of Section 6.4. -/
theorem proposition_6_18_random_of_stochastic_input (hs : section_6_4_stochastic_input_statement) :
    proposition_6_18_random_statement :=
  fun d _ hd hΛ => proposition618RandomAt_of_section64StochasticInputAt hd hΛ (hs d _ hd hΛ)

end QSH
