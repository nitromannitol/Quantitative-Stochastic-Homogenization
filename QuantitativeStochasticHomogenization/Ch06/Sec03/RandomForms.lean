import QuantitativeStochasticHomogenization.Ch06.Sec03.Lemma613Final
import QuantitativeStochasticHomogenization.Ch06.Sec03.Theorem611Final
import QuantitativeStochasticHomogenization.Ch06.Sec03.Theorem615
import QuantitativeStochasticHomogenization.Ch06.Sec02.Bridge

/-!
# Section 6.3: the printed forms of Lemma 6.13, Theorem 6.11 and Theorem 6.15

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.3, the bounds (6.44) and (6.37) on the random variables `Z_ε` of Lemma 6.13
and `X_ε` of Theorems 6.11 and 6.15.

The printed (random) forms follow from the deterministic forms and the stochastic input of
Section 6.3 ((6.25) on `U` and (6.47)), dimension by dimension. Each statement is
`∀ d Λ, 2 ≤ d → 1 ≤ Λ → <form> d Λ` (`section63StochasticInputAt`, `lemma613RandomAt`,
`theorem611RandomAt`, `theorem615RandomAt`, the bodies copied from the statements), and for
`d ≥ 2`, `Λ ≥ 1`:

* `lemma613RandomAt_of_section63StochasticInputAt`: from `lemma_6_13` with
  `Z_ε = C (c¹_ε X¹_ε + c²_ε X²_ε)`, the coefficients of `boundaryLayerBound`; the exponent `γ` of
  Lemma 6.14 is the one of the proof (AKM 16402-16438): `γ = 1/p` if `α > 1/p`, and
  `γ = α - σ` with `β = 1/2 + α - 1/p - 3σ` if `α ≤ 1/p`;
* `theorem611RandomAt_of_section63StochasticInputAt`: from `theorem_6_11` with
  `X_ε = C (ε^α (1 + X_{ε,p}(U)) + Z_ε)` (`dirichletTwoScaleX`), `Z_ε` as above with
  `β = α ∧ 1/2`;
* `theorem615RandomAt_of_section63StochasticInputAt`: from `theorem_6_15` with the same
  combination for `neumannTwoScaleX` (the flux layer norm and `1 + X²_ε`).

The `O_s` calculus is that of Appendix A (`osBound_max`, `OsBound.const_mul`,
`OsBound.mono_exponent`, `osBound_of_le_const`): a constant is `O_s(C)` and, since
`|log ε| ≥ log 2`, `O_s(C |log ε|^{1/2})`; finite sums are bounded through `X + Y ≤ 2 max(X, Y)`.
The input gives real `X_ε`, `Y_ε`; they enter through their positive parts. The rates are
compared through the bound `ε^t |log ε|^c ≤ C(t, c)` on `(0, 1/2]` for `t > 0`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The forms at fixed `d` and `Λ` -/

/-- The stochastic input of Section 6.3 at fixed `d` and `Λ` (the body of
`section_6_3_stochastic_input_statement`). -/
def section63StochasticInputAt (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
  ∀ (s : ℝ) (p : ℝ≥0∞), 0 < s → s < 2 → 2 < p →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X Y : ℝ → CoefficientField d Λ → ℝ,
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (X ε) (twoScaleIntegrabilityExponent d s δ) (C * correctorSizeFactor d ε) ∧
      OsBound P (Y ε) (2 + δ) C) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      twoScaleXOn U ε p D.φ D.S ≤ ENNReal.ofReal (X ε a) ∧
      boundaryLayerCorrectorX U ε p D.φ ≤ ENNReal.ofReal (X ε a) ∧
      boundaryLayerFluxX U ε p D.S ≤ ENNReal.ofReal (X ε a) ∧
      boundaryLayerCorrectorGradX U ε p D.Dφ ≤ ENNReal.ofReal (Y ε a)

/-- Lemma 6.13 as printed at fixed `d` and `Λ` (the body of `lemma_6_13_random_statement`). -/
def lemma613RandomAt (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
  ∀ (s α β : ℝ) (p : ℝ≥0∞), 0 < s → s < 2 → 0 < α → α ≤ 1 → 2 < p → 0 < β → β ≤ 1 / 2 →
    β < 1 / 2 + α - 1 / p.toReal →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ Z : ℝ → CoefficientField d Λ → ℝ,
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (Z ε) (twoScaleIntegrabilityExponent d s δ) (C * boundaryLayerRate d p α β ε)) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ p u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
    ∀ DT : Vec d → Vec d, HasWeakGradient U (boundaryLayerTest U ε u Du D.φ) DT →
      ENNReal.ofReal ((boundaryLayerWidth d ε)⁻¹) *
          eLpNorm (boundaryLayerTest U ε u Du D.φ) 2 (volume.restrict U) +
        eLpNorm (fun x => euclideanNorm (DT x)) 2 (volume.restrict U) ≤
      ENNReal.ofReal (Z ε a) * sobolevOnePlusNorm α p u Du D2u

/-- Theorem 6.11 as printed at fixed `d` and `Λ` (the body of `theorem_6_11_random_statement`). -/
def theorem611RandomAt (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
  ∀ (s α : ℝ) (p : ℝ≥0∞), 0 < s → s < 2 → 0 < α → α ≤ 1 → 2 < p →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X : ℝ → CoefficientField d Λ → ℝ,
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (X ε) (twoScaleIntegrabilityExponent d s δ) (C * dirichletTwoScaleRate d α ε)) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ p u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
    ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d),
    H01 U (fun x => uε x - u x) (fun x => gε x - Du x) →
    HasWeakDivergence U
      (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - (homogenizedMatrix P).mulVec (Du x)) (fun _ => 0) →
    ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
      w1pNorm U 2 (fun x => uε x - twoScaleExpansion ε u Du D.φ x) (fun x => gε x - Dw x) ≤
        ENNReal.ofReal (X ε a) * sobolevOnePlusNorm α p u Du D2u

/-- Theorem 6.15 as printed at fixed `d` and `Λ` (the body of `theorem_6_15_random_statement`). -/
def theorem615RandomAt (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
  ∀ (s α : ℝ) (p : ℝ≥0∞), 0 < s → s < 2 → 0 < α → α ≤ 1 / 2 → 2 < p →
  ∀ U : Set (Vec d), IsLipschitzDomain U → Bornology.IsBounded U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X : ℝ → CoefficientField d Λ → ℝ,
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (X ε) (twoScaleIntegrabilityExponent d s δ) (C * dirichletTwoScaleRate d α ε)) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d), IsW1p Set.univ p u Du →
    ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d), H1 U uε gε →
    (∀ (ψ : Vec d → ℝ) (h : Vec d → Vec d), H1 U ψ h →
      ∫ x in U, dot (h x) ((a (ε⁻¹ • x)).mulVec (gε x) - (homogenizedMatrix P).mulVec (Du x)) =
        0) →
    ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
      eLpNorm (fun x => euclideanNorm (gε x - Dw x)) 2 (volume.restrict U) ≤
        ENNReal.ofReal (X ε a) * sobolevOnePlusNorm α p u Du fun _ _ => 0

theorem section_6_3_stochastic_input_statement_iff_forall :
    section_6_3_stochastic_input_statement ↔
      ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → section63StochasticInputAt d Λ :=
  Iff.rfl

theorem lemma_6_13_random_statement_iff_forall :
    lemma_6_13_random_statement ↔ ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → lemma613RandomAt d Λ :=
  Iff.rfl

theorem theorem_6_11_random_statement_iff_forall :
    theorem_6_11_random_statement ↔ ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → theorem611RandomAt d Λ :=
  Iff.rfl

theorem theorem_6_15_random_statement_iff_forall :
    theorem_6_15_random_statement ↔ ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → theorem615RandomAt d Λ :=
  Iff.rfl

/-! ## `O_s` calculus -/

section OsCalculus

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The positive part has the bound of the variable. -/
private theorem osBound_posPart {X : Ω → ℝ} {s θ : ℝ} (h : OsBound P X s θ) :
    OsBound P (fun ω => max (X ω) 0) s θ := by
  obtain ⟨hX, hs, hθ, hint⟩ := h
  refine ⟨hX.max measurable_const, hs, hθ, ?_⟩
  have e : ∀ ω, max (max (X ω) 0) 0 = max (X ω) 0 := fun ω => max_eq_left (le_max_right _ _)
  simp only [e]
  exact hint

/-- The quasi-triangle inequality at every exponent. -/
private theorem osBound_add_two {X Y : Ω → ℝ} {s θ₁ θ₂ : ℝ} (hX : OsBound P X s θ₁)
    (hY : OsBound P Y s θ₂) :
    OsBound P (fun ω => X ω + Y ω) s (2 * 2 ^ s⁻¹ * (θ₁ + θ₂)) := by
  have h2 := (osBound_max hX hY).const_mul two_pos
  refine (h2.of_le (hX.1.add hY.1) fun ω => ?_).mono_scale ?_
  · show X ω + Y ω ≤ 2 * max (X ω) (Y ω)
    linarith [le_max_left (X ω) (Y ω), le_max_right (X ω) (Y ω)]
  · have h1 := hX.scale_pos
    have h2 := hY.scale_pos
    have hmax : max θ₁ θ₂ ≤ θ₁ + θ₂ := max_le (by linarith) (by linarith)
    have h2s : 0 < (2 : ℝ) ^ s⁻¹ := Real.rpow_pos_of_pos two_pos _
    calc 2 * ((2 : ℝ) ^ s⁻¹ * max θ₁ θ₂) ≤ 2 * ((2 : ℝ) ^ s⁻¹ * (θ₁ + θ₂)) := by gcongr
      _ = 2 * 2 ^ s⁻¹ * (θ₁ + θ₂) := by ring

/-- A positive combination of the positive parts of two variables. -/
private theorem osBound_linear {X Y : Ω → ℝ} {s θX θY a b : ℝ} (hX : OsBound P X s θX)
    (hY : OsBound P Y s θY) (ha : 0 < a) (hb : 0 < b) :
    OsBound P (fun ω => a * max (X ω) 0 + b * max (Y ω) 0) s
      (2 * 2 ^ s⁻¹ * (a * θX + b * θY)) :=
  osBound_add_two ((osBound_posPart hX).const_mul ha) ((osBound_posPart hY).const_mul hb)

/-- `1 + X₊ ≤ O_s(K C cs)` for `X ≤ O_s(C cs)` and `cs ≥ min(1, (log 2)^{1/2})`: the constant `1`
is `O_s(C cs)` (`osBound_of_le_const`). -/
private theorem osBound_one_add_posPart [IsProbabilityMeasure P] {X : Ω → ℝ} {s C cs : ℝ}
    (hs : 0 < s) (hcs : min 1 (Real.sqrt (Real.log 2)) ≤ cs) (h : OsBound P X s (C * cs)) :
    OsBound P (fun ω => 1 + max (X ω) 0) s
      (2 * 2 ^ s⁻¹ * (1 / Real.log 2 ^ s⁻¹ / min 1 (Real.sqrt (Real.log 2)) + C) * cs) := by
  have hc := osBound_of_le_const (P := P) (X := fun _ => (1 : ℝ)) measurable_const hs one_pos
    (Filter.Eventually.of_forall fun _ => le_rfl)
  refine (osBound_add_two hc (osBound_posPart h)).mono_scale ?_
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

/-- The bound of `Z_ε = C₁ (cX X₊ + cY B₊)` (Lemma 6.13) from the bounds of `X`, `B` and the
comparison `cX cs + cY ≤ K ρ` of the rates. -/
private theorem osBound_layer_sum {X B : Ω → ℝ} {s C₁ C₂ CB cX cY cs K ρ : ℝ}
    (hX : OsBound P X s (C₂ * cs)) (hB : OsBound P B s CB) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hcX : 0 < cX) (hcY : 0 < cY) (hcs : 0 ≤ cs) (hrate : cX * cs + cY ≤ K * ρ) :
    OsBound P (fun ω => C₁ * (cX * max (X ω) 0 + cY * max (B ω) 0)) s
      (C₁ * (2 * 2 ^ s⁻¹ * ((C₂ + CB) * K)) * ρ) := by
  refine ((osBound_linear hX hB hcX hcY).const_mul hC₁).mono_scale ?_
  have hCB := hB.scale_pos
  have e1 : cX * (C₂ * cs) + cY * CB ≤ (C₂ + CB) * (cX * cs + cY) := by
    have : 0 ≤ CB * (cX * cs) := by positivity
    have : 0 ≤ C₂ * cY := by positivity
    nlinarith
  have e2 : (C₂ + CB) * (cX * cs + cY) ≤ (C₂ + CB) * (K * ρ) :=
    mul_le_mul_of_nonneg_left hrate (by positivity)
  calc C₁ * (2 * 2 ^ s⁻¹ * (cX * (C₂ * cs) + cY * CB))
      ≤ C₁ * (2 * 2 ^ s⁻¹ * ((C₂ + CB) * (K * ρ))) := by gcongr; exact e1.trans e2
    _ = C₁ * (2 * 2 ^ s⁻¹ * ((C₂ + CB) * K)) * ρ := by ring

/-- The bound of `X_ε = C₁ (ε^α (1 + X₊) + cX X₊ + cY B₊)` (Theorems 6.11 and 6.15) from the
bounds of `X`, `B` and the comparison `ε^α cs + cX cs + cY ≤ K ρ` of the rates. -/
private theorem osBound_twoScale_sum [IsProbabilityMeasure P] {X B : Ω → ℝ}
    {s C₁ C₂ CB ε α cX cY cs K ρ : ℝ} (hs : 0 < s) (hX : OsBound P X s (C₂ * cs))
    (hB : OsBound P B s CB) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε) (hcX : 0 < cX)
    (hcY : 0 < cY) (hcs : min 1 (Real.sqrt (Real.log 2)) ≤ cs)
    (hrate : ε ^ α * cs + (cX * cs + cY) ≤ K * ρ) :
    OsBound P (fun ω => C₁ * (ε ^ α * (1 + max (X ω) 0) +
        (cX * max (X ω) 0 + cY * max (B ω) 0))) s
      (C₁ * (2 * 2 ^ s⁻¹ * ((2 * 2 ^ s⁻¹ *
        (1 / Real.log 2 ^ s⁻¹ / min 1 (Real.sqrt (Real.log 2)) + C₂) +
          2 * 2 ^ s⁻¹ * (C₂ + CB)) * K)) * ρ) := by
  have hεα : 0 < ε ^ α := Real.rpow_pos_of_pos hε α
  have h1 := (osBound_one_add_posPart hs hcs hX).const_mul hεα
  have h3 := (osBound_add_two h1 (osBound_linear hX hB hcX hcY)).const_mul hC₁
  refine h3.mono_scale ?_
  have hCB := hB.scale_pos
  have hκ : 0 < min 1 (Real.sqrt (Real.log 2)) :=
    lt_min one_pos (Real.sqrt_pos.2 (Real.log_pos one_lt_two))
  have hcs0 : 0 < cs := hκ.trans_le hcs
  have hl : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  set A : ℝ := 2 * 2 ^ s⁻¹ with hA
  set K₀ : ℝ := A * (1 / Real.log 2 ^ s⁻¹ / min 1 (Real.sqrt (Real.log 2)) + C₂) with hK₀
  set M : ℝ := K₀ + A * (C₂ + CB) with hM
  have hA0 : 0 < A := by rw [hA]; positivity
  have hK₀0 : 0 < K₀ := by rw [hK₀]; positivity
  have hM1 : K₀ ≤ M := by
    have : 0 ≤ A * (C₂ + CB) := by positivity
    linarith
  have hM2 : A * C₂ ≤ M := by nlinarith
  have hM3 : A * CB ≤ M := by nlinarith
  have key : ε ^ α * (K₀ * cs) + A * (cX * (C₂ * cs) + cY * CB) ≤
      M * (ε ^ α * cs + (cX * cs + cY)) := by
    have e1 : K₀ * (ε ^ α * cs) ≤ M * (ε ^ α * cs) :=
      mul_le_mul_of_nonneg_right hM1 (by positivity)
    have e2 : A * C₂ * (cX * cs) ≤ M * (cX * cs) :=
      mul_le_mul_of_nonneg_right hM2 (by positivity)
    have e3 : A * CB * cY ≤ M * cY := mul_le_mul_of_nonneg_right hM3 hcY.le
    calc ε ^ α * (K₀ * cs) + A * (cX * (C₂ * cs) + cY * CB)
        = K₀ * (ε ^ α * cs) + A * C₂ * (cX * cs) + A * CB * cY := by ring
      _ ≤ M * (ε ^ α * cs) + M * (cX * cs) + M * cY := by linarith
      _ = M * (ε ^ α * cs + (cX * cs + cY)) := by ring
  have hM0 : 0 < M := by rw [hM]; positivity
  calc C₁ * (A * (ε ^ α * (K₀ * cs) + A * (cX * (C₂ * cs) + cY * CB)))
      ≤ C₁ * (A * (M * (K * ρ))) := by
        gcongr
        exact key.trans (mul_le_mul_of_nonneg_left hrate hM0.le)
    _ = C₁ * (A * (M * K)) * ρ := by ring

end OsCalculus

/-! ## Rates on `(0, 1/2]` -/

private theorem ite_of_pos' {c : Prop} [Decidable c] (h : c) {a b : ℝ} :
    (if c then a else b) = a := by simp [h]

private theorem ite_of_neg' {c : Prop} [Decidable c] (h : ¬c) {a b : ℝ} :
    (if c then a else b) = b := by simp [h]

/-- `p > 2` gives `0 ≤ 1/p < 1/2` (with `1/∞ = 0`). -/
private theorem one_div_toReal_lt_half_of_two_lt {p : ℝ≥0∞} (hp : 2 < p) :
    1 / p.toReal < 1 / 2 := by
  by_cases hpt : p = ⊤
  · rw [hpt, ENNReal.toReal_top, div_zero]
    norm_num
  · have h : (2 : ℝ) < p.toReal := by
      have := (ENNReal.toReal_lt_toReal (by simp) hpt).2 hp
      simpa using this
    exact one_div_lt_one_div_of_lt (by norm_num) h

private theorem log_two_le_abs_log {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    Real.log 2 ≤ |Real.log ε| := by
  have h1 : Real.log ε ≤ Real.log (1 / 2) := Real.log_le_log hε hε2
  rw [one_div, Real.log_inv] at h1
  rw [abs_of_neg (by linarith [Real.log_pos (one_lt_two : (1 : ℝ) < 2)])]
  linarith

private theorem abs_log_pos {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) : 0 < |Real.log ε| :=
  lt_of_lt_of_le (Real.log_pos one_lt_two) (log_two_le_abs_log hε hε2)

/-- `ε^t |log ε|^c` is bounded on `(0, 1/2]` for `t > 0`, or `t = 0` and `c ≤ 0`. -/
private theorem exists_rpow_mul_abs_log_rpow_le {t c : ℝ} (ht : 0 ≤ t) (htc : t = 0 → c ≤ 0) :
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
private theorem exists_monomial_le {e b e' b' : ℝ} (he : e' ≤ e) (hb : e = e' → b ≤ b') :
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
private def layerLogExponent (d : ℕ) : ℝ := if d = 2 then 1 else 0

private theorem boundaryLayerWidth_eq {ε : ℝ} :
    boundaryLayerWidth d ε = ε * |Real.log ε| ^ (layerLogExponent d / 2) := by
  unfold boundaryLayerWidth layerLogExponent
  split_ifs
  · rw [Real.sqrt_eq_rpow]
  · simp

private theorem correctorSizeFactor_eq {ε : ℝ} :
    correctorSizeFactor d ε = |Real.log ε| ^ (layerLogExponent d / 2) := by
  unfold correctorSizeFactor layerLogExponent
  split_ifs
  · rw [Real.sqrt_eq_rpow]
  · simp

private theorem correctorSizeFactor_ge {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    min 1 (Real.sqrt (Real.log 2)) ≤ correctorSizeFactor d ε := by
  unfold correctorSizeFactor
  split_ifs
  · exact (min_le_right _ _).trans (Real.sqrt_le_sqrt (log_two_le_abs_log hε hε2))
  · exact min_le_left _ _

private theorem correctorSizeFactor_nonneg {ε : ℝ} : 0 ≤ correctorSizeFactor d ε := by
  rw [correctorSizeFactor_eq]
  exact Real.rpow_nonneg (abs_nonneg _) _

private theorem boundaryLayerWidth_rpow {ε x : ℝ} (hε : 0 < ε) :
    boundaryLayerWidth d ε ^ x =
      ε ^ x * |Real.log ε| ^ (layerLogExponent d / 2 * x) := by
  rw [boundaryLayerWidth_eq, Real.mul_rpow hε.le (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg _)]

/-- The coefficient of `X¹_ε` in `boundaryLayerBound` (`t = 1/p`). -/
private def layerCoeffX (d : ℕ) (ε t α γ : ℝ) : ℝ :=
  boundaryLayerWidth d ε ^ (1 / 2 : ℝ) * ε ^ α * boundaryLayerWidth d ε ^ (-t) +
    boundaryLayerWidth d ε ^ ((1 / 2 : ℝ) + γ - t) * (ε / boundaryLayerWidth d ε)

/-- The coefficient of `X²_ε` in `boundaryLayerBound` (`t = 1/p`). -/
private def layerCoeffY (d : ℕ) (ε t γ : ℝ) : ℝ :=
  boundaryLayerWidth d ε ^ ((1 / 2 : ℝ) + γ - t)

private theorem layerCoeffX_pos {ε t α γ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    0 < layerCoeffX d ε t α γ := by
  have hR := boundaryLayerWidth_pos (d := d) hε hε2
  unfold layerCoeffX
  have h1 := Real.rpow_pos_of_pos hR (1 / 2 : ℝ)
  have h2 := Real.rpow_pos_of_pos hε α
  have h3 := Real.rpow_pos_of_pos hR (-t)
  have h4 := Real.rpow_pos_of_pos hR ((1 / 2 : ℝ) + γ - t)
  have h5 := div_pos hε hR
  positivity

private theorem layerCoeffY_pos {ε t γ : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    0 < layerCoeffY d ε t γ :=
  Real.rpow_pos_of_pos (boundaryLayerWidth_pos hε hε2) _

/-- `boundaryLayerBound` of real layer norms is at most the combination `cX x + cY y`. -/
private theorem boundaryLayerBound_le_ofReal {ε α γ : ℝ} {p : ℝ≥0∞} (hε : 0 < ε)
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

/-- **The rate of Lemma 6.13**, (6.44): for `β ∈ (0, 1/2] ∩ (0, 1/2 + α - 1/p)` the exponent `γ`
of Lemma 6.14 chosen as in the proof (AKM 16402-16438) makes the bound of the proof
`O(rate of (6.44))`; `t = 1/p` (`t = 0` for `p = ∞`):

* `α > 1/p`: "we fix `σ = α - 1/p`" (16402), so `R(ε)^{1/p ∧ (α - σ)} = R(ε)^{1/p}`, `γ = 1/p`,
  and the bound is `R(ε)^{1/2}(ε^α R(ε)^{-1/p} X¹_ε + ε/R(ε) X¹_ε + X²_ε)` (16404-16407);
* `α ≤ 1/p`: `σ` with `β = 1/2 + α - 1/p - 3σ` (16426-16432) and `γ = α - σ` (16410-16414), taken
  `≥ 0` as the deterministic form requires: for `α - σ ≤ 0` (6.49) holds with the exponent `0`
  (`R(ε) ≤ 1`), which only improves the bound.

The factors `|log ε|^{1/2}` of `R(ε)` and of `X¹_ε` in `d = 2` are absorbed by `ε^{σ}` in the
second case and by `ε^{α - 1/p}` in the first (16426-16438). -/
private theorem exists_boundaryLayer_rate {p : ℝ≥0∞} {α β : ℝ} (hp : 2 < p) (hα : 0 < α)
    (hβ2 : β ≤ 1 / 2) (hβ : β < 1 / 2 + α - 1 / p.toReal) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 / p.toReal ∧ γ < α ∧ ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      layerCoeffX d ε (1 / p.toReal) α γ * correctorSizeFactor d ε +
          layerCoeffY d ε (1 / p.toReal) γ ≤ K * boundaryLayerRate d p α β ε := by
  set t : ℝ := 1 / p.toReal with ht
  have ht0 : 0 ≤ t := one_div_nonneg.2 ENNReal.toReal_nonneg
  have ht2 : t < 1 / 2 := one_div_toReal_lt_half_of_two_lt hp
  -- the two monomials of the bound
  have hsplit : ∀ γ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      layerCoeffX d ε t α γ * correctorSizeFactor d ε + layerCoeffY d ε t γ =
        ε ^ ((1 / 2 : ℝ) + α - t) *
            |Real.log ε| ^ (layerLogExponent d / 2 * ((1 / 2 : ℝ) - t + 1)) +
          2 * (ε ^ ((1 / 2 : ℝ) + γ - t) *
            |Real.log ε| ^ (layerLogExponent d / 2 * ((1 / 2 : ℝ) + γ - t))) := by
    intro γ ε h0 h1
    have hL := abs_log_pos h0 h1
    have hm : 0 < |Real.log ε| ^ (layerLogExponent d / 2) := Real.rpow_pos_of_pos hL _
    unfold layerCoeffX layerCoeffY
    have hεR : ε / boundaryLayerWidth d ε * correctorSizeFactor d ε = 1 := by
      rw [boundaryLayerWidth_eq, correctorSizeFactor_eq]
      field_simp
    have eT : boundaryLayerWidth d ε ^ (1 / 2 : ℝ) * ε ^ α * boundaryLayerWidth d ε ^ (-t) *
        correctorSizeFactor d ε = ε ^ ((1 / 2 : ℝ) + α - t) *
          |Real.log ε| ^ (layerLogExponent d / 2 * ((1 / 2 : ℝ) - t + 1)) := by
      rw [boundaryLayerWidth_rpow h0, boundaryLayerWidth_rpow h0, correctorSizeFactor_eq,
        show (1 / 2 : ℝ) + α - t = 1 / 2 + α + -t by ring,
        show layerLogExponent d / 2 * ((1 / 2 : ℝ) - t + 1) =
          layerLogExponent d / 2 * (1 / 2) + layerLogExponent d / 2 * -t +
            layerLogExponent d / 2 by ring,
        Real.rpow_add h0, Real.rpow_add h0, Real.rpow_add hL, Real.rpow_add hL]
      ring
    rw [add_mul, mul_assoc (boundaryLayerWidth d ε ^ ((1 / 2 : ℝ) + γ - t)), hεR, eT,
      boundaryLayerWidth_rpow h0]
    ring
  by_cases hA : t < α
  · -- `α > 1/p`: `γ = 1/p` (16402)
    refine ⟨t, ht0, le_rfl, hA, ?_⟩
    by_cases hd : d = 2
    · have hlam : layerLogExponent d = 1 := by simp [layerLogExponent, hd]
      obtain ⟨K₁, hK₁, h₁⟩ := exists_monomial_le
        (e := (1 / 2 : ℝ) + α - t) (b := layerLogExponent d / 2 * ((1 / 2 : ℝ) - t + 1))
        (e' := 1 / 2) (b' := 1 / 4) (by linarith) fun h => by linarith
      obtain ⟨K₂, hK₂, h₂⟩ := exists_monomial_le
        (e := (1 / 2 : ℝ) + t - t) (b := layerLogExponent d / 2 * ((1 / 2 : ℝ) + t - t))
        (e' := 1 / 2) (b' := 1 / 4) (by linarith) fun _ => by rw [hlam]; linarith
      refine ⟨K₁ + 2 * K₂, by positivity, fun ε h0 h1 => ?_⟩
      rw [hsplit _ ε h0 h1]
      have hr : boundaryLayerRate d p α β ε = ε ^ (1 / 2 : ℝ) * |Real.log ε| ^ (1 / 4 : ℝ) := by
        unfold boundaryLayerRate
        rw [ite_of_pos' ⟨hd, hA⟩, Real.sqrt_eq_rpow]
      rw [hr]
      have := h₁ ε h0 h1
      have := h₂ ε h0 h1
      nlinarith
    · have hlam : layerLogExponent d = 0 := by simp [layerLogExponent, hd]
      obtain ⟨K₁, hK₁, h₁⟩ := exists_monomial_le
        (e := (1 / 2 : ℝ) + α - t) (b := layerLogExponent d / 2 * ((1 / 2 : ℝ) - t + 1))
        (e' := β) (b' := 0) (by linarith) fun h => by linarith
      obtain ⟨K₂, hK₂, h₂⟩ := exists_monomial_le
        (e := (1 / 2 : ℝ) + t - t) (b := layerLogExponent d / 2 * ((1 / 2 : ℝ) + t - t))
        (e' := β) (b' := 0) (by linarith) fun _ => by rw [hlam]; simp
      refine ⟨K₁ + 2 * K₂, by positivity, fun ε h0 h1 => ?_⟩
      rw [hsplit _ ε h0 h1]
      have hr : boundaryLayerRate d p α β ε = ε ^ β * |Real.log ε| ^ (0 : ℝ) := by
        unfold boundaryLayerRate
        rw [ite_of_neg' fun h => hd h.1, Real.rpow_zero, mul_one]
      rw [hr]
      have := h₁ ε h0 h1
      have := h₂ ε h0 h1
      nlinarith
  · -- `α ≤ 1/p`: `β = 1/2 + α - 1/p - 3σ`, `γ = α - σ` (16410-16432), taken `≥ 0`
    set σ : ℝ := ((1 / 2 : ℝ) + α - t - β) / 3 with hσ
    have hσ0 : 0 < σ := by rw [hσ]; linarith
    set γ : ℝ := max 0 (α - σ) with hγ
    have hγσ : α - σ ≤ γ := le_max_right _ _
    refine ⟨γ, le_max_left _ _, max_le ht0 (by linarith), max_lt hα (by linarith), ?_⟩
    obtain ⟨K₁, hK₁, h₁⟩ := exists_monomial_le
      (e := (1 / 2 : ℝ) + α - t) (b := layerLogExponent d / 2 * ((1 / 2 : ℝ) - t + 1))
      (e' := β) (b' := 0) (by linarith) fun h => by linarith
    obtain ⟨K₂, hK₂, h₂⟩ := exists_monomial_le
      (e := (1 / 2 : ℝ) + γ - t) (b := layerLogExponent d / 2 * ((1 / 2 : ℝ) + γ - t))
      (e' := β) (b' := 0) (by linarith) fun h => by linarith
    refine ⟨K₁ + 2 * K₂, by positivity, fun ε h0 h1 => ?_⟩
    rw [hsplit _ ε h0 h1]
    have hr : boundaryLayerRate d p α β ε = ε ^ β * |Real.log ε| ^ (0 : ℝ) := by
      unfold boundaryLayerRate
      rw [ite_of_neg' fun h => hA h.2, Real.rpow_zero, mul_one]
    rw [hr]
    have := h₁ ε h0 h1
    have := h₂ ε h0 h1
    nlinarith

private theorem boundaryLayerRate_nonneg {p : ℝ≥0∞} {α β ε : ℝ} (hε : 0 < ε) :
    0 ≤ boundaryLayerRate d p α β ε := by
  unfold boundaryLayerRate
  split_ifs
  · exact mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  · exact Real.rpow_nonneg hε.le _

/-- **The rate (6.37)**: `ε^α X_{ε,p}` and the rate (6.44) with `β = α ∧ 1/2` are
`O(rate of (6.37))`. -/
private theorem exists_dirichlet_rate {p : ℝ≥0∞} {α : ℝ} (hp : 2 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ε ^ α * correctorSizeFactor d ε + boundaryLayerRate d p α (min α (1 / 2)) ε ≤
        K * dirichletTwoScaleRate d α ε := by
  have ht2 : 1 / p.toReal < 1 / 2 := one_div_toReal_lt_half_of_two_lt hp
  by_cases hd : d = 2
  · have hcs : ∀ ε, correctorSizeFactor d ε = |Real.log ε| ^ (1 / 2 : ℝ) := fun ε => by
      unfold correctorSizeFactor
      rw [ite_of_pos' hd, Real.sqrt_eq_rpow]
    by_cases hα2 : α ≤ 1 / 2
    · have hD : ∀ ε, dirichletTwoScaleRate d α ε = ε ^ α * |Real.log ε| ^ (1 / 2 : ℝ) :=
        fun ε => by
          unfold dirichletTwoScaleRate
          rw [ite_of_pos' hd, ite_of_pos' hα2, Real.sqrt_eq_rpow]
      have hmin : min α (1 / 2) = α := min_eq_left hα2
      obtain ⟨K₂, hK₂, h₂⟩ := exists_monomial_le (e := 1 / 2) (b := 1 / 4) (e' := α)
        (b' := 1 / 2) hα2 fun _ => by norm_num
      obtain ⟨K₃, hK₃, h₃⟩ := exists_monomial_le (e := α) (b := 0) (e' := α) (b' := 1 / 2)
        le_rfl fun _ => by norm_num
      refine ⟨1 + K₂ + K₃, by positivity, fun ε h0 h1 => ?_⟩
      have h2' := h₂ ε h0 h1
      have h3' : ε ^ α ≤ K₃ * (ε ^ α * |Real.log ε| ^ (1 / 2 : ℝ)) := by
        simpa only [Real.rpow_zero, mul_one] using h₃ ε h0 h1
      have hpos : 0 ≤ ε ^ α * |Real.log ε| ^ (1 / 2 : ℝ) :=
        mul_nonneg (Real.rpow_nonneg h0.le _) (Real.rpow_nonneg (abs_nonneg _) _)
      have hb : boundaryLayerRate d p α (min α (1 / 2)) ε ≤
          (K₂ + K₃) * (ε ^ α * |Real.log ε| ^ (1 / 2 : ℝ)) := by
        unfold boundaryLayerRate
        split_ifs
        · rw [Real.sqrt_eq_rpow]
          nlinarith
        · rw [hmin]
          nlinarith
      rw [hcs, hD]
      nlinarith
    · have hα2' : 1 / 2 < α := lt_of_not_ge hα2
      have hD : ∀ ε, dirichletTwoScaleRate d α ε =
          ε ^ (1 / 2 : ℝ) * |Real.log ε| ^ (1 / 4 : ℝ) := fun ε => by
        unfold dirichletTwoScaleRate
        rw [ite_of_pos' hd, ite_of_neg' hα2, Real.sqrt_eq_rpow]
      have hB : ∀ ε, boundaryLayerRate d p α (min α (1 / 2)) ε =
          ε ^ (1 / 2 : ℝ) * |Real.log ε| ^ (1 / 4 : ℝ) := fun ε => by
        unfold boundaryLayerRate
        rw [ite_of_pos' ⟨hd, by linarith⟩, Real.sqrt_eq_rpow]
      obtain ⟨K₁, hK₁, h₁⟩ := exists_monomial_le (e := α) (b := 1 / 2) (e' := 1 / 2)
        (b' := 1 / 4) hα2'.le fun h => by linarith
      refine ⟨K₁ + 1, by positivity, fun ε h0 h1 => ?_⟩
      have := h₁ ε h0 h1
      rw [hcs, hD, hB]
      nlinarith [mul_nonneg (Real.rpow_nonneg h0.le (1 / 2 : ℝ))
        (Real.rpow_nonneg (abs_nonneg (Real.log ε)) (1 / 4 : ℝ))]
  · have hD : ∀ ε, dirichletTwoScaleRate d α ε = ε ^ min α (1 / 2) := fun ε => by
      unfold dirichletTwoScaleRate
      rw [ite_of_neg' hd]
    have hB : ∀ ε, boundaryLayerRate d p α (min α (1 / 2)) ε = ε ^ min α (1 / 2) :=
      fun ε => by
        unfold boundaryLayerRate
        rw [ite_of_neg' fun h => hd h.1]
    refine ⟨2, two_pos, fun ε h0 h1 => ?_⟩
    have hcs : correctorSizeFactor d ε = 1 := by
      unfold correctorSizeFactor
      rw [ite_of_neg' hd]
    rw [hcs, hD, hB, mul_one]
    have : ε ^ α ≤ ε ^ min α (1 / 2) :=
      Real.rpow_le_rpow_of_exponent_ge h0 (by linarith) (min_le_left _ _)
    linarith

/-! ## Common facts -/

private theorem twoScaleIntegrabilityExponent_pos {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    0 < twoScaleIntegrabilityExponent d s δ := by
  unfold twoScaleIntegrabilityExponent
  split_ifs <;> linarith

private theorem twoScaleIntegrabilityExponent_le {s δ : ℝ} (hs : s < 2) (hδ : 0 < δ) :
    twoScaleIntegrabilityExponent d s δ ≤ 2 + δ := by
  unfold twoScaleIntegrabilityExponent
  split_ifs <;> linarith

/-- `β = α ∧ 1/2` satisfies the upper bounds of (6.43) for `p > 2`. -/
private theorem min_half_lt {p : ℝ≥0∞} {α : ℝ} (hp : 2 < p) :
    min α (1 / 2) ≤ 1 / 2 ∧ min α (1 / 2) < 1 / 2 + α - 1 / p.toReal := by
  have ht2 := one_div_toReal_lt_half_of_two_lt hp
  refine ⟨min_le_right _ _, ?_⟩
  have := min_le_left α (1 / 2)
  linarith

/-! ## The printed forms -/

/-- **Lemma 6.13**, the printed form (6.44)-(6.45), at fixed `d ≥ 2`, from the deterministic
form and the stochastic input: `Z_ε = C (c¹_ε X¹_ε + c²_ε X²_ε)`, the bound of the proof
(`boundaryLayerZ`) with the exponent `γ` of `exists_boundaryLayer_rate`, and (6.47) for
`X¹_ε`, `X²_ε`. -/
theorem lemma613RandomAt_of_section63StochasticInputAt {Λ : ℝ} (hd : 2 ≤ d)
    (h : section63StochasticInputAt d Λ) : lemma613RandomAt d Λ := by
  obtain ⟨δ, hδ, hin⟩ := h
  refine ⟨δ, hδ, fun s α β p hs0 hs2 hα hα1 hp _ hβ2 hβ U hU hUb => ?_⟩
  obtain ⟨γ, hγ0, hγp, hγα, K, hK, hrate⟩ := exists_boundaryLayer_rate (d := d) hp hα hβ2 hβ
  obtain ⟨C₁, hC₁, hdet⟩ := lemma_6_13 d p α γ hd hp hα hα1 hγ0 hγp hγα U hU hUb
  obtain ⟨C₂, hC₂, hX⟩ := hin s p hs0 hs2 hp U hU hUb
  set s' := twoScaleIntegrabilityExponent d s δ
  have hs' : 0 < s' := twoScaleIntegrabilityExponent_pos hs0 hδ
  set κ := (2 * Real.exp 1 - 1) ^ s'⁻¹
  have hκ : 0 < κ := Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp 1]) _
  have h2s : 0 < (2 : ℝ) ^ s'⁻¹ := Real.rpow_pos_of_pos two_pos _
  refine ⟨C₁ * (2 * 2 ^ s'⁻¹ * ((C₂ + κ * C₂) * K)), by positivity, fun P hP => ?_⟩
  have := hP.1
  obtain ⟨X, Y, hXY, hae⟩ := hX P hP
  refine ⟨fun ε a => C₁ * (layerCoeffX d ε (1 / p.toReal) α γ * max (X ε a) 0 +
    layerCoeffY d ε (1 / p.toReal) γ * max (Y ε a) 0), fun ε hε0 hε1 => ?_, ?_⟩
  · have hYs := (hXY ε hε0 hε1).2.mono_exponent hs' (twoScaleIntegrabilityExponent_le hs2 hδ)
    exact osBound_layer_sum (hXY ε hε0 hε1).1 hYs hC₁ hC₂ (layerCoeffX_pos hε0 hε1)
      (layerCoeffY_pos hε0 hε1) correctorSizeFactor_nonneg (hrate ε hε0 hε1)
  · filter_upwards [hae] with a ⟨D, hD⟩
    refine ⟨D, fun ε hε0 hε1 u Du D2u hu hu2 DT hDT => ?_⟩
    obtain ⟨-, hX1, -, hX2⟩ := hD ε hε0 hε1
    have hm1 : 0 ≤ max (X ε a) 0 := le_max_right _ _
    have hm2 : 0 ≤ max (Y ε a) 0 := le_max_right _ _
    calc _ ≤ ENNReal.ofReal C₁ * boundaryLayerZ U ε p α γ D.φ D.Dφ *
          sobolevOnePlusNorm α p u Du D2u :=
          (hdet Λ a (homogenizedMatrix P) D ε hε0 hε1 u Du D2u hu hu2).2 DT hDT
      _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal
          (layerCoeffX d ε (1 / p.toReal) α γ * max (X ε a) 0 +
            layerCoeffY d ε (1 / p.toReal) γ * max (Y ε a) 0) *
          sobolevOnePlusNorm α p u Du D2u := by
          gcongr
          unfold boundaryLayerZ
          exact boundaryLayerBound_le_ofReal hε0 hε1 hm1 hm2
            (hX1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
            (hX2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
      _ = _ := by rw [← ENNReal.ofReal_mul hC₁.le]

/-- **Theorem 6.11**, the printed form (6.37)-(6.39), at fixed `d ≥ 2`, `Λ ≥ 1`, from the
deterministic form and the stochastic input: `X_ε = C (ε^α (1 + X_{ε,p}(U)) + Z_ε)`
(`dirichletTwoScaleX`, AKM 16185-16200), with `Z_ε` the variable of Lemma 6.13 at
`β = α ∧ 1/2` and (6.25) on `U` for `X_{ε,p}(U)`. -/
theorem theorem611RandomAt_of_section63StochasticInputAt {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (h : section63StochasticInputAt d Λ) : theorem611RandomAt d Λ := by
  obtain ⟨δ, hδ, hin⟩ := h
  refine ⟨δ, hδ, fun s α p hs0 hs2 hα hα1 hp U hU hUb => ?_⟩
  obtain ⟨hβ2, hβ⟩ := min_half_lt (α := α) hp
  obtain ⟨γ, hγ0, hγp, hγα, KB, hKB, hrateB⟩ :=
    exists_boundaryLayer_rate (d := d) hp hα hβ2 hβ
  obtain ⟨KD, hKD, hrateD⟩ := exists_dirichlet_rate (d := d) (α := α) hp
  obtain ⟨C₁, hC₁, hdet⟩ := theorem_6_11 d Λ α γ p hd hα hα1 hp hγ0 hγp hγα U hU hUb
  obtain ⟨C₂, hC₂, hX⟩ := hin s p hs0 hs2 hp U hU hUb
  set s' := twoScaleIntegrabilityExponent d s δ
  have hs' : 0 < s' := twoScaleIntegrabilityExponent_pos hs0 hδ
  set κ := (2 * Real.exp 1 - 1) ^ s'⁻¹
  have hκ : 0 < κ := Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp 1]) _
  have h2s : 0 < (2 : ℝ) ^ s'⁻¹ := Real.rpow_pos_of_pos two_pos _
  have hm0 : 0 < min 1 (Real.sqrt (Real.log 2)) :=
    lt_min one_pos (Real.sqrt_pos.2 (Real.log_pos one_lt_two))
  have hl : 0 < Real.log 2 ^ s'⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  refine ⟨C₁ * (2 * 2 ^ s'⁻¹ * ((2 * 2 ^ s'⁻¹ *
    (1 / Real.log 2 ^ s'⁻¹ / min 1 (Real.sqrt (Real.log 2)) + C₂) +
      2 * 2 ^ s'⁻¹ * (C₂ + κ * C₂)) * ((1 + KB) * KD))), by positivity, fun P hP => ?_⟩
  have := hP.1
  obtain ⟨X, Y, hXY, hae⟩ := hX P hP
  refine ⟨fun ε a => C₁ * (ε ^ α * (1 + max (X ε a) 0) +
    (layerCoeffX d ε (1 / p.toReal) α γ * max (X ε a) 0 +
      layerCoeffY d ε (1 / p.toReal) γ * max (Y ε a) 0)), fun ε hε0 hε1 => ?_, ?_⟩
  · have hYs := (hXY ε hε0 hε1).2.mono_exponent hs' (twoScaleIntegrabilityExponent_le hs2 hδ)
    refine osBound_twoScale_sum hs' (hXY ε hε0 hε1).1 hYs hC₁ hC₂ hε0 (layerCoeffX_pos hε0 hε1)
      (layerCoeffY_pos hε0 hε1) (correctorSizeFactor_ge hε0 hε1) ?_
    have hrB := hrateB ε hε0 hε1
    have hB0 := boundaryLayerRate_nonneg (d := d) (p := p) (α := α) (β := min α (1 / 2)) hε0
    have e2 : 0 ≤ KB * (ε ^ α * correctorSizeFactor d ε) := by
      have := correctorSizeFactor_nonneg (d := d) (ε := ε)
      have := Real.rpow_pos_of_pos hε0 α
      positivity
    have g1 := mul_le_mul_of_nonneg_left (hrateD ε hε0 hε1) (by positivity : (0 : ℝ) ≤ 1 + KB)
    linarith
  · have hsym := homogenizedMatrix_symmetric_elliptic hΛ hP
    filter_upwards [hae] with a ⟨D, hD⟩
    refine ⟨D, fun ε hε0 hε1 u Du D2u hu hu2 uε gε hH01 hdiv Dw hDw => ?_⟩
    obtain ⟨hV, hX1, -, hX2⟩ := hD ε hε0 hε1
    have hm1 : 0 ≤ max (X ε a) 0 := le_max_right _ _
    have hm2 : 0 ≤ max (Y ε a) 0 := le_max_right _ _
    have hcX := layerCoeffX_pos (d := d) (t := 1 / p.toReal) (α := α) (γ := γ) hε0 hε1
    have hcY := layerCoeffY_pos (d := d) (t := 1 / p.toReal) (γ := γ) hε0 hε1
    have hεα : 0 < ε ^ α := Real.rpow_pos_of_pos hε0 α
    have hY : dirichletTwoScaleX U ε p α γ D.φ D.Dφ D.S ≤
        ENNReal.ofReal (ε ^ α * (1 + max (X ε a) 0) +
          (layerCoeffX d ε (1 / p.toReal) α γ * max (X ε a) 0 +
            layerCoeffY d ε (1 / p.toReal) γ * max (Y ε a) 0)) := by
      unfold dirichletTwoScaleX boundaryLayerZ
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hεα.le,
        ENNReal.ofReal_add zero_le_one hm1, ENNReal.ofReal_one]
      gcongr
      · exact hV.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      · exact boundaryLayerBound_le_ofReal hε0 hε1 hm1 hm2
          (hX1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
          (hX2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    calc _ ≤ ENNReal.ofReal C₁ * dirichletTwoScaleX U ε p α γ D.φ D.Dφ D.S *
          sobolevOnePlusNorm α p u Du D2u :=
          hdet a (homogenizedMatrix P) hsym.1 hsym.2 D ε hε0 hε1 u Du D2u hu hu2 uε gε hH01
            hdiv Dw hDw
      _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal (ε ^ α * (1 + max (X ε a) 0) +
            (layerCoeffX d ε (1 / p.toReal) α γ * max (X ε a) 0 +
              layerCoeffY d ε (1 / p.toReal) γ * max (Y ε a) 0)) *
            sobolevOnePlusNorm α p u Du D2u := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul hC₁.le]

/-- **Theorem 6.15**, the printed form (6.57) with (6.37), at fixed `d ≥ 2`, `Λ ≥ 1`, from the
deterministic form and the stochastic input: `X_ε = C (ε^α (1 + X_{ε,p}(U)) + Z^S_ε)`
(`neumannTwoScaleX`), with `Z^S_ε` the bound of Lemma 6.13 for the flux layer norm and
`1 + X²_ε` at `β = α ∧ 1/2 = α`; the rates are those of (6.37). -/
theorem theorem615RandomAt_of_section63StochasticInputAt {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (h : section63StochasticInputAt d Λ) : theorem615RandomAt d Λ := by
  obtain ⟨δ, hδ, hin⟩ := h
  refine ⟨δ, hδ, fun s α p hs0 hs2 hα hα2 hp U hU hUb => ?_⟩
  obtain ⟨hβ2, hβ⟩ := min_half_lt (α := α) hp
  obtain ⟨γ, hγ0, hγp, hγα, KB, hKB, hrateB⟩ :=
    exists_boundaryLayer_rate (d := d) hp hα hβ2 hβ
  obtain ⟨KD, hKD, hrateD⟩ := exists_dirichlet_rate (d := d) (α := α) hp
  obtain ⟨C₁, hC₁, hdet⟩ := theorem_6_15 d Λ α γ p hd hα hα2 hp hγ0 hγp hγα U hU hUb
  obtain ⟨C₂, hC₂, hX⟩ := hin s p hs0 hs2 hp U hU hUb
  set s' := twoScaleIntegrabilityExponent d s δ
  have hs' : 0 < s' := twoScaleIntegrabilityExponent_pos hs0 hδ
  set κ := (2 * Real.exp 1 - 1) ^ s'⁻¹
  have hκ : 0 < κ := Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp 1]) _
  have h2s : 0 < (2 : ℝ) ^ s'⁻¹ := Real.rpow_pos_of_pos two_pos _
  have hm0 : 0 < min 1 (Real.sqrt (Real.log 2)) :=
    lt_min one_pos (Real.sqrt_pos.2 (Real.log_pos one_lt_two))
  have hl : 0 < Real.log 2 ^ s'⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  set CB : ℝ := 2 * 2 ^ s'⁻¹ * (1 / Real.log 2 ^ s'⁻¹ + κ * C₂) with hCB
  refine ⟨C₁ * (2 * 2 ^ s'⁻¹ * ((2 * 2 ^ s'⁻¹ *
    (1 / Real.log 2 ^ s'⁻¹ / min 1 (Real.sqrt (Real.log 2)) + C₂) +
      2 * 2 ^ s'⁻¹ * (C₂ + CB)) * ((1 + KB) * KD))), by positivity, fun P hP => ?_⟩
  have := hP.1
  obtain ⟨X, Y, hXY, hae⟩ := hX P hP
  refine ⟨fun ε a => C₁ * (ε ^ α * (1 + max (X ε a) 0) +
    (layerCoeffX d ε (1 / p.toReal) α γ * max (X ε a) 0 +
      layerCoeffY d ε (1 / p.toReal) γ * max (1 + max (Y ε a) 0) 0)), fun ε hε0 hε1 => ?_, ?_⟩
  · have hYs := (hXY ε hε0 hε1).2.mono_exponent hs' (twoScaleIntegrabilityExponent_le hs2 hδ)
    have hc := osBound_of_le_const (P := P) (X := fun _ => (1 : ℝ)) measurable_const hs' one_pos
      (Filter.Eventually.of_forall fun _ => le_rfl)
    have hB : OsBound P (fun a => 1 + max (Y ε a) 0) s' CB :=
      osBound_add_two hc (osBound_posPart hYs)
    refine osBound_twoScale_sum hs' (hXY ε hε0 hε1).1 hB hC₁ hC₂ hε0 (layerCoeffX_pos hε0 hε1)
      (layerCoeffY_pos hε0 hε1) (correctorSizeFactor_ge hε0 hε1) ?_
    have hrB := hrateB ε hε0 hε1
    have hB0 := boundaryLayerRate_nonneg (d := d) (p := p) (α := α) (β := min α (1 / 2)) hε0
    have e2 : 0 ≤ KB * (ε ^ α * correctorSizeFactor d ε) := by
      have := correctorSizeFactor_nonneg (d := d) (ε := ε)
      have := Real.rpow_pos_of_pos hε0 α
      positivity
    have g1 := mul_le_mul_of_nonneg_left (hrateD ε hε0 hε1) (by positivity : (0 : ℝ) ≤ 1 + KB)
    linarith
  · have hsym := homogenizedMatrix_symmetric_elliptic hΛ hP
    filter_upwards [hae] with a ⟨D, hD⟩
    refine ⟨D, fun ε hε0 hε1 u Du hu uε gε hH1 hweak Dw hDw => ?_⟩
    obtain ⟨hV, -, hXS, hX2⟩ := hD ε hε0 hε1
    have hm1 : 0 ≤ max (X ε a) 0 := le_max_right _ _
    have hm2 : 0 ≤ max (1 + max (Y ε a) 0) 0 := le_max_right _ _
    have hcX := layerCoeffX_pos (d := d) (t := 1 / p.toReal) (α := α) (γ := γ) hε0 hε1
    have hcY := layerCoeffY_pos (d := d) (t := 1 / p.toReal) (γ := γ) hε0 hε1
    have hεα : 0 < ε ^ α := Real.rpow_pos_of_pos hε0 α
    have hB : 1 + boundaryLayerCorrectorGradX U ε p D.Dφ ≤
        ENNReal.ofReal (max (1 + max (Y ε a) 0) 0) := by
      calc 1 + boundaryLayerCorrectorGradX U ε p D.Dφ ≤ 1 + ENNReal.ofReal (max (Y ε a) 0) :=
            add_le_add_right (hX2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) 1
        _ = ENNReal.ofReal (1 + max (Y ε a) 0) := by
            rw [ENNReal.ofReal_add zero_le_one (le_max_right _ _), ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal (max (1 + max (Y ε a) 0) 0) :=
            ENNReal.ofReal_le_ofReal (le_max_left _ _)
    have hY : neumannTwoScaleX U ε p α γ D.φ D.Dφ D.S ≤
        ENNReal.ofReal (ε ^ α * (1 + max (X ε a) 0) +
          (layerCoeffX d ε (1 / p.toReal) α γ * max (X ε a) 0 +
            layerCoeffY d ε (1 / p.toReal) γ * max (1 + max (Y ε a) 0) 0)) := by
      unfold neumannTwoScaleX
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hεα.le,
        ENNReal.ofReal_add zero_le_one hm1, ENNReal.ofReal_one]
      gcongr
      · exact hV.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
      · exact boundaryLayerBound_le_ofReal hε0 hε1 hm1 hm2
          (hXS.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) hB
    calc _ ≤ ENNReal.ofReal C₁ * neumannTwoScaleX U ε p α γ D.φ D.Dφ D.S *
          sobolevOnePlusNorm α p u Du (fun _ _ => 0) :=
          hdet a (homogenizedMatrix P) hsym.1 hsym.2 D ε hε0 hε1 u Du hu uε gε hH1 hweak Dw hDw
      _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal (ε ^ α * (1 + max (X ε a) 0) +
            (layerCoeffX d ε (1 / p.toReal) α γ * max (X ε a) 0 +
              layerCoeffY d ε (1 / p.toReal) γ * max (1 + max (Y ε a) 0) 0)) *
            sobolevOnePlusNorm α p u Du (fun _ _ => 0) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul hC₁.le]

/-! ## The statements -/

/-- **Lemma 6.13** as printed (`lemma_6_13_random_statement`), from the stochastic input of
Section 6.3. -/
theorem lemma_6_13_random_of_stochastic_input (h : section_6_3_stochastic_input_statement) :
    lemma_6_13_random_statement := fun d Λ hd hΛ =>
  lemma613RandomAt_of_section63StochasticInputAt hd (h d Λ hd hΛ)

/-- **Theorem 6.11** as printed (`theorem_6_11_random_statement`), from the stochastic input of
Section 6.3. -/
theorem theorem_6_11_random_of_stochastic_input (h : section_6_3_stochastic_input_statement) :
    theorem_6_11_random_statement := fun d Λ hd hΛ =>
  theorem611RandomAt_of_section63StochasticInputAt hd hΛ (h d Λ hd hΛ)

/-- **Theorem 6.15** as printed (`theorem_6_15_random_statement`), from the stochastic input of
Section 6.3. -/
theorem theorem_6_15_random_of_stochastic_input (h : section_6_3_stochastic_input_statement) :
    theorem_6_15_random_statement := fun d Λ hd hΛ =>
  theorem615RandomAt_of_section63StochasticInputAt hd hΛ (h d Λ hd hΛ)

end QSH
