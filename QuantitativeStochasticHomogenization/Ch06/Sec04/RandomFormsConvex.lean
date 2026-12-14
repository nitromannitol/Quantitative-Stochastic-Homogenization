import QuantitativeStochasticHomogenization.Ch06.Sec04.RandomForms
import QuantitativeStochasticHomogenization.Ch06.Sec04.DualRegularityConvex
import QuantitativeStochasticHomogenization.AppB.C11Lipschitz

/-!
# Section 6.4: the printed forms of Proposition 6.19 and Theorem 6.17 from the stochastic input

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.4, the bounds (6.70)-(6.71) of Proposition 6.19 and (6.59)-(6.60) of
Theorem 6.17.

For `d ≥ 2` and `Λ ≥ 1`, the printed (random) forms at `(d, Λ)` follow from the deterministic
forms `proposition_6_19`, `theorem_6_17` and the stochastic input of Section 6.4 at `(d, Λ)`:

* `proposition619RandomAt_of_section64StochasticInputAt`: `X_ε = R(ε)^{1/2} Y_{3R(ε),ε} Z_ε`
  (AKM 16995-17012), a product, `O_{s/2}` resp. `O_{1+δ}` by `OsBound.mul`; `Y_{3R(ε),ε}` at the
  dual exponents is `O(1)` by the calculus of Proposition 6.18 (`RandomForms.lean`) and `Z_ε` has
  the rate of (6.44) run with `β₁₃ = max(β - 1/2, b₀)` in (6.43) (`solutionBeta`);
* `theorem617RandomAt_of_section64StochasticInputAt`: `X_ε = ε^α (1 + X_{ε,p}(U))` plus the
  random variable of Proposition 6.19 at `β = α`, a sum (AKM 17057-17127).

The `∀ d` statements follow (`proposition_6_19_random_of_stochastic_input`,
`theorem_6_17_random_of_stochastic_input`).
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

open Sec64Random

/-! ## The forms at fixed `(d, Λ)` -/

/-- The body of `proposition_6_19_random_statement` at `(d, Λ)`. -/
def proposition619RandomAt (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
  ∀ (s α β : ℝ) (p : ℝ≥0∞), 0 < s → s < 2 → 0 < α → α ≤ 1 → 2 < p → 0 < β → β ≤ 1 →
    β < 1 + α - 1 / p.toReal →
  ∀ U : Set (Vec d), Bornology.IsBounded U → IsConvexOrC11Domain U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X : ℝ → CoefficientField d Λ → ℝ,
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (X ε) (productIntegrabilityExponent d s δ)
        (C * boundaryLayerSolutionRate d p α β ε)) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ p u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
    ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
    ∀ (vε : Vec d → ℝ) (gv : Vec d → Vec d),
    H01 U (fun x => vε x - (twoScaleExpansion ε u Du D.φ x - u x))
      (fun x => gv x - (Dw x - Du x)) →
    HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gv x)) (fun _ => 0) →
      eLpNorm vε 2 (volume.restrict U) +
          eLpNorm (fun x => boundaryWeight U ε x * euclideanNorm (gv x)) 2 (volume.restrict U) ≤
        ENNReal.ofReal (X ε a) * sobolevOnePlusNorm α p u Du D2u

/-- The body of `theorem_6_17_random_statement` at `(d, Λ)`. -/
def theorem617RandomAt (d : ℕ) (Λ : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
  ∀ (s α : ℝ) (p : ℝ≥0∞), 0 < s → s < 2 → 0 < α → α ≤ 1 → 2 < p →
  ∀ U : Set (Vec d), Bornology.IsBounded U → IsConvexOrC11Domain U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X : ℝ → CoefficientField d Λ → ℝ,
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      OsBound P (X ε) (productIntegrabilityExponent d s δ)
        (C * ε ^ α * correctorSizeFactor d ε)) ∧
    ∀ᵐ a ∂P, ∃ D : CorrectorData a (homogenizedMatrix P), ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
    IsW1p Set.univ p u Du → (α = 1 → ∀ k : Fin d, IsW1p Set.univ p (fun x => Du x k) (D2u k)) →
    ∀ (uε : Vec d → ℝ) (gε : Vec d → Vec d),
    H01 U (fun x => uε x - u x) (fun x => gε x - Du x) →
    HasWeakDivergence U
      (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - (homogenizedMatrix P).mulVec (Du x)) (fun _ => 0) →
    eLpNorm (fun x => uε x - u x) 2 (volume.restrict U) ≤
        ENNReal.ofReal (X ε a) * sobolevOnePlusNorm α p u Du D2u ∧
      ∀ Dw : Vec d → Vec d, HasWeakGradient U (twoScaleExpansion ε u Du D.φ) Dw →
        eLpNorm (fun x => boundaryWeight U ε x * euclideanNorm (gε x - Dw x)) 2
            (volume.restrict U) ≤
          ENNReal.ofReal (X ε a) * sobolevOnePlusNorm α p u Du D2u

theorem proposition_6_19_random_statement_iff_forall :
    proposition_6_19_random_statement ↔
      ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → proposition619RandomAt d Λ :=
  Iff.rfl

theorem theorem_6_17_random_statement_iff_forall :
    theorem_6_17_random_statement ↔
      ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → theorem617RandomAt d Λ :=
  Iff.rfl

variable {d : ℕ}

/-! ## Exponents and rates -/

/-- The exponent of a product of two variables of Section 6.3 is half theirs. -/
private theorem productIntegrabilityExponent_half {s δ : ℝ} :
    productIntegrabilityExponent d s (δ / 2) = twoScaleIntegrabilityExponent d s δ / 2 := by
  unfold productIntegrabilityExponent twoScaleIntegrabilityExponent
  split_ifs <;> ring

/-- **The `β` of Lemma 6.13 in Proposition 6.19**: "By Lemma 6.13 and (6.63)" (AKM 16998) needs
`R(ε)^{1/2} Z_ε = O(ε^β ...)`, that is Lemma 6.13 at some `β₁₃` in (6.43) with `1/2 + β₁₃ ≥ β`;
the print leaves it implicit, and `β₁₃ = max(β - 1/2, b₀)`, `b₀ = 1/4 ∧ (1/2 + α - 1/p)/2`, is in
(6.43) (lc-chk3 coord-check-wcR4-form.md (a′)); `ip = 1/p`. -/
private def solutionBeta (ip α β : ℝ) : ℝ := max (β - 1 / 2) (min (1 / 4) ((1 / 2 + α - ip) / 2))

/-- `solutionBeta` is in (6.43): `0 < β₁₃ ≤ 1/2` and `β₁₃ < 1/2 + α - 1/p`. -/
private theorem solutionBeta_mem {ip α β : ℝ} (hip : ip < 1 / 2) (hα : 0 < α) (hβ1 : β ≤ 1)
    (hβ : β < 1 + α - ip) :
    0 < solutionBeta ip α β ∧ solutionBeta ip α β ≤ 1 / 2 ∧
      solutionBeta ip α β < 1 / 2 + α - ip := by
  have h4 : 0 < min (1 / 4 : ℝ) ((1 / 2 + α - ip) / 2) := lt_min (by norm_num) (by linarith)
  refine ⟨lt_of_lt_of_le h4 (le_max_right _ _), max_le (by linarith)
    ((min_le_left _ _).trans (by norm_num)), max_lt (by linarith)
    (lt_of_le_of_lt (min_le_right _ _) (by linarith))⟩

/-- With `β₁₃ ≥ β - 1/2` (Proposition 6.19), `R(ε)^{1/2} R(ε)^{1/2 + γ - 1/p} ≤ C ε^β`. -/
private theorem layerGamma_solution {ip α β b : ℝ} (hβ : β < 1 + α - ip) (hβ1 : β ≤ 1)
    (hb : β - 1 / 2 ≤ b) :
    β ≤ 1 + layerGamma ip α b - ip ∧ (¬ ip < α → β < 1 + layerGamma ip α b - ip) := by
  unfold layerGamma
  split_ifs with h
  · exact ⟨by linarith, fun h' => absurd h h'⟩
  · have h' := not_lt.1 h
    have h1 := le_max_right 0 (α - (1 / 2 + α - ip - b) / 3)
    exact ⟨by linarith, fun _ => by linarith⟩

open RandomRateCalculus in
/-- **The rate of Proposition 6.19**: with the exponent of Lemma 6.13 run with `solutionBeta`,
`R(ε)^{1/2}` times the coefficients of `Z_ε` is `O(boundaryLayerSolutionRate)`. -/
private theorem exists_boundaryLayerSolution_rate {p : ℝ≥0∞} {ip α β : ℝ}
    (hip : 1 / p.toReal = ip) (hip0 : 0 ≤ ip) (hip2 : ip < 1 / 2) (hα : 0 < α) (hβ1 : β ≤ 1)
    (hβ : β < 1 + α - ip) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      Real.sqrt (boundaryLayerWidth d ε) *
          (layerCoeffX d ε ip α (layerGamma ip α (solutionBeta ip α β)) *
              correctorSizeFactor d ε +
            layerCoeffY d ε ip (layerGamma ip α (solutionBeta ip α β))) ≤
        K * boundaryLayerSolutionRate d p α β ε := by
  obtain ⟨hγ1, hγ2⟩ := layerGamma_solution (ip := ip) (α := α) (b := solutionBeta ip α β) hβ hβ1
    (le_max_left _ _)
  have hγ0 := (layerGamma_admissible hip0 hα (solutionBeta_mem hip2 hα hβ1 hβ).2.2).1
  generalize hγ : layerGamma ip α (solutionBeta ip α β) = γ at hγ1 hγ2 hγ0 ⊢
  -- `R^{1/2} (c_X |log ε|^{1/2} + c_Y)` is a sum of two monomials
  have hsplit : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      Real.sqrt (boundaryLayerWidth d ε) *
          (layerCoeffX d ε ip α γ * correctorSizeFactor d ε + layerCoeffY d ε ip γ) =
        logMonomial ε (1 + α - ip) ((layerLogExponent d / 2) * (2 - ip)) +
          2 * logMonomial ε (1 + γ - ip) ((layerLogExponent d / 2) * (1 + γ - ip)) := by
    intro ε h0 h1
    have hL := abs_log_pos h0 h1
    have eA : Real.sqrt (boundaryLayerWidth d ε) * (boundaryLayerWidth d ε ^ (1 / 2 : ℝ) *
        ε ^ α * boundaryLayerWidth d ε ^ (-ip) * correctorSizeFactor d ε) =
        logMonomial ε (1 + α - ip) ((layerLogExponent d / 2) * (2 - ip)) := by
      simp only [Real.sqrt_eq_rpow, boundaryLayerWidth_rpow_eq h0, rpow_eq_logMonomial ε,
        correctorSizeFactor_eq_logMonomial (d := d) ε, logMonomial_mul h0 hL]
      exact logMonomial_congr (by ring) (by ring)
    have eB : Real.sqrt (boundaryLayerWidth d ε) *
        (boundaryLayerWidth d ε ^ ((1 / 2 : ℝ) + γ - ip) * (ε / boundaryLayerWidth d ε) *
          correctorSizeFactor d ε) =
        logMonomial ε (1 + γ - ip) ((layerLogExponent d / 2) * (1 + γ - ip)) := by
      simp only [Real.sqrt_eq_rpow, div_boundaryLayerWidth_eq h0 hL,
        boundaryLayerWidth_rpow_eq h0, correctorSizeFactor_eq_logMonomial (d := d) ε,
        logMonomial_mul h0 hL]
      exact logMonomial_congr (by ring) (by ring)
    have eC : Real.sqrt (boundaryLayerWidth d ε) *
        boundaryLayerWidth d ε ^ ((1 / 2 : ℝ) + γ - ip) =
        logMonomial ε (1 + γ - ip) ((layerLogExponent d / 2) * (1 + γ - ip)) := by
      simp only [Real.sqrt_eq_rpow, boundaryLayerWidth_rpow_eq h0, logMonomial_mul h0 hL]
      exact logMonomial_congr (by ring) (by ring)
    unfold layerCoeffX layerCoeffY
    calc _ = Real.sqrt (boundaryLayerWidth d ε) * (boundaryLayerWidth d ε ^ (1 / 2 : ℝ) *
            ε ^ α * boundaryLayerWidth d ε ^ (-ip) * correctorSizeFactor d ε) +
          Real.sqrt (boundaryLayerWidth d ε) *
            (boundaryLayerWidth d ε ^ ((1 / 2 : ℝ) + γ - ip) * (ε / boundaryLayerWidth d ε) *
              correctorSizeFactor d ε) +
          Real.sqrt (boundaryLayerWidth d ε) *
            boundaryLayerWidth d ε ^ ((1 / 2 : ℝ) + γ - ip) := by ring
      _ = _ := by rw [eA, eB, eC]; ring
  -- the rate as a monomial, and the two comparisons
  have key : ∃ e' b' : ℝ, (∀ ε, boundaryLayerSolutionRate d p α β ε = logMonomial ε e' b') ∧
      e' ≤ 1 + α - ip ∧ (1 + α - ip = e' → (layerLogExponent d / 2) * (2 - ip) ≤ b') ∧
      e' ≤ 1 + γ - ip ∧ (1 + γ - ip = e' → (layerLogExponent d / 2) * (1 + γ - ip) ≤ b') := by
    by_cases hd : d = 2
    · have hl : layerLogExponent d / 2 = 1 / 2 := by rw [layerLogExponent, ite_eq_left hd]
      by_cases hpa : ip < α
      · have hγe : γ = ip := by rw [← hγ, layerGamma, ite_eq_left hpa]
        refine ⟨1, 1 / 2, fun ε => ?_, by linarith, fun h => by exfalso; linarith,
          by rw [hγe]; linarith, fun _ => by rw [hl, hγe]; linarith⟩
        unfold boundaryLayerSolutionRate
        rw [hip, ite_eq_left hd, ite_eq_left hpa, logMonomial, Real.rpow_one, Real.sqrt_eq_rpow]
      · refine ⟨β, 1 / 4, fun ε => ?_, by linarith, fun h => by exfalso; linarith,
          (hγ2 hpa).le, fun h => by exfalso; linarith [hγ2 hpa]⟩
        unfold boundaryLayerSolutionRate
        rw [hip, ite_eq_left hd, ite_eq_right hpa]
        rfl
    · have hl : layerLogExponent d / 2 = 0 := by rw [layerLogExponent, ite_eq_right hd, zero_div]
      refine ⟨β, 0, fun ε => ?_, by linarith, fun h => by exfalso; linarith,
        hγ1, fun _ => by rw [hl, zero_mul]⟩
      unfold boundaryLayerSolutionRate
      rw [ite_eq_right hd, rpow_eq_logMonomial]
  obtain ⟨e', b', hrate, hA, hA', hB, hB'⟩ := key
  obtain ⟨K₁, hK₁, h₁⟩ := exists_logMonomial_le hA hA'
  obtain ⟨K₂, hK₂, h₂⟩ := exists_logMonomial_le hB hB'
  refine ⟨K₁ + 2 * K₂, by positivity, fun ε h0 h1 => ?_⟩
  rw [hsplit ε h0 h1, hrate ε]
  have b1 := h₁ ε h0 h1
  have b2 := h₂ ε h0 h1
  linarith

/-- **The rate of Theorem 6.17**: the rate of Proposition 6.19 at `β = α` is `O(ε^α |log ε|^{1/2})`
(`d = 2`), `O(ε^α)` (`d > 2`). -/
private theorem exists_optimalError_rate {p : ℝ≥0∞} {ip α : ℝ} (hip : 1 / p.toReal = ip)
    (hα1 : α ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      boundaryLayerSolutionRate d p α α ε ≤ K * (ε ^ α * correctorSizeFactor d ε) := by
  have hcs : ∀ ε, ε ^ α * correctorSizeFactor d ε = logMonomial ε α (layerLogExponent d / 2) :=
    fun ε => by rw [correctorSizeFactor_eq]; rfl
  have key : ∃ e b : ℝ, (∀ ε, boundaryLayerSolutionRate d p α α ε = logMonomial ε e b) ∧
      α ≤ e ∧ (e = α → b ≤ layerLogExponent d / 2) := by
    by_cases hd : d = 2
    · have hl : layerLogExponent d / 2 = 1 / 2 := by rw [layerLogExponent, ite_eq_left hd]
      by_cases hpa : ip < α
      · refine ⟨1, 1 / 2, fun ε => ?_, hα1, fun _ => by rw [hl]⟩
        unfold boundaryLayerSolutionRate
        rw [hip, ite_eq_left hd, ite_eq_left hpa, logMonomial, Real.rpow_one, Real.sqrt_eq_rpow]
      · refine ⟨α, 1 / 4, fun ε => ?_, le_rfl, fun _ => by rw [hl]; norm_num⟩
        unfold boundaryLayerSolutionRate
        rw [hip, ite_eq_left hd, ite_eq_right hpa]
        rfl
    · have hl : layerLogExponent d / 2 = 0 := by rw [layerLogExponent, ite_eq_right hd, zero_div]
      refine ⟨α, 0, fun ε => ?_, le_rfl, fun _ => by rw [hl]⟩
      unfold boundaryLayerSolutionRate
      rw [ite_eq_right hd, rpow_eq_logMonomial]
  obtain ⟨e, b, hrate, he, hb⟩ := key
  obtain ⟨K, hK, h⟩ := exists_logMonomial_le he hb
  exact ⟨K, hK, fun ε h0 h1 => by rw [hrate ε, hcs ε]; exact h ε h0 h1⟩

/-! ## The majorants of the random variables -/

open RandomRateCalculus in
/-- The majorant of `boundaryLayerSolutionX` (Proposition 6.19): the dual problem at
`p₁ = dualProblemExponent d`, `α₁ = 3/4`, `γ₁ = 1/p₁`. -/
private def solutionMajorant (d : ℕ) (ε ip α γ x₁ y₁ yq₁ x y : ℝ) : ℝ :=
  Real.sqrt (boundaryLayerWidth d ε) *
    (layerYMajorant d ε (1 / (dualProblemExponent d).toReal) (3 / 4)
        (1 / (dualProblemExponent d).toReal) x₁ y₁ yq₁ *
      (layerCoeffX d ε ip α γ * x + layerCoeffY d ε ip γ * y))

open RandomRateCalculus in
private theorem boundaryLayerSolutionX_le {U : Set (Vec d)} {ε : ℝ} {p : ℝ≥0∞} {α γ : ℝ}
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} {S : Vec d → Vec d → Mat d}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) {x₁ y₁ yq₁ x y : ℝ} (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁)
    (hyq₁ : 0 ≤ yq₁) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hT₁ : twoScaleXOn U ε (dualProblemExponent d) φ S ≤ ENNReal.ofReal x₁)
    (h1₁ : boundaryLayerCorrectorX U ε (dualProblemExponent d) φ ≤ ENNReal.ofReal x₁)
    (h2₁ : boundaryLayerCorrectorGradX U ε (dualProblemExponent d) Dφ ≤ ENNReal.ofReal y₁)
    (h3₁ : layerCorrectorGradX U (2 * (3 * boundaryLayerWidth d ε)) ε
      ((dualProblemExponent d + 2) / 2) Dφ ≤ ENNReal.ofReal yq₁)
    (h4₁ : layerCorrectorX U (2 * (3 * boundaryLayerWidth d ε)) ε (dualProblemExponent d) φ ≤
      ENNReal.ofReal x₁)
    (h1 : boundaryLayerCorrectorX U ε p φ ≤ ENNReal.ofReal x)
    (h2 : boundaryLayerCorrectorGradX U ε p Dφ ≤ ENNReal.ofReal y) :
    boundaryLayerSolutionX U ε p α γ φ Dφ S ≤
      ENNReal.ofReal (solutionMajorant d ε (1 / p.toReal) α γ x₁ y₁ yq₁ x y) := by
  have hY := dirichletLayerY_le (r := 3 * boundaryLayerWidth d ε) (α := 3 / 4)
    (γ := 1 / (dualProblemExponent d).toReal) hε hε2 hx₁ hy₁ hyq₁ hT₁ h1₁ h2₁ h3₁ h4₁
  have hZ := boundaryLayerBound_le_ofReal (d := d) (p := p) (α := α) (γ := γ) hε hε2 hx hy h1 h2
  have hM := layerYMajorant_nonneg (d := d) (ip := 1 / (dualProblemExponent d).toReal)
    (α := 3 / 4) (γ := 1 / (dualProblemExponent d).toReal) hε hε2 hx₁ hy₁ hyq₁
  unfold boundaryLayerSolutionX boundaryLayerZ solutionMajorant
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul hM, mul_assoc]
  gcongr

private theorem optimalErrorX_le {U : Set (Vec d)} {ε : ℝ} {p : ℝ≥0∞} {α γ : ℝ}
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} {S : Vec d → Vec d → Mat d}
    (hε : 0 < ε) {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m)
    (hT : twoScaleXOn U ε p φ S ≤ ENNReal.ofReal x)
    (hS : boundaryLayerSolutionX U ε p α γ φ Dφ S ≤ ENNReal.ofReal m) :
    optimalErrorX U ε p α γ φ Dφ S ≤ ENNReal.ofReal (ε ^ α * (1 + x) + m) := by
  have hεα := Real.rpow_pos_of_pos hε α
  unfold optimalErrorX
  rw [ENNReal.ofReal_add (by positivity) hm, ENNReal.ofReal_mul hεα.le,
    ENNReal.ofReal_add zero_le_one hx, ENNReal.ofReal_one]
  gcongr

/-! ## The stochastic bounds of the majorants -/

section Assembly

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

open RandomRateCalculus in
/-- **(6.44) for the majorant**: `c_X X₊ + c_Y Y₊ ≤ O_t(C (c_X |log ε|^{1/2} + c_Y))`. -/
private theorem osBound_layerZMajorant {t δ ε ip α γ Cp : ℝ} {X Y : Ω → ℝ} (ht : 0 < t)
    (htδ : t ≤ 2 + δ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hX : OsBound P X t (Cp * correctorSizeFactor d ε)) (hY : OsBound P Y (2 + δ) Cp) :
    OsBound P (fun ω => layerCoeffX d ε ip α γ * max (X ω) 0 +
        layerCoeffY d ε ip γ * max (Y ω) 0) t
      (2 * 2 ^ t⁻¹ * ((2 * Real.exp 1 - 1) ^ t⁻¹ * Cp) *
        (layerCoeffX d ε ip α γ * correctorSizeFactor d ε + layerCoeffY d ε ip γ)) := by
  have hCp := hY.scale_pos
  have hcX := layerCoeffX_pos (d := d) (t := ip) (α := α) (γ := γ) hε hε2
  have hcY := layerCoeffY_pos (d := d) (t := ip) (γ := γ) hε hε2
  have hcs := correctorSizeFactor_nonneg (d := d) (ε := ε)
  have hκ : 1 ≤ (2 * Real.exp 1 - 1) ^ t⁻¹ :=
    Real.one_le_rpow (by linarith [Real.add_one_le_exp (1 : ℝ)]) (inv_nonneg.2 ht.le)
  have h2 : 0 < (2 : ℝ) ^ t⁻¹ := Real.rpow_pos_of_pos two_pos _
  refine (osBound_linear hX (hY.mono_exponent ht htδ) hcX hcY).mono_scale ?_
  have k := mul_le_mul_of_nonneg_left hκ
    (mul_nonneg (mul_nonneg hCp.le hcX.le) hcs)
  have key : layerCoeffX d ε ip α γ * (Cp * correctorSizeFactor d ε) +
      layerCoeffY d ε ip γ * ((2 * Real.exp 1 - 1) ^ t⁻¹ * Cp) ≤
      (2 * Real.exp 1 - 1) ^ t⁻¹ * Cp *
        (layerCoeffX d ε ip α γ * correctorSizeFactor d ε + layerCoeffY d ε ip γ) := by
    linarith
  calc _ ≤ 2 * 2 ^ t⁻¹ * ((2 * Real.exp 1 - 1) ^ t⁻¹ * Cp *
        (layerCoeffX d ε ip α γ * correctorSizeFactor d ε + layerCoeffY d ε ip γ)) := by
        gcongr
    _ = _ := by ring

open RandomRateCalculus in
/-- **(6.71) for the majorant**: the product `R(ε)^{1/2} Ŷ_{3R(ε),ε} Ẑ_ε` is
`O_{t/2}(C R(ε)^{1/2} (c_X |log ε|^{1/2} + c_Y))`, `Ŷ` at the dual exponents being `O_t(C)`. -/
private theorem osBound_solutionMajorant {t δ ε ip α γ Cp Cp₁ Cq₁ K₁ : ℝ}
    {X Y X₁ Y₁ Yq₁ : Ω → ℝ} (ht : 0 < t) (htδ : t ≤ 2 + δ) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    (hX : OsBound P X t (Cp * correctorSizeFactor d ε))
    (hY : OsBound P Y (2 + δ) Cp) (hX₁ : OsBound P X₁ t (Cp₁ * correctorSizeFactor d ε))
    (hY₁ : OsBound P Y₁ (2 + δ) Cp₁) (hYq₁ : OsBound P Yq₁ (2 + δ) Cq₁)
    (hrate₁ : ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      boundaryLayerWidth d ε ^ (-min (3 / 4 : ℝ) (1 / 2)) * ε ^ (3 / 4 : ℝ) ≤
          K₁ * dirichletLayerRate d (3 / 4) ε ∧
      boundaryLayerWidth d ε ^ (-min (3 / 4 : ℝ) (1 / 2)) * ε ^ (3 / 4 : ℝ) *
          correctorSizeFactor d ε ≤ K₁ * dirichletLayerRate d (3 / 4) ε ∧
      boundaryLayerWidth d ε ^ (-min (3 / 4 : ℝ) (1 / 2)) *
          layerCoeffX d ε (1 / (dualProblemExponent d).toReal) (3 / 4)
            (1 / (dualProblemExponent d).toReal) *
          correctorSizeFactor d ε ≤ K₁ * dirichletLayerRate d (3 / 4) ε ∧
      boundaryLayerWidth d ε ^ (-min (3 / 4 : ℝ) (1 / 2)) *
          layerCoeffY d ε (1 / (dualProblemExponent d).toReal)
            (1 / (dualProblemExponent d).toReal) ≤ K₁ * dirichletLayerRate d (3 / 4) ε ∧
      1 ≤ K₁ * dirichletLayerRate d (3 / 4) ε ∧
      ε ^ min (3 / 4 : ℝ) (1 / 2 - 1 / (dualProblemExponent d).toReal) *
          correctorSizeFactor d ε ≤ K₁ * dirichletLayerRate d (3 / 4) ε) :
    OsBound P (fun ω => solutionMajorant d ε ip α γ (max (X₁ ω) 0) (max (Y₁ ω) 0)
        (max (Yq₁ ω) 0) (max (X ω) 0) (max (Y ω) 0)) (t / 2)
      (layerYScale t Cp₁ Cq₁ K₁ * (2 * 2 ^ t⁻¹ * ((2 * Real.exp 1 - 1) ^ t⁻¹ * Cp)) *
        (Real.sqrt (boundaryLayerWidth d ε) *
          (layerCoeffX d ε ip α γ * correctorSizeFactor d ε + layerCoeffY d ε ip γ))) := by
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hrate₁ ε hε hε2
  rw [dirichletLayerRate_of_half_lt (by norm_num : (1 / 2 : ℝ) < 3 / 4)] at r1 r2 r3 r4 r5 r6
  have hY18 := osBound_layerYMajorant ht htδ hε hε2 hX₁ hY₁ hYq₁ r1 r2 r3 r4 r5 r6
  have hZ := osBound_layerZMajorant (ip := ip) (α := α) (γ := γ) ht htδ hε hε2 hX hY
  have hcX := layerCoeffX_pos (d := d) (t := ip) (α := α) (γ := γ) hε hε2
  have hcY := layerCoeffY_pos (d := d) (t := ip) (γ := γ) hε hε2
  have hR := boundaryLayerWidth_pos (d := d) hε hε2
  have hprod := (hY18.mul hZ
    (fun ω => layerYMajorant_nonneg hε hε2 (le_max_right _ _) (le_max_right _ _)
      (le_max_right _ _))
    (fun ω => by
      have := le_max_right (X ω) 0
      have := le_max_right (Y ω) 0
      positivity)).const_mul (Real.sqrt_pos.2 hR)
  have et : t * t / (t + t) = t / 2 := by
    rw [div_eq_div_iff (by positivity) two_ne_zero]
    ring
  rw [et] at hprod
  unfold solutionMajorant
  exact hprod.mono_scale (le_of_eq (by ring))

end Assembly

/-! ## The printed forms at fixed `(d, Λ)` -/

/-- **Proposition 6.19**, the printed form (6.70)-(6.71) at `(d, Λ)`, from the deterministic
form and the stochastic input: `X_ε` is `C` times the majorant of
`R(ε)^{1/2} Y_{3R(ε),ε} Z_ε` (AKM 16995-17012), with `Y_{3R(ε),ε}` at the dual exponents and
`Z_ε` with the exponent of Lemma 6.13 run with `solutionBeta` (AKM 16998). The exponent is
`O_{s/2}` (`d = 2`) or `O_{1 + δ/2}` (`d > 2`), the product of two `O_s` resp. `O_{2+δ}`
variables (Lemma A.3 (ii)).

The `β` of Lemma 6.13 in "By Lemma 6.13 and (6.63), we see that" (AKM 16998) is left implicit by
the print; it is taken as `max(β - 1/2, b₀)`, `b₀ = 1/4 ∧ (1/2 + α - 1/p)/2`, in (6.43)
(`solutionBeta`, coord-check-wcR4-form.md (a′)). The hypothesis `0 < β` is not used.

Difference of form (DEVIATIONS row "Lemma 6.13, Theorems 6.11, 6.15 (and, with R56, Propositions
6.18, 6.19, Theorem 6.17), printed forms", coord-check-wcR4-form.md (a)): Step 1 of Lemma 6.13
"selecting `σ > 0` such that `β = 1/2 + α - 1/p - 3σ`" (AKM 16433-16436) can give `α - σ ≤ 0`;
the exponent of Lemma 6.14 is clamped at `0` (`layerGamma`).

Difference of form (DEVIATIONS row "Sections 6.3, 6.4, printed forms", coord-check-wcR4-form.md
(b)): the printed random variables are nonnegative (`X_ε`, AKM 16995-17012); the input's
real-valued variables enter through `max (·) 0` (`OsBound.max_zero`, `osBound_linear`). -/
theorem proposition619RandomAt_of_section64StochasticInputAt {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hin : section64StochasticInputAt d Λ) : proposition619RandomAt d Λ := by
  obtain ⟨δ, hδ, hin⟩ := hin
  refine ⟨δ / 2, by positivity, fun s α β p hs0 hs2 hα hα1 hp _ hβ1 hβ U hUb hU => ?_⟩
  have hip0 := one_div_toReal_nonneg p
  have hip2 := one_div_toReal_lt_half hp
  obtain ⟨K, hK, hrate⟩ := exists_boundaryLayerSolution_rate (d := d) rfl hip0 hip2 hα hβ1 hβ
  have hγ := layerGamma_admissible hip0 hα (solutionBeta_mem hip2 hα hβ1 hβ).2.2
  generalize layerGamma (1 / p.toReal) α (solutionBeta (1 / p.toReal) α β) = γ at hγ hrate
  obtain ⟨hγ0, hγp, hγα⟩ := hγ
  obtain ⟨hp₁, -⟩ := dualProblem_exponents_admissible (d := d) (by omega)
  obtain ⟨K₁, hK₁, hrate₁⟩ := exists_dirichletLayer_rate (d := d) (α := 3 / 4)
    (γ := 1 / (dualProblemExponent d).toReal) (one_div_toReal_lt_half hp₁) (by norm_num)
    (by rw [min_eq_right (by norm_num)]; linarith)
  obtain ⟨C₁, hC₁, hdet⟩ := proposition_6_19 d Λ α γ p hd hα hα1 hp hγ0 hγp hγα U hUb hU
  obtain ⟨C, hC, hX⟩ := hin s hs0 hs2 U (isLipschitzDomain_of_isConvexOrC11Domain hUb hU) hUb
  have ht := twoScaleIntegrabilityExponent_pos (d := d) hs0 hδ
  have htδ := twoScaleIntegrabilityExponent_le (d := d) hs2 hδ
  rw [productIntegrabilityExponent_half]
  generalize twoScaleIntegrabilityExponent d s δ = t at ht htδ hX ⊢
  have hq₁ := two_lt_half_add_two hp₁
  have hS := layerYScale_pos (t := t) (hC (dualProblemExponent d))
    (hC ((dualProblemExponent d + 2) / 2)) hK₁
  have h2 : 0 < (2 : ℝ) ^ t⁻¹ := Real.rpow_pos_of_pos two_pos _
  have hκ : 0 < (2 * Real.exp 1 - 1) ^ t⁻¹ :=
    Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  have hCp := hC p
  refine ⟨C₁ * (layerYScale t (C (dualProblemExponent d)) (C ((dualProblemExponent d + 2) / 2))
    K₁ * (2 * 2 ^ t⁻¹ * ((2 * Real.exp 1 - 1) ^ t⁻¹ * C p)) * K), by positivity,
    fun P hP => ?_⟩
  have := hP.1
  obtain ⟨X, Y, hXY, hae⟩ := hX P hP
  refine ⟨fun ε a => C₁ * solutionMajorant d ε (1 / p.toReal) α γ
    (max (X (dualProblemExponent d) ε (2 * (3 * boundaryLayerWidth d ε)) a) 0)
    (max (Y (dualProblemExponent d) ε (2 * (3 * boundaryLayerWidth d ε)) a) 0)
    (max (Y ((dualProblemExponent d + 2) / 2) ε (2 * (3 * boundaryLayerWidth d ε)) a) 0)
    (max (X p ε (boundaryLayerWidth d ε) a) 0) (max (Y p ε (boundaryLayerWidth d ε) a) 0),
    fun ε hε0 hε1 => ?_, ?_⟩
  · have hR := boundaryLayerWidth_pos (d := d) hε0 hε1
    have h6R : boundaryLayerWidth d ε ≤ 2 * (3 * boundaryLayerWidth d ε) := by linarith
    obtain ⟨hX₁, hY₁⟩ := hXY (dualProblemExponent d) hp₁ ε _ hε0 hε1 h6R
    have hYq₁ := (hXY ((dualProblemExponent d + 2) / 2) hq₁ ε _ hε0 hε1 h6R).2
    obtain ⟨hXp, hYp⟩ := hXY p hp ε _ hε0 hε1 le_rfl
    have h := (osBound_solutionMajorant (ip := 1 / p.toReal) (α := α) (γ := γ) ht htδ hε0 hε1
      hXp hYp hX₁ hY₁ hYq₁ hrate₁).const_mul hC₁
    refine h.mono_scale ?_
    have hr := hrate ε hε0 hε1
    calc _ ≤ C₁ * (layerYScale t (C (dualProblemExponent d))
          (C ((dualProblemExponent d + 2) / 2)) K₁ *
            (2 * 2 ^ t⁻¹ * ((2 * Real.exp 1 - 1) ^ t⁻¹ * C p)) *
          (K * boundaryLayerSolutionRate d p α β ε)) := by gcongr
      _ = _ := by ring
  · have hsym := homogenizedMatrix_symmetric_elliptic hΛ hP
    filter_upwards [hae] with a ⟨D, hD⟩
    refine ⟨D, fun ε hε0 hε1 u Du D2u hu hu2 Dw hDw vε gv hH hdiv => ?_⟩
    have hR := boundaryLayerWidth_pos (d := d) hε0 hε1
    have h6R : boundaryLayerWidth d ε ≤ 2 * (3 * boundaryLayerWidth d ε) := by linarith
    obtain ⟨hT₁, h1₁, h4₁, h2₁, -⟩ := hD (dualProblemExponent d) hp₁ ε _ hε0 hε1 h6R
    have h3₁ := (hD ((dualProblemExponent d + 2) / 2) hq₁ ε _ hε0 hε1 h6R).2.2.2.2
    obtain ⟨-, h1, -, h2, -⟩ := hD p hp ε _ hε0 hε1 le_rfl
    have hm := fun z : ℝ => ENNReal.ofReal_le_ofReal (le_max_left z 0)
    have hS := boundaryLayerSolutionX_le (α := α) (γ := γ) (U := U) hε0 hε1
      (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
      (le_max_right _ _) (hT₁.trans (hm _)) (h1₁.trans (hm _)) (h2₁.trans (hm _))
      (h3₁.trans (hm _)) (h4₁.trans (hm _)) (h1.trans (hm _)) (h2.trans (hm _))
    calc _ ≤ ENNReal.ofReal C₁ * boundaryLayerSolutionX U ε p α γ D.φ D.Dφ D.S *
          sobolevOnePlusNorm α p u Du D2u :=
          hdet a (homogenizedMatrix P) hsym.1 hsym.2 D ε hε0 hε1 u Du D2u hu hu2 Dw hDw vε gv
            hH hdiv
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul hC₁.le]
          gcongr

open RandomRateCalculus in
/-- **Theorem 6.17**, the printed form (6.59)-(6.60) at `(d, Λ)`, from the deterministic form and
the stochastic input: `X_ε` is `C` times `ε^α (1 + X_{ε,p}(U))` plus the majorant of the random
variable of Proposition 6.19 at `β = α` (AKM 17057-17127).

"According to Proposition 6.19" (AKM 17088) is Proposition 6.19 at `β = α`, with its `β` of
Lemma 6.13 (`solutionBeta`, the print leaves it implicit).

Difference of form (DEVIATIONS row "Lemma 6.13, Theorems 6.11, 6.15 (and, with R56, Propositions
6.18, 6.19, Theorem 6.17), printed forms", coord-check-wcR4-form.md (a)): Step 1 of Lemma 6.13
"selecting `σ > 0` such that `β = 1/2 + α - 1/p - 3σ`" (AKM 16433-16436) can give `α - σ ≤ 0`;
the exponent of Lemma 6.14 is clamped at `0` (`layerGamma`).

Difference of form (DEVIATIONS row "Sections 6.3, 6.4, printed forms", coord-check-wcR4-form.md
(b)): the printed random variables are nonnegative (`X_ε`, AKM 17057-17127); the input's
real-valued variables enter through `max (·) 0` (`osBound_one_add_posPart`, `OsBound.max_zero`). -/
theorem theorem617RandomAt_of_section64StochasticInputAt {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hin : section64StochasticInputAt d Λ) : theorem617RandomAt d Λ := by
  obtain ⟨δ, hδ, hin⟩ := hin
  refine ⟨δ / 2, by positivity, fun s α p hs0 hs2 hα hα1 hp U hUb hU => ?_⟩
  have hip0 := one_div_toReal_nonneg p
  have hip2 := one_div_toReal_lt_half hp
  have hβ : α < 1 + α - 1 / p.toReal := by linarith
  obtain ⟨K, hK, hrate⟩ := exists_boundaryLayerSolution_rate (d := d) rfl hip0 hip2 hα hα1 hβ
  obtain ⟨K₂, hK₂, hrate₂⟩ := exists_optimalError_rate (d := d) (p := p) rfl hα1
  have hγ := layerGamma_admissible hip0 hα (solutionBeta_mem hip2 hα hα1 hβ).2.2
  generalize layerGamma (1 / p.toReal) α (solutionBeta (1 / p.toReal) α α) = γ at hγ hrate
  obtain ⟨hγ0, hγp, hγα⟩ := hγ
  obtain ⟨hp₁, -⟩ := dualProblem_exponents_admissible (d := d) (by omega)
  obtain ⟨K₁, hK₁, hrate₁⟩ := exists_dirichletLayer_rate (d := d) (α := 3 / 4)
    (γ := 1 / (dualProblemExponent d).toReal) (one_div_toReal_lt_half hp₁) (by norm_num)
    (by rw [min_eq_right (by norm_num)]; linarith)
  obtain ⟨C₁, hC₁, hdet⟩ := theorem_6_17 d Λ α γ p hd hα hα1 hp hγ0 hγp hγα U hUb hU
  obtain ⟨C, hC, hX⟩ := hin s hs0 hs2 U (isLipschitzDomain_of_isConvexOrC11Domain hUb hU) hUb
  have ht := twoScaleIntegrabilityExponent_pos (d := d) hs0 hδ
  have htδ := twoScaleIntegrabilityExponent_le (d := d) hs2 hδ
  rw [productIntegrabilityExponent_half]
  generalize twoScaleIntegrabilityExponent d s δ = t at ht htδ hX ⊢
  have ht2 : 0 < t / 2 := by positivity
  have hq₁ := two_lt_half_add_two hp₁
  obtain ⟨S, hS_def⟩ : ∃ S : ℝ, S = layerYScale t (C (dualProblemExponent d))
      (C ((dualProblemExponent d + 2) / 2)) K₁ *
        (2 * 2 ^ t⁻¹ * ((2 * Real.exp 1 - 1) ^ t⁻¹ * C p)) := ⟨_, rfl⟩
  have hS : 0 < S := by
    have := layerYScale_pos (t := t) (hC (dualProblemExponent d))
      (hC ((dualProblemExponent d + 2) / 2)) hK₁
    have h2 : 0 < (2 : ℝ) ^ t⁻¹ := Real.rpow_pos_of_pos two_pos _
    have hκ : 0 < (2 * Real.exp 1 - 1) ^ t⁻¹ :=
      Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
    have := hC p
    rw [hS_def]
    positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * 2 ^ (t / 2)⁻¹ * (1 / Real.log 2 ^ (t / 2)⁻¹ /
      min 1 (Real.sqrt (Real.log 2)) + (2 * Real.exp 1 - 1) ^ (t / 2)⁻¹ * C p) := ⟨_, rfl⟩
  have hA0 : 0 < A := by
    have := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) (t / 2)⁻¹
    have := Real.rpow_pos_of_pos (by linarith [Real.add_one_le_exp (1 : ℝ)] :
      (0 : ℝ) < 2 * Real.exp 1 - 1) (t / 2)⁻¹
    have := Real.rpow_pos_of_pos two_pos (t / 2)⁻¹
    have := lt_min one_pos (Real.sqrt_pos.2 (Real.log_pos one_lt_two))
    have := hC p
    rw [hA]
    positivity
  have h22 : 0 < (2 : ℝ) ^ (t / 2)⁻¹ := Real.rpow_pos_of_pos two_pos _
  refine ⟨C₁ * (2 * 2 ^ (t / 2)⁻¹ * (A + S * K * K₂)), by positivity, fun P hP => ?_⟩
  have := hP.1
  obtain ⟨X, Y, hXY, hae⟩ := hX P hP
  refine ⟨fun ε a => C₁ * (ε ^ α * (1 + max (X p ε (boundaryLayerWidth d ε) a) 0) +
    solutionMajorant d ε (1 / p.toReal) α γ
      (max (X (dualProblemExponent d) ε (2 * (3 * boundaryLayerWidth d ε)) a) 0)
      (max (Y (dualProblemExponent d) ε (2 * (3 * boundaryLayerWidth d ε)) a) 0)
      (max (Y ((dualProblemExponent d + 2) / 2) ε (2 * (3 * boundaryLayerWidth d ε)) a) 0)
      (max (X p ε (boundaryLayerWidth d ε) a) 0) (max (Y p ε (boundaryLayerWidth d ε) a) 0)),
    fun ε hε0 hε1 => ?_, ?_⟩
  · have hR := boundaryLayerWidth_pos (d := d) hε0 hε1
    have h6R : boundaryLayerWidth d ε ≤ 2 * (3 * boundaryLayerWidth d ε) := by linarith
    obtain ⟨hX₁, hY₁⟩ := hXY (dualProblemExponent d) hp₁ ε _ hε0 hε1 h6R
    have hYq₁ := (hXY ((dualProblemExponent d + 2) / 2) hq₁ ε _ hε0 hε1 h6R).2
    obtain ⟨hXp, hYp⟩ := hXY p hp ε _ hε0 hε1 le_rfl
    have hεα := Real.rpow_pos_of_pos hε0 α
    -- `ε^α (1 + X₊)`
    have T1 : OsBound P (fun a => ε ^ α * (1 + max (X p ε (boundaryLayerWidth d ε) a) 0))
        (t / 2) (A * (ε ^ α * correctorSizeFactor d ε)) := by
      have h := (osBound_one_add_posPart ht2 (correctorSizeFactor_ge hε0 hε1)
        ((hXp.mono_exponent ht2 (by linarith)).mono_scale
          (le_of_eq (mul_assoc _ _ _).symm))).const_mul hεα
      exact h.mono_scale (le_of_eq (by rw [hA]; ring))
    -- the random variable of Proposition 6.19
    have T2 := osBound_solutionMajorant (ip := 1 / p.toReal) (α := α) (γ := γ) ht htδ hε0 hε1
      hXp hYp hX₁ hY₁ hYq₁ hrate₁
    rw [← hS_def] at T2
    have T2' := T2.mono_scale (θ' := S * K * K₂ * (ε ^ α * correctorSizeFactor d ε)) (by
      have hr := hrate ε hε0 hε1
      have hr2 := hrate₂ ε hε0 hε1
      calc _ ≤ S * (K * boundaryLayerSolutionRate d p α α ε) := by gcongr
        _ ≤ S * (K * (K₂ * (ε ^ α * correctorSizeFactor d ε))) := by gcongr
        _ = _ := by ring)
    exact ((osBound_add_rate T1 T2').const_mul hC₁).mono_scale (le_of_eq (by ring))
  · have hsym := homogenizedMatrix_symmetric_elliptic hΛ hP
    filter_upwards [hae] with a ⟨D, hD⟩
    refine ⟨D, fun ε hε0 hε1 u Du D2u hu hu2 uε gε hH hdiv => ?_⟩
    have hR := boundaryLayerWidth_pos (d := d) hε0 hε1
    have h6R : boundaryLayerWidth d ε ≤ 2 * (3 * boundaryLayerWidth d ε) := by linarith
    obtain ⟨hT₁, h1₁, h4₁, h2₁, -⟩ := hD (dualProblemExponent d) hp₁ ε _ hε0 hε1 h6R
    have h3₁ := (hD ((dualProblemExponent d + 2) / 2) hq₁ ε _ hε0 hε1 h6R).2.2.2.2
    obtain ⟨hT, h1, -, h2, -⟩ := hD p hp ε _ hε0 hε1 le_rfl
    have hm := fun z : ℝ => ENNReal.ofReal_le_ofReal (le_max_left z 0)
    have hS := boundaryLayerSolutionX_le (α := α) (γ := γ) (U := U) hε0 hε1
      (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
      (le_max_right _ _) (hT₁.trans (hm _)) (h1₁.trans (hm _)) (h2₁.trans (hm _))
      (h3₁.trans (hm _)) (h4₁.trans (hm _)) (h1.trans (hm _)) (h2.trans (hm _))
    have hM := mul_nonneg (Real.sqrt_nonneg (boundaryLayerWidth d ε)) (mul_nonneg
      (layerYMajorant_nonneg (d := d) (ip := 1 / (dualProblemExponent d).toReal)
        (α := 3 / 4) (γ := 1 / (dualProblemExponent d).toReal) hε0 hε1
        (le_max_right (X (dualProblemExponent d) ε (2 * (3 * boundaryLayerWidth d ε)) a) 0)
        (le_max_right (Y (dualProblemExponent d) ε (2 * (3 * boundaryLayerWidth d ε)) a) 0)
        (le_max_right (Y ((dualProblemExponent d + 2) / 2) ε
          (2 * (3 * boundaryLayerWidth d ε)) a) 0))
      (add_nonneg (mul_nonneg (layerCoeffX_pos (d := d) (t := 1 / p.toReal) (α := α)
          (γ := γ) hε0 hε1).le (le_max_right (X p ε (boundaryLayerWidth d ε) a) 0))
        (mul_nonneg (layerCoeffY_pos (d := d) (t := 1 / p.toReal) (γ := γ) hε0 hε1).le
          (le_max_right (Y p ε (boundaryLayerWidth d ε) a) 0))))
    have hO := optimalErrorX_le (α := α) hε0 (le_max_right _ _) hM (hT.trans (hm _)) hS
    have hle := mul_le_mul_right hO (ENNReal.ofReal C₁)
    rw [← ENNReal.ofReal_mul hC₁.le] at hle
    obtain ⟨hA1, hA2⟩ := hdet a (homogenizedMatrix P) hsym.1 hsym.2 D ε hε0 hε1 u Du D2u hu hu2
      uε gε hH hdiv
    exact ⟨hA1.trans (mul_le_mul_left hle _),
      fun Dw hDw => (hA2 Dw hDw).trans (mul_le_mul_left hle _)⟩

/-! ## The printed forms -/

/-- **Proposition 6.19**, the printed form, from the stochastic input of Section 6.4. -/
theorem proposition_6_19_random_of_stochastic_input (hs : section_6_4_stochastic_input_statement) :
    proposition_6_19_random_statement :=
  fun d _ hd hΛ => proposition619RandomAt_of_section64StochasticInputAt hd hΛ (hs d _ hd hΛ)

/-- **Theorem 6.17**, the printed form, from the stochastic input of Section 6.4. -/
theorem theorem_6_17_random_of_stochastic_input (hs : section_6_4_stochastic_input_statement) :
    theorem_6_17_random_statement :=
  fun d _ hd hΛ => theorem617RandomAt_of_section64StochasticInputAt hd hΛ (hs d _ hd hΛ)

end QSH
