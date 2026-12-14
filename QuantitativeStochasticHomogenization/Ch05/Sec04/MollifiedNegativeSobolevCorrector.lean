import QuantitativeStochasticHomogenization.Ch05.Sec04.NegativeSobolevCorrectorStageB
import QuantitativeStochasticHomogenization.AppD.RemarkD6Statements
import QuantitativeStochasticHomogenization.Ch06.Sec02.Statements

/-!
# Theorem 4.24, (4.125), mollified, `p ∈ [2, ∞)`: the statements

Armstrong–Kuusi–Mourrat, Theorem 4.24, AKM.txt 11059-11086 (verbatim, the lost `Λ` restored,
layout of the display flattened):
"Theorem 4.24 (Corrector estimates in W^{−α,p}) Fix s ∈ (0, 2), α ∈ (0, ∞) and p ∈ [2, ∞).
There exist C(s, α, p, d, Λ) < ∞ and δ(α, d, Λ) > 0 such that, for every r ∈ [1, ∞), e ∈ B₁ and
ε ∈ (0, 1/2],
  ‖(∇φ_e)(·/ε) ∗ ζ_ε‖_{W^{−α,p}(B₁)} + ‖(a(·/ε)(e + ∇φ_e(·/ε))) ∗ ζ_ε − āe‖_{W^{−α,p}(B₁)}
  + ‖(½(e + ∇φ_e)·a(e + ∇φ_e))(·/ε) ∗ ζ_ε − ½e·āe‖_{W^{−α,p}(B₁)}
    ⩽ O_{2+δ}(C ε^α)               if α < d/2,
      O_s(C ε^{d/2} |log ε|^{1/2})  if α = d/2,
      O_s(C ε^{d/2})                if α > d/2.     (4.125)"
`ζ_ε` is the standard mollifier of (0.22) (AKM 11058: "Recall that ζε is the standard mollifier
defined in (0.22)").

Reading choices (one per line):
* R1. One def per regime, as the approved `p = 2` statements (`NegativeSobolevCorrectorBelow`,
  `…Critical`, `…At`; `NegativeSobolevCorrectorFracBelow`, `…FracAbove` of qa-424f); the gradient
  and flux terms in one sum, the energy term apart (R10).
* R2. THE NORM: `W^{−α,p}(B₁)` is the norm (B.4) on `B₁`, `negativeSobolevNormBall α p`
  (AppD/RemarkD6Statements.lean, the left side of (D.26), (D.27), (D.28)), at EVERY order `α > 0`,
  integer or not: the normalized (0.29) (`negativeIntegerSobolevNorm`) exists only for `p = 2`
  (`integerSobolevTestNorm` is an `L²` norm). A vector field's norm is the sum of the norms of its
  components, as in qa-424f and `vectorNegativeIntegerSobolevNorm`.
* R3. The mollifier is the library's `ζ_ε = scaledMollifier ε` and `f ∗ ζ_ε = mollifierConv ε f`
  (Ch06/Sec02/Statements.lean, (0.22); the convolution of `mollifiedCorrector_expWeight_Lp_osBound`,
  (4.143)). The constants `āe` and `½e·āe` are subtracted after the convolution, as printed
  (`ζ_ε` has integral `1`, so inside or outside is the same).
* R4. The energy density `½(e + ∇φ_e)·a(e + ∇φ_e) − ½e·āe` with `dot` and `ā = S.homogenized`, the
  form of `theorem_4_1_energy` ((4.4)), evaluated at `x/ε` before the convolution.
* R5. `δ = δ(α, d, Λ)` is chosen before `p` (the print's `δ(α, d, Λ)` has no `p`); `C` after `p`
  (and after `s` in the `O_s` regimes), all before the law.
* R6. `α < d/2`: no `s` (the printed `C(s, …)` has no `s` in the `O_{2+δ}` line, as lc-chk read
  qa-424f); `α = d/2`, `α > d/2`: every `s ∈ (0, 2)`.
* R7. `α = d/2` is a real condition here (the critical regime exists at every `d` for `p > 2`:
  `α = d/2` is excluded only by the `p = 2` D6-frac rule at odd `d`, see R9).
* R8. `r ∈ [1, ∞)` does not enter (4.125) and is dropped; `e ∈ B₁` is `|e| < 1`; `ε ∈ (0, 1/2)`
  with `ε < 1/2` (the convention of E7 and of the `p = 2` statements); `S : HomogenizationData P`
  after the law and before `e, ε`; `Z` measurable with an `OsBound` and an a.e. pathwise bound;
  `d ≥ 2`, `Λ > 1`, `LawHypotheses P`.
* R9. The D6-frac exclusion `(α − ⌊α⌋) · (p / (p − 1)) ≠ 1` (ruling D6-frac, lc-coord
  2026-12-09T04:00Z, for general `p`; DEVIATIONS row D6-frac): the excluded critical case stays
  OPEN.
  It is vacuous at integer `α` (`α − ⌊α⌋ = 0`), so no antecedent `α ∉ ℕ` (lc-chk2 qa-t424p Q3).
* R10. STATEMENT ERRATUM (E-4.125-energy): The energy-density term of (4.125) is proved with
  `O_{1+δ}(Cε^α)` for α < d/2 and with s ∈ (0,1) for α ≥ d/2. The gradient and flux terms are as
  printed. The printed 'almost identical' argument does not give the printed exponents for this
  quadratic term. At (4.143), (3.87) and Young's inequality bound `|∇φ_e|²` only as `O_{1+δ/2}`.
  At (4.142), the energy bound is (4.4) of Theorem 4.1, proved only for s ∈ (0,1) (ERRATUM
  E-4.4-s / E-4.138-s). Not shown false. (Ruling lc-coord2 2026-12-13 on lc-chk2's verdict;
  DEVIATIONS row E-4.125-energy; cross-references E-4.4-s, E-4.138-s.) Form (lc-coord2): in each
  regime def the gradient and flux terms (`mollifiedCorrectorGradFlux`) and the energy term
  (`mollifiedCorrectorEnergy`) are separate conjuncts, each with its own `OsBound`; one `δ` serves
  both in the `α < d/2` regime.

Settled questions (rulings): Q1 energy density: E-4.125-energy (R10); Q2 fractional orders: the
D6-frac exclusion (R9); Q3 split: separate conjuncts per regime (R10).

Relation to the approved `p = 2` statements (implies / implied):
* (4.125) at `p = 2` and (4.126) bound different quantities: (4.125) the MOLLIFIED fields on `B₁`,
  (4.126) the unmollified ones. Neither implies the other directly: from (4.126) to (4.125) the
  convolution with `ζ_ε` moves mass by `ε ≤ 1/2`, so it needs (4.126) on `B_{3/2}`, not on `B₁`,
  and (4.126) has no energy-density term; from (4.125) to (4.126) one cannot remove the mollifier.
* At integer orders `α = m` and `p = 2`, the norms differ: (B.4) here, (0.29) in
  `NegativeSobolevCorrectorAt/Below/Critical`; on `B₁` they agree up to `C(m, d)` (lc-chk
  qa-424f §2).
* At `p = 2`, `α ∉ ℕ`, the norm here is the one of `NegativeSobolevCorrectorFracBelow/Above`.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- The first two terms of (4.125) for one coefficient field: the sum over the components of the
norms (B.4) of `(∇φ_e)(·/ε) ∗ ζ_ε` and `(a(·/ε)(e + ∇φ_e(·/ε))) ∗ ζ_ε − āe` in `W^{−α,p}(B₁)`. -/
def mollifiedCorrectorGradFlux {d : ℕ} {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (α p : ℝ) (e : Vec d) (ε : ℝ) (a : CoefficientField d Λ) :
    ENNReal :=
  (∑ j : Fin d, negativeSobolevNormBall α p
    (mollifierConv ε (fun y => (S.corrector e).grad a (ε⁻¹ • y) j))) +
  (∑ j : Fin d, negativeSobolevNormBall α p
    (fun x => mollifierConv ε (fun y =>
      ((a (ε⁻¹ • y)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • y))) j) x -
      (S.homogenized.mulVec e) j))

/-- The third term of (4.125) for one coefficient field: the norm (B.4) of
`(½(e + ∇φ_e)·a(e + ∇φ_e))(·/ε) ∗ ζ_ε − ½e·āe` in `W^{−α,p}(B₁)`. -/
def mollifiedCorrectorEnergy {d : ℕ} {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (α p : ℝ) (e : Vec d) (ε : ℝ) (a : CoefficientField d Λ) :
    ENNReal :=
  negativeSobolevNormBall α p
    (fun x => mollifierConv ε (fun y =>
      (1 / 2 : ℝ) * dot (e + (S.corrector e).grad a (ε⁻¹ • y))
        ((a (ε⁻¹ • y)).mulVec (e + (S.corrector e).grad a (ε⁻¹ • y)))) x -
      (1 / 2 : ℝ) * dot e (S.homogenized.mulVec e))

/-- **(4.125), `α < d/2`**: the gradient and flux terms `O_{2+δ}(C ε^α)`; the energy term
`O_{1+δ}(C ε^α)` (STATEMENT ERRATUM (E-4.125-energy): the energy-density term only, see R10 of the
module docstring). `δ = δ(α, d, Λ)` before `p`, `C(α, p, d, Λ)`, both before the law; the D6-frac
exclusion `(α − ⌊α⌋)·(p/(p − 1)) ≠ 1` (DEVIATIONS row D6-frac; the excluded critical case stays
OPEN). -/
def MollifiedNegativeSobolevCorrectorBelow : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → ∀ α : ℝ, 0 < α → α < (d : ℝ) / 2 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : ℝ, 2 ≤ p → (α - ⌊α⌋) * (p / (p - 1)) ≠ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        (∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧ OsBound P Z (2 + δ) (C * ε ^ α) ∧
          ∀ᵐ a ∂P, mollifiedCorrectorGradFlux S α p e ε a ≤ ENNReal.ofReal (Z a)) ∧
        (∃ W : CoefficientField d Λ → ℝ, Measurable W ∧ OsBound P W (1 + δ) (C * ε ^ α) ∧
          ∀ᵐ a ∂P, mollifiedCorrectorEnergy S α p e ε a ≤ ENNReal.ofReal (W a))

/-- **(4.125), `α = d/2`**: the gradient and flux terms `O_s(C ε^{d/2} |log ε|^{1/2})` for every
`s ∈ (0, 2)`; the energy term the same for `s ∈ (0, 1)` (STATEMENT
ERRATUM (E-4.125-energy): the energy-density term only, see R10 of the module docstring).
`C(s, p, d, Λ)` before the law; the D6-frac exclusion `(α − ⌊α⌋)·(p/(p − 1)) ≠ 1` (DEVIATIONS
row D6-frac; the excluded critical case stays OPEN). -/
def MollifiedNegativeSobolevCorrectorCritical : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s : ℝ, 1 < Λ → 0 < s → s < 2 → ∀ α : ℝ, α = (d : ℝ) / 2 →
    ∀ p : ℝ, 2 ≤ p → (α - ⌊α⌋) * (p / (p - 1)) ≠ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        (∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧
          OsBound P Z s (C * ε ^ ((d : ℝ) / 2) * |Real.log ε| ^ ((1 : ℝ) / 2)) ∧
          ∀ᵐ a ∂P, mollifiedCorrectorGradFlux S α p e ε a ≤ ENNReal.ofReal (Z a)) ∧
        (s < 1 → ∃ W : CoefficientField d Λ → ℝ, Measurable W ∧
          OsBound P W s (C * ε ^ ((d : ℝ) / 2) * |Real.log ε| ^ ((1 : ℝ) / 2)) ∧
          ∀ᵐ a ∂P, mollifiedCorrectorEnergy S α p e ε a ≤ ENNReal.ofReal (W a))

/-- **(4.125), `α > d/2`**: the gradient and flux terms `O_s(C ε^{d/2})` for every `s ∈ (0, 2)`;
the energy term the same for `s ∈ (0, 1)` (STATEMENT
ERRATUM (E-4.125-energy): the energy-density term only, see R10 of the module docstring).
`C(s, α, p, d, Λ)` before the law; the D6-frac exclusion `(α − ⌊α⌋)·(p/(p − 1)) ≠ 1` (DEVIATIONS
row D6-frac; the excluded critical case stays OPEN). -/
def MollifiedNegativeSobolevCorrectorAbove : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s : ℝ, 1 < Λ → 0 < s → s < 2 → ∀ α : ℝ, (d : ℝ) / 2 < α →
    ∀ p : ℝ, 2 ≤ p → (α - ⌊α⌋) * (p / (p - 1)) ≠ 1 → ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
        (∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧
          OsBound P Z s (C * ε ^ ((d : ℝ) / 2)) ∧
          ∀ᵐ a ∂P, mollifiedCorrectorGradFlux S α p e ε a ≤ ENNReal.ofReal (Z a)) ∧
        (s < 1 → ∃ W : CoefficientField d Λ → ℝ, Measurable W ∧
          OsBound P W s (C * ε ^ ((d : ℝ) / 2)) ∧
          ∀ᵐ a ∂P, mollifiedCorrectorEnergy S α p e ε a ≤ ENNReal.ofReal (W a))

end QSH
