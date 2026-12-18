import Mathlib
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.AppA.OsNotation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02.Lemma11
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec02SubadditiveQuantity
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.ParallelogramQuadratic
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17Ext
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch01.Sec03.SubadditiveLimit
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec02.HarmonicPolynomials
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximation
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec03.Implication348
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Base
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38DimensionInduction
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Assumptions
import QSHAudit.Vocabulary.QuantitativeStochasticHomogenization.Front.Notation

/-!
# Theorem 3.8

Armstrong–Kuusi–Mourrat, Theorem 3.8, as stated in the library by `QSH.theorem_3_8_full`. The
statement is copied from the library. The definitions it uses are copied into the vocabulary files
imported above, which import only Mathlib. The proof is left as `sorry`. `Solution.lean` proves the
same statement from the library, and the comparator checks that the two statements agree,
definitions included.
-/

open MeasureTheory Module

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **Theorem 3.8** (Higher regularity theory), p. 83:
"Fix s ∈ (0, d). There exist an exponent δ(s, d, Λ) ∈ (0, 1/2] and a random variable X_s
satisfying the estimate X_s ⩽ O_s(C(s, d, Λ)) (3.39) such that the following statements hold,
for every k ∈ ℕ:
(i)_k There exists C(k, d, Λ) < ∞ such that, for every u ∈ A_k, there exists p ∈ Ā_k such that,
for every R ⩾ X_s, ‖u − p‖_{L²(B_R)} ⩽ C R^{−δ} ‖p‖_{L²(B_R)}. (3.40)
(ii)_k For every p ∈ Ā_k, there exists u ∈ A_k satisfying (3.40) for every R ⩾ X_s.
(iii)_k There exists C(k, d, Λ) < ∞ such that, for every R ⩾ X_s and u ∈ A(B_R), there exists
φ ∈ A_k such that, for every r ∈ [X_s, R], we have the estimate
‖u − φ‖_{L²(B_r)} ⩽ C (r/R)^{k+1} ‖u‖_{L²(B_R)}. (3.41)
In particular, P-almost surely, we have, for every k ∈ ℕ,
dim(A_k) = dim(Ā_k) = (d+k−1 choose k) + (d+k−2 choose k−1). (3.42)"

Reading choices:
* The conjunction of `theorem_3_8_uniform` and `equation_3_42`, in their exact forms; `δ`, `C`,
  `C_X` chosen before the law `P`, as in `theorem_3_8_uniform`; `X_s ≥ 1`.
* Departure from the printed proof (erratum E-T38c-enlarge): constants `C(s, k, d, Λ)` instead of the printed
  `C(k, d, Λ)` (the printed enlargement H^{d/2} gives H^{d/2+k}, H^{d/2+k+1}; `H` depends on `s`).
* `‖·‖_{L²(B_R)}` is the normalized `scalarRms` on the Euclidean ball; `A(B_R)` is
  `IsSolutionBall a R`.
* (3.42): dimensions of the spans modulo almost-everywhere equality (`classSpan`), finiteness
  included.
* `k = 0` included in `(i)_k`-`(iii)_k` and (3.42), stronger than printed (the book's `ℕ` starts
  at `1`, p. xxix); `(i)`-`(iii)` at `k = 0` is Theorem 3.3 (`theorem_3_8_zero`), (3.42) at
  `k = 0` has value `1`. -/
theorem _root_.QSHAudit.Theorem3_8.theorem_3_8_full (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ (C : ℕ → ℝ) (CX : ℝ), (∀ k, 0 ≤ C k) ∧ 0 < CX ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ (∀ᵐ a ∂P, ∀ k : ℕ,
      (∀ u ∈ solutionGrowthSpace a k, ∃ p ∈ harmonicPolys (homogenizedMatrix P) k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
          C k * R ^ (-δ) * scalarRms volume (ball 0 R) p) ∧
      (∀ p ∈ harmonicPolys (homogenizedMatrix P) k, ∃ u ∈ solutionGrowthSpace a k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
          C k * R ^ (-δ) * scalarRms volume (ball 0 R) p) ∧
      (∀ R : ℝ, X a ≤ R → ∀ u, IsSolutionBall a R u → ∃ φ ∈ solutionGrowthSpace a k,
        ∀ r : ℝ, X a ≤ r → r ≤ R → scalarRms volume (ball 0 r) (fun x => u x - φ x) ≤
          C k * (r / R) ^ (k + 1) * scalarRms volume (ball 0 R) u)) ∧
    (∀ᵐ a ∂P, ∀ k : ℕ, FiniteDimensional ℝ (classSpan (solutionGrowthSpace a k)) ∧
      finrank ℝ (classSpan (solutionGrowthSpace a k)) =
        finrank ℝ (classSpan (harmonicPolys (homogenizedMatrix P) k)) ∧
      finrank ℝ (classSpan (harmonicPolys (homogenizedMatrix P) k)) =
        if k = 0 then 1 else (d + k - 1).choose k + (d + k - 2).choose (k - 1)) :=
  sorry

end QSH
end
