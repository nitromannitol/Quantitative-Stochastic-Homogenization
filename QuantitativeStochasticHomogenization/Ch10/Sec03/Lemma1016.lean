import QuantitativeStochasticHomogenization.Ch10.Sec03.HatNegativeEstimate
import QuantitativeStochasticHomogenization.Ch10.Sec03.ExpectedDecay

/-!
# Lemma 10.16: the combination

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.3, proof of Lemma 10.16 (the analogue of Lemma 2.16): for `X ∈ B₁` and
`X* = Ā_n X` the maximizers `S(·, □_m) = S(·, □_m, X, X*)` of (10.20) satisfy

* `J(□_n, X, X*) ≤ (2 + Λ²) ⨍_{□_n} |S(□_n)|²` (quadratic response, (i));
* `|S(□_n)|² ≤ 2 |S(□_{n+1})|² + 2 |S(□_{n+1}) - S(□_n)|²` on `□_n`;
* `⨍_{□_n} |S(□_{n+1})|² ≤ C 3^{-2n} ‖S(□_{n+1})‖²_{Ĥ⁻¹(□_{n+1})}` ((ii), Lemma 10.8) and
  `E ‖S(□_{n+1})‖²_{Ĥ⁻¹(□_{n+1})} ≤ C 3^{2n} (3^{-κn} + Σ_m 3^{-κ(n-m)} τ_m)` (the `Ĥ⁻¹` estimate):
  the field `S(□_{n+1}) - (Ā_n⁻¹ X* - X)` of the estimate is `S(□_{n+1})` itself, since
  `Ā_n⁻¹ Ā_n X - X = 0`;
* `⨍_{□_n} |S(□_{n+1}) - S(□_n)|² ≤ C D_n` with `E D_n ≤ τ_n` ((iii), Lemma 10.13).

The vector `Ā_n X` need not lie in `B₁`; the statement is scaled by `Ā`-bound, `J` being
homogeneous of degree two. The expectation of the (possibly non-measurable) maximizer terms is
handled by the pointwise bound through the lower integral `∫⁻`, as in the `Ĥ⁻¹` estimate.

## Contents

* `blockJ_triadicCube_smul`, `blockDefectDensity_nonneg`: homogeneity of `J` and `0 ≤ D_n`;
* `setAverage_euclideanSq_pair_le`: the pointwise splitting `|T|² ≤ 2|S|² + 2|S - T|²`;
* `ofReal_blockJ_triadicCube_le`: the pointwise bound of `J(□_n, X, X*)` by the `Ĥ⁻¹` norm of the
  maximizer on `□_{n+1}` and the defect density `D_n`;
* `averagedMeanVec_averaged_eq_zero`: `Ā_n⁻¹ (Ā_n X) - X = 0`;
* `integral_blockJ_le_of_averagedMeanVec_eq_zero`: the expectation bound for `X, X* ∈ B₁` with
  `Ā_n⁻¹ X* - X = 0`;
* `lemma_10_16_holds`: `lemma_10_16_statement d`.
-/

open MeasureTheory Filter
open scoped ENNReal

noncomputable section

namespace QSH

open _root_.Homogenization (BlockVec blockVecDot blockMatVecMul)
open _root_.Homogenization.Book.Ch02 (Domain blockMatInv)

variable {d : ℕ} {Λ : ℝ}

/-! ## Elementary facts -/

theorem euclideanSq_le_two_mul_add_sub (S T : Vec d) :
    euclideanSq T ≤ 2 * euclideanSq S + 2 * euclideanSq (S - T) := by
  simp only [euclideanSq, dot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (2 * S i - T i)]

theorem setAverage_euclideanSq_pair_nonneg (Q : Set (Vec d)) (f g : Vec d → Vec d) :
    0 ≤ (⨍ x in Q, (euclideanSq (f x) + euclideanSq (g x))) := by
  rw [setAverage_eq, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
    (integral_nonneg fun _ => add_nonneg (euclideanSq_nonneg _) (euclideanSq_nonneg _))

/-- `⨍_Q |T|² ≤ 2 ⨍_Q |S|² + 2 ⨍_Q |S - T|²` for square integrable `S, T`. -/
theorem setAverage_euclideanSq_pair_le {Q : Set (Vec d)} {S₁ S₂ T₁ T₂ : Vec d → Vec d}
    (hS₁ : MemLp S₁ 2 (volume.restrict Q)) (hS₂ : MemLp S₂ 2 (volume.restrict Q))
    (hT₁ : MemLp T₁ 2 (volume.restrict Q)) (hT₂ : MemLp T₂ 2 (volume.restrict Q)) :
    (⨍ x in Q, (euclideanSq (T₁ x) + euclideanSq (T₂ x))) ≤
      2 * (⨍ x in Q, (euclideanSq (S₁ x) + euclideanSq (S₂ x))) +
        2 * (⨍ x in Q, (euclideanSq (S₁ x - T₁ x) + euclideanSq (S₂ x - T₂ x))) := by
  have iT : Integrable (fun x => euclideanSq (T₁ x) + euclideanSq (T₂ x)) (volume.restrict Q) :=
    (integrable_euclideanSq_of_memLp hT₁).add (integrable_euclideanSq_of_memLp hT₂)
  have iS : Integrable (fun x => euclideanSq (S₁ x) + euclideanSq (S₂ x)) (volume.restrict Q) :=
    (integrable_euclideanSq_of_memLp hS₁).add (integrable_euclideanSq_of_memLp hS₂)
  have iD : Integrable (fun x => euclideanSq (S₁ x - T₁ x) + euclideanSq (S₂ x - T₂ x))
      (volume.restrict Q) :=
    (integrable_euclideanSq_of_memLp (hS₁.sub hT₁)).add
      (integrable_euclideanSq_of_memLp (hS₂.sub hT₂))
  have hint : ∫ x in Q, (euclideanSq (T₁ x) + euclideanSq (T₂ x)) ≤
      ∫ x in Q, (2 * (euclideanSq (S₁ x) + euclideanSq (S₂ x)) +
        2 * (euclideanSq (S₁ x - T₁ x) + euclideanSq (S₂ x - T₂ x))) :=
    integral_mono iT ((iS.const_mul 2).add (iD.const_mul 2)) fun x => by
      have h1 := euclideanSq_le_two_mul_add_sub (S₁ x) (T₁ x)
      have h2 := euclideanSq_le_two_mul_add_sub (S₂ x) (T₂ x)
      linarith
  rw [integral_add (iS.const_mul 2) (iD.const_mul 2), integral_const_mul, integral_const_mul]
    at hint
  rw [setAverage_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hm := mul_le_mul_of_nonneg_left hint
    (inv_nonneg.mpr (measureReal_nonneg : 0 ≤ volume.real Q))
  exact hm.trans_eq (by ring)

namespace GeneralCoefficientField

/-- `J(□_n, c X, c X*) = c² J(□_n, X, X*)`. -/
theorem blockJ_triadicCube_smul (a : GeneralCoefficientField d Λ) (n : ℕ) (c : ℝ)
    (X Xs : BlockVec d) :
    a.blockJ (triadicCube d n) (c • X) (c • Xs) = c ^ 2 * a.blockJ (triadicCube d n) X Xs := by
  show a.blockJ (triadicCubeDomain d n : Set (Vec d)) (c • X) (c • Xs) =
    c ^ 2 * a.blockJ (triadicCubeDomain d n : Set (Vec d)) X Xs
  rw [a.blockJ_eq_blockQuad (triadicCubeDomain d n), a.blockJ_eq_blockQuad (triadicCubeDomain d n)]
  simp only [_root_.Homogenization.blockMatVecMul_smul,
    _root_.Homogenization.blockVecDot_smul_left, _root_.Homogenization.blockVecDot_smul_right]
  ring

/-- `D_n ≥ 0` pointwise in the field: by (iii) it dominates a nonnegative average. -/
theorem blockDefectDensity_nonneg (a : GeneralCoefficientField d Λ) (n : ℕ) (X Xs : BlockVec d) :
    0 ≤ a.blockDefectDensity n X Xs := by
  obtain ⟨S₁, S₂, hS⟩ :=
    a.exists_isResponseMaximizer (triadicCubeDomain d (n + 1)) X.1 X.2 Xs.1 Xs.2
  obtain ⟨T₁, T₂, hT⟩ := a.exists_isResponseMaximizer (triadicCubeDomain d n) X.1 X.2 Xs.1 Xs.2
  have h := a.setAverage_euclideanSq_sub_le_blockDefectDensity n hS hT
  have h0 := setAverage_euclideanSq_pair_nonneg (triadicCube d n) (fun x => S₁ x - T₁ x)
    (fun x => S₂ x - T₂ x)
  have h1 : 0 < 1 + 2 * Λ ^ 2 + 2 * max Λ 1 := by
    have := le_max_right Λ 1
    nlinarith [sq_nonneg Λ]
  have hc : 0 < 2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d :=
    mul_pos (mul_pos two_pos h1) (pow_pos (by norm_num) d)
  exact le_of_mul_le_mul_left (by rw [mul_zero]; exact h0.trans h) hc

/-- **The pointwise bound of `J(□_n, X, X*)`**: from (i), the splitting of `|S(□_n)|²`, the bound
(ii) of the average of `|S(□_{n+1})|²` by `H²` and (iii). -/
theorem ofReal_blockJ_triadicCube_le (a : GeneralCoefficientField d Λ) (n : ℕ) {Y Ys : BlockVec d}
    {S₁ S₂ T₁ T₂ : Vec d → Vec d} {C₈ : ℝ} {H : ℝ≥0∞}
    (hS : a.IsResponseMaximizer (triadicCube d (n + 1)) Y.1 Y.2 Ys.1 Ys.2 S₁ S₂)
    (hT : a.IsResponseMaximizer (triadicCube d n) Y.1 Y.2 Ys.1 Ys.2 T₁ T₂)
    (hA : ENNReal.ofReal ((⨍ x in triadicCube d n, (euclideanSq (S₁ x) + euclideanSq (S₂ x)))) ≤
      ENNReal.ofReal (C₈ * ((3 : ℝ) ^ (2 * n))⁻¹) * H ^ 2) :
    ENNReal.ofReal (a.blockJ (triadicCube d n) Y Ys) ≤
      ENNReal.ofReal (2 * (2 + Λ ^ 2)) *
          (ENNReal.ofReal (C₈ * ((3 : ℝ) ^ (2 * n))⁻¹) * H ^ 2) +
        ENNReal.ofReal (2 * (2 + Λ ^ 2) * (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d) *
          a.blockDefectDensity n Y Ys) := by
  have hsub1 := triadicCube_subset_triadicCube_succ (d := d) n
  have hSr : a.IsResponseField (triadicCube d n) S₁ S₂ :=
    hS.1.restrict a (isOpen_triadicCube' (n + 1)) (isOpen_triadicCube' n) hsub1
  have hJ := a.blockJ_triadicCube_le_setAverage_euclideanSq n hT
  have hTS := setAverage_euclideanSq_pair_le hSr.1.1 hSr.2.1.1 hT.1.1.1 hT.1.2.1.1
  have hB := a.setAverage_euclideanSq_sub_le_blockDefectDensity n hS hT
  have hc : 0 ≤ 2 + Λ ^ 2 := by positivity
  have hreal : a.blockJ (triadicCube d n) Y Ys ≤
      2 * (2 + Λ ^ 2) * (⨍ x in triadicCube d n, (euclideanSq (S₁ x) + euclideanSq (S₂ x))) +
        2 * (2 + Λ ^ 2) * (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d) *
          a.blockDefectDensity n Y Ys := by
    calc a.blockJ (triadicCube d n) Y Ys
        ≤ (2 + Λ ^ 2) * (⨍ x in triadicCube d n, (euclideanSq (T₁ x) + euclideanSq (T₂ x))) := hJ
      _ ≤ (2 + Λ ^ 2) * (2 * (⨍ x in triadicCube d n, (euclideanSq (S₁ x) + euclideanSq (S₂ x))) +
            2 * (⨍ x in triadicCube d n, (euclideanSq (S₁ x - T₁ x) + euclideanSq (S₂ x - T₂ x)))) :=
          mul_le_mul_of_nonneg_left hTS hc
      _ ≤ (2 + Λ ^ 2) * (2 * (⨍ x in triadicCube d n, (euclideanSq (S₁ x) + euclideanSq (S₂ x))) +
            2 * (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d * a.blockDefectDensity n Y Ys)) := by
          gcongr
      _ = _ := by ring
  have hc1 : (0 : ℝ) ≤ 2 * (2 + Λ ^ 2) := by positivity
  calc ENNReal.ofReal (a.blockJ (triadicCube d n) Y Ys)
      ≤ ENNReal.ofReal (2 * (2 + Λ ^ 2) *
            (⨍ x in triadicCube d n, (euclideanSq (S₁ x) + euclideanSq (S₂ x))) +
          2 * (2 + Λ ^ 2) * (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d) *
            a.blockDefectDensity n Y Ys) := ENNReal.ofReal_le_ofReal hreal
    _ ≤ ENNReal.ofReal (2 * (2 + Λ ^ 2) *
            (⨍ x in triadicCube d n, (euclideanSq (S₁ x) + euclideanSq (S₂ x)))) +
          ENNReal.ofReal (2 * (2 + Λ ^ 2) * (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d) *
            a.blockDefectDensity n Y Ys) := ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (2 * (2 + Λ ^ 2)) *
            ENNReal.ofReal ((⨍ x in triadicCube d n, (euclideanSq (S₁ x) + euclideanSq (S₂ x)))) +
          ENNReal.ofReal (2 * (2 + Λ ^ 2) * (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d) *
            a.blockDefectDensity n Y Ys) := by rw [ENNReal.ofReal_mul hc1]
    _ ≤ _ := by gcongr

end GeneralCoefficientField

/-! ## The vector `Ā_n⁻¹ X* - X` at `X* = Ā_n X` -/

/-- `Ā_n⁻¹ (Ā_n X) - X = 0`. -/
theorem averagedMeanVec_averaged_eq_zero {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) (n : ℕ) (Y : BlockVec d) :
    averagedMeanVec P n Y
        (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) Y) = 0 := by
  have : IsProbabilityMeasure P := hP.1
  rw [averagedMeanVec_eq hP]
  have hsym : _root_.Homogenization.IsSymmetricBlockMat
      (expectedBlockMat P fun a => a.coarseStarInv (triadicCubeDomain d n)) :=
    isSymmetricBlockMat_expectedBlockMat fun a => a.isSymmetricBlockMat_coarseStarInv _
  obtain ⟨hdet, -, -⟩ := blockMatInv_quad_bounds_of_inv_le hsym (one_le_blockBoundConst Λ)
    (fun X => expectedBlockMat_coarseStarInv_quad_bounds (triadicCubeDomain d n) X)
  unfold meanVec averagedBlockMatrix
  rw [blockMatVecMul_blockMatInv_blockMatVecMul hdet, sub_self]

theorem hatNegativeBlockNorm_zero (U : Set (Vec d)) (S₁ S₂ : Vec d → Vec d) :
    hatNegativeBlockNorm U S₁ S₂ 0 =
      vectorHatNegativeSobolevNorm U S₁ + vectorHatNegativeSobolevNorm U S₂ := by
  simp only [hatNegativeBlockNorm, Prod.fst_zero, Prod.snd_zero, sub_zero]

/-! ## The expectation bound for `X* = Ā_n X` in `B₁` -/

/-- The expectation bound of `J(□_n, Y, Y*)` for `Y, Y* ∈ B₁` with `Ā_n⁻¹ Y* - Y = 0`, given the
Lemma 10.8 bound `h8` and the `Ĥ⁻¹` estimate `h9` of the maximizer on `□_{n+1}`. -/
theorem integral_blockJ_le_of_averagedMeanVec_eq_zero
    {P : Measure (GeneralCoefficientField d Λ)} (hP : GeneralLawHypotheses P) (n : ℕ)
    {Y Ys : BlockVec d} (hY : Y ∈ blockUnitBall d) (hYs : Ys ∈ blockUnitBall d)
    (hm : averagedMeanVec P n Y Ys = 0) {C₈ R : ℝ} (hC₈ : 0 ≤ C₈) (hR : 0 ≤ R)
    (h8 : ∀ (a : GeneralCoefficientField d Λ) (n : ℕ) (S₁ S₂ : Vec d → Vec d),
      a.IsResponseField (triadicCube d (n + 1)) S₁ S₂ →
        ENNReal.ofReal ((⨍ x in triadicCube d n, (euclideanSq (S₁ x) + euclideanSq (S₂ x)))) ≤
          ENNReal.ofReal (C₈ * ((3 : ℝ) ^ (2 * n))⁻¹) *
            (vectorHatNegativeSobolevNorm (triadicCube d (n + 1)) S₁ +
              vectorHatNegativeSobolevNorm (triadicCube d (n + 1)) S₂) ^ 2)
    (h9 : ∀ S₁ S₂ : GeneralCoefficientField d Λ → Vec d → Vec d,
      (∀ a : GeneralCoefficientField d Λ,
        a.IsResponseMaximizer (triadicCube d (n + 1)) Y.1 Y.2 Ys.1 Ys.2 (S₁ a) (S₂ a)) →
      ∫⁻ a, hatNegativeBlockNorm (triadicCube d (n + 1)) (S₁ a) (S₂ a)
          (averagedMeanVec P n Y Ys) ^ 2 ∂P ≤ ENNReal.ofReal R) :
    ∫ a, a.blockJ (triadicCube d n) Y Ys ∂P ≤
      2 * (2 + Λ ^ 2) * (C₈ * ((3 : ℝ) ^ (2 * n))⁻¹ * R) +
        2 * (2 + Λ ^ 2) * (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d) *
          blockSubadditivityDefect P n := by
  have : IsProbabilityMeasure P := hP.1
  choose S₁ S₂ hS using fun a : GeneralCoefficientField d Λ =>
    a.exists_isResponseMaximizer (triadicCubeDomain d (n + 1)) Y.1 Y.2 Ys.1 Ys.2
  choose T₁ T₂ hT using fun a : GeneralCoefficientField d Λ =>
    a.exists_isResponseMaximizer (triadicCubeDomain d n) Y.1 Y.2 Ys.1 Ys.2
  have hc1 : (0 : ℝ) ≤ 2 * (2 + Λ ^ 2) := by positivity
  have hc8 : (0 : ℝ) ≤ C₈ * ((3 : ℝ) ^ (2 * n))⁻¹ := by positivity
  have hc2 : (0 : ℝ) ≤ 2 * (2 + Λ ^ 2) * (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d) := by
    positivity
  have hpt : ∀ a : GeneralCoefficientField d Λ,
      ENNReal.ofReal (a.blockJ (triadicCube d n) Y Ys) ≤
        ENNReal.ofReal (2 * (2 + Λ ^ 2)) *
            (ENNReal.ofReal (C₈ * ((3 : ℝ) ^ (2 * n))⁻¹) *
              hatNegativeBlockNorm (triadicCube d (n + 1)) (S₁ a) (S₂ a)
                (averagedMeanVec P n Y Ys) ^ 2) +
          ENNReal.ofReal (2 * (2 + Λ ^ 2) * (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d) *
            a.blockDefectDensity n Y Ys) := fun a => by
    refine a.ofReal_blockJ_triadicCube_le n (hS a) (hT a) ?_
    rw [hm, hatNegativeBlockNorm_zero]
    exact h8 a n (S₁ a) (S₂ a) (hS a).1
  have hJint : Integrable (fun a : GeneralCoefficientField d Λ =>
      a.blockJ (triadicCube d n) Y Ys) P :=
    integrable_blockJ (triadicCubeDomain d n) Y Ys
  have hDint := integrable_blockDefectDensity (P := P) n Y Ys
  have hmeas : AEMeasurable (fun a : GeneralCoefficientField d Λ => ENNReal.ofReal
      (2 * (2 + Λ ^ 2) * (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d) *
        a.blockDefectDensity n Y Ys)) P :=
    (hDint.const_mul _).aemeasurable.ennreal_ofReal
  have hDl : ∫⁻ a, ENNReal.ofReal (2 * (2 + Λ ^ 2) * (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d) *
        a.blockDefectDensity n Y Ys) ∂P =
      ENNReal.ofReal (2 * (2 + Λ ^ 2) * (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d) *
        ∫ a, a.blockDefectDensity n Y Ys ∂P) := by
    rw [← integral_const_mul]
    exact (ofReal_integral_eq_lintegral_ofReal (hDint.const_mul _)
      (Eventually.of_forall fun a => mul_nonneg hc2 (a.blockDefectDensity_nonneg n Y Ys))).symm
  have hmain : ENNReal.ofReal (∫ a, a.blockJ (triadicCube d n) Y Ys ∂P) ≤
      ENNReal.ofReal (2 * (2 + Λ ^ 2)) * (ENNReal.ofReal (C₈ * ((3 : ℝ) ^ (2 * n))⁻¹) *
        ENNReal.ofReal R) +
      ENNReal.ofReal (2 * (2 + Λ ^ 2) * (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d) *
        ∫ a, a.blockDefectDensity n Y Ys ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hJint
      (Eventually.of_forall fun a => a.blockJ_triadicCube_nonneg n Y Ys)]
    calc ∫⁻ a, ENNReal.ofReal (a.blockJ (triadicCube d n) Y Ys) ∂P
        ≤ ∫⁻ a, (ENNReal.ofReal (2 * (2 + Λ ^ 2)) *
            (ENNReal.ofReal (C₈ * ((3 : ℝ) ^ (2 * n))⁻¹) *
              hatNegativeBlockNorm (triadicCube d (n + 1)) (S₁ a) (S₂ a)
                (averagedMeanVec P n Y Ys) ^ 2) +
          ENNReal.ofReal (2 * (2 + Λ ^ 2) * (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d) *
            a.blockDefectDensity n Y Ys)) ∂P := lintegral_mono hpt
      _ = ENNReal.ofReal (2 * (2 + Λ ^ 2)) * (ENNReal.ofReal (C₈ * ((3 : ℝ) ^ (2 * n))⁻¹) *
            ∫⁻ a, hatNegativeBlockNorm (triadicCube d (n + 1)) (S₁ a) (S₂ a)
              (averagedMeanVec P n Y Ys) ^ 2 ∂P) +
          ∫⁻ a, ENNReal.ofReal (2 * (2 + Λ ^ 2) *
            (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d) *
              a.blockDefectDensity n Y Ys) ∂P := by
          rw [lintegral_add_right' _ hmeas,
            lintegral_const_mul' (ENNReal.ofReal (2 * (2 + Λ ^ 2))) _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' (ENNReal.ofReal (C₈ * ((3 : ℝ) ^ (2 * n))⁻¹)) _
              ENNReal.ofReal_ne_top]
      _ ≤ _ := by
          rw [hDl]
          gcongr
          exact h9 S₁ S₂ hS
  have hτ : ∫ a, a.blockDefectDensity n Y Ys ∂P ≤ blockSubadditivityDefect P n := by
    have := integral_blockDefectDensity_le hP n (t := 1) one_pos (X := Y) (Xs := Ys)
      (by rw [one_pow]; exact hY) (by rw [one_pow]; exact hYs)
    rwa [one_pow, one_mul] at this
  have hfin : ENNReal.ofReal (∫ a, a.blockJ (triadicCube d n) Y Ys ∂P) ≤
      ENNReal.ofReal (2 * (2 + Λ ^ 2) * (C₈ * ((3 : ℝ) ^ (2 * n))⁻¹ * R) +
        2 * (2 + Λ ^ 2) * (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d) *
          ∫ a, a.blockDefectDensity n Y Ys ∂P) := by
    rw [ENNReal.ofReal_add (mul_nonneg hc1 (mul_nonneg hc8 hR))
      (mul_nonneg hc2 (integral_nonneg fun a => a.blockDefectDensity_nonneg n Y Ys)),
      ENNReal.ofReal_mul hc1, ENNReal.ofReal_mul hc8]
    exact hmain
  have hnn : 0 ≤ 2 * (2 + Λ ^ 2) * (C₈ * ((3 : ℝ) ^ (2 * n))⁻¹ * R) +
      2 * (2 + Λ ^ 2) * (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d) *
        ∫ a, a.blockDefectDensity n Y Ys ∂P :=
    add_nonneg (mul_nonneg hc1 (mul_nonneg hc8 hR))
      (mul_nonneg hc2 (integral_nonneg fun a => a.blockDefectDensity_nonneg n Y Ys))
  have key := (ENNReal.ofReal_le_ofReal_iff hnn).mp hfin
  have hτ' := mul_le_mul_of_nonneg_left hτ hc2
  linarith

/-! ## Lemma 10.16 -/

/-- **Lemma 10.16**, (10.53): `lemma_10_16_statement d`. -/
theorem lemma_10_16_holds (d : ℕ) : lemma_10_16_statement d := by
  obtain ⟨κ, hκ, h9⟩ := hatNegativeEstimate_holds d
  refine ⟨κ, hκ, fun Λ => ?_⟩
  obtain ⟨C₉, hC₉, h9Λ⟩ := h9 Λ
  obtain ⟨Cb, hCb1, hCb⟩ := averagedBlockMatrix_holds d Λ
  obtain ⟨C₈, hC₈, h8⟩ := setAverage_euclideanSq_le_hatNegativeSobolev d Λ
  have hCbpos : 0 < Cb := lt_of_lt_of_le one_pos hCb1
  refine ⟨Cb ^ 2 * (2 * (2 + Λ ^ 2) * (C₈ * C₉) +
    2 * (2 + Λ ^ 2) * (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d)), by positivity,
    fun P hP n X hX => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨hsym, hbd, -⟩ := hCb P hP (triadicCubeDomain d n)
  refine ⟨integrable_blockJ (triadicCubeDomain d n) X _, ?_⟩
  -- the scaling `Y = Cb⁻¹ X`, `Y* = Ā_n Y`
  obtain ⟨Y, hYdef⟩ : ∃ Y : BlockVec d, Y = Cb⁻¹ • X := ⟨_, rfl⟩
  have hXY : X = Cb • Y := by rw [hYdef, smul_inv_smul₀ hCbpos.ne']
  have hXs : blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X =
      Cb • blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) Y := by
    rw [hXY, _root_.Homogenization.blockMatVecMul_smul]
  have hCbne : Cb ≠ 0 := hCbpos.ne'
  have hbX : blockVecDot X X < 1 := mem_blockUnitBall_iff.mp hX
  have hbX0 : 0 ≤ blockVecDot X X := _root_.Homogenization.blockVecDot_nonneg X
  have hYY : blockVecDot Y Y = Cb⁻¹ * (Cb⁻¹ * blockVecDot X X) := by
    rw [hYdef, _root_.Homogenization.blockVecDot_smul_left,
      _root_.Homogenization.blockVecDot_smul_right]
  have hYB : Y ∈ blockUnitBall d := by
    rw [mem_blockUnitBall_iff, hYY]
    have hu : Cb⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hCb1
    have hu0 : 0 ≤ Cb⁻¹ := inv_nonneg.mpr hCbpos.le
    have h1 := mul_nonneg (sub_nonneg.mpr hu) hbX0
    have h2 := mul_nonneg hu0 h1
    nlinarith [h1, h2]
  -- the bound `|Ā_n Y|² ≤ Cb² |Y|²`
  have hq0 : ∀ Z : BlockVec d, 0 ≤ blockVecDot Z
      (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) Z) := fun Z =>
    le_trans (mul_nonneg (inv_nonneg.mpr hCbpos.le)
      (add_nonneg (euclideanSq_nonneg _) (euclideanSq_nonneg _))) (hbd Z).1
  have hq1 : ∀ Z : BlockVec d, blockVecDot Z
      (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) Z) ≤
        Cb * blockVecDot Z Z := fun Z => by
    rw [blockVecDot_self_eq_euclideanSq]
    exact (hbd Z).2
  have hn := blockNormSq_le_mul_quad hsym hCbpos.le hq0 hq1 Y
  have hsq : blockVecDot (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) Y)
      (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) Y) ≤
        Cb * (Cb * blockVecDot Y Y) :=
    hn.trans (mul_le_mul_of_nonneg_left (hq1 Y) hCbpos.le)
  have hYsB : blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) Y ∈
      blockUnitBall d := by
    rw [mem_blockUnitBall_iff]
    refine lt_of_le_of_lt hsq (lt_of_eq_of_lt ?_ hbX)
    rw [hYY]
    field_simp
  -- the pieces
  have hm := averagedMeanVec_averaged_eq_zero hP n Y
  have hτ : blockSubadditivityDefect P n ≤ ∑ m ∈ Finset.range (n + 1),
      (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * blockSubadditivityDefect P m := by
    have := Finset.single_le_sum (f := fun m : ℕ => (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) *
        blockSubadditivityDefect P m)
      (fun m _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (blockSubadditivityDefect_nonneg hP m)) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    simpa using this
  have hsum0 : 0 ≤ ∑ m ∈ Finset.range (n + 1),
      (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * blockSubadditivityDefect P m :=
    Finset.sum_nonneg fun m _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (blockSubadditivityDefect_nonneg hP m)
  have hE0 : 0 ≤ (3 : ℝ) ^ (-(κ * n)) + ∑ m ∈ Finset.range (n + 1),
      (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * blockSubadditivityDefect P m :=
    add_nonneg (Real.rpow_nonneg (by norm_num) _) hsum0
  have hR0 : 0 ≤ C₉ * (3 : ℝ) ^ (2 * n) * ((3 : ℝ) ^ (-(κ * n)) +
      ∑ m ∈ Finset.range (n + 1),
        (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * blockSubadditivityDefect P m) :=
    mul_nonneg (mul_nonneg hC₉ (by positivity)) hE0
  have hcore := integral_blockJ_le_of_averagedMeanVec_eq_zero hP n hYB hYsB hm hC₈ hR0 h8
    (fun S₁ S₂ hS => h9Λ P hP n Y hYB _ hYsB S₁ S₂ hS)
  -- homogeneity
  have hpt : ∀ a : GeneralCoefficientField d Λ,
      a.blockJ (triadicCube d n) X
          (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X) =
        Cb ^ 2 * a.blockJ (triadicCube d n) Y
          (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) Y) := fun a => by
    rw [hXs, hXY, a.blockJ_triadicCube_smul]
  have hint : ∫ a, a.blockJ (triadicCube d n) X
        (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) X) ∂P =
      Cb ^ 2 * ∫ a, a.blockJ (triadicCube d n) Y
        (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) Y) ∂P := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hpt)
  have hne : (3 : ℝ) ^ (2 * n) ≠ 0 := by positivity
  have e1 : C₈ * ((3 : ℝ) ^ (2 * n))⁻¹ * (C₉ * (3 : ℝ) ^ (2 * n) * ((3 : ℝ) ^ (-(κ * n)) +
      ∑ m ∈ Finset.range (n + 1),
        (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * blockSubadditivityDefect P m)) =
      C₈ * C₉ * ((3 : ℝ) ^ (-(κ * n)) + ∑ m ∈ Finset.range (n + 1),
        (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * blockSubadditivityDefect P m) := by
    calc _ = C₈ * C₉ * ((3 : ℝ) ^ (-(κ * n)) + ∑ m ∈ Finset.range (n + 1),
          (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * blockSubadditivityDefect P m) *
          (((3 : ℝ) ^ (2 * n))⁻¹ * (3 : ℝ) ^ (2 * n)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hne, mul_one]
  rw [e1] at hcore
  have hc2 : (0 : ℝ) ≤ 2 * (2 + Λ ^ 2) * (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d) := by
    positivity
  have hτE := mul_le_mul_of_nonneg_left (hτ.trans (le_add_of_nonneg_left
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-(κ * n))))) hc2
  rw [hint]
  calc Cb ^ 2 * ∫ a, a.blockJ (triadicCube d n) Y
        (blockMatVecMul (averagedBlockMatrix P (triadicCubeDomain d n)) Y) ∂P
      ≤ Cb ^ 2 * (2 * (2 + Λ ^ 2) * (C₈ * C₉ * ((3 : ℝ) ^ (-(κ * n)) +
          ∑ m ∈ Finset.range (n + 1),
            (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * blockSubadditivityDefect P m)) +
        2 * (2 + Λ ^ 2) * (2 * (1 + 2 * Λ ^ 2 + 2 * max Λ 1) * 3 ^ d) *
          ((3 : ℝ) ^ (-(κ * n)) + ∑ m ∈ Finset.range (n + 1),
            (3 : ℝ) ^ (-(κ * ((n : ℝ) - m))) * blockSubadditivityDefect P m)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = _ := by ring

end QSH
