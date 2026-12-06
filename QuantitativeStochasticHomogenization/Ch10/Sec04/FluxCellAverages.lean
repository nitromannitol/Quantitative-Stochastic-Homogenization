import QuantitativeStochasticHomogenization.Ch10.Sec03.HatNegativeEstimate
import QuantitativeStochasticHomogenization.Ch10.Sec03.Lemma1013
import QuantitativeStochasticHomogenization.Ch10.Sec02.CoarseBridge
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma108Forms
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma1010Averages

/-!
# The cell averages of the flux of the maximizer

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.4, the flux analogue of `sum_euclideanSq_vectorAverage_pair_le`.

For a field `a`, `k r : ℕ`, block vectors `X, X*, c, c'` and a maximizer `S = (S₁, S₂)` of
`J(□_{k+r}, X, X*)`, the flux of `S` is the field `A(x) S(x)` (`blockFluxField`), with `A(x)` the
block matrix `blockMatrixField` of (10.19). The mean over the cells `z + □_k` of the squared
averages of the two blocks of `A S - c` is bounded by

`3 (2 K (3^{-rd} Σ_z J(z + □_k, X, X*) - J(□_{k+r}, X, X*)) +
  3^{-rd} Σ_z |(X* - A(z + □_k) X) - c'|² + |c' - c|²)`, with `K = 3 + 2Λ²`
(`fluxBoundConst`), where `X* - A(D) X` (`fluxMeanVec`) is the average of the flux of the
maximizer on `D` (Lemma 10.10, (10.42)).

The proof follows that of `sum_euclideanSq_vectorAverage_pair_le`. On a cell `Q = z + □_k` with the
maximizer `T` of `J(Q, X, X*)`, the flux `A S` splits as `A (S - T) + A T`. The average of `A T` is
`X* - A(Q) X`. The average of `A (S - T)` is bounded in square by the average of `|A (S - T)|²`,
which is at most `K` times the average of `(S - T)·A (S - T)` (the pointwise bound
`|A(x) Y|² ≤ K Y·A(x) Y`, from the Cauchy–Schwarz inequality for the representative pairing). By
Lemma 10.13 the weighted sum of the latter is the subadditivity defect
`Σ_z w J(z + □_k) - J(□_{k+r})`. The bound is deterministic.
-/

open MeasureTheory
open scoped Topology ENNReal

noncomputable section

namespace QSH

open _root_.Homogenization (BlockVec blockVecDot blockMatVecMul)
open _root_.Homogenization.Book.Ch02 (Domain blockMatrixField)

variable {d : ℕ} {Λ : ℝ}

/-! ## Definitions -/

/-- The flux `x ↦ A(x) S(x)` of the pair `S = (S₁, S₂)`, with `A(x) = blockMatrixField (a.toCGCoeffOn D) x`
the block matrix of (10.19); the domain `D` only carries the coefficient structure. -/
def blockFluxField (a : GeneralCoefficientField d Λ) (D : Domain d) (S₁ S₂ : Vec d → Vec d)
    (x : Vec d) : BlockVec d :=
  blockMatVecMul (blockMatrixField (a.toCGCoeffOn D) x) (S₁ x, S₂ x)

/-- The average `X* - A(D) X` of the flux of the maximizer `S(·, D, X, X*)` (Lemma 10.10, (10.42)). -/
def fluxMeanVec (a : GeneralCoefficientField d Λ) (D : Domain d) (X Xs : BlockVec d) :
    BlockVec d :=
  Xs - blockMatVecMul (a.coarseMatrix D) X

/-- The constant `K = 3 + 2Λ²` of the pointwise bound `|A(x) Y|² ≤ K Y·A(x) Y`. -/
def fluxBoundConst (Λ : ℝ) : ℝ := 3 + 2 * Λ ^ 2

theorem fluxBoundConst_pos (Λ : ℝ) : 0 < fluxBoundConst Λ := by
  unfold fluxBoundConst
  positivity

/-! ## Elementary identities -/

theorem blockVecDot_single_zero (i : Fin d) (W : BlockVec d) :
    blockVecDot (Pi.single i (1 : ℝ), (0 : Vec d)) W = W.1 i := by
  obtain ⟨w₁, w₂⟩ := W
  simp [blockVecDot, _root_.Homogenization.vecDot_single_left,
    _root_.Homogenization.vecDot_zero_left]

theorem blockVecDot_zero_single (i : Fin d) (W : BlockVec d) :
    blockVecDot ((0 : Vec d), Pi.single i (1 : ℝ)) W = W.2 i := by
  obtain ⟨w₁, w₂⟩ := W
  simp [blockVecDot, _root_.Homogenization.vecDot_single_left,
    _root_.Homogenization.vecDot_zero_left]

theorem blockFluxField_fst_apply (a : GeneralCoefficientField d Λ) (D : Domain d)
    (S₁ S₂ : Vec d → Vec d) (x : Vec d) (i : Fin d) :
    (blockFluxField a D S₁ S₂ x).1 i =
      representativePairing (a x) (Pi.single i 1) 0 (S₁ x) (S₂ x) := by
  unfold blockFluxField
  rw [← blockVecDot_blockMatrixField (D := D) a x, blockVecDot_single_zero]

theorem blockFluxField_snd_apply (a : GeneralCoefficientField d Λ) (D : Domain d)
    (S₁ S₂ : Vec d → Vec d) (x : Vec d) (i : Fin d) :
    (blockFluxField a D S₁ S₂ x).2 i =
      representativePairing (a x) 0 (Pi.single i 1) (S₁ x) (S₂ x) := by
  unfold blockFluxField
  rw [← blockVecDot_blockMatrixField (D := D) a x, blockVecDot_zero_single]

/-- The flux is additive in the field. -/
theorem blockFluxField_split (a : GeneralCoefficientField d Λ) (D : Domain d)
    (S₁ S₂ T₁ T₂ : Vec d → Vec d) (x : Vec d) :
    blockFluxField a D S₁ S₂ x =
      blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x +
        blockFluxField a D T₁ T₂ x := by
  unfold blockFluxField
  have h : ((S₁ x, S₂ x) : BlockVec d) = (S₁ x - T₁ x, S₂ x - T₂ x) + (T₁ x, T₂ x) :=
    Prod.ext (by simp) (by simp)
  rw [h, _root_.Homogenization.blockMatVecMul_add]

private theorem sq_apply_le_euclideanSq_fluxCell (v : Vec d) (i : Fin d) :
    v i ^ 2 ≤ euclideanSq v := by
  simp only [euclideanSq, dot]
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-! ## The pointwise bound `|A(x) Y|² ≤ K Y·A(x) Y` -/

private theorem euclideanSq_blockMatVecMul_field_le (a : GeneralCoefficientField d Λ)
    (D : Domain d) (x : Vec d) (Y₁ Y₂ : Vec d) :
    euclideanSq (blockMatVecMul (blockMatrixField (a.toCGCoeffOn D) x) (Y₁, Y₂)).1 +
        euclideanSq (blockMatVecMul (blockMatrixField (a.toCGCoeffOn D) x) (Y₁, Y₂)).2 ≤
      fluxBoundConst Λ * representativePairing (a x) Y₁ Y₂ Y₁ Y₂ := by
  unfold fluxBoundConst
  set W := blockMatVecMul (blockMatrixField (a.toCGCoeffOn D) x) (Y₁, Y₂) with hW
  have hK : (0 : ℝ) < 3 + 2 * Λ ^ 2 := by positivity
  have hWW : euclideanSq W.1 + euclideanSq W.2 = representativePairing (a x) W.1 W.2 Y₁ Y₂ := by
    rw [← blockVecDot_blockMatrixField (D := D) a x W.1 W.2 Y₁ Y₂, ← hW,
      ← blockVecDot_self_eq_euclideanSq W]
  have hcross := a.representativePairing_cross_le x (ε := (3 + 2 * Λ ^ 2) / 2) (by positivity)
    W.1 W.2 Y₁ Y₂
  have hself := a.representativePairing_self_le_const x W.1 W.2
  rw [← hWW] at hcross
  have h4 : (4 * ((3 + 2 * Λ ^ 2) / 2))⁻¹ * (3 + 2 * Λ ^ 2) = 1 / 2 := by
    field_simp
    ring
  have h5 : (4 * ((3 + 2 * Λ ^ 2) / 2))⁻¹ * representativePairing (a x) W.1 W.2 W.1 W.2 ≤
      (euclideanSq W.1 + euclideanSq W.2) / 2 :=
    calc (4 * ((3 + 2 * Λ ^ 2) / 2))⁻¹ * representativePairing (a x) W.1 W.2 W.1 W.2
        ≤ (4 * ((3 + 2 * Λ ^ 2) / 2))⁻¹ *
            ((3 + 2 * Λ ^ 2) * (euclideanSq W.1 + euclideanSq W.2)) :=
          mul_le_mul_of_nonneg_left hself (by positivity)
      _ = ((4 * ((3 + 2 * Λ ^ 2) / 2))⁻¹ * (3 + 2 * Λ ^ 2)) *
            (euclideanSq W.1 + euclideanSq W.2) := by ring
      _ = (euclideanSq W.1 + euclideanSq W.2) / 2 := by rw [h4]; ring
  nlinarith [hcross, h5]

/-- **The pointwise bound** `|A(x) Y|² ≤ K Y·A(x) Y`, `K = 3 + 2Λ²`, for the flux. -/
theorem euclideanSq_blockFluxField_le (a : GeneralCoefficientField d Λ) (D : Domain d)
    (Y₁ Y₂ : Vec d → Vec d) (x : Vec d) :
    euclideanSq (blockFluxField a D Y₁ Y₂ x).1 + euclideanSq (blockFluxField a D Y₁ Y₂ x).2 ≤
      fluxBoundConst Λ * representativePairing (a x) (Y₁ x) (Y₂ x) (Y₁ x) (Y₂ x) :=
  euclideanSq_blockMatVecMul_field_le a D x (Y₁ x) (Y₂ x)

/-! ## Integrability of the flux -/

theorem integrable_blockFluxField_fst (a : GeneralCoefficientField d Λ) (D : Domain d)
    {Q : Set (Vec d)} (hQ : volume Q ≠ ⊤) {U₁ U₂ : Vec d → Vec d} (h₁ : MemLp U₁ 2 (volume.restrict Q))
    (h₂ : MemLp U₂ 2 (volume.restrict Q)) (i : Fin d) :
    Integrable (fun x => (blockFluxField a D U₁ U₂ x).1 i) (volume.restrict Q) := by
  have := isFiniteMeasure_restrict.mpr hQ
  have h := a.integrable_representativePairing (memLp_const (Pi.single i (1 : ℝ)))
    (memLp_const (0 : Vec d)) h₁ h₂
  exact h.congr (Filter.Eventually.of_forall fun x => (blockFluxField_fst_apply a D U₁ U₂ x i).symm)

theorem integrable_blockFluxField_snd (a : GeneralCoefficientField d Λ) (D : Domain d)
    {Q : Set (Vec d)} (hQ : volume Q ≠ ⊤) {U₁ U₂ : Vec d → Vec d} (h₁ : MemLp U₁ 2 (volume.restrict Q))
    (h₂ : MemLp U₂ 2 (volume.restrict Q)) (i : Fin d) :
    Integrable (fun x => (blockFluxField a D U₁ U₂ x).2 i) (volume.restrict Q) := by
  have := isFiniteMeasure_restrict.mpr hQ
  have h := a.integrable_representativePairing (memLp_const (0 : Vec d))
    (memLp_const (Pi.single i (1 : ℝ))) h₁ h₂
  exact h.congr (Filter.Eventually.of_forall fun x => (blockFluxField_snd_apply a D U₁ U₂ x i).symm)

theorem memLp_blockFluxField_fst (a : GeneralCoefficientField d Λ) (D : Domain d)
    {Q : Set (Vec d)} (hQ : volume Q ≠ ⊤) {U₁ U₂ : Vec d → Vec d} (h₁ : MemLp U₁ 2 (volume.restrict Q))
    (h₂ : MemLp U₂ 2 (volume.restrict Q)) (i : Fin d) :
    MemLp (fun x => (blockFluxField a D U₁ U₂ x).1 i) 2 (volume.restrict Q) := by
  have := isFiniteMeasure_restrict.mpr hQ
  have hi := integrable_blockFluxField_fst a D hQ h₁ h₂ i
  have hrp := a.integrable_representativePairing h₁ h₂ h₁ h₂
  refine (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).2 ?_
  refine (hrp.const_mul (fluxBoundConst Λ)).mono' (hi.aestronglyMeasurable.pow 2)
    (Filter.Eventually.of_forall fun x => ?_)
  show ‖(blockFluxField a D U₁ U₂ x).1 i ^ 2‖ ≤
    fluxBoundConst Λ * representativePairing (a x) (U₁ x) (U₂ x) (U₁ x) (U₂ x)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := euclideanSq_blockFluxField_le a D U₁ U₂ x
  have h1 := sq_apply_le_euclideanSq_fluxCell (blockFluxField a D U₁ U₂ x).1 i
  have h2 := euclideanSq_nonneg (blockFluxField a D U₁ U₂ x).2
  linarith

theorem memLp_blockFluxField_snd (a : GeneralCoefficientField d Λ) (D : Domain d)
    {Q : Set (Vec d)} (hQ : volume Q ≠ ⊤) {U₁ U₂ : Vec d → Vec d} (h₁ : MemLp U₁ 2 (volume.restrict Q))
    (h₂ : MemLp U₂ 2 (volume.restrict Q)) (i : Fin d) :
    MemLp (fun x => (blockFluxField a D U₁ U₂ x).2 i) 2 (volume.restrict Q) := by
  have := isFiniteMeasure_restrict.mpr hQ
  have hi := integrable_blockFluxField_snd a D hQ h₁ h₂ i
  have hrp := a.integrable_representativePairing h₁ h₂ h₁ h₂
  refine (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).2 ?_
  refine (hrp.const_mul (fluxBoundConst Λ)).mono' (hi.aestronglyMeasurable.pow 2)
    (Filter.Eventually.of_forall fun x => ?_)
  show ‖(blockFluxField a D U₁ U₂ x).2 i ^ 2‖ ≤
    fluxBoundConst Λ * representativePairing (a x) (U₁ x) (U₂ x) (U₁ x) (U₂ x)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h := euclideanSq_blockFluxField_le a D U₁ U₂ x
  have h1 := sq_apply_le_euclideanSq_fluxCell (blockFluxField a D U₁ U₂ x).2 i
  have h2 := euclideanSq_nonneg (blockFluxField a D U₁ U₂ x).1
  linarith

/-! ## The average of the flux of a maximizer -/

/-- The first block of the average of the flux of a maximizer is the first block of `X* - A(D) X`. -/
theorem setAverage_blockFluxField_fst_eq (a : GeneralCoefficientField d Λ) (D D' : Domain d)
    {U : Set (Vec d)} (hU : (D : Set (Vec d)) = U) (X Xs : BlockVec d) {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer U X.1 X.2 Xs.1 Xs.2 S₁ S₂) (i : Fin d) :
    ⨍ x in U, (blockFluxField a D' S₁ S₂ x).1 i = (fluxMeanVec a D X Xs).1 i := by
  subst hU
  have h := a.lemma_10_10_fluxAverage_general D hS (Pi.single i 1) 0
  simp only [blockFluxField_fst_apply]
  have e1 : blockVecDot (Pi.single i (1 : ℝ), (0 : Vec d))
      (blockMatVecMul (a.coarseMatrix D) (X.1, X.2)) = (blockMatVecMul (a.coarseMatrix D) X).1 i := by
    rw [Prod.mk.eta, blockVecDot_single_zero]
  have e2 : dot (Pi.single i (1 : ℝ)) Xs.1 = Xs.1 i := by simp [dot, Pi.single_apply]
  have e3 : dot (0 : Vec d) Xs.2 = 0 := by simp [dot]
  rw [e1, e2, e3] at h
  unfold fluxMeanVec
  simp only [Prod.fst_sub, Pi.sub_apply]
  linarith

/-- The second block of the average of the flux of a maximizer is the second block of
`X* - A(D) X`. -/
theorem setAverage_blockFluxField_snd_eq (a : GeneralCoefficientField d Λ) (D D' : Domain d)
    {U : Set (Vec d)} (hU : (D : Set (Vec d)) = U) (X Xs : BlockVec d) {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer U X.1 X.2 Xs.1 Xs.2 S₁ S₂) (i : Fin d) :
    ⨍ x in U, (blockFluxField a D' S₁ S₂ x).2 i = (fluxMeanVec a D X Xs).2 i := by
  subst hU
  have h := a.lemma_10_10_fluxAverage_general D hS 0 (Pi.single i 1)
  simp only [blockFluxField_snd_apply]
  have e1 : blockVecDot ((0 : Vec d), Pi.single i (1 : ℝ))
      (blockMatVecMul (a.coarseMatrix D) (X.1, X.2)) = (blockMatVecMul (a.coarseMatrix D) X).2 i := by
    rw [Prod.mk.eta, blockVecDot_zero_single]
  have e2 : dot (Pi.single i (1 : ℝ)) Xs.2 = Xs.2 i := by simp [dot, Pi.single_apply]
  have e3 : dot (0 : Vec d) Xs.1 = 0 := by simp [dot]
  rw [e1, e2, e3] at h
  unfold fluxMeanVec
  simp only [Prod.snd_sub, Pi.sub_apply]
  linarith

/-! ## Averages on a cell -/

private theorem setAverage_add_integrable_flux {Q : Set (Vec d)} {f g : Vec d → ℝ}
    (hf : Integrable f (volume.restrict Q)) (hg : Integrable g (volume.restrict Q)) :
    ⨍ x in Q, (f x + g x) = (⨍ x in Q, f x) + ⨍ x in Q, g x := by
  rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_add hf hg, smul_add]

private theorem setAverage_sub_const_flux {Q : Set (Vec d)} (hQ0 : volume Q ≠ 0)
    (hQ : volume Q ≠ ⊤) {f : Vec d → ℝ} (hf : Integrable f (volume.restrict Q)) (c : ℝ) :
    ⨍ x in Q, (f x - c) = (⨍ x in Q, f x) - c := by
  have := isFiniteMeasure_restrict.mpr hQ
  have hV : 0 < volume.real Q := ENNReal.toReal_pos hQ0 hQ
  rw [setAverage_eq, setAverage_eq, integral_sub hf (integrable_const _), integral_const,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, measureReal_restrict_apply_univ]
  field_simp

/-- Jensen: `|⨍_Q G|² ≤ ⨍_Q |G|²`. -/
private theorem euclideanSq_setAverage_le_flux {Q : Set (Vec d)} (hQ0 : volume Q ≠ 0)
    (hQ : volume Q ≠ ⊤) {G : Vec d → Vec d}
    (hG : ∀ i, MemLp (fun x => G x i) 2 (volume.restrict Q)) :
    euclideanSq (fun i => ⨍ x in Q, G x i) ≤ ⨍ x in Q, euclideanSq (G x) := by
  have := isFiniteMeasure_restrict.mpr hQ
  have hint : ∀ i, Integrable (fun x => G x i ^ 2) (volume.restrict Q) := fun i =>
    (hG i).integrable_sq
  have hA2 : ∀ i, (⨍ x in Q, G x i) ^ 2 ≤ ⨍ x in Q, G x i ^ 2 := fun i =>
    sq_setAverage_le hQ0 hQ ((hG i).integrable one_le_two) (hG i).integrable_sq
  have hsum : ⨍ x in Q, euclideanSq (G x) = ∑ i, ⨍ x in Q, G x i ^ 2 := by
    rw [setAverage_eq, smul_eq_mul]
    simp only [euclideanSq, dot, ← sq]
    rw [integral_finsetSum _ fun i _ => hint i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [setAverage_eq, smul_eq_mul]
  rw [hsum]
  simp only [euclideanSq, dot, ← sq]
  exact Finset.sum_le_sum fun i _ => hA2 i

/-- **The cell estimate**: if `m` is the average of the flux of `T` on `Q`, the squared averages
of the two blocks of `A S - c` over `Q` are at most
`3 (2 K ⨍_Q ½ (S - T)·A (S - T) + |m - c'|² + |c' - c|²)`. -/
theorem euclideanSq_vectorAverage_blockFluxField_le (a : GeneralCoefficientField d Λ)
    (D : Domain d) {Q : Set (Vec d)} (hQ0 : volume Q ≠ 0) (hQ : volume Q ≠ ⊤)
    {S₁ S₂ T₁ T₂ : Vec d → Vec d} (hS₁ : MemLp S₁ 2 (volume.restrict Q))
    (hS₂ : MemLp S₂ 2 (volume.restrict Q)) (hT₁ : MemLp T₁ 2 (volume.restrict Q))
    (hT₂ : MemLp T₂ 2 (volume.restrict Q)) (c c' m : BlockVec d)
    (hm₁ : ∀ i, ⨍ x in Q, (blockFluxField a D T₁ T₂ x).1 i = m.1 i)
    (hm₂ : ∀ i, ⨍ x in Q, (blockFluxField a D T₁ T₂ x).2 i = m.2 i) :
    euclideanSq (vectorAverage Q (fun x => (blockFluxField a D S₁ S₂ x).1 - c.1)) +
        euclideanSq (vectorAverage Q (fun x => (blockFluxField a D S₁ S₂ x).2 - c.2)) ≤
      3 * (2 * fluxBoundConst Λ * (⨍ x in Q, (1 / 2 : ℝ) * representativePairing (a x)
          (S₁ x - T₁ x) (S₂ x - T₂ x) (S₁ x - T₁ x) (S₂ x - T₂ x)) +
        (euclideanSq (m.1 - c'.1) + euclideanSq (m.2 - c'.2)) +
        (euclideanSq (c'.1 - c.1) + euclideanSq (c'.2 - c.2))) := by
  have := isFiniteMeasure_restrict.mpr hQ
  have hY₁ : MemLp (fun x => S₁ x - T₁ x) 2 (volume.restrict Q) := hS₁.sub hT₁
  have hY₂ : MemLp (fun x => S₂ x - T₂ x) 2 (volume.restrict Q) := hS₂.sub hT₂
  have hG₁ := memLp_blockFluxField_fst a D hQ hY₁ hY₂
  have hG₂ := memLp_blockFluxField_snd a D hQ hY₁ hY₂
  have hJ₁ := euclideanSq_setAverage_le_flux hQ0 hQ
    (G := fun x => (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).1) hG₁
  have hJ₂ := euclideanSq_setAverage_le_flux hQ0 hQ
    (G := fun x => (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).2) hG₂
  have hi₁ : Integrable (fun x => euclideanSq
      (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).1)
      (volume.restrict Q) :=
    integrable_euclideanSq_of_components
      (X := fun x => (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).1) hG₁
  have hi₂ : Integrable (fun x => euclideanSq
      (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).2)
      (volume.restrict Q) :=
    integrable_euclideanSq_of_components
      (X := fun x => (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).2) hG₂
  have hrp : Integrable (fun x => (1 / 2 : ℝ) * representativePairing (a x)
      (S₁ x - T₁ x) (S₂ x - T₂ x) (S₁ x - T₁ x) (S₂ x - T₂ x)) (volume.restrict Q) :=
    (a.integrable_representativePairing hY₁ hY₂ hY₁ hY₂).const_mul _
  have hsplit : (⨍ x in Q, euclideanSq
        (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).1) +
      (⨍ x in Q, euclideanSq
        (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).2) =
      ⨍ x in Q, (euclideanSq
          (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).1 +
        euclideanSq (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).2) := by
    rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_add hi₁ hi₂, smul_add]
  have hpt : ∀ x, euclideanSq
        (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).1 +
      euclideanSq (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).2 ≤
      2 * fluxBoundConst Λ * ((1 / 2 : ℝ) * representativePairing (a x)
        (S₁ x - T₁ x) (S₂ x - T₂ x) (S₁ x - T₁ x) (S₂ x - T₂ x)) := fun x => by
    have h := euclideanSq_blockFluxField_le a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x
    linarith
  have hmain : euclideanSq (fun i => ⨍ x in Q,
        (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).1 i) +
      euclideanSq (fun i => ⨍ x in Q,
        (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).2 i) ≤
      2 * fluxBoundConst Λ * ⨍ x in Q, (1 / 2 : ℝ) * representativePairing (a x)
        (S₁ x - T₁ x) (S₂ x - T₂ x) (S₁ x - T₁ x) (S₂ x - T₂ x) := by
    refine (add_le_add hJ₁ hJ₂).trans ?_
    rw [hsplit]
    calc ⨍ x in Q, (euclideanSq
          (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).1 +
        euclideanSq (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).2)
        ≤ ⨍ x in Q, 2 * fluxBoundConst Λ * ((1 / 2 : ℝ) * representativePairing (a x)
          (S₁ x - T₁ x) (S₂ x - T₂ x) (S₁ x - T₁ x) (S₂ x - T₂ x)) :=
          setAverage_mono_of_integrableOn (hi₁.add hi₂) (hrp.const_mul _) hpt
      _ = 2 * fluxBoundConst Λ * ⨍ x in Q, (1 / 2 : ℝ) * representativePairing (a x)
          (S₁ x - T₁ x) (S₂ x - T₂ x) (S₁ x - T₁ x) (S₂ x - T₂ x) := by
          rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, integral_const_mul]
          ring
  have e₁ : vectorAverage Q (fun x => (blockFluxField a D S₁ S₂ x).1 - c.1) =
      (fun i => ⨍ x in Q,
        (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).1 i) +
        (m.1 - c'.1) + (c'.1 - c.1) := by
    funext i
    have hF : ∀ x, (blockFluxField a D S₁ S₂ x).1 i - c.1 i =
        ((blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).1 i +
          (blockFluxField a D T₁ T₂ x).1 i) - c.1 i := fun x => by
      rw [blockFluxField_split a D S₁ S₂ T₁ T₂ x]
      rfl
    simp only [vectorAverage, Pi.add_apply, Pi.sub_apply]
    rw [show (⨍ x in Q, ((blockFluxField a D S₁ S₂ x).1 i - c.1 i)) =
        ⨍ x in Q, (((blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).1 i +
          (blockFluxField a D T₁ T₂ x).1 i) - c.1 i) from
        congrArg (fun f : Vec d → ℝ => ⨍ x in Q, f x) (funext hF),
      setAverage_sub_const_flux hQ0 hQ
        (f := fun x => (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).1 i +
          (blockFluxField a D T₁ T₂ x).1 i)
        ((integrable_blockFluxField_fst a D hQ hY₁ hY₂ i).add
          (integrable_blockFluxField_fst a D hQ hT₁ hT₂ i)),
      setAverage_add_integrable_flux (integrable_blockFluxField_fst a D hQ hY₁ hY₂ i)
        (integrable_blockFluxField_fst a D hQ hT₁ hT₂ i), hm₁ i]
    ring
  have e₂ : vectorAverage Q (fun x => (blockFluxField a D S₁ S₂ x).2 - c.2) =
      (fun i => ⨍ x in Q,
        (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).2 i) +
        (m.2 - c'.2) + (c'.2 - c.2) := by
    funext i
    have hF : ∀ x, (blockFluxField a D S₁ S₂ x).2 i - c.2 i =
        ((blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).2 i +
          (blockFluxField a D T₁ T₂ x).2 i) - c.2 i := fun x => by
      rw [blockFluxField_split a D S₁ S₂ T₁ T₂ x]
      rfl
    simp only [vectorAverage, Pi.add_apply, Pi.sub_apply]
    rw [show (⨍ x in Q, ((blockFluxField a D S₁ S₂ x).2 i - c.2 i)) =
        ⨍ x in Q, (((blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).2 i +
          (blockFluxField a D T₁ T₂ x).2 i) - c.2 i) from
        congrArg (fun f : Vec d → ℝ => ⨍ x in Q, f x) (funext hF),
      setAverage_sub_const_flux hQ0 hQ
        (f := fun x => (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).2 i +
          (blockFluxField a D T₁ T₂ x).2 i)
        ((integrable_blockFluxField_snd a D hQ hY₁ hY₂ i).add
          (integrable_blockFluxField_snd a D hQ hT₁ hT₂ i)),
      setAverage_add_integrable_flux (integrable_blockFluxField_snd a D hQ hY₁ hY₂ i)
        (integrable_blockFluxField_snd a D hQ hT₁ hT₂ i), hm₂ i]
    ring
  have h1 := euclideanSq_add_add_le_three
    (fun i => ⨍ x in Q,
      (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).1 i)
    (m.1 - c'.1) (c'.1 - c.1)
  have h2 := euclideanSq_add_add_le_three
    (fun i => ⨍ x in Q,
      (blockFluxField a D (fun y => S₁ y - T₁ y) (fun y => S₂ y - T₂ y) x).2 i)
    (m.2 - c'.2) (c'.2 - c.2)
  rw [e₁, e₂]
  linarith [h1, h2, hmain]

/-! ## The cell averages of the flux on the partition -/

/-- **The cell averages of `A S - c`**, the flux analogue of
`sum_euclideanSq_vectorAverage_pair_le`: the mean over the cells `z + □_k` of `□_{k+r}` of the squared
averages of the two blocks of `A(x) S(x) - c` is at most
`3 (2 K (Σ_z w J(z + □_k) - J(□_{k+r})) + Σ_z w |(X* - A(z + □_k) X) - c'|² + |c' - c|²)`,
with `w = 3^{-rd}` and `K = 3 + 2Λ²`. The domain `D` only carries the coefficient structure. -/
theorem sum_euclideanSq_vectorAverage_blockFluxField_pair_le (a : GeneralCoefficientField d Λ)
    (D : Domain d) (k r : ℕ) (X Xs c c' : BlockVec d) {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer (triadicCube d (k + r)) X.1 X.2 Xs.1 Xs.2 S₁ S₂) :
    1 / ((3 : ℝ) ^ r) ^ d * ∑ z : Fin d → Fin (3 ^ r),
        (euclideanSq (vectorAverage (partitionCube k r z)
            (fun x => (blockFluxField a D S₁ S₂ x).1 - c.1)) +
          euclideanSq (vectorAverage (partitionCube k r z)
            (fun x => (blockFluxField a D S₁ S₂ x).2 - c.2))) ≤
      3 * (2 * fluxBoundConst Λ * (∑ z : Fin d → Fin (3 ^ r), 1 / ((3 : ℝ) ^ r) ^ d *
          a.blockJ (partitionCube k r z) X Xs - a.blockJ (triadicCube d (k + r)) X Xs) +
        ∑ z : Fin d → Fin (3 ^ r), 1 / ((3 : ℝ) ^ r) ^ d *
          (euclideanSq ((fluxMeanVec a (partitionDomain d k r z) X Xs).1 - c'.1) +
            euclideanSq ((fluxMeanVec a (partitionDomain d k r z) X Xs).2 - c'.2)) +
        (euclideanSq (c'.1 - c.1) + euclideanSq (c'.2 - c.2))) := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 / ((3 : ℝ) ^ r) ^ d := ⟨_, rfl⟩
  rw [← hw]
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hUfin : volume (triadicCube d (k + r)) ≠ ⊤ := volume_triadicCube_ne_top d (k + r)
  choose T₁ T₂ hT using fun z : Fin d → Fin (3 ^ r) =>
    a.exists_isResponseMaximizer (partitionDomain d k r z) X.1 X.2 Xs.1 Xs.2
  have hT' : ∀ z, a.IsResponseMaximizer (partitionCube k r z) X.1 X.2 Xs.1 Xs.2 (T₁ z) (T₂ z) :=
    fun z => by
      have h := hT z
      rwa [coe_partitionDomain] at h
  have hS' : a.IsResponseMaximizer ((triadicCubeDomain d (k + r) : Domain d) : Set (Vec d))
      X.1 X.2 Xs.1 Xs.2 S₁ S₂ := hS
  have hdisj : Pairwise (Function.onFun Disjoint fun z : Fin d → Fin (3 ^ r) =>
      ((partitionDomain d k r z : Domain d) : Set (Vec d))) := by
    intro z z' hzz'
    have h := pairwise_disjoint_partitionCube (d := d) k r hzz'
    simpa only [Function.onFun, coe_partitionDomain] using h
  have hsub : ∀ z : Fin d → Fin (3 ^ r), ((partitionDomain d k r z : Domain d) : Set (Vec d)) ⊆
      ((triadicCubeDomain d (k + r) : Domain d) : Set (Vec d)) := fun z => by
    rw [coe_partitionDomain, coe_triadicCubeDomain]
    exact partitionCube_subset k r z
  have hcover : volume (((triadicCubeDomain d (k + r) : Domain d) : Set (Vec d)) \
      ⋃ z : Fin d → Fin (3 ^ r), ((partitionDomain d k r z : Domain d) : Set (Vec d))) = 0 := by
    simp only [coe_partitionDomain, coe_triadicCubeDomain]
    exact volume_triadicCube_diff_partitionCube k r
  have h13 := a.lemma_10_13 (triadicCubeDomain d (k + r)) (partitionDomain d k r) hdisj hsub
    hcover hS' hT
  simp only [coe_partitionDomain, coe_triadicCubeDomain, volumeReal_partitionCube_div] at h13
  rw [← hw] at h13
  have hJ13 : ∑ z : Fin d → Fin (3 ^ r), w * ⨍ x in partitionCube k r z, (1 / 2 : ℝ) *
      representativePairing (a x) (S₁ x - T₁ z x) (S₂ x - T₂ z x) (S₁ x - T₁ z x)
        (S₂ x - T₂ z x) =
      ∑ z : Fin d → Fin (3 ^ r), w * (a.blockJ (partitionCube k r z) X Xs -
        a.blockJ (triadicCube d (k + r)) X Xs) := h13
  have hQfin : ∀ z : Fin d → Fin (3 ^ r), volume (partitionCube k r z) ≠ ⊤ := fun z =>
    ne_top_of_le_ne_top hUfin (measure_mono (partitionCube_subset k r z))
  have hQ0 : ∀ z : Fin d → Fin (3 ^ r), volume (partitionCube k r z) ≠ 0 := fun z =>
    ((isOpen_partitionCube k r z).measure_pos volume (partitionCube_nonempty k r z)).ne'
  have hS₁ : MemLp S₁ 2 (volume.restrict (triadicCube d (k + r))) := hS.1.1.1
  have hS₂ : MemLp S₂ 2 (volume.restrict (triadicCube d (k + r))) := hS.1.2.1.1
  have hSk₁ : ∀ z : Fin d → Fin (3 ^ r), MemLp S₁ 2 (volume.restrict (partitionCube k r z)) :=
    fun z => hS₁.mono_measure (Measure.restrict_mono (partitionCube_subset k r z) le_rfl)
  have hSk₂ : ∀ z : Fin d → Fin (3 ^ r), MemLp S₂ 2 (volume.restrict (partitionCube k r z)) :=
    fun z => hS₂.mono_measure (Measure.restrict_mono (partitionCube_subset k r z) le_rfl)
  have hT₁ : ∀ z : Fin d → Fin (3 ^ r), MemLp (T₁ z) 2 (volume.restrict (partitionCube k r z)) :=
    fun z => (hT' z).1.1.1
  have hT₂ : ∀ z : Fin d → Fin (3 ^ r), MemLp (T₂ z) 2 (volume.restrict (partitionCube k r z)) :=
    fun z => (hT' z).1.2.1.1
  have hpt : ∀ z : Fin d → Fin (3 ^ r),
      euclideanSq (vectorAverage (partitionCube k r z)
          (fun x => (blockFluxField a D S₁ S₂ x).1 - c.1)) +
        euclideanSq (vectorAverage (partitionCube k r z)
          (fun x => (blockFluxField a D S₁ S₂ x).2 - c.2)) ≤
      3 * (2 * fluxBoundConst Λ * (⨍ x in partitionCube k r z, (1 / 2 : ℝ) *
          representativePairing (a x) (S₁ x - T₁ z x) (S₂ x - T₂ z x) (S₁ x - T₁ z x)
            (S₂ x - T₂ z x)) +
        (euclideanSq ((fluxMeanVec a (partitionDomain d k r z) X Xs).1 - c'.1) +
          euclideanSq ((fluxMeanVec a (partitionDomain d k r z) X Xs).2 - c'.2)) +
        (euclideanSq (c'.1 - c.1) + euclideanSq (c'.2 - c.2))) := fun z =>
    euclideanSq_vectorAverage_blockFluxField_le a D (hQ0 z) (hQfin z) (hSk₁ z) (hSk₂ z)
      (hT₁ z) (hT₂ z) c c' (fluxMeanVec a (partitionDomain d k r z) X Xs)
      (fun i => setAverage_blockFluxField_fst_eq a (partitionDomain d k r z) D
        (coe_partitionDomain k r z) X Xs (hT' z) i)
      (fun i => setAverage_blockFluxField_snd_eq a (partitionDomain d k r z) D
        (coe_partitionDomain k r z) X Xs (hT' z) i)
  exact weighted_sum_aux (sum_weight_eq_one hw) hw0 hpt hJ13

end QSH
