import QuantitativeStochasticHomogenization.Ch10.Sec04.Statements
import QuantitativeStochasticHomogenization.Ch10.Sec04.CoarseDeviation
import QuantitativeStochasticHomogenization.Ch10.Sec04.FluxCellAverages
import QuantitativeStochasticHomogenization.Ch02.Sec03.HatNormAlgebra
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleDeviationBound

/-!
# Section 10.4: the deterministic `Ĥ⁻¹` bound of a maximizer

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.4, the block analogue of the bound (2.67) in the proof of Theorem 2.17
(`vectorHat_defectMaximizer_le`): there are `K₁, K₂ < ∞` depending on `(d, Λ)` only such that for
every law `P` satisfying (0.10)-(0.11), `m ∈ ℕ`, `X, X* ∈ B₁`, every coefficient field `a` and every
maximizer `S = S(·, □_m, X, X*)`,
`‖S - S(X, X*)‖_{Ĥ̲⁻¹(□_m)} + ‖AS - Ā S(X, X*)‖_{Ĥ̲⁻¹(□_m)} ≤
K₁ (1 + 3^m E₁₀(m)^{1/2}) + K₂ 3^m (|A(□_m) - Ā| + |A*(□_m)⁻¹ - Ā⁻¹|)^{1/2}`
(`blockHat_responseMaximizer_le`).

The proof is that of Theorem 2.17 (`vectorHat_defectMaximizer_le`), in block form:
* the block Proposition 1.10 for `S(·, □_m, Y, 0)`: the multiscale Poincaré inequality (Proposition
  1.12, in the form of its hypothesis `HatPoincare`) applied to the two blocks of `S - S(Y, 0)` and of
  `AS - Ā S(Y, 0)` without squaring, the cell averages of Lemma 10.10, bounded through the
  subadditivity defect by the quadratic form (10.41) of `J` and by the distances of the cell matrices
  to `Ā`, and the sum `Σ_k 3^k (scale deviation at scale k)^{1/2} ≤ 3^m E₁₀(m)^{1/2}`
  (`hatNegativeBlockNorm_effectiveMeanVec_le`, `hatNegativeBlockNorm_flux_le` with `X* = 0`);
* the block (2.18): the maximizer is linear in `(X, X*)`, so that
  `S(·, X, X*) = S(·, X, 0) + S(·, Ā⁻¹X*, X*) - S(·, Ā⁻¹X*, 0)` (`responseMaximizer_ae_eq_split`;
  `Ā⁻¹X*` need not lie in `B₁`, so the last two maximizers are taken at `k⁻¹(Ā⁻¹X*, X*)` and
  multiplied by `k`);
* the block (2.19): `3^{-m}‖S(·, Ā⁻¹X*, X*)‖_{Ĥ̲⁻¹(□_m)} ≤ C ‖S‖_{L̲²(□_m)} ≤ C J(□_m, Ā⁻¹X*, X*)^{1/2}`,
  and the same for the flux (`hatNegativeBlockNorm_zero_le`), with
  `J(□_m, Ā⁻¹X*, X*) ≤ ½ (|A(□_m) - Ā| + |A*(□_m)⁻¹ - Ā⁻¹|)` by (10.41), since `J` computed with `Ā`
  vanishes at `(Ā⁻¹X*, X*)` (`blockJ_le_of_blockMatVecMul_effective`).
Only the existence of `Ā` (`effectiveBlockMatrix_holds`), its symmetry and the invertibility of `Ā`
(`isUnit_det_effective`) are used.
-/

open MeasureTheory

noncomputable section

namespace QSH

open _root_.Homogenization
open _root_.Homogenization.Book.Ch02 (Domain blockMatInv blockMatrixField)

variable {d : ℕ} {Λ : ℝ}

/-! ## Elementary inequalities -/

theorem sum_sqrt_le_sqrt_mul_sqrt_sum (x : Fin d → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∑ j, Real.sqrt (x j) ≤ Real.sqrt (d : ℝ) * Real.sqrt (∑ j, x j) := by
  have h : (∑ j, Real.sqrt (x j)) ^ 2 ≤ (d : ℝ) * ∑ j, x j := by
    refine (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
      (f := fun j => Real.sqrt (x j))).trans (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin]
    congr 1
    exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hx j)
  rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

theorem sqrt_add_sqrt_le_two_mul_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a + Real.sqrt b ≤ 2 * Real.sqrt (a + b) := by
  have h1 : Real.sqrt a ≤ Real.sqrt (a + b) := Real.sqrt_le_sqrt (by linarith)
  have h2 : Real.sqrt b ≤ Real.sqrt (a + b) := Real.sqrt_le_sqrt (by linarith)
  linarith

theorem sqrt_add_le_add_sqrt' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

theorem sqrt_le_sqrt_three_mul_add {D G s t : ℝ} (hG : 0 ≤ G) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : D ≤ 3 * G * (s + t)) :
    Real.sqrt D ≤ Real.sqrt (3 * G) * (Real.sqrt s + Real.sqrt t) :=
  calc Real.sqrt D ≤ Real.sqrt (3 * G * (s + t)) := Real.sqrt_le_sqrt h
    _ = Real.sqrt (3 * G) * Real.sqrt (s + t) := Real.sqrt_mul (by positivity) _
    _ ≤ Real.sqrt (3 * G) * (Real.sqrt s + Real.sqrt t) :=
        mul_le_mul_of_nonneg_left (sqrt_add_le_add_sqrt' hs ht) (Real.sqrt_nonneg _)

theorem sum_three_pow_le_three_pow (m : ℕ) : ∑ k ∈ Finset.range m, (3 : ℝ) ^ k ≤ (3 : ℝ) ^ m := by
  rw [geom_sum_eq (by norm_num : (3 : ℝ) ≠ 1)]
  have h3 : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3 - 1)]
  nlinarith

/-! ## The cell averages and the hat bound without squares -/

/-- `3^{-d(m-n)} Σ_z ((f)_{z + □_n})²`, the scale term of Proposition 1.12 on `□_m`. -/
def cellSquaredAverages (m n : ℕ) (f : Vec d → ℝ) : ℝ :=
  1 / ((3 : ℝ) ^ (m - n)) ^ d * ∑ k : Fin d → Fin (3 ^ (m - n)),
    (⨍ x in partitionCube n (m - n) k, f x) ^ 2

/-- `3^{-d(m-k)} Σ_z |(G)_{z + □_k}|²` for a vector field `G`. -/
def cellAverageDeviation (m k : ℕ) (G : Vec d → Vec d) : ℝ :=
  1 / ((3 : ℝ) ^ (m - k)) ^ d * ∑ z : Fin d → Fin (3 ^ (m - k)),
    euclideanSq (vectorAverage (partitionCube k (m - k) z) G)

theorem cellSquaredAverages_nonneg (m n : ℕ) (f : Vec d → ℝ) : 0 ≤ cellSquaredAverages m n f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem cellAverageDeviation_nonneg (m k : ℕ) (G : Vec d → Vec d) :
    0 ≤ cellAverageDeviation m k G :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => euclideanSq_nonneg _)

theorem sum_cellSquaredAverages_eq (m k : ℕ) (G : Vec d → Vec d) :
    ∑ j : Fin d, cellSquaredAverages m k (fun x => G x j) = cellAverageDeviation m k G := by
  unfold cellSquaredAverages cellAverageDeviation
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [euclideanSq, dot, vectorAverage, ← sq]

/-- The conclusion of Proposition 1.12 with the constant `C₁`, on every cube `□_m`. -/
def HatPoincare (d : ℕ) (C₁ : ℝ) : Prop :=
  ∀ (m : ℕ) (f : Vec d → ℝ), MemLp f 2 (volume.restrict (triadicCube d m)) →
    hatNegativeSobolevNorm (triadicCube d m) f ≤
      ENNReal.ofReal (C₁ * scalarRms volume (triadicCube d m) f +
        C₁ * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * Real.sqrt (cellSquaredAverages m n f))

/-- Proposition 1.12 for the vector field `F`, with the sum over the components bounded by the
Cauchy–Schwarz inequality. -/
theorem vectorHatNegativeSobolevNorm_le_of_hatPoincare {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (h112 : HatPoincare d C₁) (m : ℕ) {F : Vec d → Vec d}
    (hF : MemLp F 2 (volume.restrict (triadicCube d m))) :
    vectorHatNegativeSobolevNorm (triadicCube d m) F ≤
      ENNReal.ofReal (C₁ * Real.sqrt (d : ℝ) *
        (Real.sqrt (⨍ x in triadicCube d m, euclideanSq (F x)) +
          ∑ k ∈ Finset.range m, (3 : ℝ) ^ k * Real.sqrt (cellAverageDeviation m k F))) := by
  have hterm : ∀ j : Fin d, hatNegativeSobolevNorm (triadicCube d m) (fun x => F x j) ≤
      ENNReal.ofReal (C₁ * scalarRms volume (triadicCube d m) (fun x => F x j) +
        C₁ * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
          Real.sqrt (cellSquaredAverages m n (fun x => F x j))) :=
    fun j => h112 m _ (hF.eval j)
  have hnn : ∀ j : Fin d, 0 ≤ C₁ * scalarRms volume (triadicCube d m) (fun x => F x j) +
      C₁ * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
        Real.sqrt (cellSquaredAverages m n (fun x => F x j)) := fun j =>
    add_nonneg (mul_nonneg hC₁ (scalarRms_nonneg _ _))
      (mul_nonneg hC₁ (Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _)))
  unfold vectorHatNegativeSobolevNorm
  refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hnn j]
  refine ENNReal.ofReal_le_ofReal ?_
  have hr : ∑ j : Fin d, scalarRms volume (triadicCube d m) (fun x => F x j) ≤
      Real.sqrt (d : ℝ) * Real.sqrt (⨍ x in triadicCube d m, euclideanSq (F x)) := by
    have h : ∑ j : Fin d, Real.sqrt (⨍ x in triadicCube d m, F x j ^ 2) ≤
        Real.sqrt (d : ℝ) * Real.sqrt (∑ j : Fin d, ⨍ x in triadicCube d m, F x j ^ 2) :=
      sum_sqrt_le_sqrt_mul_sqrt_sum (fun j => ⨍ x in triadicCube d m, F x j ^ 2)
        (fun j => setAverage_nonneg_of_nonneg fun x => sq_nonneg _)
    rw [← setAverage_euclideanSq_eq_sum hF] at h
    exact h
  have hc : ∀ n, ∑ j : Fin d, Real.sqrt (cellSquaredAverages m n (fun x => F x j)) ≤
      Real.sqrt (d : ℝ) * Real.sqrt (cellAverageDeviation m n F) := fun n => by
    have h : ∑ j : Fin d, Real.sqrt (cellSquaredAverages m n (fun x => F x j)) ≤
        Real.sqrt (d : ℝ) * Real.sqrt (∑ j : Fin d, cellSquaredAverages m n (fun x => F x j)) :=
      sum_sqrt_le_sqrt_mul_sqrt_sum (fun j => cellSquaredAverages m n (fun x => F x j))
        (fun j => cellSquaredAverages_nonneg _ _ _)
    rw [sum_cellSquaredAverages_eq] at h
    exact h
  have e0 : ∑ j : Fin d, ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
      Real.sqrt (cellSquaredAverages m n (fun x => F x j)) =
      ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
        ∑ j : Fin d, Real.sqrt (cellSquaredAverages m n (fun x => F x j)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e0]
  have e1 : ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * (Real.sqrt (d : ℝ) *
      Real.sqrt (cellAverageDeviation m n F)) = Real.sqrt (d : ℝ) *
      ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * Real.sqrt (cellAverageDeviation m n F) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  calc C₁ * ∑ j : Fin d, scalarRms volume (triadicCube d m) (fun x => F x j) +
        C₁ * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
          ∑ j : Fin d, Real.sqrt (cellSquaredAverages m n (fun x => F x j))
      ≤ C₁ * (Real.sqrt (d : ℝ) * Real.sqrt (⨍ x in triadicCube d m, euclideanSq (F x))) +
        C₁ * ∑ n ∈ Finset.range m, (3 : ℝ) ^ n * (Real.sqrt (d : ℝ) *
          Real.sqrt (cellAverageDeviation m n F)) :=
        add_le_add (mul_le_mul_of_nonneg_left hr hC₁)
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_left (hc n) (by positivity)) hC₁)
    _ = _ := by rw [e1]; ring

/-- Proposition 1.12 for the two blocks of `(G₁ - c₁, G₂ - c₂)`. -/
theorem hatNegativeBlockNorm_le_of_hatPoincare {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (h112 : HatPoincare d C₁)
    (m : ℕ) (c : BlockVec d) {G₁ G₂ : Vec d → Vec d}
    (hG₁ : MemLp G₁ 2 (volume.restrict (triadicCube d m)))
    (hG₂ : MemLp G₂ 2 (volume.restrict (triadicCube d m))) :
    hatNegativeBlockNorm (triadicCube d m) G₁ G₂ c ≤
      ENNReal.ofReal (2 * C₁ * Real.sqrt (d : ℝ) *
        (Real.sqrt ((⨍ x in triadicCube d m, euclideanSq (G₁ x - c.1)) +
            ⨍ x in triadicCube d m, euclideanSq (G₂ x - c.2)) +
          ∑ k ∈ Finset.range m, (3 : ℝ) ^ k * Real.sqrt
            (cellAverageDeviation m k (fun x => G₁ x - c.1) +
              cellAverageDeviation m k (fun x => G₂ x - c.2)))) := by
  have : IsFiniteMeasure (volume.restrict (triadicCube d m)) :=
    isFiniteMeasure_restrict.mpr (volume_triadicCube_ne_top d m)
  have hF₁ : MemLp (fun x => G₁ x - c.1) 2 (volume.restrict (triadicCube d m)) :=
    hG₁.sub (memLp_const c.1)
  have hF₂ : MemLp (fun x => G₂ x - c.2) 2 (volume.restrict (triadicCube d m)) :=
    hG₂.sub (memLp_const c.2)
  have h1 := vectorHatNegativeSobolevNorm_le_of_hatPoincare hC₁ h112 m hF₁
  have h2 := vectorHatNegativeSobolevNorm_le_of_hatPoincare hC₁ h112 m hF₂
  have hA1 : 0 ≤ ⨍ x in triadicCube d m, euclideanSq (G₁ x - c.1) :=
    setAverage_euclideanSq_nonneg _ (fun x => G₁ x - c.1)
  have hA2 : 0 ≤ ⨍ x in triadicCube d m, euclideanSq (G₂ x - c.2) :=
    setAverage_euclideanSq_nonneg _ (fun x => G₂ x - c.2)
  have hsum0 : ∀ (e : Vec d → Vec d),
      0 ≤ ∑ k ∈ Finset.range m, (3 : ℝ) ^ k * Real.sqrt (cellAverageDeviation m k e) :=
    fun e => Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hn1 : 0 ≤ C₁ * Real.sqrt (d : ℝ) * (Real.sqrt (⨍ x in triadicCube d m,
      euclideanSq ((fun x => G₁ x - c.1) x)) +
        ∑ k ∈ Finset.range m, (3 : ℝ) ^ k *
          Real.sqrt (cellAverageDeviation m k (fun x => G₁ x - c.1))) :=
    mul_nonneg (mul_nonneg hC₁ (Real.sqrt_nonneg _))
      (add_nonneg (Real.sqrt_nonneg _) (hsum0 _))
  have hn2 : 0 ≤ C₁ * Real.sqrt (d : ℝ) * (Real.sqrt (⨍ x in triadicCube d m,
      euclideanSq ((fun x => G₂ x - c.2) x)) +
        ∑ k ∈ Finset.range m, (3 : ℝ) ^ k *
          Real.sqrt (cellAverageDeviation m k (fun x => G₂ x - c.2))) :=
    mul_nonneg (mul_nonneg hC₁ (Real.sqrt_nonneg _))
      (add_nonneg (Real.sqrt_nonneg _) (hsum0 _))
  unfold hatNegativeBlockNorm
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_add hn1 hn2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hD : ∑ k ∈ Finset.range m, (3 : ℝ) ^ k *
        Real.sqrt (cellAverageDeviation m k (fun x => G₁ x - c.1)) +
      ∑ k ∈ Finset.range m, (3 : ℝ) ^ k *
        Real.sqrt (cellAverageDeviation m k (fun x => G₂ x - c.2)) ≤
      2 * ∑ k ∈ Finset.range m, (3 : ℝ) ^ k * Real.sqrt
        (cellAverageDeviation m k (fun x => G₁ x - c.1) +
          cellAverageDeviation m k (fun x => G₂ x - c.2)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have := mul_le_mul_of_nonneg_left (sqrt_add_sqrt_le_two_mul_sqrt
      (cellAverageDeviation_nonneg m k (fun x => G₁ x - c.1))
      (cellAverageDeviation_nonneg m k (fun x => G₂ x - c.2)))
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) k)
    linarith
  have hA := sqrt_add_sqrt_le_two_mul_sqrt hA1 hA2
  have hC : 0 ≤ C₁ * Real.sqrt (d : ℝ) := by positivity
  calc C₁ * Real.sqrt (d : ℝ) * (Real.sqrt (⨍ x in triadicCube d m,
        euclideanSq ((fun x => G₁ x - c.1) x)) + ∑ k ∈ Finset.range m, (3 : ℝ) ^ k *
          Real.sqrt (cellAverageDeviation m k (fun x => G₁ x - c.1))) +
      C₁ * Real.sqrt (d : ℝ) * (Real.sqrt (⨍ x in triadicCube d m,
        euclideanSq ((fun x => G₂ x - c.2) x)) + ∑ k ∈ Finset.range m, (3 : ℝ) ^ k *
          Real.sqrt (cellAverageDeviation m k (fun x => G₂ x - c.2)))
      = C₁ * Real.sqrt (d : ℝ) * ((Real.sqrt (⨍ x in triadicCube d m, euclideanSq (G₁ x - c.1)) +
          Real.sqrt (⨍ x in triadicCube d m, euclideanSq (G₂ x - c.2))) +
        (∑ k ∈ Finset.range m, (3 : ℝ) ^ k *
            Real.sqrt (cellAverageDeviation m k (fun x => G₁ x - c.1)) +
          ∑ k ∈ Finset.range m, (3 : ℝ) ^ k *
            Real.sqrt (cellAverageDeviation m k (fun x => G₂ x - c.2)))) := by ring
    _ ≤ C₁ * Real.sqrt (d : ℝ) * (2 * Real.sqrt ((⨍ x in triadicCube d m,
          euclideanSq (G₁ x - c.1)) + ⨍ x in triadicCube d m, euclideanSq (G₂ x - c.2)) +
        2 * ∑ k ∈ Finset.range m, (3 : ℝ) ^ k * Real.sqrt
          (cellAverageDeviation m k (fun x => G₁ x - c.1) +
            cellAverageDeviation m k (fun x => G₂ x - c.2))) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
    _ = _ := by ring

/-! ## The matrix `Ā` and the distances of the cell matrices -/

/-- `|ĀY|² ≤ C²|Y|²` and `|Ā⁻¹Y|² ≤ C²|Y|²` for every law, with `C` depending on `(d, Λ)` only. -/
theorem exists_effective_norm_bounds (d : ℕ) (Λ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P →
      (∀ Y : BlockVec d, blockVecDot (blockMatVecMul (effectiveBlockMatrix P) Y)
          (blockMatVecMul (effectiveBlockMatrix P) Y) ≤ C ^ 2 * blockVecDot Y Y) ∧
        ∀ Y : BlockVec d, blockVecDot (blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Y)
          (blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Y) ≤ C ^ 2 * blockVecDot Y Y := by
  obtain ⟨C, hC1, h⟩ := effectiveBlockMatrix_holds d Λ
  refine ⟨C, hC1, fun P hP => ?_⟩
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
  obtain ⟨-, hsym, hq⟩ := h P hP
  have hq' : ∀ X : BlockVec d,
      C⁻¹ * blockVecDot X X ≤ blockVecDot X (blockMatVecMul (effectiveBlockMatrix P) X) ∧
        blockVecDot X (blockMatVecMul (effectiveBlockMatrix P) X) ≤ C * blockVecDot X X :=
    fun X => by
      rw [blockVecDot_self_eq_euclideanSq]
      exact hq X
  obtain ⟨-, hsymInv, hqi⟩ := blockMatInv_quad_bounds_of_inv_le hsym hC1 hq'
  exact ⟨fun Y => blockNormSq_blockMatVecMul_le hsym
      (fun X => (mul_nonneg (inv_nonneg.2 hC0.le) (blockVecDot_nonneg X)).trans (hq' X).1)
      (fun X => (hq' X).2) Y,
    fun Y => blockNormSq_blockMatVecMul_le hsymInv
      (fun X => (mul_nonneg (inv_nonneg.2 hC0.le) (blockVecDot_nonneg X)).trans (hqi X).1)
      (fun X => (hqi X).2) Y⟩

/-- `Ā S(X, X*) = X* - ĀX`. -/
theorem blockMatVecMul_effective_effectiveMeanVec_eq_sub {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) (X Xs : BlockVec d) :
    blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs) =
      Xs - blockMatVecMul (effectiveBlockMatrix P) X := by
  unfold effectiveMeanVec
  rw [blockMatVecMul_sub_blockVec,
    blockMatVecMul_blockMatInv_blockMatVecMul (isUnit_det_effective hP)]

/-- `|MY - NY|² ≤ |M - N|² |Y|²`. -/
theorem blockNormSq_sub_blockMatVecMul_le (M N : BlockMat d) (Y : BlockVec d) :
    blockVecDot (blockMatVecMul M Y - blockMatVecMul N Y) (blockMatVecMul M Y - blockMatVecMul N Y) ≤
      blockFrobeniusDist M N ^ 2 * blockVecDot Y Y := by
  obtain ⟨W, hW⟩ : ∃ W : BlockVec d, W = blockMatVecMul M Y - blockMatVecMul N Y := ⟨_, rfl⟩
  rw [← hW]
  have h := sq_blockVecDot_sub_le M N W Y
  have e : blockVecDot W (blockMatVecMul M Y) - blockVecDot W (blockMatVecMul N Y) =
      blockVecDot W W := by
    rw [← blockVecDot_sub_right, ← hW]
  rw [e] at h
  rcases (blockVecDot_nonneg W).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (sq_nonneg _) (blockVecDot_nonneg Y)
  · refine le_of_mul_le_mul_left ?_ hpos
    calc blockVecDot W W * blockVecDot W W = blockVecDot W W ^ 2 := by ring
      _ ≤ blockFrobeniusDist M N ^ 2 * (blockVecDot W W * blockVecDot Y Y) := h
      _ = blockVecDot W W * (blockFrobeniusDist M N ^ 2 * blockVecDot Y Y) := by ring

/-- The difference of `J` on two domains is bounded by the distances of the matrices to `Ā`. -/
theorem blockJ_sub_blockJ_le (P : Measure (GeneralCoefficientField d Λ))
    (a : GeneralCoefficientField d Λ) (D D' : Domain d) {X Xs : BlockVec d}
    (hX : X ∈ blockUnitBall d) (hXs : Xs ∈ blockUnitBall d) :
    a.blockJ D X Xs - a.blockJ D' X Xs ≤
      (1 / 2 : ℝ) * (blockCoarseDist P D a + blockCoarseDist P D' a) := by
  have hX1 : blockVecDot X X < 1 := mem_blockUnitBall_iff.mp hX
  have hXs1 : blockVecDot Xs Xs < 1 := mem_blockUnitBall_iff.mp hXs
  have h0 := blockVecDot_nonneg X
  have h0s := blockVecDot_nonneg Xs
  have huv : blockVecDot X X * blockVecDot X X ≤ 1 ^ 2 := by nlinarith
  have huvs : blockVecDot Xs Xs * blockVecDot Xs Xs ≤ 1 ^ 2 := by nlinarith
  have t1 := abs_blockVecDot_sub_le (a.coarseMatrix D) (effectiveBlockMatrix P) X X (c := 1)
    zero_le_one huv
  have t2 := abs_blockVecDot_sub_le (a.coarseMatrix D') (effectiveBlockMatrix P) X X (c := 1)
    zero_le_one huv
  have t3 := abs_blockVecDot_sub_le (a.coarseStarInv D) (blockMatInv (effectiveBlockMatrix P))
    Xs Xs (c := 1) zero_le_one huvs
  have t4 := abs_blockVecDot_sub_le (a.coarseStarInv D') (blockMatInv (effectiveBlockMatrix P))
    Xs Xs (c := 1) zero_le_one huvs
  rw [a.blockJ_eq_blockQuad D, a.blockJ_eq_blockQuad D']
  unfold blockCoarseDist
  rw [abs_le] at t1 t2 t3 t4
  linarith [t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2]

theorem blockFrobeniusDist_le_blockCoarseDist_fst (P : Measure (GeneralCoefficientField d Λ))
    (a : GeneralCoefficientField d Λ) (D : Domain d) :
    blockFrobeniusDist (a.coarseMatrix D) (effectiveBlockMatrix P) ≤ blockCoarseDist P D a := by
  unfold blockCoarseDist
  linarith [blockFrobeniusDist_nonneg (a.coarseStarInv D) (blockMatInv (effectiveBlockMatrix P))]

theorem blockFrobeniusDist_le_blockCoarseDist_snd (P : Measure (GeneralCoefficientField d Λ))
    (a : GeneralCoefficientField d Λ) (D : Domain d) :
    blockFrobeniusDist (a.coarseStarInv D) (blockMatInv (effectiveBlockMatrix P)) ≤
      blockCoarseDist P D a := by
  unfold blockCoarseDist
  linarith [blockFrobeniusDist_nonneg (a.coarseMatrix D) (effectiveBlockMatrix P)]

/-- The average of the maximizer on a domain `D` is close to `S(X, X*)`: the squared distance is at
most the square of `|A*(D)⁻¹ - Ā⁻¹|`, hence of `blockCoarseDist`. -/
theorem euclideanSq_starMeanSide_sub_le (P : Measure (GeneralCoefficientField d Λ))
    (a : GeneralCoefficientField d Λ) (D : Domain d) {X Xs : BlockVec d}
    (hXs : Xs ∈ blockUnitBall d) :
    euclideanSq (starMeanSide a D X Xs true - (effectiveMeanVec P X Xs).1) +
        euclideanSq (starMeanSide a D X Xs false - (effectiveMeanVec P X Xs).2) ≤
      blockCoarseDist P D a ^ 2 := by
  have h1 : starMeanSide a D X Xs true - (effectiveMeanVec P X Xs).1 =
      (blockMatVecMul (a.coarseStarInv D) Xs -
        blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Xs).1 := by
    funext i
    simp only [Pi.sub_apply, Prod.fst_sub, starMeanSide_true_apply, effectiveMeanVec]
    ring
  have h2 : starMeanSide a D X Xs false - (effectiveMeanVec P X Xs).2 =
      (blockMatVecMul (a.coarseStarInv D) Xs -
        blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Xs).2 := by
    funext i
    simp only [Pi.sub_apply, Prod.snd_sub, starMeanSide_false_apply, effectiveMeanVec]
    ring
  rw [h1, h2, ← blockVecDot_self_eq_euclideanSq]
  have hXs1 : blockVecDot Xs Xs < 1 := mem_blockUnitBall_iff.mp hXs
  have hF0 := blockFrobeniusDist_nonneg (a.coarseStarInv D) (blockMatInv (effectiveBlockMatrix P))
  calc _ ≤ blockFrobeniusDist (a.coarseStarInv D) (blockMatInv (effectiveBlockMatrix P)) ^ 2 *
        blockVecDot Xs Xs := blockNormSq_sub_blockMatVecMul_le _ _ Xs
    _ ≤ blockFrobeniusDist (a.coarseStarInv D) (blockMatInv (effectiveBlockMatrix P)) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hXs1.le (sq_nonneg _)
    _ ≤ blockCoarseDist P D a ^ 2 := by
        rw [mul_one]
        exact pow_le_pow_left₀ hF0 (blockFrobeniusDist_le_blockCoarseDist_snd P a D) 2

/-- The average of the flux of the maximizer on a domain `D` is close to `Ā S(X, X*)`. -/
theorem euclideanSq_fluxMeanVec_sub_le {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) (a : GeneralCoefficientField d Λ) (D : Domain d)
    {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d) :
    euclideanSq ((fluxMeanVec a D X Xs).1 -
          (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).1) +
        euclideanSq ((fluxMeanVec a D X Xs).2 -
          (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).2) ≤
      blockCoarseDist P D a ^ 2 := by
  have e : fluxMeanVec a D X Xs - blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs) =
      blockMatVecMul (effectiveBlockMatrix P) X - blockMatVecMul (a.coarseMatrix D) X := by
    rw [blockMatVecMul_effective_effectiveMeanVec_eq_sub hP]
    unfold fluxMeanVec
    abel
  have h2 : euclideanSq ((fluxMeanVec a D X Xs).1 -
          (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).1) +
        euclideanSq ((fluxMeanVec a D X Xs).2 -
          (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).2) =
      blockVecDot (fluxMeanVec a D X Xs -
          blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs))
        (fluxMeanVec a D X Xs - blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)) :=
    (blockVecDot_self_eq_euclideanSq (fluxMeanVec a D X Xs -
      blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs))).symm
  rw [h2, e]
  have hX1 : blockVecDot X X < 1 := mem_blockUnitBall_iff.mp hX
  have hF0 := blockFrobeniusDist_nonneg (effectiveBlockMatrix P) (a.coarseMatrix D)
  calc _ ≤ blockFrobeniusDist (effectiveBlockMatrix P) (a.coarseMatrix D) ^ 2 * blockVecDot X X :=
        blockNormSq_sub_blockMatVecMul_le _ _ X
    _ ≤ blockFrobeniusDist (effectiveBlockMatrix P) (a.coarseMatrix D) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hX1.le (sq_nonneg _)
    _ ≤ blockCoarseDist P D a ^ 2 := by
        rw [mul_one, blockFrobeniusDist_comm]
        exact pow_le_pow_left₀ (blockFrobeniusDist_nonneg _ _)
          (blockFrobeniusDist_le_blockCoarseDist_fst P a D) 2

/-! ## The subadditivity defect and the scale deviations -/

/-- `Σ_z w J(z + □_k) - J(□_m) ≤ ½ (subcubeBlockDeviation + blockCoarseDist (□_m))`. -/
theorem defect_sum_le (P : Measure (GeneralCoefficientField d Λ)) (a : GeneralCoefficientField d Λ)
    (m k : ℕ) {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d) (hXs : Xs ∈ blockUnitBall d) :
    ∑ z : Fin d → Fin (3 ^ (m - k)), 1 / ((3 : ℝ) ^ (m - k)) ^ d *
        a.blockJ (partitionCube k (m - k) z) X Xs - a.blockJ (triadicCube d m) X Xs ≤
      (1 / 2 : ℝ) * (subcubeBlockDeviation P m k a +
        blockCoarseDist P (triadicCubeDomain d m) a) := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 / ((3 : ℝ) ^ (m - k)) ^ d := ⟨_, rfl⟩
  rw [← hw]
  have hw0 : 0 ≤ w := by rw [hw]; positivity
  have hsk : subcubeBlockDeviation P m k a = w * ∑ z : Fin d → Fin (3 ^ (m - k)),
      blockCoarseDist P (partitionDomain d k (m - k) z) a := by
    rw [hw]
    rfl
  have hpt : ∀ z : Fin d → Fin (3 ^ (m - k)),
      a.blockJ (partitionCube k (m - k) z) X Xs - a.blockJ (triadicCube d m) X Xs ≤
        (1 / 2 : ℝ) * (blockCoarseDist P (partitionDomain d k (m - k) z) a +
          blockCoarseDist P (triadicCubeDomain d m) a) := fun z => by
    have h := blockJ_sub_blockJ_le P a (partitionDomain d k (m - k) z) (triadicCubeDomain d m) hX hXs
    simpa only [coe_partitionDomain, coe_triadicCubeDomain] using h
  have hs1 : ∑ z : Fin d → Fin (3 ^ (m - k)), w * a.blockJ (partitionCube k (m - k) z) X Xs -
      a.blockJ (triadicCube d m) X Xs = ∑ z : Fin d → Fin (3 ^ (m - k)),
        w * (a.blockJ (partitionCube k (m - k) z) X Xs - a.blockJ (triadicCube d m) X Xs) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [sum_weight_mul_const hw]
  have hs2 : ∑ z : Fin d → Fin (3 ^ (m - k)), w * ((1 / 2 : ℝ) *
      (blockCoarseDist P (partitionDomain d k (m - k) z) a +
        blockCoarseDist P (triadicCubeDomain d m) a)) =
      (1 / 2 : ℝ) * ∑ z : Fin d → Fin (3 ^ (m - k)),
          w * blockCoarseDist P (partitionDomain d k (m - k) z) a +
        (1 / 2 : ℝ) * ∑ _z : Fin d → Fin (3 ^ (m - k)),
          w * blockCoarseDist P (triadicCubeDomain d m) a := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ => by ring
  rw [hs1, hsk]
  calc _ ≤ ∑ z : Fin d → Fin (3 ^ (m - k)), w * ((1 / 2 : ℝ) *
        (blockCoarseDist P (partitionDomain d k (m - k) z) a +
          blockCoarseDist P (triadicCubeDomain d m) a)) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpt z) hw0
    _ = _ := by
        rw [hs2, sum_weight_mul_const hw, ← Finset.mul_sum]
        ring

/-- The scale deviations of `S - S(X, X*)`, summed over the two blocks, are bounded by the
deviations of the cell matrices. -/
theorem cellAverageDeviation_pair_le {P : Measure (GeneralCoefficientField d Λ)}
    (a : GeneralCoefficientField d Λ) {B : ℝ}
    (hB : ∀ (D : Domain d) (a' : GeneralCoefficientField d Λ), blockCoarseDist P D a' ≤ B)
    (m k : ℕ) (hk : k ≤ m) {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d)
    (hXs : Xs ∈ blockUnitBall d) {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer (triadicCube d m) X.1 X.2 Xs.1 Xs.2 S₁ S₂) :
    cellAverageDeviation m k (fun x => S₁ x - (effectiveMeanVec P X Xs).1) +
        cellAverageDeviation m k (fun x => S₂ x - (effectiveMeanVec P X Xs).2) ≤
      3 * ((blockBoundConst Λ + B) * subcubeBlockDeviation P m k a +
        blockBoundConst Λ * blockCoarseDist P (triadicCubeDomain d m) a) := by
  have hCb := blockBoundConst_pos Λ
  have e : k + (m - k) = m := by omega
  have hv' : a.IsResponseMaximizer (triadicCube d (k + (m - k))) X.1 X.2 Xs.1 Xs.2 S₁ S₂ := by
    rw [e]
    exact hS
  have h := sum_euclideanSq_vectorAverage_pair_le a k (m - k) X Xs (effectiveMeanVec P X Xs)
    (effectiveMeanVec P X Xs) hv'
  rw [e] at h
  have hLHS : cellAverageDeviation m k (fun x => S₁ x - (effectiveMeanVec P X Xs).1) +
      cellAverageDeviation m k (fun x => S₂ x - (effectiveMeanVec P X Xs).2) =
      1 / ((3 : ℝ) ^ (m - k)) ^ d * ∑ z : Fin d → Fin (3 ^ (m - k)),
        (euclideanSq (vectorAverage (partitionCube k (m - k) z)
            (fun x => S₁ x - (effectiveMeanVec P X Xs).1)) +
          euclideanSq (vectorAverage (partitionCube k (m - k) z)
            (fun x => S₂ x - (effectiveMeanVec P X Xs).2))) := by
    unfold cellAverageDeviation
    rw [← mul_add, ← Finset.sum_add_distrib]
  rw [hLHS]
  refine h.trans ?_
  have hdef := defect_sum_le P a m k hX hXs
  have hw0 : 0 ≤ 1 / ((3 : ℝ) ^ (m - k)) ^ d := by positivity
  have hM : ∑ z : Fin d → Fin (3 ^ (m - k)), 1 / ((3 : ℝ) ^ (m - k)) ^ d *
      (euclideanSq (starMeanSide a (partitionDomain d k (m - k) z) X Xs true -
          (effectiveMeanVec P X Xs).1) +
        euclideanSq (starMeanSide a (partitionDomain d k (m - k) z) X Xs false -
          (effectiveMeanVec P X Xs).2)) ≤ B * subcubeBlockDeviation P m k a := by
    have hz : ∀ z : Fin d → Fin (3 ^ (m - k)),
        euclideanSq (starMeanSide a (partitionDomain d k (m - k) z) X Xs true -
            (effectiveMeanVec P X Xs).1) +
          euclideanSq (starMeanSide a (partitionDomain d k (m - k) z) X Xs false -
            (effectiveMeanVec P X Xs).2) ≤
        B * blockCoarseDist P (partitionDomain d k (m - k) z) a := fun z => by
      have h1 := euclideanSq_starMeanSide_sub_le P a (partitionDomain d k (m - k) z) (X := X) hXs
      have h2 := blockCoarseDist_nonneg P (partitionDomain d k (m - k) z) a
      have h3 := hB (partitionDomain d k (m - k) z) a
      nlinarith [mul_nonneg h2 (sub_nonneg.2 h3)]
    calc _ ≤ ∑ z : Fin d → Fin (3 ^ (m - k)), 1 / ((3 : ℝ) ^ (m - k)) ^ d *
          (B * blockCoarseDist P (partitionDomain d k (m - k) z) a) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hz z) hw0
      _ = B * subcubeBlockDeviation P m k a := by
          unfold subcubeBlockDeviation
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
  have hcc : euclideanSq ((effectiveMeanVec P X Xs).1 - (effectiveMeanVec P X Xs).1) +
      euclideanSq ((effectiveMeanVec P X Xs).2 - (effectiveMeanVec P X Xs).2) = 0 := by
    simp [euclideanSq, dot]
  have h2 := mul_le_mul_of_nonneg_left hdef (by positivity : (0 : ℝ) ≤ 2 * blockBoundConst Λ)
  rw [hcc]
  nlinarith [h2, hM]

/-- The same for the flux `A S - Ā S(X, X*)`. -/
theorem cellAverageDeviation_flux_pair_le {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) (a : GeneralCoefficientField d Λ) (D : Domain d) {B : ℝ}
    (hB : ∀ (D : Domain d) (a' : GeneralCoefficientField d Λ), blockCoarseDist P D a' ≤ B)
    (m k : ℕ) (hk : k ≤ m) {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d)
    (hXs : Xs ∈ blockUnitBall d) {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer (triadicCube d m) X.1 X.2 Xs.1 Xs.2 S₁ S₂) :
    cellAverageDeviation m k (fun x => (blockFluxField a D S₁ S₂ x).1 -
          (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).1) +
        cellAverageDeviation m k (fun x => (blockFluxField a D S₁ S₂ x).2 -
          (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).2) ≤
      3 * ((fluxBoundConst Λ + B) * subcubeBlockDeviation P m k a +
        fluxBoundConst Λ * blockCoarseDist P (triadicCubeDomain d m) a) := by
  have hK := fluxBoundConst_pos Λ
  have e : k + (m - k) = m := by omega
  have hv' : a.IsResponseMaximizer (triadicCube d (k + (m - k))) X.1 X.2 Xs.1 Xs.2 S₁ S₂ := by
    rw [e]
    exact hS
  have h := sum_euclideanSq_vectorAverage_blockFluxField_pair_le a D k (m - k) X Xs
    (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs))
    (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)) hv'
  rw [e] at h
  have hLHS : cellAverageDeviation m k (fun x => (blockFluxField a D S₁ S₂ x).1 -
          (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).1) +
        cellAverageDeviation m k (fun x => (blockFluxField a D S₁ S₂ x).2 -
          (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).2) =
      1 / ((3 : ℝ) ^ (m - k)) ^ d * ∑ z : Fin d → Fin (3 ^ (m - k)),
        (euclideanSq (vectorAverage (partitionCube k (m - k) z) (fun x =>
            (blockFluxField a D S₁ S₂ x).1 -
              (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).1)) +
          euclideanSq (vectorAverage (partitionCube k (m - k) z) (fun x =>
            (blockFluxField a D S₁ S₂ x).2 -
              (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).2))) := by
    unfold cellAverageDeviation
    rw [← mul_add, ← Finset.sum_add_distrib]
  rw [hLHS]
  refine h.trans ?_
  have hdef := defect_sum_le P a m k hX hXs
  have hw0 : 0 ≤ 1 / ((3 : ℝ) ^ (m - k)) ^ d := by positivity
  have hM : ∑ z : Fin d → Fin (3 ^ (m - k)), 1 / ((3 : ℝ) ^ (m - k)) ^ d *
      (euclideanSq ((fluxMeanVec a (partitionDomain d k (m - k) z) X Xs).1 -
          (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).1) +
        euclideanSq ((fluxMeanVec a (partitionDomain d k (m - k) z) X Xs).2 -
          (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).2)) ≤
      B * subcubeBlockDeviation P m k a := by
    have hz : ∀ z : Fin d → Fin (3 ^ (m - k)),
        euclideanSq ((fluxMeanVec a (partitionDomain d k (m - k) z) X Xs).1 -
            (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).1) +
          euclideanSq ((fluxMeanVec a (partitionDomain d k (m - k) z) X Xs).2 -
            (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).2) ≤
        B * blockCoarseDist P (partitionDomain d k (m - k) z) a := fun z => by
      have h1 := euclideanSq_fluxMeanVec_sub_le hP a (partitionDomain d k (m - k) z) (Xs := Xs) hX
      have h2 := blockCoarseDist_nonneg P (partitionDomain d k (m - k) z) a
      have h3 := hB (partitionDomain d k (m - k) z) a
      nlinarith [mul_nonneg h2 (sub_nonneg.2 h3)]
    calc _ ≤ ∑ z : Fin d → Fin (3 ^ (m - k)), 1 / ((3 : ℝ) ^ (m - k)) ^ d *
          (B * blockCoarseDist P (partitionDomain d k (m - k) z) a) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hz z) hw0
      _ = B * subcubeBlockDeviation P m k a := by
          unfold subcubeBlockDeviation
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ => by ring
  have hcc : euclideanSq ((blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).1 -
        (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).1) +
      euclideanSq ((blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).2 -
        (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).2) = 0 := by
    simp [euclideanSq, dot]
  have h2 := mul_le_mul_of_nonneg_left hdef (by positivity : (0 : ℝ) ≤ 2 * fluxBoundConst Λ)
  rw [hcc]
  nlinarith [h2, hM]

/-! ## The `L²` norm of the flux -/

/-- `⨍_{□_m} |AS|² ≤ 2 K J(□_m, X, X*)` for the flux of a maximizer. -/
theorem setAverage_euclideanSq_blockFluxField_le (a : GeneralCoefficientField d Λ) (D : Domain d)
    (m : ℕ) {X Xs : BlockVec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer (triadicCube d m) X.1 X.2 Xs.1 Xs.2 S₁ S₂) :
    ⨍ x in triadicCube d m, (euclideanSq (blockFluxField a D S₁ S₂ x).1 +
        euclideanSq (blockFluxField a D S₁ S₂ x).2) ≤
      2 * fluxBoundConst Λ * a.blockJ (triadicCube d m) X Xs := by
  have hS₁ : MemLp S₁ 2 (volume.restrict (triadicCube d m)) := hS.1.1.1
  have hS₂ : MemLp S₂ 2 (volume.restrict (triadicCube d m)) := hS.1.2.1.1
  have hQ := volume_triadicCube_ne_top d m
  have hF₁ : MemLp (fun x => (blockFluxField a D S₁ S₂ x).1) 2
      (volume.restrict (triadicCube d m)) :=
    memLp_pi_iff.mpr fun i => memLp_blockFluxField_fst a D hQ hS₁ hS₂ i
  have hF₂ : MemLp (fun x => (blockFluxField a D S₁ S₂ x).2) 2
      (volume.restrict (triadicCube d m)) :=
    memLp_pi_iff.mpr fun i => memLp_blockFluxField_snd a D hQ hS₁ hS₂ i
  have hi1 := integrable_euclideanSq_of_memLp hF₁
  have hi2 := integrable_euclideanSq_of_memLp hF₂
  have hrp : Integrable (fun x => (1 / 2 : ℝ) * representativePairing (a x) (S₁ x) (S₂ x)
      (S₁ x) (S₂ x)) (volume.restrict (triadicCube d m)) :=
    (a.integrable_representativePairing hS₁ hS₂ hS₁ hS₂).const_mul _
  have hJ : a.blockJ (triadicCube d m) X Xs = ⨍ x in triadicCube d m, (1 / 2 : ℝ) *
      representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) :=
    a.doubleJ_eq_half_setAverage_pairing (triadicCubeDomain d m) hS
  have hpt : ∀ x, euclideanSq (blockFluxField a D S₁ S₂ x).1 +
      euclideanSq (blockFluxField a D S₁ S₂ x).2 ≤ 2 * fluxBoundConst Λ *
      ((1 / 2 : ℝ) * representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x)) := fun x => by
    have h := euclideanSq_blockFluxField_le a D S₁ S₂ x
    linarith
  rw [hJ]
  calc ⨍ x in triadicCube d m, (euclideanSq (blockFluxField a D S₁ S₂ x).1 +
        euclideanSq (blockFluxField a D S₁ S₂ x).2)
      ≤ ⨍ x in triadicCube d m, 2 * fluxBoundConst Λ * ((1 / 2 : ℝ) *
        representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x)) :=
        setAverage_mono_of_integrableOn (hi1.add hi2) (hrp.const_mul _) hpt
    _ = 2 * fluxBoundConst Λ * ⨍ x in triadicCube d m, (1 / 2 : ℝ) *
        representativePairing (a x) (S₁ x) (S₂ x) (S₁ x) (S₂ x) := by
        rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, integral_const_mul]
        ring

/-- The `L²` mean square of `AS - c` over `□_m`. -/
theorem setAverage_euclideanSq_sub_blockFluxField_le (a : GeneralCoefficientField d Λ)
    (D : Domain d) (m : ℕ) {X Xs : BlockVec d} {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer (triadicCube d m) X.1 X.2 Xs.1 Xs.2 S₁ S₂) (c : BlockVec d) :
    (⨍ x in triadicCube d m, euclideanSq ((blockFluxField a D S₁ S₂ x).1 - c.1)) +
        (⨍ x in triadicCube d m, euclideanSq ((blockFluxField a D S₁ S₂ x).2 - c.2)) ≤
      4 * fluxBoundConst Λ * a.blockJ (triadicCube d m) X Xs +
        2 * (euclideanSq c.1 + euclideanSq c.2) := by
  have hS₁ : MemLp S₁ 2 (volume.restrict (triadicCube d m)) := hS.1.1.1
  have hS₂ : MemLp S₂ 2 (volume.restrict (triadicCube d m)) := hS.1.2.1.1
  have hQ := volume_triadicCube_ne_top d m
  have hF₁ : MemLp (fun x => (blockFluxField a D S₁ S₂ x).1) 2
      (volume.restrict (triadicCube d m)) :=
    memLp_pi_iff.mpr fun i => memLp_blockFluxField_fst a D hQ hS₁ hS₂ i
  have hF₂ : MemLp (fun x => (blockFluxField a D S₁ S₂ x).2) 2
      (volume.restrict (triadicCube d m)) :=
    memLp_pi_iff.mpr fun i => memLp_blockFluxField_snd a D hQ hS₁ hS₂ i
  have hi1 := integrable_euclideanSq_of_memLp hF₁
  have hi2 := integrable_euclideanSq_of_memLp hF₂
  have h1 := setAverage_euclideanSq_sub_const_le (volume_triadicCube_ne_zero d m) hQ hF₁ c.1
  have h2 := setAverage_euclideanSq_sub_const_le (volume_triadicCube_ne_zero d m) hQ hF₂ c.2
  have hE := setAverage_euclideanSq_blockFluxField_le a D m hS
  have hsplit : (⨍ x in triadicCube d m, euclideanSq (blockFluxField a D S₁ S₂ x).1) +
      (⨍ x in triadicCube d m, euclideanSq (blockFluxField a D S₁ S₂ x).2) =
      ⨍ x in triadicCube d m, (euclideanSq (blockFluxField a D S₁ S₂ x).1 +
        euclideanSq (blockFluxField a D S₁ S₂ x).2) := by
    rw [setAverage_eq, setAverage_eq, setAverage_eq, integral_add hi1 hi2, smul_add]
  rw [← hsplit] at hE
  linarith [h1, h2, hE]

/-! ## The scales -/

/-- `Σ_{k<m} 3^k (subcubeBlockDeviation P m k a)^{1/2} ≤ 3^m E₁₀(m)^{1/2}`. -/
theorem sum_three_pow_sqrt_subcube_le (P : Measure (GeneralCoefficientField d Λ)) (m : ℕ)
    (a : GeneralCoefficientField d Λ) :
    ∑ k ∈ Finset.range m, (3 : ℝ) ^ k * Real.sqrt (subcubeBlockDeviation P m k a) ≤
      (3 : ℝ) ^ m * Real.sqrt (blockCoarseDeviation P m a) := by
  have hnn : 0 ≤ ∑ n ∈ Finset.range (m + 1),
      ((3 : ℝ) ^ (m - n))⁻¹ * Real.sqrt (subcubeBlockDeviation P m n a) :=
    Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  unfold blockCoarseDeviation
  rw [Real.sqrt_sq hnn, Finset.mul_sum]
  calc ∑ k ∈ Finset.range m, (3 : ℝ) ^ k * Real.sqrt (subcubeBlockDeviation P m k a)
      ≤ ∑ k ∈ Finset.range (m + 1), (3 : ℝ) ^ k * Real.sqrt (subcubeBlockDeviation P m k a) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (Nat.le_succ m))
          fun k _ _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    _ = _ := Finset.sum_congr rfl fun n hn => by
        have hnm : n ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        have e : (3 : ℝ) ^ m = (3 : ℝ) ^ n * (3 : ℝ) ^ (m - n) := by
          rw [← pow_add, Nat.add_sub_cancel' hnm]
        have h3 : (3 : ℝ) ^ (m - n) ≠ 0 := by positivity
        have key : (3 : ℝ) ^ m * (((3 : ℝ) ^ (m - n))⁻¹ *
            Real.sqrt (subcubeBlockDeviation P m n a)) =
            (3 : ℝ) ^ n * Real.sqrt (subcubeBlockDeviation P m n a) := by
          calc (3 : ℝ) ^ m * (((3 : ℝ) ^ (m - n))⁻¹ * Real.sqrt (subcubeBlockDeviation P m n a))
              = (((3 : ℝ) ^ n * (3 : ℝ) ^ (m - n)) * ((3 : ℝ) ^ (m - n))⁻¹) *
                  Real.sqrt (subcubeBlockDeviation P m n a) := by rw [e]; ring
            _ = _ := by rw [mul_inv_cancel_right₀ h3]
        exact key.symm

/-- The sum over the scales of the square roots of the deviations. -/
theorem sum_three_pow_sqrt_le (m : ℕ) {Dv s : ℕ → ℝ} {Gc t : ℝ} (hG : 0 ≤ Gc)
    (hs : ∀ k, 0 ≤ s k) (ht : 0 ≤ t) (hDv : ∀ k ∈ Finset.range m, Dv k ≤ 3 * Gc * (s k + t)) :
    ∑ k ∈ Finset.range m, (3 : ℝ) ^ k * Real.sqrt (Dv k) ≤
      Real.sqrt (3 * Gc) * (∑ k ∈ Finset.range m, (3 : ℝ) ^ k * Real.sqrt (s k) +
        (3 : ℝ) ^ m * Real.sqrt t) := by
  have hgeom := mul_le_mul_of_nonneg_right (sum_three_pow_le_three_pow m) (Real.sqrt_nonneg t)
  calc ∑ k ∈ Finset.range m, (3 : ℝ) ^ k * Real.sqrt (Dv k)
      ≤ ∑ k ∈ Finset.range m, (3 : ℝ) ^ k *
          (Real.sqrt (3 * Gc) * (Real.sqrt (s k) + Real.sqrt t)) :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          (sqrt_le_sqrt_three_mul_add hG (hs k) ht (hDv k hk)) (pow_nonneg (by norm_num) k)
    _ = Real.sqrt (3 * Gc) * (∑ k ∈ Finset.range m, (3 : ℝ) ^ k * Real.sqrt (s k) +
          (∑ k ∈ Finset.range m, (3 : ℝ) ^ k) * Real.sqrt t) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right hgeom _) (Real.sqrt_nonneg _)

/-! ## The deterministic bound -/

/-! ## The two blocks of the bound -/

/-- `|S(X, X*)|² ≤ 2 C² + 2`. -/
theorem euclideanSq_effectiveMeanVec_le {P : Measure (GeneralCoefficientField d Λ)} {Ce : ℝ}
    (hEI : ∀ Y : BlockVec d, blockVecDot (blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Y)
      (blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Y) ≤ Ce ^ 2 * blockVecDot Y Y)
    {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d) (hXs : Xs ∈ blockUnitBall d) :
    euclideanSq (effectiveMeanVec P X Xs).1 + euclideanSq (effectiveMeanVec P X Xs).2 ≤
      2 * Ce ^ 2 + 2 := by
  have h1 : euclideanSq (effectiveMeanVec P X Xs).1 ≤
      2 * euclideanSq (blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Xs).1 +
        2 * euclideanSq X.1 :=
    euclideanSq_sub_le_two _ _
  have h2 : euclideanSq (effectiveMeanVec P X Xs).2 ≤
      2 * euclideanSq (blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Xs).2 +
        2 * euclideanSq X.2 :=
    euclideanSq_sub_le_two _ _
  have hXs1 : blockVecDot Xs Xs < 1 := mem_blockUnitBall_iff.mp hXs
  have hX1 : blockVecDot X X < 1 := mem_blockUnitBall_iff.mp hX
  have hu : blockVecDot (blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Xs)
      (blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Xs) ≤ Ce ^ 2 :=
    (hEI Xs).trans ((mul_le_mul_of_nonneg_left hXs1.le (sq_nonneg Ce)).trans_eq (mul_one _))
  rw [blockVecDot_self_eq_euclideanSq] at hu hX1
  linarith

/-- The `S` block of the bound. -/
theorem hatNegativeBlockNorm_effectiveMeanVec_le {P : Measure (GeneralCoefficientField d Λ)}
    {C₁ Ce B : ℝ} (hC₁ : 0 ≤ C₁) (h112 : HatPoincare d C₁)
    (hEI : ∀ Y : BlockVec d, blockVecDot (blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Y)
      (blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Y) ≤ Ce ^ 2 * blockVecDot Y Y)
    (hB0 : 0 ≤ B)
    (hBP : ∀ (D : Domain d) (a' : GeneralCoefficientField d Λ), blockCoarseDist P D a' ≤ B)
    (m : ℕ) (a : GeneralCoefficientField d Λ) {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d)
    (hXs : Xs ∈ blockUnitBall d) {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer (triadicCube d m) X.1 X.2 Xs.1 Xs.2 S₁ S₂) :
    hatNegativeBlockNorm (triadicCube d m) S₁ S₂ (effectiveMeanVec P X Xs) ≤
      ENNReal.ofReal (2 * C₁ * Real.sqrt (d : ℝ) *
        (Real.sqrt (8 * blockBoundConst Λ ^ 2 + 2 * (2 * Ce ^ 2 + 2)) +
          Real.sqrt (3 * (blockBoundConst Λ + fluxBoundConst Λ + B)) *
            ((3 : ℝ) ^ m * Real.sqrt (blockCoarseDeviation P m a) +
              (3 : ℝ) ^ m * Real.sqrt (blockCoarseDist P (triadicCubeDomain d m) a)))) := by
  have hCb := blockBoundConst_pos Λ
  have hK := fluxBoundConst_pos Λ
  have hG0 : 0 ≤ blockBoundConst Λ + fluxBoundConst Λ + B := by positivity
  have hS₁ : MemLp S₁ 2 (volume.restrict (triadicCube d m)) := hS.1.1.1
  have hS₂ : MemLp S₂ 2 (volume.restrict (triadicCube d m)) := hS.1.2.1.1
  refine (hatNegativeBlockNorm_le_of_hatPoincare hC₁ h112 m (effectiveMeanVec P X Xs)
    hS₁ hS₂).trans (ENNReal.ofReal_le_ofReal ?_)
  have hcn := euclideanSq_effectiveMeanVec_le hEI hX hXs
  have hJ := a.blockJ_triadicCube_le_of_mem_blockUnitBall m hX hXs
  have hAle : (⨍ x in triadicCube d m, euclideanSq (S₁ x - (effectiveMeanVec P X Xs).1)) +
      ⨍ x in triadicCube d m, euclideanSq (S₂ x - (effectiveMeanVec P X Xs).2) ≤
        8 * blockBoundConst Λ ^ 2 + 2 * (2 * Ce ^ 2 + 2) := by
    have h := setAverage_euclideanSq_sub_pair_le a m hS (effectiveMeanVec P X Xs)
    have h2 := mul_le_mul_of_nonneg_left hJ (by positivity : (0 : ℝ) ≤ 4 * blockBoundConst Λ)
    nlinarith
  have hs0 : ∀ k, 0 ≤ subcubeBlockDeviation P m k a := fun k => subcubeBlockDeviation_nonneg P m k a
  have ht0 := blockCoarseDist_nonneg P (triadicCubeDomain d m) a
  have hsum := sum_three_pow_sqrt_le m (Dv := fun k =>
      cellAverageDeviation m k (fun x => S₁ x - (effectiveMeanVec P X Xs).1) +
        cellAverageDeviation m k (fun x => S₂ x - (effectiveMeanVec P X Xs).2))
    (s := fun k => subcubeBlockDeviation P m k a) hG0 hs0 ht0 (fun k hk => by
      have h := cellAverageDeviation_pair_le a hBP m k
        (Nat.le_of_lt (Finset.mem_range.mp hk)) hX hXs hS
      have h1 := hs0 k
      nlinarith [mul_nonneg hK.le h1, mul_nonneg hK.le ht0, mul_nonneg hB0 ht0])
  have hE1 := sum_three_pow_sqrt_subcube_le P m a
  refine mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt hAle)
    (hsum.trans (mul_le_mul_of_nonneg_left (add_le_add hE1 le_rfl) (Real.sqrt_nonneg _))))
    (by positivity)

/-- The flux block of the bound. -/
theorem hatNegativeBlockNorm_flux_le {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) {C₁ Ce B : ℝ} (hC₁ : 0 ≤ C₁) (h112 : HatPoincare d C₁)
    (hEA : ∀ Y : BlockVec d, blockVecDot (blockMatVecMul (effectiveBlockMatrix P) Y)
      (blockMatVecMul (effectiveBlockMatrix P) Y) ≤ Ce ^ 2 * blockVecDot Y Y)
    (hEI : ∀ Y : BlockVec d, blockVecDot (blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Y)
      (blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Y) ≤ Ce ^ 2 * blockVecDot Y Y)
    (hB0 : 0 ≤ B)
    (hBP : ∀ (D : Domain d) (a' : GeneralCoefficientField d Λ), blockCoarseDist P D a' ≤ B)
    (m : ℕ) (a : GeneralCoefficientField d Λ) {X Xs : BlockVec d} (hX : X ∈ blockUnitBall d)
    (hXs : Xs ∈ blockUnitBall d) {S₁ S₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer (triadicCube d m) X.1 X.2 Xs.1 Xs.2 S₁ S₂) :
    hatNegativeBlockNorm (triadicCube d m)
        (fun x => (blockFluxField a (triadicCubeDomain d m) S₁ S₂ x).1)
        (fun x => (blockFluxField a (triadicCubeDomain d m) S₁ S₂ x).2)
        (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)) ≤
      ENNReal.ofReal (2 * C₁ * Real.sqrt (d : ℝ) *
        (Real.sqrt (8 * fluxBoundConst Λ * blockBoundConst Λ + 2 * Ce ^ 2 * (2 * Ce ^ 2 + 2)) +
          Real.sqrt (3 * (blockBoundConst Λ + fluxBoundConst Λ + B)) *
            ((3 : ℝ) ^ m * Real.sqrt (blockCoarseDeviation P m a) +
              (3 : ℝ) ^ m * Real.sqrt (blockCoarseDist P (triadicCubeDomain d m) a)))) := by
  have hCb := blockBoundConst_pos Λ
  have hK := fluxBoundConst_pos Λ
  have hG0 : 0 ≤ blockBoundConst Λ + fluxBoundConst Λ + B := by positivity
  have hS₁ : MemLp S₁ 2 (volume.restrict (triadicCube d m)) := hS.1.1.1
  have hS₂ : MemLp S₂ 2 (volume.restrict (triadicCube d m)) := hS.1.2.1.1
  have hQ := volume_triadicCube_ne_top d m
  have hF₁ : MemLp (fun x => (blockFluxField a (triadicCubeDomain d m) S₁ S₂ x).1) 2
      (volume.restrict (triadicCube d m)) :=
    memLp_pi_iff.mpr fun i => memLp_blockFluxField_fst a (triadicCubeDomain d m) hQ hS₁ hS₂ i
  have hF₂ : MemLp (fun x => (blockFluxField a (triadicCubeDomain d m) S₁ S₂ x).2) 2
      (volume.restrict (triadicCube d m)) :=
    memLp_pi_iff.mpr fun i => memLp_blockFluxField_snd a (triadicCubeDomain d m) hQ hS₁ hS₂ i
  refine (hatNegativeBlockNorm_le_of_hatPoincare hC₁ h112 m
    (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)) hF₁ hF₂).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hcn := euclideanSq_effectiveMeanVec_le hEI hX hXs
  have hc'n : euclideanSq (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).1 +
      euclideanSq (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).2 ≤
      Ce ^ 2 * (2 * Ce ^ 2 + 2) := by
    have h := hEA (effectiveMeanVec P X Xs)
    rw [blockVecDot_self_eq_euclideanSq, blockVecDot_self_eq_euclideanSq] at h
    exact h.trans (mul_le_mul_of_nonneg_left hcn (sq_nonneg _))
  have hJ := a.blockJ_triadicCube_le_of_mem_blockUnitBall m hX hXs
  have hAle : (⨍ x in triadicCube d m, euclideanSq ((blockFluxField a (triadicCubeDomain d m)
        S₁ S₂ x).1 - (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).1)) +
      ⨍ x in triadicCube d m, euclideanSq ((blockFluxField a (triadicCubeDomain d m) S₁ S₂ x).2 -
        (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).2) ≤
        8 * fluxBoundConst Λ * blockBoundConst Λ + 2 * Ce ^ 2 * (2 * Ce ^ 2 + 2) := by
    have h := setAverage_euclideanSq_sub_blockFluxField_le a (triadicCubeDomain d m) m hS
      (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs))
    have h2 := mul_le_mul_of_nonneg_left hJ (by positivity : (0 : ℝ) ≤ 4 * fluxBoundConst Λ)
    nlinarith
  have hs0 : ∀ k, 0 ≤ subcubeBlockDeviation P m k a := fun k => subcubeBlockDeviation_nonneg P m k a
  have ht0 := blockCoarseDist_nonneg P (triadicCubeDomain d m) a
  have hsum := sum_three_pow_sqrt_le m (Dv := fun k =>
      cellAverageDeviation m k (fun x => (blockFluxField a (triadicCubeDomain d m) S₁ S₂ x).1 -
          (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).1) +
        cellAverageDeviation m k (fun x => (blockFluxField a (triadicCubeDomain d m) S₁ S₂ x).2 -
          (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)).2))
    (s := fun k => subcubeBlockDeviation P m k a) hG0 hs0 ht0 (fun k hk => by
      have h := cellAverageDeviation_flux_pair_le hP a (triadicCubeDomain d m) hBP m k
        (Nat.le_of_lt (Finset.mem_range.mp hk)) hX hXs hS
      have h1 := hs0 k
      nlinarith [mul_nonneg hCb.le h1, mul_nonneg hCb.le ht0, mul_nonneg hB0 ht0])
  have hE1 := sum_three_pow_sqrt_subcube_le P m a
  refine mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt hAle)
    (hsum.trans (mul_le_mul_of_nonneg_left (add_le_add hE1 le_rfl) (Real.sqrt_nonneg _))))
    (by positivity)

/-! ## The split (2.18) and the bound (2.19) for blocks -/

/-- **The block (2.18)**: the maximizer is linear in `(X, X*)`. For `c ≠ 0` and every `Y`,
`S(·, X, X*) = S(·, X, 0) + c⁻¹ (S(·, cY, cX*) - S(·, cY, 0))` almost everywhere. -/
theorem responseMaximizer_ae_eq_split (a : GeneralCoefficientField d Λ) (D : Domain d)
    {X Xs Y : BlockVec d} {c : ℝ} (hc : c ≠ 0) {S₁ S₂ T₁ T₂ U₁ U₂ V₁ V₂ : Vec d → Vec d}
    (hS : a.IsResponseMaximizer D X.1 X.2 Xs.1 Xs.2 S₁ S₂)
    (hT : a.IsResponseMaximizer D X.1 X.2 0 0 T₁ T₂)
    (hU : a.IsResponseMaximizer D (c • Y).1 (c • Y).2 (c • Xs).1 (c • Xs).2 U₁ U₂)
    (hV : a.IsResponseMaximizer D (c • Y).1 (c • Y).2 0 0 V₁ V₂) :
    ∀ᵐ x ∂(volume.restrict (D : Set (Vec d))),
      S₁ x = T₁ x + c⁻¹ • (U₁ x - V₁ x) ∧ S₂ x = T₂ x + c⁻¹ • (U₂ x - V₂ x) := by
  have th := _root_.Homogenization.Book.Ch02.doubledResponseTheory D (a.toCGCoeffOn D)
  have hS' := (a.isResponseMaximizer_iff D _ _ _ _ _ _).1 hS
  have hT' := (a.isResponseMaximizer_iff D _ _ _ _ _ _).1 hT
  have hU' := (a.isResponseMaximizer_iff D _ _ _ _ _ _).1 hU
  have hV' := (a.isResponseMaximizer_iff D _ _ _ _ _ _).1 hV
  obtain ⟨W₂, hW₂⟩ := th.maximizer_exists Y Xs
  obtain ⟨W₃, hW₃⟩ := th.maximizer_exists Y 0
  obtain ⟨Z, hZ⟩ := th.maximizer_exists ((-1 : ℝ) • Y) ((-1 : ℝ) • (0 : BlockVec d))
  obtain ⟨M, hM⟩ := th.maximizer_exists (X + Y) (0 + Xs)
  have hV'' : _root_.Homogenization.Book.Ch02.IsDoubledResponseMaximizer D (a.toCGCoeffOn D)
      (c • Y) (c • (0 : BlockVec d)) ⟨V₁, V₂⟩ := by
    rw [smul_zero]
    exact hV'
  have hS'' : _root_.Homogenization.Book.Ch02.IsDoubledResponseMaximizer D (a.toCGCoeffOn D)
      ((X + Y) + (-1 : ℝ) • Y) ((0 + Xs) + (-1 : ℝ) • (0 : BlockVec d)) ⟨S₁, S₂⟩ := by
    rw [neg_one_smul, add_neg_cancel_right, smul_zero, add_zero, zero_add]
    exact hS'
  have e1 := th.maximizer_smul_sameAE c Y Xs _ W₂ hU' hW₂
  have e2 := th.maximizer_smul_sameAE c Y 0 _ W₃ hV'' hW₃
  have e3 := th.maximizer_smul_sameAE (-1) Y 0 Z W₃ hZ hW₃
  have e4 := th.maximizer_add_sameAE X 0 Y Xs M _ W₂ hM hT' hW₂
  have e5 := th.maximizer_add_sameAE (X + Y) (0 + Xs) ((-1 : ℝ) • Y) ((-1 : ℝ) • (0 : BlockVec d))
    _ M Z hS'' hM hZ
  filter_upwards [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2] with x
    h1 h1' h2 h2' h3 h3' h4 h4' h5 h5'
  have k1 : U₁ x = c • W₂.potential x := h1
  have k1' : U₂ x = c • W₂.flux x := h1'
  have k2 : V₁ x = c • W₃.potential x := h2
  have k2' : V₂ x = c • W₃.flux x := h2'
  have k3 : Z.potential x = (-1 : ℝ) • W₃.potential x := h3
  have k3' : Z.flux x = (-1 : ℝ) • W₃.flux x := h3'
  have k4 : M.potential x = T₁ x + W₂.potential x := h4
  have k4' : M.flux x = T₂ x + W₂.flux x := h4'
  have k5 : S₁ x = M.potential x + Z.potential x := h5
  have k5' : S₂ x = M.flux x + Z.flux x := h5'
  refine ⟨?_, ?_⟩
  · rw [k5, k4, k3, k1, k2, ← smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul, neg_one_smul,
      sub_eq_add_neg, add_assoc]
  · rw [k5', k4', k3', k1', k2', ← smul_sub, smul_smul, inv_mul_cancel₀ hc, one_smul,
      neg_one_smul, sub_eq_add_neg, add_assoc]

/-- `J(D, Y, X*) ≤ ½ (|A(D) - Ā| + |A*(D)⁻¹ - Ā⁻¹|)` when `ĀY = X*`, by (10.41): `J(Y, X*)`
computed with `Ā` in place of `A(D)` vanishes. -/
theorem blockJ_le_of_blockMatVecMul_effective {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) (a : GeneralCoefficientField d Λ) (D : Domain d)
    {Y Xs : BlockVec d} (hY : Y ∈ blockUnitBall d) (hXs : Xs ∈ blockUnitBall d)
    (hrel : blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Xs = Y) :
    a.blockJ D Y Xs ≤ (1 / 2 : ℝ) * blockCoarseDist P D a := by
  have hY1 : blockVecDot Y Y < 1 := mem_blockUnitBall_iff.mp hY
  have hXs1 : blockVecDot Xs Xs < 1 := mem_blockUnitBall_iff.mp hXs
  have h0 := blockVecDot_nonneg Y
  have h0s := blockVecDot_nonneg Xs
  have huv : blockVecDot Y Y * blockVecDot Y Y ≤ 1 ^ 2 := by nlinarith
  have huvs : blockVecDot Xs Xs * blockVecDot Xs Xs ≤ 1 ^ 2 := by nlinarith
  have t1 := abs_blockVecDot_sub_le (a.coarseMatrix D) (effectiveBlockMatrix P) Y Y (c := 1)
    zero_le_one huv
  have t3 := abs_blockVecDot_sub_le (a.coarseStarInv D) (blockMatInv (effectiveBlockMatrix P))
    Xs Xs (c := 1) zero_le_one huvs
  have e1 : blockMatVecMul (effectiveBlockMatrix P) Y = Xs := by
    rw [← hrel, blockMatVecMul_blockMatInv_blockMatVecMul (isUnit_det_effective hP)]
  rw [e1] at t1
  rw [hrel] at t3
  have hcomm := blockVecDot_comm Xs Y
  rw [a.blockJ_eq_blockQuad D]
  unfold blockCoarseDist
  rw [abs_le] at t1 t3
  linarith [t1.1, t1.2, t3.1, t3.2]

/-- `|□_m|^{1/d} = 3^m`. -/
theorem toReal_volume_triadicCube_rpow_inv_dim [NeZero d] (m : ℕ) :
    (volume (triadicCube d m)).toReal ^ ((1 : ℝ) / d) = (3 : ℝ) ^ m := by
  rw [← measureReal_def, volumeReal_triadicCube, one_div]
  exact Real.pow_rpow_inv_natCast (by positivity) (NeZero.ne d)

/-- **The block (2.19)**: `‖G‖_{Ĥ̲⁻¹(□_m)} ≤ 2d 3^m ‖G‖_{L̲²(□_m)}` for the two blocks of a
field. -/
theorem hatNegativeBlockNorm_zero_le [NeZero d] (m : ℕ) {G₁ G₂ : Vec d → Vec d}
    (h₁ : MemLp G₁ 2 (volume.restrict (triadicCube d m)))
    (h₂ : MemLp G₂ 2 (volume.restrict (triadicCube d m))) {B : ℝ}
    (hB : ⨍ x in triadicCube d m, (euclideanSq (G₁ x) + euclideanSq (G₂ x)) ≤ B) :
    hatNegativeBlockNorm (triadicCube d m) G₁ G₂ 0 ≤
      ENNReal.ofReal (2 * d * ((3 : ℝ) ^ m * √B)) := by
  have hQ0 := volume_triadicCube_ne_zero d m
  have hQ := volume_triadicCube_ne_top d m
  have hi := (integrable_euclideanSq_of_memLp h₁).add (integrable_euclideanSq_of_memLp h₂)
  have hcomp : ∀ G : Vec d → Vec d, MemLp G 2 (volume.restrict (triadicCube d m)) →
      (∀ x, euclideanSq (G x) ≤ euclideanSq (G₁ x) + euclideanSq (G₂ x)) → ∀ j : Fin d,
      hatNegativeSobolevNorm (triadicCube d m) (fun x => G x j) ≤
        ENNReal.ofReal ((3 : ℝ) ^ m * √B) := by
    intro G hG hle j
    refine (hatNegativeSobolevNorm_le_rms hQ0 hQ (hG.eval j)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [toReal_volume_triadicCube_rpow_inv_dim]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    show √(⨍ x in triadicCube d m, (G x j) ^ 2) ≤ √B
    refine Real.sqrt_le_sqrt ((setAverage_mono_of_integrableOn (hG.eval j).integrable_sq hi
      fun x => ?_).trans hB)
    refine le_trans ?_ (hle x)
    unfold euclideanSq dot
    rw [sq]
    exact Finset.single_le_sum (f := fun i => G x i * G x i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ j)
  have e1 : (fun x => G₁ x - (0 : BlockVec d).1) = G₁ := funext fun x => by simp
  have e2 : (fun x => G₂ x - (0 : BlockVec d).2) = G₂ := funext fun x => by simp
  unfold hatNegativeBlockNorm
  rw [e1, e2]
  unfold vectorHatNegativeSobolevNorm
  refine (add_le_add (Finset.sum_le_sum fun j _ => hcomp G₁ h₁
      (fun x => le_add_of_nonneg_right (euclideanSq_nonneg _)) j)
    (Finset.sum_le_sum fun j _ => hcomp G₂ h₂
      (fun x => le_add_of_nonneg_left (euclideanSq_nonneg _)) j)).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- `‖f + k (g - h)‖_{Ĥ̲⁻¹(U)} ≤ ‖f‖ + k (‖g‖ + ‖h‖)` for `k ≥ 0`. -/
theorem hatNegativeSobolevNorm_add_mul_sub_le {U : Set (Vec d)} {f g h : Vec d → ℝ} {k : ℝ}
    (hk : 0 ≤ k) (hf : MemLp f 2 (volume.restrict U)) (hg : MemLp g 2 (volume.restrict U))
    (hh : MemLp h 2 (volume.restrict U)) :
    hatNegativeSobolevNorm U (fun x => f x + k * (g x - h x)) ≤
      hatNegativeSobolevNorm U f +
        ENNReal.ofReal k * (hatNegativeSobolevNorm U g + hatNegativeSobolevNorm U h) := by
  have hgh : MemLp (fun x => g x - h x) 2 (volume.restrict U) := hg.sub hh
  refine (hatNegativeSobolevNorm_add_le hf (hgh.const_mul k)).trans (add_le_add le_rfl ?_)
  refine (TwoScale.hatNegativeSobolevNorm_const_mul_le U k _).trans ?_
  rw [abs_of_nonneg hk]
  refine mul_le_mul' le_rfl ?_
  refine (hatNegativeSobolevNorm_congr_ae (f' := fun x => g x + -h x)
    (Filter.Eventually.of_forall fun x => sub_eq_add_neg (g x) (h x))).trans_le ?_
  refine (hatNegativeSobolevNorm_add_le (h := fun x => -h x) hg hh.neg).trans_eq ?_
  rw [hatNegativeSobolevNorm_neg]

/-- The `Ĥ̲⁻¹` norm of a block field split as in (2.18). -/
theorem hatNegativeBlockNorm_le_of_ae_eq_split {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    {S₁ S₂ T₁ T₂ U₁ U₂ V₁ V₂ : Vec d → Vec d} {cS cT cU cV : BlockVec d} {k : ℝ} (hk : 0 ≤ k)
    (hT₁ : MemLp T₁ 2 (volume.restrict U)) (hT₂ : MemLp T₂ 2 (volume.restrict U))
    (hU₁ : MemLp U₁ 2 (volume.restrict U)) (hU₂ : MemLp U₂ 2 (volume.restrict U))
    (hV₁ : MemLp V₁ 2 (volume.restrict U)) (hV₂ : MemLp V₂ 2 (volume.restrict U))
    (hS : ∀ᵐ x ∂(volume.restrict U),
      S₁ x = T₁ x + k • (U₁ x - V₁ x) ∧ S₂ x = T₂ x + k • (U₂ x - V₂ x))
    (hc : cS = cT + k • (cU - cV)) :
    hatNegativeBlockNorm U S₁ S₂ cS ≤ hatNegativeBlockNorm U T₁ T₂ cT +
      ENNReal.ofReal k * (hatNegativeBlockNorm U U₁ U₂ cU + hatNegativeBlockNorm U V₁ V₂ cV) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hcomp : ∀ {S T W Z : Vec d → Vec d} {s t w z : Vec d},
      MemLp T 2 (volume.restrict U) → MemLp W 2 (volume.restrict U) →
      MemLp Z 2 (volume.restrict U) → s = t + k • (w - z) →
      (∀ᵐ x ∂(volume.restrict U), S x = T x + k • (W x - Z x)) →
      vectorHatNegativeSobolevNorm U (fun x => S x - s) ≤
        vectorHatNegativeSobolevNorm U (fun x => T x - t) + ENNReal.ofReal k *
          (vectorHatNegativeSobolevNorm U (fun x => W x - w) +
            vectorHatNegativeSobolevNorm U (fun x => Z x - z)) := by
    intro S T W Z s t w z hT hW hZ hs hSx
    unfold vectorHatNegativeSobolevNorm
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hae : (fun x => (S x - s) j) =ᵐ[volume.restrict U]
        fun x => (T x - t) j + k * ((W x - w) j - (Z x - z) j) :=
      hSx.mono fun x hx => by
        show (S x - s) j = (T x - t) j + k * ((W x - w) j - (Z x - z) j)
        rw [hx, hs]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    refine (hatNegativeSobolevNorm_congr_ae hae).trans_le ?_
    exact hatNegativeSobolevNorm_add_mul_sub_le hk ((hT.sub (memLp_const t)).eval j)
      ((hW.sub (memLp_const w)).eval j) ((hZ.sub (memLp_const z)).eval j)
  have h1 := hcomp (S := S₁) (s := cS.1) (t := cT.1) (w := cU.1) (z := cV.1) hT₁ hU₁ hV₁
    (by rw [hc]; rfl) (hS.mono fun x hx => hx.1)
  have h2 := hcomp (S := S₂) (s := cS.2) (t := cT.2) (w := cU.2) (z := cV.2) hT₂ hU₂ hV₂
    (by rw [hc]; rfl) (hS.mono fun x hx => hx.2)
  unfold hatNegativeBlockNorm
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring

/-! ## The deterministic bound -/

/-- `a + k (u + b)` in `ℝ≥0∞`. -/
theorem ofReal_add_mul_add_eq {a k u b : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ k) (hu : 0 ≤ u) (hb : 0 ≤ b) :
    ENNReal.ofReal a + ENNReal.ofReal k * (ENNReal.ofReal u + ENNReal.ofReal b) =
      ENNReal.ofReal (a + k * (u + b)) := by
  rw [← ENNReal.ofReal_add hu hb, ← ENNReal.ofReal_mul hk,
    ← ENNReal.ofReal_add ha (by positivity)]

/-- **The deterministic bound behind (10.62)**, the block analogue of (2.67): there are
`K₁, K₂ > 0` depending on `(d, Λ)` only such that for every law `P` satisfying (0.10)-(0.11),
every `m`, every coefficient field `a`, every `X, X* ∈ B₁` and every maximizer
`S = S(·, □_m, X, X*)`,
`‖S - S(X, X*)‖_{Ĥ̲⁻¹(□_m)} + ‖AS - Ā S(X, X*)‖_{Ĥ̲⁻¹(□_m)} ≤
K₁ (1 + 3^m E₁₀(m)^{1/2}) + K₂ 3^m (|A(□_m) - Ā| + |A*(□_m)⁻¹ - Ā⁻¹|)^{1/2}`. -/
theorem blockHat_responseMaximizer_le (d : ℕ) (Λ : ℝ) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ ∀ P : Measure (GeneralCoefficientField d Λ),
      GeneralLawHypotheses P → ∀ (m : ℕ) (a : GeneralCoefficientField d Λ),
        ∀ X ∈ blockUnitBall d, ∀ Xs ∈ blockUnitBall d, ∀ S₁ S₂ : Vec d → Vec d,
        a.IsResponseMaximizer (triadicCube d m) X.1 X.2 Xs.1 Xs.2 S₁ S₂ →
        hatNegativeBlockNorm (triadicCube d m) S₁ S₂ (effectiveMeanVec P X Xs) +
            hatNegativeBlockNorm (triadicCube d m)
              (fun x => (blockMatVecMul
                (blockMatrixField (a.toCGCoeffOn (triadicCubeDomain d m)) x) (S₁ x, S₂ x)).1)
              (fun x => (blockMatVecMul
                (blockMatrixField (a.toCGCoeffOn (triadicCubeDomain d m)) x) (S₁ x, S₂ x)).2)
              (blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs)) ≤
          ENNReal.ofReal (K₁ * (1 + (3 : ℝ) ^ m * Real.sqrt (blockCoarseDeviation P m a)) +
            K₂ * ((3 : ℝ) ^ m *
              Real.sqrt (blockCoarseDist P (triadicCubeDomain d m) a))) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, 1, one_pos, one_pos, fun P _ m a X _ Xs _ S₁ S₂ _ => by
      simp [hatNegativeBlockNorm, vectorHatNegativeSobolevNorm]⟩
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨C₁, hC₁, h112⟩ := proposition_1_12 (d := d)
  have h112' : HatPoincare d C₁ := h112
  obtain ⟨Ce, hCe1, hE⟩ := exists_effective_norm_bounds d Λ
  obtain ⟨B, hB0, hB⟩ := exists_blockCoarseDist_le d Λ
  have hCe0 : 0 < Ce := lt_of_lt_of_le one_pos hCe1
  have hCb := blockBoundConst_pos Λ
  have hK := fluxBoundConst_pos Λ
  obtain ⟨AS, hAS⟩ : ∃ A : ℝ, A = 8 * blockBoundConst Λ ^ 2 + 2 * (2 * Ce ^ 2 + 2) := ⟨_, rfl⟩
  obtain ⟨AF, hAF⟩ : ∃ A : ℝ,
      A = 8 * fluxBoundConst Λ * blockBoundConst Λ + 2 * Ce ^ 2 * (2 * Ce ^ 2 + 2) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = blockBoundConst Λ + fluxBoundConst Λ + B := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 4 * C₁ * Real.sqrt (d : ℝ) * Real.sqrt (3 * G) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨R₀, hR₀⟩ : ∃ R : ℝ,
      R = 2 * C₁ * Real.sqrt (d : ℝ) * (Real.sqrt AS + Real.sqrt AF) := ⟨_, rfl⟩
  have hR₀0 : 0 ≤ R₀ := by rw [hR₀]; positivity
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = Ce + 1 := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; linarith
  obtain ⟨M₂, hM₂⟩ : ∃ M : ℝ,
      M = 2 * d * (√(blockBoundConst Λ) + √(fluxBoundConst Λ)) := ⟨_, rfl⟩
  have hM₂0 : 0 ≤ M₂ := by rw [hM₂]; positivity
  refine ⟨(1 + k) * (R₀ + L) + 1, (1 + k) * L + k * M₂ + 1, by positivity, by positivity,
    fun P hP m a X hX Xs hXs S₁ S₂ hS => ?_⟩
  obtain ⟨hEA, hEI⟩ := hE P hP
  have hM0 : ∀ M : BlockMat d, blockMatVecMul M 0 = 0 := fun M => by
    simpa using blockMatVecMul_smul M 0 0
  -- `Y = Ā⁻¹X*`, scaled by `k⁻¹` into `B₁`
  obtain ⟨Y, hY⟩ : ∃ Y : BlockVec d,
      Y = blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Xs := ⟨_, rfl⟩
  have hki : k⁻¹ ≠ 0 := inv_ne_zero hk0.ne'
  have hki0 : 0 < k⁻¹ := inv_pos.mpr hk0
  have hki1 : k⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by rw [hk]; linarith)
  have hXs1 : blockVecDot Xs Xs < 1 := mem_blockUnitBall_iff.mp hXs
  have hXs0 := blockVecDot_nonneg Xs
  have h0B : (0 : BlockVec d) ∈ blockUnitBall d :=
    mem_blockUnitBall_iff.mpr (by rw [blockVecDot_zero_left]; exact one_pos)
  have hcY : k⁻¹ • Y ∈ blockUnitBall d := by
    rw [mem_blockUnitBall_iff, blockVecDot_smul_left, blockVecDot_smul_right, hY]
    have h1 := hEI Xs
    have hkC : k⁻¹ * Ce < 1 := by
      rw [← div_eq_inv_mul, div_lt_one hk0, hk]
      linarith
    have i1 : k⁻¹ * (k⁻¹ * blockVecDot (blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Xs)
        (blockMatVecMul (blockMatInv (effectiveBlockMatrix P)) Xs)) ≤
        k⁻¹ * (k⁻¹ * (Ce ^ 2 * blockVecDot Xs Xs)) := by gcongr
    have i2 : k⁻¹ * (k⁻¹ * (Ce ^ 2 * blockVecDot Xs Xs)) = (k⁻¹ * Ce) ^ 2 * blockVecDot Xs Xs := by
      ring
    have i3 : (k⁻¹ * Ce) ^ 2 * blockVecDot Xs Xs ≤ (k⁻¹ * Ce) ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) hXs1.le
    have i4 : (k⁻¹ * Ce) ^ 2 < 1 := by nlinarith [mul_pos hki0 hCe0]
    linarith
  have hcXs : k⁻¹ • Xs ∈ blockUnitBall d := by
    rw [mem_blockUnitBall_iff, blockVecDot_smul_left, blockVecDot_smul_right]
    have i1 : k⁻¹ * blockVecDot Xs Xs ≤ blockVecDot Xs Xs := mul_le_of_le_one_left hXs0 hki1
    have i2 : k⁻¹ * (k⁻¹ * blockVecDot Xs Xs) ≤ k⁻¹ * blockVecDot Xs Xs :=
      mul_le_of_le_one_left (by positivity) hki1
    linarith
  -- the three maximizers of the split (2.18)
  obtain ⟨T₁, T₂, hT⟩ := a.exists_isResponseMaximizer (triadicCubeDomain d m) X.1 X.2 0 0
  obtain ⟨U₁, U₂, hU⟩ := a.exists_isResponseMaximizer (triadicCubeDomain d m) (k⁻¹ • Y).1
    (k⁻¹ • Y).2
    (k⁻¹ • Xs).1 (k⁻¹ • Xs).2
  obtain ⟨V₁, V₂, hV⟩ := a.exists_isResponseMaximizer (triadicCubeDomain d m) (k⁻¹ • Y).1
    (k⁻¹ • Y).2 0 0
  have hsplit := responseMaximizer_ae_eq_split a (triadicCubeDomain d m) hki hS hT hU hV
  rw [inv_inv] at hsplit
  have hT' : a.IsResponseMaximizer (triadicCube d m) X.1 X.2 (0 : BlockVec d).1
      (0 : BlockVec d).2 T₁ T₂ := hT
  have hV' : a.IsResponseMaximizer (triadicCube d m) (k⁻¹ • Y).1 (k⁻¹ • Y).2 (0 : BlockVec d).1
      (0 : BlockVec d).2 V₁ V₂ := hV
  have hU' : a.IsResponseMaximizer (triadicCube d m) (k⁻¹ • Y).1 (k⁻¹ • Y).2 (k⁻¹ • Xs).1
      (k⁻¹ • Xs).2 U₁ U₂ := hU
  have hQ := volume_triadicCube_ne_top d m
  have mT₁ : MemLp T₁ 2 (volume.restrict (triadicCube d m)) := hT'.1.1.1
  have mT₂ : MemLp T₂ 2 (volume.restrict (triadicCube d m)) := hT'.1.2.1.1
  have mU₁ : MemLp U₁ 2 (volume.restrict (triadicCube d m)) := hU'.1.1.1
  have mU₂ : MemLp U₂ 2 (volume.restrict (triadicCube d m)) := hU'.1.2.1.1
  have mV₁ : MemLp V₁ 2 (volume.restrict (triadicCube d m)) := hV'.1.1.1
  have mV₂ : MemLp V₂ 2 (volume.restrict (triadicCube d m)) := hV'.1.2.1.1
  have mF : ∀ {W₁ W₂ : Vec d → Vec d}, MemLp W₁ 2 (volume.restrict (triadicCube d m)) →
      MemLp W₂ 2 (volume.restrict (triadicCube d m)) →
      MemLp (fun x => (blockFluxField a (triadicCubeDomain d m) W₁ W₂ x).1) 2
          (volume.restrict (triadicCube d m)) ∧
        MemLp (fun x => (blockFluxField a (triadicCubeDomain d m) W₁ W₂ x).2) 2
          (volume.restrict (triadicCube d m)) :=
    fun h₁ h₂ => ⟨memLp_pi_iff.mpr fun i =>
        memLp_blockFluxField_fst a (triadicCubeDomain d m) hQ h₁ h₂ i,
      memLp_pi_iff.mpr fun i => memLp_blockFluxField_snd a (triadicCubeDomain d m) hQ h₁ h₂ i⟩
  -- the means
  have hcS : effectiveMeanVec P X Xs = effectiveMeanVec P X 0 +
      k • (0 - effectiveMeanVec P (k⁻¹ • Y) 0) := by
    unfold effectiveMeanVec
    rw [hM0, ← hY, zero_sub, zero_sub, zero_sub, neg_neg, smul_smul, mul_inv_cancel₀ hk0.ne',
      one_smul]
    abel
  have hcF : blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X Xs) =
      blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P X 0) +
        k • (0 - blockMatVecMul (effectiveBlockMatrix P) (effectiveMeanVec P (k⁻¹ • Y) 0)) := by
    rw [hcS, blockMatVecMul_add, blockMatVecMul_smul, blockMatVecMul_sub_blockVec, hM0]
  -- the split of the fields and of the fluxes
  have hsplitF : ∀ᵐ x ∂(volume.restrict (triadicCube d m)),
      (blockFluxField a (triadicCubeDomain d m) S₁ S₂ x).1 =
          (blockFluxField a (triadicCubeDomain d m) T₁ T₂ x).1 +
            k • ((blockFluxField a (triadicCubeDomain d m) U₁ U₂ x).1 -
              (blockFluxField a (triadicCubeDomain d m) V₁ V₂ x).1) ∧
        (blockFluxField a (triadicCubeDomain d m) S₁ S₂ x).2 =
          (blockFluxField a (triadicCubeDomain d m) T₁ T₂ x).2 +
            k • ((blockFluxField a (triadicCubeDomain d m) U₁ U₂ x).2 -
              (blockFluxField a (triadicCubeDomain d m) V₁ V₂ x).2) := by
    filter_upwards [hsplit] with x hx
    have e : ((S₁ x, S₂ x) : BlockVec d) = (T₁ x, T₂ x) + k • ((U₁ x, U₂ x) - (V₁ x, V₂ x)) := by
      rw [hx.1, hx.2]
      rfl
    have e' : blockFluxField a (triadicCubeDomain d m) S₁ S₂ x =
        blockFluxField a (triadicCubeDomain d m) T₁ T₂ x +
          k • (blockFluxField a (triadicCubeDomain d m) U₁ U₂ x -
            blockFluxField a (triadicCubeDomain d m) V₁ V₂ x) := by
      unfold blockFluxField
      rw [e, blockMatVecMul_add, blockMatVecMul_smul, blockMatVecMul_sub_blockVec]
    rw [e']
    exact ⟨rfl, rfl⟩
  have hNS := hatNegativeBlockNorm_le_of_ae_eq_split hQ hk0.le mT₁ mT₂ mU₁ mU₂ mV₁ mV₂ hsplit
    (cU := 0) hcS
  have hNF := hatNegativeBlockNorm_le_of_ae_eq_split hQ hk0.le (mF mT₁ mT₂).1 (mF mT₁ mT₂).2
    (mF mU₁ mU₂).1 (mF mU₁ mU₂).2 (mF mV₁ mV₂).1 (mF mV₁ mV₂).2 hsplitF (cU := 0) hcF
  -- block Proposition 1.10 for `S(·, X, 0)` and `S(·, k⁻¹Y, 0)`
  have hT1 := hatNegativeBlockNorm_effectiveMeanVec_le (P := P) hC₁ h112' hEI hB0 (hB P hP)
    m a hX h0B hT'
  have hT2 := hatNegativeBlockNorm_flux_le hP hC₁ h112' hEA hEI hB0 (hB P hP) m a hX h0B hT'
  have hV1 := hatNegativeBlockNorm_effectiveMeanVec_le (P := P) hC₁ h112' hEI hB0 (hB P hP)
    m a hcY h0B hV'
  have hV2 := hatNegativeBlockNorm_flux_le hP hC₁ h112' hEA hEI hB0 (hB P hP) m a hcY h0B hV'
  rw [← hAS, ← hG] at hT1 hV1
  rw [← hAF, ← hG] at hT2 hV2
  -- the block (2.19) for `S(·, k⁻¹Y, k⁻¹X*)`, with `J ≤ ½ blockCoarseDist` by (10.41)
  have hJ : a.blockJ (triadicCube d m) (k⁻¹ • Y) (k⁻¹ • Xs) ≤
      (1 / 2 : ℝ) * blockCoarseDist P (triadicCubeDomain d m) a :=
    blockJ_le_of_blockMatVecMul_effective hP a (triadicCubeDomain d m) hcY hcXs
      (by rw [blockMatVecMul_smul, hY])
  have hdist0 := blockCoarseDist_nonneg P (triadicCubeDomain d m) a
  have hU1 := hatNegativeBlockNorm_zero_le m mU₁ mU₂
    (B := blockBoundConst Λ * blockCoarseDist P (triadicCubeDomain d m) a)
    ((setAverage_euclideanSq_pair_le_blockJ a m hU').trans (by nlinarith))
  have hU2 := hatNegativeBlockNorm_zero_le m (mF mU₁ mU₂).1 (mF mU₁ mU₂).2
    (B := fluxBoundConst Λ * blockCoarseDist P (triadicCubeDomain d m) a)
    ((setAverage_euclideanSq_blockFluxField_le a (triadicCubeDomain d m) m hU').trans
      (by nlinarith))
  -- the sum
  obtain ⟨t1, ht1⟩ : ∃ t : ℝ, t = (3 : ℝ) ^ m * Real.sqrt (blockCoarseDeviation P m a) :=
    ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t : ℝ,
      t = (3 : ℝ) ^ m * Real.sqrt (blockCoarseDist P (triadicCubeDomain d m) a) := ⟨_, rfl⟩
  have ht10 : 0 ≤ t1 := by rw [ht1]; positivity
  have ht20 : 0 ≤ t2 := by rw [ht2]; positivity
  have eU1 : (3 : ℝ) ^ m * √(blockBoundConst Λ * blockCoarseDist P (triadicCubeDomain d m) a) =
      √(blockBoundConst Λ) * t2 := by
    rw [Real.sqrt_mul hCb.le, ht2]
    ring
  have eU2 : (3 : ℝ) ^ m * √(fluxBoundConst Λ * blockCoarseDist P (triadicCubeDomain d m) a) =
      √(fluxBoundConst Λ) * t2 := by
    rw [Real.sqrt_mul hK.le, ht2]
    ring
  rw [eU1] at hU1
  rw [eU2] at hU2
  rw [← ht1, ← ht2] at hT1 hT2 hV1 hV2
  obtain ⟨aS, haS⟩ : ∃ x : ℝ, x = 2 * C₁ * Real.sqrt (d : ℝ) *
      (Real.sqrt AS + Real.sqrt (3 * G) * (t1 + t2)) := ⟨_, rfl⟩
  obtain ⟨aF, haF⟩ : ∃ x : ℝ, x = 2 * C₁ * Real.sqrt (d : ℝ) *
      (Real.sqrt AF + Real.sqrt (3 * G) * (t1 + t2)) := ⟨_, rfl⟩
  rw [← haS] at hT1 hV1
  rw [← haF] at hT2 hV2
  have haS0 : 0 ≤ aS := by rw [haS]; positivity
  have haF0 : 0 ≤ aF := by rw [haF]; positivity
  have huS0 : 0 ≤ 2 * d * (√(blockBoundConst Λ) * t2) := by positivity
  have huF0 : 0 ≤ 2 * d * (√(fluxBoundConst Λ) * t2) := by positivity
  rw [← ht1, ← ht2]
  refine (add_le_add hNS hNF).trans ?_
  refine (add_le_add (add_le_add hT1 (mul_le_mul' le_rfl (add_le_add hU1 hV1)))
    (add_le_add hT2 (mul_le_mul' le_rfl (add_le_add hU2 hV2)))).trans ?_
  rw [ofReal_add_mul_add_eq haS0 hk0.le huS0 haS0, ofReal_add_mul_add_eq haF0 hk0.le huF0 haF0,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : aS + aF = R₀ + L * (t1 + t2) := by
    rw [haS, haF, hR₀, hL]
    ring
  have eM : 2 * d * (√(blockBoundConst Λ) * t2) + 2 * d * (√(fluxBoundConst Λ) * t2) =
      M₂ * t2 := by
    rw [hM₂]
    ring
  have eL : aS + k * (2 * d * (√(blockBoundConst Λ) * t2) + aS) +
      (aF + k * (2 * d * (√(fluxBoundConst Λ) * t2) + aF)) = (1 + k) * (aS + aF) +
        k * (2 * d * (√(blockBoundConst Λ) * t2) + 2 * d * (√(fluxBoundConst Λ) * t2)) := by
    ring
  rw [eL, e, eM]
  have h1k : 0 ≤ 1 + k := by linarith
  nlinarith [mul_nonneg h1k (mul_nonneg hR₀0 ht10), mul_nonneg h1k hL0, mul_nonneg h1k hR₀0]

end QSH
