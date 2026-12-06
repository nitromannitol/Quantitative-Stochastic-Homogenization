import QuantitativeStochasticHomogenization.Ch10.Sec04.EntrywiseRate
import QuantitativeStochasticHomogenization.Ch10.Sec03.HatNegativeEstimate
import QuantitativeStochasticHomogenization.Ch02.Sec03.CoarseDeviationOs

/-!
# Section 10.4: the coarse deviation `E₁₀(m)` and its `O₁` bound

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.4, the analogue for blocks of the random
variable `E(m)` of (1.39) and of its bound (2.68) in the proof of Theorem 2.17.

For `n ≤ m` the cells of the partition of `□_m` are the domains `partitionDomain d n (m - n) k =
z_k + □_n`, and `A(z_k + □_n)`, `A*(z_k + □_n)⁻¹` are the coarse matrices of the cells. The
distance of a domain `D` to the homogenized matrices is
`blockCoarseDist P D a = |A(D) - Ā| + |A*(D)⁻¹ - Ā⁻¹|` (Frobenius distances of block matrices).

## Main definitions

* `subcubeBlockDeviation P m n a`: the average over the cells `z + □_n` of `□_m` of
  `blockCoarseDist P (z + □_n) a`;
* `blockCoarseDeviation P m a`: `E₁₀(m) = (Σ_{n=0}^m 3^{n-m} (subcubeBlockDeviation P m n a)^{1/2})²`.

## Main results

* `osBound_subcubeBlockDeviation_sub`: by stationarity, a bound `blockCoarseDist (□_n) ≤ c + O₁(θ)`
  gives the same bound for the average over the cells;
* `exists_blockCoarseDist_le`: `blockCoarseDist P D a` is bounded by a constant `B(d, Λ)`;
* `sqrt_blockCoarseDeviation_le_os`: if `blockCoarseDist (□_n) ≤ c 3^{-nγ} + O₁(θ 3^{-nσ})` for
  every `n`, with `γ ≤ 1` and `0 < σ < d`, then for every `m` and `ρ > 0`,
  `E₁₀(m)^{1/2} ≤ c^{1/2} (1 - 3^{γ/2-1})⁻¹ 3^{-mγ/2} + ρ + V` with `V ≤ O₁(K ρ^{1-2d} 3^{-mσ})`.
-/

open MeasureTheory

noncomputable section

namespace QSH

open _root_.Homogenization

variable {d : ℕ} {Λ : ℝ}

/-! ## The definitions -/

/-- `|A(D) - Ā| + |A*(D)⁻¹ - Ā⁻¹|` for a domain `D`. -/
def blockCoarseDist (P : Measure (GeneralCoefficientField d Λ))
    (D : _root_.Homogenization.Book.Ch02.Domain d) (a : GeneralCoefficientField d Λ) : ℝ :=
  blockFrobeniusDist (a.coarseMatrix D) (effectiveBlockMatrix P) +
    blockFrobeniusDist (a.coarseStarInv D) (Book.Ch02.blockMatInv (effectiveBlockMatrix P))

/-- The average `|Z_n|⁻¹ Σ_{z ∈ Z_n} (|A(z + □_n) - Ā| + |A*(z + □_n)⁻¹ - Ā⁻¹|)` over the
subcubes `z + □_n` of `□_m`. -/
def subcubeBlockDeviation (P : Measure (GeneralCoefficientField d Λ)) (m n : ℕ)
    (a : GeneralCoefficientField d Λ) : ℝ :=
  (1 / ((3 : ℝ) ^ (m - n)) ^ d) * ∑ k : Fin d → Fin (3 ^ (m - n)),
    blockCoarseDist P (partitionDomain d n (m - n) k) a

/-- **The random variable `E₁₀(m)`**, the copy of `E(m)` of (1.39) for the block matrices. -/
def blockCoarseDeviation (P : Measure (GeneralCoefficientField d Λ)) (m : ℕ)
    (a : GeneralCoefficientField d Λ) : ℝ :=
  (∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ * Real.sqrt (subcubeBlockDeviation P m n a)) ^
    2

theorem blockCoarseDist_nonneg (P : Measure (GeneralCoefficientField d Λ))
    (D : _root_.Homogenization.Book.Ch02.Domain d) (a : GeneralCoefficientField d Λ) :
    0 ≤ blockCoarseDist P D a :=
  add_nonneg (blockFrobeniusDist_nonneg _ _) (blockFrobeniusDist_nonneg _ _)

theorem subcubeBlockDeviation_nonneg (P : Measure (GeneralCoefficientField d Λ)) (m n : ℕ)
    (a : GeneralCoefficientField d Λ) : 0 ≤ subcubeBlockDeviation P m n a :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => blockCoarseDist_nonneg _ _ _)

/-! ## Measurability -/

theorem measurable_blockCoarseDist (P : Measure (GeneralCoefficientField d Λ))
    (D : _root_.Homogenization.Book.Ch02.Domain d) :
    Measurable (blockCoarseDist P D) :=
  (measurable_blockFrobeniusDist_coarseMatrix D _).add
    (measurable_blockFrobeniusDist_coarseStarInv D _)

theorem measurable_subcubeBlockDeviation (P : Measure (GeneralCoefficientField d Λ)) (m n : ℕ) :
    Measurable (subcubeBlockDeviation P m n) := by
  unfold subcubeBlockDeviation
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ => measurable_blockCoarseDist P _)

/-! ## Boundedness -/

/-- The distances `|A(D) - Ā| + |A*(D)⁻¹ - Ā⁻¹|` are bounded by a constant `B(d, Λ)`. -/
theorem exists_blockCoarseDist_le (d : ℕ) (Λ : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P →
      ∀ (D : _root_.Homogenization.Book.Ch02.Domain d) (a : GeneralCoefficientField d Λ),
        blockCoarseDist P D a ≤ B := by
  obtain ⟨C, hC1, h⟩ := effectiveBlockMatrix_holds d Λ
  have hK := blockBoundConst_pos Λ
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
  refine ⟨4 * d * (blockBoundConst Λ + C), by positivity, fun P hP D a => ?_⟩
  obtain ⟨-, hsym, hq⟩ := h P hP
  have hq' : ∀ X : BlockVec d,
      C⁻¹ * blockVecDot X X ≤ blockVecDot X (blockMatVecMul (effectiveBlockMatrix P) X) ∧
        blockVecDot X (blockMatVecMul (effectiveBlockMatrix P) X) ≤ C * blockVecDot X X :=
    fun X => by
      rw [blockVecDot_self_eq_euclideanSq]
      exact hq X
  obtain ⟨-, hsymInv, hqi⟩ := blockMatInv_quad_bounds_of_inv_le hsym hC1 hq'
  have habs : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := fun x y => by
    rw [abs_le]
    constructor <;>
      linarith [abs_nonneg x, abs_nonneg y, le_abs_self x, le_abs_self y, neg_abs_le x,
        neg_abs_le y]
  have hA : ∀ α β : BlockCoord d, |blockMatEntry (effectiveBlockMatrix P) α β| ≤ C := fun α β =>
    abs_blockMatEntry_le_of_quad_le hsym
      (fun X => (mul_nonneg (inv_nonneg.2 hC0.le) (blockVecDot_nonneg X)).trans (hq' X).1)
      (fun X => (hq' X).2) α β
  have hAi : ∀ α β : BlockCoord d,
      |blockMatEntry (Book.Ch02.blockMatInv (effectiveBlockMatrix P)) α β| ≤ C := fun α β =>
    abs_blockMatEntry_le_of_quad_le hsymInv
      (fun X => (mul_nonneg (inv_nonneg.2 hC0.le) (blockVecDot_nonneg X)).trans (hqi X).1)
      (fun X => (hqi X).2) α β
  have e1 : ∀ α β : BlockCoord d, |blockMatEntry (a.coarseMatrix D) α β -
      blockMatEntry (effectiveBlockMatrix P) α β| ≤ blockBoundConst Λ + C := fun α β =>
    (habs _ _).trans (add_le_add (a.abs_blockMatEntry_coarseMatrix_le D α β) (hA α β))
  have e2 : ∀ α β : BlockCoord d, |blockMatEntry (a.coarseStarInv D) α β -
      blockMatEntry (Book.Ch02.blockMatInv (effectiveBlockMatrix P)) α β| ≤
        blockBoundConst Λ + C := fun α β =>
    (habs _ _).trans (add_le_add (a.abs_blockMatEntry_coarseStarInv_le D α β) (hAi α β))
  have f1 := blockFrobeniusDist_le_of_abs_sub_le (by positivity) e1
  have f2 := blockFrobeniusDist_le_of_abs_sub_le (by positivity) e2
  unfold blockCoarseDist
  linarith

/-- The averages over the subcubes are bounded by the bound of the distances. -/
theorem subcubeBlockDeviation_le {P : Measure (GeneralCoefficientField d Λ)} {B : ℝ}
    (hB : ∀ (D : _root_.Homogenization.Book.Ch02.Domain d) (a : GeneralCoefficientField d Λ),
      blockCoarseDist P D a ≤ B) (m n : ℕ) (a : GeneralCoefficientField d Λ) :
    subcubeBlockDeviation P m n a ≤ B := by
  have hN0 : (0 : ℝ) < ((3 : ℝ) ^ (m - n)) ^ d := by positivity
  have h1 := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin d → Fin (3 ^ (m - n))))) =>
    hB (partitionDomain d n (m - n) k) a
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_fun_fin_three_pow] at h1
  unfold subcubeBlockDeviation
  calc 1 / ((3 : ℝ) ^ (m - n)) ^ d * ∑ k : Fin d → Fin (3 ^ (m - n)),
        blockCoarseDist P (partitionDomain d n (m - n) k) a
      ≤ 1 / ((3 : ℝ) ^ (m - n)) ^ d * (((3 : ℝ) ^ (m - n)) ^ d * B) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = B := by field_simp

/-! ## Stationarity -/

/-- **Translation covariance of the distances**: `|A(D) - Ā| + |A*(D)⁻¹ - Ā⁻¹|` of `T_y a` is the
distance of `y + D` for `a`. -/
theorem blockCoarseDist_translate (P : Measure (GeneralCoefficientField d Λ))
    (D : _root_.Homogenization.Book.Ch02.Domain d) (y : Vec d) (a : GeneralCoefficientField d Λ) :
    blockCoarseDist P D (a.translate y) = blockCoarseDist P (shiftDomain D y) a := by
  unfold blockCoarseDist
  rw [GeneralCoefficientField.coarseMatrix_translate, GeneralCoefficientField.coarseStarInv_translate]

/-- **The averages over the subcubes**: if `|A(□_n) - Ā| + |A*(□_n)⁻¹ - Ā⁻¹| ≤ c + O₁(θ)`, then by
stationarity the average of `|A(z + □_n) - Ā| + |A*(z + □_n)⁻¹ - Ā⁻¹|` over the subcubes of `□_m`
is `≤ c + O₁(θ)`. -/
theorem osBound_subcubeBlockDeviation_sub {P : Measure (GeneralCoefficientField d Λ)}
    (hP : GeneralLawHypotheses P) (m n : ℕ) {c θ : ℝ}
    (h : OsBound P (fun a => blockCoarseDist P (triadicCubeDomain d n) a - c) 1 θ) :
    OsBound P (fun a => subcubeBlockDeviation P m n a - c) 1 θ := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((3 : ℝ) ^ (m - n)) ^ d := ⟨_, rfl⟩
  have hN0 : 0 < N := by rw [hN]; positivity
  have hX : ∀ k ∈ (Finset.univ : Finset (Fin d → Fin (3 ^ (m - n)))), OsBound P (fun a => N⁻¹ *
      (blockCoarseDist P (triadicCubeDomain d n)
        (a.translate (latticeShift (partitionCenter n (m - n) k))) - c)) 1 (N⁻¹ * θ) := fun k _ =>
    (h.comp_measurePreserving ⟨measurable_translate_general _, hP.2.1 _⟩).const_mul
      (inv_pos.mpr hN0)
  have hne : (Finset.univ : Finset (Fin d → Fin (3 ^ (m - n)))).Nonempty :=
    ⟨fun _ => ⟨0, pow_pos (by norm_num) _⟩, Finset.mem_univ _⟩
  have hsum := osBound_finset_sum Finset.univ hne le_rfl hX
  have hscale : ∑ _k : Fin d → Fin (3 ^ (m - n)), N⁻¹ * θ = θ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_fun_fin_three_pow, ← hN,
      ← mul_assoc, mul_inv_cancel₀ hN0.ne', one_mul]
  rw [hscale] at hsum
  refine hsum.of_le ((measurable_subcubeBlockDeviation P m n).sub_const c) fun a => ?_
  have e : ∑ k : Fin d → Fin (3 ^ (m - n)), N⁻¹ *
      (blockCoarseDist P (triadicCubeDomain d n)
        (a.translate (latticeShift (partitionCenter n (m - n) k))) - c) =
      N⁻¹ * ∑ k : Fin d → Fin (3 ^ (m - n)), blockCoarseDist P (partitionDomain d n (m - n) k) a -
        c := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, card_fun_fin_three_pow, ← hN, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hN0.ne', one_mul]
    simp only [blockCoarseDist_translate]
    rfl
  rw [e]
  unfold subcubeBlockDeviation
  rw [← hN, one_div]

/-! ## The bound of `E₁₀(m)` -/

/-- **(2.68) for blocks**, before the choice of `ρ`: there is `K > 0` depending on
`(c, θ, σ, γ, d, Λ)` such that, if `|A(□_n) - Ā| + |A*(□_n)⁻¹ - Ā⁻¹| ≤ c 3^{-nγ} +
O₁(θ 3^{-nσ})` for every `n`, with `γ ≤ 1` and `0 < σ < d`, then for every `m ∈ ℕ` and `ρ > 0`
there is `V ≤ O₁(K ρ^{1-2d} 3^{-mσ})` with
`E₁₀(m)^{1/2} ≤ c^{1/2} (1 - 3^{γ/2-1})⁻¹ 3^{-mγ/2} + ρ + V`. -/
theorem sqrt_blockCoarseDeviation_le_os (hd : 2 ≤ d) {c θ σ γ : ℝ} (hc : 0 < c)
    (hθ : 0 < θ) (hσ : 0 < σ) (hσd : σ < d) (hγ1 : γ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P →
    (∀ n : ℕ, OsBound P (fun a =>
      blockFrobeniusDist (a.coarseMatrix (triadicCubeDomain d n)) (effectiveBlockMatrix P) +
        blockFrobeniusDist (a.coarseStarInv (triadicCubeDomain d n))
          (Book.Ch02.blockMatInv (effectiveBlockMatrix P)) -
          c * (3 : ℝ) ^ (-((n : ℝ) * γ))) 1 (θ * (3 : ℝ) ^ (-((n : ℝ) * σ)))) →
    ∀ (m : ℕ) (ρ : ℝ), 0 < ρ → ∃ V : GeneralCoefficientField d Λ → ℝ,
      OsBound P V 1 (K * ρ ^ (1 - 2 * (d : ℝ)) * (3 : ℝ) ^ (-((m : ℝ) * σ))) ∧
      ∀ a, √(blockCoarseDeviation P m a) ≤
        √c * (1 - (3 : ℝ) ^ (γ / 2 - 1))⁻¹ * (3 : ℝ) ^ (-((m : ℝ) * (γ / 2))) + ρ + V a := by
  obtain ⟨B₀, -, hB₀⟩ := exists_blockCoarseDist_le d Λ
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd2 : (2 : ℝ) < 2 * d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd1 : (1 : ℝ) ≤ 2 * d := by linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = √B₀ + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = σ / (2 * d) := ⟨_, rfl⟩
  have hκ1 : κ < 1 := by
    rw [hκ, div_lt_one (by positivity)]
    linarith
  obtain ⟨K₃, hK₃⟩ : ∃ K₃ : ℝ, K₃ = B * (B⁻¹ * θ ^ (1 / 2 : ℝ)) ^ ((2 : ℝ) / (2 * d)) :=
    ⟨_, rfl⟩
  have hK₃0 : 0 < K₃ := by rw [hK₃]; positivity
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (1 - (3 : ℝ) ^ (κ - 1))⁻¹ := ⟨_, rfl⟩
  have hG0 : 0 < G := by
    rw [hG]
    have : (3 : ℝ) ^ (κ - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact inv_pos.mpr (by linarith)
  refine ⟨(K₃ * G) ^ (2 * (d : ℝ)), by positivity, fun P hP h24 m ρ hρ => ?_⟩
  -- the square roots of the averages over the subcubes
  have hW : ∀ n : ℕ, OsBound P (fun a => max (√(subcubeBlockDeviation P m n a) -
      √(c * (3 : ℝ) ^ (-((n : ℝ) * γ)))) 0) (2 * d) (K₃ * (3 : ℝ) ^ (-((n : ℝ) * κ))) := by
    intro n
    have hcn : 0 ≤ c * (3 : ℝ) ^ (-((n : ℝ) * γ)) := by positivity
    have h1 := (osBound_subcubeBlockDeviation_sub hP m n (h24 n)).sup_zero.rpow
      (fun a => le_max_right _ _) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num] at h1
    have hWm : Measurable fun a => max (√(subcubeBlockDeviation P m n a) -
        √(c * (3 : ℝ) ^ (-((n : ℝ) * γ)))) 0 :=
      ((measurable_subcubeBlockDeviation P m n).sqrt.sub_const _).max measurable_const
    have h2 := h1.of_le hWm fun a => by
      rw [← Real.sqrt_eq_rpow]
      exact max_sqrt_sub_sqrt_le hcn
    have hW0 : ∀ a, 0 ≤ max (√(subcubeBlockDeviation P m n a) -
        √(c * (3 : ℝ) ^ (-((n : ℝ) * γ)))) 0 := fun a => le_max_right _ _
    have hWB : ∀ a, max (√(subcubeBlockDeviation P m n a) -
        √(c * (3 : ℝ) ^ (-((n : ℝ) * γ)))) 0 ≤ B := fun a => by
      refine max_le ?_ hB0.le
      have := Real.sqrt_le_sqrt (subcubeBlockDeviation_le (hB₀ P hP) m n a)
      have := Real.sqrt_nonneg (c * (3 : ℝ) ^ (-((n : ℝ) * γ)))
      rw [hB]
      linarith
    have h3' := (h2.const_mul (inv_pos.mpr hB0)).of_mem_Icc
      (fun a => mul_nonneg (inv_nonneg.mpr hB0.le) (hW0 a))
      (fun a => by
        rw [inv_mul_le_iff₀ hB0, mul_one]
        exact hWB a) hd2
    have h4 := (h3'.const_mul hB0).of_le hWm fun a => by
      rw [← mul_assoc, mul_inv_cancel₀ hB0.ne', one_mul]
    have e : B * (B⁻¹ * (θ * (3 : ℝ) ^ (-((n : ℝ) * σ))) ^ (1 / 2 : ℝ)) ^ ((2 : ℝ) / (2 * d)) =
        K₃ * (3 : ℝ) ^ (-((n : ℝ) * κ)) := by
      rw [Real.mul_rpow hθ.le (by positivity), ← mul_assoc,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h3.le,
        ← Real.rpow_mul h3.le, ← mul_assoc, hK₃, hκ]
      congr 2
      field_simp
    rw [← e]
    exact h4
  -- the weighted sum over the scales
  have hZ := osBound_finset_sum (Finset.range (m + 1)) ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
    (X := fun n a => ((3 : ℝ) ^ (m - n))⁻¹ * max (√(subcubeBlockDeviation P m n a) -
      √(c * (3 : ℝ) ^ (-((n : ℝ) * γ)))) 0)
    (θ := fun n => ((3 : ℝ) ^ (m - n))⁻¹ * (K₃ * (3 : ℝ) ^ (-((n : ℝ) * κ)))) hd1
    (fun n _ => (hW n).const_mul (by positivity))
  have hscale : ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ *
      (K₃ * (3 : ℝ) ^ (-((n : ℝ) * κ))) ≤ K₃ * (G * (3 : ℝ) ^ (-((m : ℝ) * κ))) := by
    have e : ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ *
        (K₃ * (3 : ℝ) ^ (-((n : ℝ) * κ))) = K₃ * ∑ n ∈ Finset.range (m + 1),
          ((3 : ℝ) ^ (m - n))⁻¹ * (3 : ℝ) ^ (-((n : ℝ) * κ)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [e, hG]
    exact mul_le_mul_of_nonneg_left (sum_inv_three_pow_mul_rpow_le hκ1 m) hK₃0.le
  have hZ' := hZ.mono_scale hscale
  have hZ0 : ∀ a, 0 ≤ ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ *
      max (√(subcubeBlockDeviation P m n a) - √(c * (3 : ℝ) ^ (-((n : ℝ) * γ)))) 0 := fun a =>
    Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (le_max_right _ _)
  have h5 := hZ'.rpow hZ0 (by positivity : (0 : ℝ) < 2 * d)
  rw [div_self (by positivity : (2 : ℝ) * d ≠ 0)] at h5
  have h6 := h5.const_mul (Real.rpow_pos_of_pos hρ (1 - 2 * (d : ℝ)))
  refine ⟨fun a => ρ ^ (1 - 2 * (d : ℝ)) * (∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ *
      max (√(subcubeBlockDeviation P m n a) - √(c * (3 : ℝ) ^ (-((n : ℝ) * γ)))) 0) ^ (2 * (d : ℝ)),
    ?_, fun a => ?_⟩
  · have e : (K₃ * G) ^ (2 * (d : ℝ)) * ρ ^ (1 - 2 * (d : ℝ)) * (3 : ℝ) ^ (-((m : ℝ) * σ)) =
        ρ ^ (1 - 2 * (d : ℝ)) * (K₃ * (G * (3 : ℝ) ^ (-((m : ℝ) * κ)))) ^ (2 * (d : ℝ)) := by
      rw [← mul_assoc K₃, Real.mul_rpow (x := K₃ * G) (y := (3 : ℝ) ^ (-((m : ℝ) * κ)))
        (by positivity) (by positivity), ← Real.rpow_mul h3.le,
        hκ, show -((m : ℝ) * (σ / (2 * d))) * (2 * d) = -((m : ℝ) * σ) by field_simp]
      ring
    rw [e]
    exact h6
  · have hE : √(blockCoarseDeviation P m a) = ∑ n ∈ Finset.range (m + 1),
        ((3 : ℝ) ^ (m - n))⁻¹ * √(subcubeBlockDeviation P m n a) := by
      unfold blockCoarseDeviation
      exact Real.sqrt_sq (Finset.sum_nonneg fun n _ => mul_nonneg (by positivity)
        (Real.sqrt_nonneg _))
    have hsplit : ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ * √(subcubeBlockDeviation P m n a) ≤
        ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ * √(c * (3 : ℝ) ^ (-((n : ℝ) * γ))) +
        ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ *
          max (√(subcubeBlockDeviation P m n a) - √(c * (3 : ℝ) ^ (-((n : ℝ) * γ)))) 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have := le_max_left (√(subcubeBlockDeviation P m n a) -
        √(c * (3 : ℝ) ^ (-((n : ℝ) * γ)))) 0
      linarith
    have hD : ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ *
        √(c * (3 : ℝ) ^ (-((n : ℝ) * γ))) ≤
        √c * (1 - (3 : ℝ) ^ (γ / 2 - 1))⁻¹ * (3 : ℝ) ^ (-((m : ℝ) * (γ / 2))) := by
      have e : ∀ n : ℕ, √(c * (3 : ℝ) ^ (-((n : ℝ) * γ))) =
          √c * (3 : ℝ) ^ (-((n : ℝ) * (γ / 2))) := fun n => by
        rw [Real.sqrt_mul hc.le, Real.sqrt_eq_rpow ((3 : ℝ) ^ _), ← Real.rpow_mul h3.le]
        congr 2
        ring
      have e2 : ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ *
          √(c * (3 : ℝ) ^ (-((n : ℝ) * γ))) = √c * ∑ n ∈ Finset.range (m + 1),
            ((3 : ℝ) ^ (m - n))⁻¹ * (3 : ℝ) ^ (-((n : ℝ) * (γ / 2))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by rw [e n]; ring
      rw [e2, mul_assoc]
      exact mul_le_mul_of_nonneg_left (sum_inv_three_pow_mul_rpow_le (by linarith) m)
        (Real.sqrt_nonneg _)
    have hY := le_add_rpow_mul_rpow (hZ0 a) hρ hd1
    rw [hE]
    linarith

end QSH
