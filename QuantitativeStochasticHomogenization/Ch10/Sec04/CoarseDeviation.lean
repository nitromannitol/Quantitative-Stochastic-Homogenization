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
* `blockCoarseDeviation_le_os`, (2.69): if `blockCoarseDist (□_n) ≤ c 3^{-nγ} + O₁(θ 3^{-nσ})` for
  every `n`, with `γ ≤ 1` and `0 < σ < d`, then
  `E₁₀(m) ≤ 2c (1 - 3^{γ/2-1})⁻² 3^{-mγ} + O_{d/2}(K 3^{-2mσ/d})`, by Lemma A.4, Lemma A.3 with
  `s = 2`, `s' = d`, Lemma A.4 over the scales and the square;
* `le_add_rpow_mul_os`, (2.23) of Remark 2.6;
* `sqrt_blockCoarseDeviation_le_os`, (2.68) before the choice of `ρ`: (2.69), then (2.23) with
  `r = d/2`, then (2.65): for `0 < ρ ≤ 1`,
  `E₁₀(m)^{1/2} ≤ 2 (ρ + ρ^{1-d/2} 2c (1 - 3^{γ/2-1})⁻² 3^{-mγ})^{1/2} + O₁(K ρ^{(1-d)/2} 3^{-mσ})`.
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

/-- Lemma A.3 (i) with `s ≤ s'`: for `s = s'` it is the identity. -/
theorem OsBound.of_mem_Icc_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {s s' θ : ℝ} (h : OsBound P X s θ) (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 1) (hss : s ≤ s') :
    OsBound P X s' (θ ^ (s / s')) := by
  rcases hss.lt_or_eq with hlt | rfl
  · exact h.of_mem_Icc hX0 hX1 hlt
  · rwa [div_self h.2.1.ne', Real.rpow_one]

/-- Departure from the printed proof (erratum 2-23-E1): the middle step of (2.23), "X ≤ ρ + ρ^{1−r}X^r ≤ ρ + ρ^{1−r}ε +
O₁(ρ^{1−r}θ^r)" (p. 46), needs `X^r ≤ ε + O₁(θ^r)`, which drops the `2^{r−1}` of
`(ε + V)^r ≤ 2^{r−1}(ε^r + V^r)` (`r = 2`, `ε = 1/2`, `V ≡ 1/2`, `θ = (1/2)/√(ln 2)`: `X² − ε = 1/2` is not
`≤ O₁(θ²)`). Replacement: Young's inequality on `V` (`V ≤ ρ + ρ^{1−r}V^r`) and `ε ≤ ρ^{1−r}ε` for `ρ ≤ 1`; the
conclusion of (2.23) as printed.

**Remark 2.6, (2.23)**: if `X ≤ ε + V` with `0 ≤ V ≤ O_r(θ)`, `r ≥ 1`, then for every
`0 < ρ ≤ 1`, `X ≤ ρ + ρ^{1-r} ε + ρ^{1-r} V^r` with `ρ^{1-r} V^r ≤ O₁(ρ^{1-r} θ^r)`. -/
theorem le_add_rpow_mul_os {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X V : Ω → ℝ}
    {ε ρ r θ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hr : 1 ≤ r) (hε : 0 ≤ ε) (hV0 : ∀ ω, 0 ≤ V ω)
    (hV : OsBound P V r θ) (hX : ∀ ω, X ω ≤ ε + V ω) :
    OsBound P (fun ω => ρ ^ (1 - r) * V ω ^ r) 1 (ρ ^ (1 - r) * θ ^ r) ∧
      ∀ ω, X ω ≤ ρ + ρ ^ (1 - r) * ε + ρ ^ (1 - r) * V ω ^ r := by
  refine ⟨?_, fun ω => ?_⟩
  · have h := (hV.rpow hV0 (by linarith : (0 : ℝ) < r)).const_mul (Real.rpow_pos_of_pos hρ (1 - r))
    rwa [div_self (by linarith : r ≠ 0)] at h
  · have h1 := le_add_rpow_mul_rpow (hV0 ω) hρ hr
    have h2 : ε ≤ ρ ^ (1 - r) * ε :=
      le_mul_of_one_le_left hε (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ hρ1 (by linarith))
    linarith [hX ω]

theorem measurable_blockCoarseDeviation (P : Measure (GeneralCoefficientField d Λ)) (m : ℕ) :
    Measurable (blockCoarseDeviation P m) := by
  unfold blockCoarseDeviation
  exact (Finset.measurable_sum _ fun n _ =>
    measurable_const.mul (measurable_subcubeBlockDeviation P m n).sqrt).pow_const 2

/-- **(2.69) for blocks**: there is `K > 0` depending on `(c, θ, σ, γ, d, Λ)` such that, if
`|A(□_n) - Ā| + |A*(□_n)⁻¹ - Ā⁻¹| ≤ c 3^{-nγ} + O₁(θ 3^{-nσ})` for every `n`, with `γ ≤ 1` and
`0 < σ < d`, then for every `m ∈ ℕ` there is `0 ≤ V ≤ O_{d/2}(K 3^{-2mσ/d})` with
`E₁₀(m) ≤ 2 c (1 - 3^{γ/2-1})⁻² 3^{-mγ} + V`. The route is the book's: Lemma A.4 for the averages
over the cells and their square roots (`O₂`), Lemma A.3 with `s = 2`, `s' = d` (`O_d`), Lemma A.4
over the scales, and the square. -/
theorem blockCoarseDeviation_le_os (hd : 2 ≤ d) {c θ σ γ : ℝ} (hc : 0 < c)
    (hθ : 0 < θ) (hσ : 0 < σ) (hσd : σ < d) (hγ1 : γ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P →
    (∀ n : ℕ, OsBound P (fun a =>
      blockFrobeniusDist (a.coarseMatrix (triadicCubeDomain d n)) (effectiveBlockMatrix P) +
        blockFrobeniusDist (a.coarseStarInv (triadicCubeDomain d n))
          (Book.Ch02.blockMatInv (effectiveBlockMatrix P)) -
          c * (3 : ℝ) ^ (-((n : ℝ) * γ))) 1 (θ * (3 : ℝ) ^ (-((n : ℝ) * σ)))) →
    ∀ m : ℕ, ∃ V : GeneralCoefficientField d Λ → ℝ, (∀ a, 0 ≤ V a) ∧
      OsBound P V ((d : ℝ) / 2) (K * (3 : ℝ) ^ (-((m : ℝ) * (2 * σ / d)))) ∧
      ∀ a, blockCoarseDeviation P m a ≤
        2 * c * ((1 - (3 : ℝ) ^ (γ / 2 - 1))⁻¹) ^ 2 * (3 : ℝ) ^ (-((m : ℝ) * γ)) + V a := by
  obtain ⟨B₀, -, hB₀⟩ := exists_blockCoarseDist_le d Λ
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = √B₀ + 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = σ / d := ⟨_, rfl⟩
  have hκ1 : κ < 1 := by
    rw [hκ, div_lt_one hd0]
    exact hσd
  obtain ⟨K₃, hK₃⟩ : ∃ K₃ : ℝ, K₃ = B * (B⁻¹ * θ ^ (1 / 2 : ℝ)) ^ ((2 : ℝ) / d) :=
    ⟨_, rfl⟩
  have hK₃0 : 0 < K₃ := by rw [hK₃]; positivity
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (1 - (3 : ℝ) ^ (κ - 1))⁻¹ := ⟨_, rfl⟩
  have hG0 : 0 < G := by
    rw [hG]
    have : (3 : ℝ) ^ (κ - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    exact inv_pos.mpr (by linarith)
  refine ⟨2 * (K₃ * G) ^ (2 : ℝ), by positivity, fun P hP h24 m => ?_⟩
  -- Lemma A.4 for the cells, then Lemma A.3 with `s = 2`, `s' = d`
  have hW : ∀ n : ℕ, OsBound P (fun a => max (√(subcubeBlockDeviation P m n a) -
      √(c * (3 : ℝ) ^ (-((n : ℝ) * γ)))) 0) d (K₃ * (3 : ℝ) ^ (-((n : ℝ) * κ))) := by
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
    have h3' := (h2.const_mul (inv_pos.mpr hB0)).of_mem_Icc_of_le
      (fun a => mul_nonneg (inv_nonneg.mpr hB0.le) (hW0 a))
      (fun a => by
        rw [inv_mul_le_iff₀ hB0, mul_one]
        exact hWB a) hd2
    have h4 := (h3'.const_mul hB0).of_le hWm fun a => by
      rw [← mul_assoc, mul_inv_cancel₀ hB0.ne', one_mul]
    have e : B * (B⁻¹ * (θ * (3 : ℝ) ^ (-((n : ℝ) * σ))) ^ (1 / 2 : ℝ)) ^ ((2 : ℝ) / d) =
        K₃ * (3 : ℝ) ^ (-((n : ℝ) * κ)) := by
      rw [Real.mul_rpow hθ.le (by positivity), ← mul_assoc,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul h3.le,
        ← Real.rpow_mul h3.le, ← mul_assoc, hK₃, hκ]
      congr 2
      field_simp
    rw [← e]
    exact h4
  -- Lemma A.4 over the scales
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
  -- the square
  have h5 := (hZ'.rpow hZ0 (by norm_num : (0 : ℝ) < 2)).const_mul (by norm_num : (0 : ℝ) < 2)
  refine ⟨fun a => 2 * (∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ *
      max (√(subcubeBlockDeviation P m n a) - √(c * (3 : ℝ) ^ (-((n : ℝ) * γ)))) 0) ^ (2 : ℝ),
    fun a => by positivity, ?_, fun a => ?_⟩
  · have e : 2 * (K₃ * (G * (3 : ℝ) ^ (-((m : ℝ) * κ)))) ^ (2 : ℝ) =
        2 * (K₃ * G) ^ (2 : ℝ) * (3 : ℝ) ^ (-((m : ℝ) * (2 * σ / d))) := by
      rw [← mul_assoc K₃, Real.mul_rpow (x := K₃ * G) (y := (3 : ℝ) ^ (-((m : ℝ) * κ)))
        (by positivity) (by positivity), ← Real.rpow_mul h3.le, hκ,
        show -((m : ℝ) * (σ / d)) * 2 = -((m : ℝ) * (2 * σ / d)) by ring]
      ring
    rw [← e]
    exact h5
  · obtain ⟨Z, hZd⟩ : ∃ Z : ℝ, Z = ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ *
        max (√(subcubeBlockDeviation P m n a) - √(c * (3 : ℝ) ^ (-((n : ℝ) * γ)))) 0 :=
      ⟨_, rfl⟩
    obtain ⟨Dt, hDt⟩ : ∃ D : ℝ, D = √c * (1 - (3 : ℝ) ^ (γ / 2 - 1))⁻¹ *
        (3 : ℝ) ^ (-((m : ℝ) * (γ / 2))) := ⟨_, rfl⟩
    have hsplit : ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ *
        √(subcubeBlockDeviation P m n a) ≤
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
        √(c * (3 : ℝ) ^ (-((n : ℝ) * γ))) ≤ Dt := by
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
      rw [e2, hDt, mul_assoc]
      exact mul_le_mul_of_nonneg_left (sum_inv_three_pow_mul_rpow_le (by linarith) m)
        (Real.sqrt_nonneg _)
    have hS0 : 0 ≤ ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ *
        √(subcubeBlockDeviation P m n a) :=
      Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    rw [← hZd] at hsplit
    have hZ0' : 0 ≤ Z := by rw [hZd]; exact hZ0 a
    have e3 : ((3 : ℝ) ^ (-((m : ℝ) * (γ / 2)))) ^ 2 = (3 : ℝ) ^ (-((m : ℝ) * γ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h3.le]
      congr 1
      push_cast
      ring
    have hsq : (2 : ℝ) * c * ((1 - (3 : ℝ) ^ (γ / 2 - 1))⁻¹) ^ 2 *
        (3 : ℝ) ^ (-((m : ℝ) * γ)) = 2 * Dt ^ 2 := by
      rw [hDt, mul_pow, mul_pow, Real.sq_sqrt hc.le, e3]
      ring
    have h1 := hsplit.trans (add_le_add hD le_rfl)
    have hDt0 : 0 ≤ Dt := by
      have : (3 : ℝ) ^ (γ / 2 - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (by linarith)
      rw [hDt]
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (by linarith)))
        (Real.rpow_nonneg h3.le _)
    have key : blockCoarseDeviation P m a ≤ 2 * Dt ^ 2 + 2 * Z ^ 2 := by
      unfold blockCoarseDeviation
      nlinarith [mul_le_mul h1 h1 hS0 (by linarith), sq_nonneg (Dt - Z)]
    refine key.trans (le_of_eq ?_)
    rw [← hsq, hZd]
    simp only [Real.rpow_two]

/-- **(2.68) for blocks**, before the choice of `ρ`: there is `K > 0` depending on
`(c, θ, σ, γ, d, Λ)` such that, if `|A(□_n) - Ā| + |A*(□_n)⁻¹ - Ā⁻¹| ≤ c 3^{-nγ} +
O₁(θ 3^{-nσ})` for every `n`, with `γ ≤ 1` and `0 < σ < d`, then for every `m ∈ ℕ` and
`0 < ρ ≤ 1` there is `V ≤ O₁(K ρ^{(1-d)/2} 3^{-mσ})` with
`E₁₀(m)^{1/2} ≤ 2 (ρ + ρ^{1-d/2} 2c (1 - 3^{γ/2-1})⁻² 3^{-mγ})^{1/2} + V`. It is (2.69)
(`blockCoarseDeviation_le_os`), then (2.23) of Remark 2.6 with `r = d/2`, then (2.65). -/
theorem sqrt_blockCoarseDeviation_le_os (hd : 2 ≤ d) {c θ σ γ : ℝ} (hc : 0 < c)
    (hθ : 0 < θ) (hσ : 0 < σ) (hσd : σ < d) (hγ1 : γ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P →
    (∀ n : ℕ, OsBound P (fun a =>
      blockFrobeniusDist (a.coarseMatrix (triadicCubeDomain d n)) (effectiveBlockMatrix P) +
        blockFrobeniusDist (a.coarseStarInv (triadicCubeDomain d n))
          (Book.Ch02.blockMatInv (effectiveBlockMatrix P)) -
          c * (3 : ℝ) ^ (-((n : ℝ) * γ))) 1 (θ * (3 : ℝ) ^ (-((n : ℝ) * σ)))) →
    ∀ (m : ℕ) (ρ : ℝ), 0 < ρ → ρ ≤ 1 → ∃ V : GeneralCoefficientField d Λ → ℝ,
      OsBound P V 1 (K * ρ ^ ((1 - (d : ℝ)) / 2) * (3 : ℝ) ^ (-((m : ℝ) * σ))) ∧
      ∀ a, √(blockCoarseDeviation P m a) ≤
        2 * √(ρ + ρ ^ (1 - (d : ℝ) / 2) * (2 * c * ((1 - (3 : ℝ) ^ (γ / 2 - 1))⁻¹) ^ 2 *
          (3 : ℝ) ^ (-((m : ℝ) * γ)))) + V a := by
  obtain ⟨K, hK, h69⟩ := blockCoarseDeviation_le_os (Λ := Λ) hd hc hθ hσ hσd hγ1
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨K ^ ((d : ℝ) / 2), by positivity, fun P hP h24 m ρ hρ hρ1 => ?_⟩
  obtain ⟨V, hV0, hVos, hVle⟩ := h69 P hP h24 m
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 2 * c * ((1 - (3 : ℝ) ^ (γ / 2 - 1))⁻¹) ^ 2 *
      (3 : ℝ) ^ (-((m : ℝ) * γ)) := ⟨_, rfl⟩
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  rw [← hε] at hVle ⊢
  -- (2.23) with `r = d/2`
  obtain ⟨hWos, hWle⟩ := le_add_rpow_mul_os (X := blockCoarseDeviation P m) hρ hρ1
    (by linarith : (1 : ℝ) ≤ d / 2) hε0 hV0 hVos hVle
  -- (2.65)
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = ρ + ρ ^ (1 - (d : ℝ) / 2) * ε := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by rw [hc']; positivity
  have hρc' : ρ ≤ c' := by
    rw [hc']
    have : 0 ≤ ρ ^ (1 - (d : ℝ) / 2) * ε := by positivity
    linarith
  have hE : OsBound P (fun a => blockCoarseDeviation P m a - c') 1
      (ρ ^ (1 - (d : ℝ) / 2) * (K * (3 : ℝ) ^ (-((m : ℝ) * (2 * σ / d)))) ^ ((d : ℝ) / 2)) :=
    hWos.of_le ((measurable_blockCoarseDeviation P m).sub_const _) fun a => by
      show blockCoarseDeviation P m a - c' ≤ ρ ^ (1 - (d : ℝ) / 2) * V a ^ ((d : ℝ) / 2)
      linarith [hWle a]
  obtain ⟨hFos, hFle⟩ := sqrt_le_two_mul_sqrt_add_os hc'0 hE
  refine ⟨_, hFos.mono_scale ?_, fun a => ?_⟩
  · have hs : (√c')⁻¹ ≤ (√ρ)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hρ) (Real.sqrt_le_sqrt hρc')
    have e : (√ρ)⁻¹ * (ρ ^ (1 - (d : ℝ) / 2) *
        (K * (3 : ℝ) ^ (-((m : ℝ) * (2 * σ / d)))) ^ ((d : ℝ) / 2)) =
        K ^ ((d : ℝ) / 2) * ρ ^ ((1 - (d : ℝ)) / 2) * (3 : ℝ) ^ (-((m : ℝ) * σ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hρ.le, Real.mul_rpow hK.le (by positivity),
        ← Real.rpow_mul h3.le,
        show -((m : ℝ) * (2 * σ / d)) * (d / 2) = -((m : ℝ) * σ) by field_simp]
      have : ρ ^ (-(1 / 2 : ℝ)) * ρ ^ (1 - (d : ℝ) / 2) = ρ ^ ((1 - (d : ℝ)) / 2) := by
        rw [← Real.rpow_add hρ]
        congr 1
        ring
      rw [← this]
      ring
    rw [← e]
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  · rw [← hc']
    exact hFle a

end QSH
