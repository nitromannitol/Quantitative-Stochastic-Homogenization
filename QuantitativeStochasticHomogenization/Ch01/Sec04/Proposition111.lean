import QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17
import QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17Ext

/-!
# Proposition 1.11: the expectation of the random variable `E(m)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 1.4, (1.39), Proposition 1.11, (1.41) and (1.52).

* `coarseDeviation P m a`: the random variable
  `E(m) = (Σ_{n=0}^m 3^{n-m} (|Z_n|⁻¹ Σ_{z ∈ Z_n} |a(z + □_n) - ā|)^{1/2})²` of (1.39), with the
  Frobenius norm of matrices;
* `coarseDeviation_le`: the bound (1.52), `E(m) ≤ (3/2) Σ_{n=0}^m 3^{n-m} |Z_n|⁻¹ Σ_z |a(z + □_n) - ā|`;
* `proposition_1_11`: `E[E(m)] ≤ C Σ_{n=0}^m 3^{n-m} (3^{-dn/4} + ω(⌈n/2⌉))`, the second display
  of the proof, from stationarity and Proposition 1.7;
* `proposition_1_11_of_ne_four`: (1.41) for `d ≠ 4`,
  `E[E(m)] ≤ C 3^{-(d/4 ∧ 1)m} + C Σ_{n=0}^m 3^{n-m} ω(⌈n/2⌉)`. For `d = 4` the sum
  `Σ_{n=0}^m 3^{n-m} 3^{-n} = (m + 1) 3^{-m}` is not bounded by `C 3^{-m}`;
* `proposition_1_11_four`: (1.41) for `d = 4` with `C (m + 1) 3^{-m}` in place of `C 3^{-m}`;
* `tendsto_integral_coarseDeviation`: `E[E(m)] → 0`, following the printed proof: since `ω` is
  nonincreasing and bounded by (1.9), (1.25), the last sum of (1.41) is at most
  `C 3^{-m/2} + C ω(⌈m/4⌉)`, split at `m/2` (`sum_omega_le_split`), and `ω(n) → 0` by (1.28):
  `ω(n) ≤ d Σ_i |E μ(□_n, e_i) - μ̄(e_i)|`, the matrix `E[a(□_n)] - ā` being nonnegative
  (`omegaModulus_le_sum`, `tendsto_omegaModulus`).
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

theorem coarseMatrix_partitionCube (a : CoefficientField d Λ) (n r : ℕ) (k : Fin d → Fin (3 ^ r)) :
    coarseMatrix a (partitionCube n r k) =
      coarseMatrix (translate (latticeShift (partitionCenter n r k)) a) (triadicCube d n) := by
  ext i j
  simp only [coarseMatrix, polarizationMatrix, Matrix.of_apply, polarization,
    dirichletEnergy_partitionCube]

/-- The average `|Z_n|⁻¹ Σ_{z ∈ Z_n} |a(z + □_n) - ā|` over the subcubes `z + □_n` of `□_m`. -/
def subcubeDeviation (P : Measure (CoefficientField d Λ)) (m n : ℕ) (a : CoefficientField d Λ) :
    ℝ :=
  (1 / ((3 : ℝ) ^ (m - n)) ^ d) * ∑ k : Fin d → Fin (3 ^ (m - n)),
    frobeniusNorm (coarseMatrix a (partitionCube n (m - n) k) - homogenizedMatrix P)

/-- **The random variable `E(m)`** of (1.39). -/
def coarseDeviation (P : Measure (CoefficientField d Λ)) (m : ℕ) (a : CoefficientField d Λ) : ℝ :=
  (∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ * Real.sqrt (subcubeDeviation P m n a)) ^ 2

theorem subcubeDeviation_nonneg (P : Measure (CoefficientField d Λ)) (m n : ℕ)
    (a : CoefficientField d Λ) : 0 ≤ subcubeDeviation P m n a :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _)

theorem sum_inv_three_pow_le (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ ≤ 3 / 2 := by
  rw [← Finset.sum_range_reflect]
  have h : ∀ j ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - (m + 1 - 1 - j)))⁻¹ = (1 / 3 : ℝ) ^ j := by
    intro j hj
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show m - (m + 1 - 1 - j) = j by omega, one_div, inv_pow]
  rw [Finset.sum_congr rfl h, geom_sum_eq (by norm_num) (m + 1)]
  have hp : 0 ≤ (1 / 3 : ℝ) ^ (m + 1) := by positivity
  rw [div_le_iff_of_neg (by norm_num)]
  nlinarith

/-- **(1.52)**: `E(m) ≤ (3/2) Σ_{n=0}^m 3^{n-m} |Z_n|⁻¹ Σ_z |a(z + □_n) - ā|`. -/
theorem coarseDeviation_le (P : Measure (CoefficientField d Λ)) (m : ℕ)
    (a : CoefficientField d Λ) :
    coarseDeviation P m a ≤
      3 / 2 * ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ * subcubeDeviation P m n a := by
  unfold coarseDeviation
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (m + 1))
    (fun n => Real.sqrt (((3 : ℝ) ^ (m - n))⁻¹))
    (fun n => Real.sqrt (((3 : ℝ) ^ (m - n))⁻¹ * subcubeDeviation P m n a))
  have h1 : ∀ n, Real.sqrt (((3 : ℝ) ^ (m - n))⁻¹) *
      Real.sqrt (((3 : ℝ) ^ (m - n))⁻¹ * subcubeDeviation P m n a) =
      ((3 : ℝ) ^ (m - n))⁻¹ * Real.sqrt (subcubeDeviation P m n a) := by
    intro n
    have hw : 0 ≤ ((3 : ℝ) ^ (m - n))⁻¹ := by positivity
    rw [Real.sqrt_mul hw, ← mul_assoc, Real.mul_self_sqrt hw]
  simp_rw [h1, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((3 : ℝ) ^ (m - _))⁻¹),
    Real.sq_sqrt (mul_nonneg (by positivity : (0 : ℝ) ≤ ((3 : ℝ) ^ (m - _))⁻¹)
      (subcubeDeviation_nonneg P m _ a))] at hcs
  refine hcs.trans (mul_le_mul_of_nonneg_right (sum_inv_three_pow_le m)
    (Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (subcubeDeviation_nonneg P m n a)))

theorem measurable_subcubeDeviation (hΛ : 0 ≤ Λ) (P : Measure (CoefficientField d Λ)) (m n : ℕ) :
    Measurable (subcubeDeviation P m n) :=
  measurable_const.mul (Finset.measurable_sum _ fun k _ =>
    measurable_frobeniusNorm_coarseMatrix_sub hΛ (volume_partitionCube_ne_top n (m - n) k) _)

theorem integral_subcubeDeviation {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    (hΛ : 0 ≤ Λ) (m n : ℕ) (hint : Integrable (fun a => frobeniusNorm (coarseMatrix a
      (triadicCube d n) - homogenizedMatrix P)) P) :
    Integrable (subcubeDeviation P m n) P ∧
    ∫ a, subcubeDeviation P m n a ∂P =
      ∫ a, frobeniusNorm (coarseMatrix a (triadicCube d n) - homogenizedMatrix P) ∂P := by
  have := hP.1
  have hmeas := measurable_frobeniusNorm_coarseMatrix_sub hΛ (volume_triadicCube_ne_top d n)
    (homogenizedMatrix P)
  have hk : ∀ k : Fin d → Fin (3 ^ (m - n)), Integrable (fun a =>
      frobeniusNorm (coarseMatrix a (partitionCube n (m - n) k) - homogenizedMatrix P)) P := by
    intro k
    have h : Integrable (fun a => frobeniusNorm (coarseMatrix (translate (latticeShift
        (partitionCenter n (m - n) k)) a) (triadicCube d n) - homogenizedMatrix P)) P := by
      have hmap : Measure.map (translate (latticeShift (partitionCenter n (m - n) k))) P = P :=
        hP.2.1 _
      have h' : Integrable (fun a => frobeniusNorm (coarseMatrix a (triadicCube d n) -
          homogenizedMatrix P)) (Measure.map (translate (latticeShift
            (partitionCenter n (m - n) k))) P) := by rw [hmap]; exact hint
      exact h'.comp_measurable (measurable_translateCoefficient _)
    exact h.congr (Eventually.of_forall fun a => by simp only [coarseMatrix_partitionCube])
  have hsum : Integrable (fun a => ∑ k : Fin d → Fin (3 ^ (m - n)),
      frobeniusNorm (coarseMatrix a (partitionCube n (m - n) k) - homogenizedMatrix P)) P :=
    integrable_finsetSum _ fun k _ => hk k
  refine ⟨hsum.const_mul _, ?_⟩
  unfold subcubeDeviation
  rw [integral_const_mul, integral_finsetSum _ fun k _ => hk k]
  have hE : ∀ k : Fin d → Fin (3 ^ (m - n)), ∫ a, frobeniusNorm (coarseMatrix a
      (partitionCube n (m - n) k) - homogenizedMatrix P) ∂P =
      ∫ a, frobeniusNorm (coarseMatrix a (triadicCube d n) - homogenizedMatrix P) ∂P := by
    intro k
    simp_rw [coarseMatrix_partitionCube]
    exact integral_comp_translate hP _ hmeas
  rw [Finset.sum_congr rfl fun k _ => hE k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (Fin d → Fin (3 ^ (m - n))) : ℝ) = ((3 : ℝ) ^ (m - n)) ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rfl
  rw [hc]
  field_simp

/-- **The bound of the proof of Proposition 1.11**: there is `C(d, Λ)` such that for every law satisfying (0.10)–(0.11) and
every `m`, `E[E(m)] ≤ C Σ_{n=0}^m 3^{n-m} (3^{-dn/4} + ω(⌈n/2⌉))`. -/
theorem proposition_1_11 [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ m : ℕ,
      Integrable (coarseDeviation P m) P ∧
      ∫ a, coarseDeviation P m a ∂P ≤ C * ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ *
        ((3 : ℝ) ^ (-((d : ℝ) * n) / 4) + omegaModulus P ((n + 1) / 2)) := by
  obtain ⟨C, hC, h17⟩ := proposition_1_7 (d := d) (Λ := Λ)
  refine ⟨3 / 2 * C, by positivity, fun P hP m => ?_⟩
  have := hP.1
  have hΛ : 0 ≤ Λ := by
    rcases isEmpty_or_nonempty (CoefficientField d Λ) with h | h
    · have h0 : P = 0 := Measure.eq_zero_of_isEmpty P
      have h1 := measure_univ (μ := P)
      rw [h0, Measure.coe_zero, Pi.zero_apply] at h1
      exact absurd h1 zero_ne_one
    · obtain ⟨a⟩ := h
      exact zero_le_one.trans (one_le_of_coefficientField a)
  have hX : ∀ n, Integrable (subcubeDeviation P m n) P ∧
      ∫ a, subcubeDeviation P m n a ∂P ≤
        C * (3 : ℝ) ^ (-((d : ℝ) * n) / 4) + C * omegaModulus P ((n + 1) / 2) := by
    intro n
    obtain ⟨hi, hb⟩ := h17 P hP n
    obtain ⟨hi', he⟩ := integral_subcubeDeviation hP hΛ m n hi
    exact ⟨hi', he ▸ hb⟩
  have hdom : Integrable (fun a => 3 / 2 * ∑ n ∈ Finset.range (m + 1),
      ((3 : ℝ) ^ (m - n))⁻¹ * subcubeDeviation P m n a) P :=
    (integrable_finsetSum _ fun n _ => (hX n).1.const_mul _).const_mul _
  have hmeas : Measurable (coarseDeviation P m) := by
    unfold coarseDeviation
    exact (Finset.measurable_sum _ fun n _ => measurable_const.mul
      (measurable_subcubeDeviation hΛ P m n).sqrt).pow_const 2
  have hint : Integrable (coarseDeviation P m) P :=
    hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact coarseDeviation_le P m a)
  refine ⟨hint, ?_⟩
  calc ∫ a, coarseDeviation P m a ∂P
      ≤ ∫ a, 3 / 2 * ∑ n ∈ Finset.range (m + 1),
          ((3 : ℝ) ^ (m - n))⁻¹ * subcubeDeviation P m n a ∂P :=
        integral_mono hint hdom fun a => coarseDeviation_le P m a
    _ = 3 / 2 * ∑ n ∈ Finset.range (m + 1),
          ((3 : ℝ) ^ (m - n))⁻¹ * ∫ a, subcubeDeviation P m n a ∂P := by
        rw [integral_const_mul, integral_finsetSum _ fun n _ => (hX n).1.const_mul _]
        simp_rw [integral_const_mul]
    _ ≤ 3 / 2 * ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ *
          (C * (3 : ℝ) ^ (-((d : ℝ) * n) / 4) + C * omegaModulus P ((n + 1) / 2)) := by
        gcongr with n hn
        exact (hX n).2
    _ = 3 / 2 * C * ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ *
          ((3 : ℝ) ^ (-((d : ℝ) * n) / 4) + omegaModulus P ((n + 1) / 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring

/-! ## The geometric sum and the limit -/

theorem inv_three_pow_mul_rpow_eq (m n : ℕ) (hn : n ≤ m) :
    ((3 : ℝ) ^ (m - n))⁻¹ * (3 : ℝ) ^ (-((d : ℝ) * n) / 4) =
      (3 : ℝ) ^ (-(m : ℝ)) * ((3 : ℝ) ^ (1 - (d : ℝ) / 4)) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul_natCast (by norm_num),
    ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 1
  push_cast [hn]
  ring

/-- `Σ_{n=0}^m 3^{n-m} 3^{-dn/4} ≤ C 3^{-(d/4 ∧ 1) m}` for `d ≠ 4`. -/
theorem sum_geometric_le_of_ne_four (hd : d ≠ 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, ∑ n ∈ Finset.range (m + 1),
      ((3 : ℝ) ^ (m - n))⁻¹ * (3 : ℝ) ^ (-((d : ℝ) * n) / 4) ≤
        K * (3 : ℝ) ^ (-(min ((d : ℝ) / 4) 1) * m) := by
  set x : ℝ := (3 : ℝ) ^ (1 - (d : ℝ) / 4)
  have hx0 : 0 < x := by positivity
  have hrw : ∀ m : ℕ, ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ *
      (3 : ℝ) ^ (-((d : ℝ) * n) / 4) = (3 : ℝ) ^ (-(m : ℝ)) * ∑ n ∈ Finset.range (m + 1), x ^ n := by
    intro m
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n hn =>
      inv_three_pow_mul_rpow_eq m n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · -- `d < 4`: `x > 1`
    have hd4 : (d : ℝ) < 4 := by exact_mod_cast hlt
    have hx1 : 1 < x := Real.one_lt_rpow (by norm_num) (by linarith)
    refine ⟨x / (x - 1), div_nonneg hx0.le (by linarith), fun m => ?_⟩
    rw [hrw m, geom_sum_eq hx1.ne' (m + 1), min_eq_left (by linarith)]
    have hxm : x ^ m = (3 : ℝ) ^ ((1 - (d : ℝ) / 4) * m) := by
      rw [Real.rpow_mul_natCast (by norm_num)]
    have hkey : (3 : ℝ) ^ (-(m : ℝ)) * x ^ m = (3 : ℝ) ^ (-((d : ℝ) / 4) * m) := by
      rw [hxm, ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    have hp : 0 < (3 : ℝ) ^ (-(m : ℝ)) := by positivity
    calc (3 : ℝ) ^ (-(m : ℝ)) * ((x ^ (m + 1) - 1) / (x - 1))
        ≤ (3 : ℝ) ^ (-(m : ℝ)) * (x ^ (m + 1) / (x - 1)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by linarith)) hp.le
      _ = x / (x - 1) * ((3 : ℝ) ^ (-(m : ℝ)) * x ^ m) := by rw [pow_succ]; ring
      _ = _ := by rw [hkey]
  · -- `d > 4`: `x < 1`
    have hd4 : (4 : ℝ) < d := by exact_mod_cast hgt
    have hx1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    refine ⟨1 / (1 - x), div_nonneg zero_le_one (by linarith), fun m => ?_⟩
    rw [hrw m, geom_sum_eq hx1.ne (m + 1), min_eq_right (by linarith)]
    have hp : 0 < (3 : ℝ) ^ (-(m : ℝ)) := by positivity
    have hxp : 0 ≤ x ^ (m + 1) := by positivity
    have hle : (x ^ (m + 1) - 1) / (x - 1) ≤ 1 / (1 - x) := by
      rw [show (x ^ (m + 1) - 1) / (x - 1) = (1 - x ^ (m + 1)) / (1 - x) by
        rw [← neg_sub (x ^ (m + 1)), ← neg_sub x, neg_div_neg_eq]]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    calc (3 : ℝ) ^ (-(m : ℝ)) * ((x ^ (m + 1) - 1) / (x - 1)) ≤ (3 : ℝ) ^ (-(m : ℝ)) * (1 / (1 - x)) :=
          mul_le_mul_of_nonneg_left hle hp.le
      _ = 1 / (1 - x) * (3 : ℝ) ^ (-1 * (m : ℝ)) := by rw [neg_one_mul]; ring

/-- **Proposition 1.11**, (1.41), for `d ≠ 4`: `E[E(m)] ≤ C 3^{-(d/4 ∧ 1)m} +
C Σ_{n=0}^m 3^{n-m} ω(⌈n/2⌉)`. -/
theorem proposition_1_11_of_ne_four [NeZero d] (hd : d ≠ 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ m : ℕ,
      Integrable (coarseDeviation P m) P ∧
      ∫ a, coarseDeviation P m a ∂P ≤ C * (3 : ℝ) ^ (-(min ((d : ℝ) / 4) 1) * m) +
        C * ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ * omegaModulus P ((n + 1) / 2) := by
  obtain ⟨C, hC, h111⟩ := proposition_1_11 (d := d) (Λ := Λ)
  obtain ⟨K, hK, hgeom⟩ := sum_geometric_le_of_ne_four (d := d) hd
  refine ⟨C * (K + 1), by positivity, fun P hP m => ?_⟩
  obtain ⟨hint, hb⟩ := h111 P hP m
  refine ⟨hint, hb.trans ?_⟩
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 := hgeom m
  have h3 : 0 ≤ (3 : ℝ) ^ (-(min ((d : ℝ) / 4) 1) * m) := by positivity
  have hS : 0 ≤ ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ * omegaModulus P ((n + 1) / 2) :=
    Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (omegaModulus_nonneg hP
      (by
        rcases isEmpty_or_nonempty (CoefficientField d Λ) with h | h
        · have := hP.1
          have h0 : P = 0 := Measure.eq_zero_of_isEmpty P
          have h1 := measure_univ (μ := P)
          rw [h0, Measure.coe_zero, Pi.zero_apply] at h1
          exact absurd h1 zero_ne_one
        · obtain ⟨a⟩ := h
          exact zero_le_one.trans (one_le_of_coefficientField a)) _)
  have e1 := mul_le_mul_of_nonneg_left h1 hC
  nlinarith [mul_nonneg hC h3, mul_nonneg (mul_nonneg hC hK) h3, mul_nonneg hC hS,
    mul_nonneg (mul_nonneg hC hK) hS]

/-- **Proposition 1.11 for `d = 4`.** In dimension four the geometric sum of the proof is
`Σ_{n ≤ m} 3^{n-m} 3^{-n} = (m + 1) 3^{-m}`, so (1.41) holds with `C (m + 1) 3^{-m}` in place of
`C 3^{-m}`. -/
theorem proposition_1_11_four [NeZero d] (hd : d = 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ m : ℕ,
      Integrable (coarseDeviation P m) P ∧
      ∫ a, coarseDeviation P m a ∂P ≤ C * ((m : ℝ) + 1) * (3 : ℝ) ^ (-(m : ℝ)) +
        C * ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ * omegaModulus P ((n + 1) / 2) := by
  obtain ⟨C, hC, h111⟩ := proposition_1_11 (d := d) (Λ := Λ)
  refine ⟨C, hC, fun P hP m => ?_⟩
  obtain ⟨hint, hb⟩ := h111 P hP m
  refine ⟨hint, hb.trans_eq ?_⟩
  have hd' : (d : ℝ) = 4 := by exact_mod_cast hd
  have hsum : ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ * (3 : ℝ) ^ (-((d : ℝ) * n) / 4) =
      ((m : ℝ) + 1) * (3 : ℝ) ^ (-(m : ℝ)) := by
    rw [Finset.sum_congr rfl (g := fun _ => (3 : ℝ) ^ (-(m : ℝ))) fun n hn => by
      rw [inv_three_pow_mul_rpow_eq m n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)), hd']
      norm_num]
    simp
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsum]
  ring

/-- `e_i · M e_j = M_ij`. -/
private theorem dotProduct_unitVector_mulVec (M : Mat d) (i j : Fin d) :
    unitVector i ⬝ᵥ M.mulVec (unitVector j) = M i j := by
  simp [unitVector, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- For a matrix with `p·Mp ≥ 0` for every `p`: `|M_ij + M_ji| ≤ M_ii + M_jj`. -/
private theorem abs_add_transpose_le {M : Mat d} (hM : ∀ p : Vec d, 0 ≤ p ⬝ᵥ M.mulVec p)
    (i j : Fin d) : |M i j + M j i| ≤ M i i + M j j := by
  have hq : ∀ c : ℝ,
      (unitVector i + c • unitVector j) ⬝ᵥ M.mulVec (unitVector i + c • unitVector j) =
      M i i + c * (M i j + M j i) + c * c * M j j := by
    intro c
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_unitVector_mulVec]
    ring
  have h1 := hM (unitVector i + (1 : ℝ) • unitVector j)
  have h2 := hM (unitVector i + (-1 : ℝ) • unitVector j)
  rw [hq] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- For a matrix with `p·Mp ≥ 0` for every `p` and `|p_i| ≤ 1`: `p·Mp ≤ d Σ_i M_ii`. -/
private theorem dotProduct_mulVec_le_trace {M : Mat d} (hM : ∀ p : Vec d, 0 ≤ p ⬝ᵥ M.mulVec p)
    {p : Vec d} (hp : ∀ i, |p i| ≤ 1) : p ⬝ᵥ M.mulVec p ≤ d * ∑ i, M i i := by
  have h1 : p ⬝ᵥ M.mulVec p = ∑ i, ∑ j, p i * p j * M i j := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, p i * p j * M i j = ∑ i, ∑ j, p i * p j * M j i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h3 : ∑ i, ∑ j, p i * p j * ((M i j + M j i) / 2) =
      ((∑ i, ∑ j, p i * p j * M i j) + ∑ i, ∑ j, p i * p j * M j i) / 2 := by
    rw [add_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h4 : ∑ i, ∑ j, p i * p j * ((M i j + M j i) / 2) ≤ ∑ i, ∑ j, (M i i + M j j) / 2 := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hij := abs_add_transpose_le hM i j
    have hpp : |p i * p j| ≤ 1 := by
      rw [abs_mul]
      nlinarith [hp i, hp j, abs_nonneg (p i), abs_nonneg (p j)]
    calc p i * p j * ((M i j + M j i) / 2) ≤ |p i * p j * ((M i j + M j i) / 2)| := le_abs_self _
      _ = |p i * p j| * (|M i j + M j i| / 2) := by rw [abs_mul, abs_div, abs_two]
      _ ≤ 1 * ((M i i + M j j) / 2) :=
          mul_le_mul hpp (div_le_div_of_nonneg_right hij zero_le_two) (by positivity) zero_le_one
      _ = (M i i + M j j) / 2 := one_mul _
  have h5 : ∑ i : Fin d, ∑ j : Fin d, (M i i + M j j) / 2 = d * ∑ i, M i i := by
    simp only [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  linarith

/-- **(1.28)**: `p ↦ E μ(□_n, p) - μ̄(p)` is a quadratic form whose matrix `E[a(□_n)] - ā` is
nonnegative, so `ω(n) ≤ C Σ_i |E μ(□_n, e_i) - μ̄(e_i)|`, here with `C = d`. -/
theorem omegaModulus_le_sum {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    (hΛ : 0 ≤ Λ) (n : ℕ) : omegaModulus P n ≤
      d * ∑ i, |expectedDirichletEnergy P n (unitVector i) -
        limitDirichletEnergy P (unitVector i)| := by
  set M : Mat d := polarizationMatrix (expectedDirichletEnergy P n) - homogenizedMatrix P
  have hq : ∀ e : Vec d, expectedDirichletEnergy P n e - limitDirichletEnergy P e =
      (1 / 2 : ℝ) * (e ⬝ᵥ M.mulVec e) := by
    intro e
    have hE : expectedDirichletEnergy P n e =
        (1 / 2 : ℝ) * dot e ((polarizationMatrix (expectedDirichletEnergy P n)).mulVec e) :=
      eq_half_dot_polarizationMatrix (expectedDirichletEnergy_parallelogram hP hΛ n)
        (by positivity : (0 : ℝ) ≤ 1 / 2 * Λ) (fun x => by
          rw [abs_of_nonneg (expectedDirichletEnergy_nonneg P n x)]
          exact expectedDirichletEnergy_le hP hΛ n x) e
    rw [hE, limitDirichletEnergy_eq_homogenizedMatrix hP hΛ, ← mul_sub]
    simp only [M, dot_eq_dotProduct, Matrix.sub_mulVec, dotProduct_sub]
  -- the matrix `E[a(□_n)] - ā` is nonnegative
  have hM : ∀ p : Vec d, 0 ≤ p ⬝ᵥ M.mulVec p := by
    intro p
    have h := sub_nonneg.mpr (limitDirichletEnergy_le_expected P n p)
    rw [hq] at h
    linarith
  have hdiag : ∀ i, M i i = 2 * |expectedDirichletEnergy P n (unitVector i) -
      limitDirichletEnergy P (unitVector i)| := by
    intro i
    rw [abs_of_nonneg (sub_nonneg.mpr (limitDirichletEnergy_le_expected P n _)), hq,
      dotProduct_unitVector_mulVec]
    ring
  refine ciSup_le fun p => ?_
  have hp : ∀ i, |(p : Vec d) i| ≤ 1 := fun i =>
    (abs_coord_le_euclideanNorm (p : Vec d) i).trans (le_of_lt p.2)
  rw [hq]
  have h := dotProduct_mulVec_le_trace hM hp
  simp only [hdiag, ← Finset.mul_sum] at h
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith

/-- **The limit in (1.28)**: `ω(n) → 0`. -/
theorem tendsto_omegaModulus {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    (hΛ : 0 ≤ Λ) : Tendsto (omegaModulus P) atTop (𝓝 0) := by
  have hb : Tendsto (fun n => (d : ℝ) * ∑ i, |expectedDirichletEnergy P n (unitVector i) -
      limitDirichletEnergy P (unitVector i)|) atTop (𝓝 0) := by
    have := (tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun i _ =>
      ((tendsto_expectedDirichletEnergy hP hΛ (unitVector i)).sub_const
        (limitDirichletEnergy P (unitVector i))).abs).const_mul (d : ℝ)
    simpa using this
  exact squeeze_zero (fun n => omegaModulus_nonneg hP hΛ n) (omegaModulus_le_sum hP hΛ) hb

/-- `Σ_{n < k} 3^{n-m} ≤ ½ 3^{k-m}` for `k ≤ m`. -/
private theorem sum_range_inv_three_pow_le {m : ℕ} :
    ∀ k ≤ m, ∑ n ∈ Finset.range k, ((3 : ℝ) ^ (m - n))⁻¹ ≤ ((3 : ℝ) ^ (m - k))⁻¹ / 2 := by
  intro k
  induction k with
  | zero => intro _; simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ k ih =>
    intro hk
    rw [Finset.sum_range_succ]
    have h := ih (by omega)
    have e : (3 : ℝ) ^ (m - k) = 3 * 3 ^ (m - (k + 1)) := by
      rw [← pow_succ', show m - (k + 1) + 1 = m - k by omega]
    rw [e] at h ⊢
    have hp : 0 < (3 : ℝ) ^ (m - (k + 1)) := by positivity
    rw [mul_inv] at h ⊢
    linarith [inv_pos.mpr hp]

/-- **The last step of the proof of Proposition 1.11**: since `ω` is nonincreasing and bounded
by `W`, splitting the sum at `n = m/2`,
`Σ_{n=0}^m 3^{n-m} ω(⌈n/2⌉) ≤ W 3^{-(m - m/2)} + (3/2) ω(⌈m/4⌉)`. -/
theorem sum_omega_le_split {w : ℕ → ℝ} (hw : Antitone w) (hw0 : ∀ n, 0 ≤ w n) {W : ℝ}
    (hW : ∀ n, w n ≤ W) (m : ℕ) :
    ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ * w ((n + 1) / 2) ≤
      W * ((3 : ℝ) ^ (m - m / 2))⁻¹ + 3 / 2 * w ((m / 2 + 1) / 2) := by
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : m / 2 ≤ m + 1)]
  have hW0 : 0 ≤ W := (hw0 0).trans (hW 0)
  have h1 : ∑ n ∈ Finset.range (m / 2), ((3 : ℝ) ^ (m - n))⁻¹ * w ((n + 1) / 2) ≤
      W * ((3 : ℝ) ^ (m - m / 2))⁻¹ := by
    calc ∑ n ∈ Finset.range (m / 2), ((3 : ℝ) ^ (m - n))⁻¹ * w ((n + 1) / 2)
        ≤ ∑ n ∈ Finset.range (m / 2), ((3 : ℝ) ^ (m - n))⁻¹ * W :=
          Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hW _) (by positivity)
      _ = W * ∑ n ∈ Finset.range (m / 2), ((3 : ℝ) ^ (m - n))⁻¹ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => mul_comm _ _
      _ ≤ W * (((3 : ℝ) ^ (m - m / 2))⁻¹ / 2) :=
          mul_le_mul_of_nonneg_left (sum_range_inv_three_pow_le _ (Nat.div_le_self m 2)) hW0
      _ ≤ W * ((3 : ℝ) ^ (m - m / 2))⁻¹ := by
          have : 0 ≤ ((3 : ℝ) ^ (m - m / 2))⁻¹ := by positivity
          nlinarith
  have h2 : ∑ n ∈ Finset.Ico (m / 2) (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ * w ((n + 1) / 2) ≤
      3 / 2 * w ((m / 2 + 1) / 2) := by
    calc ∑ n ∈ Finset.Ico (m / 2) (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ * w ((n + 1) / 2)
        ≤ ∑ n ∈ Finset.Ico (m / 2) (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ * w ((m / 2 + 1) / 2) :=
          Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left
            (hw (Nat.div_le_div_right (by have := (Finset.mem_Ico.1 hn).1; omega)))
            (by positivity)
      _ = (∑ n ∈ Finset.Ico (m / 2) (m + 1), ((3 : ℝ) ^ (m - n))⁻¹) * w ((m / 2 + 1) / 2) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 3 / 2 * w ((m / 2 + 1) / 2) := by
          refine mul_le_mul_of_nonneg_right (le_trans ?_ (sum_inv_three_pow_le m)) (hw0 _)
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn => Finset.mem_range.2 (Finset.mem_Ico.1 hn).2) fun _ _ _ => by positivity
  linarith

/-- **Proposition 1.11, the limit**: `E[E(m)] → 0`. By (1.41), the last sum estimated crudely
by splitting it at `m/2` (`ω` is nonincreasing and bounded by (1.9), (1.25)), and (1.28). -/
theorem tendsto_integral_coarseDeviation [NeZero d] {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) : Tendsto (fun m => ∫ a, coarseDeviation P m a ∂P) atTop (𝓝 0) := by
  have := hP.1
  have hΛ : 0 ≤ Λ := by
    rcases isEmpty_or_nonempty (CoefficientField d Λ) with h | h
    · have h0 : P = 0 := Measure.eq_zero_of_isEmpty P
      have h1 := measure_univ (μ := P)
      rw [h0, Measure.coe_zero, Pi.zero_apply] at h1
      exact absurd h1 zero_ne_one
    · obtain ⟨a⟩ := h
      exact zero_le_one.trans (one_le_of_coefficientField a)
  -- `ω` is nonincreasing and bounded by `Λ/2` ((1.9), (1.25))
  have hωW : ∀ n, omegaModulus P n ≤ (1 / 2 : ℝ) * Λ := fun n =>
    ciSup_le fun p => by
      have := expectedDirichletEnergy_le hP hΛ n p
      have := limitDirichletEnergy_nonneg P p
      have := euclideanSq_le_one_of_mem_originBall p.2
      nlinarith
  have hsplit := sum_omega_le_split (antitone_omegaModulus hP hΛ) (omegaModulus_nonneg hP hΛ) hωW
  -- the split bound tends to zero, by (1.28)
  have hmm : Tendsto (fun m : ℕ => m - m / 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨2 * b, fun m hm => by omega⟩
  have hm4 : Tendsto (fun m : ℕ => (m / 2 + 1) / 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨4 * b, fun m hm => by omega⟩
  have hgeo : Tendsto (fun k : ℕ => ((3 : ℝ) ^ k)⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3⁻¹) (by norm_num)
  have hT : Tendsto (fun m : ℕ => (1 / 2 : ℝ) * Λ * ((3 : ℝ) ^ (m - m / 2))⁻¹ +
      3 / 2 * omegaModulus P ((m / 2 + 1) / 2)) atTop (𝓝 0) := by
    have := ((hgeo.comp hmm).const_mul ((1 / 2 : ℝ) * Λ)).add
      (((tendsto_omegaModulus hP hΛ).comp hm4).const_mul (3 / 2 : ℝ))
    simpa using this
  have hS0 : ∀ m, 0 ≤ ∑ n ∈ Finset.range (m + 1), ((3 : ℝ) ^ (m - n))⁻¹ *
      omegaModulus P ((n + 1) / 2) := fun m =>
    Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (omegaModulus_nonneg hP hΛ _)
  -- (1.41)
  by_cases hd4 : d = 4
  · obtain ⟨C, hC, h141⟩ := proposition_1_11_four (Λ := Λ) hd4
    have hlin : Tendsto (fun m : ℕ => ((m : ℝ) + 1) * (3 : ℝ) ^ (-(m : ℝ))) atTop (𝓝 0) := by
      have e : (fun m : ℕ => ((m : ℝ) + 1) * (3 : ℝ) ^ (-(m : ℝ))) =
          fun m : ℕ => (m : ℝ) * (3⁻¹ : ℝ) ^ m + (3⁻¹ : ℝ) ^ m := funext fun m => by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
        ring
      rw [e]
      simpa using (tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0 : ℝ) ≤ 3⁻¹)
        (by norm_num)).add (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 3⁻¹) (by norm_num))
    have hlim : Tendsto (fun m : ℕ => C * ((m : ℝ) + 1) * (3 : ℝ) ^ (-(m : ℝ)) +
        C * ((1 / 2 : ℝ) * Λ * ((3 : ℝ) ^ (m - m / 2))⁻¹ +
          3 / 2 * omegaModulus P ((m / 2 + 1) / 2))) atTop (𝓝 0) := by
      have := (hlin.const_mul C).add (hT.const_mul C)
      simpa [mul_assoc] using this
    refine squeeze_zero (fun m => integral_nonneg fun a => sq_nonneg _) (fun m => ?_) hlim
    have h := (h141 P hP m).2
    have := mul_le_mul_of_nonneg_left (hsplit m) hC
    linarith
  · obtain ⟨C, hC, h141⟩ := proposition_1_11_of_ne_four (Λ := Λ) hd4
    have hpow : Tendsto (fun m : ℕ => (3 : ℝ) ^ (-(min ((d : ℝ) / 4) 1) * m)) atTop (𝓝 0) := by
      have hc : 0 < min ((d : ℝ) / 4) 1 := lt_min (by
        have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
        positivity) one_pos
      have e : (fun m : ℕ => (3 : ℝ) ^ (-(min ((d : ℝ) / 4) 1) * m)) =
          fun m : ℕ => ((3 : ℝ) ^ (-(min ((d : ℝ) / 4) 1))) ^ m := funext fun m => by
        rw [Real.rpow_mul_natCast (by norm_num)]
      rw [e]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    have hlim : Tendsto (fun m : ℕ => C * (3 : ℝ) ^ (-(min ((d : ℝ) / 4) 1) * m) +
        C * ((1 / 2 : ℝ) * Λ * ((3 : ℝ) ^ (m - m / 2))⁻¹ +
          3 / 2 * omegaModulus P ((m / 2 + 1) / 2))) atTop (𝓝 0) := by
      have := (hpow.const_mul C).add (hT.const_mul C)
      simpa using this
    refine squeeze_zero (fun m => integral_nonneg fun a => sq_nonneg _) (fun m => ?_) hlim
    have h := (h141 P hP m).2
    have := mul_le_mul_of_nonneg_left (hsplit m) hC
    linarith

end QSH
