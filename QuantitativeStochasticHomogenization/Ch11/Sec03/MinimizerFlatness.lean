import QuantitativeStochasticHomogenization.Ch11.Sec03.MinimizerPoincare
import QuantitativeStochasticHomogenization.Ch11.Sec03.MinimizerMeasurability
import QuantitativeStochasticHomogenization.Ch11.Sec03.MuExpectation

/-!
# The expectation of the mean square of the minimizer, (11.50) with exponent `1`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.3, Lemma 11.6, (11.50).

* `integral_sum_mu_partitionCube_sub`: the expected subadditivity defect of `μ` over the
  subcubes `z + □ₖ` of `□_{k+r}` is `Σ_{j=k}^{k+r-1} τⱼ(p)`.
* `exists_integral_setAverage_sq_sub_dot_le_of_isMinimizer`: for every choice of minimizers
  `v(·, □ₙ₊₁, p)` of `μ(□ₙ₊₁, p)`,
  `E ⨍_{□ₙ₊₁} |v - p·x|² ≤ C 3^{2n} ((K + |p|)² 3^{-n} + Σ_{m=0}^n 3^{-(n-m)} τₘ(p))`.
  This is (11.50) with the exponent `κ = 1`: the deterministic estimate
  `exists_setAverage_sq_sub_dot_le_of_isMinimizer` bounds the mean square by the energy of the
  minimizer, which is `O((K + |p|)²)` by the quadratic response, and by the subadditivity defects
  at all scales; their expectations are the sums of the `τⱼ(p)` by stationarity, and the sum
  over the scales is rearranged using `τⱼ(p) ≥ 0`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

/-- **Expected subadditivity defect** of `μ` over the subcubes `z + □ₖ` of `□_{k+r}`. -/
theorem integral_sum_mu_partitionCube_sub {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (k r : ℕ) (p : Vec d) :
    Integrable (fun L : Lagrangian d Λ K => (((3 : ℝ) ^ r) ^ d)⁻¹ *
      ∑ z : Fin d → Fin (3 ^ r), L.mu (partitionCube k r z) p -
        L.mu (triadicCube d (k + r)) p) P ∧
    ∫ L, ((((3 : ℝ) ^ r) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ r), L.mu (partitionCube k r z) p -
        L.mu (triadicCube d (k + r)) p) ∂P =
      ∑ j ∈ Finset.Ico k (k + r), tau P j p := by
  have := hP.1
  have hJ := fun z : Fin d → Fin (3 ^ r) => integrable_mu_partitionCube (P := P) hP k z p
  have hsum : Integrable (fun L : Lagrangian d Λ K => (((3 : ℝ) ^ r) ^ d)⁻¹ *
      ∑ z : Fin d → Fin (3 ^ r), L.mu (partitionCube k r z) p) P :=
    (integrable_finsetSum _ fun z _ => hJ z).const_mul _
  have hJn := integrable_mu_triadicCube hP (k + r) p
  refine ⟨hsum.sub hJn, ?_⟩
  rw [integral_sub hsum hJn, integral_const_mul, integral_finsetSum _ fun z _ => hJ z]
  simp only [integral_mu_partitionCube hP k _ p, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  have h3 : (((3 : ℝ) ^ r) ^ d)⁻¹ * (((3 ^ r : ℕ) ^ d : ℕ) * ∫ L, L.mu (triadicCube d k) p ∂P)
      = ∫ L, L.mu (triadicCube d k) p ∂P := by
    rw [← mul_assoc]
    push_cast
    rw [inv_mul_cancel₀ (by positivity), one_mul]
  rw [h3]
  have hT : ∀ (a : ℕ → ℝ) (r : ℕ), ∑ j ∈ Finset.Ico k (k + r), (a j - a (j + 1)) =
      a k - a (k + r) := fun a r => by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
      ring
  exact (hT (fun j => ∫ L, L.mu (triadicCube d j) p ∂P) r).symm

/-- The energy bound for the minimizer: `⨍_{□ₘ} |g - p|² ≤ (|Λ| + 1) (K + |p|)²`. -/
private theorem setAverage_euclideanSq_sub_le {L : Lagrangian d Λ K} {m : ℕ} {p : Vec d}
    {v : Vec d → ℝ} {g : Vec d → Vec d} (hK : 0 ≤ K)
    (hv : L.IsMinimizer (triadicCube d m) p v g) :
    ⨍ x in triadicCube d m, euclideanSq (g x - p) ≤ (|Λ| + 1) * (K + euclideanNorm p) ^ 2 := by
  have hUb := isBounded_triadicCube (d := d) m
  have hU0 := volume_triadicCube_ne_zero d m
  have hUt : volume (triadicCube d m) ≠ ⊤ := hUb.measure_lt_top.ne
  have hw : H01 (triadicCube d m) (fun x => dot p x - dot p x) (fun _ => p - p) :=
    (H01_zero (triadicCube d m)).congr (fun x => (sub_self _).symm) (fun x => (sub_self _).symm)
  have hq := (hv.quadraticResponse hUb hU0 (w := dot p) (h := fun _ => p) hw).1
  have hcomm : ∀ x, euclideanSq (p - g x) = euclideanSq (g x - p) := fun x => by
    simp only [euclideanSq, dot, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hcomm] at hq
  have hfin : IsFiniteMeasure (volume.restrict (triadicCube d m)) :=
    isFiniteMeasure_restrict.mpr hUt
  have hpos : 0 < volume.real (triadicCube d m) := ENNReal.toReal_pos hU0 hUt
  have hint := L.integrable_toFun_comp hUt (G := fun _ => p) (memLp_const p)
  have hle := integral_mono hint (integrable_const (Λ / 2 * euclideanSq p + K * euclideanNorm p))
    (fun x => L.growth_upper p x)
  have hav : ⨍ x in triadicCube d m, L.toFun p x ≤ Λ / 2 * euclideanSq p + K * euclideanNorm p := by
    rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hpos]
    rw [setIntegral_const, smul_eq_mul] at hle
    linarith
  have hmu := L.neg_sq_div_two_le_mu hUt p
  have hsq : euclideanNorm p ^ 2 = euclideanSq p := Real.sq_sqrt (euclideanSq_nonneg p)
  have hn := euclideanNorm_nonneg p
  have hΛ := le_abs_self Λ
  have hΛ0 := abs_nonneg Λ
  nlinarith [mul_nonneg hΛ0 (sq_nonneg (euclideanNorm p)), mul_nonneg hK hn]

/-- The defect of `μ` at scale `k ≤ n + 1` on `□ₙ₊₁` is integrable, with expectation
`Σ_{j=k}^n τⱼ(p)`. -/
private theorem integral_sum_mu_partitionCube_sub_succ {P : Measure (Lagrangian d Λ K)}
    (hP : LagrangianLawHypotheses P) (n : ℕ) {k : ℕ} (hk : k ≤ n + 1) (p : Vec d) :
    Integrable (fun L : Lagrangian d Λ K => (((3 : ℝ) ^ (n + 1 - k)) ^ d)⁻¹ *
      ∑ z : Fin d → Fin (3 ^ (n + 1 - k)), L.mu (partitionCube k (n + 1 - k) z) p -
        L.mu (triadicCube d (n + 1)) p) P ∧
    ∫ L, ((((3 : ℝ) ^ (n + 1 - k)) ^ d)⁻¹ *
      ∑ z : Fin d → Fin (3 ^ (n + 1 - k)), L.mu (partitionCube k (n + 1 - k) z) p -
        L.mu (triadicCube d (n + 1)) p) ∂P = ∑ j ∈ Finset.Ico k (n + 1), tau P j p := by
  have h := integral_sum_mu_partitionCube_sub hP k (n + 1 - k) p
  rwa [Nat.add_sub_cancel' hk] at h

/-- The partial sums of the geometric series: `Σ_{k<m} 3^k ≤ 3^m / 2`. -/
private theorem sum_range_three_pow_le (m : ℕ) :
    ∑ k ∈ Finset.range m, (3 : ℝ) ^ k ≤ (3 : ℝ) ^ m / 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-- Exchanging the sums over the scales `k ≤ n + 1` and `j ∈ [k, n]`:
`∑_{k ≤ n + 1} 3^k ∑_{j ∈ [k, n]} τⱼ ≤ ∑_{j ≤ n} 3^{j+1} / 2 τⱼ` for `τ ≥ 0`. -/
theorem sum_three_pow_mul_sum_Ico_le (n : ℕ) (τ : ℕ → ℝ) (hτ : ∀ j, 0 ≤ τ j) :
    ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k * ∑ j ∈ Finset.Ico k (n + 1), τ j ≤
      ∑ j ∈ Finset.range (n + 1), (3 : ℝ) ^ (j + 1) / 2 * τ j := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Finset.range (n + 1)) (s' := fun j => Finset.range (j + 1))
    (fun k j => by simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_range_three_pow_le (j + 1)) (hτ j)

/-- **The expectation of the mean square of the minimizer, (11.50) with `κ = 1`**: for every
choice of minimizers `v(·, □ₙ₊₁, p)`,
`E ⨍_{□ₙ₊₁} |v - p·x|² ≤ C 3^{2n} ((K + |p|)² 3^{-n} + Σ_{m=0}^n 3^{-(n-m)} τₘ(p))`. -/
theorem exists_integral_setAverage_sq_sub_dot_le_of_isMinimizer [NeZero d] (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K),
      LagrangianLawHypotheses P → ∀ (n : ℕ) (p : Vec d)
      (v : Lagrangian d Λ K → Vec d → ℝ) (g : Lagrangian d Λ K → Vec d → Vec d),
      (∀ L : Lagrangian d Λ K, L.IsMinimizer (triadicCube d (n + 1)) p (v L) (g L)) →
      Integrable (fun L => ⨍ x in triadicCube d (n + 1), (v L x - dot p x) ^ 2) P ∧
      ∫ L, (⨍ x in triadicCube d (n + 1), (v L x - dot p x) ^ 2) ∂P ≤
        C * (3 : ℝ) ^ (2 * n) * ((K + euclideanNorm p) ^ 2 * (3 : ℝ) ^ (-(n : ℝ)) +
          ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-((n : ℝ) - m)) * tau P m p) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_setAverage_sq_sub_dot_le_of_isMinimizer (d := d)
  refine ⟨C₀ * (|Λ| + 1) + 2 * C₀, by positivity, fun K hK P hP n p v g hv => ?_⟩
  have := hP.1
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℕ → Lagrangian d Λ K → ℝ, ∀ k L, Z k L =
      (((3 : ℝ) ^ (n + 1 - k)) ^ d)⁻¹ * ∑ z : Fin d → Fin (3 ^ (n + 1 - k)),
        L.mu (partitionCube k (n + 1 - k) z) p - L.mu (triadicCube d (n + 1)) p :=
    ⟨fun k L => _, fun _ _ => rfl⟩
  have hZ : ∀ k ∈ Finset.range (n + 2), Integrable (Z k) P ∧
      ∫ L, Z k L ∂P = ∑ j ∈ Finset.Ico k (n + 1), tau P j p := fun k hk => by
    have h := integral_sum_mu_partitionCube_sub_succ hP n
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) p
    simp only [← hZdef] at h
    exact h
  have hτ := fun j => tau_nonneg hP j p
  set A := (K + euclideanNorm p) ^ 2 with hA
  have hA0 : 0 ≤ A := sq_nonneg _
  set C₁ := |Λ| + 1 with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hGint : Integrable (fun L : Lagrangian d Λ K =>
      C₀ * (C₁ * A) + C₀ * (3 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k * Z k L) P :=
    (integrable_const _).add ((integrable_finsetSum _ fun k hk =>
      (hZ k hk).1.const_mul _).const_mul _)
  have hbound : ∀ L : Lagrangian d Λ K, ⨍ x in triadicCube d (n + 1), (v L x - dot p x) ^ 2 ≤
      C₀ * (C₁ * A) + C₀ * (3 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 2), (3 : ℝ) ^ k * Z k L :=
    fun L => by
    have h1 := h₀ Λ K L n p (v L) (g L) (hv L)
    simp only [hZdef]
    have h2 := mul_le_mul_of_nonneg_left (setAverage_euclideanSq_sub_le hK0 (hv L)) hC₀
    linarith
  have hF0 : ∀ L : Lagrangian d Λ K,
      0 ≤ ⨍ x in triadicCube d (n + 1), (v L x - dot p x) ^ 2 := fun L => by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (setIntegral_nonneg (isOpen_triadicCube _).measurableSet fun x _ => sq_nonneg _)
  have hFint := Integrable.mono' hGint
    (measurable_setAverage_sq_sub_dot_of_isMinimizer (n + 1) p hv).aestronglyMeasurable
    (ae_of_all _ fun L => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF0 L)]
      exact hbound L)
  refine ⟨hFint, (integral_mono hFint hGint hbound).trans ?_⟩
  rw [integral_add (integrable_const _) ((integrable_finsetSum _ fun k hk =>
      (hZ k hk).1.const_mul _).const_mul _), integral_const, integral_const_mul,
    integral_finsetSum _ fun k hk => (hZ k hk).1.const_mul _]
  simp only [probReal_univ, one_smul, integral_const_mul]
  rw [Finset.sum_congr rfl fun k hk => by rw [(hZ k hk).2]]
  have hS := mul_le_mul_of_nonneg_left (sum_three_pow_mul_sum_Ico_le n (fun j => tau P j p) hτ)
    (mul_nonneg hC₀ (by positivity : (0 : ℝ) ≤ 3 ^ n))
  have h1 : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
  have h3 : (3 : ℝ) ^ (2 * n) * (3 : ℝ) ^ (-(n : ℝ)) = 3 ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  have hTj : ∀ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (2 * n) * ((3 : ℝ) ^ (-((n : ℝ) - m)) *
      tau P m p) = 3 ^ n * 3 ^ m * tau P m p := fun m _ => by
    rw [← mul_assoc]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  have hTs : (3 : ℝ) ^ (2 * n) * ∑ m ∈ Finset.range (n + 1),
      (3 : ℝ) ^ (-((n : ℝ) - m)) * tau P m p =
        ∑ m ∈ Finset.range (n + 1), 3 ^ n * 3 ^ m * tau P m p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hTj
  have hT : C₀ * (3 : ℝ) ^ n * ∑ j ∈ Finset.range (n + 1), (3 : ℝ) ^ (j + 1) / 2 * tau P j p ≤
      2 * C₀ * ((3 : ℝ) ^ (2 * n) * ∑ m ∈ Finset.range (n + 1),
        (3 : ℝ) ^ (-((n : ℝ) - m)) * tau P m p) := by
    rw [hTs, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h4 := mul_nonneg (mul_nonneg hC₀ (by positivity : (0 : ℝ) ≤ 3 ^ n))
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 3 ^ j) (hτ j))
    rw [pow_succ]
    nlinarith
  have hTn : 0 ≤ (3 : ℝ) ^ (2 * n) * ∑ m ∈ Finset.range (n + 1),
      (3 : ℝ) ^ (-((n : ℝ) - m)) * tau P m p :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ =>
      mul_nonneg (by positivity) (hτ m))
  have hAe : (3 : ℝ) ^ (2 * n) * (A * (3 : ℝ) ^ (-(n : ℝ))) = 3 ^ n * A := by
    rw [← h3]
    ring
  have hAn : C₀ * (C₁ * A) ≤
      (C₀ * C₁ + 2 * C₀) * ((3 : ℝ) ^ (2 * n) * (A * (3 : ℝ) ^ (-(n : ℝ)))) := by
    rw [hAe]
    have h5 := mul_nonneg (mul_nonneg hC₀ hC₁0) hA0
    have h6 := mul_nonneg hC₀ hA0
    nlinarith
  have hCT := mul_nonneg (mul_nonneg hC₀ hC₁0) hTn
  have hR : (C₀ * C₁ + 2 * C₀) * (3 : ℝ) ^ (2 * n) * (A * (3 : ℝ) ^ (-(n : ℝ)) +
      ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (-((n : ℝ) - m)) * tau P m p) =
      (C₀ * C₁ + 2 * C₀) * ((3 : ℝ) ^ (2 * n) * (A * (3 : ℝ) ^ (-(n : ℝ)))) +
      (C₀ * C₁ + 2 * C₀) * ((3 : ℝ) ^ (2 * n) * ∑ m ∈ Finset.range (n + 1),
        (3 : ℝ) ^ (-((n : ℝ) - m)) * tau P m p) := by ring
  rw [hR]
  nlinarith

end QSH
