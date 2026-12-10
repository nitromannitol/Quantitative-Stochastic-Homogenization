import QuantitativeStochasticHomogenization.Ch02.Sec02.Proposition211Iteration

/-!
# The iteration in the proof of Proposition 2.11, continued: towards (2.61)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 2.2, proof of Proposition 2.11, AKM 4675-4732, with
`F̃_n = 3^{-κn/2} Σ_{m=0}^n 3^{κm/2} F_m` (`propIterFTilde`):
* `F_0 ≤ C` (AKM 4680; `propIterF_le_const`, for every `n`);
* the lower bound (AKM 4680-4690)
  `F̃_n - F̃_{n+1} ≥ c 3^{-κn/2} Σ_{m=0}^n 3^{κm/2} τ_m - C 3^{-κn/2}`
  (`propIterFTilde_sub_succ_ge`), from (2.59) and `F_0 ≤ C`;
* Lemma 2.16 summed over the `eᵢ` (AKM 4693; `propIterF_le_four_mul_of_forall`) and the double-sum
  computation (2.62) (AKM 4693-4723): `F̃_n ≤ C 3^{-κn/2} + C 3^{-κn/2} Σ_{k=0}^n 3^{κk/2} τ_k`
  (`propIterFTilde_le`).

With `q = 3^{κ/2}` and `s = 3^{-κ/2}` (`q s = 1`, `0 < s < 1`) the powers of `3` become natural
powers of `q` and `s`; the algebra is done for real sequences (`propIter_tilde_sub_ge`,
`propIter_tilde_le`).
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Powers of `3` -/

theorem three_rpow_half_mul_nat (κ : ℝ) (m : ℕ) :
    (3 : ℝ) ^ (κ / 2 * (m : ℝ)) = ((3 : ℝ) ^ (κ / 2)) ^ m :=
  Real.rpow_mul_natCast (by norm_num) (κ / 2) m

theorem three_rpow_neg_half_mul_nat (κ : ℝ) (m : ℕ) :
    (3 : ℝ) ^ (-(κ / 2 * (m : ℝ))) = ((3 : ℝ) ^ (-(κ / 2))) ^ m := by
  rw [← neg_mul]
  exact Real.rpow_mul_natCast (by norm_num) (-(κ / 2)) m

theorem three_rpow_neg_mul_nat (κ : ℝ) (m : ℕ) :
    (3 : ℝ) ^ (-(κ * (m : ℝ))) = ((3 : ℝ) ^ (-(κ / 2))) ^ (2 * m) := by
  have e : -(κ * (m : ℝ)) = -(κ / 2) * ((2 * m : ℕ) : ℝ) := by push_cast; ring
  rw [e]
  exact Real.rpow_mul_natCast (by norm_num) (-(κ / 2)) (2 * m)

theorem three_rpow_half_mul_three_rpow_neg_half (κ : ℝ) :
    (3 : ℝ) ^ (κ / 2) * (3 : ℝ) ^ (-(κ / 2)) = 1 := by
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_neg_cancel, Real.rpow_zero]

/-! ## The algebra for real sequences -/

/-- The geometric sum: `Σ_{j<N} s^j ≤ 1/(1 - s)` for `0 ≤ s < 1`. -/
theorem propIter_geom_sum_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, s ^ j ≤ 1 / (1 - s) := by
  rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
  linarith [pow_nonneg hs0 N]

/-- The identity behind the lower bound (AKM 4680-4690), for real sequences, with `q s = 1`:
`s^n Σ_{m≤n} q^m F_m - s^{n+1} Σ_{m≤n+1} q^m F_m = s^n (Σ_{m≤n} q^m (F_m - F_{m+1}) - s F_0)`,
so `c τ_m ≤ F_m - F_{m+1}` and `0 ≤ F_0 ≤ C₀` give
`c s^n Σ_{m≤n} q^m τ_m - C₀ s^n ≤ s^n Σ_{m≤n} q^m F_m - s^{n+1} Σ_{m≤n+1} q^m F_m`. -/
theorem propIter_tilde_sub_ge {q s c C₀ : ℝ} (hqs : q * s = 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hq0 : 0 ≤ q) (F τ : ℕ → ℝ) (hF0 : 0 ≤ F 0) (hC : F 0 ≤ C₀)
    (hτ : ∀ m, c * τ m ≤ F m - F (m + 1)) (n : ℕ) :
    c * (s ^ n * ∑ m ∈ Finset.range (n + 1), q ^ m * τ m) - C₀ * s ^ n ≤
      s ^ n * ∑ m ∈ Finset.range (n + 1), q ^ m * F m -
        s ^ (n + 1) * ∑ m ∈ Finset.range (n + 1 + 1), q ^ m * F m := by
  have hsn := pow_nonneg hs0 n
  have e1 : s ^ (n + 1) * ∑ m ∈ Finset.range (n + 1 + 1), q ^ m * F m =
      s ^ n * ∑ m ∈ Finset.range (n + 1), q ^ m * F (m + 1) + s ^ (n + 1) * F 0 := by
    rw [Finset.sum_range_succ', mul_add, Finset.mul_sum, Finset.mul_sum, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    calc s ^ (n + 1) * (q ^ (m + 1) * F (m + 1)) = s ^ n * (q ^ m * F (m + 1)) * (q * s) := by
          ring
      _ = s ^ n * (q ^ m * F (m + 1)) := by rw [hqs, mul_one]
  have h2 : c * ∑ m ∈ Finset.range (n + 1), q ^ m * τ m ≤
      ∑ m ∈ Finset.range (n + 1), q ^ m * (F m - F (m + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    calc c * (q ^ m * τ m) = q ^ m * (c * τ m) := by ring
      _ ≤ q ^ m * (F m - F (m + 1)) := mul_le_mul_of_nonneg_left (hτ m) (pow_nonneg hq0 m)
  have h3 : ∑ m ∈ Finset.range (n + 1), q ^ m * (F m - F (m + 1)) =
      ∑ m ∈ Finset.range (n + 1), q ^ m * F m -
        ∑ m ∈ Finset.range (n + 1), q ^ m * F (m + 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  have h4 : s ^ (n + 1) * F 0 ≤ C₀ * s ^ n := by
    have hsF : s * F 0 ≤ C₀ := by nlinarith [mul_le_mul_of_nonneg_right hs1 hF0]
    calc s ^ (n + 1) * F 0 = s ^ n * (s * F 0) := by ring
      _ ≤ s ^ n * C₀ := mul_le_mul_of_nonneg_left hsF hsn
      _ = C₀ * s ^ n := by ring
  have h5 := mul_le_mul_of_nonneg_left h2 hsn
  rw [h3] at h5
  rw [e1]
  nlinarith [h5, h4]

/-- The double-sum computation (2.62) for real sequences, with `q s = 1`, `0 ≤ s < 1`: if
`F_m ≤ K (s^{2m} + Σ_{k≤m} s^{2(m-k)} τ_k)` with `τ ≥ 0`, then
`s^n Σ_{m≤n} q^m F_m ≤ K/(1-s) s^n + K/(1-s) s^n Σ_{k≤n} q^k τ_k`: the order of summation is
exchanged and `Σ_{m=k}^n s^{m-k} ≤ 1/(1-s)`. -/
theorem propIter_tilde_le {q s K : ℝ} (hqs : q * s = 1) (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hq0 : 0 ≤ q) (hK : 0 ≤ K) (F τ : ℕ → ℝ) (hτ : ∀ k, 0 ≤ τ k)
    (hF : ∀ m, F m ≤ K * (s ^ (2 * m) +
      ∑ k ∈ Finset.range (m + 1), s ^ (2 * (m - k)) * τ k)) (n : ℕ) :
    s ^ n * ∑ m ∈ Finset.range (n + 1), q ^ m * F m ≤
      K / (1 - s) * s ^ n + K / (1 - s) * s ^ n * ∑ k ∈ Finset.range (n + 1), q ^ k * τ k := by
  have hsn := pow_nonneg hs0 n
  have hg := propIter_geom_sum_le hs0 hs1
  have hqk : ∀ k m, k ≤ m → q ^ m * s ^ (2 * (m - k)) = q ^ k * s ^ (m - k) := by
    intro k m hkm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
    rw [Nat.add_sub_cancel_left]
    calc q ^ (k + j) * s ^ (2 * j) = q ^ k * s ^ j * (q * s) ^ j := by ring
      _ = q ^ k * s ^ j := by rw [hqs, one_pow, mul_one]
  have h1 : ∀ m, q ^ m * F m ≤ K * s ^ m +
      K * ∑ k ∈ Finset.range (m + 1), q ^ k * s ^ (m - k) * τ k := by
    intro m
    have hm := mul_le_mul_of_nonneg_left (hF m) (pow_nonneg hq0 m)
    have e2 : q ^ m * s ^ (2 * m) = s ^ m := by simpa using hqk 0 m (Nat.zero_le m)
    have e3 : q ^ m * ∑ k ∈ Finset.range (m + 1), s ^ (2 * (m - k)) * τ k =
        ∑ k ∈ Finset.range (m + 1), q ^ k * s ^ (m - k) * τ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [← mul_assoc, hqk k m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    have e : q ^ m * (K * (s ^ (2 * m) +
        ∑ k ∈ Finset.range (m + 1), s ^ (2 * (m - k)) * τ k)) =
        K * s ^ m + K * ∑ k ∈ Finset.range (m + 1), q ^ k * s ^ (m - k) * τ k := by
      rw [← e2, ← e3]
      ring
    rw [e] at hm
    exact hm
  have hin : ∀ k, ∑ m ∈ Finset.Ico k (n + 1), q ^ k * s ^ (m - k) * τ k ≤
      1 / (1 - s) * (q ^ k * τ k) := by
    intro k
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    have e : ∑ j ∈ Finset.range (n + 1 - k), q ^ k * s ^ j * τ k =
        (∑ j ∈ Finset.range (n + 1 - k), s ^ j) * (q ^ k * τ k) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (hg _) (mul_nonneg (pow_nonneg hq0 k) (hτ k))
  have hswap : ∑ m ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (m + 1),
      q ^ k * s ^ (m - k) * τ k =
      ∑ k ∈ Finset.range (n + 1), ∑ m ∈ Finset.Ico k (n + 1), q ^ k * s ^ (m - k) * τ k :=
    Finset.sum_comm' fun m k => by
      simp only [Finset.mem_range, Finset.mem_Ico]
      omega
  have hsum : ∑ m ∈ Finset.range (n + 1), q ^ m * F m ≤
      K * (1 / (1 - s)) + K * (1 / (1 - s) * ∑ k ∈ Finset.range (n + 1), q ^ k * τ k) := by
    calc ∑ m ∈ Finset.range (n + 1), q ^ m * F m ≤ ∑ m ∈ Finset.range (n + 1),
          (K * s ^ m + K * ∑ k ∈ Finset.range (m + 1), q ^ k * s ^ (m - k) * τ k) :=
          Finset.sum_le_sum fun m _ => h1 m
      _ = K * ∑ m ∈ Finset.range (n + 1), s ^ m + K * ∑ k ∈ Finset.range (n + 1),
          ∑ m ∈ Finset.Ico k (n + 1), q ^ k * s ^ (m - k) * τ k := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hswap]
      _ ≤ K * (1 / (1 - s)) + K * ∑ k ∈ Finset.range (n + 1), 1 / (1 - s) * (q ^ k * τ k) :=
          add_le_add (mul_le_mul_of_nonneg_left (hg _) hK)
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hin k) hK)
      _ = K * (1 / (1 - s)) + K * (1 / (1 - s) * ∑ k ∈ Finset.range (n + 1), q ^ k * τ k) := by
          rw [← Finset.mul_sum]
  calc s ^ n * ∑ m ∈ Finset.range (n + 1), q ^ m * F m ≤
        s ^ n * (K * (1 / (1 - s)) +
          K * (1 / (1 - s) * ∑ k ∈ Finset.range (n + 1), q ^ k * τ k)) :=
        mul_le_mul_of_nonneg_left hsum hsn
    _ = K / (1 - s) * s ^ n + K / (1 - s) * s ^ n * ∑ k ∈ Finset.range (n + 1), q ^ k * τ k := by
        ring

/-! ## `F_n ≥ 0`, `F_n ≤ C`, and Lemma 2.16 summed over the `eᵢ` -/

theorem propIterF_nonneg [NeZero d] (P : Measure (CoefficientField d Λ)) (n : ℕ) :
    0 ≤ propIterF P n :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun a =>
    dualityDefect_nonneg_all a (isOpen_triadicCube' n) (isBounded_triadicCube n)
      (convex_triadicCube n) (triadicCube_nonempty n) _ _

/-- `F_n ≤ C` (AKM 4680, used there for `n = 0`), with `C = d (2Λ + 6)` (fill): by (2.46),
`E[J(□_n, eᵢ, ā_n eᵢ)] ≤ E[J(□_n, eᵢ, 0)] = 4 E[J(□_n, eᵢ/2, 0)] ≤ 4 (½Λ + 3/2)`. -/
theorem propIterF_le_const [NeZero d] {P : Measure (CoefficientField d Λ)}
    [IsProbabilityMeasure P] (hΛ : 1 ≤ Λ) (n : ℕ) : propIterF P n ≤ d * (2 * Λ + 6) := by
  have hUo := isOpen_triadicCube' (d := d) n
  have hUb := isBounded_triadicCube (d := d) n
  have hUc := convex_triadicCube (d := d) n
  have hne := triadicCube_nonempty (d := d) n
  unfold propIterF
  calc ∑ i : Fin d, ∫ a, dualityDefect a (triadicCube d n) (unitVector i)
        ((averagedDualMatrix P (triadicCube d n)).mulVec (unitVector i)) ∂P ≤
        ∑ _i : Fin d, (2 * Λ + 6) := Finset.sum_le_sum fun i _ => ?_
    _ = d * (2 * Λ + 6) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 := (integral_dualityDefect_bounds (P := P) hΛ hUo hUb hUc hne (unitVector i) 0).1
  have h2 := integral_dualityDefect_smul_smul (P := P) hUo hUb hUc hne (1 / 2) (unitVector i) 0
  rw [smul_zero] at h2
  have hunit : euclideanSq (unitVector i : Vec d) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  have hB : (1 / 2 : ℝ) • unitVector i ∈ originBall d 1 := by
    refine mem_originBall_of_euclideanSq_lt_one ?_
    rw [euclideanSq_smul, hunit]
    norm_num
  have h3 : ∫ a, dualityDefect a (triadicCube d n) ((1 / 2 : ℝ) • unitVector i) 0 ∂P ≤
      (1 / 2 : ℝ) * Λ + 3 / 2 := by
    have h := integral_mono
      (integrable_dualityDefect_all (P := P) (zero_le_one.trans hΛ) hUo hUb hUc hne
        ((1 / 2 : ℝ) • unitVector i) 0)
      (integrable_const ((1 / 2 : ℝ) * Λ + 3 / 2))
      fun a => (dualityDefect_le_of_mem_originBall a hUo hUb hUc hne hB zero_mem_originBall).2
    rwa [integral_const, probReal_univ, one_smul] at h
  linarith

/-- Lemma 2.16 summed over the `eᵢ` (AKM 4693): if `E[J(□_m, p, ā_m p)] ≤ B` for `p ∈ B₁`, then
`F_m ≤ 4dB`. The `eᵢ` are on the boundary of `B₁`; by the homogeneity
`E[J(□_m, eᵢ/2, ā_m eᵢ/2)] = ¼ E[J(□_m, eᵢ, ā_m eᵢ)]` (fill). -/
theorem propIterF_le_four_mul_of_forall [NeZero d] {P : Measure (CoefficientField d Λ)} (m : ℕ)
    {B : ℝ} (h : ∀ p ∈ originBall d 1, ∫ a, dualityDefect a (triadicCube d m) p
      ((averagedDualMatrix P (triadicCube d m)).mulVec p) ∂P ≤ B) :
    propIterF P m ≤ d * (4 * B) := by
  have hUo := isOpen_triadicCube' (d := d) m
  have hUb := isBounded_triadicCube (d := d) m
  have hUc := convex_triadicCube (d := d) m
  have hne := triadicCube_nonempty (d := d) m
  unfold propIterF
  calc ∑ i : Fin d, ∫ a, dualityDefect a (triadicCube d m) (unitVector i)
        ((averagedDualMatrix P (triadicCube d m)).mulVec (unitVector i)) ∂P ≤
        ∑ _i : Fin d, 4 * B := Finset.sum_le_sum fun i _ => ?_
    _ = d * (4 * B) := by simp
  have h2 := integral_dualityDefect_smul (P := P) hUo hUb hUc hne
    (averagedDualMatrix P (triadicCube d m)) (1 / 2) (unitVector i)
  have hunit : euclideanSq (unitVector i : Vec d) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  have hB : (1 / 2 : ℝ) • unitVector i ∈ originBall d 1 := by
    refine mem_originBall_of_euclideanSq_lt_one ?_
    rw [euclideanSq_smul, hunit]
    norm_num
  have h3 := h _ hB
  linarith

/-! ## The lower bound and (2.62) -/

/-- The lower bound of AKM 4680-4690: by (2.59) and `F_0 ≤ C`,
`F̃_n - F̃_{n+1} ≥ 2^{-d} 3^{-κn/2} Σ_{m=0}^n 3^{κm/2} τ_m - d (2Λ + 6) 3^{-κn/2}`. -/
theorem propIterFTilde_sub_succ_ge [NeZero d] {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (hΛ : 1 ≤ Λ) (κ : ℝ) (hκ : 0 < κ) (n : ℕ) :
    (2 ^ d : ℝ)⁻¹ * ((3 : ℝ) ^ (-(κ / 2 * n)) *
        ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (κ / 2 * m) * additivityDefect P m) -
      d * (2 * Λ + 6) * (3 : ℝ) ^ (-(κ / 2 * n)) ≤
      propIterFTilde P κ n - propIterFTilde P κ (n + 1) := by
  have : IsProbabilityMeasure P := hP.1
  have hs1 : (3 : ℝ) ^ (-(κ / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  unfold propIterFTilde
  simp only [three_rpow_half_mul_nat, three_rpow_neg_half_mul_nat]
  exact propIter_tilde_sub_ge (three_rpow_half_mul_three_rpow_neg_half κ)
    (Real.rpow_nonneg (by norm_num) _) hs1.le (Real.rpow_nonneg (by norm_num) _)
    (fun m => propIterF P m) (fun m => additivityDefect P m) (propIterF_nonneg P 0)
    (propIterF_le_const hΛ 0)
    (fun m => by
      rw [inv_mul_le_iff₀ (by positivity)]
      exact additivityDefect_le_two_pow_mul_propIterF_sub hP hΛ m) n

/-- **(2.62)** (AKM 4693-4723): if Lemma 2.16 holds with exponent `κ > 0` and constant `K`, then `F̃_n ≤ C 3^{-κn/2} + C 3^{-κn/2} Σ_{k=0}^n 3^{κk/2} τ_k` with
`C = 4dK / (1 - 3^{-κ/2})`: Lemma 2.16 summed over the `eᵢ`, then
`Σ_{m=0}^n 3^{κm/2} 3^{-κm} ≤ C`, the exchange `Σ_{m=0}^n Σ_{k=0}^m = Σ_{k=0}^n Σ_{m=k}^n` and
`Σ_{m=k}^n 3^{κ(2k-m)/2} ≤ C 3^{κk/2}`. -/
theorem propIterFTilde_le [NeZero d] {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (hΛ : 1 ≤ Λ) {κ K : ℝ} (hκ : 0 < κ) (hK : 0 ≤ K)
    (h216 : ∀ m : ℕ, ∀ p ∈ originBall d 1, ∫ a, dualityDefect a (triadicCube d m) p
        ((averagedDualMatrix P (triadicCube d m)).mulVec p) ∂P ≤
      K * ((3 : ℝ) ^ (-(κ * m)) + ∑ k ∈ Finset.range (m + 1),
        (3 : ℝ) ^ (-(κ * ((m : ℝ) - k))) * additivityDefect P k)) (n : ℕ) :
    propIterFTilde P κ n ≤
      d * (4 * K) / (1 - (3 : ℝ) ^ (-(κ / 2))) * (3 : ℝ) ^ (-(κ / 2 * n)) +
        d * (4 * K) / (1 - (3 : ℝ) ^ (-(κ / 2))) * (3 : ℝ) ^ (-(κ / 2 * n)) *
          ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ (κ / 2 * k) * additivityDefect P k := by
  have : IsProbabilityMeasure P := hP.1
  have hs1 : (3 : ℝ) ^ (-(κ / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hτ : ∀ k, 0 ≤ additivityDefect P k := fun k =>
    additivityDefect_nonneg (zero_le_one.trans hΛ) k
  have hF : ∀ m, propIterF P m ≤ d * (4 * K) * (((3 : ℝ) ^ (-(κ / 2))) ^ (2 * m) +
      ∑ k ∈ Finset.range (m + 1),
        ((3 : ℝ) ^ (-(κ / 2))) ^ (2 * (m - k)) * additivityDefect P k) := fun m => by
    have h := propIterF_le_four_mul_of_forall m (h216 m)
    have e : (3 : ℝ) ^ (-(κ * m)) + ∑ k ∈ Finset.range (m + 1),
        (3 : ℝ) ^ (-(κ * ((m : ℝ) - k))) * additivityDefect P k =
        ((3 : ℝ) ^ (-(κ / 2))) ^ (2 * m) + ∑ k ∈ Finset.range (m + 1),
          ((3 : ℝ) ^ (-(κ / 2))) ^ (2 * (m - k)) * additivityDefect P k := by
      rw [three_rpow_neg_mul_nat]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← Nat.cast_sub hkm, three_rpow_neg_mul_nat]
    rw [e] at h
    calc propIterF P m ≤ d * (4 * (K * (((3 : ℝ) ^ (-(κ / 2))) ^ (2 * m) +
          ∑ k ∈ Finset.range (m + 1),
            ((3 : ℝ) ^ (-(κ / 2))) ^ (2 * (m - k)) * additivityDefect P k))) := h
      _ = _ := by ring
  unfold propIterFTilde
  simp only [three_rpow_half_mul_nat, three_rpow_neg_half_mul_nat]
  exact propIter_tilde_le (three_rpow_half_mul_three_rpow_neg_half κ)
    (Real.rpow_nonneg (by norm_num) _) hs1 (Real.rpow_nonneg (by norm_num) _)
    (mul_nonneg (Nat.cast_nonneg d) (mul_nonneg (by norm_num) hK))
    (fun m => propIterF P m) (fun k => additivityDefect P k) hτ hF n

/-! ## (2.61) -/

/-- For real sequences with `q s = 1`, `0 ≤ s ≤ 1`, `F ≥ 0` and `F_{n+1} ≤ F_n`:
`s^{n+1} Σ_{m≤n+1} q^m F_m ≤ 2 s^n Σ_{m≤n} q^m F_m`, since the left side is
`s · s^n Σ_{m≤n} q^m F_m + F_{n+1}` and `F_n ≤ s^n Σ_{m≤n} q^m F_m`. -/
theorem propIter_tilde_succ_le {q s : ℝ} (hqs : q * s = 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hq0 : 0 ≤ q) (F : ℕ → ℝ) (hF0 : ∀ m, 0 ≤ F m) (n : ℕ) (hmono : F (n + 1) ≤ F n) :
    s ^ (n + 1) * ∑ m ∈ Finset.range (n + 1 + 1), q ^ m * F m ≤
      2 * (s ^ n * ∑ m ∈ Finset.range (n + 1), q ^ m * F m) := by
  have hsn := pow_nonneg hs0 n
  have hX : 0 ≤ ∑ m ∈ Finset.range (n + 1), q ^ m * F m :=
    Finset.sum_nonneg fun m _ => mul_nonneg (pow_nonneg hq0 m) (hF0 m)
  have e1 : s ^ (n + 1) * ∑ m ∈ Finset.range (n + 1 + 1), q ^ m * F m =
      s * (s ^ n * ∑ m ∈ Finset.range (n + 1), q ^ m * F m) + F (n + 1) := by
    rw [Finset.sum_range_succ, mul_add]
    have e : s ^ (n + 1) * (q ^ (n + 1) * F (n + 1)) = F (n + 1) := by
      calc s ^ (n + 1) * (q ^ (n + 1) * F (n + 1)) = (q * s) ^ (n + 1) * F (n + 1) := by ring
        _ = F (n + 1) := by rw [hqs, one_pow, one_mul]
    rw [e]
    ring
  have hFn : F n ≤ s ^ n * ∑ m ∈ Finset.range (n + 1), q ^ m * F m := by
    rw [Finset.sum_range_succ, mul_add]
    have e : s ^ n * (q ^ n * F n) = F n := by
      calc s ^ n * (q ^ n * F n) = (q * s) ^ n * F n := by ring
        _ = F n := by rw [hqs, one_pow, one_mul]
    rw [e]
    have := mul_nonneg hsn
      (Finset.sum_nonneg fun m (_ : m ∈ Finset.range n) => mul_nonneg (pow_nonneg hq0 m) (hF0 m))
    linarith
  have hT := mul_le_mul_of_nonneg_right hs1 (mul_nonneg hsn hX)
  rw [e1]
  linarith

theorem propIterFTilde_nonneg [NeZero d] (P : Measure (CoefficientField d Λ)) (κ : ℝ) (n : ℕ) :
    0 ≤ propIterFTilde P κ n :=
  mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Finset.sum_nonneg fun m _ =>
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (propIterF_nonneg P m))

/-- ROUTE DEVIATION (erratum E-2.62a): AKM 4699 opens the display (2.62) with
`F̃_{n+1} ⩽ F̃_n`, which the cited facts do not give (`F̃_{n+1} = 3^{-κ/2} F̃_n + F_{n+1}`); it is
replaced by `F̃_{n+1} ≤ 2 F̃_n`, from `F_{n+1} ≤ F_n` ((2.59) and `τ_n ≥ 0`) and `F_n ≤ F̃_n`. -/
theorem propIterFTilde_succ_le_two_mul [NeZero d] {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (hΛ : 1 ≤ Λ) {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    propIterFTilde P κ (n + 1) ≤ 2 * propIterFTilde P κ n := by
  have : IsProbabilityMeasure P := hP.1
  have hs1 : (3 : ℝ) ^ (-(κ / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hmono : propIterF P (n + 1) ≤ propIterF P n := by
    have h := additivityDefect_le_two_pow_mul_propIterF_sub hP hΛ n
    have h0 := additivityDefect_nonneg (P := P) (zero_le_one.trans hΛ) n
    have h2 : (0 : ℝ) < 2 ^ d := by positivity
    nlinarith
  unfold propIterFTilde
  simp only [three_rpow_half_mul_nat, three_rpow_neg_half_mul_nat]
  exact propIter_tilde_succ_le (three_rpow_half_mul_three_rpow_neg_half κ)
    (Real.rpow_nonneg (by norm_num) _) hs1.le (Real.rpow_nonneg (by norm_num) _)
    (fun m => propIterF P m) (fun m => propIterF_nonneg P m) n hmono

/-- **(2.61)** (AKM 4675-4732): there are `κ(d) > 0` (the exponent of Lemma 2.16) and, for every
`Λ ≥ 1`, `θ(d, Λ) ∈ [½, 1)` and `C(d, Λ) < ∞` such that `F̃_{n+1} ≤ θ F̃_n + C 3^{-κn/2}` for every
law satisfying (0.10)–(0.11) and every `n`. Comparing the lower bound (AKM 4680-4690) with (2.62),
after `F̃_{n+1} ≤ 2 F̃_n` (erratum E-2.62a), gives `F̃_{n+1} ≤ c₁ (F̃_n - F̃_{n+1}) + C 3^{-κn/2}`,
rearranged with `θ = C₁/(1 + C₁)`, `C₁ = max c₁ 1`. -/
theorem propIterFTilde_succ_le [NeZero d] :
    ∃ κ : ℝ, 0 < κ ∧ ∀ Λ : ℝ, 1 ≤ Λ → ∃ θ C : ℝ, 1 / 2 ≤ θ ∧ θ < 1 ∧ 0 ≤ C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ n : ℕ,
        propIterFTilde P κ (n + 1) ≤
          θ * propIterFTilde P κ n + C * (3 : ℝ) ^ (-(κ / 2 * n)) := by
  obtain ⟨κ, hκ, h216⟩ := lemma_2_16 (d := d)
  refine ⟨κ, hκ, fun Λ hΛ => ?_⟩
  obtain ⟨K, hK, hK216⟩ := h216 Λ
  have hs1 : (3 : ℝ) ^ (-(κ / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = d * (4 * K) / (1 - (3 : ℝ) ^ (-(κ / 2))) := ⟨_, rfl⟩
  obtain ⟨C₀, hC₀def⟩ : ∃ C₀ : ℝ, C₀ = d * (2 * Λ + 6) := ⟨_, rfl⟩
  have hA : 0 ≤ A := by
    rw [hAdef]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg d) (mul_nonneg (by norm_num) hK))
      (by linarith)
  have hC₀ : 0 ≤ C₀ := by rw [hC₀def]; exact mul_nonneg (Nat.cast_nonneg d) (by linarith)
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  have hA2 : 0 ≤ 2 * A := mul_nonneg (by norm_num) hA
  have hc₁ : 0 ≤ 2 * A * 2 ^ d := mul_nonneg hA2 h2d.le
  have hC' : 0 ≤ 2 * A + 2 * A * 2 ^ d * C₀ := add_nonneg hA2 (mul_nonneg hc₁ hC₀)
  have hM1 : (1 : ℝ) ≤ max (2 * A * 2 ^ d) 1 := le_max_right _ _
  refine ⟨max (2 * A * 2 ^ d) 1 / (1 + max (2 * A * 2 ^ d) 1), 2 * A + 2 * A * 2 ^ d * C₀,
    ?_, ?_, hC', fun P hP n => ?_⟩
  · rw [le_div_iff₀ (by linarith)]
    linarith
  · exact (div_lt_one (by linarith)).mpr (by linarith)
  -- the three bounds at `n`
  have h1 := propIterFTilde_sub_succ_ge hP hΛ κ hκ n
  rw [← hC₀def] at h1
  have h2 := propIterFTilde_le hP hΛ hκ hK (fun m p hp => (hK216 P hP m p hp).2) n
  rw [← hAdef] at h2
  have h3 := propIterFTilde_succ_le_two_mul hP hΛ hκ n
  have hX0 := propIterFTilde_nonneg P κ n
  have hE0 : (0 : ℝ) ≤ (3 : ℝ) ^ (-(κ / 2 * n)) := Real.rpow_nonneg (by norm_num) _
  set X := propIterFTilde P κ n with hX
  set Z := propIterFTilde P κ (n + 1) with hZ
  set E := (3 : ℝ) ^ (-(κ / 2 * n)) with hE
  set S := ∑ k ∈ Finset.range (n + 1), (3 : ℝ) ^ (κ / 2 * k) * additivityDefect P k with hS
  -- the comparison of the two displays (AKM 4726-4729)
  have hES : E * S ≤ 2 ^ d * (X - Z + C₀ * E) := by
    have h1' : (2 ^ d : ℝ)⁻¹ * (E * S) ≤ X - Z + C₀ * E := by linarith
    exact (inv_mul_le_iff₀ h2d).mp h1'
  have hm := mul_le_mul_of_nonneg_left hES hA2
  have key : (1 + 2 * A * 2 ^ d) * Z ≤ 2 * A * 2 ^ d * X + (2 * A + 2 * A * 2 ^ d * C₀) * E := by
    nlinarith
  -- the rearrangement (AKM 4732)
  have hZ' : Z ≤ 2 * A * 2 ^ d / (1 + 2 * A * 2 ^ d) * X +
      (2 * A + 2 * A * 2 ^ d * C₀) / (1 + 2 * A * 2 ^ d) * E := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ (by linarith)]
    linarith
  have hθ : 2 * A * 2 ^ d / (1 + 2 * A * 2 ^ d) ≤
      max (2 * A * 2 ^ d) 1 / (1 + max (2 * A * 2 ^ d) 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [le_max_left (2 * A * 2 ^ d) 1]
  have hCC : (2 * A + 2 * A * 2 ^ d * C₀) / (1 + 2 * A * 2 ^ d) ≤
      2 * A + 2 * A * 2 ^ d * C₀ :=
    div_le_self hC' (by linarith)
  linarith [mul_le_mul_of_nonneg_right hθ hX0, mul_le_mul_of_nonneg_right hCC hE0]

end QSH
