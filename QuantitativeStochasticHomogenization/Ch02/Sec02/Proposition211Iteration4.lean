import QuantitativeStochasticHomogenization.Ch02.Sec02.Proposition211Iteration3

/-!
# The iteration in the proof of Proposition 2.11, continued: the matrix `â` and (2.63)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 2.2, proof of Proposition 2.11, AKM 4759-4778: (2.56), (2.58) and (2.59) give
`τ_n ≤ C 3^{-nα}` (`propIter_estimate_tau`); by (2.44), `|ā_m - ā_n|² ≤ C 3^{-nα}` for `m ≥ n`
(`propIter_averagedDualMatrix_sub_le`); hence a matrix `â` with `|ā_n - â|² ≤ C 3^{-nα}`
(`propIter_mat_limit`, `propIter_limit_matrix`); and (2.46) with (2.56) give (2.63)
`sup_{p ∈ B₁} E[J(□_n, p, â p)] ≤ C 3^{-nα}` (`propIter_estimate_2_63`).

The matrix bounds `|ā_m - ā_n|²` are stated through the vectors `p ∈ B₁`:
`|ā_m p - ā_n p|² ≤ C 3^{-nα}` for every `p ∈ B₁`.
-/

open MeasureTheory Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Real sequences -/

/-- `3^{-kα} = (3^{-α})^k`. -/
theorem three_rpow_neg_nat_mul (α : ℝ) (k : ℕ) :
    (3 : ℝ) ^ (-((k : ℝ) * α)) = ((3 : ℝ) ^ (-α)) ^ k := by
  rw [show -((k : ℝ) * α) = -α * (k : ℝ) by ring,
    Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]

/-- `Σ_{k=n}^{n+r-1} ρ^k ≤ ρ^n/(1 - ρ)` for `0 ≤ ρ < 1`. -/
theorem propIter_sum_Ico_pow_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n r : ℕ) :
    ∑ k ∈ Finset.Ico n (n + r), ρ ^ k ≤ ρ ^ n * (1 / (1 - ρ)) := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simp only [pow_add]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (propIter_geom_sum_le hρ0 hρ1 r) (pow_nonneg hρ0 n)

/-! ## `τ_n ≤ C 3^{-nα}` -/

/-- `τ_n ≤ C 3^{-nα}` (AKM 4759-4762): by (2.59), `τ_n ≤ 2^d (F_n - F_{n+1}) ≤ 2^d F_n`, and
`F_n ≤ C 3^{-nα}` from the proof of (2.56); with it, (2.56) `E_n ≤ C 3^{-nα}`. -/
theorem propIter_estimate_tau [NeZero d] :
    ∀ Λ : ℝ, 1 ≤ Λ → ∃ α C : ℝ, 0 < α ∧ 0 ≤ C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ n : ℕ,
        additivityDefect P n ≤ C * (3 : ℝ) ^ (-((n : ℝ) * α)) ∧
        propIterE P n ≤ C * (3 : ℝ) ^ (-((n : ℝ) * α)) := by
  intro Λ hΛ
  obtain ⟨κ, -, h256⟩ := estimate_2_56 (d := d)
  obtain ⟨α, C, hα, hC, h⟩ := h256 Λ hΛ
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  refine ⟨α, 2 ^ d * C, hα, mul_nonneg (by positivity) hC, fun P hP n => ?_⟩
  obtain ⟨-, hF, hE⟩ := h P hP n
  have hτ := additivityDefect_le_two_pow_mul_propIterF_sub hP hΛ n
  have hF1 := propIterF_nonneg P (n + 1)
  have h3 : 0 ≤ C * (3 : ℝ) ^ (-((n : ℝ) * α)) :=
    mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  have h2 := mul_le_mul_of_nonneg_left (show propIterF P n - propIterF P (n + 1) ≤
    C * (3 : ℝ) ^ (-((n : ℝ) * α)) by linarith) (by positivity : (0 : ℝ) ≤ 2 ^ d)
  have h2' := mul_le_mul_of_nonneg_right h2d h3
  rw [mul_assoc]
  exact ⟨hτ.trans h2, by linarith⟩

/-! ## (2.44) for `ā` -/

/-- (2.44) applied to `ā` (AKM 4764-4766; fill): for `p ∈ B₁`,
`|ā_{n+r} p - ā_n p|² ≤ 2Λ⁴ Σ_{k=n}^{n+r-1} τ_k`. The book states (2.44) for `ā⁻¹`
(AKM 4273-4277) and applies it to `ā`: with `x = ā_{n+r} p`, `|x| ≤ Λ|p|` and `y = Λ⁻¹ x ∈ B₁`,
`ā_{n+r} p - ā_n p = ā_n (Λ (ā_n⁻¹ y - ā_{n+r}⁻¹ y))`, and `|ā_n v| ≤ Λ|v|` by (2.42). -/
theorem propIter_averagedDualMatrix_sub_le [NeZero d] {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (hΛ : 1 ≤ Λ) (n r : ℕ) {p : Vec d} (hp : p ∈ originBall d 1) :
    euclideanSq ((averagedDualMatrix P (triadicCube d (n + r))).mulVec p -
        (averagedDualMatrix P (triadicCube d n)).mulVec p) ≤
      2 * Λ ^ 4 * ∑ k ∈ Finset.Ico n (n + r), additivityDefect P k := by
  have : IsProbabilityMeasure P := hP.1
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hUo := isOpen_triadicCube' (d := d) n
  have hUb := isBounded_triadicCube (d := d) n
  have hUc := convex_triadicCube (d := d) n
  have hne := triadicCube_nonempty (d := d) n
  have hVo := isOpen_triadicCube' (d := d) (n + r)
  have hVb := isBounded_triadicCube (d := d) (n + r)
  have hVc := convex_triadicCube (d := d) (n + r)
  have hVne := triadicCube_nonempty (d := d) (n + r)
  obtain ⟨A, hA⟩ : ∃ A, A = averagedDualMatrix P (triadicCube d n) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = averagedDualMatrix P (triadicCube d (n + r)) := ⟨_, rfl⟩
  obtain ⟨NA, hNA⟩ : ∃ N, N = expectedDualInvMatrix P (triadicCube d n) := ⟨_, rfl⟩
  obtain ⟨NB, hNB⟩ : ∃ N, N = expectedDualInvMatrix P (triadicCube d (n + r)) := ⟨_, rfl⟩
  have hdetA : IsUnit NA.det := by
    rw [hNA]
    exact isUnit_iff_ne_zero.mpr (det_expectedDualInvMatrix_ne_zero hΛ hUo hUb hUc hne)
  have hANA : ∀ z, A.mulVec (NA.mulVec z) = z := fun z => by
    rw [Matrix.mulVec_mulVec, hA, averagedDualMatrix, ← hNA, Matrix.nonsing_inv_mul _ hdetA,
      Matrix.one_mulVec]
  have hNBB : ∀ z, NB.mulVec (B.mulVec z) = z := fun z => by
    rw [hNB, hB]
    exact expectedDualInvMatrix_mulVec_averagedDualMatrix hΛ hVo hVb hVc hVne z
  -- (2.42)
  obtain ⟨hAt, hAb⟩ := averagedDualMatrix_bounds P hUo hUb hUc hne hΛ
  obtain ⟨hBt, hBb⟩ := averagedDualMatrix_bounds P hVo hVb hVc hVne hΛ
  rw [← hA] at hAt hAb
  rw [← hB] at hBt hBb
  have hAv : ∀ v, euclideanSq (A.mulVec v) ≤ Λ ^ 2 * euclideanSq v := fun v =>
    euclideanSq_mulVec_le_of_dot_le hAt (fun w => (euclideanSq_nonneg w).trans (hAb w).1)
      (fun w => (hAb w).2) v
  have hBv : ∀ v, euclideanSq (B.mulVec v) ≤ Λ ^ 2 * euclideanSq v := fun v =>
    euclideanSq_mulVec_le_of_dot_le hBt (fun w => (euclideanSq_nonneg w).trans (hBb w).1)
      (fun w => (hBb w).2) v
  -- `x = ā_{n+r} p` and `y = Λ⁻¹ x ∈ B₁`
  obtain ⟨x, hx⟩ : ∃ x, x = B.mulVec p := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Λ⁻¹ • x := ⟨_, rfl⟩
  have hxy : x = Λ • y := by rw [hy, smul_smul, mul_inv_cancel₀ hΛ0.ne', one_smul]
  have hyB : y ∈ originBall d 1 := by
    refine mem_originBall_of_euclideanSq_lt_one ?_
    have hx2 : euclideanSq x ≤ Λ ^ 2 * euclideanSq p := by rw [hx]; exact hBv p
    have hp1 := mul_lt_mul_of_pos_left (euclideanSq_lt_one_of_mem_originBall hp)
      (by positivity : (0 : ℝ) < Λ ^ 2)
    rw [hy, euclideanSq_smul, inv_pow, inv_mul_lt_iff₀ (by positivity)]
    linarith
  -- (2.44) for `ā⁻¹`
  have hlib := euclideanSq_inv_averagedDualMatrix_sub_le hP hΛ n r hyB
  rw [inv_averagedDualMatrix hΛ hVo hVb hVc hVne, inv_averagedDualMatrix hΛ hUo hUb hUc hne,
    ← hNA, ← hNB] at hlib
  have hkey : B.mulVec p - A.mulVec p = A.mulVec (Λ • (NA.mulVec y - NB.mulVec y)) := by
    have e1 : Λ • (NA.mulVec y - NB.mulVec y) = NA.mulVec x - NB.mulVec x := by
      rw [smul_sub, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← hxy]
    rw [e1, Matrix.mulVec_sub, hANA, hx, hNBB]
  have hsym : euclideanSq (NA.mulVec y - NB.mulVec y) =
      euclideanSq (NB.mulVec y - NA.mulVec y) := by
    have e2 : NA.mulVec y - NB.mulVec y = (-1 : ℝ) • (NB.mulVec y - NA.mulVec y) := by
      rw [neg_one_smul, neg_sub]
    rw [e2, euclideanSq_smul]
    norm_num
  have h1 := hAv (Λ • (NA.mulVec y - NB.mulVec y))
  rw [euclideanSq_smul, hsym] at h1
  rw [← hA, ← hB, hkey]
  calc euclideanSq (A.mulVec (Λ • (NA.mulVec y - NB.mulVec y)))
      ≤ Λ ^ 2 * (Λ ^ 2 * euclideanSq (NB.mulVec y - NA.mulVec y)) := h1
    _ ≤ Λ ^ 2 * (Λ ^ 2 * (2 * ∑ k ∈ Finset.Ico n (n + r), additivityDefect P k)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlib (sq_nonneg Λ)) (sq_nonneg Λ)
    _ = 2 * Λ ^ 4 * ∑ k ∈ Finset.Ico n (n + r), additivityDefect P k := by ring

/-! ## The matrix `â` -/

/-- A sequence of matrices with `|M_m p - M_n p|² ≤ b_n` for `n ≤ m` and `p ∈ B₁`, and `b_n → 0`,
has a limit `L` with `|L p - M_n p|² ≤ b_n` for `p ∈ B₁` (AKM 4768-4772, "It follows that there
exists a matrix"; fill: the entries are Cauchy sequences, tested with `p = ½ e_j`). -/
theorem propIter_mat_limit {M : ℕ → Mat d} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ n m : ℕ, n ≤ m → ∀ p ∈ originBall d 1,
      euclideanSq ((M m).mulVec p - (M n).mulVec p) ≤ b n) :
    ∃ L : Mat d, ∀ n : ℕ, ∀ p ∈ originBall d 1,
      euclideanSq (L.mulVec p - (M n).mulVec p) ≤ b n := by
  -- the entries
  have hentry : ∀ (i j : Fin d) (n m : ℕ), n ≤ m → (M m i j - M n i j) ^ 2 ≤ 4 * b n := by
    intro i j n m hnm
    have hB : (1 / 2 : ℝ) • unitVector j ∈ originBall d 1 := by
      refine mem_originBall_of_euclideanSq_lt_one ?_
      have h1 : euclideanSq (unitVector j : Vec d) = 1 := by
        simp [euclideanSq, dot, unitVector, Pi.single_apply]
      rw [euclideanSq_smul, h1]
      norm_num
    have h2 := h n m hnm _ hB
    have hv : (M m).mulVec ((1 / 2 : ℝ) • unitVector j) -
        (M n).mulVec ((1 / 2 : ℝ) • unitVector j) =
        (1 / 2 : ℝ) • (M m - M n).mulVec (unitVector j) := by
      simp only [Matrix.mulVec_smul, Matrix.sub_mulVec, smul_sub]
    rw [hv, euclideanSq_smul] at h2
    have h3 := sq_apply_le_euclideanSq' ((M m - M n).mulVec (unitVector j)) i
    rw [mulVec_unitVector_apply_entry, Matrix.sub_apply] at h3
    linarith
  have hcauchy : ∀ i j : Fin d, CauchySeq fun m => M m i j := by
    intro i j
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ :=
      (hb.eventually (gt_mem_nhds (show (0 : ℝ) < ε ^ 2 / 4 by positivity))).exists
    refine ⟨N, fun m hm => ?_⟩
    show dist (M m i j) (M N i j) < ε
    rw [Real.dist_eq]
    have h1 := hentry i j N m hm
    exact abs_lt_of_sq_lt_sq (by linarith) hε.le
  have hlim : ∀ i j : Fin d, ∃ l, Tendsto (fun m => M m i j) atTop (𝓝 l) := fun i j =>
    cauchySeq_tendsto_of_complete (hcauchy i j)
  choose L hL using hlim
  refine ⟨Matrix.of L, fun n p hp => ?_⟩
  have hv : ∀ i, Tendsto (fun m => ((M m).mulVec p - (M n).mulVec p) i) atTop
      (𝓝 (((Matrix.of L).mulVec p - (M n).mulVec p) i)) := by
    intro i
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact (tendsto_finsetSum _ fun j _ => (hL i j).mul_const _).sub_const _
  have hE : Tendsto (fun m => euclideanSq ((M m).mulVec p - (M n).mulVec p)) atTop
      (𝓝 (euclideanSq ((Matrix.of L).mulVec p - (M n).mulVec p))) := by
    simp only [euclideanSq, dot]
    exact tendsto_finsetSum _ fun i _ => (hv i).mul (hv i)
  exact le_of_tendsto hE (eventually_atTop.mpr ⟨n, fun m hm => h n m hm p hp⟩)

/-- AKM 4759-4772: for every `Λ ≥ 1` there are `α(d, Λ) > 0` and `C(d, Λ) < ∞` such that, for
every law satisfying (0.10)–(0.11), `τ_n ≤ C 3^{-nα}`, (2.56) `E_n ≤ C 3^{-nα}`,
`|ā_m p - ā_n p|² ≤ C 3^{-nα}` for `m ≥ n` and `p ∈ B₁` (by (2.44) and the geometric sum of
the `τ_k`, `k ≥ n`), and there is a matrix `â` with `|â p - ā_n p|² ≤ C 3^{-nα}` for `p ∈ B₁`. -/
theorem propIter_limit_matrix [NeZero d] :
    ∀ Λ : ℝ, 1 ≤ Λ → ∃ α C : ℝ, 0 < α ∧ 0 ≤ C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        (∀ n : ℕ, additivityDefect P n ≤ C * (3 : ℝ) ^ (-((n : ℝ) * α))) ∧
        (∀ n : ℕ, propIterE P n ≤ C * (3 : ℝ) ^ (-((n : ℝ) * α))) ∧
        (∀ n m : ℕ, n ≤ m → ∀ p ∈ originBall d 1,
          euclideanSq ((averagedDualMatrix P (triadicCube d m)).mulVec p -
            (averagedDualMatrix P (triadicCube d n)).mulVec p) ≤
              C * (3 : ℝ) ^ (-((n : ℝ) * α))) ∧
        ∃ A : Mat d, ∀ n : ℕ, ∀ p ∈ originBall d 1,
          euclideanSq (A.mulVec p - (averagedDualMatrix P (triadicCube d n)).mulVec p) ≤
            C * (3 : ℝ) ^ (-((n : ℝ) * α)) := by
  intro Λ hΛ
  obtain ⟨α, C, hα, hC, h⟩ := propIter_estimate_tau (d := d) Λ hΛ
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = (3 : ℝ) ^ (-α) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; exact Real.rpow_nonneg (by norm_num) _
  have hρ1 : ρ < 1 := by
    rw [hρdef]; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr : 0 ≤ 1 / (1 - ρ) := div_nonneg zero_le_one (by linarith)
  have hΛ4 : (0 : ℝ) ≤ 2 * Λ ^ 4 := by positivity
  have hCr : 0 ≤ 2 * Λ ^ 4 * C * (1 / (1 - ρ)) := mul_nonneg (mul_nonneg hΛ4 hC) hr
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = C + 2 * Λ ^ 4 * C * (1 / (1 - ρ)) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; exact add_nonneg hC hCr
  have hCK : C ≤ K := by rw [hKdef]; linarith
  refine ⟨α, K, hα, hK, fun P hP => ?_⟩
  have e3 : ∀ k : ℕ, (3 : ℝ) ^ (-((k : ℝ) * α)) = ρ ^ k := fun k => by
    rw [hρdef, three_rpow_neg_nat_mul]
  have hτ : ∀ k : ℕ, additivityDefect P k ≤ C * ρ ^ k := fun k => by
    have h1 := (h P hP k).1
    rwa [e3] at h1
  have hcauchy : ∀ n m : ℕ, n ≤ m → ∀ p ∈ originBall d 1,
      euclideanSq ((averagedDualMatrix P (triadicCube d m)).mulVec p -
        (averagedDualMatrix P (triadicCube d n)).mulVec p) ≤ K * ρ ^ n := by
    intro n m hnm p hp
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have h1 := propIter_averagedDualMatrix_sub_le hP hΛ n r hp
    have h2 : ∑ k ∈ Finset.Ico n (n + r), additivityDefect P k ≤
        C * (ρ ^ n * (1 / (1 - ρ))) := by
      calc ∑ k ∈ Finset.Ico n (n + r), additivityDefect P k ≤
            ∑ k ∈ Finset.Ico n (n + r), C * ρ ^ k := Finset.sum_le_sum fun k _ => hτ k
        _ = C * ∑ k ∈ Finset.Ico n (n + r), ρ ^ k := by rw [Finset.mul_sum]
        _ ≤ C * (ρ ^ n * (1 / (1 - ρ))) :=
            mul_le_mul_of_nonneg_left (propIter_sum_Ico_pow_le hρ0 hρ1 n r) hC
    have h3 := mul_le_mul_of_nonneg_left h2 hΛ4
    have h4 : 0 ≤ C * ρ ^ n := mul_nonneg hC (pow_nonneg hρ0 n)
    have e4 : K * ρ ^ n = C * ρ ^ n + 2 * Λ ^ 4 * (C * (ρ ^ n * (1 / (1 - ρ)))) := by
      rw [hKdef]; ring
    linarith
  have hb : Tendsto (fun n : ℕ => K * ρ ^ n) atTop (𝓝 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul K
    rwa [mul_zero] at h1
  obtain ⟨A, hA⟩ := propIter_mat_limit (M := fun m => averagedDualMatrix P (triadicCube d m))
    hb hcauchy
  have h3 : ∀ n : ℕ, 0 ≤ (3 : ℝ) ^ (-((n : ℝ) * α)) := fun n =>
    Real.rpow_nonneg (by norm_num) _
  refine ⟨fun n => ?_, fun n => ?_, fun n m hnm p hp => ?_, A, fun n p hp => ?_⟩
  · exact (h P hP n).1.trans (mul_le_mul_of_nonneg_right hCK (h3 n))
  · exact (h P hP n).2.trans (mul_le_mul_of_nonneg_right hCK (h3 n))
  · rw [e3]; exact hcauchy n m hnm p hp
  · rw [e3]; exact hA n p hp

/-! ## (2.63) -/

/-- **(2.63)** (AKM 4774-4778): for every `Λ ≥ 1` there are `α(d, Λ) > 0` and `C(d, Λ) < ∞` such
that, for every law satisfying (0.10)–(0.11), the matrix `â` of AKM 4768-4772 satisfies
`|â p - ā_n p|² ≤ C 3^{-nα}` and `E[J(□_n, p, â p)] ≤ C 3^{-nα}` for every `p ∈ B₁` and `n`.
"The previous inequality, (2.46) and (2.56)": `E[J(□_n, p, â p)] ≤ E[J(□_n, p, ā_n p)] +
½|â p - ā_n p|² ≤ E_n + ½ C 3^{-nα}`. -/
theorem propIter_estimate_2_63 [NeZero d] :
    ∀ Λ : ℝ, 1 ≤ Λ → ∃ α C : ℝ, 0 < α ∧ 0 ≤ C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∃ A : Mat d, (∀ n : ℕ, ∀ p ∈ originBall d 1,
          euclideanSq (A.mulVec p - (averagedDualMatrix P (triadicCube d n)).mulVec p) ≤
            C * (3 : ℝ) ^ (-((n : ℝ) * α))) ∧
          ∀ n : ℕ, ∀ p ∈ originBall d 1,
            ∫ a, dualityDefect a (triadicCube d n) p (A.mulVec p) ∂P ≤
              C * (3 : ℝ) ^ (-((n : ℝ) * α)) := by
  intro Λ hΛ
  obtain ⟨α, C, hα, hC, h⟩ := propIter_limit_matrix (d := d) Λ hΛ
  refine ⟨α, 2 * C, hα, by linarith, fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨-, hE, -, A, hA⟩ := h P hP
  have h3 : ∀ n : ℕ, 0 ≤ C * (3 : ℝ) ^ (-((n : ℝ) * α)) := fun n =>
    mul_nonneg hC (Real.rpow_nonneg (by norm_num) _)
  refine ⟨A, fun n p hp => (hA n p hp).trans (by linarith [h3 n]), fun n p hp => ?_⟩
  have hUo := isOpen_triadicCube' (d := d) n
  have hUb := isBounded_triadicCube (d := d) n
  have hUc := convex_triadicCube (d := d) n
  have hne := triadicCube_nonempty (d := d) n
  -- (2.46)
  have hb := (integral_dualityDefect_bounds (P := P) hΛ hUo hUb hUc hne p (A.mulVec p)).2
  -- `E[J(□_n, p, ā_n p)] ≤ E_n`
  have hQ : ∫ a, dualityDefect a (triadicCube d n) p
      ((averagedDualMatrix P (triadicCube d n)).mulVec p) ∂P ≤ propIterE P n := by
    unfold propIterE
    have hbdd : BddAbove (Set.range fun x : originBall d 1 =>
        ∫ a, dualityDefect a (triadicCube d n) x
          ((averagedDualMatrix P (triadicCube d n)).mulVec x) ∂P) := by
      refine ⟨(1 / 2 : ℝ) * Λ + 3 / 2, ?_⟩
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      have h0 : (0 : Vec d) ∈ originBall d 1 := zero_mem_originBall
      have hl := (integral_dualityDefect_bounds (P := P) hΛ hUo hUb hUc hne x 0).1
      have hm := integral_mono
        (integrable_dualityDefect (P := P) (zero_le_one.trans hΛ) hUo hUb hUc hne hx h0)
        (integrable_const ((1 / 2 : ℝ) * Λ + 3 / 2)) fun a =>
          (dualityDefect_le_of_mem_originBall a hUo hUb hUc hne hx h0).2
      rw [integral_const, probReal_univ, one_smul] at hm
      exact hl.trans hm
    exact le_ciSup hbdd (⟨p, hp⟩ : originBall d 1)
  have hd := hA n p hp
  linarith [hE n, h3 n]

end QSH
