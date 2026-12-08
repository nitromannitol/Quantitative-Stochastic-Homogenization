import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38AllK
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38RoundIII

/-!
# Theorem 3.8 for every `k` at every centre: the rounding steps

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 3.3, Theorem 3.8 with Remark 3.13, for every `k`: the deterministic steps of
`Theorem38Round.lean` and `Theorem38RoundIII.lean` with the degree `1` replaced by `k`. The rounding
step for `(i)_k` and `(ii)_k` (`scalarRms_ball_round_le_of_deg`), the doubling estimate for `A_k`
(`scalarRms_growth_of_close_of_deg`) and the comparison of centres for `(iii)_k`
(`scalarRms_iii_round_of_deg`). They are used in `Theorem38AllKAt.lean`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The rounding step for `(i)_k` and `(ii)_k`: an estimate of the form `‖u - p‖ ≤ C ρ^{-δ} ‖p‖`
on `B_{R+c}(v)` gives the same estimate on `B_R(x)` with the constant `K C`, for `|x - v| ≤ c ≤ R`.
-/
theorem scalarRms_ball_round_le_of_deg (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a : CoefficientField d Λ}
    {A : Mat d} {u p : Vec d → ℝ} {x v : Vec d} {c R δ C : ℝ}, u ∈ solutionGrowthSpace a k →
    p ∈ harmonicPolys A k → 0 ≤ δ → 0 ≤ C → euclideanNorm (x - v) ≤ c → c ≤ R → 0 < R →
    scalarRms volume (ball v (R + c)) (fun y => u y - p y) ≤
      C * (R + c) ^ (-δ) * scalarRms volume (ball v (R + c)) p →
    scalarRms volume (ball x R) (fun y => u y - p y) ≤
      K * C * R ^ (-δ) * scalarRms volume (ball x R) p := by
  obtain ⟨C₁, hC₁, hgr⟩ := scalarRms_poly_growth (d := d) k
  refine ⟨2 ^ d * (3 ^ k * C₁), by positivity, ?_⟩
  intro a A u p x v c R δ C hu hp hδ hC hxv hcR hR0 h
  have hc0 : 0 ≤ c := (euclideanNorm_nonneg _).trans hxv
  have hρR : R ≤ R + c := by linarith
  have hρ0 : 0 < R + c := by linarith
  have hmemU : MemLp (fun y => u y - p y) 2 (volume.restrict (ball v (R + c))) :=
    (memLp_ball_of_mem_solutionGrowthSpace hu v _).sub (memLp_ball_of_mem_harmonicPolys hp v _)
  have S1 := scalarRms_ball_le_of_subset hR0
    (ball_subset_ball_add_of_euclideanNorm_le (R := R) hxv) hmemU
  have hvx : euclideanNorm (v - x) ≤ c := by rwa [euclideanNorm_sub_comm]
  have S3 := scalarRms_ball_le_of_subset hρ0
    (ball_subset_ball_add_of_euclideanNorm_le (R := R + c) hvx)
    (memLp_ball_of_mem_harmonicPolys hp x (R + c + c))
  obtain ⟨⟨Pq, hdeg, hPq⟩, -⟩ := comp_add_mem_harmonicPolys hp x
  have hq : ∀ r, scalarRms volume (ball x r) p =
      scalarRms volume (ball 0 r) (fun y => MvPolynomial.eval y Pq) := fun r => by
    rw [← scalarRms_translate_ball x r p]
    congr 1
    funext y
    exact hPq y
  have S4 := hgr Pq hdeg R (R + c + c) hR0 (by linarith)
  rw [← hq, ← hq] at S4
  set N := scalarRms volume (ball x R) p with hN
  have hN0 : 0 ≤ N := scalarRms_nonneg _ _
  set M := scalarRms volume (ball v (R + c)) p with hM
  have hM0 : 0 ≤ M := scalarRms_nonneg _ _
  have h2 : (0 : ℝ) ≤ 2 ^ d := by positivity
  have a1 : Real.sqrt ((R + c) ^ d / R ^ d) ≤ Real.sqrt (2 ^ d) := by
    refine Real.sqrt_le_sqrt ?_
    rw [← div_pow]
    exact pow_le_pow_left₀ (div_nonneg hρ0.le hR0.le)
      ((div_le_iff₀ hR0).2 (by linarith)) d
  have a2 : Real.sqrt ((R + c + c) ^ d / (R + c) ^ d) ≤ Real.sqrt (2 ^ d) := by
    refine Real.sqrt_le_sqrt ?_
    rw [← div_pow]
    exact pow_le_pow_left₀ (div_nonneg (by linarith) hρ0.le)
      ((div_le_iff₀ hρ0).2 (by linarith)) d
  have a3 : ((R + c + c) / R) ^ k ≤ 3 ^ k :=
    pow_le_pow_left₀ (div_nonneg (by linarith) hR0.le) ((div_le_iff₀ hR0).2 (by linarith)) k
  have a4 : (R + c) ^ (-δ) ≤ R ^ (-δ) := Real.rpow_le_rpow_of_nonpos hR0 hρR (by linarith)
  have hs : Real.sqrt (2 ^ d) * Real.sqrt (2 ^ d) = 2 ^ d := Real.mul_self_sqrt h2
  have hsq0 : 0 ≤ Real.sqrt (2 ^ d) := Real.sqrt_nonneg _
  have hM1 : M ≤ Real.sqrt (2 ^ d) * (C₁ * 3 ^ k * N) := by
    refine S3.trans ?_
    refine mul_le_mul a2 (S4.trans ?_) (scalarRms_nonneg _ _) hsq0
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a3 hC₁) hN0
  have hrp0 : 0 ≤ R ^ (-δ) := (Real.rpow_pos_of_pos hR0 _).le
  calc scalarRms volume (ball x R) (fun y => u y - p y)
      ≤ Real.sqrt ((R + c) ^ d / R ^ d) * (C * (R + c) ^ (-δ) * M) := S1.trans
        (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
    _ ≤ Real.sqrt (2 ^ d) * (C * R ^ (-δ) * (Real.sqrt (2 ^ d) * (C₁ * 3 ^ k * N))) := by
        refine mul_le_mul a1 ?_ (mul_nonneg (mul_nonneg hC (Real.rpow_pos_of_pos hρ0 _).le) hM0)
          hsq0
        exact mul_le_mul (mul_le_mul_of_nonneg_left a4 hC) hM1 hM0 (mul_nonneg hC hrp0)
    _ = (Real.sqrt (2 ^ d) * Real.sqrt (2 ^ d)) * (C * R ^ (-δ) * (C₁ * 3 ^ k * N)) := by ring
    _ = 2 ^ d * (3 ^ k * C₁) * C * R ^ (-δ) * N := by rw [hs]; ring

/-- **Doubling for `A_k`**: if `φ ∈ A_k` is `(i)_k`-close to some `q ∈ Ā_k` on all balls `B_t`,
`t ≥ ρ`, with `C₀ ρ^{-δ} ≤ 1/2`, then `‖φ‖_{L̲²(B_s)} ≤ K (s/ρ)^k ‖φ‖_{L̲²(B_ρ)}` for `s ≥ ρ`. -/
theorem scalarRms_growth_of_close_of_deg (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {a : CoefficientField d Λ} {A : Mat d} {φ q : Vec d → ℝ} {δ C₀ ρ s : ℝ},
    φ ∈ solutionGrowthSpace a k → q ∈ harmonicPolys A k →
    0 ≤ δ → 0 ≤ C₀ → C₀ * ρ ^ (-δ) ≤ 1 / 2 → 0 < ρ → ρ ≤ s →
    (∀ t : ℝ, ρ ≤ t → scalarRms volume (ball 0 t) (fun y => φ y - q y) ≤
      C₀ * t ^ (-δ) * scalarRms volume (ball 0 t) q) →
    scalarRms volume (ball 0 s) φ ≤ K * (s / ρ) ^ k * scalarRms volume (ball 0 ρ) φ := by
  obtain ⟨C₁, hC₁, hgr⟩ := scalarRms_poly_growth (d := d) k
  refine ⟨3 * C₁, by positivity, ?_⟩
  intro a A φ q δ C₀ ρ s hφ hq hδ hC₀ hρ2 hρ hρs hcl
  have hmφ : ∀ t, MemLp φ 2 (volume.restrict (ball (0 : Vec d) t)) := fun t =>
    memLp_ball_of_mem_solutionGrowthSpace hφ 0 t
  have hmq : ∀ t, MemLp q 2 (volume.restrict (ball (0 : Vec d) t)) := fun t =>
    memLp_ball_of_mem_harmonicPolys hq 0 t
  have hmd : ∀ t, MemLp (fun y => φ y - q y) 2 (volume.restrict (ball (0 : Vec d) t)) :=
    fun t => (hmφ t).sub (hmq t)
  have hs2 : C₀ * s ^ (-δ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hρ hρs (by linarith)) hC₀).trans hρ2
  have hN : ∀ t, 0 ≤ scalarRms volume (ball (0 : Vec d) t) q := fun t => scalarRms_nonneg _ _
  have T1 : scalarRms volume (ball 0 s) φ ≤
      scalarRms volume (ball 0 s) (fun y => φ y - q y) + scalarRms volume (ball 0 s) q := by
    have := scalarRms_add_le (hmd s) (hmq s)
    simpa using this
  have T2 : scalarRms volume (ball 0 ρ) q ≤
      scalarRms volume (ball 0 ρ) φ + scalarRms volume (ball 0 ρ) (fun y => φ y - q y) := by
    have := scalarRms_sub_le (hmφ ρ) (hmd ρ)
    simpa using this
  have D1' : scalarRms volume (ball 0 s) (fun y => φ y - q y) ≤
      1 / 2 * scalarRms volume (ball 0 s) q :=
    (hcl s hρs).trans (mul_le_mul_of_nonneg_right hs2 (hN s))
  have D2' : scalarRms volume (ball 0 ρ) (fun y => φ y - q y) ≤
      1 / 2 * scalarRms volume (ball 0 ρ) q :=
    (hcl ρ le_rfl).trans (mul_le_mul_of_nonneg_right hρ2 (hN ρ))
  obtain ⟨⟨Pq, hdeg, hPq⟩, -⟩ := hq
  have hqe : q = fun x => MvPolynomial.eval x Pq := funext hPq
  have G := hgr Pq hdeg ρ s hρ hρs
  rw [← hqe] at G
  have hw : 0 ≤ C₁ * (s / ρ) ^ k :=
    mul_nonneg hC₁ (pow_nonneg (div_nonneg (hρ.le.trans hρs) hρ.le) _)
  have hq2 : scalarRms volume (ball 0 ρ) q ≤ 2 * scalarRms volume (ball 0 ρ) φ := by linarith
  have := mul_le_mul_of_nonneg_left hq2 hw
  nlinarith [scalarRms_nonneg (ball (0 : Vec d) ρ) φ]

/-- Translating back an element of `A_k` for `T_v a` gives an element of `A_k` for `a`. -/
theorem comp_neg_add_mem_solutionGrowthSpace_translate {a : CoefficientField d Λ} {v : Vec d}
    {k : ℕ} {u' : Vec d → ℝ} (h : u' ∈ solutionGrowthSpace (translate v a) k) :
    (fun y => u' (-v + y)) ∈ solutionGrowthSpace a k := by
  refine (comp_add_mem_solutionGrowthSpace_iff a k v _).1 ?_
  convert h using 2
  simp

/-- The volume factor `√(t^d / r^d) ≤ √(2^d)` for `0 ≤ t ≤ 2r`. -/
private theorem sqrt_pow_div_le_two_k {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht : t ≤ 2 * r) :
    Real.sqrt (t ^ d / r ^ d) ≤ Real.sqrt (2 ^ d) := by
  refine Real.sqrt_le_sqrt ?_
  rw [← div_pow]
  exact pow_le_pow_left₀ (div_nonneg ht0 hr.le) ((div_le_iff₀ hr).2 (by linarith)) d

/-- `C ρ^{-δ} ≤ 1/2` as soon as `ρ ≥ (2C)^{1/δ}`. -/
theorem mul_rpow_neg_le_half_of_le {C δ ρ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hρ : (2 * C) ^ δ⁻¹ ≤ ρ) (hρ0 : 0 < ρ) : C * ρ ^ (-δ) ≤ 1 / 2 := by
  have h1 : 2 * C ≤ ρ ^ δ := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hρ hδ.le
    rwa [Real.rpow_inv_rpow (by linarith) hδ.ne'] at this
  have hp : 0 < ρ ^ δ := Real.rpow_pos_of_pos hρ0 δ
  rw [Real.rpow_neg hρ0.le, ← div_eq_mul_inv, div_le_iff₀ hp]
  linarith

/-- `B_{R-c}(v) ⊆ B_R(x)` for `|x - v| ≤ c`. -/
theorem ball_sub_subset_ball_of_euclideanNorm_le {x v : Vec d} {c R : ℝ}
    (h : euclideanNorm (x - v) ≤ c) :
    ball v (R - c) ⊆ ball x R := by
  have hvx : euclideanNorm (v - x) ≤ c := by rwa [euclideanNorm_sub_comm]
  simpa using ball_subset_ball_add_of_euclideanNorm_le (R := R - c) hvx

private theorem ball_subset_ball_of_le_k {x : Vec d} {r R : ℝ} (h : r ≤ R) :
    ball x r ⊆ ball x R := fun y (hy : euclideanNorm (y - x) < r) =>
  show euclideanNorm (y - x) < R from lt_of_lt_of_le hy h

/-- `4^{k+1} = 2^{k+1} 2^{k+1}`, `1 ≤ 2^{k+1}` and `2^k ≤ 2^{k+1}`. -/
private theorem four_pow_succ_facts (k : ℕ) :
    (4 : ℝ) ^ (k + 1) = 2 ^ (k + 1) * 2 ^ (k + 1) ∧ (1 : ℝ) ≤ 2 ^ (k + 1) ∧
      (2 : ℝ) ^ k ≤ 2 ^ (k + 1) := by
  refine ⟨by rw [← mul_pow]; norm_num, one_le_pow₀ (by norm_num), ?_⟩
  exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)

/-- The case `r + c ≤ R - c` of `scalarRms_iii_round_of_deg`: the estimate at the centre `v`. -/
private theorem scalarRms_iii_round_near {k : ℕ} {K₀ : ℝ} (hK₀ : 0 ≤ K₀) {a : CoefficientField d Λ}
    {u φ : Vec d → ℝ} {x v : Vec d} {c R r C₃ X₃ : ℝ} (hu : IsSolutionBallAt a x R u)
    (hφ : φ ∈ solutionGrowthSpace (translate v a) k) (hC₃ : 0 ≤ C₃) (hc : 0 < c)
    (hxv : euclideanNorm (x - v) ≤ c) (h4c : 4 * c ≤ r)
    (hiii : ∀ t : ℝ, X₃ ≤ t → t ≤ R - c →
      scalarRms volume (ball 0 t) (fun y => u (v + y) - φ y) ≤
        C₃ * (t / (R - c)) ^ (k + 1) * scalarRms volume (ball 0 (R - c)) (fun y => u (v + y)))
    (hX₃r : X₃ ≤ r) (h1 : r + c ≤ R - c) :
    scalarRms volume (ball x r) (fun y => u y - φ (-v + y)) ≤
      2 ^ d * 4 ^ (k + 1) * (1 + K₀) * (1 + C₃) * (r / R) ^ (k + 1) *
        scalarRms volume (ball x R) u := by
  have hsubρ : ball v (R - c) ⊆ ball x R := ball_sub_subset_ball_of_euclideanNorm_le hxv
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = R - c := ⟨_, rfl⟩
  rw [← hρdef] at hiii hsubρ h1
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hRρ : R ≤ 2 * ρ := by linarith
  have huR : MemLp u 2 (volume.restrict (ball x R)) := hu.1
  set N := scalarRms volume (ball x R) u with hNdef
  have hN0 : 0 ≤ N := scalarRms_nonneg _ _
  set E := (r / R) ^ (k + 1) with hEdef
  have hE0 : 0 ≤ E := pow_nonneg (div_nonneg hr0.le hR0.le) _
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hS0 : 0 ≤ Real.sqrt (2 ^ d) := Real.sqrt_nonneg _
  have hSS : Real.sqrt (2 ^ d) * Real.sqrt (2 ^ d) = 2 ^ d := Real.mul_self_sqrt (by linarith)
  have hS1 : 1 ≤ Real.sqrt (2 ^ d) := by nlinarith
  have hUρ : scalarRms volume (ball 0 ρ) (fun y => u (v + y)) ≤ Real.sqrt (2 ^ d) * N := by
    rw [scalarRms_translate_ball]
    exact (scalarRms_ball_le_of_subset hρ0 hsubρ huR).trans
      (mul_le_mul_of_nonneg_right (sqrt_pow_div_le_two_k hρ0 hR0.le hRρ) hN0)
  have hM0 : 0 ≤ scalarRms volume (ball 0 ρ) (fun y => u (v + y)) := scalarRms_nonneg _ _
  have hψ : (fun y => φ (-v + y)) ∈ solutionGrowthSpace a k :=
    comp_neg_add_mem_solutionGrowthSpace_translate hφ
  have hsub : ball x r ⊆ ball v (r + c) := ball_subset_ball_add_of_euclideanNorm_le hxv
  have hfin : ∀ B : ℝ, 0 ≤ B → B ≤ 4 ^ (k + 1) * (1 + K₀) * (1 + C₃) →
      B * (2 ^ d * (E * N)) ≤ 2 ^ d * 4 ^ (k + 1) * (1 + K₀) * (1 + C₃) * E * N :=
    fun B _ hB => by
      have := mul_le_mul_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ 2 ^ d * (E * N))
      linarith
  have eT : scalarRms volume (ball 0 (r + c)) (fun y => u (v + y) - φ y) =
      scalarRms volume (ball v (r + c)) (fun y => u y - φ (-v + y)) := by
    rw [← scalarRms_translate_ball v (r + c)]
    congr 1
    funext y
    simp
  have hmem : MemLp (fun y => u y - φ (-v + y)) 2 (volume.restrict (ball v (r + c))) :=
    ((hu.mono ((ball_subset_ball_of_le_k h1).trans hsubρ)).1).sub
      (memLp_ball_of_mem_solutionGrowthSpace hψ v _)
  have S1 := scalarRms_ball_le_of_subset hr0 hsub hmem
  have I := hiii (r + c) (by linarith [hX₃r]) h1
  rw [eT] at I
  have a1 : Real.sqrt ((r + c) ^ d / r ^ d) ≤ Real.sqrt (2 ^ d) :=
    sqrt_pow_div_le_two_k hr0 (by linarith) (by linarith)
  have a2 : ((r + c) / ρ) ^ (k + 1) ≤ 4 ^ (k + 1) * E := by
    have h0 : 0 ≤ (r + c) / ρ := div_nonneg (by linarith) hρ0.le
    have h3 : (r + c) / ρ ≤ 4 * (r / R) := by
      have e : 4 * (r / R) * ρ = 4 * r * ρ / R := by ring
      rw [div_le_iff₀ hρ0, e, le_div_iff₀ hR0]
      nlinarith
    have := pow_le_pow_left₀ h0 h3 (k + 1)
    rwa [mul_pow] at this
  have b2 : C₃ * ((r + c) / ρ) ^ (k + 1) * scalarRms volume (ball 0 ρ) (fun y => u (v + y)) ≤
      C₃ * (4 ^ (k + 1) * E) * (Real.sqrt (2 ^ d) * N) :=
    mul_le_mul (mul_le_mul_of_nonneg_left a2 hC₃) hUρ hM0 (by positivity)
  calc scalarRms volume (ball x r) (fun y => u y - φ (-v + y))
      ≤ Real.sqrt (2 ^ d) * (C₃ * (4 ^ (k + 1) * E) * (Real.sqrt (2 ^ d) * N)) :=
        S1.trans (mul_le_mul a1 (I.trans b2) (scalarRms_nonneg _ _) hS0)
    _ = (4 ^ (k + 1) * C₃) * (2 ^ d * (E * N)) := by
        linear_combination (4 ^ (k + 1) * C₃ * E * N) * hSS
    _ ≤ _ := by
        refine hfin _ (by positivity) ?_
        have hC' : C₃ ≤ (1 + K₀) * (1 + C₃) := by
          nlinarith [mul_nonneg hK₀ (by linarith : (0 : ℝ) ≤ 1 + C₃)]
        have := mul_le_mul_of_nonneg_left hC' (pow_pos (by norm_num : (0 : ℝ) < 4) (k + 1)).le
        linarith

/-- The case `r + c > R - c` of `scalarRms_iii_round_of_deg`: `r ≥ R/2`, the triangle inequality
and the doubling estimate. -/
private theorem scalarRms_iii_round_far {k : ℕ} {K₀ : ℝ} (hK₀ : 0 ≤ K₀) {a : CoefficientField d Λ}
    {u φ : Vec d → ℝ} {x v : Vec d} {c R r C₃ X₃ : ℝ} (hu : IsSolutionBallAt a x R u)
    (hφ : φ ∈ solutionGrowthSpace (translate v a) k) (hC₃ : 0 ≤ C₃) (hc : 0 < c)
    (hxv : euclideanNorm (x - v) ≤ c) (h4c : 4 * c ≤ r) (hrR : r ≤ R)
    (hX₃ρ : X₃ ≤ R - c)
    (hiii : ∀ t : ℝ, X₃ ≤ t → t ≤ R - c →
      scalarRms volume (ball 0 t) (fun y => u (v + y) - φ y) ≤
        C₃ * (t / (R - c)) ^ (k + 1) * scalarRms volume (ball 0 (R - c)) (fun y => u (v + y)))
    (h1 : R - c < r + c)
    (G : scalarRms volume (ball 0 (r + c)) φ ≤
      K₀ * ((r + c) / (R - c)) ^ k * scalarRms volume (ball 0 (R - c)) φ) :
    scalarRms volume (ball x r) (fun y => u y - φ (-v + y)) ≤
      2 ^ d * 4 ^ (k + 1) * (1 + K₀) * (1 + C₃) * (r / R) ^ (k + 1) *
        scalarRms volume (ball x R) u := by
  obtain ⟨h4, hF1, hGF⟩ := four_pow_succ_facts k
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ, F = 2 ^ (k + 1) := ⟨_, rfl⟩
  rw [← hFdef] at h4 hF1 hGF
  have hsubρ : ball v (R - c) ⊆ ball x R := ball_sub_subset_ball_of_euclideanNorm_le hxv
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = R - c := ⟨_, rfl⟩
  rw [← hρdef] at hX₃ρ hiii hsubρ h1 G
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hRρ : R ≤ 2 * ρ := by linarith
  have huR : MemLp u 2 (volume.restrict (ball x R)) := hu.1
  set N := scalarRms volume (ball x R) u with hNdef
  have hN0 : 0 ≤ N := scalarRms_nonneg _ _
  set E := (r / R) ^ (k + 1) with hEdef
  have hE0 : 0 ≤ E := pow_nonneg (div_nonneg hr0.le hR0.le) _
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hS0 : 0 ≤ Real.sqrt (2 ^ d) := Real.sqrt_nonneg _
  have hSS : Real.sqrt (2 ^ d) * Real.sqrt (2 ^ d) = 2 ^ d := Real.mul_self_sqrt (by linarith)
  have hS1 : 1 ≤ Real.sqrt (2 ^ d) := by nlinarith
  have hUρ : scalarRms volume (ball 0 ρ) (fun y => u (v + y)) ≤ Real.sqrt (2 ^ d) * N := by
    rw [scalarRms_translate_ball]
    exact (scalarRms_ball_le_of_subset hρ0 hsubρ huR).trans
      (mul_le_mul_of_nonneg_right (sqrt_pow_div_le_two_k hρ0 hR0.le hRρ) hN0)
  have hM0 : 0 ≤ scalarRms volume (ball 0 ρ) (fun y => u (v + y)) := scalarRms_nonneg _ _
  have hψ : (fun y => φ (-v + y)) ∈ solutionGrowthSpace a k :=
    comp_neg_add_mem_solutionGrowthSpace_translate hφ
  have hsub : ball x r ⊆ ball v (r + c) := ball_subset_ball_add_of_euclideanNorm_le hxv
  have hfin : ∀ B : ℝ, 0 ≤ B → B ≤ 4 ^ (k + 1) * (1 + K₀) * (1 + C₃) →
      B * (2 ^ d * (E * N)) ≤ 2 ^ d * 4 ^ (k + 1) * (1 + K₀) * (1 + C₃) * E * N :=
    fun B _ hB => by
      have := mul_le_mul_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ 2 ^ d * (E * N))
      linarith
  have hr2 : R ≤ 2 * r := by linarith
  have hsubR : ball x r ⊆ ball x R := ball_subset_ball_of_le_k hrR
  have T := scalarRms_sub_le ((hu.mono hsubR).1) (memLp_ball_of_mem_solutionGrowthSpace hψ x r)
  have A1 : scalarRms volume (ball x r) u ≤ Real.sqrt (2 ^ d) * N :=
    (scalarRms_ball_le_of_subset hr0 hsubR huR).trans
      (mul_le_mul_of_nonneg_right (sqrt_pow_div_le_two_k hr0 hR0.le hr2) hN0)
  have eφ : scalarRms volume (ball v (r + c)) (fun y => φ (-v + y)) =
      scalarRms volume (ball 0 (r + c)) φ := by
    rw [← scalarRms_translate_ball v (r + c)]
    congr 1
    funext y
    simp
  have A2 : scalarRms volume (ball x r) (fun y => φ (-v + y)) ≤
      Real.sqrt (2 ^ d) * scalarRms volume (ball 0 (r + c)) φ := by
    rw [← eφ]
    exact (scalarRms_ball_le_of_subset hr0 hsub
      (memLp_ball_of_mem_solutionGrowthSpace hψ v _)).trans
      (mul_le_mul_of_nonneg_right (sqrt_pow_div_le_two_k hr0 (by linarith) (by linarith))
        (scalarRms_nonneg _ _))
  have a3 : ((r + c) / ρ) ^ k ≤ 2 ^ k :=
    pow_le_pow_left₀ (div_nonneg (by linarith) hρ0.le) ((div_le_iff₀ hρ0).2 (by linarith)) k
  have hmU : MemLp (fun y => u (v + y)) 2 (volume.restrict (ball 0 ρ)) :=
    ((isSolutionBall_translate_iff a v ρ u).2 (hu.mono hsubρ)).1
  have hmD : MemLp (fun y => u (v + y) - φ y) 2 (volume.restrict (ball 0 ρ)) :=
    hmU.sub (memLp_ball_of_mem_solutionGrowthSpace hφ 0 ρ)
  have B := scalarRms_sub_le hmU hmD
  have e : (fun y => u (v + y) - (u (v + y) - φ y)) = φ := funext fun y => by ring
  rw [e] at B
  have I := hiii ρ hX₃ρ le_rfl
  rw [div_self hρ0.ne', one_pow, mul_one] at I
  have B' : scalarRms volume (ball 0 ρ) φ ≤
      (1 + C₃) * scalarRms volume (ball 0 ρ) (fun y => u (v + y)) := by linarith
  have hΦ := scalarRms_nonneg (ball (0 : Vec d) ρ) φ
  have hφ2 : scalarRms volume (ball 0 (r + c)) φ ≤
      K₀ * 2 ^ k * ((1 + C₃) * (Real.sqrt (2 ^ d) * N)) :=
    G.trans (mul_le_mul (mul_le_mul_of_nonneg_left a3 hK₀)
      (B'.trans (mul_le_mul_of_nonneg_left hUρ (by linarith))) hΦ (by positivity))
  have hS2 : Real.sqrt (2 ^ d) ≤ 2 ^ d := by nlinarith
  have hrq : 1 ≤ F * E := by
    have hh : 1 / 2 ≤ r / R := by rw [le_div_iff₀ hR0]; linarith
    have := pow_le_pow_left₀ (by norm_num) hh (k + 1)
    rw [hFdef, hEdef, ← mul_pow]
    calc (1 : ℝ) = (2 * (1 / 2)) ^ (k + 1) := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hP0 : 0 ≤ (1 + K₀ * 2 ^ k * (1 + C₃)) * (2 ^ d * N) := by positivity
  calc scalarRms volume (ball x r) (fun y => u y - φ (-v + y))
      ≤ scalarRms volume (ball x r) u + scalarRms volume (ball x r) (fun y => φ (-v + y)) := T
    _ ≤ Real.sqrt (2 ^ d) * N + Real.sqrt (2 ^ d) *
          (K₀ * 2 ^ k * ((1 + C₃) * (Real.sqrt (2 ^ d) * N))) :=
        add_le_add A1 (A2.trans (mul_le_mul_of_nonneg_left hφ2 hS0))
    _ = Real.sqrt (2 ^ d) * N + K₀ * 2 ^ k * (1 + C₃) * (2 ^ d * N) := by
        linear_combination (K₀ * 2 ^ k * (1 + C₃) * N) * hSS
    _ ≤ 2 ^ d * N + K₀ * 2 ^ k * (1 + C₃) * (2 ^ d * N) := by gcongr
    _ = (1 + K₀ * 2 ^ k * (1 + C₃)) * (2 ^ d * N) := by ring
    _ ≤ (F * E) * ((1 + K₀ * 2 ^ k * (1 + C₃)) * (2 ^ d * N)) := le_mul_of_one_le_left hP0 hrq
    _ = (F * (1 + K₀ * 2 ^ k * (1 + C₃))) * (2 ^ d * (E * N)) := by ring
    _ ≤ _ := by
        have hC1 : 0 ≤ 1 + C₃ := by linarith
        have hB0 : 0 ≤ F * (1 + K₀ * 2 ^ k * (1 + C₃)) :=
          mul_nonneg (by linarith) (by positivity)
        have hB : F * (1 + K₀ * 2 ^ k * (1 + C₃)) ≤ 4 ^ (k + 1) * (1 + K₀) * (1 + C₃) := by
          rw [h4]
          have e1a : F ≤ F * F := le_mul_of_one_le_right (by linarith) hF1
          have e1 : F * F ≤ F * F * (1 + C₃) :=
            le_mul_of_one_le_right (mul_nonneg (by linarith) (by linarith)) (by linarith)
          have e2 : F * (K₀ * 2 ^ k * (1 + C₃)) ≤ F * (K₀ * F * (1 + C₃)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hGF hK₀) hC1) (by linarith)
          linarith
        exact hfin _ hB0 hB

/-- **Comparison of centres for `(iii)_k`.** Let `|x - v| ≤ c`, `ρ = R - c`, and let `u` solve the
equation in `B_R(x)`. Suppose `φ ∈ A_k(T_v a)` approximates `u(v + ·)` on the balls `B_t`,
`X₃ ≤ t ≤ ρ`, as in `(iii)_k`, and is `(i)_k`-close to some `q ∈ Ā_k` on all `B_t`, `t ≥ ρ`, with
`C₀ ρ^{-δ} ≤ 1/2`. Then `φ(-v + ·)` approximates `u` on the balls `B_r(x)`, `max(X₃, 4c) ≤ r ≤ R`.
If `r + c ≤ ρ`, then `B_r(x) ⊆ B_{r+c}(v)` and the estimate at `v` applies; otherwise `r ≥ R/2` and
the triangle inequality with the doubling estimate `scalarRms_growth_of_close_of_deg` suffices. -/
theorem scalarRms_iii_round_of_deg (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a : CoefficientField d Λ}
    {A : Mat d} {u φ q : Vec d → ℝ} {x v : Vec d} {c R r δ C₀ C₃ X₃ : ℝ},
    IsSolutionBallAt a x R u → φ ∈ solutionGrowthSpace (translate v a) k →
    q ∈ harmonicPolys A k → 0 ≤ δ → 0 ≤ C₀ → 0 ≤ C₃ → C₀ * (R - c) ^ (-δ) ≤ 1 / 2 →
    0 < c → euclideanNorm (x - v) ≤ c → 4 * c ≤ r → r ≤ R → X₃ ≤ r → X₃ ≤ R - c →
    (∀ t : ℝ, R - c ≤ t → scalarRms volume (ball 0 t) (fun y => φ y - q y) ≤
      C₀ * t ^ (-δ) * scalarRms volume (ball 0 t) q) →
    (∀ t : ℝ, X₃ ≤ t → t ≤ R - c →
      scalarRms volume (ball 0 t) (fun y => u (v + y) - φ y) ≤
        C₃ * (t / (R - c)) ^ (k + 1) * scalarRms volume (ball 0 (R - c)) (fun y => u (v + y))) →
    scalarRms volume (ball x r) (fun y => u y - φ (-v + y)) ≤
      K * (1 + C₃) * (r / R) ^ (k + 1) * scalarRms volume (ball x R) u := by
  obtain ⟨K₀, hK₀, hgrowth⟩ := scalarRms_growth_of_close_of_deg (d := d) (Λ := Λ) k
  refine ⟨2 ^ d * 4 ^ (k + 1) * (1 + K₀), by positivity, ?_⟩
  intro a A u φ q x v c R r δ C₀ C₃ X₃ hu hφ hq hδ hC₀ hC₃ hsmall hc hxv h4c hrR hX₃r hX₃ρ
    hcl hiii
  by_cases h1 : r + c ≤ R - c
  · exact scalarRms_iii_round_near hK₀ hu hφ hC₃ hc hxv h4c hiii hX₃r h1
  · have h1' : R - c < r + c := not_le.mp h1
    have hρ0 : 0 < R - c := by linarith
    exact scalarRms_iii_round_far hK₀ hu hφ hC₃ hc hxv h4c hrR hX₃ρ hiii h1'
      (hgrowth hφ hq hδ hC₀ hsmall hρ0 h1'.le hcl)

end QSH
