import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Round

/-!
# Theorem 3.8 `(iii)_k` at every centre (Remark 3.13)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 3.3, Remark 3.13 for the statement `(iii)_k`, with the stationary extension `X̃_s` of
`Theorem38Round.lean` (`stationaryScale`; erratum E-3.13-lattice, see there). The doubling
estimates for the elements of `A_1` and `A_k` (`scalarRms_growth_of_close`,
`scalarRms_growth_of_close_of_deg`); the comparison of centres for `(iii)_k`
(`scalarRms_iii_two_ball`): with `|x - y| ≤ r/2`, `(iii)_k` at the centre `y` on `B_{R/2}(y)
⊆ B_R(x)` gives `(iii)_k` on `B_r(x) ⊆ B_{2r}(y)` for `r ≤ R/4` with the factor `2^d`, as in the
book, and for `R/4 < r ≤ R` the triangle inequality and the doubling estimate (a fill: the book
gives the range `r ∈ [X̃_s(x), R/4]`); the passage from the origin to every centre
(`ae_iii_at_stationaryScale`) and Theorem 3.8 `(iii)₁` at every centre (`theorem_3_8_iii_one_at`).
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **Doubling for `A_1`**: if `φ ∈ A_1` is `(i)₁`-close to some `q ∈ Ā_1` on all balls `B_t`,
`t ≥ ρ`, with `C₀ ρ^{-δ} ≤ 1/2`, then `‖φ‖_{L̲²(B_s)} ≤ K (s/ρ) ‖φ‖_{L̲²(B_ρ)}` for `s ≥ ρ`. -/
theorem scalarRms_growth_of_close : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a : CoefficientField d Λ} {A : Mat d}
    {φ q : Vec d → ℝ} {δ C₀ ρ s : ℝ}, φ ∈ solutionGrowthSpace a 1 → q ∈ harmonicPolys A 1 →
    0 ≤ δ → 0 ≤ C₀ → C₀ * ρ ^ (-δ) ≤ 1 / 2 → 0 < ρ → ρ ≤ s →
    (∀ t : ℝ, ρ ≤ t → scalarRms volume (ball 0 t) (fun y => φ y - q y) ≤
      C₀ * t ^ (-δ) * scalarRms volume (ball 0 t) q) →
    scalarRms volume (ball 0 s) φ ≤ K * (s / ρ) * scalarRms volume (ball 0 ρ) φ := by
  obtain ⟨C₁, hC₁, hgr⟩ := scalarRms_poly_growth (d := d) 1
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
  -- φ ≤ q + (φ - q) at s
  have T1 : scalarRms volume (ball 0 s) φ ≤
      scalarRms volume (ball 0 s) (fun y => φ y - q y) + scalarRms volume (ball 0 s) q := by
    have := scalarRms_add_le (hmd s) (hmq s)
    simpa using this
  have T2 : scalarRms volume (ball 0 ρ) q ≤
      scalarRms volume (ball 0 ρ) φ + scalarRms volume (ball 0 ρ) (fun y => φ y - q y) := by
    have := scalarRms_sub_le (hmφ ρ) (hmd ρ)
    simpa using this
  have D1 := hcl s hρs
  have D2 := hcl ρ le_rfl
  have D1' : scalarRms volume (ball 0 s) (fun y => φ y - q y) ≤
      1 / 2 * scalarRms volume (ball 0 s) q :=
    D1.trans (mul_le_mul_of_nonneg_right hs2 (hN s))
  have D2' : scalarRms volume (ball 0 ρ) (fun y => φ y - q y) ≤
      1 / 2 * scalarRms volume (ball 0 ρ) q :=
    D2.trans (mul_le_mul_of_nonneg_right hρ2 (hN ρ))
  obtain ⟨⟨Pq, hdeg, hPq⟩, -⟩ := hq
  have hqe : q = fun x => MvPolynomial.eval x Pq := funext hPq
  have G := hgr Pq hdeg ρ s hρ hρs
  rw [← hqe, pow_one] at G
  have hw : 0 ≤ C₁ * (s / ρ) := mul_nonneg hC₁ (div_nonneg (hρ.le.trans hρs) hρ.le)
  have hq2 : scalarRms volume (ball 0 ρ) q ≤ 2 * scalarRms volume (ball 0 ρ) φ := by linarith
  have := mul_le_mul_of_nonneg_left hq2 hw
  nlinarith [scalarRms_nonneg (ball (0 : Vec d) ρ) φ]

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

/-- `C ρ^{-δ} ≤ 1/2` as soon as `ρ ≥ (2C)^{1/δ}`. -/
theorem mul_rpow_neg_le_half_of_le {C δ ρ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hρ : (2 * C) ^ δ⁻¹ ≤ ρ) (hρ0 : 0 < ρ) : C * ρ ^ (-δ) ≤ 1 / 2 := by
  have h1 : 2 * C ≤ ρ ^ δ := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hρ hδ.le
    rwa [Real.rpow_inv_rpow (by linarith) hδ.ne'] at this
  have hp : 0 < ρ ^ δ := Real.rpow_pos_of_pos hρ0 δ
  rw [Real.rpow_neg hρ0.le, ← div_eq_mul_inv, div_le_iff₀ hp]
  linarith

/-- The volume factor `√(t^d / r^d) ≤ √(c^d)` for `0 ≤ t ≤ c r`. -/
private theorem sqrt_pow_div_le {r t c : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht : t ≤ c * r) :
    Real.sqrt (t ^ d / r ^ d) ≤ Real.sqrt (c ^ d) := by
  refine Real.sqrt_le_sqrt ?_
  rw [← div_pow]
  exact pow_le_pow_left₀ (div_nonneg ht0 hr.le) ((div_le_iff₀ hr).2 (by linarith)) d

/-- `B_r(x) ⊆ B_{2r}(y)` for `|x - y| ≤ r`. -/
private theorem ball_subset_ball_two_mul {x v : Vec d} {r : ℝ} (h : euclideanNorm (x - v) ≤ r) :
    ball x r ⊆ ball v (2 * r) := by
  have := ball_subset_ball_add_of_euclideanNorm_le (R := r) h
  rwa [show r + r = 2 * r by ring] at this

/-- The case `4r ≤ R` of `scalarRms_iii_two_ball`: `B_r(x) ⊆ B_{2r}(v)`, `2r ≤ R/2`, and the
estimate at the centre `v`. -/
private theorem scalarRms_iii_two_ball_near {k : ℕ} {a : CoefficientField d Λ}
    {u φ : Vec d → ℝ} {x v : Vec d} {R r C₃ X₃ : ℝ} (hu : IsSolutionBallAt a x R u)
    (hφ : φ ∈ solutionGrowthSpace (translate v a) k) (hC₃ : 0 ≤ C₃)
    (hxv : 2 * euclideanNorm (x - v) ≤ r) (hr0 : 0 < r) (h4r : 4 * r ≤ R) (hX₃r : X₃ ≤ 2 * r)
    (hiii : ∀ t : ℝ, X₃ ≤ t → t ≤ R / 2 →
      scalarRms volume (ball 0 t) (fun y => u (v + y) - φ y) ≤
        C₃ * (t / (R / 2)) ^ (k + 1) * scalarRms volume (ball 0 (R / 2)) (fun y => u (v + y))) :
    scalarRms volume (ball x r) (fun y => u y - φ (-v + y)) ≤
      2 ^ d * 4 ^ (k + 1) * C₃ * (r / R) ^ (k + 1) * scalarRms volume (ball x R) u := by
  have hR0 : 0 < R := by linarith
  have hn := euclideanNorm_nonneg (x - v)
  have hsub1 : ball x r ⊆ ball v (2 * r) := ball_subset_ball_two_mul (by linarith)
  have hvx : euclideanNorm (v - x) ≤ R / 2 := by rw [euclideanNorm_sub_comm]; linarith
  have hsub2 : ball v (R / 2) ⊆ ball x R := by
    have := ball_subset_ball_add_of_euclideanNorm_le (R := R / 2) hvx
    rwa [show R / 2 + R / 2 = R by ring] at this
  have hsub3 : ball v (2 * r) ⊆ ball v (R / 2) := fun y (hy : euclideanNorm (y - v) < 2 * r) =>
    show euclideanNorm (y - v) < R / 2 by linarith
  have huR : MemLp u 2 (volume.restrict (ball x R)) := hu.1
  have hψ : (fun y => φ (-v + y)) ∈ solutionGrowthSpace a k :=
    comp_neg_add_mem_solutionGrowthSpace_translate hφ
  have hmem : MemLp (fun y => u y - φ (-v + y)) 2 (volume.restrict (ball v (2 * r))) :=
    ((hu.mono (hsub3.trans hsub2)).1).sub (memLp_ball_of_mem_solutionGrowthSpace hψ v _)
  have S1 := scalarRms_ball_le_of_subset hr0 hsub1 hmem
  have eT : scalarRms volume (ball v (2 * r)) (fun y => u y - φ (-v + y)) =
      scalarRms volume (ball 0 (2 * r)) (fun y => u (v + y) - φ y) := by
    rw [← scalarRms_translate_ball v (2 * r)]
    congr 1
    funext y
    simp
  rw [eT] at S1
  have I := hiii (2 * r) hX₃r (by linarith)
  set N := scalarRms volume (ball x R) u with hNdef
  have hN0 : 0 ≤ N := scalarRms_nonneg _ _
  set E := (r / R) ^ (k + 1) with hEdef
  have hE0 : 0 ≤ E := pow_nonneg (div_nonneg hr0.le hR0.le) _
  have hUρ : scalarRms volume (ball 0 (R / 2)) (fun y => u (v + y)) ≤ Real.sqrt (2 ^ d) * N := by
    rw [scalarRms_translate_ball]
    exact (scalarRms_ball_le_of_subset (by linarith) hsub2 huR).trans
      (mul_le_mul_of_nonneg_right (sqrt_pow_div_le (by linarith) hR0.le (by linarith)) hN0)
  have a1 : Real.sqrt ((2 * r) ^ d / r ^ d) ≤ Real.sqrt (2 ^ d) :=
    sqrt_pow_div_le hr0 (by linarith) le_rfl
  have a2 : (2 * r / (R / 2)) ^ (k + 1) = 4 ^ (k + 1) * E := by
    rw [hEdef, ← mul_pow]
    congr 1
    field_simp
    ring
  have hS0 : 0 ≤ Real.sqrt (2 ^ d) := Real.sqrt_nonneg _
  have hSS : Real.sqrt (2 ^ d) * Real.sqrt (2 ^ d) = 2 ^ d :=
    Real.mul_self_sqrt (by positivity)
  rw [a2] at I
  calc scalarRms volume (ball x r) (fun y => u y - φ (-v + y))
      ≤ Real.sqrt (2 ^ d) * (C₃ * (4 ^ (k + 1) * E) *
          scalarRms volume (ball 0 (R / 2)) (fun y => u (v + y))) :=
        S1.trans (mul_le_mul a1 I (scalarRms_nonneg _ _) hS0)
    _ ≤ Real.sqrt (2 ^ d) * (C₃ * (4 ^ (k + 1) * E) * (Real.sqrt (2 ^ d) * N)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUρ (by positivity)) hS0
    _ = 2 ^ d * 4 ^ (k + 1) * C₃ * E * N := by
        linear_combination (C₃ * 4 ^ (k + 1) * E * N) * hSS

/-- The case `R < 4r` of `scalarRms_iii_two_ball`: the triangle inequality and the doubling
estimate for `φ` between the radii `R/2` and `2r`. -/
private theorem scalarRms_iii_two_ball_far {k : ℕ} {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    {a : CoefficientField d Λ} {u φ : Vec d → ℝ} {x v : Vec d} {R r C₃ X₃ : ℝ}
    (hu : IsSolutionBallAt a x R u) (hφ : φ ∈ solutionGrowthSpace (translate v a) k)
    (hC₃ : 0 ≤ C₃) (hxv : 2 * euclideanNorm (x - v) ≤ r) (hr0 : 0 < r) (hrR : r ≤ R)
    (h4r : R < 4 * r) (hX₃R : X₃ ≤ R / 2)
    (hiii : ∀ t : ℝ, X₃ ≤ t → t ≤ R / 2 →
      scalarRms volume (ball 0 t) (fun y => u (v + y) - φ y) ≤
        C₃ * (t / (R / 2)) ^ (k + 1) * scalarRms volume (ball 0 (R / 2)) (fun y => u (v + y)))
    (G : scalarRms volume (ball 0 (2 * r)) φ ≤
      K₀ * (2 * r / (R / 2)) ^ k * scalarRms volume (ball 0 (R / 2)) φ) :
    scalarRms volume (ball x r) (fun y => u y - φ (-v + y)) ≤
      2 ^ d * 4 ^ (k + 1) * (1 + K₀ * 4 ^ k) * (1 + C₃) * (r / R) ^ (k + 1) *
        scalarRms volume (ball x R) u := by
  have hR0 : 0 < R := by linarith
  have hn := euclideanNorm_nonneg (x - v)
  have hsub1 : ball x r ⊆ ball v (2 * r) := ball_subset_ball_two_mul (by linarith)
  have hvx : euclideanNorm (v - x) ≤ R / 2 := by rw [euclideanNorm_sub_comm]; linarith
  have hsub2 : ball v (R / 2) ⊆ ball x R := by
    have := ball_subset_ball_add_of_euclideanNorm_le (R := R / 2) hvx
    rwa [show R / 2 + R / 2 = R by ring] at this
  have hsubR : ball x r ⊆ ball x R := fun y (hy : euclideanNorm (y - x) < r) =>
    show euclideanNorm (y - x) < R by linarith
  have huR : MemLp u 2 (volume.restrict (ball x R)) := hu.1
  have hψ : (fun y => φ (-v + y)) ∈ solutionGrowthSpace a k :=
    comp_neg_add_mem_solutionGrowthSpace_translate hφ
  set N := scalarRms volume (ball x R) u with hNdef
  have hN0 : 0 ≤ N := scalarRms_nonneg _ _
  set E := (r / R) ^ (k + 1) with hEdef
  have hS0 : 0 ≤ Real.sqrt (2 ^ d) := Real.sqrt_nonneg _
  have hSS : Real.sqrt (2 ^ d) * Real.sqrt (2 ^ d) = 2 ^ d :=
    Real.mul_self_sqrt (by positivity)
  have h44 : (4 : ℝ) ^ d = (2 ^ d) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have hS4 : Real.sqrt (4 ^ d) = 2 ^ d := by
    rw [h44]
    exact Real.sqrt_sq (by positivity)
  have T := scalarRms_sub_le ((hu.mono hsubR).1) (memLp_ball_of_mem_solutionGrowthSpace hψ x r)
  have A1 : scalarRms volume (ball x r) u ≤ 2 ^ d * N := by
    rw [← hS4]
    exact (scalarRms_ball_le_of_subset hr0 hsubR huR).trans
      (mul_le_mul_of_nonneg_right (sqrt_pow_div_le hr0 hR0.le h4r.le) hN0)
  have eφ : scalarRms volume (ball v (2 * r)) (fun y => φ (-v + y)) =
      scalarRms volume (ball 0 (2 * r)) φ := by
    rw [← scalarRms_translate_ball v (2 * r)]
    congr 1
    funext y
    simp
  have A2 : scalarRms volume (ball x r) (fun y => φ (-v + y)) ≤
      Real.sqrt (2 ^ d) * scalarRms volume (ball 0 (2 * r)) φ := by
    rw [← eφ]
    exact (scalarRms_ball_le_of_subset hr0 hsub1
      (memLp_ball_of_mem_solutionGrowthSpace hψ v _)).trans
      (mul_le_mul_of_nonneg_right (sqrt_pow_div_le hr0 (by linarith) le_rfl)
        (scalarRms_nonneg _ _))
  have a3 : (2 * r / (R / 2)) ^ k ≤ 4 ^ k :=
    pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith))
      ((div_le_iff₀ (by linarith)).2 (by linarith)) k
  have hUρ : scalarRms volume (ball 0 (R / 2)) (fun y => u (v + y)) ≤ Real.sqrt (2 ^ d) * N := by
    rw [scalarRms_translate_ball]
    exact (scalarRms_ball_le_of_subset (by linarith) hsub2 huR).trans
      (mul_le_mul_of_nonneg_right (sqrt_pow_div_le (by linarith) hR0.le (by linarith)) hN0)
  have hmU : MemLp (fun y => u (v + y)) 2 (volume.restrict (ball 0 (R / 2))) :=
    ((isSolutionBall_translate_iff a v (R / 2) u).2 (hu.mono hsub2)).1
  have hmD : MemLp (fun y => u (v + y) - φ y) 2 (volume.restrict (ball 0 (R / 2))) :=
    hmU.sub (memLp_ball_of_mem_solutionGrowthSpace hφ 0 _)
  have B := scalarRms_sub_le hmU hmD
  have e : (fun y => u (v + y) - (u (v + y) - φ y)) = φ := funext fun y => by ring
  rw [e] at B
  have I := hiii (R / 2) hX₃R le_rfl
  rw [div_self (by linarith : R / 2 ≠ 0), one_pow, mul_one] at I
  have B' : scalarRms volume (ball 0 (R / 2)) φ ≤
      (1 + C₃) * scalarRms volume (ball 0 (R / 2)) (fun y => u (v + y)) := by linarith
  have hΦ := scalarRms_nonneg (ball (0 : Vec d) (R / 2)) φ
  have hφ2 : scalarRms volume (ball 0 (2 * r)) φ ≤
      K₀ * 4 ^ k * ((1 + C₃) * (Real.sqrt (2 ^ d) * N)) :=
    G.trans (mul_le_mul (mul_le_mul_of_nonneg_left a3 hK₀)
      (B'.trans (mul_le_mul_of_nonneg_left hUρ (by linarith))) hΦ (by positivity))
  have hq : 1 ≤ 4 ^ (k + 1) * E := by
    have hh : 1 / 4 ≤ r / R := by rw [le_div_iff₀ hR0]; linarith
    calc (1 : ℝ) = (4 * (1 / 4)) ^ (k + 1) := by norm_num
      _ ≤ (4 * (r / R)) ^ (k + 1) := pow_le_pow_left₀ (by norm_num) (by linarith) _
      _ = 4 ^ (k + 1) * E := by rw [mul_pow]
  have hc : 1 + K₀ * 4 ^ k * (1 + C₃) ≤ (1 + K₀ * 4 ^ k) * (1 + C₃) := by
    nlinarith [mul_nonneg hK₀ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k)]
  have hP0 : 0 ≤ (1 + K₀ * 4 ^ k) * (1 + C₃) * (2 ^ d * N) := by
    have : 0 ≤ 1 + C₃ := by linarith
    positivity
  calc scalarRms volume (ball x r) (fun y => u y - φ (-v + y))
      ≤ scalarRms volume (ball x r) u + scalarRms volume (ball x r) (fun y => φ (-v + y)) := T
    _ ≤ 2 ^ d * N + Real.sqrt (2 ^ d) * (K₀ * 4 ^ k * ((1 + C₃) * (Real.sqrt (2 ^ d) * N))) :=
        add_le_add A1 (A2.trans (mul_le_mul_of_nonneg_left hφ2 hS0))
    _ = (1 + K₀ * 4 ^ k * (1 + C₃)) * (2 ^ d * N) := by
        linear_combination (K₀ * 4 ^ k * (1 + C₃) * N) * hSS
    _ ≤ (1 + K₀ * 4 ^ k) * (1 + C₃) * (2 ^ d * N) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ (4 ^ (k + 1) * E) * ((1 + K₀ * 4 ^ k) * (1 + C₃) * (2 ^ d * N)) :=
        le_mul_of_one_le_left hP0 hq
    _ = _ := by ring

/-- **The comparison of centres for `(iii)_k`** (Remark 3.13). Let `u` solve the equation in
`B_R(x)`, `|x - v| ≤ r/2`, `r ≤ R`. Suppose `φ ∈ A_k(T_v a)` approximates `u(v + ·)` on the balls
`B_t`, `X₃ ≤ t ≤ R/2`, as in `(iii)_k` (on `B_{R/2}(v) ⊆ B_R(x)`), and is `(i)_k`-close to some
`q ∈ Ā_k` on all `B_t`, `t ≥ R/2`, with `C₀ (R/2)^{-δ} ≤ 1/2`. Then `φ(-v + ·)` approximates `u`
on `B_r(x)`. For `r ≤ R/4`, `B_r(x) ⊆ B_{2r}(v)` and the estimate at `v` on `B_{2r}` applies with
the factor `2^d` (the book); for `R/4 < r ≤ R`, the triangle inequality and the doubling estimate
`scalarRms_growth_of_close_of_deg` (a fill). -/
theorem scalarRms_iii_two_ball (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a : CoefficientField d Λ}
    {A : Mat d} {u φ q : Vec d → ℝ} {x v : Vec d} {R r δ C₀ C₃ X₃ : ℝ},
    IsSolutionBallAt a x R u → φ ∈ solutionGrowthSpace (translate v a) k →
    q ∈ harmonicPolys A k → 0 ≤ δ → 0 ≤ C₀ → 0 ≤ C₃ → C₀ * (R / 2) ^ (-δ) ≤ 1 / 2 →
    2 * euclideanNorm (x - v) ≤ r → 0 < r → r ≤ R → X₃ ≤ 2 * r → X₃ ≤ R / 2 →
    (∀ t : ℝ, R / 2 ≤ t → scalarRms volume (ball 0 t) (fun y => φ y - q y) ≤
      C₀ * t ^ (-δ) * scalarRms volume (ball 0 t) q) →
    (∀ t : ℝ, X₃ ≤ t → t ≤ R / 2 →
      scalarRms volume (ball 0 t) (fun y => u (v + y) - φ y) ≤
        C₃ * (t / (R / 2)) ^ (k + 1) * scalarRms volume (ball 0 (R / 2)) (fun y => u (v + y))) →
    scalarRms volume (ball x r) (fun y => u y - φ (-v + y)) ≤
      K * (1 + C₃) * (r / R) ^ (k + 1) * scalarRms volume (ball x R) u := by
  obtain ⟨K₀, hK₀, hgrowth⟩ := scalarRms_growth_of_close_of_deg (d := d) (Λ := Λ) k
  refine ⟨2 ^ d * 4 ^ (k + 1) * (1 + K₀ * 4 ^ k), by positivity, ?_⟩
  intro a A u φ q x v R r δ C₀ C₃ X₃ hu hφ hq hδ hC₀ hC₃ hsmall hxv hr0 hrR hX₃r hX₃R hcl hiii
  have hR0 : 0 < R := by linarith
  have hEN : 0 ≤ (r / R) ^ (k + 1) * scalarRms volume (ball x R) u :=
    mul_nonneg (pow_nonneg (div_nonneg hr0.le hR0.le) _) (scalarRms_nonneg _ _)
  by_cases h4 : 4 * r ≤ R
  · refine (scalarRms_iii_two_ball_near hu hφ hC₃ hxv hr0 h4 hX₃r hiii).trans ?_
    have hc : C₃ ≤ (1 + K₀ * 4 ^ k) * (1 + C₃) := by
      nlinarith [mul_nonneg (mul_nonneg hK₀ (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) k))
        (by linarith : (0 : ℝ) ≤ 1 + C₃)]
    calc 2 ^ d * 4 ^ (k + 1) * C₃ * (r / R) ^ (k + 1) * scalarRms volume (ball x R) u
        = (2 ^ d * 4 ^ (k + 1) * C₃) * ((r / R) ^ (k + 1) * scalarRms volume (ball x R) u) := by
          ring
      _ ≤ (2 ^ d * 4 ^ (k + 1) * ((1 + K₀ * 4 ^ k) * (1 + C₃))) *
          ((r / R) ^ (k + 1) * scalarRms volume (ball x R) u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) hEN
      _ = _ := by ring
  · have h4' : R < 4 * r := not_le.mp h4
    refine (scalarRms_iii_two_ball_far hK₀ hu hφ hC₃ hxv hr0 hrR h4' hX₃R hiii
      (hgrowth hφ hq hδ hC₀ hsmall (by linarith) (by linarith) hcl)).trans (le_of_eq ?_)
    ring

/-- **`(iii)_k` at every centre from `(i)_k` and `(iii)_k` at the origin** (Remark 3.13): with
`X̃_s` the stationary extension of a scale `X_s ≥ 2 max(X_{(i)}, X_{(iii)}, c₀)`, `C₁ c₀^{-δ} ≤ 1/2`
(the statements at the origin hold with `X_s` in place of `X_{(i)}`, `X_{(iii)}`). -/
theorem ae_iii_at_stationaryScale (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {P : Measure (CoefficientField d Λ)}, LawHypotheses P →
    ∀ {A : Mat d} {X₁ X₃ X₀ : CoefficientField d Λ → ℝ} {δ C₁ C₃ c₀ : ℝ}, 0 ≤ δ → 0 ≤ C₁ →
    0 ≤ C₃ → 0 < c₀ → C₁ * c₀ ^ (-δ) ≤ 1 / 2 →
    (∀ a, 2 * X₁ a ≤ X₀ a) → (∀ a, 2 * X₃ a ≤ X₀ a) → (∀ a, 2 * c₀ ≤ X₀ a) →
    (∀ᵐ a ∂P, ∀ u ∈ solutionGrowthSpace a k, ∃ p ∈ harmonicPolys A k, ∀ R : ℝ, X₁ a ≤ R →
      scalarRms volume (ball 0 R) (fun y => u y - p y) ≤
        C₁ * R ^ (-δ) * scalarRms volume (ball 0 R) p) →
    (∀ᵐ a ∂P, ∀ R : ℝ, X₃ a ≤ R → ∀ u, IsSolutionBall a R u →
      ∃ φ ∈ solutionGrowthSpace a k, ∀ r : ℝ, X₃ a ≤ r → r ≤ R →
        scalarRms volume (ball 0 r) (fun y => u y - φ y) ≤
          C₃ * (r / R) ^ (k + 1) * scalarRms volume (ball 0 R) u) →
    ∀ᵐ a ∂P, ∀ x : Vec d, ∀ R : ℝ, stationaryScale X₀ a x ≤ R → ∀ u, IsSolutionBallAt a x R u →
      ∃ φ ∈ solutionGrowthSpace a k, ∀ r : ℝ, stationaryScale X₀ a x ≤ r → r ≤ R →
        scalarRms volume (ball x r) (fun y => u y - φ y) ≤
          K * (1 + C₃) * (r / R) ^ (k + 1) * scalarRms volume (ball x R) u := by
  obtain ⟨K, hK, hcmp⟩ := scalarRms_iii_two_ball (d := d) (Λ := Λ) k
  refine ⟨K, hK, fun {P} hP {A X₁ X₃ X₀ δ C₁ C₃ c₀} hδ hC₁ hC₃ hc₀ hc₀s h1 h3 hc hae₁ hae₃ => ?_⟩
  have hTmp : ∀ z : LatticeIndex d, MeasurePreserving (translate (latticeShift z)) P P :=
    fun z => ⟨measurable_translateCoefficient _, hP.2.1 z⟩
  have hall₁ : ∀ᵐ a ∂P, ∀ z : LatticeIndex d, ∀ u ∈ solutionGrowthSpace
      (translate (latticeShift z) a) k, ∃ p ∈ harmonicPolys A k,
      ∀ R : ℝ, X₁ (translate (latticeShift z) a) ≤ R →
        scalarRms volume (ball 0 R) (fun y => u y - p y) ≤
          C₁ * R ^ (-δ) * scalarRms volume (ball 0 R) p :=
    ae_all_iff.2 fun z => (hTmp z).quasiMeasurePreserving.ae hae₁
  have hall₃ : ∀ᵐ a ∂P, ∀ z : LatticeIndex d, ∀ R : ℝ, X₃ (translate (latticeShift z) a) ≤ R →
      ∀ u, IsSolutionBall (translate (latticeShift z) a) R u →
      ∃ φ ∈ solutionGrowthSpace (translate (latticeShift z) a) k, ∀ r : ℝ,
        X₃ (translate (latticeShift z) a) ≤ r → r ≤ R →
        scalarRms volume (ball 0 r) (fun y => u y - φ y) ≤
          C₃ * (r / R) ^ (k + 1) * scalarRms volume (ball 0 R) u :=
    ae_all_iff.2 fun z => (hTmp z).quasiMeasurePreserving.ae hae₃
  filter_upwards [hall₁, hall₃] with a ha₁ ha₃ x R hR u hu
  obtain ⟨z, hz⟩ := exists_centre_stationaryScale a x
  set v := latticeShift z with hv
  have hn := euclideanNorm_nonneg (x - v)
  have hX1 := h1 (translate v a)
  have hX3 := h3 (translate v a)
  have hXc := hc (translate v a)
  have hvx : euclideanNorm (v - x) ≤ R / 2 := by rw [euclideanNorm_sub_comm]; linarith
  have hsub : ball v (R / 2) ⊆ ball x R := by
    have := ball_subset_ball_add_of_euclideanNorm_le (R := R / 2) hvx
    rwa [show R / 2 + R / 2 = R by ring] at this
  obtain ⟨φ', hφ', hbd⟩ := ha₃ z (R / 2) (by linarith) (fun y => u (v + y))
    ((isSolutionBall_translate_iff a v _ u).2 (hu.mono hsub))
  obtain ⟨q, hq, hcl⟩ := ha₁ z φ' hφ'
  refine ⟨fun y => φ' (-v + y), comp_neg_add_mem_solutionGrowthSpace_translate hφ',
    fun r hr hrR => ?_⟩
  have hsmall : C₁ * (R / 2) ^ (-δ) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc₀ (by linarith) (by linarith))
      hC₁).trans hc₀s
  exact hcmp hu hφ' hq hδ hC₁ hC₃ hsmall (by linarith) (by linarith) hrR (by linarith)
    (by linarith) (fun t ht => hcl t (by linarith)) (fun t ht1 ht2 => hbd t ht1 ht2)

/-- **Theorem 3.8 `(iii)₁` at every centre `x ∈ ℝ^d`** (Remark 3.13): the scale `X a x` is jointly
measurable, it is `O_s(C_X)` for every centre `x`, and, almost surely, for every centre `x`, every
solution `u` in a ball `B_R(x)` with `R ≥ X a x` is approximated by an element of `A_1` on the
balls `B_r(x)`, `X a x ≤ r ≤ R`. The scale is the stationary extension `X̃_s` (`stationaryScale`)
of `X_s = 2 max(X_{(i)}, X_{(iii)}, c₀)`, a scale of `(i)₁` and `(iii)₁` at the origin. -/
theorem theorem_3_8_iii_one_at (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) :
    ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → Vec d → ℝ, Measurable (Function.uncurry X) ∧
        (∀ x, OsBound P (fun a => X a x) s CX) ∧ (∀ a x, 1 ≤ X a x) ∧ ∀ᵐ a ∂P, ∀ x : Vec d,
        ∀ R : ℝ, X a x ≤ R → ∀ u, IsSolutionBallAt a x R u →
          ∃ φ ∈ solutionGrowthSpace a 1, ∀ r : ℝ, X a x ≤ r → r ≤ R →
            scalarRms volume (ball x r) (fun y => u y - φ y) ≤
              C * (r / R) ^ 2 * scalarRms volume (ball x R) u := by
  obtain ⟨δ, hδ0, -, C₁, CX₁, hC₁, hCX₁, hi⟩ := theorem_3_8_i_one hd hΛ hs hsd
  obtain ⟨C₃, CX₃, hC₃, hCX₃, hiii⟩ := theorem_3_8_iii_one hd hΛ hs hsd
  obtain ⟨K, hK, hat⟩ := ae_iii_at_stationaryScale (d := d) (Λ := Λ) 1
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = max 1 ((2 * C₁) ^ δ⁻¹) := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := hc₀ ▸ lt_max_of_lt_left one_pos
  have hc₀s : C₁ * c₀ ^ (-δ) ≤ 1 / 2 :=
    mul_rpow_neg_le_half_of_le hC₁ hδ0 (hc₀ ▸ le_max_right _ _) hc₀0
  have hl : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  set CX₀ : ℝ := 2 * (2 ^ s⁻¹ * max (2 ^ s⁻¹ * max CX₁ CX₃) (c₀ / Real.log 2 ^ s⁻¹)) with hCX₀
  have hCX₀0 : 0 < CX₀ := by
    have : 0 < max (2 ^ s⁻¹ * max CX₁ CX₃) (c₀ / Real.log 2 ^ s⁻¹) :=
      lt_max_of_lt_right (div_pos hc₀0 hl)
    positivity
  have hmx : 0 < max CX₀ ((2 + 2 * Real.sqrt d) / Real.log 2 ^ s⁻¹) := lt_max_of_lt_left hCX₀0
  refine ⟨K * (1 + C₃), 2 * (2 ^ s⁻¹ * max CX₀ ((2 + 2 * Real.sqrt d) / Real.log 2 ^ s⁻¹)),
    mul_nonneg hK (by linarith), by positivity, fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨X₁, hX₁, hX₁1, hae₁⟩ := hi P hP
  obtain ⟨X₃, hX₃, -, hae₃⟩ := hiii P hP
  have h2 : OsBound P (fun _ : CoefficientField d Λ => c₀) s (c₀ / Real.log 2 ^ s⁻¹) :=
    osBound_of_le_const measurable_const hs hc₀0 (Filter.Eventually.of_forall fun _ => le_rfl)
  have hX₀ : OsBound P (fun a => 2 * max (max (X₁ a) (X₃ a)) c₀) s CX₀ :=
    (osBound_max (osBound_max hX₁ hX₃) h2).const_mul two_pos
  have hm1 : ∀ a, X₁ a ≤ max (max (X₁ a) (X₃ a)) c₀ := fun a =>
    (le_max_left _ _).trans (le_max_left _ _)
  have hm3 : ∀ a, X₃ a ≤ max (max (X₁ a) (X₃ a)) c₀ := fun a =>
    (le_max_right _ _).trans (le_max_left _ _)
  have hmc : ∀ a, c₀ ≤ max (max (X₁ a) (X₃ a)) c₀ := fun a => le_max_right _ _
  have h0 : ∀ a, 0 ≤ 2 * max (max (X₁ a) (X₃ a)) c₀ := fun a => by linarith [hmc a]
  refine ⟨stationaryScale fun a => 2 * max (max (X₁ a) (X₃ a)) c₀,
    measurable_stationaryScale hX₀.1, osBound_stationaryScale hP hs hX₀ h0,
    fun a x => one_le_two.trans (two_le_stationaryScale h0 a x), ?_⟩
  exact hat hP hδ0.le hC₁ hC₃ hc₀0 hc₀s (fun a => by linarith [hm1 a])
    (fun a => by linarith [hm3 a])
    (fun a => by linarith [hmc a]) hae₁ hae₃

end QSH
