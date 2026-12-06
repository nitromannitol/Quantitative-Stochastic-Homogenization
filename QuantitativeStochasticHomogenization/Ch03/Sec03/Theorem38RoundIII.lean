import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Round

/-!
# Theorem 3.8 `(iii)₁` at every centre

The doubling estimate for the elements of `A_1` at centre `0` (`scalarRms_growth_of_close`), the
deterministic rounding step for `(iii)₁` (`scalarRms_iii_round`), and Theorem 3.8 `(iii)₁` on balls
centred at every `x ∈ ℝ^d` (`theorem_3_8_iii_one_at`), as in the first paragraph of Remark 3.13.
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

private theorem comp_neg_add_mem_solutionGrowthSpace_iii {a : CoefficientField d Λ} {v : Vec d}
    {u' : Vec d → ℝ} (h : u' ∈ solutionGrowthSpace (translate v a) 1) :
    (fun y => u' (-v + y)) ∈ solutionGrowthSpace a 1 := by
  refine (comp_add_mem_solutionGrowthSpace_iff a 1 v _).1 ?_
  convert h using 2
  simp

/-- The volume factor `√(t^d / r^d) ≤ √(2^d)` for `0 ≤ t ≤ 2r`. -/
private theorem sqrt_pow_div_le_two {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht : t ≤ 2 * r) :
    Real.sqrt (t ^ d / r ^ d) ≤ Real.sqrt (2 ^ d) := by
  refine Real.sqrt_le_sqrt ?_
  rw [← div_pow]
  exact pow_le_pow_left₀ (div_nonneg ht0 hr.le) ((div_le_iff₀ hr).2 (by linarith)) d

/-- `C ρ^{-δ} ≤ 1/2` as soon as `ρ ≥ (2C)^{1/δ}`. -/
private theorem mul_rpow_neg_le_half {C δ ρ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hρ : (2 * C) ^ δ⁻¹ ≤ ρ) (hρ0 : 0 < ρ) : C * ρ ^ (-δ) ≤ 1 / 2 := by
  have h1 : 2 * C ≤ ρ ^ δ := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hρ hδ.le
    rwa [Real.rpow_inv_rpow (by linarith) hδ.ne'] at this
  have hp : 0 < ρ ^ δ := Real.rpow_pos_of_pos hρ0 δ
  rw [Real.rpow_neg hρ0.le, ← div_eq_mul_inv, div_le_iff₀ hp]
  linarith

private theorem ball_sub_subset_ball {x v : Vec d} {c R : ℝ} (h : euclideanNorm (x - v) ≤ c) :
    ball v (R - c) ⊆ ball x R := by
  have hvx : euclideanNorm (v - x) ≤ c := by rwa [euclideanNorm_sub_comm]
  simpa using ball_subset_ball_add_of_euclideanNorm_le (R := R - c) hvx

private theorem ball_subset_ball_of_le' {x : Vec d} {r R : ℝ} (h : r ≤ R) :
    ball x r ⊆ ball x R := fun y (hy : euclideanNorm (y - x) < r) =>
  show euclideanNorm (y - x) < R from lt_of_lt_of_le hy h

/-- **Comparison of centres for `(iii)₁`.** Let `|x - v| ≤ c`, `ρ = R - c`, and let `u` solve the
equation in `B_R(x)`. Suppose `φ ∈ A_1(T_v a)` approximates `u(v + ·)` on the balls `B_t`,
`X₃ ≤ t ≤ ρ`, as in `(iii)₁`, and is `(i)₁`-close to some `q ∈ Ā_1` on all `B_t`, `t ≥ ρ`, with
`C₀ ρ^{-δ} ≤ 1/2`. Then `φ(-v + ·)` approximates `u` on the balls `B_r(x)`, `max(X₃, 4c) ≤ r ≤ R`.
If `r + c ≤ ρ`, then `B_r(x) ⊆ B_{r+c}(v)` and the estimate at `v` applies; otherwise `r ≥ R/2` and
the triangle inequality with the doubling estimate `scalarRms_growth_of_close` suffices. -/
theorem scalarRms_iii_round : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a : CoefficientField d Λ} {A : Mat d}
    {u φ q : Vec d → ℝ} {x v : Vec d} {c R r δ C₀ C₃ X₃ : ℝ},
    IsSolutionBallAt a x R u → φ ∈ solutionGrowthSpace (translate v a) 1 →
    q ∈ harmonicPolys A 1 → 0 ≤ δ → 0 ≤ C₀ → 0 ≤ C₃ → C₀ * (R - c) ^ (-δ) ≤ 1 / 2 →
    0 < c → euclideanNorm (x - v) ≤ c → 4 * c ≤ r → r ≤ R → X₃ ≤ r → X₃ ≤ R - c →
    (∀ t : ℝ, R - c ≤ t → scalarRms volume (ball 0 t) (fun y => φ y - q y) ≤
      C₀ * t ^ (-δ) * scalarRms volume (ball 0 t) q) →
    (∀ t : ℝ, X₃ ≤ t → t ≤ R - c →
      scalarRms volume (ball 0 t) (fun y => u (v + y) - φ y) ≤
        C₃ * (t / (R - c)) ^ 2 * scalarRms volume (ball 0 (R - c)) (fun y => u (v + y))) →
    scalarRms volume (ball x r) (fun y => u y - φ (-v + y)) ≤
      K * (1 + C₃) * (r / R) ^ 2 * scalarRms volume (ball x R) u := by
  obtain ⟨K₀, hK₀, hgrowth⟩ := scalarRms_growth_of_close (d := d) (Λ := Λ)
  refine ⟨2 ^ d * (16 + 8 * K₀), by positivity, ?_⟩
  intro a A u φ q x v c R r δ C₀ C₃ X₃ hu hφ hq hδ hC₀ hC₃ hsmall hc hxv h4c hrR hX₃r hX₃ρ
    hcl hiii
  have hsubρ : ball v (R - c) ⊆ ball x R := ball_sub_subset_ball hxv
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = R - c := ⟨_, rfl⟩
  rw [← hρdef] at hsmall hX₃ρ hcl hiii hsubρ
  have hr0 : 0 < r := by linarith
  have hR0 : 0 < R := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hRρ : R ≤ 2 * ρ := by linarith
  have huR : MemLp u 2 (volume.restrict (ball x R)) := hu.1
  have hN0 : 0 ≤ scalarRms volume (ball x R) u := scalarRms_nonneg _ _
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have hS0 : 0 ≤ Real.sqrt (2 ^ d) := Real.sqrt_nonneg _
  have hSS : Real.sqrt (2 ^ d) * Real.sqrt (2 ^ d) = 2 ^ d := Real.mul_self_sqrt (by linarith)
  have hS1 : 1 ≤ Real.sqrt (2 ^ d) := by nlinarith
  -- `u(v + ·)` on `B_ρ`
  have hUρ : scalarRms volume (ball 0 ρ) (fun y => u (v + y)) ≤
      Real.sqrt (2 ^ d) * scalarRms volume (ball x R) u := by
    rw [scalarRms_translate_ball]
    exact (scalarRms_ball_le_of_subset hρ0 hsubρ huR).trans
      (mul_le_mul_of_nonneg_right (sqrt_pow_div_le_two hρ0 hR0.le hRρ) hN0)
  have hM0 : 0 ≤ scalarRms volume (ball 0 ρ) (fun y => u (v + y)) := scalarRms_nonneg _ _
  have hψ : (fun y => φ (-v + y)) ∈ solutionGrowthSpace a 1 :=
    comp_neg_add_mem_solutionGrowthSpace_iii hφ
  have hsub : ball x r ⊆ ball v (r + c) := ball_subset_ball_add_of_euclideanNorm_le hxv
  by_cases h1 : r + c ≤ ρ
  · -- `B_r(x) ⊆ B_{r+c}(v) ⊆ B_ρ(v)`: the estimate at the centre `v`
    have eT : scalarRms volume (ball 0 (r + c)) (fun y => u (v + y) - φ y) =
        scalarRms volume (ball v (r + c)) (fun y => u y - φ (-v + y)) := by
      rw [← scalarRms_translate_ball v (r + c)]
      congr 1
      funext y
      simp
    have hmem : MemLp (fun y => u y - φ (-v + y)) 2 (volume.restrict (ball v (r + c))) :=
      ((hu.mono ((ball_subset_ball_of_le' h1).trans hsubρ)).1).sub
        (memLp_ball_of_mem_solutionGrowthSpace hψ v _)
    have S1 := scalarRms_ball_le_of_subset hr0 hsub hmem
    have I := hiii (r + c) (by linarith) h1
    rw [eT] at I
    have a1 : Real.sqrt ((r + c) ^ d / r ^ d) ≤ Real.sqrt (2 ^ d) :=
      sqrt_pow_div_le_two hr0 (by linarith) (by linarith)
    have a2 : ((r + c) / ρ) ^ 2 ≤ 16 * (r / R) ^ 2 := by
      have h0 : 0 ≤ (r + c) / ρ := div_nonneg (by linarith) hρ0.le
      have h3 : (r + c) / ρ ≤ 4 * (r / R) := by
        have e : 4 * (r / R) * ρ = 4 * r * ρ / R := by ring
        rw [div_le_iff₀ hρ0, e, le_div_iff₀ hR0]
        nlinarith
      have := pow_le_pow_left₀ h0 h3 2
      rw [mul_pow] at this
      norm_num at this
      linarith
    have b2 : C₃ * ((r + c) / ρ) ^ 2 * scalarRms volume (ball 0 ρ) (fun y => u (v + y)) ≤
        C₃ * (16 * (r / R) ^ 2) * (Real.sqrt (2 ^ d) * scalarRms volume (ball x R) u) :=
      mul_le_mul (mul_le_mul_of_nonneg_left a2 hC₃) hUρ hM0 (by positivity)
    calc scalarRms volume (ball x r) (fun y => u y - φ (-v + y))
        ≤ Real.sqrt (2 ^ d) * (C₃ * (16 * (r / R) ^ 2) *
            (Real.sqrt (2 ^ d) * scalarRms volume (ball x R) u)) :=
          S1.trans (mul_le_mul a1 (I.trans b2) (scalarRms_nonneg _ _) hS0)
      _ = (16 * C₃) * (2 ^ d * ((r / R) ^ 2 * scalarRms volume (ball x R) u)) := by
          linear_combination (16 * C₃ * (r / R) ^ 2 * scalarRms volume (ball x R) u) * hSS
      _ ≤ ((16 + 8 * K₀) * (1 + C₃)) * (2 ^ d * ((r / R) ^ 2 * scalarRms volume (ball x R) u)) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring
  · -- `r ≥ R/2`: the triangle inequality and the doubling estimate for `φ`
    replace h1 : ρ < r + c := not_le.mp h1
    have hr2 : R ≤ 2 * r := by linarith
    have hsubR : ball x r ⊆ ball x R := ball_subset_ball_of_le' hrR
    have T := scalarRms_sub_le ((hu.mono hsubR).1) (memLp_ball_of_mem_solutionGrowthSpace hψ x r)
    have A1 : scalarRms volume (ball x r) u ≤
        Real.sqrt (2 ^ d) * scalarRms volume (ball x R) u :=
      (scalarRms_ball_le_of_subset hr0 hsubR huR).trans
        (mul_le_mul_of_nonneg_right (sqrt_pow_div_le_two hr0 hR0.le hr2) hN0)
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
        (mul_le_mul_of_nonneg_right (sqrt_pow_div_le_two hr0 (by linarith) (by linarith))
          (scalarRms_nonneg _ _))
    have G := hgrowth hφ hq hδ hC₀ hsmall hρ0 h1.le hcl
    have a3 : (r + c) / ρ ≤ 2 := (div_le_iff₀ hρ0).2 (by linarith)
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
        K₀ * 2 * ((1 + C₃) * (Real.sqrt (2 ^ d) * scalarRms volume (ball x R) u)) :=
      G.trans (mul_le_mul (mul_le_mul_of_nonneg_left a3 hK₀)
        (B'.trans (mul_le_mul_of_nonneg_left hUρ (by linarith))) hΦ (by positivity))
    have hS2 : Real.sqrt (2 ^ d) ≤ 2 ^ d := by nlinarith
    have hrq : 1 ≤ 4 * (r / R) ^ 2 := by
      have : 1 / 2 ≤ r / R := by rw [le_div_iff₀ hR0]; linarith
      nlinarith
    have hP0 : 0 ≤ (1 + 2 * K₀ * (1 + C₃)) * (2 ^ d * scalarRms volume (ball x R) u) := by
      positivity
    calc scalarRms volume (ball x r) (fun y => u y - φ (-v + y))
        ≤ scalarRms volume (ball x r) u + scalarRms volume (ball x r) (fun y => φ (-v + y)) := T
      _ ≤ Real.sqrt (2 ^ d) * scalarRms volume (ball x R) u + Real.sqrt (2 ^ d) *
            (K₀ * 2 * ((1 + C₃) * (Real.sqrt (2 ^ d) * scalarRms volume (ball x R) u))) :=
          add_le_add A1 (A2.trans (mul_le_mul_of_nonneg_left hφ2 hS0))
      _ = Real.sqrt (2 ^ d) * scalarRms volume (ball x R) u +
            2 * K₀ * (1 + C₃) * (2 ^ d * scalarRms volume (ball x R) u) := by
          linear_combination (2 * K₀ * (1 + C₃) * scalarRms volume (ball x R) u) * hSS
      _ ≤ 2 ^ d * scalarRms volume (ball x R) u +
            2 * K₀ * (1 + C₃) * (2 ^ d * scalarRms volume (ball x R) u) := by
          gcongr
      _ = (1 + 2 * K₀ * (1 + C₃)) * (2 ^ d * scalarRms volume (ball x R) u) := by ring
      _ ≤ (4 * (r / R) ^ 2) * ((1 + 2 * K₀ * (1 + C₃)) * (2 ^ d * scalarRms volume (ball x R) u)) :=
          le_mul_of_one_le_left hP0 hrq
      _ = (4 * (1 + 2 * K₀ * (1 + C₃))) * (2 ^ d * ((r / R) ^ 2 * scalarRms volume (ball x R) u)) := by
          ring
      _ ≤ ((16 + 8 * K₀) * (1 + C₃)) * (2 ^ d * ((r / R) ^ 2 * scalarRms volume (ball x R) u)) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by ring

/-- **Theorem 3.8 `(iii)₁` at every centre `x ∈ ℝ^d`**: the scale `X a x` is jointly measurable, it
is `O_s(C_X)` for every centre `x`, and, almost surely, for every centre `x`, every solution `u` in
a ball `B_R(x)` with `R ≥ X a x` is approximated by an element of `A_1` on the balls `B_r(x)`,
`X a x ≤ r ≤ R`. With `v` the lattice point nearest to `x`, the scale is
`4 max(X_{(i)}(T_v a), X_{(iii)}(T_v a), √d, (2C)^{1/δ})`, and the estimate follows from those at
the centre `v` (Remark 3.13). -/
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
  obtain ⟨K, hK, hround⟩ := scalarRms_iii_round (d := d) (Λ := Λ)
  have hc0 : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = max (Real.sqrt d) ((2 * C₁) ^ δ⁻¹) := ⟨_, rfl⟩
  have hcs : Real.sqrt d ≤ c₀ := hc₀ ▸ le_max_left _ _
  have hcd : (2 * C₁) ^ δ⁻¹ ≤ c₀ := hc₀ ▸ le_max_right _ _
  have hc₀0 : 0 < c₀ := hc0.trans_le hcs
  have hl : 0 < Real.log 2 ^ s⁻¹ := Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _
  refine ⟨K * (1 + C₃), 4 * (2 ^ s⁻¹ * max (2 ^ s⁻¹ * max CX₁ CX₃) (c₀ / Real.log 2 ^ s⁻¹)),
    mul_nonneg hK (by linarith),
    by have hmx : 0 < max (2 ^ s⁻¹ * max CX₁ CX₃) (c₀ / Real.log 2 ^ s⁻¹) :=
         lt_max_of_lt_right (div_pos hc₀0 hl)
       positivity,
    fun P hP => ?_⟩
  obtain ⟨X₁, hX₁, hX₁1, hae₁⟩ := hi P hP
  obtain ⟨X₃, hX₃, hX₃1, hae₃⟩ := hiii P hP
  have : IsProbabilityMeasure P := hP.1
  have hTmp : ∀ k : LatticeIndex d, MeasurePreserving (translate (latticeShift k)) P P :=
    fun k => ⟨measurable_translateCoefficient _, hP.2.1 k⟩
  have hWm : Measurable fun a => max (max (X₁ a) (X₃ a)) c₀ :=
    (hX₁.1.max hX₃.1).max measurable_const
  refine ⟨fun a x => 4 * max (max (X₁ (translate (latticeShift (latticeRound x)) a))
      (X₃ (translate (latticeShift (latticeRound x)) a))) c₀, ?_, fun x => ?_, fun a x => ?_, ?_⟩
  · have hg : Measurable fun q : CoefficientField d Λ × LatticeIndex d =>
        4 * max (max (X₁ (translate (latticeShift q.2) q.1)) (X₃ (translate (latticeShift q.2) q.1)))
          c₀ :=
      measurable_from_prod_countable_left
        (f := fun q : CoefficientField d Λ × LatticeIndex d =>
          4 * max (max (X₁ (translate (latticeShift q.2) q.1))
            (X₃ (translate (latticeShift q.2) q.1))) c₀) fun k =>
        (hWm.comp (measurable_translateCoefficient (latticeShift k))).const_mul 4
    exact hg.comp (measurable_fst.prodMk (measurable_latticeRound.comp measurable_snd))
  · have h2 : OsBound P (fun _ : CoefficientField d Λ => c₀) s (c₀ / Real.log 2 ^ s⁻¹) :=
      osBound_of_le_const measurable_const hs hc₀0 (Filter.Eventually.of_forall fun _ => le_rfl)
    exact ((osBound_max (osBound_max hX₁ hX₃) h2).comp_measurePreserving
      (hTmp (latticeRound x))).const_mul (by norm_num)
  · have := (hX₁1 (translate (latticeShift (latticeRound x)) a)).trans
      ((le_max_left _ (X₃ (translate (latticeShift (latticeRound x)) a))).trans
        (le_max_left _ c₀))
    show 1 ≤ 4 * _
    linarith
  · have hall₁ : ∀ᵐ a ∂P, ∀ k : LatticeIndex d, ∀ u ∈ solutionGrowthSpace
        (translate (latticeShift k) a) 1, ∃ p ∈ harmonicPolys (homogenizedMatrix P) 1,
        ∀ R : ℝ, X₁ (translate (latticeShift k) a) ≤ R →
          scalarRms volume (ball 0 R) (fun y => u y - p y) ≤
            C₁ * R ^ (-δ) * scalarRms volume (ball 0 R) p :=
      ae_all_iff.2 fun k => (hTmp k).quasiMeasurePreserving.ae hae₁
    have hall₃ : ∀ᵐ a ∂P, ∀ k : LatticeIndex d, ∀ R : ℝ, X₃ (translate (latticeShift k) a) ≤ R →
        ∀ u, IsSolutionBall (translate (latticeShift k) a) R u →
        ∃ φ ∈ solutionGrowthSpace (translate (latticeShift k) a) 1, ∀ r : ℝ,
          X₃ (translate (latticeShift k) a) ≤ r → r ≤ R →
          scalarRms volume (ball 0 r) (fun y => u y - φ y) ≤
            C₃ * (r / R) ^ 2 * scalarRms volume (ball 0 R) u :=
      ae_all_iff.2 fun k => (hTmp k).quasiMeasurePreserving.ae hae₃
    filter_upwards [hall₁, hall₃] with a ha₁ ha₃ x R hR u hu
    set v := latticeShift (latticeRound x) with hv
    have hR' : 4 * max (max (X₁ (translate v a)) (X₃ (translate v a))) c₀ ≤ R := hR
    have hm1 := le_max_left (X₁ (translate v a)) (X₃ (translate v a))
    have hm3 := le_max_right (X₁ (translate v a)) (X₃ (translate v a))
    have hmm := le_max_left (max (X₁ (translate v a)) (X₃ (translate v a))) c₀
    have hmc := le_max_right (max (X₁ (translate v a)) (X₃ (translate v a))) c₀
    have hX₁0 := hX₁1 (translate v a)
    have hxv : euclideanNorm (x - v) ≤ Real.sqrt d := euclideanNorm_sub_latticeRound_le x
    have hρ3 : 3 * max (max (X₁ (translate v a)) (X₃ (translate v a))) c₀ ≤ R - Real.sqrt d := by
      linarith
    obtain ⟨φ', hφ', hbd⟩ := ha₃ (latticeRound x) (R - Real.sqrt d) (by linarith)
      (fun y => u (v + y)) ((isSolutionBall_translate_iff a v _ u).2
        (hu.mono (ball_sub_subset_ball hxv)))
    obtain ⟨q, hq, hcl⟩ := ha₁ (latticeRound x) φ' hφ'
    refine ⟨fun y => φ' (-v + y), comp_neg_add_mem_solutionGrowthSpace_iii hφ',
      fun r hr hrR => ?_⟩
    have hr' : 4 * max (max (X₁ (translate v a)) (X₃ (translate v a))) c₀ ≤ r := hr
    have hsmall : C₁ * (R - Real.sqrt d) ^ (-δ) ≤ 1 / 2 :=
      mul_rpow_neg_le_half hC₁ hδ0 (by linarith) (by linarith)
    exact hround hu hφ' hq hδ0.le hC₁ hC₃ hsmall hc0 hxv (by linarith) hrR (by linarith)
      (by linarith) (fun t ht => hcl t (by linarith)) (fun t ht1 ht2 => hbd t ht1 ht2)

end QSH
