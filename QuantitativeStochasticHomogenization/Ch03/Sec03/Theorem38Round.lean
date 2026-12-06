import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Lattice
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp

/-!
# Theorem 3.8 for `k = 1`: from lattice centres to arbitrary centres

The deterministic rounding step. If `x` lies within `c` of a centre `v` and `R ≥ c`, then
`B_R(x) ⊆ B_{R+c}(v)` and `B_{R+c}(v) ⊆ B_{R+2c}(x)`. The estimate of Theorem 3.8 `(i)₁` or `(ii)₁`
on `B_{R+c}(v)` therefore gives the same estimate on `B_R(x)` with a larger constant: the
`L̲²` norms of the solution are compared by the volume ratios of nested balls, and those of the
affine function `p` by its growth estimate `scalarRms_poly_growth`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

theorem ball_subset_ball_add_of_euclideanNorm_le {x v : Vec d} {c R : ℝ}
    (h : euclideanNorm (x - v) ≤ c) : ball x R ⊆ ball v (R + c) := by
  intro y hy
  have hy' : euclideanNorm (y - x) < R := hy
  show euclideanNorm (y - v) < R + c
  have e : y - v = (y - x) + (x - v) := by abel
  rw [e]
  exact lt_of_le_of_lt (euclideanNorm_add_le _ _) (add_lt_add_of_lt_of_le hy' h)

theorem memLp_ball_of_mem_solutionGrowthSpace {a : CoefficientField d Λ} {k : ℕ}
    {u : Vec d → ℝ} (hu : u ∈ solutionGrowthSpace a k) (v : Vec d) (ρ : ℝ) :
    MemLp u 2 (volume.restrict (ball v ρ)) := by
  have hsub : ball v ρ ⊆ ball 0 (ρ + euclideanNorm v) :=
    ball_subset_ball_add_of_euclideanNorm_le (by simp)
  by_cases h : 0 < ρ + euclideanNorm v
  · exact (hu.1 _ h).1.mono_measure (Measure.restrict_mono hsub le_rfl)
  · have : ball (0 : Vec d) (ρ + euclideanNorm v) = ∅ := by
      ext y
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hy
      have hy' : euclideanNorm (y - 0) < ρ + euclideanNorm v := hy
      exact absurd (lt_of_le_of_lt (euclideanNorm_nonneg _) hy') h
    have h0 : ball v ρ = ∅ := Set.subset_eq_empty (this ▸ hsub) rfl
    rw [h0]
    simp

theorem memLp_ball_of_mem_harmonicPolys {A : Mat d} {k : ℕ} {p : Vec d → ℝ}
    (hp : p ∈ harmonicPolys A k) (v : Vec d) (ρ : ℝ) :
    MemLp p 2 (volume.restrict (ball v ρ)) := by
  obtain ⟨⟨P, -, hPe⟩, -⟩ := hp
  have hp' : p = fun x => MvPolynomial.eval x P := funext hPe
  subst hp'
  have hsub : ball v ρ ⊆ ball 0 (ρ + euclideanNorm v) :=
    ball_subset_ball_add_of_euclideanNorm_le (by simp)
  exact (memLp_eval_ball P _).mono_measure (Measure.restrict_mono hsub le_rfl)

/-- The rounding step for `(i)₁` and `(ii)₁`: an estimate of the form
`‖u - p‖ ≤ C ρ^{-δ} ‖p‖` on `B_{R+c}(v)` gives the same estimate on `B_R(x)` with the constant
`K C`, for `|x - v| ≤ c ≤ R`. -/
theorem scalarRms_ball_round_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a : CoefficientField d Λ} {A : Mat d}
    {u p : Vec d → ℝ} {x v : Vec d} {c R δ C : ℝ}, u ∈ solutionGrowthSpace a 1 →
    p ∈ harmonicPolys A 1 → 0 ≤ δ → 0 ≤ C → euclideanNorm (x - v) ≤ c → c ≤ R → 0 < R →
    scalarRms volume (ball v (R + c)) (fun y => u y - p y) ≤
      C * (R + c) ^ (-δ) * scalarRms volume (ball v (R + c)) p →
    scalarRms volume (ball x R) (fun y => u y - p y) ≤
      K * C * R ^ (-δ) * scalarRms volume (ball x R) p := by
  obtain ⟨C₁, hC₁, hgr⟩ := scalarRms_poly_growth (d := d) 1
  refine ⟨2 ^ d * (3 * C₁), by positivity, ?_⟩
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
  -- numerical bounds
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
  have a3 : (R + c + c) / R ≤ 3 := (div_le_iff₀ hR0).2 (by linarith)
  have a4 : (R + c) ^ (-δ) ≤ R ^ (-δ) := Real.rpow_le_rpow_of_nonpos hR0 hρR (by linarith)
  have hs : Real.sqrt (2 ^ d) * Real.sqrt (2 ^ d) = 2 ^ d := Real.mul_self_sqrt h2
  have hsq0 : 0 ≤ Real.sqrt (2 ^ d) := Real.sqrt_nonneg _
  have hM1 : M ≤ Real.sqrt (2 ^ d) * (C₁ * 3 * N) := by
    refine S3.trans ?_
    refine mul_le_mul a2 (S4.trans ?_) (scalarRms_nonneg _ _) hsq0
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a3 hC₁) hN0
  have hrp0 : 0 ≤ R ^ (-δ) := (Real.rpow_pos_of_pos hR0 _).le
  calc scalarRms volume (ball x R) (fun y => u y - p y)
      ≤ Real.sqrt ((R + c) ^ d / R ^ d) * (C * (R + c) ^ (-δ) * M) := S1.trans
        (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
    _ ≤ Real.sqrt (2 ^ d) * (C * R ^ (-δ) * (Real.sqrt (2 ^ d) * (C₁ * 3 * N))) := by
        refine mul_le_mul a1 ?_ (mul_nonneg (mul_nonneg hC (Real.rpow_pos_of_pos hρ0 _).le) hM0)
          hsq0
        exact mul_le_mul (mul_le_mul_of_nonneg_left a4 hC) hM1 hM0 (mul_nonneg hC hrp0)
    _ = (Real.sqrt (2 ^ d) * Real.sqrt (2 ^ d)) * (C * R ^ (-δ) * (C₁ * 3 * N)) := by ring
    _ = 2 ^ d * (3 * C₁) * C * R ^ (-δ) * N := by rw [hs]; ring

end QSH
