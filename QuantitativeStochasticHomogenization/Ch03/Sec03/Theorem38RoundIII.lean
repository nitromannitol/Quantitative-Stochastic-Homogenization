import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Round

/-!
# Theorem 3.8 `(iii)₁` at every centre

The doubling estimate for the elements of `A_1` at centre `0` and the deterministic rounding step
for `(iii)₁`.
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

end QSH
