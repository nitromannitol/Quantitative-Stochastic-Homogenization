import QuantitativeStochasticHomogenization.Ch01.Sec04.Corollary114
import QuantitativeStochasticHomogenization.Ch11.Sec03.MinimizerSubcubes

/-!
# The multiscale Poincaré inequality for the minimizer

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 1.4, Corollary 1.14, and Section 11.3, Lemma 11.6, (11.50).

* `exists_scalarRms_le_multiscale_of_H01`: the `H¹₀` form of the multiscale Poincaré inequality
  (1.46): there is `C(d) < ∞` such that, for every `m ∈ ℕ` and `u ∈ H¹₀(□_m)`,
  `‖u‖_{L̲²(□_m)} ≤ C ‖∇u‖_{L̲²(□_m)} +
  C Σ_{n=0}^m 3^n (|Z_n|⁻¹ Σ_{y ∈ Z_n} |(∇u)_{y+□_n}|²)^{1/2}`. It follows as in Corollary 1.14
  from the second part of Lemma 1.13 and Proposition 1.12 for each component of `∇u`, without
  centering since `u` vanishes on the boundary.
* `exists_setAverage_sq_sub_dot_le_of_isMinimizer`: the deterministic form of (11.50). For the
  minimizer `(v, g)` of `μ(□ₙ₊₁, p)`, `⨍ |v - p·x|²` is controlled by the energy `⨍ |g - p|²` and
  by the subadditivity defects of `μ` at all scales `k ≤ n + 1`, since the averages of `g` on the
  subcubes are close to `p` (`Lagrangian.IsMinimizer.sum_euclideanSq_vectorAverage_sub_le`).
  The weighted sum is estimated by the Cauchy–Schwarz inequality
  `(Σ_{k=0}^{n+1} 3^k √(Y_k))² ≤ 3^{n+2}/2 Σ_{k=0}^{n+1} 3^k Y_k`, as in Lemma 2.15.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

open BaseExponent

/-- **The multiscale Poincaré inequality (1.46) for `u ∈ H¹₀(□_m)`, without centering**: from
the second part of Lemma 1.13 and Proposition 1.12, as Corollary 1.14. -/
theorem exists_scalarRms_le_multiscale_of_H01 [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (u : Vec d → ℝ) (g : Vec d → Vec d), H01 (triadicCube d m) u g →
      scalarRms volume (triadicCube d m) u ≤
        C * vectorRms volume (triadicCube d m) g +
          C * ∑ n ∈ Finset.range (m + 1), (3 : ℝ) ^ n *
            √(1 / ((3 : ℝ) ^ (m - n)) ^ d * ∑ k : Fin d → Fin (3 ^ (m - n)),
              euclideanSq (vectorAverage (partitionCube n (m - n) k) g)) := by
  obtain ⟨C₁₂, hC₁₂, h12⟩ := proposition_1_12 (d := d)
  obtain ⟨C₁₃, hC₁₃, h13⟩ := lemma_1_13 (d := d)
  refine ⟨C₁₃ * (d * C₁₂), by positivity, fun m u g hu => ?_⟩
  set T := ∑ n ∈ Finset.range (m + 1), (3 : ℝ) ^ n *
    √(1 / ((3 : ℝ) ^ (m - n)) ^ d * ∑ k : Fin d → Fin (3 ^ (m - n)),
      euclideanSq (vectorAverage (partitionCube n (m - n) k) g)) with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun n _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hR0 : 0 ≤ vectorRms volume (triadicCube d m) g := Real.sqrt_nonneg _
  have hcomp : ∀ i, hatNegativeSobolevNorm (triadicCube d m) (fun x => g x i) ≤
      ENNReal.ofReal (C₁₂ * vectorRms volume (triadicCube d m) g + C₁₂ * T) := by
    intro i
    refine (h12 m (fun x => g x i) (hu.2.1.eval i)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := scalarRms_apply_le_vectorRms hu.2.1 i
    have h2 : ∑ n ∈ Finset.range m, (3 : ℝ) ^ n *
        √(1 / ((3 : ℝ) ^ (m - n)) ^ d * ∑ k : Fin d → Fin (3 ^ (m - n)),
          (⨍ x in partitionCube n (m - n) k, g x i) ^ 2) ≤ T := by
      rw [hT, Finset.sum_range_succ]
      have hlast : 0 ≤ (3 : ℝ) ^ m * √(1 / ((3 : ℝ) ^ (m - m)) ^ d *
          ∑ k : Fin d → Fin (3 ^ (m - m)),
            euclideanSq (vectorAverage (partitionCube m (m - m) k) g)) :=
        mul_nonneg (by positivity) (Real.sqrt_nonneg _)
      refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun n _ => ?_) hlast
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (by positivity)
      exact sq_apply_le_euclideanSq (vectorAverage (partitionCube n (m - n) k) g) i
    have := mul_le_mul_of_nonneg_left h1 hC₁₂
    have := mul_le_mul_of_nonneg_left h2 hC₁₂
    linarith
  have hb0 : 0 ≤ C₁₂ * vectorRms volume (triadicCube d m) g + C₁₂ * T :=
    add_nonneg (mul_nonneg hC₁₂ hR0) (mul_nonneg hC₁₂ hT0)
  have hvec : vectorHatNegativeSobolevNorm (triadicCube d m) g ≤
      ENNReal.ofReal (d * (C₁₂ * vectorRms volume (triadicCube d m) g + C₁₂ * T)) := by
    unfold vectorHatNegativeSobolevNorm
    calc ∑ j, hatNegativeSobolevNorm (triadicCube d m) (fun x => g x j)
        ≤ ∑ _j : Fin d, ENNReal.ofReal (C₁₂ * vectorRms volume (triadicCube d m) g + C₁₂ * T) :=
          Finset.sum_le_sum fun j _ => hcomp j
      _ = ENNReal.ofReal (d * (C₁₂ * vectorRms volume (triadicCube d m) g + C₁₂ * T)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ)
            (f := fun _ : Fin d => C₁₂ * vectorRms volume (triadicCube d m) g + C₁₂ * T)
            (fun j _ => hb0)]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h := ((h13 m u g).2 hu).trans (mul_le_mul' le_rfl hvec)
  rw [← ENNReal.ofReal_mul hC₁₃, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hC₁₃ (mul_nonneg (Nat.cast_nonneg d) hb0))] at h
  calc scalarRms volume (triadicCube d m) u
      ≤ C₁₃ * (d * (C₁₂ * vectorRms volume (triadicCube d m) g + C₁₂ * T)) := h
    _ = C₁₃ * (d * C₁₂) * vectorRms volume (triadicCube d m) g + C₁₃ * (d * C₁₂) * T := by ring

end QSH
