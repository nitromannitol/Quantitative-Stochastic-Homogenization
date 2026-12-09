import QuantitativeStochasticHomogenization.Ch10.Sec04.Statements
import QuantitativeStochasticHomogenization.Ch10.Sec04.EntrywiseRate
import QuantitativeStochasticHomogenization.Ch10.Sec04.CoarseDeviation
import QuantitativeStochasticHomogenization.Ch10.Sec04.MaximizerHatBound
import QuantitativeStochasticHomogenization.Ch02.Sec03.CoarseDeviationOs

/-!
# Proposition 10.19: the weak convergence of the maximizers of `J(□_m, X, X*)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 10, Section 10.4, Proposition 10.19, (10.62): for `d ≥ 2` there is `α(d, Λ) ∈ (0, 1/d]`
such that for every `s ∈ (0, d)` there is `C(s, d, Λ) < ∞` with, for every law `P` of a general
coefficient field and every `m ∈ ℕ`, a random variable `Y ≤ O₁(C 3^{m - ms})` such that for every
`X, X* ∈ B₁` and every maximizer `S = S(·, □_m, X, X*)` of `J(□_m, X, X*)`,
`‖S - S(X, X*)‖_{Ĥ̲⁻¹(□_m)} + ‖AS - Ā S(X, X*)‖_{Ĥ̲⁻¹(□_m)} ≤ C 3^{m - mα(d-s)} + Y`
(`proposition_10_19`, stated as `proposition_10_19_statement`).

The proof is that of Theorem 2.17 (`theorem_2_17`), with the block versions of its three inputs:
the deterministic bound (2.67) is `blockHat_responseMaximizer_le`, the bound (2.68) of `E(m)` is
`sqrt_blockCoarseDeviation_le_os`, and the rate of Theorem 2.4 is the entrywise rate
`coarseMatrix_entrywise_rate` of the block matrices `A(□_n)`, `A*(□_n)⁻¹`, applied with
`(s + d)/2` instead of `s`. The bound of `blockCoarseDist (□_m)` is (2.65)
(`sqrt_le_two_mul_sqrt_add_os`), and Young's inequality (2.23) of Remark 2.6 is used with
`ρ = 3^{-mβ(d-s)}`, `β = 1/(2(2d - 1))`. The exponent is `α = min(α₀/4, β)`, `α₀` that of
`coarseMatrix_entrywise_rate`.
-/

open MeasureTheory

noncomputable section

namespace QSH

open _root_.Homogenization

variable {d : ℕ} {Λ : ℝ}

/-- ROUTE DEVIATION (rework pending, lc-coord 2026-12-08T20:37Z): the bound (2.67) by the proof of Theorem 2.17, the split through `S(·, Ā⁻¹X*, X*)` and the `J^{1/2}` bound of that piece (AKM 4848-4890) replaced by `blockHat_responseMaximizer_le` from the block multiscale Poincaré inequality and the defect bound, without the split; the printed step is correct.

**Proposition 10.19**, (10.62): see `proposition_10_19_statement`. -/
theorem proposition_10_19 (d : ℕ) (Λ : ℝ) : proposition_10_19_statement d Λ := by
  intro hd
  have h3 : (0 : ℝ) < 3 := by norm_num
  have h31 : (1 : ℝ) ≤ 3 := by norm_num
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨α₀, hα₀, hα₀', h24⟩ := coarseMatrix_entrywise_rate d Λ
  obtain ⟨K₁, K₂, hK₁, hK₂, hA⟩ := blockHat_responseMaximizer_le d Λ
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 1 / (2 * (2 * d - 1)) := ⟨_, rfl⟩
  have h2d1 : (0 : ℝ) < 2 * d - 1 := by linarith
  have hβ0 : 0 < β := by rw [hβ]; exact div_pos one_pos (mul_pos two_pos h2d1)
  have hβ2 : β * (2 * d - 1) = 1 / 2 := by
    rw [hβ, one_div, inv_mul_eq_div, div_eq_iff (mul_pos two_pos h2d1).ne']
    ring
  refine ⟨min (α₀ / 4) β, lt_min (by linarith) hβ0, ?_, fun s hs hsd => ?_⟩
  · refine (min_le_right _ _).trans ?_
    rw [hβ, div_le_div_iff₀ (mul_pos two_pos h2d1) (by linarith)]
    linarith
  have hds : 0 < (d : ℝ) - s := by linarith
  have hαβ : min (α₀ / 4) β ≤ β := min_le_right _ _
  have hαα : min (α₀ / 4) β ≤ α₀ / 4 := min_le_left _ _
  -- Theorem 2.4 at `(s + d)/2`
  obtain ⟨C₄, hC₄, h24s⟩ := h24 ((s + d) / 2) (by linarith) (by linarith)
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = min (α₀ * ((d : ℝ) - (s + d) / 2)) 1 := ⟨_, rfl⟩
  have hγ1 : γ ≤ 1 := by rw [hγ]; exact min_le_right _ _
  have hγα : γ ≤ α₀ * ((d : ℝ) - (s + d) / 2) := by rw [hγ]; exact min_le_left _ _
  have hγds : γ ≤ (d : ℝ) - s := by
    have : α₀ * ((d : ℝ) - (s + d) / 2) ≤ 1 / 2 * ((d : ℝ) - (s + d) / 2) :=
      mul_le_mul_of_nonneg_right hα₀' (by linarith)
    linarith
  have hαγ : min (α₀ / 4) β * ((d : ℝ) - s) ≤ γ / 2 := by
    have i1 : min (α₀ / 4) β * ((d : ℝ) - s) ≤ α₀ / 4 * ((d : ℝ) - s) :=
      mul_le_mul_of_nonneg_right hαα hds.le
    have i2 : min (α₀ / 4) β * ((d : ℝ) - s) ≤ β * ((d : ℝ) - s) :=
      mul_le_mul_of_nonneg_right hαβ hds.le
    have i3 : β * ((d : ℝ) - s) ≤ β * (2 * d - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hβ0.le
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), hγ]
    exact le_min (by linarith) (by linarith)
  have h24γ : ∀ P : Measure (GeneralCoefficientField d Λ), GeneralLawHypotheses P → ∀ n : ℕ,
      OsBound P (fun a =>
        blockFrobeniusDist (a.coarseMatrix (triadicCubeDomain d n)) (effectiveBlockMatrix P) +
          blockFrobeniusDist (a.coarseStarInv (triadicCubeDomain d n))
            (Book.Ch02.blockMatInv (effectiveBlockMatrix P)) -
            C₄ * (3 : ℝ) ^ (-((n : ℝ) * γ))) 1 (C₄ * (3 : ℝ) ^ (-((n : ℝ) * ((s + d) / 2)))) := by
    intro P hP n
    refine (h24s P hP n).of_le (((measurable_blockFrobeniusDist_coarseMatrix _ _).add
      (measurable_blockFrobeniusDist_coarseStarInv _ _)).sub_const _) fun a => ?_
    have hn : (n : ℝ) * γ ≤ (n : ℝ) * α₀ * ((d : ℝ) - (s + d) / 2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hγα (Nat.cast_nonneg n)
    have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h31 (neg_le_neg hn))
      hC₄.le
    linarith
  obtain ⟨K_E, hK_E, hE⟩ := sqrt_blockCoarseDeviation_le_os (Λ := Λ) (σ := (s + d) / 2) hd hC₄ hC₄
    (by linarith) (by linarith) hγ1
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (1 - (3 : ℝ) ^ (γ / 2 - 1))⁻¹ := ⟨_, rfl⟩
  have hG0 : 0 < G := by
    rw [hG]
    have : (3 : ℝ) ^ (γ / 2 - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (by linarith)
    exact inv_pos.mpr (by linarith)
  have hsC : 0 < √C₄ := Real.sqrt_pos.mpr hC₄
  have hsG : 0 < √C₄ * G := mul_pos hsC hG0
  have hC0 : 0 < 2 + √C₄ * G + K_E := by linarith
  refine ⟨K₁ * (2 + √C₄ * G + K_E) + K₂ * (3 * √C₄),
    add_pos (mul_pos hK₁ hC0) (mul_pos hK₂ (by linarith)), fun P hP m => ?_⟩
  set α := min (α₀ / 4) β with hα
  have ht0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hT : (3 : ℝ) ^ m = (3 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 3 m).symm
  have hT0 : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (3 : ℝ) ^ (-((m : ℝ) * β * ((d : ℝ) - s))) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨V, hVos, hVle⟩ := hE P hP (h24γ P hP) m ρ hρ0
  obtain ⟨hWos, hWle⟩ := sqrt_le_two_mul_sqrt_add_os
    (X := fun a => blockCoarseDist P (triadicCubeDomain d m) a)
    (c := C₄ * (3 : ℝ) ^ (-((m : ℝ) * γ))) (mul_pos hC₄ (Real.rpow_pos_of_pos h3 _))
    (h24γ P hP m)
  have hsq : √(C₄ * (3 : ℝ) ^ (-((m : ℝ) * γ))) = √C₄ * (3 : ℝ) ^ (-((m : ℝ) * (γ / 2))) := by
    rw [Real.sqrt_mul hC₄.le, Real.sqrt_eq_rpow ((3 : ℝ) ^ _), ← Real.rpow_mul h3.le]
    congr 2
    ring
  -- the scales of the random parts
  have hVs : K_E * ρ ^ (1 - 2 * (d : ℝ)) * (3 : ℝ) ^ (-((m : ℝ) * ((s + d) / 2))) =
      K_E * (3 : ℝ) ^ (-((m : ℝ) * s)) := by
    rw [mul_assoc, hρ, ← Real.rpow_mul h3.le, ← Real.rpow_add h3]
    congr 2
    linear_combination ((m : ℝ) * ((d : ℝ) - s)) * hβ2
  have hWs : (√(C₄ * (3 : ℝ) ^ (-((m : ℝ) * γ))))⁻¹ *
      (C₄ * (3 : ℝ) ^ (-((m : ℝ) * ((s + d) / 2)))) ≤ √C₄ * (3 : ℝ) ^ (-((m : ℝ) * s)) := by
    have hinv : (√C₄)⁻¹ * C₄ = √C₄ := by
      rw [inv_mul_eq_div, div_eq_iff hsC.ne']
      exact (Real.mul_self_sqrt hC₄.le).symm
    rw [hsq, mul_inv, ← Real.rpow_neg h3.le]
    calc (√C₄)⁻¹ * (3 : ℝ) ^ (-(-((m : ℝ) * (γ / 2)))) *
          (C₄ * (3 : ℝ) ^ (-((m : ℝ) * ((s + d) / 2))))
        = ((√C₄)⁻¹ * C₄) * ((3 : ℝ) ^ (-(-((m : ℝ) * (γ / 2)))) *
            (3 : ℝ) ^ (-((m : ℝ) * ((s + d) / 2)))) := by ring
      _ = √C₄ * (3 : ℝ) ^ (-(-((m : ℝ) * (γ / 2))) + -((m : ℝ) * ((s + d) / 2))) := by
          rw [hinv, ← Real.rpow_add h3]
      _ ≤ √C₄ * (3 : ℝ) ^ (-((m : ℝ) * s)) := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h31 ?_) hsC.le
          nlinarith [mul_nonneg ht0 (sub_nonneg.2 hγds)]
  have hR : (3 : ℝ) ^ m * (3 : ℝ) ^ (-((m : ℝ) * s)) = (3 : ℝ) ^ ((m : ℝ) - m * s) := by
    rw [hT, ← Real.rpow_add h3, ← sub_eq_add_neg]
  have hR0 : 0 ≤ (3 : ℝ) ^ ((m : ℝ) - m * s) := by positivity
  refine ⟨fun a => K₁ * (3 : ℝ) ^ m * V a + K₂ * (3 : ℝ) ^ m *
      ((√(C₄ * (3 : ℝ) ^ (-((m : ℝ) * γ))))⁻¹ *
        max (blockCoarseDist P (triadicCubeDomain d m) a -
            C₄ * (3 : ℝ) ^ (-((m : ℝ) * γ))) 0), ?_,
    fun a X hX Xs hXs S₁ S₂ hmax => ?_⟩
  · refine (osBound_add (hVos.const_mul (mul_pos hK₁ hT0)) (hWos.const_mul (mul_pos hK₂ hT0))
      le_rfl).mono_scale ?_
    rw [hVs]
    have i1 := mul_le_mul_of_nonneg_left hWs (mul_pos hK₂ hT0).le
    have e1 : K₁ * (3 : ℝ) ^ m * (K_E * (3 : ℝ) ^ (-((m : ℝ) * s))) =
        K₁ * K_E * ((3 : ℝ) ^ m * (3 : ℝ) ^ (-((m : ℝ) * s))) := by ring
    have e2 : K₂ * (3 : ℝ) ^ m * (√C₄ * (3 : ℝ) ^ (-((m : ℝ) * s))) =
        K₂ * √C₄ * ((3 : ℝ) ^ m * (3 : ℝ) ^ (-((m : ℝ) * s))) := by ring
    rw [e2, hR] at i1
    rw [e1, hR]
    have j1 := mul_nonneg (mul_nonneg hK₁.le (by linarith : (0 : ℝ) ≤ 2 + √C₄ * G)) hR0
    have j2 := mul_nonneg (mul_nonneg hK₂.le hsC.le) hR0
    linarith
  · dsimp only
    refine (hA P hP m a X hX Xs hXs S₁ S₂ hmax).trans (ENNReal.ofReal_le_ofReal ?_)
    have hEa := hVle a
    have hFa : √(blockCoarseDist P (triadicCubeDomain d m) a) ≤
        2 * (√C₄ * (3 : ℝ) ^ (-((m : ℝ) * (γ / 2)))) +
          (√(C₄ * (3 : ℝ) ^ (-((m : ℝ) * γ))))⁻¹ *
            max (blockCoarseDist P (triadicCubeDomain d m) a -
                C₄ * (3 : ℝ) ^ (-((m : ℝ) * γ))) 0 := by
      rw [← hsq]
      exact hWle a
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) := ⟨_, rfl⟩
    rw [← hQ]
    have hmα : (m : ℝ) * (α * ((d : ℝ) - s)) ≤ (m : ℝ) * (γ / 2) :=
      mul_le_mul_of_nonneg_left hαγ ht0
    have hmγ : (m : ℝ) * γ ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hγ1 ht0
    have hQ1 : 1 ≤ Q := by
      rw [hQ]
      refine Real.one_le_rpow h31 ?_
      linarith
    have hDQ : (3 : ℝ) ^ m * (3 : ℝ) ^ (-((m : ℝ) * (γ / 2))) ≤ Q := by
      rw [hT, ← Real.rpow_add h3, hQ]
      refine Real.rpow_le_rpow_of_exponent_le h31 ?_
      linarith
    have hρQ : (3 : ℝ) ^ m * ρ ≤ Q := by
      rw [hT, hρ, ← Real.rpow_add h3, hQ]
      refine Real.rpow_le_rpow_of_exponent_le h31 ?_
      have : (m : ℝ) * (α * ((d : ℝ) - s)) ≤ (m : ℝ) * (β * ((d : ℝ) - s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hαβ hds.le) ht0
      linarith
    rw [← hG] at hEa
    have i1 := mul_le_mul_of_nonneg_left hEa (mul_pos hK₁ hT0).le
    have i2 := mul_le_mul_of_nonneg_left hFa (mul_pos hK₂ hT0).le
    have i3 := mul_le_mul_of_nonneg_left hDQ (mul_pos (mul_pos hK₁ hsC) hG0).le
    have i4 := mul_le_mul_of_nonneg_left hρQ hK₁.le
    have i5 := mul_le_mul_of_nonneg_left hDQ (mul_pos hK₂ hsC).le
    have i6 : K₁ ≤ K₁ * Q := le_mul_of_one_le_right hK₁.le hQ1
    have hKE : 0 ≤ K₁ * K_E * Q := mul_nonneg (mul_nonneg hK₁.le hK_E.le) (by linarith)
    have hK2 : 0 ≤ K₂ * √C₄ * Q := mul_nonneg (mul_nonneg hK₂.le hsC.le) (by linarith)
    linarith

end QSH
