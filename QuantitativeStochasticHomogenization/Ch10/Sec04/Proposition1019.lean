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
`(s + d)/2` instead of `s`. The bound (2.68) is reached in the printed order: (2.69)
(`blockCoarseDeviation_le_os`), then (2.24), i.e. (2.23) of Remark 2.6 with `r = d/2` and
`ρ = 3^{-mβ(d-s)}`, then (2.65) (`sqrt_le_two_mul_sqrt_add_os`), which also bounds
`blockCoarseDist (□_m)`. The exponents are `β = min(α₀/(2d), 1/d²)` and `α = min(α₀/8, β/2)`, `α₀`
that of `coarseMatrix_entrywise_rate`.
-/

open MeasureTheory

noncomputable section

namespace QSH

open _root_.Homogenization

variable {d : ℕ} {Λ : ℝ}

/-- **Proposition 10.19**, (10.62): see `proposition_10_19_statement`. -/
theorem proposition_10_19 (d : ℕ) (Λ : ℝ) : proposition_10_19_statement d Λ := by
  intro hd
  have h3 : (0 : ℝ) < 3 := by norm_num
  have h31 : (1 : ℝ) ≤ 3 := by norm_num
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  obtain ⟨α₀, hα₀, hα₀', h24⟩ := coarseMatrix_entrywise_rate d Λ
  obtain ⟨K₁, K₂, hK₁, hK₂, hA⟩ := blockHat_responseMaximizer_le d Λ
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = min (α₀ / (2 * d)) (1 / (d : ℝ) ^ 2) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by
    rw [hβ]
    exact lt_min (div_pos hα₀ (by linarith)) (one_div_pos.mpr (pow_pos hd0 2))
  have hb1 : (d : ℝ) * β ≤ α₀ / 2 := by
    have h : β ≤ α₀ / (2 * d) := by rw [hβ]; exact min_le_left _ _
    rw [le_div_iff₀ (by linarith)] at h
    linarith
  have hb2 : (d : ℝ) ^ 2 * β ≤ 1 := by
    have h : β ≤ 1 / (d : ℝ) ^ 2 := by rw [hβ]; exact min_le_right _ _
    rw [le_div_iff₀ (pow_pos hd0 2)] at h
    linarith
  have hb3 : 2 * ((d : ℝ) * β) ≤ 1 := by
    linarith [mul_nonneg (mul_pos hd0 hβ0).le (sub_nonneg.2 hdR)]
  refine ⟨min (α₀ / 8) (β / 2), lt_min (by linarith) (by linarith), ?_, fun s hs hsd => ?_⟩
  · refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ two_pos hd0]
    linarith
  have hds : 0 < (d : ℝ) - s := by linarith
  set α := min (α₀ / 8) (β / 2) with hα
  have hαα : α ≤ α₀ / 8 := min_le_left _ _
  have hαβ : α ≤ β / 2 := min_le_right _ _
  have hα0 : 0 < α := lt_min (by linarith) (by linarith)
  -- Theorem 2.4 at `(s + d)/2`
  obtain ⟨C₄, hC₄, h24s⟩ := h24 ((s + d) / 2) (by linarith) (by linarith)
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = min (α₀ * ((d : ℝ) - (s + d) / 2)) 1 := ⟨_, rfl⟩
  have hγ1 : γ ≤ 1 := by rw [hγ]; exact min_le_right _ _
  have hγα : γ ≤ α₀ * ((d : ℝ) - (s + d) / 2) := by rw [hγ]; exact min_le_left _ _
  have hγds : γ ≤ (d : ℝ) - s := by
    have : α₀ * ((d : ℝ) - (s + d) / 2) ≤ 1 / 2 * ((d : ℝ) - (s + d) / 2) :=
      mul_le_mul_of_nonneg_right hα₀' (by linarith)
    linarith
  -- the exponents: `(d - 2) β (d - s) ≤ γ`, `4 α (d - s) ≤ γ` and `β (d - 1) ≤ 1`
  have hF1 : ((d : ℝ) - 2) * β * ((d : ℝ) - s) ≤ γ := by
    have i2 : ((d : ℝ) - 2) * β * ((d : ℝ) - s) ≤ (d : ℝ) * β * ((d : ℝ) - s) :=
      mul_le_mul_of_nonneg_right (by linarith) hds.le
    have i3 : (d : ℝ) * β * ((d : ℝ) - s) ≤ α₀ / 2 * ((d : ℝ) - s) :=
      mul_le_mul_of_nonneg_right hb1 hds.le
    have i4 : (d : ℝ) * β * ((d : ℝ) - s) ≤ (d : ℝ) * β * d :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_pos hd0 hβ0).le
    rw [hγ]
    refine le_min ?_ ?_ <;> linarith
  have hF2 : 4 * α * ((d : ℝ) - s) ≤ γ := by
    have i1 : α * ((d : ℝ) - s) ≤ α₀ / 8 * ((d : ℝ) - s) := mul_le_mul_of_nonneg_right hαα hds.le
    have i2 : α * ((d : ℝ) - s) ≤ β / 2 * d :=
      mul_le_mul hαβ (by linarith) hds.le (by linarith)
    rw [hγ]
    refine le_min ?_ ?_ <;> linarith
  have hF3 : β * ((d : ℝ) - 1) ≤ 1 := by
    have : (d : ℝ) - 1 ≤ (d : ℝ) ^ 2 := by nlinarith [sq_nonneg ((d : ℝ) - 1)]
    linarith [mul_le_mul_of_nonneg_left this hβ0.le]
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
  -- (2.68)
  obtain ⟨K_E, hK_E, hE⟩ := sqrt_blockCoarseDeviation_le_os (Λ := Λ) (σ := (s + d) / 2) hd hC₄
    hC₄ (by linarith) (by linarith) hγ1
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (1 - (3 : ℝ) ^ (γ / 2 - 1))⁻¹ := ⟨_, rfl⟩
  have hG0 : 0 < G := by
    rw [hG]
    have : (3 : ℝ) ^ (γ / 2 - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (by linarith)
    exact inv_pos.mpr (by linarith)
  have hsC : 0 < √C₄ := Real.sqrt_pos.mpr hC₄
  have hsC2 : 0 ≤ √(2 * C₄) := Real.sqrt_nonneg _
  have hC0 : 0 < 3 + 2 * √(2 * C₄) * G + K_E := by
    have := mul_nonneg (mul_nonneg zero_le_two hsC2) hG0.le
    linarith
  refine ⟨K₁ * (3 + 2 * √(2 * C₄) * G + K_E) + K₂ * (3 * √C₄),
    add_pos (mul_pos hK₁ hC0) (mul_pos hK₂ (by linarith)), fun P hP m => ?_⟩
  have ht0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hT : (3 : ℝ) ^ m = (3 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast 3 m).symm
  have hT0 : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (3 : ℝ) ^ (-((m : ℝ) * β * ((d : ℝ) - s))) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρ]
    exact Real.rpow_le_one_of_one_le_of_nonpos h31
      (neg_nonpos.2 (mul_nonneg (mul_nonneg ht0 hβ0.le) hds.le))
  obtain ⟨V, hVos, hVle⟩ := hE P hP (h24γ P hP) m ρ hρ0 hρ1
  -- (2.65) for `|A(□_m) - Ā| + |A*(□_m)⁻¹ - Ā⁻¹|`
  obtain ⟨hWos, hWle⟩ := sqrt_le_two_mul_sqrt_add_os
    (X := fun a => blockCoarseDist P (triadicCubeDomain d m) a)
    (c := C₄ * (3 : ℝ) ^ (-((m : ℝ) * γ))) (mul_pos hC₄ (Real.rpow_pos_of_pos h3 _))
    (h24γ P hP m)
  have hsq : √(C₄ * (3 : ℝ) ^ (-((m : ℝ) * γ))) = √C₄ * (3 : ℝ) ^ (-((m : ℝ) * (γ / 2))) := by
    rw [Real.sqrt_mul hC₄.le, Real.sqrt_eq_rpow ((3 : ℝ) ^ _), ← Real.rpow_mul h3.le]
    congr 2
    ring
  -- the scales of the random parts
  have hVs : K_E * ρ ^ ((1 - (d : ℝ)) / 2) * (3 : ℝ) ^ (-((m : ℝ) * ((s + d) / 2))) ≤
      K_E * (3 : ℝ) ^ (-((m : ℝ) * s)) := by
    rw [hρ, ← Real.rpow_mul h3.le, mul_assoc, ← Real.rpow_add h3]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h31 ?_) hK_E.le
    linarith [mul_nonneg (mul_nonneg ht0 hds.le) (sub_nonneg.2 hF3)]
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
          linarith [mul_nonneg ht0 (sub_nonneg.2 hγds)]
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
    have i0 := mul_le_mul_of_nonneg_left hVs (mul_pos hK₁ hT0).le
    have i1 := mul_le_mul_of_nonneg_left hWs (mul_pos hK₂ hT0).le
    have e1 : K₁ * (3 : ℝ) ^ m * (K_E * (3 : ℝ) ^ (-((m : ℝ) * s))) =
        K₁ * K_E * ((3 : ℝ) ^ m * (3 : ℝ) ^ (-((m : ℝ) * s))) := by ring
    have e2 : K₂ * (3 : ℝ) ^ m * (√C₄ * (3 : ℝ) ^ (-((m : ℝ) * s))) =
        K₂ * √C₄ * ((3 : ℝ) ^ m * (3 : ℝ) ^ (-((m : ℝ) * s))) := by ring
    rw [e2, hR] at i1
    rw [e1, hR] at i0
    have j1 := mul_nonneg (mul_nonneg hK₁.le
      (add_nonneg (by norm_num : (0 : ℝ) ≤ 3)
        (mul_nonneg (mul_nonneg zero_le_two hsC2) hG0.le))) hR0
    have j2 := mul_nonneg (mul_nonneg hK₂.le hsC.le) hR0
    linarith
  · dsimp only
    refine (hA P hP m a X hX Xs hXs S₁ S₂ hmax).trans (ENNReal.ofReal_le_ofReal ?_)
    have hEa := hVle a
    rw [← hG] at hEa
    -- `ρ^{1-d/2} 3^{-mγ} ≤ (3^{-mγ/4})²`
    have hb : ρ ^ (1 - (d : ℝ) / 2) * (3 : ℝ) ^ (-((m : ℝ) * γ)) ≤
        ((3 : ℝ) ^ (-((m : ℝ) * (γ / 4)))) ^ 2 := by
      rw [hρ, ← Real.rpow_mul h3.le, ← Real.rpow_add h3, ← Real.rpow_natCast,
        ← Real.rpow_mul h3.le]
      refine Real.rpow_le_rpow_of_exponent_le h31 ?_
      push_cast
      linarith [mul_le_mul_of_nonneg_left hF1 ht0]
    have hX10 : 0 ≤ ρ ^ (1 - (d : ℝ) / 2) * (2 * C₄ * G ^ 2 * (3 : ℝ) ^ (-((m : ℝ) * γ))) := by
      exact mul_nonneg (Real.rpow_nonneg hρ0.le _) (mul_nonneg (mul_nonneg
        (mul_nonneg zero_le_two hC₄.le) (sq_nonneg G)) (Real.rpow_nonneg h3.le _))
    have hX1 : ρ ^ (1 - (d : ℝ) / 2) * (2 * C₄ * G ^ 2 * (3 : ℝ) ^ (-((m : ℝ) * γ))) ≤
        (√(2 * C₄) * G * (3 : ℝ) ^ (-((m : ℝ) * (γ / 4)))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]
      have := mul_le_mul_of_nonneg_left hb
        (mul_nonneg (mul_nonneg zero_le_two hC₄.le) (sq_nonneg G))
      linarith
    have hsqrt : √(ρ + ρ ^ (1 - (d : ℝ) / 2) * (2 * C₄ * G ^ 2 * (3 : ℝ) ^ (-((m : ℝ) * γ)))) ≤
        √ρ + √(2 * C₄) * G * (3 : ℝ) ^ (-((m : ℝ) * (γ / 4))) :=
      (sqrt_add_le_add_sqrt' hρ0.le hX10).trans (add_le_add le_rfl
        ((Real.sqrt_le_sqrt hX1).trans_eq (Real.sqrt_sq
          (mul_nonneg (mul_nonneg hsC2 hG0.le) (Real.rpow_nonneg h3.le _)))))
    have hFa : √(blockCoarseDist P (triadicCubeDomain d m) a) ≤
        2 * (√C₄ * (3 : ℝ) ^ (-((m : ℝ) * (γ / 2)))) +
          (√(C₄ * (3 : ℝ) ^ (-((m : ℝ) * γ))))⁻¹ *
            max (blockCoarseDist P (triadicCubeDomain d m) a -
                C₄ * (3 : ℝ) ^ (-((m : ℝ) * γ))) 0 := by
      rw [← hsq]
      exact hWle a
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) := ⟨_, rfl⟩
    rw [← hQ]
    have hmα : (m : ℝ) * (4 * α * ((d : ℝ) - s)) ≤ (m : ℝ) * γ :=
      mul_le_mul_of_nonneg_left hF2 ht0
    have hmα0 : 0 ≤ (m : ℝ) * (α * ((d : ℝ) - s)) := mul_nonneg ht0 (mul_pos hα0 hds).le
    have hmγ : (m : ℝ) * γ ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hγ1 ht0
    have hQ1 : 1 ≤ Q := by
      rw [hQ]
      refine Real.one_le_rpow h31 ?_
      linarith
    have hDQ : (3 : ℝ) ^ m * (3 : ℝ) ^ (-((m : ℝ) * (γ / 2))) ≤ Q := by
      rw [hT, ← Real.rpow_add h3, hQ]
      refine Real.rpow_le_rpow_of_exponent_le h31 ?_
      linarith
    have hD4 : (3 : ℝ) ^ m * (3 : ℝ) ^ (-((m : ℝ) * (γ / 4))) ≤ Q := by
      rw [hT, ← Real.rpow_add h3, hQ]
      refine Real.rpow_le_rpow_of_exponent_le h31 ?_
      linarith
    have hρQ : (3 : ℝ) ^ m * √ρ ≤ Q := by
      rw [hT, hρ, Real.sqrt_eq_rpow, ← Real.rpow_mul h3.le, ← Real.rpow_add h3, hQ]
      refine Real.rpow_le_rpow_of_exponent_le h31 ?_
      have : (m : ℝ) * (α * ((d : ℝ) - s)) ≤ (m : ℝ) * (β / 2 * ((d : ℝ) - s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hαβ hds.le) ht0
      linarith
    have i1 := mul_le_mul_of_nonneg_left (hEa.trans (add_le_add
      (mul_le_mul_of_nonneg_left hsqrt zero_le_two) le_rfl)) (mul_pos hK₁ hT0).le
    have i2 := mul_le_mul_of_nonneg_left hFa (mul_pos hK₂ hT0).le
    have i3 := mul_le_mul_of_nonneg_left hρQ (mul_pos two_pos hK₁).le
    have i4 := mul_le_mul_of_nonneg_left hD4
      (mul_nonneg (mul_nonneg (mul_pos two_pos hK₁).le hsC2) hG0.le)
    have i5 := mul_le_mul_of_nonneg_left hDQ (mul_pos hK₂ hsC).le
    have i6 : K₁ ≤ K₁ * Q := le_mul_of_one_le_right hK₁.le hQ1
    have hKE : 0 ≤ K₁ * K_E * Q := mul_nonneg (mul_nonneg hK₁.le hK_E.le) (by linarith)
    have hK2 : 0 ≤ K₂ * √C₄ * Q := mul_nonneg (mul_nonneg hK₂.le hsC.le) (by linarith)
    linarith

end QSH
