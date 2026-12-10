import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep3Tail
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep3Transfer
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep2
import QuantitativeStochasticHomogenization.Ch04.Sec04.MinimizerComparison

/-!
# Lemma 4.21 by the printed route: Step 3, assembled with Step 2 and the remainder bound

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4, proof of Lemma 4.21, Step 3 (AKM.txt 10360-10380).
* `estimate_4_94_of_step2`: (4.94) in the form of Step 2. For the coordinate minimizer `w_j` and
  `v_j ∈ A_1` normalized by `c` ((4.96)), the minimality (4.95) gives
  `I[w_j - (v_j - c)] ≤ 4 I[v_j - c - ℓ_{e_j}]`, and Step 2 bounds `√I[v_j - c - ℓ_{e_j}] ≤ X`.
  So the localized average of `|Φ_{σS} ∗ 1_{B_T}(w_j - (v_j - c))|²` is at most `4 X²`.
* `estimate_4_99_of_statementI`: `estimate_4_99_of_steps` with the remainder `E` of (4.93) for
  `ũ_j - v` bounded by the growth of `ũ_j - v ∈ A_m` (Theorem 3.8 (i)_m and (3.27),
  `remainder_4_93_le_of_statementI`).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **(4.94) in the form of Step 2**: the minimality (4.95) of `w_j` against the restriction of
`v - c` (`v ∈ A_1`, admissible) and Step 2's bound `√I[v - c - ℓ_{e_j}] ≤ X` give the hypothesis
(4.94) of `estimate_4_99_of_steps` for `w_j - (v - c)` with `B = 4 X²`. -/
theorem estimate_4_94_of_step2 {Λ : ℝ} {a : CoefficientField d Λ} {T S σ θ C₀ X c : ℝ}
    {j : Fin d} {w : LocalHarmonic a 0 T} (hσ : 0 < σ) (hS : 0 < S) (hθ : 0 < θ) (hT : 0 < T)
    (hw : IsCoordinateMinimizer S σ θ C₀ j w) (v : HarmonicA1 a)
    (hadm : vectorRms volume (ball 0 T) v.grad ≤ C₀)
    (hX : Real.sqrt (localizationObjective 0 T S σ θ (fun x => v.potential x - c - (x - 0) j)) ≤ X)
    (hi : IntegrableOn (fun y => heatSmooth ((σ * S) ^ 2)
      ((ball 0 T).indicator fun x => w.potential x - (v.potential x - c)) y ^ 2)
      (ball (0 : Vec d) (S / θ))) :
    (volume (ball (0 : Vec d) (S / θ)))⁻¹ * ∫⁻ y in ball 0 (S / θ),
        ENNReal.ofReal (heatSmooth ((σ * S) ^ 2)
          ((ball 0 T).indicator fun x => w.potential x - (v.potential x - c)) y ^ 2) ≤
      ENNReal.ofReal (4 * X ^ 2) := by
  have hσS : σ * S ≠ 0 := (mul_pos hσ hS).ne'
  have hcmp := hw.localizationObjective_sub_le hσS (h := v.restrictBall hT c) hadm
  have h0 : 0 ≤ localizationObjective 0 T S σ θ (fun x => v.potential x - c - (x - 0) j) :=
    setAverage_nonneg_of_nonneg fun y => sq_nonneg _
  have hsq : localizationObjective 0 T S σ θ (fun x => v.potential x - c - (x - 0) j) ≤ X ^ 2 := by
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hX 2
  rw [← ofReal_localizationObjective_eq hS hθ hi]
  refine ENNReal.ofReal_le_ofReal (hcmp.trans ?_)
  exact mul_le_mul_of_nonneg_left hsq (by norm_num)

/-- **(4.99), with the remainder of (4.93) bounded by Theorem 3.8 (i)_m**: the hypotheses of
`estimate_4_99_of_steps`, except that the remainder hypothesis `E` for `ũ - v` is replaced by
(3.40) for `ũ - v ∈ A_m` above `X ≤ T` (a polynomial `p ∈ Ā_m` with
`‖ũ - v - p‖_{L̲²(B_R)} ≤ C_I R^{-δ} ‖p‖_{L̲²(B_R)}`, `C_I T^{-δ} ≤ ½`). Then
`∫_{B_S} (w - v)² ≤ C (1 + C₂) S^d (B + K² (S/T)^{2m} S²
  + K₁ (1 + C_I)² ‖ũ - v‖²_{L̲²(B_T)} (S/T)^{2m} e^{-(T/S)²/(2c)})`. -/
theorem estimate_4_99_of_statementI {σ θ : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (m : ℕ) :
    ∃ C c K₁ : ℝ, 0 < C ∧ 0 < c ∧ 0 ≤ K₁ ∧ ∀ (S T K B C₂ : ℝ), 0 < S → S ≤ T → 0 ≤ B →
      0 ≤ C₂ → ∀ w u v : Vec d → ℝ, AEStronglyMeasurable w volume →
      AEStronglyMeasurable u volume → AEStronglyMeasurable v volume →
      ∫⁻ x in ball 0 T, ENNReal.ofReal (w x ^ 2) < ⊤ →
      ∫⁻ x in ball 0 T, ENNReal.ofReal (u x ^ 2) < ⊤ →
      ∫⁻ x in ball 0 T, ENNReal.ofReal (v x ^ 2) < ⊤ →
      -- (4.100)
      (∀ t, S ≤ t → t ≤ T → ∫⁻ x in ball 0 t, ENNReal.ofReal ((w x - u x) ^ 2) ≤
        ENNReal.ofReal (t ^ d * (K * (t / T) ^ (m + 1) * T) ^ 2)) →
      -- (4.94)
      (volume (ball (0 : Vec d) (S / θ)))⁻¹ * ∫⁻ y in ball 0 (S / θ),
          ENNReal.ofReal (heatSmooth ((σ * S) ^ 2)
            ((ball 0 T).indicator fun x => w x - v x) y ^ 2) ≤ ENNReal.ofReal B →
      -- (4.73) at `r = S` for `ũ - v`
      ∫⁻ y, ENNReal.ofReal (expMask d S y * (u y - v y) ^ 2) < ⊤ →
      ∫⁻ y, ENNReal.ofReal (expMask d S y * (u y - v y) ^ 2) ≤
        ENNReal.ofReal (C₂ * S ^ (-(d : ℝ))) * ∫⁻ y in ball 0 (S / θ),
          ENNReal.ofReal (heatSmooth ((σ * S) ^ 2) (fun x => u x - v x) y ^ 2) →
      -- (3.40) for `ũ - v ∈ A_m` above `X ≤ T`
      ∀ (A : Mat d) (CI δ X : ℝ) (p : Vec d → ℝ), 0 ≤ CI → 0 < δ → 1 ≤ X → X ≤ T →
      CI * T ^ (-δ) ≤ 1 / 2 →
      (∀ R : ℝ, 0 < R → MemLp (fun x => u x - v x) 2 (volume.restrict (ball 0 R))) →
      p ∈ harmonicPolys A m →
      (∀ R : ℝ, X ≤ R → scalarRms volume (ball 0 R) (fun x => (u x - v x) - p x) ≤
        CI * R ^ (-δ) * scalarRms volume (ball 0 R) p) →
      ∫⁻ x in ball 0 S, ENNReal.ofReal ((w x - v x) ^ 2) ≤
        ENNReal.ofReal (C * (1 + C₂) * S ^ d * (B + K ^ 2 * (S / T) ^ (2 * m) * S ^ 2 +
          K₁ * (1 + CI) ^ 2 * scalarRms volume (ball 0 T) (fun x => u x - v x) ^ 2 *
            (S / T) ^ (2 * m) * Real.exp (-(T / S) ^ 2 / (2 * c)))) := by
  obtain ⟨C, c, hC, hc, h99⟩ := estimate_4_99_of_steps (d := d) hσ hθ hθ1 m
  obtain ⟨K₁, hK₁, hrem⟩ := remainder_4_93_le_of_statementI (d := d) hc m
  refine ⟨C, c, K₁, hC, hc, hK₁, fun S T K B C₂ hS hST hB hC₂ w u v hw hu hv hwT huT hvT
    h4100 h494 hfin h473 A CI δ X p hCI hδ hX1 hXT hsmall hm hp hI => ?_⟩
  have hE := hrem A CI δ X S T (fun x => u x - v x) p hCI hδ hX1 hXT hS hST hsmall hm hp hI
  have hT : 0 < T := lt_of_lt_of_le hS hST
  exact h99 S T K B _ C₂ hS hST hB (by positivity) hC₂ w u v hw hu hv hwT huT hvT h4100 h494
    hfin h473 hE

end QSH
