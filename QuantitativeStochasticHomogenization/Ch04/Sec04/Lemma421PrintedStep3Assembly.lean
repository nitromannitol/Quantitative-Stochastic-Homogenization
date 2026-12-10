import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep3Tail
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStep3Transfer

/-!
# Lemma 4.21 by the printed route: Step 3, (4.99) with the remainder bound

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4, proof of Lemma 4.21, Step 3 (AKM.txt 10360-10380).
* (4.94) in the form of Step 2 is `estimate_4_94` with `localizationObjective_le_sq_of_sqrt_le`
  (Lemma421PrintedStep2Os).
* `estimate_4_99_of_statementI`: `estimate_4_99_of_steps` with the remainder `E` of (4.93) for
  `ũ_j - v` bounded by the growth of `ũ_j - v ∈ A_m` (Theorem 3.8 (i)_m and (3.27),
  `remainder_4_93_le_of_statementI`).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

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
