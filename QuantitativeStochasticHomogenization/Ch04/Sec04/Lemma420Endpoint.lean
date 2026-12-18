import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma420
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientWiden

/-!
# Lemma 4.20 including unit ellipticity

The weighted spatial-average estimate is invariant under widening the
ellipticity upper bound. The stochastic scale of the widened law pulls back
to the original coefficient space.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace QSH
open Theorem815RandomScale
variable {d : ℕ}

/-- Lemma 4.20 with the non-strict ellipticity bound. -/
theorem lemma_4_20_of_one_le (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) :
    ∃ σ₀ C θ : ℝ, 0 < σ₀ ∧ σ₀ ≤ 1 / 2 ∧ 0 < C ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧
      ∀ s : ℝ, 0 < s → s < d → ∃ CX : ℝ, 0 < CX ∧
        ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
          ∀ v ∈ solutionGrowthSpace a k, ∀ r : ℝ, X a ≤ r →
            ∫⁻ y, ENNReal.ofReal (expMask d r y * v y ^ 2) < ⊤ ∧
            ∀ σ : ℝ, 0 < σ → σ ≤ σ₀ →
              ∫⁻ y, ENNReal.ofReal (expMask d r y * v y ^ 2) ≤
                ENNReal.ofReal (C * r ^ (-(d : ℝ))) *
                  ∫⁻ y in ball 0 (r / θ), ENNReal.ofReal (heatSmooth ((σ * r) ^ 2) v y ^ 2) := by
  have h : Λ ≤ Λ + 1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨σ₀, C, θ, hσ₀, hσ₁, hC, hθ, hθ₁, hscale⟩ :=
    lemma_4_20 (Λ := Λ+1) hd (by linarith) k
  refine ⟨σ₀, C, θ, hσ₀, hσ₁, hC, hθ, hθ₁, fun s hs hsd => ?_⟩
  obtain ⟨CX, hCX, hP⟩ := hscale s hs hsd
  refine ⟨CX, hCX, fun P hP₀ => ?_⟩
  obtain ⟨X, hX, hX1, hXae⟩ := hP _ (lawHypotheses_map_widen h hP₀)
  have hm := measurable_coefficientFieldWiden (d := d) h
  refine ⟨fun a => X (coefficientFieldWiden h a), osBound_comp_of_map hm hX,
    fun a => hX1 _, (ae_of_ae_map hm.aemeasurable hXae).mono fun a ha => ?_⟩
  intro v hv r hr
  exact ha v hv r hr

end QSH
