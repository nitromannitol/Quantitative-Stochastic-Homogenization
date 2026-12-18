import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientWiden
import QuantitativeStochasticHomogenization.Ch03.Sec02.Theorem33
import QuantitativeStochasticHomogenization.Ch03.Sec03.Corollary310

/-!
# Interior regularity and approximation including unit ellipticity

All four estimates are invariant under increasing the upper ellipticity
bound. The relative law and the random minimal scales are pulled back to the
original coefficient space, preserving the uniform quantifiers.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal
noncomputable section
namespace QSH
open Theorem815RandomScale
variable {d : ℕ} {Λ : ℝ}

/-- Proposition 3.2 including `Λ = 1`. -/
theorem proposition_3_2_of_one_le (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ α : ℝ, 0 < α ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
        ∀ R : ℝ, X a ≤ R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        MemLp u 2 (volume.restrict (ball 0 R)) →
        (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 R))) →
        HasWeakGradient (ball 0 R) u g →
        HasWeakDivergence (ball 0 R) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
        ∃ (uh : Vec d → ℝ) (gh : Vec d → Vec d), MemLp uh 2 (volume.restrict (ball 0 (R / 2))) ∧
          (∀ i, MemLp (fun x => gh x i) 2 (volume.restrict (ball 0 (R / 2)))) ∧
          HasWeakGradient (ball 0 (R / 2)) uh gh ∧
          HasWeakDivergence (ball 0 (R / 2)) (fun x => (homogenizedMatrix P).mulVec (gh x))
            (fun _ => 0) ∧
          scalarRms volume (ball 0 (R / 2)) (fun x => u x - uh x) ≤
            C * R ^ (-(α * ((d : ℝ) - s))) *
              scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y) := by
  have h : Λ ≤ Λ + 1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨α, hα, hs⟩ := proposition_3_2 (Λ := Λ + 1) hd (by linarith)
  refine ⟨α, hα, fun s hs0 hsd => ?_⟩
  obtain ⟨C, hC, hP⟩ := hs s hs0 hsd
  refine ⟨C, hC, fun P hLaw => ?_⟩
  obtain ⟨X, hX, hX1, hae⟩ := hP _ (lawHypotheses_map_widen h hLaw)
  rw [homogenizedMatrix_map_widen h (by linarith) P] at hae
  have hm := measurable_coefficientFieldWiden (d := d) h
  exact ⟨fun a => X (coefficientFieldWiden h a), osBound_comp_of_map hm hX,
    fun a => hX1 _, (ae_of_ae_map hm.aemeasurable hae).mono fun _ ha => ha⟩

/-- Theorem 3.3 including `Λ = 1`. -/
theorem theorem_3_3_of_one_le (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
        ∀ R : ℝ, X a ≤ R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        MemLp u 2 (volume.restrict (ball 0 R)) →
        (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 R))) →
        HasWeakGradient (ball 0 R) u g →
        HasWeakDivergence (ball 0 R) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
        ∀ r : ℝ, X a ≤ r → r ≤ R →
          1 / r * scalarRms volume (ball 0 r) (fun x => u x - ⨍ y in ball 0 r, u y) ≤
            C / R * scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y) ∧
          scalarRms volume (ball 0 r) u ≤ C * scalarRms volume (ball 0 R) u := by
  have h : Λ ≤ Λ + 1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨C, hC, hP⟩ := theorem_3_3 (Λ := Λ + 1) hd (by linarith) hs hsd
  refine ⟨C, hC, fun P hLaw => ?_⟩
  obtain ⟨X, hX, hX1, hae⟩ := hP _ (lawHypotheses_map_widen h hLaw)
  have hm := measurable_coefficientFieldWiden (d := d) h
  exact ⟨fun a => X (coefficientFieldWiden h a), osBound_comp_of_map hm hX,
    fun a => hX1 _, (ae_of_ae_map hm.aemeasurable hae).mono fun _ ha => ha⟩

/-- Lemma 3.9 including `Λ = 1`. -/
theorem lemma_3_9_of_one_le (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (C : ℕ → ℝ) (CX : ℝ), (∀ k, 0 ≤ C k) ∧ 0 < CX ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P, ∀ k : ℕ,
        ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k →
        ∃ u ∈ solutionGrowthSpaceSource a (homogenizedMatrix P) k
            (fun x => MvPolynomial.eval x Q),
          ∀ R : ℝ, X a ≤ R →
            scalarRms volume (ball 0 R) (fun x => u x - MvPolynomial.eval x Q) ≤
              C k * R ^ (-δ) * scalarRms volume (ball 0 R) (fun x => MvPolynomial.eval x Q) := by
  have h : Λ ≤ Λ + 1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨δ, hδ, C, CX, hC, hCX, hP⟩ := lemma_3_9 (Λ := Λ + 1) hd (by linarith) hs hsd
  refine ⟨δ, hδ, C, CX, hC, hCX, fun P hLaw => ?_⟩
  obtain ⟨X, hX, hX1, hae⟩ := hP _ (lawHypotheses_map_widen h hLaw)
  rw [homogenizedMatrix_map_widen h (by linarith) P] at hae
  have hm := measurable_coefficientFieldWiden (d := d) h
  exact ⟨fun a => X (coefficientFieldWiden h a), osBound_comp_of_map hm hX,
    fun a => hX1 _, (ae_of_ae_map hm.aemeasurable hae).mono fun _ ha => ha⟩

/-- Corollary 3.10 including `Λ = 1`. -/
theorem corollary_3_10_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ (C : ℕ → ℝ) (CX : ℝ), (∀ k, 0 ≤ C k) ∧ 0 < CX ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P, ∀ k : ℕ,
      -- (i)_k, (3.78)
      (∀ u, (∃ p' ∈ polynomialFunctions d k,
          u ∈ solutionGrowthSpaceSource a (homogenizedMatrix P) k p') →
        ∃ p ∈ polynomialFunctions d k, u ∈ solutionGrowthSpaceSource a (homogenizedMatrix P) k p ∧
          ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
            C k * R ^ (-δ) * scalarRms volume (ball 0 R) p) ∧
      -- (ii)_k
      (∀ p ∈ polynomialFunctions d k,
        ∃ u ∈ solutionGrowthSpaceSource a (homogenizedMatrix P) k p,
          ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
            C k * R ^ (-δ) * scalarRms volume (ball 0 R) p) ∧
      -- (iii)_k, (3.79)
      (∀ R : ℝ, X a ≤ R → ∀ p ∈ polynomialFunctions d k, ∀ u,
        IsSourceSolutionBall a (homogenizedMatrix P) p R u →
        ∃ φ ∈ solutionGrowthSpaceSource a (homogenizedMatrix P) k p,
          ∀ r : ℝ, X a ≤ r → r ≤ R →
            scalarRms volume (ball 0 r) (fun x => u x - φ x) ≤
              C k * (r / R) ^ (k + 1) * scalarRms volume (ball 0 R) u +
              C k * (r / R) ^ (k + 1) * ∑ j ∈ Finset.range k, R ^ (j + 2) *
                ⨆ x : ball (0 : Vec d) R,
                  ‖iteratedFDeriv ℝ j (divergenceRhs (homogenizedMatrix P) p) x.1‖) := by
  have h : Λ ≤ Λ + 1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨δ, hδ, hδ', C, CX, hC, hCX, hP⟩ := corollary_3_10 (Λ := Λ + 1) hd (by linarith) hs hsd
  refine ⟨δ, hδ, hδ', C, CX, hC, hCX, fun P hLaw => ?_⟩
  obtain ⟨X, hX, hX1, hae⟩ := hP _ (lawHypotheses_map_widen h hLaw)
  rw [homogenizedMatrix_map_widen h (by linarith) P] at hae
  have hm := measurable_coefficientFieldWiden (d := d) h
  exact ⟨fun a => X (coefficientFieldWiden h a), osBound_comp_of_map hm hX,
    fun a => hX1 _, (ae_of_ae_map hm.aemeasurable hae).mono fun _ ha => ha⟩

end QSH
