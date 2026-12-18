import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientWiden

/-!
# The endpoint of Theorem 3.38

p. xxxv allows Λ = 1. As in the proof of the random scale for Theorem 8.15,
read the same coefficient field with a larger upper bound. The matrix used in
(3.148) and (3.150) is unchanged since every expected Dirichlet energy is unchanged.
-/

open MeasureTheory
open scoped ENNReal

namespace QSH

open Theorem815RandomScale

/-- Theorem 3.38 with the ellipticity bound of p. xxxv and the same dependence
on s as in E-T38c-enlarge. -/
def Theorem338StatementOfOneLe (d : ℕ) : Prop :=
  2 ≤ d → ∀ {Λ : ℝ}, 1 ≤ Λ → ∀ {s : ℝ}, 0 < s → s < d →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ (C : ℕ → ℝ) (Cγ : ℕ → ℝ → ℝ) (CX : ℝ),
      (∀ k, 0 ≤ C k) ∧ (∀ k γ, 0 ≤ Cγ k γ) ∧ 0 < CX ∧
    ∀ e : Vec d, euclideanNorm e = 1 →
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P, ∀ k : ℕ,
      -- (i)_k, (3.148)
      (∀ u ∈ halfSpaceGrowthSpace a e k,
        ∃ p ∈ halfSpaceHarmonicSpace (homogenizedMatrix P) e k, ∀ R : ℝ, X a ≤ R →
          scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - p x) ≤
            C k * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e) p) ∧
      -- (ii)_k
      (∀ p ∈ halfSpaceHarmonicSpace (homogenizedMatrix P) e k,
        ∃ u ∈ halfSpaceGrowthSpace a e k, ∀ R : ℝ, X a ≤ R →
          scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - p x) ≤
            C k * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e) p) ∧
      -- (iii)_k, (3.149)
      (1 ≤ k → ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ R : ℝ, X a ≤ R →
        ∀ g : Vec d → ℝ, ContDiff ℝ k g →
        ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
          H1 (ball 0 R ∩ halfSpace e) u G →
          HasWeakDivergence (ball 0 R ∩ halfSpace e) (fun x => (a x).mulVec (G x))
            (fun _ => 0) →
          VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => u x - g x)
            (fun x => G x - gradient g x) →
          ∃ φ ∈ halfSpaceGrowthSpace a e k, ∀ r : ℝ, X a ≤ r → r ≤ R →
            ENNReal.ofReal (scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => u x - φ x)) ≤
              ENNReal.ofReal (Cγ k γ * (r / R) ^ (k + 1) *
                  scalarRms volume (ball 0 R ∩ halfSpace e) u) +
                ENNReal.ofReal (Cγ k γ * R ^ ((k : ℝ) + γ)) *
                  iteratedHolderSeminorm k γ (ball 0 R ∩ frontier (halfSpace e)) g) ∧
      -- (3.150)
      (FiniteDimensional ℝ
          (classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e k)) ∧
        FiniteDimensional ℝ
          (classSpan ((halfSpace e).indicator ''
            halfSpaceHarmonicSpace (homogenizedMatrix P) e k)) ∧
        Module.finrank ℝ (classSpan ((halfSpace e).indicator '' halfSpaceGrowthSpace a e k)) =
          Module.finrank ℝ (classSpan ((halfSpace e).indicator ''
            halfSpaceHarmonicSpace (homogenizedMatrix P) e k)) ∧
        Module.finrank ℝ (classSpan ((halfSpace e).indicator ''
            halfSpaceHarmonicSpace (homogenizedMatrix P) e k)) =
          if k = 0 then 1 else (d + k - 1).choose k + (d + k - 2).choose (k - 1))
/-- The simultaneous event for every order and the random scale pull back along
the measurable widening map. Its pointwise matrix field is definitionally the original. -/
theorem theorem_3_38_of_one_le {d : ℕ} : Theorem338StatementOfOneLe d := by
  intro hd Λ hΛ s hs hsd
  have h : Λ ≤ Λ + 1 := le_add_of_nonneg_right zero_le_one
  have h' : 1 < Λ + 1 := by linarith
  obtain ⟨δ, hδ, hδ', C, Cγ, CX, hC, hCγ, hCX, hu⟩ :=
    theorem_3_38 hd h' hs hsd
  refine ⟨δ, hδ, hδ', C, Cγ, CX, hC, hCγ, hCX, fun e he P hP => ?_⟩
  obtain ⟨X, hX, hX1, hae⟩ := hu e he _ (lawHypotheses_map_widen h hP)
  rw [homogenizedMatrix_map_widen h (by linarith) P] at hae
  have hm := measurable_coefficientFieldWiden (d := d) h
  exact ⟨fun a => X (coefficientFieldWiden h a), osBound_comp_of_map hm hX,
    fun a => hX1 (coefficientFieldWiden h a), (ae_of_ae_map hm.aemeasurable hae).mono fun _ ha => ha⟩

end QSH
