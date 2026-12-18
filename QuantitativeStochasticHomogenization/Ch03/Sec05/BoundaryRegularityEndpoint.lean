import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientWiden
import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem326Final

/-!
# Boundary homogenization and regularity including unit ellipticity

The ellipticity upper bound can be increased without changing the field or the
homogenized matrix. The random radii in Lemma 3.31 and Theorem 3.26 pull back along
this widening. The domain, traces, estimates and all spatial scales are the same.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace QSH

open Theorem815RandomScale

/-- Lemma 3.31 with `1 ≤ Λ`, retaining the local boundary condition and the bound on `εR`
from E-3.31-bc and E3-31-large. -/
def lemma_3_31_statement_of_one_le : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → ∃ α : ℝ, 0 < α ∧
  ∀ (s : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 0 < s → s < d → 0 < γ → γ ≤ 1 →
    IsCkAlphaDomain 1 γ U → (0 : Vec d) ∈ frontier U →
  ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ R : ℝ, X a ≤ R → ε * R ≤ T →
      ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
      ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
        H1 (ball 0 (ε * R) ∩ U) u G →
        HasWeakDivergence (ball 0 (ε * R) ∩ U) (fun x => (a.field (ε⁻¹ • x)).mulVec (G x))
          (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 (ε * R)) U (fun x => u x - g x)
          (fun x => G x - gradient g x) →
        ∃ (ubar : Vec d → ℝ) (Gbar : Vec d → Vec d),
          H1 (ball 0 (ε * R / 2) ∩ U) ubar Gbar ∧
          HasWeakDivergence (ball 0 (ε * R / 2) ∩ U)
            (fun x => (homogenizedMatrix P).mulVec (Gbar x)) (fun _ => 0) ∧
          VanishesOnFrontierWithin (ball 0 (ε * R / 2)) U (fun x => ubar x - u x)
            (fun x => Gbar x - G x) ∧
          ENNReal.ofReal (scalarRms volume (ball 0 (ε * R / 2) ∩ U) (fun x => u x - ubar x)) ≤
            ENNReal.ofReal (C * R ^ (-(α * (d - s)))) *
              (ENNReal.ofReal (scalarRms volume (ball 0 (ε * R) ∩ U) (fun x => u x - g 0)) +
                ENNReal.ofReal (ε * R) *
                  ⨆ x ∈ ball (0 : Vec d) (ε * R) ∩ frontier U,
                    ENNReal.ofReal (euclideanNorm (gradient g x)))

/-- Theorem 3.26 with `1 ≤ Λ`, on the bounded domains of E-3.26-bounded. -/
def theorem_3_26_statement_of_one_le : Prop :=
  ∀ (d : ℕ) (Λ s : ℝ) (γ : ℝ≥0) (U : Set (Vec d)), 2 ≤ d → 1 ≤ Λ → 0 < s → s < d → 0 < γ →
    γ ≤ 1 → IsCkAlphaDomain 1 γ U → Bornology.IsBounded U → (0 : Vec d) ∈ frontier U →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ R : ℝ, 2 * ε * X a ≤ R →
      ∀ g : Vec d → ℝ, ContDiff ℝ 1 g →
      ∀ (u : Vec d → ℝ) (G : Vec d → Vec d),
        H1 (ball 0 R ∩ U) u G →
        HasWeakDivergence (ball 0 R ∩ U) (fun x => (a.field (ε⁻¹ • x)).mulVec (G x))
          (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 R) U (fun x => u x - g x)
          (fun x => G x - gradient g x) →
        ∀ r : ℝ, ε * X a ≤ r → r ≤ R / 2 →
          ENNReal.ofReal (1 / r * scalarRms volume (ball 0 r ∩ U) (fun x => u x - g 0)) ≤
            ENNReal.ofReal (C / R * scalarRms volume (ball 0 R ∩ U) (fun x => u x - g 0)) +
            ENNReal.ofReal (C * R ^ (γ : ℝ)) *
              holderSeminorm (γ : ℝ) (ball 0 R ∩ U) (gradient g) +
            ENNReal.ofReal C *
              ⨆ x ∈ ball (0 : Vec d) R ∩ U, ENNReal.ofReal (euclideanNorm (gradient g x))

/-- **Lemma 3.31**, (3.134)–(3.136), including the unit endpoint. -/
theorem lemma_3_31_of_one_le : lemma_3_31_statement_of_one_le := by
  intro d Λ hd hΛ
  have h : Λ ≤ Λ + 1 := le_add_of_nonneg_right zero_le_one
  have hΛ' : 1 < Λ + 1 := by linarith
  obtain ⟨α, hα, hL⟩ := lemma_3_31 d (Λ + 1) hd hΛ'
  refine ⟨α, hα, fun s γ U hs hsd hγ hγ1 hU h0 => ?_⟩
  obtain ⟨C, T, hC, hT, hP⟩ := hL s γ U hs hsd hγ hγ1 hU h0
  refine ⟨C, T, hC, hT, fun P hLaw => ?_⟩
  obtain ⟨X, hX, hX1, hae⟩ := hP _ (lawHypotheses_map_widen h hLaw)
  rw [homogenizedMatrix_map_widen h (by linarith) P] at hae
  have hm := measurable_coefficientFieldWiden (d := d) h
  exact ⟨fun a => X (coefficientFieldWiden h a), osBound_comp_of_map hm hX,
    fun a => hX1 _, (ae_of_ae_map hm.aemeasurable hae).mono fun _ ha => ha⟩

/-- **Theorem 3.26**, (3.112)–(3.114), including the unit endpoint. -/
theorem theorem_3_26_of_one_le : theorem_3_26_statement_of_one_le := by
  intro d Λ s γ U hd hΛ hs hsd hγ hγ1 hU hUb h0
  have h : Λ ≤ Λ + 1 := le_add_of_nonneg_right zero_le_one
  have hΛ' : 1 < Λ + 1 := by linarith
  obtain ⟨C, hC, hP⟩ := theorem_3_26 d (Λ + 1) s γ U hd hΛ' hs hsd hγ hγ1 hU hUb h0
  refine ⟨C, hC, fun P hLaw => ?_⟩
  obtain ⟨X, hX, hX1, hae⟩ := hP _ (lawHypotheses_map_widen h hLaw)
  have hm := measurable_coefficientFieldWiden (d := d) h
  exact ⟨fun a => X (coefficientFieldWiden h a), osBound_comp_of_map hm hX,
    fun a => hX1 _, (ae_of_ae_map hm.aemeasurable hae).mono fun _ ha => ha⟩

end QSH
