import QuantitativeStochasticHomogenization.Ch08.Sec02.Theorem83Proved
import QuantitativeStochasticHomogenization.Ch08.Sec04.Theorem812UniformScale
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientWiden

/-!
# The limiting ellipticity ratio in the parabolic estimates

p. xxxv permits equality. Enlarge the recorded upper bound by one while
keeping the same field. The quantitative constants are selected before
the law, and the entire simultaneous event pulls back along the map.
-/

open MeasureTheory Set
open scoped ENNReal

namespace QSH
open Theorem815RandomScale

/-- Theorem 8.3 including the case Λ = 1. -/
def theorem_8_3_random_statement_of_one_le : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → ∀ δ : ℝ, 0 < δ →
  ∀ U : Set (Vec d), IsLipschitzDomain U → U ⊆ triadicCube d 0 →
  ∃ β : ℝ, 0 < β ∧ ∀ σ : ℝ, 0 < σ → σ < d →
  ∀ t₀ t₁ : ℝ, -(1 / 2) ≤ t₀ → t₀ < t₁ → t₁ ≤ 0 →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X : CoefficientField d Λ → ℝ, OsBound P X 1 C ∧ (∀ a, 0 ≤ X a) ∧ ∀ᵐ a ∂P,
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∀ (f : PDE.ParH1Function U (Ioo t₀ t₁)) (G : Vec d × ℝ → Vec d),
    IsParabolicW1pData U (Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f G →
    ∀ uε u : PDE.ParH1Function U (Ioo t₀ t₁),
    IsParabolicDirichletZero U t₀ t₁ (fun z => uε.toFun z - f.toFun z)
      (fun z => uε.grad z - f.grad z) →
    IsParabolicFluxSolution U (Ioo t₀ t₁) uε (fun z => (a (ε⁻¹ • z.1)).mulVec (uε.grad z)) →
    IsParabolicDirichletZero U t₀ t₁ (fun z => u.toFun z - f.toFun z)
      (fun z => u.grad z - f.grad z) →
    IsParabolicFluxSolution U (Ioo t₀ t₁) u
      (fun z => (homogenizedMatrix P).mulVec (u.grad z)) →
      ENNReal.ofReal (scalarRms volume (U ×ˢ Ioo t₀ t₁) (fun z => uε.toFun z - u.toFun z)) +
          timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U (fun z => uε.grad z - u.grad z) +
          timeVectorNegativeSobolevNorm (Ioo t₀ t₁) U
            (fun z => (a (ε⁻¹ • z.1)).mulVec (uε.grad z) -
              (homogenizedMatrix P).mulVec (u.grad z)) ≤
        ENNReal.ofReal C *
          parabolicSobolevNorm (U ×ˢ Ioo t₀ t₁) (ENNReal.ofReal (2 + δ)) f.toFun f.grad G *
          ENNReal.ofReal (ε ^ (β * ((d : ℝ) - σ)) + X a * ε ^ σ)

/-- Transfer the simultaneous estimate along the widening map. -/
theorem theorem_8_3_random_of_one_le : theorem_8_3_random_statement_of_one_le := by
  intro d Λ hd hΛ
  have h : Λ ≤ Λ + 1 := le_add_of_nonneg_right zero_le_one
  have hs : 1 < Λ + 1 := by linarith
  have hm := measurable_coefficientFieldWiden (d := d) h
  intro δ hδ U ho hu
  obtain ⟨β, hb, H⟩ := theorem_8_3_random d _ hd hs δ hδ U ho hu
  refine ⟨β, hb, fun σ hσ hσd t₀ t₁ h₀ ht h₁ => ?_⟩
  obtain ⟨C, hC, hX⟩ := H σ hσ hσd t₀ t₁ h₀ ht h₁
  refine ⟨C, hC, fun P hP => ?_⟩
  obtain ⟨X, hx, hx₀, hae⟩ := hX _ (lawHypotheses_map_widen h hP)
  rw [homogenizedMatrix_map_widen h (by linarith) P] at hae
  exact ⟨fun a => X (coefficientFieldWiden h a), osBound_comp_of_map hm hx,
    fun a => hx₀ (coefficientFieldWiden h a), (ae_of_ae_map hm.aemeasurable hae).mono fun _ ha => ha⟩

/-- Theorem 8.7 including the case Λ = 1. -/
def theorem_8_7_statement_of_one_le : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → ∀ s : ℝ, 0 < s → s < d →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
    ∀ R : ℝ, X a ≤ R →
    ∀ u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioo (-(R ^ 2)) 0),
      IsParabolicSolution a (ball 0 R) (Ioo (-(R ^ 2)) 0) u (fun _ => 0) →
      ∀ r : ℝ, X a ≤ r → r ≤ R →
        1 / r * scalarRms volume (parabolicCylinder d r)
            (fun z => u.toFun z - ⨍ y in parabolicCylinder d r, u.toFun y) ≤
          C / R * scalarRms volume (parabolicCylinder d R)
            (fun z => u.toFun z - ⨍ y in parabolicCylinder d R, u.toFun y)

/-- Transfer the simultaneous estimate along the widening map. -/
theorem theorem_8_7_of_one_le : theorem_8_7_statement_of_one_le := by
  intro d Λ hd hΛ
  have h : Λ ≤ Λ + 1 := le_add_of_nonneg_right zero_le_one
  have hs : 1 < Λ + 1 := by linarith
  have hm := measurable_coefficientFieldWiden (d := d) h
  intro s hs₀ hsd
  obtain ⟨C, hC, hX⟩ := theorem_8_7 d _ hd hs s hs₀ hsd
  refine ⟨C, hC, fun P hP => ?_⟩
  obtain ⟨X, hx, hx₀, hae⟩ := hX _ (lawHypotheses_map_widen h hP)
  exact ⟨fun a => X (coefficientFieldWiden h a), osBound_comp_of_map hm hx,
    fun a => hx₀ (coefficientFieldWiden h a), (ae_of_ae_map hm.aemeasurable hae).mono fun _ ha => ha⟩

/-- Remark 8.8 including the case Λ = 1. -/
def remark_8_8_statement_of_one_le : Prop :=
  ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 ≤ Λ → ∀ s : ℝ, 0 < s → s < d →
  ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
  ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
    ∀ R : ℝ, X a ≤ R →
    (∀ u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioo (-(R ^ 2)) 0),
      IsParabolicSolution a (ball 0 R) (Ioo (-(R ^ 2)) 0) u (fun _ => 0) →
      ∀ r : ℝ, X a ≤ r → r ≤ R →
        1 / r * scalarRms volume (parabolicCylinder d r)
            (fun z => u.toFun z - ⨍ y in parabolicCylinder d r, u.toFun y) ≤
          C / R * scalarRms volume (parabolicCylinder d R)
            (fun z => u.toFun z - ⨍ y in parabolicCylinder d R, u.toFun y)) ∧
    (∀ u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-(R ^ 2)) 0),
      IsParabolicSolution a (ball 0 R) (Ioc (-(R ^ 2)) 0) u (fun _ => 0) →
      ∀ r : ℝ, X a ≤ r → r ≤ R / 2 →
        ∀ᵐ t ∂(volume.restrict (Ioo (-(r ^ 2) / 4) (0 : ℝ))),
          vectorRms volume (ball (0 : Vec d) (r / 2)) (fun x => u.grad (x, t)) ≤
            C * vectorRms volume (parabolicCylinder d R) u.grad)

/-- Transfer the simultaneous estimate along the widening map. -/
theorem remark_8_8_of_one_le : remark_8_8_statement_of_one_le := by
  intro d Λ hd hΛ
  have h : Λ ≤ Λ + 1 := le_add_of_nonneg_right zero_le_one
  have hs : 1 < Λ + 1 := by linarith
  have hm := measurable_coefficientFieldWiden (d := d) h
  intro s hs₀ hsd
  obtain ⟨C, hC, hX⟩ := remark_8_8 d _ hd hs s hs₀ hsd
  refine ⟨C, hC, fun P hP => ?_⟩
  obtain ⟨X, hx, hx₀, hae⟩ := hX _ (lawHypotheses_map_widen h hP)
  exact ⟨fun a => X (coefficientFieldWiden h a), osBound_comp_of_map hm hx,
    fun a => hx₀ (coefficientFieldWiden h a), (ae_of_ae_map hm.aemeasurable hae).mono fun _ ha => ha⟩

/-- Theorem 8.12 including the case Λ = 1. -/
def theorem_8_12_statement_of_one_le (d : ℕ) (Λ s : ℝ) : Prop :=
  2 ≤ d → 1 ≤ Λ → 0 < s → s < d →
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ (C : ℕ → ℝ) (CX : ℝ), (∀ k, 0 ≤ C k) ∧ 0 < CX ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P, ∀ k : ℕ,
      (∀ u ∈ caloricGrowthSpace a k, ∃ p ∈ caloricPolys (homogenizedMatrix P) k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (parabolicCylinder d R) (fun z => u z - p z) ≤
          C k * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) p) ∧
      (∀ p ∈ caloricPolys (homogenizedMatrix P) k, ∃ u ∈ caloricGrowthSpace a k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (parabolicCylinder d R) (fun z => u z - p z) ≤
          C k * R ^ (-δ) * scalarRms volume (parabolicCylinder d R) p) ∧
      (∀ R : ℝ, X a ≤ R → ∀ u, IsCaloricCylinder a R u → ∃ φ ∈ caloricGrowthSpace a k,
        ∀ r : ℝ, X a ≤ r → r ≤ R →
          scalarRms volume (parabolicCylinder d r) (fun z => u z - φ z) ≤
            C k * (r / R) ^ (k + 1) * scalarRms volume (parabolicCylinder d R) u)

/-- Transfer the simultaneous estimate along the widening map. -/
theorem theorem_8_12_of_one_le (d : ℕ) (Λ : ℝ) (s : ℝ) :
    theorem_8_12_statement_of_one_le d Λ s := by
  intro hd hΛ
  have h : Λ ≤ Λ + 1 := le_add_of_nonneg_right zero_le_one
  have hs : 1 < Λ + 1 := by linarith
  have hm := measurable_coefficientFieldWiden (d := d) h
  intro hs₀ hsd
  obtain ⟨δ, hδ, hδ', C, CX, hC, hCX, hX⟩ := theorem_8_12 (d := d) hd hs hs₀ hsd
  refine ⟨δ, hδ, hδ', C, CX, hC, hCX, fun P hP => ?_⟩
  obtain ⟨X, hx, hx₀, hae⟩ := hX _ (lawHypotheses_map_widen h hP)
  rw [homogenizedMatrix_map_widen h (by linarith) P] at hae
  exact ⟨fun a => X (coefficientFieldWiden h a), osBound_comp_of_map hm hx,
    fun a => hx₀ (coefficientFieldWiden h a), (ae_of_ae_map hm.aemeasurable hae).mono fun _ ha => ha⟩

/-- Dimension of the space of caloric functions including the case Λ = 1. -/
def caloricGrowthSpace_dimension_statement_of_one_le (d : ℕ) (Λ : ℝ) : Prop :=
  2 ≤ d → 1 ≤ Λ →
  ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ᵐ a ∂P, ∀ k : ℕ,
    ∃ b : Fin ((d + k).choose d) → Vec d × ℝ → ℝ, (∀ i, b i ∈ caloricGrowthSpace a k) ∧
      (∀ c : Fin ((d + k).choose d) → ℝ,
        (∀ᵐ z ∂(volume.restrict (infiniteParabolicCylinder d)), ∑ i, c i * b i z = 0) →
          c = 0) ∧
      ∀ u ∈ caloricGrowthSpace a k, ∃ c : Fin ((d + k).choose d) → ℝ,
        ∀ᵐ z ∂(volume.restrict (infiniteParabolicCylinder d)), u z = ∑ i, c i * b i z

/-- Transfer the simultaneous estimate along the widening map. -/
theorem caloricGrowthSpace_dimension_of_one_le (d : ℕ) (Λ : ℝ) :
    caloricGrowthSpace_dimension_statement_of_one_le d Λ := by
  intro hd hΛ
  have h : Λ ≤ Λ + 1 := le_add_of_nonneg_right zero_le_one
  have hs : 1 < Λ + 1 := by linarith
  have hm := measurable_coefficientFieldWiden (d := d) h
  intro P hP
  have hae := caloricGrowthSpace_dimension d _ hd hs _ (lawHypotheses_map_widen h hP)
  exact (ae_of_ae_map hm.aemeasurable hae).mono fun _ ha => ha

end QSH
