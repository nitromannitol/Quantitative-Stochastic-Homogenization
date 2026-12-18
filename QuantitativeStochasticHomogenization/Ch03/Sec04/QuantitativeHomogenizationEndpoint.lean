import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientWiden
import QuantitativeStochasticHomogenization.Ch02.Sec03.LipschitzTheorem218
import QuantitativeStochasticHomogenization.Ch02.Sec03.Theorem217

/-!
# Quantitative homogenization estimates at the unit ellipticity endpoint

Increasing the upper ellipticity bound preserves the coefficient matrix,
the energies, and the homogenized matrix. Pull back the strict-bound laws
and their stochastic bounds. The proposition on expected defect also has a
direct proof at the non-strict bound by the original iteration.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace QSH
open Theorem815RandomScale BaseExponent
variable {d : ℕ} {Λ : ℝ}

/-- Proposition 2.11 including `Λ = 1`. -/
theorem proposition_2_11_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ 0 ≤ C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ n : ℕ,
        (∀ p ∈ originBall d 1, Integrable (fun a =>
          dualityDefect a (triadicCube d n) p ((homogenizedMatrix P).mulVec p)) P) ∧
        BddAbove (Set.range fun p : originBall d 1 =>
          ∫ a, dualityDefect a (triadicCube d n) p ((homogenizedMatrix P).mulVec p) ∂P) ∧
        ⨆ p : originBall d 1,
            ∫ a, dualityDefect a (triadicCube d n) p ((homogenizedMatrix P).mulVec p) ∂P ≤
          C * (3 : ℝ) ^ (-((n : ℝ) * α)) := by
  have : NeZero d := ⟨by omega⟩
  exact propIter_estimate_2_29 Λ hΛ

/-- Theorem 2.4 including `Λ = 1`. -/
theorem theorem_2_4_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ n : ℕ,
        OsBound P (fun a =>
          frobeniusNorm (coarseMatrix a (triadicCube d n) - homogenizedMatrix P) +
            frobeniusNorm (coarseDualMatrix a (triadicCube d n) - homogenizedMatrix P) -
            C * (3 : ℝ) ^ (-((n : ℝ) * α * ((d : ℝ) - s)))) 1 (C * (3 : ℝ) ^ (-((n : ℝ) * s))) := by
  have h : Λ ≤ Λ + 1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨α, hα, hα', hs⟩ := theorem_2_4 (Λ := Λ + 1) hd (by linarith)
  refine ⟨α, hα, hα', fun s hs0 hsd => ?_⟩
  obtain ⟨C, hC, hP⟩ := hs s hs0 hsd
  refine ⟨C, hC, fun P hLaw n => ?_⟩
  have hb := hP _ (lawHypotheses_map_widen h hLaw) n
  rw [homogenizedMatrix_map_widen h (by linarith) P] at hb
  exact osBound_comp_of_map (measurable_coefficientFieldWiden h) hb

/-- Theorem 2.17 including `Λ = 1`. -/
theorem theorem_2_17_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / d ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ m : ℕ,
        ∃ Y : CoefficientField d Λ → ℝ, OsBound P Y 1 (C * (3 : ℝ) ^ ((m : ℝ) - m * s)) ∧
          ∀ (a : CoefficientField d Λ) (p q : Vec d), p ∈ originBall d 1 →
            q ∈ originBall d 1 → ∀ (v : Vec d → ℝ) (g : Vec d → Vec d),
            IsDefectMaximizer a (triadicCube d m) p q v g →
            vectorHatNegativeSobolevNorm (triadicCube d m)
                (fun x => g x - ((homogenizedMatrix P)⁻¹.mulVec q - p)) +
              vectorHatNegativeSobolevNorm (triadicCube d m)
                (fun x => (a x).mulVec (g x) - (q - (homogenizedMatrix P).mulVec p)) ≤
            ENNReal.ofReal (C * (3 : ℝ) ^ ((m : ℝ) - m * α * (d - s)) + Y a) := by
  have h : Λ ≤ Λ + 1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨α, hα, hα', hs⟩ := theorem_2_17 (Λ := Λ + 1) hd (by linarith)
  refine ⟨α, hα, hα', fun s hs0 hsd => ?_⟩
  obtain ⟨C, hC, hP⟩ := hs s hs0 hsd
  refine ⟨C, hC, fun P hLaw n => ?_⟩
  obtain ⟨Y, hY, hbound⟩ := hP _ (lawHypotheses_map_widen h hLaw) n
  rw [homogenizedMatrix_map_widen h (by linarith) P] at hbound
  refine ⟨fun a => Y (coefficientFieldWiden h a),
    osBound_comp_of_map (measurable_coefficientFieldWiden h) hY, ?_⟩
  intro a p q hp hq v g hg
  exact hbound (coefficientFieldWiden h a) p q hp hq v g hg

/-- Theorem 2.18 on bounded Lipschitz domains including `Λ = 1`. -/
theorem theorem_2_18_of_isLipschitzDomain_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hUL : IsLipschitzDomain U) (hU : U ⊆ triadicCube d 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ β : ℝ, 0 < β ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∃ X : CoefficientField d Λ → ℝ, OsBound P X 1 C ∧ (∀ a, 0 ≤ X a) ∧ ∀ᵐ a ∂P,
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∀ (f : Vec d → ℝ) (F : Vec d → Vec d), IsW1p U (ENNReal.ofReal (2 + δ)) f F →
        ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
        H01 U (fun x => uε x - f x) (fun x => gε x - F x) →
        HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gε x)) (fun _ => 0) →
        H01 U (fun x => u x - f x) (fun x => g x - F x) →
        HasWeakDivergence U (fun x => (homogenizedMatrix P).mulVec (g x)) (fun _ => 0) →
        ENNReal.ofReal (scalarRms volume U (fun x => uε x - u x)) ^ 2 +
            vectorHatNegativeSobolevNorm U (fun x => gε x - g x) ^ 2 +
            vectorHatNegativeSobolevNorm U
              (fun x => (a (ε⁻¹ • x)).mulVec (gε x) - (homogenizedMatrix P).mulVec (g x)) ^ 2 +
            negativeSobolevTwoNorm (ENNReal.ofReal 1) U (fun x =>
              (1 / 2 : ℝ) * dot (gε x) ((a (ε⁻¹ • x)).mulVec (gε x)) -
                (1 / 2 : ℝ) * dot (g x) ((homogenizedMatrix P).mulVec (g x))) ≤
          ENNReal.ofReal C *
            PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) ^ 2 *
            ENNReal.ofReal (ε ^ (β * ((d : ℝ) - s)) + X a * ε ^ s) := by
  have h : Λ ≤ Λ + 1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨β, hβ, hs⟩ := theorem_2_18_of_isLipschitzDomain (Λ := Λ + 1) hd (by linarith) hUL hU hδ
  refine ⟨β, hβ, fun s hs0 hsd => ?_⟩
  obtain ⟨C, hC, hP⟩ := hs s hs0 hsd
  refine ⟨C, hC, fun P hLaw => ?_⟩
  obtain ⟨X, hX, hX0, hae⟩ := hP _ (lawHypotheses_map_widen h hLaw)
  rw [homogenizedMatrix_map_widen h (by linarith) P] at hae
  have hm := measurable_coefficientFieldWiden (d := d) h
  exact ⟨fun a => X (coefficientFieldWiden h a), osBound_comp_of_map hm hX,
    fun a => hX0 _, (ae_of_ae_map hm.aemeasurable hae).mono fun _ ha => ha⟩

end QSH
