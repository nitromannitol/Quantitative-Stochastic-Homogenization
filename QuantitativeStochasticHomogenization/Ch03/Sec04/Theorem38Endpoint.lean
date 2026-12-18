import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Full
import QuantitativeStochasticHomogenization.Ch03.Sec03.Corollary310Dimension
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientWiden
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Liouville
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientEstimatesLiouville

/-!
# Higher regularity and its affine dimension formula, including Λ = 1

The legal coefficient widening leaves the field, the homogenized matrix and every
solution and polynomial space in (3.40)–(3.42), (3.80) unchanged. The law, uniform
random scale and simultaneous events pull back along that measurable widening.
-/

open MeasureTheory Module Filter Set Topology

noncomputable section

namespace QSH

open Theorem815RandomScale

variable {d : ℕ} {Λ : ℝ}

/-- Theorem 3.8, including the same common-scale and dimension clauses at Λ=1. -/
theorem theorem_3_8_full_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ (C : ℕ → ℝ) (CX : ℝ), (∀ k, 0 ≤ C k) ∧ 0 < CX ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ (∀ᵐ a ∂P, ∀ k : ℕ,
      (∀ u ∈ solutionGrowthSpace a k, ∃ p ∈ harmonicPolys (homogenizedMatrix P) k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
          C k * R ^ (-δ) * scalarRms volume (ball 0 R) p) ∧
      (∀ p ∈ harmonicPolys (homogenizedMatrix P) k, ∃ u ∈ solutionGrowthSpace a k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
          C k * R ^ (-δ) * scalarRms volume (ball 0 R) p) ∧
      (∀ R : ℝ, X a ≤ R → ∀ u, IsSolutionBall a R u → ∃ φ ∈ solutionGrowthSpace a k,
        ∀ r : ℝ, X a ≤ r → r ≤ R → scalarRms volume (ball 0 r) (fun x => u x - φ x) ≤
          C k * (r / R) ^ (k + 1) * scalarRms volume (ball 0 R) u)) ∧
    (∀ᵐ a ∂P, ∀ k : ℕ, FiniteDimensional ℝ (classSpan (solutionGrowthSpace a k)) ∧
      finrank ℝ (classSpan (solutionGrowthSpace a k)) =
        finrank ℝ (classSpan (harmonicPolys (homogenizedMatrix P) k)) ∧
      finrank ℝ (classSpan (harmonicPolys (homogenizedMatrix P) k)) =
        if k = 0 then 1 else (d + k - 1).choose k + (d + k - 2).choose (k - 1)) := by
  have h : Λ ≤ Λ + 1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨δ, hδ0, hδ2, C, CX, hC, hCX, H⟩ :=
    theorem_3_8_full (Λ := Λ + 1) hd (by linarith) hs hsd
  refine ⟨δ, hδ0, hδ2, C, CX, hC, hCX, fun P hP => ?_⟩
  obtain ⟨X, hX, hX1, hae, hdim⟩ := H _ (lawHypotheses_map_widen h hP)
  rw [homogenizedMatrix_map_widen h (by linarith) P] at hae hdim
  have hm := measurable_coefficientFieldWiden (d := d) h
  refine ⟨fun a => X (coefficientFieldWiden h a), osBound_comp_of_map hm hX,
    fun a => hX1 _, ?_, ?_⟩
  · exact (ae_of_ae_map hm.aemeasurable hae).mono fun _ ha => ha
  · exact (ae_of_ae_map hm.aemeasurable hdim).mono fun _ ha => ha

/-- The affine-space dimension formula (3.80), including unit ellipticity. -/
def Equation380StatementOfOneLe (d : ℕ) : Prop :=
  2 ≤ d → ∀ {Λ : ℝ}, 1 ≤ Λ → ∀ (P : Measure (CoefficientField d Λ)), LawHypotheses P →
    ∀ᵐ a ∂P, ∀ k : ℕ, ∀ p ∈ polynomialFunctions d k,
      (solutionGrowthSpaceSource a (homogenizedMatrix P) k p).Nonempty ∧
      FiniteDimensional ℝ (vectorSpan ℝ
        ((aeNullSubmodule d).mkQ '' solutionGrowthSpaceSource a (homogenizedMatrix P) k p)) ∧
      finrank ℝ (vectorSpan ℝ
        ((aeNullSubmodule d).mkQ '' solutionGrowthSpaceSource a (homogenizedMatrix P) k p)) =
        finrank ℝ (classSpan (solutionGrowthSpace a k)) ∧
      finrank ℝ (classSpan (solutionGrowthSpace a k)) =
        if k = 0 then 1 else (d + k - 1).choose k + (d + k - 2).choose (k - 1)

theorem equation_3_80_of_one_le (d : ℕ) : Equation380StatementOfOneLe d := by
  intro hd Λ hΛ P hP
  have h : Λ ≤ Λ + 1 := le_add_of_nonneg_right zero_le_one
  have H := equation_3_80 d hd (show 1 < Λ + 1 by linarith)
    (P.map (coefficientFieldWiden h)) (lawHypotheses_map_widen h hP)
  rw [homogenizedMatrix_map_widen h (by linarith) P] at H
  exact (ae_of_ae_map (measurable_coefficientFieldWiden h).aemeasurable H).mono fun _ ha => ha
/-- The common-scale clauses of Theorem 3.8 including unit ellipticity. -/
theorem theorem_3_8_uniform_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ (C : ℕ → ℝ) (CX : ℝ), (∀ k, 0 ≤ C k) ∧ 0 < CX ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P, ∀ k : ℕ,
      (∀ u ∈ solutionGrowthSpace a k, ∃ p ∈ harmonicPolys (homogenizedMatrix P) k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
          C k * R ^ (-δ) * scalarRms volume (ball 0 R) p) ∧
      (∀ p ∈ harmonicPolys (homogenizedMatrix P) k, ∃ u ∈ solutionGrowthSpace a k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
          C k * R ^ (-δ) * scalarRms volume (ball 0 R) p) ∧
      (∀ R : ℝ, X a ≤ R → ∀ u, IsSolutionBall a R u → ∃ φ ∈ solutionGrowthSpace a k,
        ∀ r : ℝ, X a ≤ r → r ≤ R → scalarRms volume (ball 0 r) (fun x => u x - φ x) ≤
          C k * (r / R) ^ (k + 1) * scalarRms volume (ball 0 R) u) := by
  obtain ⟨δ, hδ, hδ', C, CX, hC, hCX, Hall⟩ := theorem_3_8_full_of_one_le hd hΛ hs hsd
  refine ⟨δ, hδ, hδ', C, CX, hC, hCX, fun P hP => ?_⟩
  obtain ⟨X, hX, hX1, hXae, -⟩ := Hall P hP
  exact ⟨X, hX, hX1, hXae⟩

/-- The dimension formula (3.42) including unit ellipticity. -/
theorem equation_3_42_of_one_le (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (P : Measure (CoefficientField d Λ))
    (hP : LawHypotheses P) :
    ∀ᵐ a ∂P, ∀ k : ℕ, FiniteDimensional ℝ (classSpan (solutionGrowthSpace a k)) ∧
      finrank ℝ (classSpan (solutionGrowthSpace a k)) =
        finrank ℝ (classSpan (harmonicPolys (homogenizedMatrix P) k)) ∧
      finrank ℝ (classSpan (harmonicPolys (homogenizedMatrix P) k)) =
        if k = 0 then 1 else (d + k - 1).choose k + (d + k - 2).choose (k - 1) := by
  have h : Λ ≤ Λ + 1 := le_add_of_nonneg_right zero_le_one
  have H := equation_3_42 hd (show 1 < Λ + 1 by linarith)
    (P.map (coefficientFieldWiden h)) (lawHypotheses_map_widen h hP)
  rw [homogenizedMatrix_map_widen h (by linarith) P] at H
  exact (ae_of_ae_map (measurable_coefficientFieldWiden h).aemeasurable H).mono fun _ ha => ha


/-- The corrected-affine characterization in Lemma 3.16 for every allowed ellipticity. -/
def firstOrderLiouvilleStatementOfOneLe : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∀ S : HomogenizationData P, ∀ᵐ a ∂P, ∀ w : HarmonicA1 a, ∃ (c : ℝ) (p : Vec d),
      (∀ᵐ x ∂(volume : Measure (Vec d)), w.potential x = c + correctedAffine S a p x) ∧
      (∀ᵐ x ∂(volume : Measure (Vec d)), w.grad x = correctedAffineGrad S a p x)

/-- The printed proof with the two field-only events pulled back from widened coefficients. -/
theorem firstOrderLiouville_printed_of_one_le : firstOrderLiouvilleStatementOfOneLe := by
  intro d hd Λ hΛ P hP S
  have h : Λ ≤ Λ + 1 := le_add_of_nonneg_right zero_le_one
  have hΛ' : 1 < Λ + 1 := by linarith
  have hP' := lawHypotheses_map_widen h hP
  have hm := measurable_coefficientFieldWiden (d := d) h
  have hs : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  obtain ⟨C, -, h0⟩ := theorem_3_8_zero hd hΛ' one_pos hs
  obtain ⟨X, -, -, hX'⟩ := h0 _ hP'
  rw [homogenizedMatrix_map_widen h (by linarith) P] at hX'
  have hX : ∀ᵐ a ∂P, ∀ u ∈ solutionGrowthSpace a 0,
      ∃ p ∈ harmonicPolys (homogenizedMatrix P) 0,
        ∀ᵐ x ∂(volume : Measure (Vec d)), u x = p x :=
    (ae_of_ae_map hm.aemeasurable hX').mono fun _ ha => ha.1
  have hS1 : ∀ᵐ a ∂P, ∀ u ∈ solutionGrowthSpace a 1, ∃ ξ : Vec d,
      IsSlopeCorrected a ξ u :=
    (ae_of_ae_map hm.aemeasurable (ae_exists_isSlopeCorrected hd hΛ' _ hP')).mono fun _ ha => ha
  have hcorr : ∀ᵐ a ∂P, ∀ i : Fin d,
      (∀ R : ℝ, 0 < R →
        MemLp ((S.corrector (unitVector i)).potential a) 2 (volume.restrict (ball 0 R))) ∧
      Tendsto (fun R : ℝ => R⁻¹ * Real.sqrt (⨍ x in ball 0 R,
        ((S.corrector (unitVector i)).potential a x -
          ⨍ y in ball 0 R, (S.corrector (unitVector i)).potential a y ∂volume) ^ 2 ∂volume))
        atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro i
    filter_upwards [(S.corrector (unitVector i)).locally_square_integrable,
      (S.corrector (unitVector i)).sublinear] with a h1 h2
    exact ⟨fun R hR => (h1 R hR).1, h2⟩
  filter_upwards [hX, hS1,
    ae_exists_harmonicA1_correctedAffine S, hcorr] with a ha hS1 hA1 hc w
  obtain ⟨ξ, hξ⟩ := hS1 w.potential w.potential_mem_solutionGrowthSpace
  obtain ⟨v, hvp, hvg⟩ := hA1 ξ
  have hv : IsSlopeCorrected a ξ v.potential :=
    isSlopeCorrected_correctedAffine S ξ v hvp (fun i => (hc i).1)
      (fun i => sublinear_uncentered_of_centered _ (hc i).1 (hc i).2)
  obtain ⟨c, hcw⟩ := hξ.ae_eq_add_const ha hv
  refine ⟨c, ξ, ?_, ?_⟩
  · filter_upwards [hcw] with x hx
    rw [hx, hvp]
    ring
  · have h1 : HasWeakGradient Set.univ w.potential v.grad := by
      refine hasWeakGradient_congr_ae isOpen_univ (v.weak_gradient.sub_const (-c)) ?_
        (ae_eq_refl _)
      rw [Measure.restrict_univ]
      filter_upwards [hcw] with x hx
      show v.potential x - -c = w.potential x
      rw [hx]
      ring
    filter_upwards [HasWeakGradient.ae_eq isOpen_univ w.weak_gradient h1] with x hx
    rw [hx (mem_univ x), hvg]

/-- The gradient characterization for arbitrary homogenization data, including Λ=1. -/
theorem ae_gradientsOfA1AreCorrected_printed_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P) :
    ∀ᵐ a ∂P, GradientsOfA1AreCorrected S a := by
  filter_upwards [firstOrderLiouville_printed_of_one_le d hd Λ hΛ P hP S,
    ae_exists_harmonicA1_correctedAffine S] with a ha hb
  refine ⟨fun w => ?_, fun ξ => ?_⟩
  · obtain ⟨c, p, -, hp⟩ := ha w
    refine ⟨p, ?_⟩
    filter_upwards [hp] with x hx
    rw [hx, correctedAffineGrad_eq_correctedField]
  · obtain ⟨w, -, hw⟩ := hb ξ
    refine ⟨w, Eventually.of_forall fun x => ?_⟩
    rw [hw, correctedAffineGrad_eq_correctedField]

end QSH
