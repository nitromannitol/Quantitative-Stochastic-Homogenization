import QuantitativeStochasticHomogenization.Ch04.Sec01.GaussianCorrectorRealization
import QuantitativeStochasticHomogenization.Ch04.Sec01.HomogenizedFluxIdentification
import QuantitativeStochasticHomogenization.Ch04.Sec03.CellMeanTools
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorDivergenceProof

/-!
# The flux-corrector divergence and the homogenized matrix

The homogenized matrix of any homogenization data for the law agrees with the matrix of a
high-contrast corrector package. Consequently, the divergence identity in Lemma 6.1, (6.6),
holds with the homogenized matrix of the given data.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ κ C₀ : ℝ} {P : Measure (CoefficientField d Λ)}

/-- The matrix of a high-contrast package is the homogenized matrix of the given data. -/
theorem HighContrastCorrectorPackage.abar_eq_homogenized (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hP : LawHypotheses P) (hκ : 0 < κ) (hC₀ : 0 ≤ C₀)
    (pk : HighContrastCorrectorPackage hΛ.le P κ C₀) (H : HomogenizationData P) :
    pk.abar = H.homogenized := by
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨B, Cε, θ', Cφ, θ, hB1, hCε, hθ', -, -, hθ, hθ1, hmain⟩ :=
    exists_ae_gaussianBasisBounds d hd Λ hΛ hκ hC₀
  obtain ⟨hbasis, hosc⟩ := hmain P pk hP H
  have hd1 : 1 ≤ d := by omega
  have hB0 : 0 < B := lt_of_lt_of_le one_pos hB1
  obtain ⟨Y, hYdef⟩ : ∃ Y : CoefficientField d Λ → ℝ,
      Y = fun a => B * pk.X (toHighContrast hΛ.le a) := ⟨_, rfl⟩
  have hYm : Measurable Y := by
    rw [hYdef]
    exact (pk.measurable_X.comp (measurable_toHighContrast hΛ.le)).const_mul B
  have hY1 : ∀ a, 1 ≤ Y a := fun a => by
    rw [hYdef]
    exact one_le_mul_of_one_le_of_one_le hB1 (pk.one_le_X _)
  have hY0 : ∀ a, 0 ≤ Y a := fun a => zero_le_one.trans (hY1 a)
  have hbasis' : ∀ᵐ a ∂P, ∀ (r : ℝ) (x₀ : Vec d), Y a ≤ r → euclideanNorm x₀ ≤ r →
      GaussianBasisBounds a pk.abar (correctedCoordinate H a) x₀ r (Cε * (Y a / r) ^ θ') := by
    rw [hYdef]
    exact hbasis
  have hosc' : ∀ i : Fin d, ∀ᵐ a ∂P, ∀ ρ : ℝ, Y a ≤ ρ →
      Real.sqrt (⨍ x in ball 0 ρ, |(H.corrector (unitVector i)).potential a x -
        ⨍ y in ball 0 ρ, (H.corrector (unitVector i)).potential a y| ^ 2) ≤
          Cφ * ρ ^ (1 - θ) * Y a ^ θ := by
    rw [hYdef]
    exact hosc
  set A : ℝ := max 1 (B * (C₀ * (2 + Λ / 1) ^ C₀))
  have hA0 : 0 < A := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hbase0 : 0 ≤ B * (C₀ * (2 + Λ / 1) ^ C₀) :=
    mul_nonneg hB0.le (mul_nonneg hC₀ (Real.rpow_nonneg (by linarith) _))
  have hYos : ∀ q : ℝ, 0 < q → ∀ s : ℝ, 0 < s → s ≤ (d : ℝ) / q →
      OsBound P (fun a => Y a ^ q) s ((8 : ℝ) ^ s⁻¹ * A ^ q) := by
    intro q hq s hs hsq
    refine osBound_of_tail (hYm.pow_const q) hs hsq (Real.rpow_pos_of_pos hA0 q) ?_
    intro t ht
    calc
      P {a | t * A ^ q ≤ Y a ^ q} ≤
          P {a | t * (B * (C₀ * (2 + Λ / 1) ^ C₀)) ^ q ≤
            (B * pk.X (toHighContrast hΛ.le a)) ^ q} := by
        apply measure_mono
        intro a ha
        change t * A ^ q ≤ Y a ^ q at ha
        rw [hYdef] at ha
        change t * (B * (C₀ * (2 + Λ / 1) ^ C₀)) ^ q ≤
          (B * pk.X (toHighContrast hΛ.le a)) ^ q
        exact (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hbase0 (le_max_right _ _) hq.le) (by linarith)).trans ha
      _ ≤ ENNReal.ofReal (Real.exp (-(t ^ ((d : ℝ) / q)))) :=
        pk.measure_scaledX_le hP hB0 hq hC₀ ht
  have hYmom : ∀ m : ℕ, Integrable (fun a => Y a ^ m) P := by
    intro m
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp
    · have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      have h := hYos m hmR (1 / m) (by positivity)
        (div_le_div_of_nonneg_right (by exact_mod_cast hd1) hmR.le)
      refine (h.integrable_of_nonneg fun a => Real.rpow_nonneg (hY0 a) _).congr
        (Eventually.of_forall fun a => ?_)
      simp only [Real.rpow_natCast]
  exact (homogenized_eq_of_basisBounds hd1 hΛ.le hP H hYm hY1 hYmom hCε hθ' hbasis'
    hθ hθ1 hosc').symm

/-- **Lemma 6.1, (6.6).** The rows of the given flux corrector have divergence equal to the
corrected flux centered by the homogenized matrix of the given homogenization data. -/
theorem FluxCorrector.ae_hasWeakDivergence_homogenized (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hP : LawHypotheses P) (H : HomogenizationData P)
    {e : Vec d} (he : euclideanNorm e = 1) {φ : Corrector P e} (S : FluxCorrector φ) :
    ∀ᵐ a ∂P, ∀ j : Fin d, HasWeakDivergence Set.univ (fun x k => S.potential a x j k)
      (fun x => ((a x).mulVec (e + φ.grad a x)) j - (H.homogenized.mulVec e) j) := by
  obtain ⟨κ, C₀, hκ, hC₀, hpk⟩ := exists_highContrastCorrectorPackage d hd
  obtain ⟨pk⟩ := hpk Λ hΛ.le P hP
  have hdiv := S.ae_hasWeakDivergence_of_package hd hΛ hP hκ hC₀.le pk he
  rw [pk.abar_eq_homogenized hd hΛ hP hκ hC₀.le H] at hdiv
  simpa only [← mulVec_eq_matVecMul] using hdiv

end QSH
