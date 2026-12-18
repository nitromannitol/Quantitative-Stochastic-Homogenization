import QuantitativeStochasticHomogenization.Ch04.Sec01.UnitEllipticityEnergy
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317Endpoint
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Printed
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma414
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma416

/-!
# Commutator and smoothing estimates at unit ellipticity

The commutator vanishes pointwise and every first-order harmonic field
has a constant gradient. Heat smoothing preserves that gradient, and
the stationary corrector gradient itself vanishes almost everywhere.
The statements include the full bootstrap exponent range of Proposition 4.11.
-/

open MeasureTheory Filter Set
noncomputable section
namespace QSH
variable {d : ℕ}

/-- At the identity coefficient and homogenized matrix the commutator is zero. -/
theorem commutatorSup_eq_zero_of_unit_ellipticity (a : CoefficientField d 1) (z : Vec d) (r : ℝ) :
    commutatorSup a 1 z r = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (commutatorSup_nonneg a 1 z r)
  rintro _ ⟨w, -, -, rfl⟩
  simp [a.eq_one_of_unit_ellipticity, euclideanNorm, euclideanSq, dot]

/-- The infimum in the smoothing defect is zero at unit ellipticity.
Each admissible harmonic gradient is almost everywhere constant. -/
theorem smoothingDefect_eq_zero_of_unit_ellipticity (hd : 2 ≤ d)
    (a : CoefficientField d 1) (z : Vec d) (R : ℝ) {r : ℝ} (hr : 0 < r) :
    smoothingDefect a z R r = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (smoothingDefect_nonneg a z R r)
  rintro _ ⟨w, -, -, rfl⟩
  obtain ⟨c, hc⟩ := w.exists_ae_grad_eq_const_of_unit_ellipticity hd
  have hheat (y : Vec d) : ∫ x, heatKernel y r x • w.grad x = c := by
    rw [integral_congr_ae (hc.mono fun x hx => by rw [hx]), integral_smul_const,
      integral_heatKernel y hr, one_smul]
  simp only [hheat]
  have hbd : BddBelow (Set.range fun ξ : Vec d => ∫ y,
      heatKernel z (Real.sqrt (R^2-r^2)) y * euclideanNorm (c-ξ)^2) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨ξ, rfl⟩
    exact integral_nonneg fun y => mul_nonneg (heatKernel_nonneg z _ y) (sq_nonneg _)
  refine (csInf_le hbd (Set.mem_range_self c)).trans_eq ?_
  simp [euclideanNorm, euclideanSq, dot]

private theorem unit_homogenizedMatrix_eq (P : Measure (CoefficientField d 1))
    (hP : LawHypotheses P) : homogenizedMatrix P = 1 :=
  ((unitHomogenizationData P hP).homogenized_eq_homogenizedMatrix hP zero_le_one).symm

/-- Lemma 4.13 with non-strict ellipticity and the full bootstrap range. -/
theorem lemma_4_13_printed_ext_of_one_le (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {s α CF : ℝ} (hs0 : 0 < s)
    (hα0 : 0 < α) (hαs : α < (d : ℝ) / s) (hCF : 0 < CF) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (z : Vec d) (r : ℝ), 1 ≤ r →
          AEOsBound P (fun a => commutatorSup a (homogenizedMatrix P) z r) s (C * r ^ (-α)) := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1, one_pos, fun P hP J hJ hF z r hr => ?_⟩
    have := hP.1
    rw [unit_homogenizedMatrix_eq P hP]
    exact aeOsBound_zero_of_forall (fun a => commutatorSup_eq_zero_of_unit_ellipticity a z r)
      hs0 (by
        have hr0 : 0 < r := by linarith
        exact mul_pos one_pos (Real.rpow_pos_of_pos hr0 _))
  · exact lemma_4_13_printed_ext hd hΛ hs0 hα0 hαs hCF

/-- Lemma 4.14 with non-strict ellipticity and the full bootstrap range. -/
theorem lemma_4_14_ext_of_one_le (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {s α CF : ℝ} (hs0 : 0 < s)
    (hα0 : 0 < α) (hαs : α < (d : ℝ) / s) (hCF : 0 < CF) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        (∀ (x : Vec d) (r : ℝ), 1 ≤ r →
          (∀ a : CoefficientField d Λ, 0 ≤ commutatorSup a (homogenizedMatrix P) x r ∧
            commutatorSup a (homogenizedMatrix P) x r ≤ C) ∧
          AEOsBound P (fun a => commutatorSup a (homogenizedMatrix P) x r) s (C * r ^ (-α))) ∧
        ∀ (a : CoefficientField d Λ) (r : ℝ), 1 ≤ r → ∀ (u : HarmonicA1 a) (ψ : Vec d → ℝ)
          (g : Vec d → Vec d),
          MemLp ψ 2 volume → (∀ i, MemLp (fun x => g x i) 2 volume) →
          HasWeakGradient Set.univ ψ g → HasCompactSupport ψ →
          Integrable (fun x => euclideanNorm (g x) *
            Real.sqrt (∫ y, heatKernel x r y * euclideanSq (u.grad y)) *
            commutatorSup a (homogenizedMatrix P) x r) ∧
          |∫ x, dot (g x) ((homogenizedMatrix P).mulVec
              (gradient (fun x' => ∫ y, heatKernel x' r y * u.potential y) x))| ≤
            ∫ x, euclideanNorm (g x) * Real.sqrt (∫ y, heatKernel x r y * euclideanSq (u.grad y)) *
              commutatorSup a (homogenizedMatrix P) x r := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1, one_pos, fun P hP J hJ hF => ?_⟩
    have := hP.1
    rw [unit_homogenizedMatrix_eq P hP]
    constructor
    · intro z r hr
      simp only [commutatorSup_eq_zero_of_unit_ellipticity]
      refine ⟨fun _ => ⟨le_rfl, zero_le_one⟩,
        aeOsBound_zero_of_forall (fun _ => rfl) hs0 (by
          have hr0 : 0 < r := by linarith
          exact mul_pos one_pos (Real.rpow_pos_of_pos hr0 _))⟩
    · intro a r hr u ψ g hψ hg hψg hψc
      have hr0 : 0 < r := by linarith
      have hE : ∀ (z : Vec d) (ρ : ℝ), 0 < ρ →
          Integrable (fun y => heatKernel z ρ y * euclideanSq (u.grad y)) := fun z ρ hρ =>
        u.integrable_heatKernel_mul_euclideanSq_grad le_rfl z hρ
      obtain ⟨-, hgrad⟩ := u.gradient_heat_convolution hE hr0
      obtain ⟨-, hflux0⟩ := u.integral_dot_heat_average_flux_eq_zero hE hr0 hψ hg hψg hψc
      simp only [commutatorSup_eq_zero_of_unit_ellipticity, mul_zero, Matrix.one_mulVec,
        integral_zero]
      simp only [a.eq_one_of_unit_ellipticity, Matrix.one_mulVec] at hflux0
      refine ⟨integrable_zero _ _ _, ?_⟩
      simp only [hgrad, hflux0, abs_zero, le_rfl]
  · exact lemma_4_14_ext hd hΛ hs0 hα0 hαs hCF

/-- Lemma 4.15 with non-strict ellipticity and the full bootstrap range. -/
theorem lemma_4_15_ext_of_one_le (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {s α CF : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    (hα0 : 0 < α) (hαs : α < (d : ℝ) / s) (hCF : 0 < CF) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (z : Vec d) (R r : ℝ), 1 ≤ r → r ≤ R / Real.sqrt 2 →
          AEOsBound P (fun a => smoothingDefect a z R r) (s / 2) (C * r ^ (-2 * α)) := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1, one_pos, fun P hP J hJ hF z R r hr hrR => ?_⟩
    have := hP.1
    have hr0 : 0 < r := by linarith
    exact aeOsBound_zero_of_forall (fun a => smoothingDefect_eq_zero_of_unit_ellipticity hd a z R hr0)
      (by linarith) (by positivity)
  · exact lemma_4_15_ext hd hΛ hs0 hs2 hα0 hαs hCF

/-- Lemma 4.16 with non-strict ellipticity and the full bootstrap range. -/
theorem lemma_4_16_ext_of_one_le (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {s α CF : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    (hα0 : 0 < α) (hαs : α < (d : ℝ) / s) (hCF : 0 < CF) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ (S : HomogenizationData P) J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ ξ : Vec d, euclideanNorm ξ ≤ 1 → ∀ (x : Vec d) (R r : ℝ), 1 ≤ r → r ≤ R / Real.sqrt 2 →
          AEOsBound P (fun a => Real.sqrt (∫ y, heatKernel x (Real.sqrt (R ^ 2 - r ^ 2)) y *
              euclideanNorm (∫ z, heatKernel y r z • (S.corrector ξ).grad a z) ^ 2))
            s (C * r ^ (-α)) := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1, one_pos, fun P hP S J hJ hF ξ hξ x R r hr hrR => ?_⟩
    have := hP.1
    have hr0 : 0 < r := by linarith
    refine aeOsBound_zero_of_forall (fun a => ?_) hs0 (by positivity)
    have hc := ((S.corrector ξ).const_and_zero_at_unit_ellipticity hd a).1
    have hheat (y : Vec d) : ∫ z, heatKernel y r z • (S.corrector ξ).grad a z = 0 := by
      rw [integral_congr_ae (hc.mono fun z hz => by rw [hz, smul_zero]), integral_zero]
    simp [hheat, euclideanNorm, euclideanSq, dot]
  · exact lemma_4_16_ext hd hΛ hs0 hs2 hα0 hαs hCF

end QSH
