import QuantitativeStochasticHomogenization.Ch08.Sec02.NecasCube
import QuantitativeStochasticHomogenization.Ch08.Sec02.Lemma84
import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition110Core
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleDeviationBound

/-!
# The printed corrector error and Nečas comparison in Section 8.2

The scaled cube-normalized corrector has mean zero and square-integrable
weak gradient. The Nečas estimate on the unit triadic cube then gives
(8.19), comparing the corrector error with the printed one. The
comparison is used by the parabolic two-scale expansion estimates.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The printed `E(ε)` and (8.19) -/

/-- **The quantity `E(ε)` of p. 309, as printed**:
`E(ε) = ∑_k (‖∇φ_{e_k}(·/ε)‖_{H̲⁻¹(□₀)} + ‖a(·/ε)(e_k + ∇φ_{e_k}(·/ε)) - aBar e_k‖_{H̲⁻¹(□₀)})`,
the `H̲⁻¹(□₀)` norm of a vector field the sum of the normalized norms of its components (as the
second term of `cauchyDirichletCorrectorError`). -/
def cauchyDirichletCorrectorErrorPrinted {Λ : ℝ} (a : CoefficientField d Λ) (aBar : Mat d)
    (ε : ℝ) (Dφ : Vec d → Vec d → Vec d) : ℝ≥0∞ :=
  ∑ k : Fin d,
    (vectorNegativeSobolevOneNorm 2 (triadicCube d 0) (fun x => Dφ (unitVector k) (ε⁻¹ • x)) +
      vectorNegativeSobolevOneNorm 2 (triadicCube d 0) (fun x =>
        (a (ε⁻¹ • x)).mulVec (unitVector k + Dφ (unitVector k) (ε⁻¹ • x)) -
          aBar.mulVec (unitVector k)))

/-- `□₀ ⊆ {y : ε⁻¹ y ∈ B(0, √d/ε)}` (the cube of side one inside the ball of radius `√d`). -/
private theorem triadicCube_subset_smul_ball_p846 (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    triadicCube d 0 ⊆ {y : Vec d | ε⁻¹ • y ∈ ball 0 (Real.sqrt d / ε)} := fun y hy => by
  show euclideanNorm (ε⁻¹ • y - 0) < Real.sqrt d / ε
  have hy' : euclideanNorm (y - 0) < Real.sqrt d * (3 : ℝ) ^ 0 := triadicCube_subset_ball hd 0 hy
  rw [sub_zero, pow_zero, mul_one] at hy'
  rw [sub_zero, euclideanNorm_smul, abs_of_pos (inv_pos.2 hε), div_eq_inv_mul]
  exact mul_lt_mul_of_pos_left hy' (inv_pos.2 hε)

/-- `∇φ_{e_k}(·/ε)` is square integrable on `□₀` (the vector form of the private
`memLp_correctorGrad_l86`). -/
private theorem memLp_correctorGradVec_p846 (hd : 0 < d) {Λ : ℝ} {a : CoefficientField d Λ}
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} (hφ : IsCoordinateCorrectorFamily a φ Dφ)
    {ε : ℝ} (hε : 0 < ε) (k : Fin d) :
    MemLp (fun x => Dφ (unitVector k) (ε⁻¹ • x)) 2 (volume.restrict (triadicCube d 0)) := by
  have hR : 0 < Real.sqrt d / ε := div_pos (Real.sqrt_pos.2 (by exact_mod_cast hd)) hε
  exact (MemLp.comp_smul_preimage (inv_pos.2 hε) ((hφ k).1.1 _ hR).2).mono_measure
    (Measure.restrict_mono (triadicCube_subset_smul_ball_p846 hd hε) le_rfl)

/-- The coordinates of `∇φ_{e_k}(·/ε)` are square integrable on `□₀`. -/
theorem memLp_correctorGrad_triadicCube_zero (hd : 0 < d) {Λ : ℝ} {a : CoefficientField d Λ}
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} (hφ : IsCoordinateCorrectorFamily a φ Dφ)
    {ε : ℝ} (hε : 0 < ε) (k i : Fin d) :
    MemLp (fun x => Dφ (unitVector k) (ε⁻¹ • x) i) 2 (volume.restrict (triadicCube d 0)) :=
  (memLp_correctorGradVec_p846 hd hφ hε k).eval i

/-- **The corrector `ε φ̃^ε_{e_k}` has mean zero on `□₀`** (by the definition of
`cubeNormalizedCorrector`). -/
theorem setAverage_lemma84Corrector_eq_zero (hd : 0 < d) {Λ : ℝ} {a : CoefficientField d Λ}
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d} (hφ : IsCoordinateCorrectorFamily a φ Dφ)
    {ε : ℝ} (hε : 0 < ε) (k : Fin d) :
    ⨍ x in triadicCube d 0, lemma84Corrector ε φ k x = 0 := by
  have hR : 0 < Real.sqrt d / ε := div_pos (Real.sqrt_pos.2 (by exact_mod_cast hd)) hε
  have hQt : volume (triadicCube d 0) ≠ ⊤ := volume_triadicCube_ne_top d 0
  have hQ0 : volume (triadicCube d 0) ≠ 0 := by
    rw [volume_triadicCube]; simp
  have : IsFiniteMeasure (volume.restrict (triadicCube d 0)) := isFiniteMeasure_restrict.mpr hQt
  have hf : MemLp (fun x => φ (unitVector k) (ε⁻¹ • x)) 2 (volume.restrict (triadicCube d 0)) :=
    (MemLp.comp_smul_preimage (inv_pos.2 hε) ((hφ k).1.1 _ hR).1).mono_measure
      (Measure.restrict_mono (triadicCube_subset_smul_ball_p846 hd hε) le_rfl)
  unfold lemma84Corrector cubeNormalizedCorrector
  rw [TwoScale.setAverage_const_mul', setAverage_sub_const_of_integrableOn hQ0 hQt
    (hf.integrable one_le_two), sub_self, mul_zero]

/-- **(8.19)** (p. 311): `‖ε φ̃^ε_{e_k}‖_{L̲²(□₀)} ≤ C ‖∇φ_{e_k}(·/ε)‖_{H̲⁻¹(□₀)}`, the
Nečas inequality on `□₀` (`necas_triadicCube_zero`) for `Φ_k = ε φ̃^ε_{e_k}`, which has mean zero
on `□₀` (`setAverage_lemma84Corrector_eq_zero`) and weak gradient `∇φ_{e_k}(·/ε)`
(`hasWeakGradient_lemma84Corrector`). The print cites Lemma 1.13; Lemma 1.13 bounds the left side
by the larger `Ĥ̲⁻¹(□₀)` norm only, and the Nečas inequality fills the step. -/
theorem scalarRms_lemma84Corrector_le_printed (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Λ : ℝ} (a : CoefficientField d Λ) (φ : Vec d → Vec d → ℝ)
      (Dφ : Vec d → Vec d → Vec d), IsCoordinateCorrectorFamily a φ Dφ →
      ∀ ε : ℝ, 0 < ε → ∀ k : Fin d,
        ENNReal.ofReal (scalarRms volume (triadicCube d 0) (lemma84Corrector ε φ k)) ≤
          ENNReal.ofReal C *
            vectorNegativeSobolevOneNorm 2 (triadicCube d 0)
              (fun x => Dφ (unitVector k) (ε⁻¹ • x)) := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨C, hC, hN⟩ := necas_triadicCube_zero (d := d)
  refine ⟨C, hC, fun a φ Dφ hφ ε hε k => ?_⟩
  have hH1 : H1 (triadicCube d 0) (lemma84Corrector ε φ k)
      (fun x => Dφ (unitVector k) (ε⁻¹ • x)) :=
    ⟨memLp_lemma84Corrector hd hφ hε k, memLp_correctorGradVec_p846 hd hφ hε k,
      (hasWeakGradient_lemma84Corrector hφ hε k).mono (subset_univ _)⟩
  have h := hN _ _ hH1
  rw [setAverage_lemma84Corrector_eq_zero hd hφ hε k] at h
  simpa only [sub_zero] using h

/-- `E'(ε) ≤ C E(ε)`: `E(ε)` (`cauchyDirichletCorrectorError`) is at most `C(d)` times
the printed one, by (8.19) (`scalarRms_lemma84Corrector_le_printed`). -/
theorem cauchyDirichletCorrectorError_le_printed (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Λ : ℝ} (a : CoefficientField d Λ) (aBar : Mat d) (φ : Vec d → Vec d → ℝ)
      (Dφ : Vec d → Vec d → Vec d), IsCoordinateCorrectorFamily a φ Dφ →
      ∀ ε : ℝ, 0 < ε →
        cauchyDirichletCorrectorError a aBar ε φ Dφ ≤
          ENNReal.ofReal C * cauchyDirichletCorrectorErrorPrinted a aBar ε Dφ := by
  obtain ⟨C, hC, h⟩ := scalarRms_lemma84Corrector_le_printed hd
  refine ⟨1 + C, by linarith, fun a aBar φ Dφ hφ ε hε => ?_⟩
  unfold cauchyDirichletCorrectorError cauchyDirichletCorrectorErrorPrinted
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + C) := ENNReal.one_le_ofReal.mpr (by linarith)
  rw [mul_add]
  refine add_le_add ?_ (le_mul_of_one_le_left' h1)
  have hk : ENNReal.ofReal (scalarRms volume (triadicCube d 0)
      (fun x => ε * cubeNormalizedCorrector ε (φ (unitVector k)) x)) ≤ _ := h a φ Dφ hφ ε hε k
  exact hk.trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (by linarith)) zero_le)

end QSH
