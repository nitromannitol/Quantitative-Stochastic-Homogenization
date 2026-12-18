import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Time
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorExistence
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorHomogenizedDivergence
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorSkew
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitHarmonicGradient
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Corrector
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Sup
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma918Bridges
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPrinted

/-!
# Lemma 9.19, Step 1: (9.87) almost surely, for almost every time

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 1, p. 383: "by Lemma 6.7 ... we
obtain, for each t′ ∈ (t, t + s − 1), [(9.87)]", with the flux correctors `S_{e_k}` of Section 6.1.

Filled gap: the inputs of `abs_integral_le_9_87_time` hold almost surely, and for almost
every `t′`:
* the flux-corrector equations (6.5), (6.6) and the square integrability of `S_{e_k}` against the
  Gaussian weight (`FluxHyps`): for `Λ > 1` with `S_{e_k}` a flux corrector of `φ_{e_k}`
  (`nonempty_fluxCorrector_printed`; `FluxCorrector.ae_hasWeakDivergence_homogenized` with the homogenized
  matrix of `homogenizationDataExists`, `FluxCorrector.ae_add_transpose_eq_const`,
  `FluxCorrector.ae_heatCalculusData`); for `Λ = 1` with `S = 0` (`a = Id`, `ā = Id`,
  `∇φ_{e_k} = 0`: `Corrector.ae_grad_eq_zero_of_unit_ellipticity`, `Lemma918Bridges.homogenizedMatrix_eq_one`);
* `φ_{e_k}`, `∇φ_{e_k}` against the Gaussian weight (`Corrector.ae_weightedL2`);
* the heat averages `(φ_{e_k} ∗ Φ(t, ·))(y)` differentiable in `t` (`hasDerivAt_correctorHeatAverage`);
* `∇_zP(T − t′, x, ·) ∈ L²(ℝ^d)` for almost every `t′ < T` (`ae_memLp_gradY_of_E1`, reflected
  `t′ ↦ T − t′`).
The differentiability of `m(·, y)` (Lemma 9.14) stays a hypothesis, as in `display_9_85`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-- **The flux-corrector inputs of (9.87)** at one coefficient field: the divergence equation (6.6)
of the rows, the skew-symmetry (6.5) up to a constant, and `S_{e_k}` square integrable against every
Gaussian weight. -/
def FluxHyps {Λ : ℝ} (a : CoefficientField d Λ) (A : Mat d) (Dφ : Fin d → Vec d → Vec d)
    (S : Fin d → Vec d → Mat d) : Prop :=
  (∀ k i, HasWeakDivergence univ (fun z m => S k z i m)
      (fun z => (a z).mulVec (unitVector k + Dφ k z) i - A.mulVec (unitVector k) i)) ∧
    (∀ k i j, ∃ C : ℝ, ∀ᵐ z ∂(volume : Measure (Vec d)), S k z i j + S k z j i = C) ∧
    ∀ k i j (y : Vec d) (β : ℝ), 0 < β → WeightedL2 (gaussWeight y β) (fun z => S k z i j)

/-- **`FluxHyps` for the flux correctors of Section 6.1**, `Λ > 1`. -/
theorem ae_fluxHyps_of_fluxCorrector (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    (φ : (k : Fin d) → Corrector P (unitVector k)) (T : ∀ k, FluxCorrector (φ k)) :
    ∀ᵐ a ∂P, FluxHyps a (homogenizedMatrix P) (fun k => (φ k).grad a)
      (fun k => (T k).potential a) := by
  obtain ⟨H⟩ := homogenizationDataExists d hd Λ hΛ P hP
  have hH : H.homogenized = homogenizedMatrix P :=
    H.homogenized_eq_homogenizedMatrix hP (by linarith)
  have he : ∀ k : Fin d, euclideanNorm (unitVector k : Vec d) = 1 := fun k =>
    euclideanNorm_unitVector k
  filter_upwards [ae_all_iff.2 fun k => (T k).ae_hasWeakDivergence_homogenized hd hΛ hP H (he k),
    ae_all_iff.2 fun k => (T k).ae_add_transpose_eq_const,
    ae_all_iff.2 fun k => (T k).ae_heatCalculusData hd hΛ.le hP (he k)] with a hdiv hsym hheat
  refine ⟨fun k i => ?_, fun k i j => hsym k i j, fun k i j y β hβ =>
    weightedL2_of_heatCalculusData (hheat k i j) y hβ⟩
  have h := hdiv k i
  rw [hH] at h
  exact h

/-- **`FluxHyps` with `S = 0` for `Λ = 1`** (`a = Id`, `ā = Id`, `∇φ_{e_k} = 0`). -/
theorem ae_fluxHyps_unit (hd : 2 ≤ d) {P : Measure (CoefficientField d 1)} (hP : LawHypotheses P)
    (φ : (k : Fin d) → Corrector P (unitVector k)) :
    ∀ᵐ a ∂P, FluxHyps a (homogenizedMatrix P) (fun k => (φ k).grad a) (fun _ _ => 0) := by
  filter_upwards [ae_all_iff.2 fun k => (φ k).ae_grad_eq_zero_of_unit_ellipticity hd] with a hg
  refine ⟨fun k i => ?_, fun k i j => ⟨0, Eventually.of_forall fun z => by simp⟩,
    fun k i j y β hβ => ?_⟩
  · refine (hasWeakDivergence_const (0 : Vec d)).congr_ae (Eventually.of_forall fun z => ?_) ?_
    · funext m
      simp
    · filter_upwards [hg k] with z hz
      simp only [hz, add_zero, a.eq_one_of_unit_ellipticity z, Matrix.one_mulVec,
        Lemma918Bridges.homogenizedMatrix_eq_one hP, sub_self]
  · exact (WeightedL2.const (isWeight_gaussWeight y hβ) 0).congr fun z => by simp

/-- **`FluxHyps` almost surely**, for every `Λ ≥ 1`. -/
theorem exists_ae_fluxHyps (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)
    (φ : (k : Fin d) → Corrector P (unitVector k)) :
    ∃ S : CoefficientField d Λ → Fin d → Vec d → Mat d,
      ∀ᵐ a ∂P, FluxHyps a (homogenizedMatrix P) (fun k => (φ k).grad a) (S a) := by
  rcases hΛ.eq_or_lt with h | h
  · subst h
    exact ⟨fun _ _ _ => 0, ae_fluxHyps_unit hd hP φ⟩
  · have T : ∀ k, FluxCorrector (φ k) := fun k =>
      (nonempty_fluxCorrector_printed hd h hP (euclideanNorm_unitVector k) (φ k)).some
    exact ⟨fun a k => (T k).potential a, ae_fluxHyps_of_fluxCorrector hd h hP φ T⟩

/-- **(9.87) almost surely, for almost every time** `t′ ∈ (0, T)`, in the objects of
`lemma_9_19_statement`, with `r = T − t′` (the book takes `T = t + s` and `t′ ∈ (t, t + s − 1)`),
for flux correctors `S` with `FluxHyps` and every choice of the constants `c′_k` of (9.88).
Filled gap. -/
theorem ae_abs_integral_le_9_87 {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hE1 : propositionE1_statement d Λ) (P : Measure (CoefficientField d Λ))
    (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
    (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d)
    (φ : (k : Fin d) → Corrector P (unitVector k)) (hG : IsGreenFunctionData P G DxG DyG)
    (hsymm : (homogenizedMatrix P).transpose = homogenizedMatrix P)
    (hA : HomogenizedMatrixBounds (homogenizedMatrix P) Λ)
    (S : CoefficientField d Λ → Fin d → Vec d → Mat d)
    (hS : ∀ᵐ a ∂P, FluxHyps a (homogenizedMatrix P) (fun k => (φ k).grad a) (S a)) :
    ∀ᵐ a ∂P, ∀ y : Vec d,
      (∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment (G a) τ y) t) →
      ∀ x : Vec d, ∀ T : ℝ, ∀ᵐ t' ∂(volume : Measure ℝ), 0 < t' → t' < T →
      ∀ cS : Fin d → Mat d,
        ENNReal.ofReal |∫ z, (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
              (fun k => (φ k).potential a) τ z y) t' * G a (T - t') x z +
            dot ((a z).mulVec (twoScaleFirstMomentGrad (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) (fun k => (φ k).grad a) t' z y))
              (DyG a (T - t') x z))| ≤
          (∫⁻ z, ENNReal.ofReal ((∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
                |S a k z i j - cS k i j| +
              ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
                |a z i j * ((φ k).potential a z -
                  correctorHeatAverage ((φ k).potential a) t' y)|) *
              hessianNorm (fun x' => firstMomentHeatKernel (homogenizedMatrix P) (G a) t' x' y) z *
              euclideanNorm (DyG a (T - t') x z))) +
            ENNReal.ofReal |∫ z, heatW (homogenizedMatrix P) (G a) t' y z * G a (T - t') x z| +
            ENNReal.ofReal |∫ z, (deriv (fun τ => twoScaleFirstMoment (homogenizedMatrix P) (G a)
                (fun k => (φ k).potential a) τ z y) t' -
              heatT (homogenizedMatrix P) t' y z) * G a (T - t') x z| := by
  filter_upwards [hS, ae_all_iff.2 fun k => (φ k).ae_heatCalculusData hΛ,
    ae_all_iff.2 fun k => Corrector.ae_weightedL2 hΛ (φ k)] with a hF hH hφ y hm x T
  have hh := fun k => (hasDerivAt_correctorHeatAverage (hH k) y).1
  have hg := ae_memLp_gradY_of_E1 hE1 hΛ (hG.family.green a) (hG.family.sliceGradY a) x
  have hg' := (Measure.measurePreserving_sub_left volume T).quasiMeasurePreserving.ae hg
  filter_upwards [hg'] with t' hgt ht' htT cS
  have hr : 0 < T - t' := by linarith
  exact abs_integral_le_9_87_time hΛ hE1 hsymm hA a (hG.family.green a) (hG.family.sliceGradY a)
    (fun k => (φ k).potential a) (fun k => (φ k).grad a) (fun k y β hβ => hφ k y β hβ)
    (S a) cS hF.2.2 hF.1 hF.2.1 x y hm (fun k r hr => hh k r hr) ht' hr (hgt hr)

end Lemma919

end QSH
