import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317OscillationGradient
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorMeasurability
import QuantitativeStochasticHomogenization.Ch03.Sec04.UnitBallMeyers
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import QuantitativeStochasticHomogenization.Ch03.Sec03.QuarterExcessStepReduction
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestFluxBound
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Corrector

/-!
# The unit-ball gradient of the first-order correctors

The interior Meyers estimate applied to the corrected planes improves the stretched exponential
moment of the unit-ball gradient in Lemma 3.17, (3.87).
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

private theorem vectorRms_add_le_of_memLp {d : ℕ} {U : Set (Vec d)} (hU : volume U ≠ 0)
    {f g : Vec d → Vec d} (hf : MemLp f 2 (volume.restrict U))
    (hg : MemLp g 2 (volume.restrict U)) :
    vectorRms volume U (fun x => f x + g x) ≤ vectorRms volume U f + vectorRms volume U g := by
  have hm₀ := (memLp_euclideanNorm_of_coord (fun i => (hf.add hg).eval i)).aestronglyMeasurable
  have hm := hm₀.smul_measure (volume U)⁻¹
  have h : PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm ((f + g) x)) ≤
      PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (f x)) +
        PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (g x)) := by
    change eLpNorm (fun x => euclideanNorm (f x + g x)) 2 (PDE.normalizedVolumeOn U) ≤
      eLpNorm (fun x => euclideanNorm (f x)) 2 (PDE.normalizedVolumeOn U) +
        eLpNorm (fun x => euclideanNorm (g x)) 2 (PDE.normalizedVolumeOn U)
    exact (eLpNorm_mono_real (g := fun x => euclideanNorm (f x) + euclideanNorm (g x)) hm (fun x => by
      have hn : 0 ≤ euclideanNorm ((f + g) x) := Real.sqrt_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hn]
      exact euclideanNorm_add_le _ _)).trans (eLpNorm_add_le one_le_two)
  have hf₀ : 0 ≤ vectorRms volume U f := Real.sqrt_nonneg _
  have hg₀ : 0 ≤ vectorRms volume U g := Real.sqrt_nonneg _
  rw [eLpMeanNormOn_two_euclideanNorm_eq hU (fun i => (hf.add hg).eval i),
    eLpMeanNormOn_two_euclideanNorm_eq hU (fun i => hf.eval i),
    eLpMeanNormOn_two_euclideanNorm_eq hU (fun i => hg.eval i),
    ← ENNReal.ofReal_add hf₀ hg₀,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hf₀ hg₀)] at h
  exact h

/-- A common stretched exponential majorant for the unit-ball gradients of the linearized
correctors in all unit directions, as in (3.87). -/
theorem lemma_3_17_unit_gradient (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (hK : 1 < K) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ S : HomogenizationData P, ∃ Y : CoefficientField d K → ℝ,
        OsBound P Y (2 + ε) C ∧
        ∀ᵐ a ∂P, ∀ e : Vec d, euclideanNorm e = 1 →
          vectorRms volume (ball 0 1) ((S.linearize.corrector e).grad a) ≤ Y a := by
  obtain ⟨δ, M, hδ, hM, hMeyers⟩ := unit_ball_gradient_meyers hd hK.le
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let q := (d : ℝ) / (2 + δ)
  let s := q * (2 + δ / 2)
  have hq : 0 < q := div_pos hdpos (by linarith)
  have hs : 0 < s := mul_pos hq (by linarith)
  have hsd : s < d := by
    dsimp only [s, q]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < 2 + δ)]
    nlinarith [mul_pos hdpos hδ]
  have hsdiv : s / q = 2 + δ / 2 := (div_eq_iff hq.ne').2 (by unfold s; ring)
  obtain ⟨β, C₀, -, hC₀, hc⟩ := lemma_3_17_oscillation_gradient d hd K hK
  obtain ⟨Cs, hCs, hc⟩ := hc s hs hsd
  let D := M * (1 + C₀) + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let A := Real.sqrt d * D
  have hA : 0 < A := mul_pos (Real.sqrt_pos.2 hdpos) hD
  refine ⟨δ / 2, A * Cs ^ q, by positivity, by positivity, ?_⟩
  intro P hP S
  obtain ⟨X, hXm, hX, hgood⟩ := hc P hP S
  let R := fun a => max (X a) 1
  have hRm : Measurable R := hXm.max measurable_const
  have hR : OsBound P R s Cs := hX.of_le_ae hRm
    (hgood.mono fun a ha => by dsimp [R]; simp [max_eq_left ha.1])
  refine ⟨fun a => A * R a ^ q, ?_, ?_⟩
  · rw [← hsdiv]
    exact (hR.rpow (fun a => (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_right _ _)) hq).const_mul hA
  filter_upwards [hgood,
    ae_all_iff.mpr (fun i : Fin d => (S.corrector (unitVector i)).locally_square_integrable),
    ae_all_iff.mpr (fun i : Fin d => (S.corrector (unitVector i)).weak_gradient),
    ae_all_iff.mpr (fun i : Fin d => (S.corrector (unitVector i)).harmonic)]
    with a ha hloc hweak hdiv
  let r := R a
  have hr1 : 1 ≤ r := le_max_right _ _
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  have hXr : X a ≤ r := le_max_left _ _
  have hX2r : X a ≤ 2 * r := hXr.trans (by linarith)
  have hunit : ∀ i : Fin d, euclideanNorm (unitVector i) = 1 := fun i => by
    change Real.sqrt (dotProduct (Pi.single i (1 : ℝ)) (Pi.single i 1)) = 1
    rw [single_dotProduct, Pi.single_eq_same, one_mul, Real.sqrt_one]
  have hv1 : volume (ball (0 : Vec d) 1) ≠ 0 := volume_ball_ne_zero' 0 one_pos
  have hv2 : volume (ball (0 : Vec d) (2 * r)) ≠ 0 := volume_ball_ne_zero' 0 (by positivity)
  have hconst : ∀ (ρ : ℝ), 0 < ρ → ∀ e : Vec d,
      vectorRms volume (ball (0 : Vec d) ρ) (fun _ => e) = euclideanNorm e := by
    intro ρ hρ e
    rw [vectorRms, setAverage_const (volume_ball_ne_zero' 0 hρ) (volume_ball_ne_top' 0 ρ)]
    rfl
  have hpow : 1 ≤ r ^ q := Real.one_le_rpow hr1 hq.le
  have hcoord : ∀ i : Fin d,
      vectorRms volume (ball 0 1) ((S.corrector (unitVector i)).grad a) ≤ D * r ^ q := by
    intro i
    let e := unitVector i
    let φ := S.corrector e
    let V := ball (0 : Vec d) (2 * r)
    let G := fun x => e + φ.grad a x
    have hV : 0 < 2 * r := by positivity
    have hloc2 := hloc i (2 * r) hV
    have hg2 : MemLp G 2 (volume.restrict V) := (memLp_const e).add hloc2.2
    have hw2 : HasWeakGradient V (fun x => dot e x + φ.potential a x) G :=
      hasWeakGradient_add (hasWeakGradient_mono (Set.subset_univ V) (hasWeakGradient_dot e))
        (hasWeakGradient_mono (Set.subset_univ V) (hweak i))
    have hdiv2 : HasWeakDivergence V (fun x => (a x).mulVec (G x)) (fun _ => 0) :=
      (hdiv i).mono' (Set.subset_univ V)
    have hφ2 : vectorRms volume V (φ.grad a) ≤ C₀ := by
      have hh := (ha.2 (unitVector i) (hunit i) (2 * r) hX2r).2
      simpa only [vectorRms, HomogenizationData.linearize_grad_unitVector] using hh
    have hG2 : vectorRms volume V G ≤ 1 + C₀ := by
      have hh := vectorRms_add_le_of_memLp hv2 (memLp_const e) hloc2.2
      rw [hconst (2 * r) hV e, hunit i] at hh
      exact hh.trans (add_le_add (le_refl 1) hφ2)
    have hG1 := hMeyers r hr1 a (fun x => dot e x + φ.potential a x) G
      ((memLp_dot_ball e (2 * r)).add hloc2.1) (fun i => hg2.eval i) hw2 hdiv2
    have hsmall : ball (0 : Vec d) 1 ⊆ V := by
      intro x hx
      change euclideanNorm (x - 0) < 1 at hx
      change euclideanNorm (x - 0) < 2 * r
      linarith
    have hg1 := hg2.mono_measure (Measure.restrict_mono hsmall le_rfl)
    have hminus := vectorRms_add_le_of_memLp hv1 hg1 (memLp_const (-e))
    have hnormneg : euclideanNorm (-e) = 1 := by
      rw [← neg_one_smul ℝ e, euclideanNorm_smul_abs]
      simp [e, hunit i]
    rw [hconst 1 one_pos (-e), hnormneg] at hminus
    have heq : (fun x => G x + -e) = φ.grad a := by
      funext x
      dsimp [G]
      abel
    rw [heq] at hminus
    refine hminus.trans ((add_le_add hG1 (le_refl 1)).trans ?_)
    change M * r ^ q * vectorRms volume V G + 1 ≤ D * r ^ q
    have hmono := mul_le_mul_of_nonneg_left hG2 (by positivity : 0 ≤ M * r ^ q)
    dsimp only [D]
    nlinarith
  intro e he
  let B : ℝ := ∑ i : Fin d, Real.sqrt (ballOscillation ((S.corrector (unitVector i)).potential a) 1)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have hBbound : ∀ i : Fin d,
      Real.sqrt (ballOscillation ((S.corrector (unitVector i)).potential a) 1) ≤ B := fun i =>
    Finset.single_le_sum (f := fun j : Fin d => Real.sqrt (ballOscillation
      ((S.corrector (unitVector j)).potential a) 1)) (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ i)
  have hb := S.linearize_oscillation_gradient_le a e 1 B (D * r ^ q) he hB (by positivity)
    (fun i => (hloc i 1 one_pos).1) (fun i => (hloc i 1 one_pos).2) hBbound hcoord
  change vectorRms volume (ball 0 1) ((S.linearize.corrector e).grad a) ≤ A * r ^ q
  exact hb.2.trans_eq (by dsimp [A]; ring)

/-- For every admissible law, the first-order correctors admit a family with the common
unit-ball gradient majorant of (3.87). -/
theorem lemma_3_17_unit_gradient_of_law (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (hK : 1 < K) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∃ S : HomogenizationData P, ∃ Y : CoefficientField d K → ℝ,
        OsBound P Y (2 + ε) C ∧
        ∀ᵐ a ∂P, ∀ e : Vec d, euclideanNorm e = 1 →
          vectorRms volume (ball 0 1) ((S.corrector e).grad a) ≤ Y a := by
  obtain ⟨ε, C, hε, hC, h⟩ := lemma_3_17_unit_gradient d hd K hK
  refine ⟨ε, C, hε, hC, fun P hP => ?_⟩
  obtain ⟨S⟩ := homogenizationDataExists d hd K hK P hP
  exact ⟨S.linearize, h P hP S⟩

end QSH
