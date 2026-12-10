import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Bridge
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientSub
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakCongruence
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationProof
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Base
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Energy
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorDivergenceProof
import QuantitativeStochasticHomogenization.Ch01.Sec03.SubadditiveLimit

/-!
# Lemma 3.16 by the printed route: the correctors

Armstrong–Kuusi–Mourrat, Lemma 3.16 (AKM 6925-6969). The two parts of the formalization are
joined here into the corrector of Definition 3.14 in every direction `e`:
* S2 (`ae_exists_isSlopeCorrected_of_slope`, (ii)_1 of Theorem 3.8): almost surely there is
  `u ∈ A_1` with `u − ℓ_e` sublinear; `φ_e := u − ℓ_e`;
* S3 (`IsSlopeCorrected.ae_eq_add_const` with (i)_0): `∇u` is unique, so it is the field fixed by
  step S3 (`isS3CorrectorGradient_of_isSlopeCorrected`), and it has a jointly measurable version
  (`exists_measurable_version_of_S3`);
* S4 (`ae_isSlopeCorrected_translate_eq`): stationarity;
* the sublinearity of the statement, with the mean subtracted
  (`IsSlopeCorrected.tendsto_sub_average`).

With the homogenized matrix of Definition 1.2 (`exists_homogenizedMatrix`), this gives
`homogenizationDataExists_printed`. It does not replace `homogenizationDataExists`: Theorem 3.8,
used here, reaches `homogenizationDataExists` itself (through `theorem_2_4`, by
`exists_ae_sublinearCorrectorFamily`, and through `Theorem38Round`, by `UniformGaussianRate`), so
the replacement would be circular until those two uses are rerouted.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- `u ∈ A_1` corrects the slope `e` exactly when the element of `A₁` with potential `u` is
sublinear from `e` in the sense of step S3. -/
theorem HarmonicA1.sublinearFrom_iff {a : CoefficientField d Λ} (w : HarmonicA1 a) (e : Vec d) :
    w.SublinearFrom e ↔ IsSlopeCorrected a e w.potential :=
  ⟨fun h => ⟨w.potential_mem_solutionGrowthSpace, h⟩, fun h => h.2⟩

/-- **Step S3 at one field**: given (i)_0 at `a`, the gradient of a corrector of slope `e` is the
field fixed by step S3: an element of `A₁` sublinear from `e` exists (the bridge), and every such
element has this gradient (uniqueness up to constants). -/
theorem isS3CorrectorGradient_of_isSlopeCorrected {a : CoefficientField d Λ} {A : Mat d}
    (h0 : ∀ w ∈ solutionGrowthSpace a 0, ∃ p ∈ harmonicPolys A 0,
      ∀ᵐ x ∂(volume : Measure (Vec d)), w x = p x)
    {e : Vec d} (w : HarmonicA1 a) (hw : IsSlopeCorrected a e w.potential) :
    IsS3CorrectorGradient e a w.grad := by
  refine ⟨⟨w, ae_of_all _ fun _ => rfl, (w.sublinearFrom_iff e).2 hw⟩, fun w' hw' => ?_⟩
  obtain ⟨c, hc⟩ := ((w'.sublinearFrom_iff e).1 hw').ae_eq_add_const h0 hw
  have h1 : HasWeakGradient Set.univ w.potential w'.grad := by
    refine hasWeakGradient_congr_ae isOpen_univ (w'.weak_gradient.sub_const c) ?_ (ae_eq_refl _)
    rw [Measure.restrict_univ]
    filter_upwards [hc] with x hx
    show w'.potential x - c = w.potential x
    linarith
  filter_upwards [HasWeakGradient.ae_eq isOpen_univ h1 w.weak_gradient] with x hx
  exact hx (mem_univ x)

section Construction

variable (hd : 2 ≤ d) (hΛ : 1 < Λ) {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P)

open Classical in
/-- The element of `A_1` correcting the slope `e` (S2), chosen at every field where one exists. -/
def slopeCorrection (a : CoefficientField d Λ) (e : Vec d) : Vec d → ℝ :=
  if h : ∃ u, IsSlopeCorrected a e u then h.choose else 0

theorem isSlopeCorrected_slopeCorrection {a : CoefficientField d Λ} {e : Vec d}
    (h : ∃ u, IsSlopeCorrected a e u) : IsSlopeCorrected a e (slopeCorrection a e) := by
  classical
  rw [slopeCorrection, dite_eq_left h]
  exact h.choose_spec

open Classical in
/-- The gradient of the chosen corrector (the bridge gives it a weak gradient on `ℝ^d`). -/
def slopeCorrectionGrad (a : CoefficientField d Λ) (e : Vec d) : Vec d → Vec d :=
  if h : ∃ w : HarmonicA1 a, w.potential = slopeCorrection a e then h.choose.grad else 0

theorem exists_harmonicA1_slopeCorrection {a : CoefficientField d Λ} {e : Vec d}
    (h : ∃ u, IsSlopeCorrected a e u) :
    ∃ w : HarmonicA1 a, w.potential = slopeCorrection a e ∧ w.grad = slopeCorrectionGrad a e ∧
      IsSlopeCorrected a e w.potential := by
  classical
  have hu := isSlopeCorrected_slopeCorrection h
  have hex := exists_harmonicA1_of_mem_solutionGrowthSpace hu.1
  refine ⟨hex.choose, hex.choose_spec, ?_, by rw [hex.choose_spec]; exact hu⟩
  rw [slopeCorrectionGrad, dite_eq_left hex]

include hd hΛ hP in
/-- (i)_0 of Theorem 3.8 and S2 hold almost surely. -/
theorem ae_zero_and_slope :
    ∀ᵐ a ∂P, (∀ w ∈ solutionGrowthSpace a 0, ∃ p ∈ harmonicPolys (homogenizedMatrix P) 0,
      ∀ᵐ x ∂(volume : Measure (Vec d)), w x = p x) ∧ ∀ ξ : Vec d, ∃ u, IsSlopeCorrected a ξ u := by
  have hs : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  obtain ⟨C, -, h0⟩ := theorem_3_8_zero hd hΛ one_pos hs
  obtain ⟨X, -, -, hX⟩ := h0 P hP
  filter_upwards [hX, ae_exists_isSlopeCorrected_of_slope hd hΛ P hP] with a ha hb
  exact ⟨ha.1, hb⟩

include hd hΛ hP in
/-- **The S3 gradients have a jointly measurable version** (Definition 3.14). -/
theorem exists_measurable_slopeCorrectionGrad (e : Vec d) :
    ∃ G : CoefficientField d Λ × Vec d → Vec d, Measurable G ∧
      ∀ᵐ a ∂P, ∀ᵐ x ∂volume, G (a, x) = slopeCorrectionGrad a e x - e := by
  have : IsProbabilityMeasure P := hP.1
  refine exists_measurable_version_of_S3 hd hΛ e (fun a => slopeCorrectionGrad a e) ?_
  filter_upwards [ae_zero_and_slope hd hΛ hP] with a ha
  obtain ⟨w, -, hwg, hw⟩ := exists_harmonicA1_slopeCorrection (ha.2 e)
  rw [← hwg]
  exact isS3CorrectorGradient_of_isSlopeCorrected ha.1 w hw

/-- `w.grad = e + G(a, ·)` almost everywhere, for the S2 element `w` at a field of the S2 event. -/
private theorem grad_ae_eq_add {a : CoefficientField d Λ} {e : Vec d} {G : Vec d → Vec d}
    (hG : ∀ᵐ x ∂(volume : Measure (Vec d)), G x = slopeCorrectionGrad a e x - e) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), slopeCorrectionGrad a e x = e + G x := by
  filter_upwards [hG] with x hx
  rw [hx]
  abel

/-- **The first-order corrector of slope `e`**, Lemma 3.16 by the printed route:
`φ_e = u − ℓ_e` with `u` from S2, its gradient the measurable version of the S3 field. -/
def printedCorrector (e : Vec d) : Corrector P e where
  potential a x := slopeCorrection a e x - dot e x
  grad a x := (exists_measurable_slopeCorrectionGrad hd hΛ hP e).choose (a, x)
  measurable_grad := (exists_measurable_slopeCorrectionGrad hd hΛ hP e).choose_spec.1.comp
    measurable_id
  weak_gradient := by
    filter_upwards [ae_zero_and_slope hd hΛ hP,
      (exists_measurable_slopeCorrectionGrad hd hΛ hP e).choose_spec.2] with a ha hG
    obtain ⟨w, hwp, hwg, -⟩ := exists_harmonicA1_slopeCorrection (ha.2 e)
    have h := hasWeakGradient_sub w.weak_gradient (hasWeakGradient_dot e)
    rw [hwp, hwg] at h
    refine hasWeakGradient_congr_ae isOpen_univ h (ae_eq_refl _) ?_
    rw [Measure.restrict_univ]
    filter_upwards [hG] with x hx
    exact hx.symm
  locally_square_integrable := by
    filter_upwards [ae_zero_and_slope hd hΛ hP,
      (exists_measurable_slopeCorrectionGrad hd hΛ hP e).choose_spec.2] with a ha hG R hR
    obtain ⟨w, hwp, hwg, hw⟩ := exists_harmonicA1_slopeCorrection (ha.2 e)
    have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
      isFiniteMeasure_restrict.2 (volume_ball_ne_top' 0 R)
    refine ⟨(memLp_ball_of_mem_solutionGrowthSpace (hwp ▸ hw.1) 0 R).sub (memLp_dot_ball e R),
      ?_⟩
    have h2 : MemLp (fun x => slopeCorrectionGrad a e x - e) 2
        (volume.restrict (ball (0 : Vec d) R)) :=
      (hwg ▸ Lemma415Energy.memLp_grad_ball' w 0 R :
        MemLp (slopeCorrectionGrad a e) 2 (volume.restrict (ball (0 : Vec d) R))).sub
        (memLp_const e)
    exact h2.ae_eq (ae_restrict_of_ae (hG.mono fun x hx => hx.symm))
  stationary := by
    intro z
    set v := latticeShift z
    set G := (exists_measurable_slopeCorrectionGrad hd hΛ hP e).choose
    have hGae := (exists_measurable_slopeCorrectionGrad hd hΛ hP e).choose_spec.2
    have hT : AEMeasurable (translate (Λ := Λ) v) P :=
      (measurable_translateCoefficient v).aemeasurable
    have hmap : P.map (translate v) = P := hP.2.1 z
    have hS' : ∀ᵐ a ∂P, (∀ w ∈ solutionGrowthSpace (translate v a) 0,
        ∃ p ∈ harmonicPolys (homogenizedMatrix P) 0, ∀ᵐ x ∂(volume : Measure (Vec d)),
          w x = p x) ∧ ∀ ξ : Vec d, ∃ u, IsSlopeCorrected (translate v a) ξ u :=
      ae_of_ae_map (p := fun y => (∀ w ∈ solutionGrowthSpace y 0,
        ∃ p ∈ harmonicPolys (homogenizedMatrix P) 0, ∀ᵐ x ∂(volume : Measure (Vec d)),
          w x = p x) ∧ ∀ ξ : Vec d, ∃ u, IsSlopeCorrected y ξ u) hT
        (by rw [hmap]; exact ae_zero_and_slope hd hΛ hP)
    have hGae' : ∀ᵐ a ∂P, ∀ᵐ x ∂(volume : Measure (Vec d)),
        G (translate v a, x) = slopeCorrectionGrad (translate v a) e x - e :=
      ae_of_ae_map (p := fun y => ∀ᵐ x ∂(volume : Measure (Vec d)),
        G (y, x) = slopeCorrectionGrad y e x - e) hT (by rw [hmap]; exact hGae)
    filter_upwards [ae_zero_and_slope hd hΛ hP, hS', hGae, hGae',
      ae_isSlopeCorrected_translate_eq hd hΛ P hP z] with a ha ha' hGa hGa' htr
    obtain ⟨w, hwp, hwg, hw⟩ := exists_harmonicA1_slopeCorrection (ha.2 e)
    obtain ⟨w', hwp', hwg', hw'⟩ := exists_harmonicA1_slopeCorrection (ha'.2 e)
    obtain ⟨c, hc⟩ := htr e w.potential w'.potential hw hw'
    -- `x ↦ u(x + v) + c` has gradient `∇u(x + v)` and agrees with `u'`
    have h1 : HasWeakGradient Set.univ w'.potential fun x => w.grad (x + v) := by
      refine hasWeakGradient_congr_ae isOpen_univ
        ((hasWeakGradient_comp_add w.weak_gradient v).sub_const (-c)) ?_ (ae_eq_refl _)
      rw [Measure.restrict_univ]
      filter_upwards [hc] with x hx
      rw [hx, add_comm v x]
      ring
    have h2 := HasWeakGradient.ae_eq isOpen_univ h1 w'.weak_gradient
    have hshift : ∀ᵐ x ∂(volume : Measure (Vec d)), G (a, x + v) =
        slopeCorrectionGrad a e (x + v) - e :=
      (measurePreserving_add_right volume v).quasiMeasurePreserving.ae hGa
    filter_upwards [hshift, hGa', h2] with x hx1 hx2 hx3
    show G (a, x + v) = G (translate v a, x)
    rw [hx1, hx2, ← hwg, ← hwg', hx3 (mem_univ x)]
  harmonic := by
    filter_upwards [ae_zero_and_slope hd hΛ hP,
      (exists_measurable_slopeCorrectionGrad hd hΛ hP e).choose_spec.2] with a ha hG
    obtain ⟨w, -, hwg, -⟩ := exists_harmonicA1_slopeCorrection (ha.2 e)
    refine HasWeakDivergence.congr_ae w.harmonic ?_ (ae_eq_refl _)
    filter_upwards [grad_ae_eq_add hG] with x hx
    rw [hwg, hx]
  sublinear := by
    filter_upwards [ae_zero_and_slope hd hΛ hP] with a ha
    exact (isSlopeCorrected_slopeCorrection (ha.2 e)).tendsto_sub_average

/-- **Existence of homogenization data for every law**, Lemma 3.16 by the printed route
(correctors from (i)_1, (ii)_1 and (i)_0 of Theorem 3.8, stationarity by translation, joint
measurability by step S3) and Definition 1.2 (the homogenized matrix with the limit (1.22)). -/
theorem homogenizationDataExists_printed : HomogenizationDataExists := by
  intro d hd Λ hΛ P hP
  obtain ⟨A, hA, hlim⟩ := exists_homogenizedMatrix hP (by linarith : (0 : ℝ) ≤ Λ)
  exact ⟨{
    corrector := fun e => printedCorrector hd hΛ hP e
    homogenized := A
    symmetric := hA
    variational_limit := hlim }⟩

end Construction

end QSH
