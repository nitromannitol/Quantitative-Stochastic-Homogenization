import QuantitativeStochasticHomogenization.AppB.SobolevSpaces
import QuantitativeStochasticHomogenization.AppB.TheoremB8
import PDEFoundation.Sobolev.Trace.Model.Ext
import PDEFoundation.Sobolev.ClassicalOnOpenWeakGradient

/-!
# The half-space trace lift in the coordinate convention of Appendix B

The pinned PDEFoundation model extension already proves the mollified
half-space estimate, upward-shift convergence and the boundary limit for all
p > 1. We transport this model to the native finite-coordinate ambient space.
The Lipschitz chart assembly can then use the same first-order Sobolev
transport as the fractional extension.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace QSH
open PDE.TraceLane

variable {n : ℕ}

/-- Coordinate splitting at the selected normal direction. -/
def traceSplit (i : Fin (n+1)) : Vec (n+1) ≃ᵐ Vec n × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).trans (MeasurableEquiv.prodComm)

theorem traceSplit_apply (i : Fin (n+1)) (x : Vec (n+1)) :
    traceSplit i x = ((fun j => x (i.succAbove j)), x i) := rfl

/-- The coordinate split is Lebesgue measure preserving. -/
theorem measurePreserving_traceSplit (i : Fin (n+1)) :
    MeasurePreserving (traceSplit i) volume volume := by
  have h := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  exact Measure.measurePreserving_swap.comp h

/-- The same splitting, regarded as a continuous linear map. -/
def traceSplitCLM (i : Fin (n+1)) : Vec (n+1) →L[ℝ] Vec n × ℝ :=
  (ContinuousLinearMap.pi fun j : Fin n =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ) (i.succAbove j)).prod
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+1) => ℝ) i)

theorem traceSplitCLM_apply (i : Fin (n+1)) (x : Vec (n+1)) :
    traceSplitCLM i x = traceSplit i x := rfl

theorem traceSplitCLM_unit_normal (i : Fin (n+1)) :
    traceSplitCLM i (unitVector i) = (0, 1) := by
  apply Prod.ext
  · funext j
    change unitVector i (i.succAbove j) = 0
    simp [unitVector, Fin.succAbove_ne]
  · change unitVector i i = 1
    simp [unitVector]

theorem traceSplitCLM_unit_tangent (i : Fin (n+1)) (j : Fin n) :
    traceSplitCLM i (unitVector (i.succAbove j)) = (PDE.basisVec j, 0) := by
  apply Prod.ext
  · funext k
    change unitVector (i.succAbove j) (i.succAbove k) = PDE.basisVec j k
    simp [unitVector, Pi.single_apply, PDE.basisVec]
  · change unitVector (i.succAbove j) i = 0
    simp [unitVector, Ne.symm (Fin.succAbove_ne i j)]

/-- The upper half-space of the native ambient space. -/
def traceFlatHalf (i : Fin (n+1)) : Set (Vec (n+1)) := {x | 0 < x i}

theorem traceSplit_preimage_upperHalf (i : Fin (n+1)) :
    traceSplit i ⁻¹' upperHalf n = traceFlatHalf i := by
  ext x
  simp [traceSplit_apply, upperHalf, traceFlatHalf]

theorem isOpen_traceFlatHalf (i : Fin (n+1)) : IsOpen (traceFlatHalf i) :=
  isOpen_lt continuous_const (continuous_apply i)

/-- The pinned model lift expressed as a function of native coordinates. -/
def traceFlatModel (i : Fin (n+1)) (g : Vec n → ℝ) (x : Vec (n+1)) : ℝ :=
  modelExt n g (traceSplit i x)

theorem traceFlatModel_contDiffOn (i : Fin (n+1)) {p : ℝ} (hp : 1 < p) {g : Vec n → ℝ}
    (hg : MemLp g (ENNReal.ofReal p) volume) :
    ContDiffOn ℝ 1 (traceFlatModel i g) (traceFlatHalf i) :=
  (modelExt_contDiffOn hp g hg).comp (traceSplitCLM i).contDiff.contDiffOn
    (fun _ hx => ⟨mem_univ _, hx⟩)

theorem traceFlatModel_gradient_normal (i : Fin (n+1)) {p : ℝ} (hp : 1 < p)
    {g : Vec n → ℝ} (hg : MemLp g (ENNReal.ofReal p) volume) {x : Vec (n+1)}
    (hx : x ∈ traceFlatHalf i) :
    gradient (traceFlatModel i g) x i = normDeriv (modelExt n g) (traceSplit i x) := by
  have h := (modelExt_contDiffOn hp g hg).differentiableOn one_ne_zero
    (traceSplit i x) (show traceSplit i x ∈ upperHalf n from ⟨mem_univ _, hx⟩)
  have hD := (h.differentiableAt ((isOpen_upperHalf n).mem_nhds ⟨mem_univ _, hx⟩)).hasFDerivAt.comp
    x (traceSplitCLM i).hasFDerivAt
  change fderiv ℝ (modelExt n g ∘ traceSplit i) x (unitVector i) = _
  rw [hD.fderiv, ContinuousLinearMap.comp_apply, traceSplitCLM_unit_normal]
  rfl

theorem traceFlatModel_gradient_tangent (i : Fin (n+1)) (j : Fin n) {p : ℝ} (hp : 1 < p)
    {g : Vec n → ℝ} (hg : MemLp g (ENNReal.ofReal p) volume) {x : Vec (n+1)}
    (hx : x ∈ traceFlatHalf i) :
    gradient (traceFlatModel i g) x (i.succAbove j) = tanGrad (modelExt n g) (traceSplit i x) j := by
  have h := (modelExt_contDiffOn hp g hg).differentiableOn one_ne_zero
    (traceSplit i x) (show traceSplit i x ∈ upperHalf n from ⟨mem_univ _, hx⟩)
  have hD := (h.differentiableAt ((isOpen_upperHalf n).mem_nhds ⟨mem_univ _, hx⟩)).hasFDerivAt.comp
    x (traceSplitCLM i).hasFDerivAt
  change fderiv ℝ (modelExt n g ∘ traceSplit i) x (unitVector (i.succAbove j)) = _
  rw [hD.fderiv, ContinuousLinearMap.comp_apply, traceSplitCLM_unit_tangent]
  rfl

/-- The Euclidean length of the native gradient equals the model gradient length. -/
theorem traceFlatModel_gradient_norm (i : Fin (n+1)) {p : ℝ} (hp : 1 < p)
    {g : Vec n → ℝ} (hg : MemLp g (ENNReal.ofReal p) volume) {x : Vec (n+1)}
    (hx : x ∈ traceFlatHalf i) :
    euclideanNorm (gradient (traceFlatModel i g) x) = modelGradNorm (modelExt n g) (traceSplit i x) := by
  unfold euclideanNorm euclideanSq dot modelGradNorm
  congr 1
  rw [Fin.sum_univ_succAbove _ i, traceFlatModel_gradient_normal i hp hg hx]
  simp_rw [traceFlatModel_gradient_tangent i _ hp hg hx]
  rw [PDE.vecNormSq_eq_sum_sq]
  simp_rw [← sq]
  ring

/-- First-order membership of the transported model lift and its full energy
estimate. The boundary Gagliardo integral has precisely the exponent
n+p−1 from the order-one trace space. -/
theorem exists_traceFlatModel_energy_le (n : ℕ) {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ (i : Fin (n+1)) (g : Vec n → ℝ),
      MemLp g (ENNReal.ofReal p) volume →
      flatGagliardo n ((n : ℝ)+p-1) p g ≠ ⊤ →
      IsW1p (traceFlatHalf i) (ENNReal.ofReal p) (traceFlatModel i g) (gradient (traceFlatModel i g)) ∧
      (∫⁻ x in traceFlatHalf i, ENNReal.ofReal (|traceFlatModel i g x|^p) +
          ENNReal.ofReal (euclideanNorm (gradient (traceFlatModel i g) x)^p)) ≤
        (C : ℝ≥0∞) * ((∫⁻ x : Vec n, ENNReal.ofReal (|g x|^p)) + flatGagliardo n ((n : ℝ)+p-1) p g) := by
  obtain ⟨C, hC⟩ := modelExt_bound n hp
  refine ⟨C, fun i g hg hfin => ?_⟩
  have hU := isOpen_traceFlatHalf i
  have hcont := traceFlatModel_contDiffOn i hp hg
  have hgrad : ContinuousOn (gradient (traceFlatModel i g)) (traceFlatHalf i) :=
    continuousOn_pi.2 fun j => (hcont.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have he : (∫⁻ x in traceFlatHalf i, ENNReal.ofReal (|traceFlatModel i g x|^p) +
          ENNReal.ofReal (euclideanNorm (gradient (traceFlatModel i g) x)^p)) =
      ∫⁻ z in upperHalf n, (ENNReal.ofReal (|modelExt n g z|^p) +
          ENNReal.ofReal (modelGradNorm (modelExt n g) z ^ p)) := by
    rw [← (measurePreserving_traceSplit i).setLIntegral_comp_preimage_emb
      (traceSplit i).measurableEmbedding, traceSplit_preimage_upperHalf]
    apply setLIntegral_congr_fun hU.measurableSet
    intro x hx
    change ENNReal.ofReal (|traceFlatModel i g x|^p) +
      ENNReal.ofReal (euclideanNorm (gradient (traceFlatModel i g) x)^p) = _
    rw [traceFlatModel_gradient_norm i hp hg hx]
    rfl
  refine ⟨?_, he.trans_le (hC g hg)⟩
  have hfin' := he.trans_lt (lintegral_modelExt_lt_top hp hg hfin)
  have hvalue : MemLp (traceFlatModel i g) (ENNReal.ofReal p) (volume.restrict (traceFlatHalf i)) := by
    have hm := hcont.continuousOn.aestronglyMeasurable (μ := volume) hU.measurableSet
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (ENNReal.ofReal_pos.2 (by linarith : 0 < p)).ne'
      ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal (by linarith : 0 ≤ p)]
    simp only [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith : 0 ≤ p)]
    exact (lintegral_mono fun _ => le_self_add).trans_lt hfin'
  have hgradLp : MemLp (gradient (traceFlatModel i g)) (ENNReal.ofReal p)
      (volume.restrict (traceFlatHalf i)) := by
    have hm := hgrad.aestronglyMeasurable (μ := volume) hU.measurableSet
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (ENNReal.ofReal_pos.2 (by linarith : 0 < p)).ne'
      ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal (by linarith : 0 ≤ p)]
    refine (lintegral_mono fun x => ?_).trans_lt hfin'
    refine le_trans ?_ le_add_self
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : 0 ≤ p)]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (PDE.norm_le_vecEuclideanNorm _) (by linarith))
  refine ⟨hvalue, hgradLp, fun j => ?_⟩
  have hweak := PDE.HasWeakGradientOn.of_contDiffOn hU hcont
  have hlocalu := hcont.continuousOn.locallyIntegrableOn (μ := volume) hU.measurableSet
  have hlocalg := (continuousOn_pi.1 hgrad j).locallyIntegrableOn (μ := volume) hU.measurableSet
  refine ⟨hlocalu, hlocalg, fun φ hφ => ?_⟩
  simpa only [gradient, coordinateDerivative, unitVector, PDE.classicalGradient, PDE.basisVec] using
    hweak j φ hφ.1 hφ.2.1 hφ.2.2

end QSH
