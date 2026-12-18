import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma109
import QuantitativeStochasticHomogenization.Ch10.Sec04.TwoScaleGeneralIdentity
import QuantitativeStochasticHomogenization.Ch11.Sec05.Rescaling
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331MeyersDomainScaling

/-!
# Dilation of the response space for Lemma 10.8

Under a positive dilation the potential scales by the inverse dilation,
so the gradient and the solenoidal field both transform by composition.
Pull tests back by the inverse dilation in each orthogonality identity.
-/

open MeasureTheory
open scoped ENNReal Pointwise
open _root_.Homogenization (vecDot)

noncomputable section
namespace QSH.CaccioppoliResponse

variable {d : ℕ} {Λ t : ℝ} {U V : Set (Vec d)}

private theorem inverse_preimage (ht : 0 < t) (h : {y : Vec d | t • y ∈ U} = V) :
    {x : Vec d | t⁻¹ • x ∈ V} = U := by
  rw [← h]
  ext x
  simp only [Set.mem_ofPred_eq, smul_inv_smul₀ ht.ne']

private theorem pullMem (ht : 0 < t) (h : {y : Vec d | t • y ∈ U} = V)
    {F : Vec d → Vec d} (hf : MemLp F 2 (volume.restrict U)) :
    MemLp (fun y => F (t • y)) 2 (volume.restrict V) := by
  rw [← h]
  exact MemLp.comp_smul_preimage ht hf

private theorem pullAE (ht : 0 < t) (h : {y : Vec d | t • y ∈ U} = V)
    {F G : Vec d → Vec d} (he : F =ᵐ[volume.restrict U] G) :
    (fun y => F (t • y)) =ᵐ[volume.restrict V] fun y => G (t • y) := by
  have hq : Measure.QuasiMeasurePreserving (fun y : Vec d => t • y)
      (volume.restrict V) (volume.restrict U) := by
    refine ⟨measurable_const_smul t, ?_⟩
    rw [← h, map_smul_restrict_preimage ht]
    exact Measure.smul_absolutelyContinuous
  exact hq.ae_eq_comp he

private theorem pullH1 (ht : 0 < t) (h : {y : Vec d | t • y ∈ U} = V)
    {u : Vec d → ℝ} {G : Vec d → Vec d} (hu : H1 U u G) :
    H1 V (fun y => t⁻¹ * u (t • y)) (fun y => G (t • y)) := by
  rw [← h]
  exact H1.comp_smul_left ht hu

private theorem pullH01 (ht : 0 < t) (h : {y : Vec d | t • y ∈ U} = V)
    {u : Vec d → ℝ} {G : Vec d → Vec d} (hu : H01 U u G) :
    H01 V (fun y => t⁻¹ * u (t • y)) (fun y => G (t • y)) := by
  rw [← h]
  exact H01.comp_smul_left ht hu

private theorem pullZero (ht : 0 < t) (h : {y : Vec d | t • y ∈ U} = V)
    (f : Vec d → ℝ) (hf : ∫ x in U, f x = 0) :
    ∫ y in V, f (t • y) = 0 := by
  rw [Measure.setIntegral_comp_smul_of_pos volume f V ht, ← h,
    Lemma331MeyersDomain.smul_preimage_smul ht, hf, smul_zero]

private theorem pullSol (ht : 0 < t) (h : {y : Vec d | t • y ∈ U} = V)
    (hv : volume V ≠ ⊤) {F : Vec d → Vec d} (hf : IsL2SolOn U F) :
    IsL2SolOn V (fun y => F (t • y)) := by
  refine ⟨pullMem ht h hf.1, fun φ => ?_⟩
  have hp := pullH01 (inv_pos.2 ht) (inverse_preimage ht h) (H01.ofCGH10Function hv φ)
  have hz := pullZero ht h
    (fun x => vecDot (F x) (φ.toH1Function.grad (t⁻¹ • x))) (hf.2 hp.toCGH10Function)
  simpa only [inv_smul_smul₀ ht.ne'] using hz

private theorem pullSol0 (ht : 0 < t) (h : {y : Vec d | t • y ∈ U} = V)
    (hv : volume V ≠ ⊤) {F : Vec d → Vec d} (hf : IsL2Sol0On U F) :
    IsL2Sol0On V (fun y => F (t • y)) := by
  refine ⟨pullMem ht h hf.1, fun φ => ?_⟩
  have hp := pullH1 (inv_pos.2 ht) (inverse_preimage ht h) (H1.ofH1Function hv φ)
  have hz := pullZero ht h
    (fun x => vecDot (F x) (φ.grad (t⁻¹ • x))) (hf.2 hp.toH1Function')
  simpa only [inv_smul_smul₀ ht.ne'] using hz

/-- A response field on a bounded set pulls back to the corresponding response
field on its dilated preimage, with coefficients composed with the same dilation. -/
theorem pullResponse (ht : 0 < t) (h : {y : Vec d | t • y ∈ U} = V)
    (hu : volume U ≠ ⊤) (hv : volume V ≠ ⊤) {a : GeneralCoefficientField d Λ}
    {S₁ S₂ : Vec d → Vec d} (hS : a.IsResponseField U S₁ S₂) :
    (rescaledGeneralCoefficientField a (inv_ne_zero ht.ne')).IsResponseField V
      (fun y => S₁ (t • y)) (fun y => S₂ (t • y)) := by
  obtain ⟨hu₁, u, he⟩ := hS.1
  have hpot := pullH1 ht h (H1.ofH1Function hu u)
  refine ⟨⟨pullMem ht h hu₁, hpot.toH1Function', pullAE ht h he⟩,
    pullSol ht h hv hS.2.1, fun T₁ T₂ hT₁ hT₂ => ?_⟩
  have hi := inverse_preimage ht h
  have ht' := inv_pos.2 ht
  obtain ⟨hp, φ, heφ⟩ := hT₁
  have hφ := pullH01 ht' hi (H01.ofCGH10Function hv φ)
  have hT : IsL2Pot0On U (fun x => T₁ (t⁻¹ • x)) :=
    ⟨pullMem ht' hi hp, hφ.toCGH10Function, pullAE ht' hi heφ⟩
  have hz := pullZero ht h
    (fun x => representativePairing (a x) (T₁ (t⁻¹ • x)) (T₂ (t⁻¹ • x)) (S₁ x) (S₂ x))
    (hS.2.2 _ _ hT (pullSol0 ht' hi hu hT₂))
  simpa only [rescaledGeneralCoefficientField_apply, inv_inv, inv_smul_smul₀ ht.ne'] using hz

end QSH.CaccioppoliResponse
