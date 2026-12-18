import QuantitativeStochasticHomogenization.AppB.SteinLipschitzParametric
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth locally compactly supported integral kernels

A kernel smooth jointly in the evaluation point and the integration
parameter can be differentiated in the evaluation point on any fixed
compact integration region. Compactness supplies uniform local bounds,
while a continuous linear inclusion extracts the spatial derivatives.
-/

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff
noncomputable section
namespace QSH.SteinLipschitz

section LocalIntegral
variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
  {F : E × Z → ℝ} {U : Set E} {V : Set Z} {μ : Measure Z}

omit [ProperSpace E] [MeasurableSpace Z] [BorelSpace Z] in
private theorem spatialPart_deriv (hU : IsOpen U) (hV : IsOpen V)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ V)) {x : E} {z : Z} (hx : x ∈ U) (hz : z ∈ V)
    (j : ℕ) :
    iteratedFDeriv ℝ j (fun y => F (y,z)) x =
      (iteratedFDeriv ℝ j F (x,z)).compContinuousLinearMap (fun _ => ContinuousLinearMap.inl ℝ E Z) := by
  let e := ContinuousLinearMap.inl ℝ E Z
  let G := fun p : E × Z => F (p + (0,z))
  let S := (fun p : E × Z => p + (0,z)) ⁻¹' (U ×ˢ V)
  have ho : IsOpen S := (hU.prod hV).preimage (continuous_id.add continuous_const)
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G S := hF.comp (contDiff_id.add contDiff_const).contDiffOn
    (fun _ h => h)
  have heS : e ⁻¹' S = U := by ext r; simp [e,S,hz]
  have he : e x ∈ S := by change x ∈ e ⁻¹' S; rwa [heS]
  have h := e.iteratedFDerivWithin_comp_right hG ho.uniqueDiffOn
    (by rw [heS]; exact hU.uniqueDiffOn) he (i := j) (by exact_mod_cast le_top)
  rw [heS, iteratedFDerivWithin_of_isOpen j hU hx,
    iteratedFDerivWithin_of_isOpen j ho he] at h
  change iteratedFDeriv ℝ j (fun y => F (y,z)) x = _
  have hcomp : G ∘ e = fun y => F (y,z) := by
    funext y
    simp [G,e]
  have hge : iteratedFDeriv ℝ j G (e x) = iteratedFDeriv ℝ j F (x,z) := by
    change iteratedFDeriv ℝ j (fun p => F (p + (0,z))) (e x) = _
    rw [iteratedFDeriv_comp_add_right]
    congr 1
    simp [e]
  rw [hcomp,hge] at h
  exact h

omit [ProperSpace E] [MeasurableSpace Z] [BorelSpace Z] in
theorem spatialPart_continuous (hU : IsOpen U) (hV : IsOpen V)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ V)) (j : ℕ) :
    ContinuousOn (fun p : E × Z => iteratedFDeriv ℝ j (fun y => F (y,p.2)) p.1) (U ×ˢ V) := by
  have h := ContinuousOn.continuousOn_iteratedFDeriv hF (hU.prod hV) (k := j)
    (by exact_mod_cast le_top)
  let T := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    (fun _ : Fin j => ContinuousLinearMap.inl ℝ E Z)
  refine (T.continuous.comp_continuousOn h).congr ?_
  intro p hp
  exact spatialPart_deriv hU hV hF hp.1 hp.2 j

/-- Smoothness and the derivative formula for a compact parameter integral.
A point outside the integration region may be filled arbitrarily, because
all derivatives are taken with the integration parameter fixed. -/
theorem compactIntegral_smooth_deriv (hU : IsOpen U) (hV : IsOpen V)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (U ×ˢ V)) {K : Set Z} (hK : IsCompact K) (hKV : K ⊆ V)
    {w : Z → ℝ} (hw : IntegrableOn w K μ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∫ z in K, w z * F (x,z) ∂μ) U ∧
      ∀ j : ℕ, ∀ x ∈ U,
        iteratedFDeriv ℝ j (fun x => ∫ z in K, w z * F (x,z) ∂μ) x =
        ∫ z in K, w z • iteratedFDeriv ℝ j (fun y => F (y,z)) x ∂μ := by
  have hlocal (x : E) (hx : x ∈ U) : ∃ N : Set E, IsOpen N ∧ x ∈ N ∧ N ⊆ U ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ∫ z in K, w z * F (x,z) ∂μ) N ∧
      ∀ j : ℕ, iteratedFDeriv ℝ j (fun x => ∫ z in K, w z * F (x,z) ∂μ) x =
        ∫ z in K, w z • iteratedFDeriv ℝ j (fun y => F (y,z)) x ∂μ := by
    classical
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU x hx
    let N := Metric.ball x (r/2)
    let L := Metric.closedBall x (r/2)
    have hN := Metric.isOpen_ball (x := x) (ε := r/2)
    have hxN : x ∈ N := Metric.mem_ball_self (half_pos hr)
    have hLU : L ⊆ U := fun _ hz => hball ((show dist _ x ≤ r/2 from hz).trans_lt (half_lt_self hr))
    have hNL : N ⊆ L := Metric.ball_subset_closedBall
    let G := fun y z => if z ∈ K then F (y,z) else 0
    have hG (z : Z) (hz : z ∈ K) : (fun y => G y z) = fun y => F (y,z) := by
      funext y; simp [G,hz]
    have hGs (z : Z) : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => G y z) N := by
      by_cases hz : z ∈ K
      · rw [hG z hz]
        exact hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun y hy => ⟨hLU (hNL hy), hKV hz⟩)
      · simp [G,hz,contDiffOn_const]
    have hm (j : ℕ) (y : E) (hy : y ∈ N) : AEStronglyMeasurable
        (fun z => iteratedFDeriv ℝ j (fun t => G t z) y) (μ.restrict K) := by
      have h : ContinuousOn (fun z : Z => iteratedFDeriv ℝ j (fun t => F (t,z)) y) K :=
        (spatialPart_continuous hU hV hF j).comp
        (continuous_const.prodMk continuous_id).continuousOn
        (fun z hz => ⟨hLU (hNL hy),hKV hz⟩)
      exact (h.aestronglyMeasurable_of_isCompact hK hK.measurableSet).congr
        ((ae_restrict_mem hK.measurableSet).mono fun z hz => by
          change iteratedFDeriv ℝ j (fun t => F (t,z)) y = iteratedFDeriv ℝ j (fun t => G t z) y
          rw [hG z hz])
    have hb (j : ℕ) : ∃ C : ℝ, ∀ᵐ z ∂(μ.restrict K), ∀ y ∈ N,
        ‖iteratedFDeriv ℝ j (fun t => G t z) y‖ ≤ C := by
      obtain ⟨C,hC⟩ := ((isCompact_closedBall x (r/2)).prod hK).exists_bound_of_continuousOn
        ((spatialPart_continuous hU hV hF j).mono (Set.prod_mono hLU hKV))
      refine ⟨C,(ae_restrict_mem hK.measurableSet).mono fun z hz y hy => ?_⟩
      rw [hG z hz]
      exact hC (y,z) ⟨hNL hy,hz⟩
    have he : (fun y => ∫ z in K, w z * G y z ∂μ) = fun y => ∫ z in K, w z * F (y,z) ∂μ := by
      funext y
      refine integral_congr_ae ((ae_restrict_mem hK.measurableSet).mono fun z hz => ?_)
      simp [G,hz]
    refine ⟨N,hN,hxN,hNL.trans hLU,?_,fun j => ?_⟩
    · rw [← he]
      exact contDiffOn_integral_mul hN hw hGs hm hb
    · rw [← he, iteratedFDeriv_integral_mul_eq hN hw hGs hm hb j hxN]
      exact integral_congr_ae ((ae_restrict_mem hK.measurableSet).mono fun z hz => by
        change w z • iteratedFDeriv ℝ j (fun r => G r z) x = _
        rw [hG z hz])
  refine ⟨?_,fun j x hx => ?_⟩
  · intro x hx
    obtain ⟨N,hN,hxN,_,hs,_⟩ := hlocal x hx
    exact (hs.contDiffAt (hN.mem_nhds hxN)).contDiffWithinAt
  · exact (hlocal x hx).choose_spec.2.2.2.2 j

end LocalIntegral
end QSH.SteinLipschitz
