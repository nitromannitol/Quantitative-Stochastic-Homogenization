import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Differentiating locally dominated parametric integrals

All orders of a smooth kernel can be integrated against an integrable
weight when its derivatives are uniformly bounded on a neighborhood.
This is the local differentiation argument used for the scale integrals
of the Lipschitz extension, following the existing argument in
Ch08/Sec03/CaloricUnitHigherDerivative.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff

noncomputable section
namespace QSH.SteinLipschitz

section Parametric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {F : E → α → ℝ} {N : Set E} {w : α → ℝ}

private theorem differentiableAt_iteratedFDeriv_of_contDiffOn {f : E → ℝ} (hN : IsOpen N)
    (hf : ContDiffOn ℝ ∞ f N) (n : ℕ) {p : E} (hp : p ∈ N) :
    DifferentiableAt ℝ (iteratedFDeriv ℝ n f) p := by
  have h := (contDiffOn_infty.1 hf (n + 1)).differentiableOn_iteratedFDerivWithin
    (m := n) (by exact_mod_cast n.lt_succ_self) hN.uniqueDiffOn p hp
  have he : iteratedFDeriv ℝ n f =ᶠ[𝓝 p] iteratedFDerivWithin ℝ n f N :=
    Filter.eventually_of_mem (hN.mem_nhds hp) fun q hq =>
      (iteratedFDerivWithin_of_isOpen n hN hq).symm
  exact (h.differentiableAt (hN.mem_nhds hp)).congr_of_eventuallyEq he

private theorem integrable_smul_iteratedFDeriv (hw : Integrable w μ)
    (hm : ∀ n : ℕ, ∀ p ∈ N,
      AEStronglyMeasurable (fun z => iteratedFDeriv ℝ n (fun q => F q z) p) μ)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ᵐ z ∂μ, ∀ p ∈ N,
      ‖iteratedFDeriv ℝ n (fun q => F q z) p‖ ≤ C)
    (n : ℕ) {p : E} (hp : p ∈ N) :
    Integrable (fun z => w z • iteratedFDeriv ℝ n (fun q => F q z) p) μ := by
  obtain ⟨C, hC⟩ := hb n
  refine (hw.norm.const_mul C).mono' (hw.aestronglyMeasurable.smul (hm n p hp)) ?_
  filter_upwards [hC] with z hz
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hz p hp) (norm_nonneg _)

private theorem hasFDerivAt_integral_smul_iteratedFDeriv (hN : IsOpen N) (hw : Integrable w μ)
    (hs : ∀ z, ContDiffOn ℝ ∞ (fun q => F q z) N)
    (hm : ∀ n : ℕ, ∀ p ∈ N,
      AEStronglyMeasurable (fun z => iteratedFDeriv ℝ n (fun q => F q z) p) μ)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ᵐ z ∂μ, ∀ p ∈ N,
      ‖iteratedFDeriv ℝ n (fun q => F q z) p‖ ≤ C)
    (n : ℕ) {p : E} (hp : p ∈ N) :
    HasFDerivAt (fun q => ∫ z, w z • iteratedFDeriv ℝ n (fun r => F r z) q ∂μ)
      (∫ z, w z • fderiv ℝ (iteratedFDeriv ℝ n (fun r => F r z)) p ∂μ) p := by
  obtain ⟨C, hC⟩ := hb (n + 1)
  have hm' : AEStronglyMeasurable
      (fun z => fderiv ℝ (iteratedFDeriv ℝ n (fun r => F r z)) p) μ :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E)
      ℝ).continuous.comp_aestronglyMeasurable
      (hm (n + 1) p hp)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun z => C * ‖w z‖)
    (F' := fun q z => w z • fderiv ℝ (iteratedFDeriv ℝ n (fun r => F r z)) q)
    (hN.mem_nhds hp) ?_ (integrable_smul_iteratedFDeriv hw hm hb n hp)
    (hw.aestronglyMeasurable.smul hm') ?_ (hw.norm.const_mul C) ?_
  · filter_upwards [hN.mem_nhds hp] with q hq
    exact hw.aestronglyMeasurable.smul (hm n q hq)
  · filter_upwards [hC] with z hz q hq
    rw [norm_smul, norm_fderiv_iteratedFDeriv, mul_comm]
    exact mul_le_mul_of_nonneg_right (hz q hq) (norm_nonneg _)
  · filter_upwards [] with z q hq
    exact (differentiableAt_iteratedFDeriv_of_contDiffOn hN (hs z) n hq).hasFDerivAt.const_smul
      (w z)

theorem iteratedFDeriv_integral_mul_eq (hN : IsOpen N) (hw : Integrable w μ)
    (hs : ∀ z, ContDiffOn ℝ ∞ (fun q => F q z) N)
    (hm : ∀ n : ℕ, ∀ p ∈ N,
      AEStronglyMeasurable (fun z => iteratedFDeriv ℝ n (fun q => F q z) p) μ)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ᵐ z ∂μ, ∀ p ∈ N,
      ‖iteratedFDeriv ℝ n (fun q => F q z) p‖ ≤ C)
    (n : ℕ) {p : E} (hp : p ∈ N) :
    iteratedFDeriv ℝ n (fun q => ∫ z, w z * F q z ∂μ) p =
      ∫ z, w z • iteratedFDeriv ℝ n (fun r => F r z) p ∂μ := by
  induction n generalizing p with
  | zero =>
    ext m
    rw [iteratedFDeriv_zero_apply,
      ContinuousMultilinearMap.integral_apply (integrable_smul_iteratedFDeriv hw hm hb 0 hp)]
    simp only [smul_apply, iteratedFDeriv_zero_apply, smul_eq_mul]
  | succ n ih =>
    have he : iteratedFDeriv ℝ n (fun q => ∫ z, w z * F q z ∂μ) =ᶠ[𝓝 p]
        fun q => ∫ z, w z • iteratedFDeriv ℝ n (fun r => F r z) q ∂μ :=
      Filter.eventually_of_mem (hN.mem_nhds hp) fun q hq => ih hq
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, he.fderiv_eq,
      (hasFDerivAt_integral_smul_iteratedFDeriv hN hw hs hm hb n hp).fderiv]
    let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ).symm
    change e _ = _
    refine (ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := μ)
      e.toContinuousLinearEquiv
      (fun z => w z • fderiv ℝ (iteratedFDeriv ℝ n (fun r => F r z)) p)).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change e (w z • _) = _
    rw [LinearIsometryEquiv.map_smul]
    rfl

theorem contDiffOn_integral_mul (hN : IsOpen N) (hw : Integrable w μ)
    (hs : ∀ z, ContDiffOn ℝ ∞ (fun q => F q z) N)
    (hm : ∀ n : ℕ, ∀ p ∈ N,
      AEStronglyMeasurable (fun z => iteratedFDeriv ℝ n (fun q => F q z) p) μ)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ᵐ z ∂μ, ∀ p ∈ N,
      ‖iteratedFDeriv ℝ n (fun q => F q z) p‖ ≤ C) :
    ContDiffOn ℝ ∞ (fun q => ∫ z, w z * F q z ∂μ) N := by
  apply contDiffOn_of_differentiableOn (n := ⊤)
  intro m _ p hp
  have he : iteratedFDerivWithin ℝ m (fun q => ∫ z, w z * F q z ∂μ) N =ᶠ[𝓝 p]
      fun q => ∫ z, w z • iteratedFDeriv ℝ m (fun r => F r z) q ∂μ :=
    Filter.eventually_of_mem (hN.mem_nhds hp) fun q hq =>
      (iteratedFDerivWithin_of_isOpen m hN hq).trans
        (iteratedFDeriv_integral_mul_eq hN hw hs hm hb m hq)
  exact ((hasFDerivAt_integral_smul_iteratedFDeriv hN hw hs hm hb m
    hp).differentiableAt.congr_of_eventuallyEq
    he).differentiableWithinAt

end Parametric

end QSH.SteinLipschitz
