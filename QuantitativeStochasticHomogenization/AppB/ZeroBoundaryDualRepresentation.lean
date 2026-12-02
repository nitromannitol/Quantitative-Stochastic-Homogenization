import QuantitativeStochasticHomogenization.Front.Notation
import PDEFoundation.Sobolev.H1.GraphPairing
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Representation of the zero-boundary Sobolev dual

A continuous functional on the zero-boundary graph is represented by a scalar
and a vector field in unnormalized square-integrable spaces.
-/

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace QSH

variable {d : ℕ} {U : Set (Vec d)}

/-- Every continuous functional on the zero-boundary graph has an `L²` scalar
and vector representation, with the distributional divergence sign convention. -/
theorem exists_zeroBoundary_dual_representation (hU : IsOpen U)
    (L : PDE.H10Graph hU →L[ℝ] ℝ) :
    ∃ (f : Vec d → ℝ) (F : Vec d → Vec d),
      MemLp f 2 (volume.restrict U) ∧
      (∀ i, MemLp (fun x => F x i) 2 (volume.restrict U)) ∧
      ∀ φ : PDE.WeakTestFunction U,
        L (PDE.smoothCompactlySupportedH1GraphToH10Graph hU φ) =
          ∫ x in U, (f x * φ.toFun x - dot (F x) (gradient φ.toFun x)) := by
  obtain ⟨L₁, hL₁, -⟩ := exists_extension_norm_eq
    (PDE.h10GraphClosedSubmodule hU).toSubmodule L
  obtain ⟨L₂, hL₂, -⟩ := exists_extension_norm_eq
    (PDE.weakGradientGraph U (2 : ℝ≥0∞)).toSubmodule L₁
  let A : PDE.ScalarLp U 2 →L[ℝ] ℝ := L₂.comp
    (ContinuousLinearMap.inl ℝ (PDE.ScalarLp U 2) (PDE.HilbertVectorLp U 2))
  let B : PDE.HilbertVectorLp U 2 →L[ℝ] ℝ := L₂.comp
    (ContinuousLinearMap.inr ℝ (PDE.ScalarLp U 2) (PDE.HilbertVectorLp U 2))
  let a := (InnerProductSpace.toDual ℝ (PDE.ScalarLp U 2)).symm A
  let b := (InnerProductSpace.toDual ℝ (PDE.HilbertVectorLp U 2)).symm B
  let f : Vec d → ℝ := a
  let F : Vec d → Vec d := fun x => ((-b) x).toVec
  have hf : MemLp f 2 (volume.restrict U) := Lp.memLp a
  have hFh : MemLp (PDE.toHilbertVecField F) 2 (volume.restrict U) := by
    exact Lp.memLp (-b)
  have hF : ∀ i, MemLp (fun x => F x i) 2 (volume.restrict U) :=
    PDE.gradMemLpOn_iff_memLp_toHilbertVecField.mpr hFh
  refine ⟨f, F, hf, hF, ?_⟩
  intro φ
  let z := PDE.smoothCompactlySupportedH1GraphToH10Graph hU φ
  let w := PDE.W1pFunction.ofContDiff hU (φ.contDiff.of_le (by simp)) φ.hasCompactSupport 2
  have hz₁ : ⇑z.1.1.1 =ᵐ[PDE.volumeOn U] φ.toFun := w.coeFn_toW1pGraph_fst
  have hz₂ : ⇑z.1.1.2 =ᵐ[PDE.volumeOn U] PDE.toHilbertVecField (gradient φ.toFun) :=
    w.coeFn_toW1pGraph_snd
  have hs : (∫ x in U, f x * φ.toFun x) = inner ℝ a z.1.1.1 := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hz₁] with x hx
    rw [hx]
    exact (Real.inner_apply _ _).symm
  have hv : (∫ x in U, PDE.vecDot (F x) (gradient φ.toFun x)) =
      inner ℝ (-b) z.1.1.2 := by
    apply PDE.setIntegral_vecDot_eq_inner_of_ae_eq
    · exact Filter.EventuallyEq.rfl
    · exact hz₂
  have hi₁ : Integrable (fun x => f x * φ.toFun x) (volume.restrict U) :=
    hf.integrable_mul w.memLp
  have hi₂ : Integrable (fun x => dot (F x) (gradient φ.toFun x)) (volume.restrict U) := by
    have h := L2.integrable_inner (𝕜 := ℝ) (-b) z.1.1.2
    apply h.congr
    filter_upwards [hz₂] with x hy
    rw [hy]
    exact PDE.inner_toHilbertVec_eq_vecDot (F x) (gradient φ.toFun x)
  rw [integral_sub hi₁ hi₂, hs]
  change L z = _
  rw [show (∫ x in U, dot (F x) (gradient φ.toFun x)) =
    inner ℝ (-b) z.1.1.2 from hv, inner_neg_left]
  have he : L z = L₂ (z.1.1.1, z.1.1.2) := by
    rw [← hL₁ z, ← hL₂ z.1]
  rw [he, sub_neg_eq_add, InnerProductSpace.toDual_symm_apply,
    InnerProductSpace.toDual_symm_apply]
  change L₂ (z.1.1.1, z.1.1.2) = L₂ (z.1.1.1, 0) + L₂ (0, z.1.1.2)
  rw [← map_add]
  congr 1
  simp

end QSH
