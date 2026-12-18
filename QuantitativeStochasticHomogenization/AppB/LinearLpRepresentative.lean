import QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Linear choice of measurable representatives

The extension of Appendix B must be one linear map on functions. An arbitrary
choice of measurable representative need only commute with addition almost
everywhere. Split the projection from the linear relation of admissible pairs
to make the choice exactly linear, then extend to the whole function space.
-/

open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace QSH

/-- A linear representative map for real-valued functions at any measure.
On the subspace of a.e. measurable inputs its output agrees almost everywhere. -/
theorem exists_linear_measurable_representative {X : Type*} [MeasurableSpace X]
    (μ : Measure X) :
    ∃ P : (X → ℝ) →ₗ[ℝ] (X → ℝ), ∀ u, AEStronglyMeasurable u μ →
      Measurable (P u) ∧ P u =ᵐ[μ] u := by
  let S : Submodule ℝ ((X → ℝ) × (X → ℝ)) :=
    { carrier := {z | Measurable z.2 ∧ z.2 =ᵐ[μ] z.1}
      zero_mem' := ⟨measurable_const, EventuallyEq.rfl⟩
      add_mem' := fun {_ _} hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩
      smul_mem' := fun c _ hf => ⟨measurable_const.smul hf.1,
        (EventuallyEq.rfl (f := fun _ : X => c)).smul hf.2⟩ }
  let T : S →ₗ[ℝ] (X → ℝ) := (LinearMap.fst ℝ _ _).comp S.subtype
  let V : S →ₗ[ℝ] (X → ℝ) := (LinearMap.snd ℝ _ _).comp S.subtype
  obtain ⟨g, hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  obtain ⟨P, hP⟩ := (V.comp g).exists_extend
  refine ⟨P, fun u hu => ?_⟩
  have hmem : u ∈ T.range :=
    ⟨⟨(u, hu.mk u), hu.measurable_mk, hu.ae_eq_mk.symm⟩, rfl⟩
  let y : T.range := ⟨u, hmem⟩
  have e : (g y).1.1 = u := congrArg Subtype.val (LinearMap.congr_fun hg y)
  have ev : P u = (g y).1.2 := LinearMap.congr_fun hP y
  rw [ev]
  exact ⟨(g y).property.1, (g y).property.2.trans (EventuallyEq.of_eq e)⟩

/-- The seminorm in (B.2) only depends on the restriction to U modulo null
sets, also for the essential supremum at the endpoint. -/
theorem fractionalSeminormOn_congr_restrict {d : ℕ} {U : Set (Vec d)} {u v : Vec d → ℝ}
    (h : u =ᵐ[volume.restrict U] v) (α : ℝ) (p : ℝ≥0∞) :
    fractionalSeminormOn α p U u = fractionalSeminormOn α p U v := by
  unfold fractionalSeminormOn
  split
  · apply essSup_congr_ae
    let μ := volume.restrict U
    have h₁ : ∀ᵐ x ∂μ.prod μ, u x.1 = v x.1 :=
      Measure.quasiMeasurePreserving_fst.ae_eq_comp h
    have h₂ : ∀ᵐ x ∂μ.prod μ, u x.2 = v x.2 :=
      Measure.quasiMeasurePreserving_snd.ae_eq_comp h
    filter_upwards [h₁, h₂] with x hx hy
    rw [hx, hy]
  · congr 2
    refine lintegral_congr_ae ?_
    filter_upwards [h] with x hx
    refine lintegral_congr_ae ?_
    filter_upwards [h] with y hy
    rw [hx, hy]

end QSH
