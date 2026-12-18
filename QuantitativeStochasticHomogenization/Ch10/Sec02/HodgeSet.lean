import QuantitativeStochasticHomogenization.Ch10.Sec02.Quantities
import Homogenization.Sobolev.Foundations.Hodge

/-!
# The set-level setting of Section 10.2

Armstrong–Kuusi–Mourrat, Chapter 10, Section 10.2, on a bounded open set `U`. The proofs of
Lemmas 10.7, 10.9 and 10.10 use the domain `U` only through:

* the closedness of `∇H¹(U)` in `L²(U)`, in the form `L²_sol,0(U)^⊥ ⊆ L²_pot(U)` ((0.33)-(0.36),
  pp. xxxiv–xxxv; used on p. 405 and for the maximizer `S*` of (10.24), p. 401);
* the closedness of `∇H¹₀(U)` in `L²(U)`, which holds on every bounded set
  (`isClosed_hilbertPotentialZeroTrace_of_isBounded`);
* `0 < |U| < ∞`.

`IsL2HodgeSet U` packages "bounded, open, nonempty, `L²_sol,0(U)^⊥ ⊆ L²_pot(U)`". Every bounded open
convex domain of the coarse-graining library is such a set (`isL2HodgeSet_of_domain`, from the
library's Hodge criterion on convex domains).

`GeneralCoefficientField.exists_cgEllipticRepresentativeOn` gives a measurable representative of a
field of `Ω` (10.2), elliptic at every point in the form of the coarse-graining library; it replaces
the library's representative `pointwiseCoeffOn`, which is typed on a convex domain.
-/

open MeasureTheory

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Bounded open sets -/

theorem isFiniteMeasure_volumeMeasureOn_of_isBounded {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) :
    IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U) :=
  isFiniteMeasure_restrict.2 hUb.measure_lt_top.ne

theorem isSobolevRegularDomain_of_isBounded {U : Set (Vec d)} (hUm : MeasurableSet U)
    (hUb : Bornology.IsBounded U) : _root_.Homogenization.IsSobolevRegularDomain U :=
  ⟨hUm, _root_.Homogenization.Bornology.IsBounded.isBoundedDomain hUb⟩

theorem toReal_volume_pos_of_isOpen {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty) : 0 < (volume U).toReal :=
  ENNReal.toReal_pos (hUo.measure_pos volume hne).ne' hUb.measure_lt_top.ne

/-! ## The setting -/

/-- A bounded open nonempty set on which `L²_sol,0(U)^⊥ ⊆ L²_pot(U)` (the closedness of
`∇H¹(U)` in `L²(U)`, asserted for every `U` in (0.33)-(0.36), pp. xxxiv–xxxv): a field of `L²(U)`
orthogonal to every field of `L²_sol,0(U)` is the gradient of an `H¹(U)` function. -/
structure IsL2HodgeSet (U : Set (Vec d)) : Prop where
  isOpen : IsOpen U
  isBounded : Bornology.IsBounded U
  nonempty : U.Nonempty
  isL2PotOn_of_orthogonal : ∀ f : Vec d → Vec d, MemLp f 2 (volume.restrict U) →
    (∀ g : Vec d → Vec d, IsL2Sol0On U g → ∫ x in U, dot (g x) (f x) = 0) → IsL2PotOn U f

namespace IsL2HodgeSet

variable {U : Set (Vec d)} (hU : IsL2HodgeSet U)
include hU

theorem measurableSet : MeasurableSet U :=
  hU.isOpen.measurableSet

theorem isFiniteMeasure : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn U) :=
  isFiniteMeasure_volumeMeasureOn_of_isBounded hU.isBounded

theorem isSobolevRegularDomain : _root_.Homogenization.IsSobolevRegularDomain U :=
  isSobolevRegularDomain_of_isBounded hU.measurableSet hU.isBounded

theorem toReal_volume_pos : 0 < (volume U).toReal :=
  toReal_volume_pos_of_isOpen hU.isOpen hU.isBounded hU.nonempty

end IsL2HodgeSet

/-- A domain of the coarse-graining library is an `IsL2HodgeSet` (the library's Hodge criterion
on bounded open convex domains, `hodgeConverseCriterion_of_isOpenBoundedConvexDomain`). -/
theorem isL2HodgeSet_of_domain (D : _root_.Homogenization.Book.Ch02.Domain d) :
    IsL2HodgeSet (D : Set (Vec d)) := by
  have hU : _root_.Homogenization.IsOpenBoundedConvexDomain (D : Set (Vec d)) := D.isDomain
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn (D : Set (Vec d))) :=
    hU.isFiniteMeasure_restrict_volume
  refine ⟨hU.isOpen, hU.isBoundedDomain.isBounded, D.nonempty, fun f hf horth => ?_⟩
  exact _root_.Homogenization.Internal.Ch02.BookCh02.potentialFieldOn_of_isPotentialOn
    (_root_.Homogenization.hodgeConverseCriterion_of_isOpenBoundedConvexDomain hU hf
      fun {g} hg hg0 => horth g ⟨hg, hg0⟩)

/-! ## A measurable elliptic representative of a field of `Ω` -/

namespace GeneralCoefficientField

variable (a : GeneralCoefficientField d Λ)

/-- A measurable representative of a field of `Ω` (10.2), pointwise elliptic on `U` in the form
of the coarse-graining library (constants `1`, `max(Λ², 1)`), equal to `a` a.e. on `U`: the entries
of `a` are replaced by measurable modifications, and by those of the identity on a measurable
null set containing the points where a modification differs from `a`. -/
theorem exists_cgEllipticRepresentativeOn {U : Set (Vec d)} (hU : MeasurableSet U) :
    ∃ b : _root_.Homogenization.CoeffField d,
      _root_.Homogenization.IsEllipticFieldOn 1 (max (Λ ^ 2) 1) U b ∧
        ∀ᵐ x ∂(volume.restrict U), b x = a.field x := by
  classical
  let f : Fin d → Fin d → Vec d → ℝ := fun i j => (a.aestronglyMeasurable i j).mk _
  have hf : ∀ i j, Measurable (f i j) := fun i j =>
    (a.aestronglyMeasurable i j).stronglyMeasurable_mk.measurable
  have hae : ∀ᵐ x ∂volume, ∀ i j, a.field x i j = f i j x := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    exact (a.aestronglyMeasurable i j).ae_eq_mk
  let N : Set (Vec d) := toMeasurable volume {x | ¬ ∀ i j, a.field x i j = f i j x}
  have hN : volume N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 hae
  let b : _root_.Homogenization.CoeffField d := fun x =>
    if x ∈ N then (1 : ℝ) • (1 : Mat d) else Matrix.of fun i j => f i j x
  have hgood : ∀ x, x ∉ N → b x = a.field x := by
    intro x hx
    have hx' : ∀ i j, a.field x i j = f i j x := by
      by_contra h
      exact hx (subset_toMeasurable _ _ h)
    simp only [b, hx, ↓reduceIte]
    ext i j
    exact (hx' i j).symm
  have hb : ∀ i j, Measurable fun x => b x i j := by
    intro i j
    have e : (fun x => b x i j) =
        fun x => if x ∈ N then ((1 : ℝ) • (1 : Mat d)) i j else f i j x := by
      funext x
      by_cases hx : x ∈ N <;> simp [b, hx]
    rw [e]
    exact Measurable.ite (measurableSet_toMeasurable _ _) measurable_const (hf i j)
  refine ⟨b, ⟨?_, fun x _ => ?_⟩, ?_⟩
  · exact measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j =>
      Measurable.ite hU (hb i j) measurable_const
  · by_cases hx : x ∈ N
    · have e : b x = (1 : ℝ) • (1 : Mat d) := by simp [b, hx]
      rw [e]
      exact _root_.Homogenization.Internal.Ch02.BookCh02.isEllipticMatrix_smul_one one_pos
        (le_max_right _ _)
    · rw [hgood x hx]
      exact a.isEllipticMatrix x
  · refine ae_restrict_of_ae (ae_iff.2 (measure_mono_null (fun x hx => ?_) hN))
    by_contra hxN
    exact hx (hgood x hxN)

end GeneralCoefficientField

end QSH
