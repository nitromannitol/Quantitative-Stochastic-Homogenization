import QuantitativeStochasticHomogenization.Ch07.Sec02.UtildeDomain
import QuantitativeStochasticHomogenization.Ch07.Sec02.Statements
import QuantitativeStochasticHomogenization.AppB.LipschitzDirichlet
import QuantitativeStochasticHomogenization.Ch03.Sec05.HalfBallIteration
import QuantitativeStochasticHomogenization.Front.BallBasics

/-!
# Boundary estimates on a disconnected auxiliary set in Theorem 7.7

The finitely many components of the open set in Lemma 7.15 have disjoint
closures. Consequently there is a uniform radius on which every boundary
ball sees only one component. For a large ball containing the whole closure,
zero Dirichlet data imply vanishing on each component.
-/

open MeasureTheory Set
open scoped NNReal

namespace QSH.BoundaryComponents

open UtildeDomain

variable {d : ℕ} {γ : ℝ≥0} {V W O : Set (Vec d)}

theorem chart_form (hV : IsCkAlphaOpenSet 1 γ V) : IsC1GammaOpenSet γ V := by
  refine ⟨hV.1, fun z hz => ?_⟩
  obtain ⟨N, ho, hn, h⟩ := hV.2 z hz
  exact ⟨N, hn, ho, h⟩

theorem component_subset (hw : W ∈ components V) : W ⊆ V := by
  obtain ⟨y, _, rfl⟩ := hw
  exact connectedComponentIn_subset V y

theorem covered (V : Set (Vec d)) : V = ⋃ W ∈ components V, W := by
  ext x
  constructor
  · intro hx
    exact mem_iUnion₂.mpr ⟨connectedComponentIn V x, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩
  · intro hx
    obtain ⟨W, hw, hx⟩ := mem_iUnion₂.mp hx
    exact component_subset hw hx

/-- Discard the closures of all components except W. -/
def patch (V W : Set (Vec d)) : Set (Vec d) :=
  (⋃ A ∈ components V \ {W}, closure A)ᶜ

theorem patch_open (hf : (components V).Finite) (W : Set (Vec d)) :
    IsOpen (patch V W) :=
  (hf.sdiff.isClosed_biUnion (fun _ _ => isClosed_closure)).isOpen_compl

theorem closure_subset_patch (hV : IsC1GammaOpenSet γ V) (hw : W ∈ components V) :
    closure W ⊆ patch V W := by
  rintro x hx h
  obtain ⟨A, hA, ha⟩ := mem_iUnion₂.mp h
  obtain ⟨y, _, rfl⟩ := hw
  obtain ⟨⟨z, _, rfl⟩, hne⟩ := hA
  exact hne (Set.mem_singleton_iff.mpr (eq_of_mem_closure_inter hV x ha hx))

theorem agrees_on_patch (hw : W ∈ components V) {x : Vec d} (hx : x ∈ patch V W) :
    x ∈ V ↔ x ∈ W := by
  refine ⟨fun hxV => ?_, fun hxW => component_subset hw hxW⟩
  by_cases h : connectedComponentIn V x = W
  · exact h ▸ mem_connectedComponentIn hxV
  exact (hx (mem_iUnion₂.mpr ⟨connectedComponentIn V x,
    ⟨⟨x, hxV, rfl⟩, fun he => h (mem_singleton_iff.mp he)⟩,
    subset_closure (mem_connectedComponentIn hxV)⟩)).elim

theorem closure_covered (hf : (components V).Finite) :
    closure V ⊆ ⋃ W ∈ components V, closure W := by
  refine closure_minimal ?_ (hf.isClosed_biUnion fun _ _ => isClosed_closure)
  intro x hx
  exact mem_iUnion₂.mpr ⟨connectedComponentIn V x, ⟨x, hx, rfl⟩,
    subset_closure (mem_connectedComponentIn hx)⟩

theorem patch_at_frontier (hf : (components V).Finite)
    (hw : W ∈ components V) {x : Vec d} (hx : x ∈ frontier V) (hp : x ∈ patch V W) :
    x ∈ frontier W := by
  refine ⟨?_, fun h => hx.2 (interior_mono (component_subset hw) h)⟩
  obtain ⟨A, ha, hxA⟩ := mem_iUnion₂.mp (closure_covered hf hx.1)
  by_cases h : A = W
  · exact h ▸ hxA
  exact (hp (mem_iUnion₂.mpr ⟨A, ⟨ha, fun e => h (mem_singleton_iff.mp e)⟩, hxA⟩)).elim

theorem exists_metric_patch (hV : IsC1GammaOpenSet γ V) (hb : Bornology.IsBounded V)
    (hf : (components V).Finite) :
    ∃ t > 0, ∀ x ∈ closure V, ∃ W : components V, Metric.ball x t ⊆ patch V W.val := by
  let c := fun W : components V => patch V W.val
  have hcov : closure V ⊆ ⋃ i, c i := by
    intro x hx
    obtain ⟨W, hw, hxw⟩ := mem_iUnion₂.mp (closure_covered hf hx)
    exact mem_iUnion.mpr ⟨⟨W, hw⟩, closure_subset_patch hV hw hxw⟩
  exact lebesgue_number_lemma_of_metric (c := c) hb.isCompact_closure
    (fun i => patch_open hf i.val) hcov

theorem uniform_patch (hV : IsC1GammaOpenSet γ V) (hb : Bornology.IsBounded V)
    (hf : (components V).Finite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ frontier V,
      ∃ W ∈ components V, z ∈ frontier W ∧ ball z δ ⊆ patch V W := by
  obtain ⟨t, ht, h⟩ := exists_metric_patch hV hb hf
  refine ⟨t / 2, half_pos ht, fun z hz => ?_⟩
  obtain ⟨W, hw⟩ := h z (frontier_subset_closure hz)
  refine ⟨W.val, W.property, patch_at_frontier hf W.property hz (hw (Metric.mem_ball_self ht)), ?_⟩
  exact (QSH.ball_subset_closedBall z (t / 2)).trans
    ((Metric.closedBall_subset_ball (half_lt_self ht)).trans hw)

theorem restrict_trace (hw : W ∈ components V) {B : Set (Vec d)}
    (ho : IsOpen O) (hoB : O ⊆ B) (hp : O ⊆ patch V W)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hv : VanishesOnFrontierWithin B V u g) :
    VanishesOnFrontierWithin O W u g := by
  have ha : ∀ᵐ x ∂volume.restrict O, x ∈ V ↔ x ∈ W :=
    (ae_restrict_mem ho.measurableSet).mono fun _ hx => agrees_on_patch hw (hp hx)
  have eq {E : Type} [Zero E] (f : Vec d → E) :
      V.indicator f =ᵐ[volume.restrict O] W.indicator f := by
    filter_upwards [ha] with x hx
    by_cases h : x ∈ V
    · rw [indicator_of_mem h, indicator_of_mem (hx.mp h)]
    rw [indicator_of_notMem h, indicator_of_notMem (mt hx.mpr h)]
  exact HasWeakGradient.congr_grad_ae (g' := W.indicator g)
    (HasWeakGradient.congr_fun_ae (v := W.indicator u) (HasWeakGradient.mono hoB hv)
      (eq u)) (eq g)

/-- The all-large-radii case uses uniqueness on each component separately. -/
theorem zero_on_large_ball [NeZero d] (hV : IsC1GammaOpenSet γ V) (hb : Bornology.IsBounded V)
    (hf : (components V).Finite) (ho : IsOpen O) (hc : closure V ⊆ O)
    {Λ : ℝ} {a : Vec d → Mat d} (ha : IsSymmetricEllipticField Λ a)
    {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hu : H1 (O ∩ V) u g) (hv : VanishesOnFrontierWithin O V u g)
    (hdiv : HasWeakDivergence (O ∩ V) (fun x => (a x).mulVec (g x)) (fun _ => 0)) :
    u =ᵐ[volume.restrict V] 0 := by
  change ∀ᵐ x ∂volume.restrict V, u x = 0
  rw [covered V]
  apply (ae_restrict_biUnion_iff (fun W => W) hf.countable _).mpr
  intro W hw
  obtain ⟨y, hy, rfl⟩ := hw
  let A := connectedComponentIn V y
  have hm : A ∈ components V := ⟨y, hy, rfl⟩
  have hsub := component_subset hm
  have hAo := ho.inter (patch_open hf A)
  have hcl : closure A ⊆ O ∩ patch V A :=
    subset_inter ((closure_mono hsub).trans hc) (closure_subset_patch hV hm)
  have hs : (O ∩ patch V A) ∩ A ⊆ O ∩ V := fun _ hx => ⟨hx.1.1, hsub hx.2⟩
  exact (LipschitzDirichlet.ae_eq_zero_of_vanishesOnFrontierWithin
    (isLipschitzDomain_of_isCkAlphaDomain_one (isCkAlphaDomain_component hV hy))
    (hb.subset hsub) hAo hcl ha (hu.mono hs)
    (restrict_trace hm hAo inter_subset_left inter_subset_right hv) (hdiv.mono' hs)).1

end QSH.BoundaryComponents
