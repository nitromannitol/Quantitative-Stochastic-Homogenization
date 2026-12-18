import QuantitativeStochasticHomogenization.AppB.TraceBesovComparison
import PDEFoundation.PDE.DirichletGradientConvergence

/-!
# Trace lifting in the Dirichlet graph vocabulary

The boundary datum in Definition B.7 has a bounded lift to the canonical
W¹,p graph. Two graph elements have the same trace precisely when their
difference lies in the complete zero-boundary graph. This is the trace
interface for the nonhomogeneous Dirichlet problem in Theorem B.16.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace QSH
open PDE.TraceLane
variable {n : ℕ}

/-- Every graph element admits concrete weak-gradient representatives. -/
theorem exists_nativeW1pFunction_of_graph {U : Set (Vec (n+1))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (w : PDE.W1pGraph U p) :
    ∃ u : PDE.W1pFunction U p, u.toW1pGraph = w := by
  let f : Vec (n+1) → ℝ := w.1.1
  let G : Vec (n+1) → Vec (n+1) := fun x => (w.1.2 x).toVec
  have hf : PDE.MemLpOn U p f := Lp.memLp _
  have hG : PDE.GradMemLpOn U p G := by
    apply PDE.gradMemLpOn_iff_memLp_toHilbertVecField.mpr
    have he : PDE.toHilbertVecField G = (⇑w.1.2) := by
      funext x
      simp [PDE.toHilbertVecField,G]
    rw [he]
    exact Lp.memLp _
  have hEq : PDE.weakGradientLpPairOfRepresentatives hf hG = w.1 := by
    apply Prod.ext
    · exact Lp.ext (PDE.coeFn_weakGradientLpPairOfRepresentatives_fst hf hG)
    · apply Lp.ext
      filter_upwards [PDE.coeFn_weakGradientLpPairOfRepresentatives_snd hf hG] with x hx
      simpa [PDE.toHilbertVecField,G] using hx
  have hw : PDE.HasWeakGradientOn U f G :=
    PDE.hasWeakGradientOn_of_weakGradientLpPairOfRepresentatives_mem hf hG (hEq.symm ▸ w.2)
  exact ⟨⟨f,G,hf,hG,hw⟩,Subtype.ext hEq⟩

/-- Subtraction of native representatives agrees with subtraction in the
complete graph. -/
theorem nativeW1pFunction_toGraph_sub {U : Set (Vec (n+1))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (u v : PDE.W1pFunction U p) :
    (u-v).toW1pGraph = u.toW1pGraph-v.toW1pGraph := by
  apply Subtype.ext
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [(u-v).coeFn_toW1pGraph_fst, Lp.coeFn_sub u.toW1pGraph.1.1 v.toW1pGraph.1.1,
      u.coeFn_toW1pGraph_fst, v.coeFn_toW1pGraph_fst] with x huv hsub hu hv
    change (u-v).toW1pGraph.1.1 x = (u.toW1pGraph.1.1-v.toW1pGraph.1.1) x
    rw [huv,hsub]
    simp only [Pi.sub_apply,hu,hv]
    rfl
  · apply Lp.ext
    filter_upwards [(u-v).coeFn_toW1pGraph_snd,Lp.coeFn_sub u.toW1pGraph.1.2 v.toW1pGraph.1.2,
      u.coeFn_toW1pGraph_snd,v.coeFn_toW1pGraph_snd] with x huv hsub hu hv
    change (u-v).toW1pGraph.1.2 x = (u.toW1pGraph.1.2-v.toW1pGraph.1.2) x
    rw [huv,hsub]
    simp only [Pi.sub_apply,hu,hv]
    rfl

/-- Equality in the native W¹,p graph gives almost-everywhere equality of
both stored concrete representatives. -/
theorem nativeW1pFunction_congr_of_graph_eq {U : Set (Vec (n+1))} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {u v : PDE.W1pFunction U p} (he : u.toW1pGraph = v.toW1pGraph) :
    u.toFun =ᵐ[volume.restrict U] v.toFun ∧ u.grad =ᵐ[volume.restrict U] v.grad := by
  refine ⟨?_,?_⟩
  · exact u.coeFn_toW1pGraph_fst.symm.trans (he.symm ▸ v.coeFn_toW1pGraph_fst)
  · have h := u.coeFn_toW1pGraph_snd.symm.trans (he.symm ▸ v.coeFn_toW1pGraph_snd)
    filter_upwards [h] with x hx
    exact congrArg PDE.HilbertVec.toVec hx

/-- The inherited maximum graph norm is bounded by the native additive
Sobolev norm. -/
theorem nativeW1pFunction_enorm_toGraph_le {U : Set (Vec (n+1))} {p : ℝ} (_hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (u : PDE.W1pFunction U (ENNReal.ofReal p)) :
    ENNReal.ofReal ‖u.toW1pGraph‖ ≤ PDE.w1pNorm U p u := by
  rw [PDE.W1pGraph.norm_eq_max]
  change ENNReal.ofReal (max ‖u.memLp.toScalarLp‖ ‖u.gradMemLp.toHilbertVectorLp‖) ≤ _
  have hV : ‖u.memLp.toScalarLp‖ = (eLpNorm u.toFun (ENNReal.ofReal p) (volume.restrict U)).toReal := by
    unfold PDE.MemLpOn.toScalarLp
    rw [Lp.norm_toLp]
  rw [hV,PDE.GradMemLpOn.norm_toHilbertVectorLp_eq_eLpNorm,ENNReal.ofReal_max]
  have hG : eLpNorm (fun x => PDE.vecEuclideanNorm (u.grad x)) (ENNReal.ofReal p)
      (volume.restrict U) ≠ ⊤ := lt_top_iff_ne_top.1
        (lt_of_le_of_lt le_add_self (w1pNorm_lt_top u))
  rw [ENNReal.ofReal_toReal u.memLp.eLpNorm_ne_top,ENNReal.ofReal_toReal hG]
  exact max_le le_self_add le_add_self

/-- Trace of a quotient-level Sobolev graph element, defined using a
concrete representative. -/
def IsTraceGraphOf (U : Set (Vec (n+1))) (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : PDE.W1pGraph U (ENNReal.ofReal p)) (g : Vec (n+1) → ℝ) : Prop :=
  ∃ v : PDE.W1pFunction U (ENNReal.ofReal p), v.toW1pGraph = u ∧ PDE.IsTraceOf U p v g

theorem isTraceGraphOf_toGraph_iff {U : Set (Vec (n+1))} {p : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (u : PDE.W1pFunction U (ENNReal.ofReal p))
    (g : Vec (n+1) → ℝ) :
    IsTraceGraphOf U p u.toW1pGraph g ↔ PDE.IsTraceOf U p u g := by
  constructor
  · rintro ⟨v,he,hv⟩
    obtain ⟨hf,hG⟩ := nativeW1pFunction_congr_of_graph_eq he
    exact isTraceOf_congr_interior hv hf hG
  · intro h
    exact ⟨u,rfl,h⟩

/-- A fixed boundary lift describes exactly the affine Dirichlet class
in the canonical Sobolev graph. -/
theorem isTraceGraphOf_iff_sub_mem_w10pGraph {U : Set (Vec (n+1))}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] {u v : PDE.W1pGraph U (ENNReal.ofReal p)}
    {g : Vec (n+1) → ℝ} (hv : IsTraceGraphOf U p v g) :
    IsTraceGraphOf U p u g ↔ u-v ∈ (PDE.w10pGraphClosedSubmodule (p := ENNReal.ofReal p) hU.1).toSubmodule := by
  obtain ⟨v',rfl,hv⟩ := hv
  obtain ⟨u',rfl⟩ := exists_nativeW1pFunction_of_graph u
  rw [isTraceGraphOf_toGraph_iff, ← nativeW1pFunction_toGraph_sub,
    mem_w10pGraph_iff_isTraceOf_zero hU hUb hp]
  constructor
  · intro hu
    have h := IsTraceOf.add hU.1 hp hu (IsTraceOf.smul hU.1 hv (-1))
    simpa [sub_eq_add_neg] using h
  · intro h
    have h' := IsTraceOf.add hU.1 hp h hv
    simpa using h'

/-- Bounded graph lift of every boundary datum in Definition B.7, with the
exact affine zero-boundary characterization needed in Theorem B.16. -/
theorem exists_trace_dirichletGraphLift {U : Set (Vec (n+1))}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) {p : ℝ} (hp : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ C : ℝ≥0, ∀ g : Vec (n+1) → ℝ,
      QSH.IsBesov (1-1/p) (ENNReal.ofReal p) (frontier U) g →
      ∃ G : PDE.W1pGraph U (ENNReal.ofReal p),
        IsTraceGraphOf U p G g ∧
        ‖G‖ ≤ C * (QSH.besovNorm (1-1/p) (ENNReal.ofReal p) (frontier U) g).toReal ∧
        ∀ u : PDE.W1pGraph U (ENNReal.ofReal p),
          IsTraceGraphOf U p u g ↔ u-G ∈ (PDE.w10pGraphClosedSubmodule (p := ENNReal.ofReal p) hU.1).toSubmodule := by
  obtain ⟨C,hC⟩ := exists_nativeBesovNorm_le_qsh U hp
  obtain ⟨D,E,_,_,hE⟩ := trace_right_inverse_of_isLipschitzDomain hU hUb hp
  refine ⟨D*C,fun g hg => ?_⟩
  obtain ⟨hg',hb⟩ := hC g hg
  obtain ⟨htr,hW⟩ := hE g hg'
  have htrG : IsTraceGraphOf U p (E g).toW1pGraph g := ⟨E g,rfl,htr⟩
  refine ⟨(E g).toW1pGraph,htrG,?_,fun u => isTraceGraphOf_iff_sub_mem_w10pGraph hU hUb hp htrG⟩
  have hfin : QSH.besovNorm (1-1/p) (ENNReal.ofReal p) (frontier U) g ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨hg.1.eLpNorm_ne_top,hg.2.ne⟩
  have h := (nativeW1pFunction_enorm_toGraph_le hp (E g)).trans
    (hW.trans (mul_le_mul_right hb _))
  have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin)) h
  simpa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (norm_nonneg _),mul_assoc] using hR

end QSH
