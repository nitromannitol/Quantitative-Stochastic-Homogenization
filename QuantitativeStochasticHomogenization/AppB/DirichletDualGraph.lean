import QuantitativeStochasticHomogenization.AppB.DirichletDualStatement
import QuantitativeStochasticHomogenization.AppB.TheoremB8
import PDEFoundation.Sobolev.W1p.ZeroBoundaryPoincare
import PDEFoundation.Sobolev.W1p.RepresentativeGraph

/-!
# Representatives of the zero-boundary Sobolev graph

Pass between the representative definition of W¹,p₀ and the complete
zero-boundary graph at any finite exponent greater than one.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section
namespace QSH.Dirichlet

variable {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Turn the given zero-boundary representative into its graph class. -/
def zeroGraph (hU : IsOpen U) {u : Vec d → ℝ} {g : Vec d → Vec d}
    (h : IsW01p U p u g) : PDE.W10pGraph (p := p) hU :=
  ⟨h.1.toW1pFunction.toW1pGraph,
    h.1.toW1pFunction.mem_w10pGraph_of_hasSupportedSmoothApproximation hU
      h.hasSupportedSmoothApproximation⟩

/-- The graph's actual value representative. -/
def graphValue {hU : IsOpen U} (z : PDE.W10pGraph (p := p) hU) : Vec d → ℝ :=
  ⇑z.1.1.1

/-- The graph's actual weak-gradient representative in native coordinates. -/
def graphGradient {hU : IsOpen U} (z : PDE.W10pGraph (p := p) hU) : Vec d → Vec d :=
  fun x => (z.1.1.2 x).toVec

theorem zeroGraph_value_ae {hU : IsOpen U} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (h : IsW01p U p u g) : graphValue (zeroGraph hU h) =ᵐ[volume.restrict U] u :=
  h.1.toW1pFunction.coeFn_toW1pGraph_fst

theorem zeroGraph_gradient_ae {hU : IsOpen U} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (h : IsW01p U p u g) : graphGradient (zeroGraph hU h) =ᵐ[volume.restrict U] g := by
  filter_upwards [h.1.toW1pFunction.coeFn_toW1pGraph_snd] with x hx
  change ((h.1.toW1pFunction.toW1pGraph.1.2) x).toVec = g x
  rw [hx]
  rfl

/-- Recover an actual Sobolev representative and its original weak equation
from a complete graph point. On bounded U the local integrability conditions
are immediate from finite measure. -/
theorem graph_isW1p {hU : IsOpen U} (hb : Bornology.IsBounded U)
    (z : PDE.W10pGraph (p := p) hU) : IsW1p U p (graphValue z) (graphGradient z) := by
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hu : MemLp (graphValue z) p (volume.restrict U) := Lp.memLp _
  have hgCoord : ∀ i, MemLp (fun x => graphGradient z x i) p (volume.restrict U) := by
    apply PDE.gradMemLpOn_iff_memLp_toHilbertVecField.mpr
    have h : PDE.toHilbertVecField (graphGradient z) = ⇑z.1.1.2 := by
      funext x
      simp only [PDE.toHilbertVecField, graphGradient, PDE.Vec.toHilbertVec_toVec]
    rw [h]
    exact Lp.memLp _
  refine ⟨hu, memLp_pi_iff.2 hgCoord, fun i => ?_⟩
  have hp : 1 ≤ p := Fact.out
  refine ⟨IntegrableOn.locallyIntegrableOn (hu.integrable hp),
    IntegrableOn.locallyIntegrableOn ((hgCoord i).integrable hp), fun φ hφ => ?_⟩
  let ψ : PDE.WeakTestFunction U := ⟨φ, hφ.1, hφ.2.1, hφ.2.2⟩
  exact eq_neg_iff_add_eq_zero.mpr
    ((PDE.mem_weakGradientGraph_iff_integral z.1.1).mp z.1.2 i ψ)

/-- The quotient-coordinate representatives of a graph point map back to it. -/
theorem graphRep_eq {hU : IsOpen U} (hb : Bornology.IsBounded U)
    (z : PDE.W10pGraph (p := p) hU) :
    (graph_isW1p hb z).toW1pFunction.toW1pGraph = z.1 := by
  apply Subtype.ext
  apply Prod.ext
  · exact Lp.toLp_coeFn z.1.1.1 (Lp.memLp z.1.1.1)
  · exact Lp.toLp_coeFn z.1.1.2 (Lp.memLp z.1.1.2)

/-- Smooth density in the closed graph implies the precise supported
approximation required in the representative definition of W¹,p₀. -/
theorem graph_isW01p {hU : IsOpen U} (hb : Bornology.IsBounded U)
    (z : PDE.W10pGraph (p := p) hU) : IsW01p U p (graphValue z) (graphGradient z) := by
  let w := (graph_isW1p hb z).toW1pFunction
  obtain ⟨φ, hφ⟩ := PDE.W10pGraph.exists_tendsto_smooth hU z
  let wSeq : ℕ → PDE.W1pFunction U p := fun n =>
    PDE.W1pFunction.ofContDiff hU ((φ n).contDiff.of_le (by simp)) (φ n).hasCompactSupport p
  have hseq_eq (n : ℕ) : (wSeq n).toW1pGraph =
      PDE.smoothCompactlySupportedW1pGraph (p := p) hU (φ n) := rfl
  have hseq : Tendsto (fun n => (wSeq n).toW1pGraph) atTop (𝓝 w.toW1pGraph) := by
    simpa only [hseq_eq, w, graphRep_eq hb z] using hφ
  have hpair : Tendsto (fun n => (wSeq n).toW1pGraph.1) atTop (𝓝 w.toW1pGraph.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hseq
  have hvalueLp : Tendsto (fun n => (wSeq n).memLp.toScalarLp) atTop (𝓝 w.memLp.toScalarLp) :=
    (continuous_fst.tendsto _).comp hpair
  have hvalue : Tendsto (fun n => eLpNorm (fun x => (φ n).toFun x - graphValue z x)
      p (volume.restrict U)) atTop (𝓝 0) := by
    simpa only [wSeq, PDE.W1pFunction.ofContDiff, w, IsW1p.toW1pFunction, Pi.sub_apply]
      using! (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
        (fun n => (wSeq n).toFun) (fun n => (wSeq n).memLp)
        w.toFun w.memLp).mp hvalueLp
  have hgradPair : Tendsto (fun n => (wSeq n).toW1pGraph.1.2) atTop (𝓝 w.toW1pGraph.1.2) :=
    (continuous_snd.tendsto _).comp hpair
  have hcoord (v : PDE.W1pFunction U p) (i : Fin d) :
      PDE.hilbertVectorLpCoord U p i v.toW1pGraph.1.2 = (v.gradMemLp i).toScalarLp := by
    apply Lp.ext
    filter_upwards [PDE.coeFn_hilbertVectorLpCoord U p i v.toW1pGraph.1.2,
      v.coeFn_toW1pGraph_snd, (v.gradMemLp i).coeFn_toScalarLp] with x h1 h2 h3
    rw [h1, h2, h3]
    rfl
  have hgrad (i : Fin d) : Tendsto (fun n => eLpNorm
      (fun x => gradient (φ n).toFun x i - graphGradient z x i)
      p (volume.restrict U)) atTop (𝓝 0) := by
    have hLp : Tendsto (fun n => ((wSeq n).gradMemLp i).toScalarLp) atTop
        (𝓝 ((w.gradMemLp i).toScalarLp)) := by
      simpa only [Function.comp_def, hcoord] using
        ((PDE.hilbertVectorLpCoord U p i).continuous.tendsto _).comp hgradPair
    simpa only [wSeq, PDE.W1pFunction.ofContDiff, w, IsW1p.toW1pFunction,
      gradient, coordinateDerivative, Pi.sub_apply] using!
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
        (fun n => fun x => (wSeq n).grad x i) (fun n => (wSeq n).gradMemLp i)
        (fun x => w.grad x i) (w.gradMemLp i)).mp hLp
  refine ⟨graph_isW1p hb z, fun n => (φ n).toFun,
    fun n => ⟨(φ n).contDiff, (φ n).hasCompactSupport, (φ n).tsupport_subset⟩, ?_⟩
  simpa only [w1pNorm, Pi.sub_apply, Finset.sum_const_zero, add_zero] using
    hvalue.add (tendsto_finsetSum Finset.univ (fun i _ => hgrad i))

theorem zeroGraph_graphRep {hU : IsOpen U} (hb : Bornology.IsBounded U)
    (z : PDE.W10pGraph (p := p) hU) : zeroGraph hU (graph_isW01p hb z) = z := by
  apply Subtype.ext
  exact graphRep_eq hb z

/-- Equality of zero-boundary graph classes is equality of both native fields
almost everywhere. -/
theorem zeroGraph_eq_iff {hU : IsOpen U} {u v : Vec d → ℝ} {g G : Vec d → Vec d}
    (hu : IsW01p U p u g) (hv : IsW01p U p v G) :
    zeroGraph hU hu = zeroGraph hU hv ↔
      (u =ᵐ[volume.restrict U] v) ∧ (g =ᵐ[volume.restrict U] G) := by
  constructor
  · intro he
    exact ⟨(zeroGraph_value_ae hu).symm.trans (he ▸ zeroGraph_value_ae hv),
      (zeroGraph_gradient_ae hu).symm.trans (he ▸ zeroGraph_gradient_ae hv)⟩
  · rintro ⟨h1, h2⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · apply Lp.ext
      exact (zeroGraph_value_ae hu).trans (h1.trans (zeroGraph_value_ae hv).symm)
    · apply Lp.ext
      filter_upwards [hu.1.toW1pFunction.coeFn_toW1pGraph_snd,
        hv.1.toW1pFunction.coeFn_toW1pGraph_snd, h2] with x hxu hxv hx
      change hu.1.toW1pFunction.toW1pGraph.1.2 x = hv.1.toW1pFunction.toW1pGraph.1.2 x
      rw [hxu, hxv]
      exact congrArg PDE.Vec.toHilbertVec hx

end QSH.Dirichlet
