import QuantitativeStochasticHomogenization.AppB.DirichletDualGraph
import PDEFoundation.Analysis.HilbertLpPairingNorm
import PDEFoundation.Measure.HilbertVectorLpDuality
import PDEFoundation.Sobolev.H1.GraphPairing

/-!
# Sobolev test pairings at conjugate exponents

Use the existing Hilbert-vector Lp pairing, with the public native vector
fields recovered by the exact Euclidean conversion. Smooth density extends
the weak equation to every zero-boundary test in the conjugate graph.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology RealInnerProductSpace

noncomputable section
namespace QSH.Dirichlet

variable {d : ℕ} {U : Set (Vec d)} {p q : ℝ≥0∞}
variable [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The Euclidean quotient space of a native vector field. -/
def fieldLp {F : Vec d → Vec d} (hF : MemLp F p (volume.restrict U)) :
    PDE.HilbertVectorLp U p :=
  (PDE.gradMemLpOn_iff_memLp_toHilbertVecField.mp (fun i => hF.eval i)).toLp
    (PDE.toHilbertVecField F)

omit [Fact (1 ≤ p)] in
theorem fieldLp_ae {F : Vec d → Vec d} (hF : MemLp F p (volume.restrict U)) :
    ⇑(fieldLp hF) =ᵐ[volume.restrict U] PDE.toHilbertVecField F :=
  MemLp.coeFn_toLp _

omit [Fact (1 ≤ p)] in
/-- The exact Euclidean norm of the vector class. -/
theorem fieldLp_norm {F : Vec d → Vec d} (hF : MemLp F p (volume.restrict U)) :
    ‖fieldLp hF‖ = (eLpNorm (fun x => euclideanNorm (F x)) p (volume.restrict U)).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (fieldLp_ae hF),
    PDE.eLpNorm_toHilbertVecField_eq _ _ _ hF.aestronglyMeasurable]
  rfl

omit [Fact (1 ≤ p)] in
theorem fieldLp_memLp_norm {F : Vec d → Vec d} (hF : MemLp F p (volume.restrict U)) :
    MemLp (fun x => euclideanNorm (F x)) p (volume.restrict U) :=
  PDE.GradMemLpOn.memLp_vecEuclideanNorm (fun i => hF.eval i)

/-- Return the native coordinate representative of a Euclidean vector class. -/
def fieldRep (f : PDE.HilbertVectorLp U p) : Vec d → Vec d := fun x => (f x).toVec

omit [Fact (1 ≤ p)] in
theorem fieldRep_memLp (f : PDE.HilbertVectorLp U p) :
    MemLp (fieldRep f) p (volume.restrict U) := by
  apply memLp_pi_iff.2
  apply PDE.gradMemLpOn_iff_memLp_toHilbertVecField.mpr
  have h : PDE.toHilbertVecField (fieldRep f) = ⇑f := by
    funext x
    exact PDE.Vec.toHilbertVec_toVec (f x)
  rw [h]
  exact Lp.memLp f

omit [Fact (1 ≤ p)] in
theorem fieldLp_fieldRep (f : PDE.HilbertVectorLp U p) :
    fieldLp (fieldRep_memLp f) = f := by
  apply Lp.ext
  filter_upwards [fieldLp_ae (fieldRep_memLp f)] with x hx
  exact hx.trans (PDE.Vec.toHilbertVec_toVec (f x))

theorem fieldLp_graphGradient {hU : IsOpen U} (hb : Bornology.IsBounded U)
    (z : PDE.W10pGraph (p := p) hU) :
    fieldLp (graph_isW1p hb z).2.1 = PDE.w10pGradientCLM p hU z :=
  fieldLp_fieldRep (PDE.w10pGradientCLM p hU z)

/-- The two-argument continuous integral pairing on Euclidean vector fields. -/
def pairing [ENNReal.HolderConjugate p q] :
    PDE.HilbertVectorLp U p →L[ℝ] PDE.HilbertVectorLp U q →L[ℝ] ℝ :=
  (innerSL ℝ).lpPairing (volume.restrict U) p q

theorem pairing_comm [ENNReal.HolderConjugate p q] [ENNReal.HolderConjugate q p]
    (f : PDE.HilbertVectorLp U p) (g : PDE.HilbertVectorLp U q) :
    pairing f g = pairing g f := by
  unfold pairing
  rw [ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards with x
  exact real_inner_comm (g x) (f x)

/-- The pairing with a graph test is precisely the integral of the native
dot product with the gradient of that test. -/
theorem pairing_test [ENNReal.HolderConjugate p q] (hU : IsOpen U)
    {F : Vec d → Vec d} (hF : MemLp F p (volume.restrict U)) (φ : PDE.WeakTestFunction U) :
    pairing (fieldLp hF) (PDE.w10pGradientCLM q hU
      (PDE.smoothCompactlySupportedW1pGraphToW10pGraph (p := q) hU φ)) =
      ∫ x in U, dot (F x) (gradient φ.toFun x) := by
  let w := PDE.W1pFunction.ofContDiff hU (φ.contDiff.of_le (by simp)) φ.hasCompactSupport q
  have hw : ⇑(PDE.w10pGradientCLM q hU
      (PDE.smoothCompactlySupportedW1pGraphToW10pGraph (p := q) hU φ)) =ᵐ[volume.restrict U]
        PDE.toHilbertVecField (gradient φ.toFun) := w.coeFn_toW1pGraph_snd
  unfold pairing
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [fieldLp_ae hF, hw] with x hfx hwx
  rw [hfx, hwx]
  exact PDE.inner_toHilbertVec_eq_vecDot (F x) (gradient φ.toFun x)

/-- A graph solution with data in Lp, tested against smooth compactly
supported functions in the conjugate graph. -/
def GraphSolution [ENNReal.HolderConjugate p q] (hU : IsOpen U)
    (f : PDE.HilbertVectorLp U p) (z : PDE.W10pGraph (p := p) hU) : Prop :=
  ∀ φ : PDE.WeakTestFunction U,
    pairing (PDE.w10pGradientCLM p hU z) (PDE.w10pGradientCLM q hU
      (PDE.smoothCompactlySupportedW1pGraphToW10pGraph (p := q) hU φ)) =
      pairing f (PDE.w10pGradientCLM q hU
        (PDE.smoothCompactlySupportedW1pGraphToW10pGraph (p := q) hU φ))

/-- Supported test functions are dense in the zero-boundary graph, so the
same equation holds on all its elements. -/
theorem GraphSolution.all_tests [ENNReal.HolderConjugate p q] {hU : IsOpen U}
    {f : PDE.HilbertVectorLp U p} {z : PDE.W10pGraph (p := p) hU}
    (h : GraphSolution (q := q) hU f z) (v : PDE.W10pGraph (p := q) hU) :
    pairing (PDE.w10pGradientCLM p hU z) (PDE.w10pGradientCLM q hU v) =
      pairing f (PDE.w10pGradientCLM q hU v) := by
  obtain ⟨φ, hφ⟩ := PDE.W10pGraph.exists_tendsto_smooth hU v
  let vSeq : ℕ → PDE.W10pGraph (p := q) hU := fun n =>
    PDE.smoothCompactlySupportedW1pGraphToW10pGraph (p := q) hU (φ n)
  have hv : Tendsto vSeq atTop (𝓝 v) := tendsto_subtype_rng.mpr hφ
  have hg := ((PDE.w10pGradientCLM q hU).continuous.tendsto _).comp hv
  have hleft := ((pairing (PDE.w10pGradientCLM p hU z)).continuous.tendsto _).comp hg
  have hright := ((pairing f).continuous.tendsto _).comp hg
  exact tendsto_nhds_unique hleft (hright.congr fun n => (h (φ n)).symm)

/-- The weak equation on representatives is the graph equation, with no
change to the sign or test space. -/
theorem graphSolution_iff [ENNReal.HolderConjugate p q] {hU : IsOpen U}
    (hb : Bornology.IsBounded U) {F : Vec d → Vec d}
    (hF : MemLp F p (volume.restrict U)) (z : PDE.W10pGraph (p := p) hU) :
    GraphSolution (q := q) hU (fieldLp hF) z ↔
      ∀ φ : PDE.WeakTestFunction U,
        (∫ x in U, dot (graphGradient z x) (gradient φ.toFun x)) =
          ∫ x in U, dot (F x) (gradient φ.toFun x) := by
  unfold GraphSolution
  simp only [← fieldLp_graphGradient hb z, pairing_test]

end QSH.Dirichlet
