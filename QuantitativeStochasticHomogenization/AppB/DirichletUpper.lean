import QuantitativeStochasticHomogenization.AppB.DirichletDual
import QuantitativeStochasticHomogenization.AppB.DirichletUnique
import QuantitativeStochasticHomogenization.AppC.CorollaryC9
import QuantitativeStochasticHomogenization.AppC.ZeroBoundaryGradientUpgrade

/-!
# Zero-boundary Dirichlet solvability at and above exponent two

The a priori gradient bound and the zero-trace kernel characterization
allow the Hilbert space solution to be used in the higher-exponent graph.
Poincaré controls the value component. The uniqueness proof only uses
the embedding in the Hilbert space at exponent two.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section
namespace QSH.Dirichlet

variable {d : ℕ} {U : Set (Vec d)} {p : ℝ≥0∞}

private theorem graph_estimate [Fact (1 ≤ p)] {hU : IsOpen U} (hb : Bornology.IsBounded U)
    {K : ℝ} (hK : 0 < K) (hk : ∀ z : PDE.W10pGraph (p := p) hU,
      ‖z‖ ≤ K * ‖PDE.w10pGradientCLM p hU z‖)
    (z : PDE.W10pGraph (p := p) hU) :
    w1pNorm U p (graphValue z) (graphGradient z) ≤
      ENNReal.ofReal ((1 + d) * K) *
        eLpNorm (fun x => euclideanNorm (graphGradient z x)) p (volume.restrict U) := by
  refine (graph_w1pNorm_le z.1).trans
    ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hk z) (by positivity))).trans_eq ?_)
  rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ← fieldLp_graphGradient hb,
    fieldLp_norm, ENNReal.ofReal_toReal (fieldLp_memLp_norm (graph_isW1p hb z).2.1).eLpNorm_ne_top]

private theorem recover_solution [NeZero d] {r : ℝ} [Fact (1 ≤ ENNReal.ofReal r)]
    {hU : IsOpen U} (hb : Bornology.IsBounded U) (hr : 2 ≤ r)
    {u : Vec d → ℝ} {g F : Vec d → Vec d} (hu : H01 U u g)
    (he : ∀ w G, H01 U w G → (∫ x in U, dot (g x) (G x)) = ∫ x in U, dot (F x) (G x))
    (z : PDE.W10pGraph (p := ENNReal.ofReal r) hU)
    (hv : graphValue z =ᵐ[volume.restrict U] u)
    (hG : graphGradient z =ᵐ[volume.restrict U] g) :
    (∀ φ : PDE.WeakTestFunction U, (∫ x in U, dot (graphGradient z x) (gradient φ.toFun x)) =
      ∫ x in U, dot (F x) (gradient φ.toFun x)) ∧
    ∀ v G, IsW01p U (ENNReal.ofReal r) v G →
      (∀ φ : PDE.WeakTestFunction U, (∫ x in U, dot (G x) (gradient φ.toFun x)) =
        ∫ x in U, dot (F x) (gradient φ.toFun x)) →
      v =ᵐ[volume.restrict U] graphValue z ∧ G =ᵐ[volume.restrict U] graphGradient z := by
  have htest (φ : PDE.WeakTestFunction U) : (∫ x in U, dot (g x) (gradient φ.toFun x)) =
      ∫ x in U, dot (F x) (gradient φ.toFun x) := by
    have ht : IsSpatialTest U φ.toFun := ⟨φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset⟩
    exact he _ _ ht.h01
  constructor
  · intro φ
    refine (integral_congr_ae ?_).trans (htest φ)
    filter_upwards [hG] with x hx
    rw [hx]
  intro v G h h'
  obtain ⟨hv',hG'⟩ := unique_two hb (down_two hb.measure_lt_top.ne hr h).h01_two hu h' htest
  exact ⟨hv'.trans hv.symm,hG'.trans hG.symm⟩

theorem vectorEstimate_of_upgrade [NeZero d] {r : ℝ} (hU : IsLipschitzDomain U)
    (hb : Bornology.IsBounded U) (hr : 2 ≤ r) (hr3 : r < 3)
    [Fact (1 ≤ ENNReal.ofReal r)]
    (upgrade : ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), H01 U u g →
      ∀ w : IsW1p U (ENNReal.ofReal r) u g, w.toW1pFunction.toW1pGraph ∈
        (PDE.w10pGraphClosedSubmodule (p := ENNReal.ofReal r) hU.1).toSubmodule) :
    VectorEstimate U r := by
  let : IsFiniteMeasure (volume.restrict U) := ⟨by simpa using hb.measure_lt_top⟩
  have hd := NeZero.pos d
  obtain ⟨K,hK,hk⟩ := graph_poincare hd hU.1 hb (show 1 < r by linarith)
  obtain ⟨D,hD,h⟩ := gradient_bound_lp hr hr3 hU hb
  obtain ⟨R,hR,hB⟩ := exists_ball_zero_subset_of_isBounded hb
  refine ⟨(1+d)*K*(D.toReal+1),by positivity,fun F hF => ?_⟩
  obtain ⟨u,g,hu,he,hen⟩ := solve_two hU.1 hb (hF.mono_exponent (two_le_exponent hr))
  have hest := h u g F hF hu he hen
  have hfin := (fieldLp_memLp_norm hF).eLpNorm_lt_top
  have hg := memLp_gradient hu.2.1 (hest.trans_lt (ENNReal.mul_lt_top hD.lt_top hfin))
  have hu' := H01.memLp_of_gradMemLp hd hU.1 hR hB hu hr (fun i => hg.eval i)
  have w : IsW1p U (ENNReal.ofReal r) u g := ⟨hu',hg,hu.2.2.1⟩
  let z : PDE.W10pGraph (p := ENNReal.ofReal r) hU.1 :=
    ⟨w.toW1pFunction.toW1pGraph, upgrade u g hu w⟩
  have hv : graphValue z =ᵐ[volume.restrict U] u := w.toW1pFunction.coeFn_toW1pGraph_fst
  have hG : graphGradient z =ᵐ[volume.restrict U] g := by
    filter_upwards [w.toW1pFunction.coeFn_toW1pGraph_snd] with x hx
    change ((w.toW1pFunction.toW1pGraph.1.2) x).toVec = g x
    rw [hx]
    rfl
  obtain ⟨heq,huniq⟩ := recover_solution hb hr hu he z hv hG
  refine ⟨graphValue z,graphGradient z,graph_isW01p hb z,heq,?_,huniq⟩
  have hnorm : (fun x => euclideanNorm (graphGradient z x)) =ᵐ[volume.restrict U]
      (fun x => euclideanNorm (g x)) := hG.mono fun _ hx => congrArg euclideanNorm hx
  refine (graph_estimate hb hK hk z).trans ?_
  rw [eLpNorm_congr_ae hnorm, ENNReal.ofReal_mul (show 0 ≤ (1+(d : ℝ))*K by positivity), mul_assoc]
  have hD' : D ≤ ENNReal.ofReal (D.toReal + 1) :=
    (ENNReal.ofReal_toReal hD).ge.trans (ENNReal.ofReal_le_ofReal (by linarith))
  exact mul_le_mul_right (hest.trans (mul_le_mul_left hD' _)) _

end QSH.Dirichlet
