import QuantitativeStochasticHomogenization.AppB.DirichletDualGraph
import QuantitativeStochasticHomogenization.AppB.DivergenceRepresentation
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Poincaré and the closed gradient range on bounded open sets

Use the existing smooth test inequality inside an enclosing Euclidean ball,
and then take the closure of the supported smooth graph.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section
namespace QSH.Dirichlet

variable {d : ℕ} {U : Set (Vec d)}

private theorem exists_enclosing_ball (hb : Bornology.IsBounded U) :
    ∃ R : ℝ, 0 < R ∧ U ⊆ ball 0 R := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Vec d)
  refine ⟨Real.sqrt (d : ℝ) * max R 0 + 1, by positivity, fun x hx => ?_⟩
  have hx' : ‖x‖ ≤ max R 0 := (by simpa using hR hx : ‖x‖ ≤ R).trans (le_max_left _ _)
  change euclideanNorm (x - 0) < _
  rw [sub_zero, euclideanNorm_eq_vecEuclideanNorm]
  have he := (PDE.vecEuclideanNorm_le_sqrt_natCast_mul_norm x).trans
    (mul_le_mul_of_nonneg_left hx' (Real.sqrt_nonneg _))
  linarith

/-- The graph norm is bounded by the gradient norm with a constant independent
of the zero-boundary function, on every bounded open set. -/
theorem graph_poincare (hd : 0 < d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {r : ℝ} (hr : 1 < r) [Fact (1 ≤ ENNReal.ofReal r)] :
    ∃ K : ℝ, 0 < K ∧ ∀ z : PDE.W10pGraph (p := ENNReal.ofReal r) hU,
      ‖z‖ ≤ K * ‖PDE.w10pGradientCLM (ENNReal.ofReal r) hU z‖ := by
  let p := ENNReal.ofReal r
  let : Fact (1 ≤ p) := ⟨ENNReal.one_le_ofReal.mpr hr.le⟩
  have ht : volume U < ⊤ := hb.measure_lt_top
  by_cases hzero : volume U = 0
  · refine ⟨1, one_pos, fun z => ?_⟩
    have hμ : volume.restrict U = 0 := Measure.restrict_eq_zero.mpr hzero
    change max ‖z.1.1.1‖ ‖z.1.1.2‖ ≤ 1 * ‖z.1.1.2‖
    simp only [Lp.norm_def, PDE.volumeOn, hμ, eLpNorm_measure_zero, ENNReal.toReal_zero,
      max_self, mul_zero, le_refl]
  have hpos : 0 < volume U := pos_iff_ne_zero.mpr hzero
  obtain ⟨R, hR, hUB⟩ := exists_enclosing_ball hb
  let C : ℝ := ((2 : ℝ) ^ d + 1) * (2 * R)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have htest (φ : PDE.WeakTestFunction U) :
      ‖(PDE.smoothCompactlySupportedW1pGraph (p := p) hU φ).1.1‖ ≤
      C * ‖(PDE.smoothCompactlySupportedW1pGraph (p := p) hU φ).1.2‖ := by
    have hmean := eLpMeanNormOn_weakTestFunction_le hd ht.ne 0 hR hUB hr φ
    have hraw : PDE.eLpNormOn U p φ.toFun ≤
        ENNReal.ofReal C * PDE.eLpNormOn U p
          (fun x => PDE.vecEuclideanNorm (gradient φ.toFun x)) := by
      rw [PDE.eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn hpos ht,
        PDE.eLpNormOn_eq_volume_rpow_mul_eLpMeanNormOn hpos ht, mul_left_comm]
      exact mul_le_mul_right hmean _
    let w := PDE.W1pFunction.ofContDiff hU (φ.contDiff.of_le (by simp)) φ.hasCompactSupport p
    have hgrad : PDE.GradMemLpOn U p (gradient φ.toFun) := w.gradMemLp
    have hfinite : PDE.eLpNormOn U p (fun x => PDE.vecEuclideanNorm (gradient φ.toFun x)) ≠ ⊤ :=
      hgrad.memLp_vecEuclideanNorm.eLpNorm_ne_top
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite) hraw
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hreal
    change ‖w.toW1pGraph.1.1‖ ≤ C * ‖w.toW1pGraph.1.2‖
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae w.coeFn_toW1pGraph_fst,
      eLpNorm_congr_ae w.coeFn_toW1pGraph_snd]
    rw [PDE.eLpNorm_toHilbertVecField_eq _ _ w.grad
      (memLp_pi_iff.2 w.gradMemLp).aestronglyMeasurable]
    exact hreal
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), fun z => ?_⟩
  obtain ⟨φ, hφ⟩ := PDE.W10pGraph.exists_tendsto_smooth hU z
  let v : ℕ → PDE.W1pGraph U p := fun n => PDE.smoothCompactlySupportedW1pGraph hU (φ n)
  have hv : Tendsto v atTop (𝓝 z.1) := hφ
  have hpair : Tendsto (fun n => (v n).1) atTop (𝓝 z.1.1) :=
    (continuous_subtype_val.tendsto _).comp hv
  have hval := (continuous_fst.tendsto z.1.1).comp hpair
  have hgrad := (continuous_snd.tendsto z.1.1).comp hpair
  have hlim : ‖z.1.1.1‖ ≤ C * ‖z.1.1.2‖ :=
    le_of_tendsto_of_tendsto' hval.norm (tendsto_const_nhds.mul hgrad.norm)
      (fun n => htest (φ n))
  change max ‖z.1.1.1‖ ‖z.1.1.2‖ ≤ max C 1 * ‖z.1.1.2‖
  exact max_le (hlim.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
    (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))

private theorem closed_range_of_bound {E F : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] [NormedAddCommGroup F]
    (T : E →+ F) (hT : UniformContinuous T) {K : NNReal}
    (h : ∀ x, ‖x‖ ≤ (K : ℝ) * ‖T x‖) : IsClosed (Set.range T) :=
  (AddMonoidHomClass.antilipschitz_of_bound T h).isClosed_range hT

/-- The zero-boundary gradient has closed range, as a consequence of graph
completeness and Poincaré. -/
theorem gradient_range_closed (hd : 0 < d) (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {r : ℝ} (hr : 1 < r) [Fact (1 ≤ ENNReal.ofReal r)] :
    IsClosed (Set.range (PDE.w10pGradientCLM (ENNReal.ofReal r) hU)) := by
  obtain ⟨K, hK, hbound⟩ := graph_poincare hd hU hb hr
  let c : NNReal := ⟨K, hK.le⟩
  let E := PDE.W10pGraph (p := ENNReal.ofReal r) hU
  let F := PDE.HilbertVectorLp U (ENNReal.ofReal r)
  let : NormedAddCommGroup E := inferInstance
  let : NormedAddCommGroup F := inferInstance
  let : CompleteSpace E := PDE.w10pGraphCompleteSpace hU
  let T : E →+ F := (PDE.w10pGradientCLM (ENNReal.ofReal r) hU).toAddMonoidHom
  have hboundT : ∀ x : E, ‖x‖ ≤ (c : ℝ) * ‖T x‖ := hbound
  have hT : UniformContinuous T := (PDE.w10pGradientCLM (ENNReal.ofReal r) hU).uniformContinuous
  change IsClosed (Set.range T)
  exact closed_range_of_bound T hT hboundT

end QSH.Dirichlet
