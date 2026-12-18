import QuantitativeStochasticHomogenization.Ch01.Sec02.TestPoincare
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallDirichlet
import PDEFoundation.Sobolev.H1.GraphPairing
import PDEFoundation.Sobolev.H1.ZeroBoundaryRepresentative
import QuantitativeStochasticHomogenization.AppC.GlobalCaccioppoli
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The variational solution for square-integrable vector data

Use the closed range of the gradient on the zero-boundary graph. Orthogonal
projection gives the sharp energy estimate independently of the size or
geometry of the set. For the comparison in Proposition B.16 the set may
be an intersection with a ball and need not have a regular boundary.
-/

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace QSH.Dirichlet

variable {d : ℕ} {U : Set (Vec d)}

private theorem graphPoincareTwo [NeZero d] (hU : IsOpen U) (hb : Bornology.IsBounded U) :
    ∃ C : ℝ, ∀ z : PDE.H10Graph hU, ‖z.1.1.1‖ ≤ C * ‖PDE.h10GradientCLM hU z‖ := by
  obtain ⟨R, hR, hsub⟩ := exists_subset_cube_of_isBounded hb
  have ht : volume U ≠ ⊤ := hb.measure_lt_top.ne
  have hn := mul_nonneg (testPoincareConstant_nonneg d) (sq_nonneg R)
  refine ⟨Real.sqrt (testPoincareConstant d * R ^ 2), fun z => ?_⟩
  obtain ⟨v, hv⟩ := PDE.H10Graph.exists_toH10Function hU z
  have hv₀ : H01 U v.toH1Function.toFun v.toH1Function.grad :=
    H01_of_h10Function ht v
  have h := setIntegral_sq_le_of_H01 0 hR hsub hv₀
  change (∫ x in U, v.toH1Function.toFun x ^ 2) ≤
    testPoincareConstant d * R ^ 2 * ∫ x in U, PDE.vecNormSq (v.toH1Function.grad x) at h
  rw [v.toH1Function.setIntegral_sq_toFun_eq_norm_sq,
    v.toH1Function.setIntegral_vecNormSq_grad_eq_norm_sq] at h
  rw [← hv]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hn]
  exact h

/-- Solve the weak equation on the closed range of the zero-boundary gradient. -/
private theorem exists_graph_zeroBoundary_two (hU : IsOpen U) {C : ℝ}
    (hp : ∀ z : PDE.H10Graph hU, ‖z.1.1.1‖ ≤ C * ‖PDE.h10GradientCLM hU z‖)
    (L : PDE.H10Graph hU →L[ℝ] ℝ) :
    ∃ w : PDE.H10Graph hU, ∀ z : PDE.H10Graph hU,
      inner ℝ (PDE.h10GradientCLM hU w) (PDE.h10GradientCLM hU z) = L z := by
  let T := PDE.h10GradientCLM hU
  have hi : Function.Injective T := by
    intro x y h
    have hb := PDE.h10Graph_norm_le_gradient hU hp (x - y)
    change ‖x - y‖ ≤ max C 1 * ‖T (x - y)‖ at hb
    rw [map_sub, h, sub_self, norm_zero, mul_zero] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hb)
  have hc : IsClosed (Set.range T) := PDE.isClosed_range_h10GradientCLM hU hp
  let : CompleteSpace (PDE.H10Graph hU) :=
    PDE.w10pGraphCompleteSpace (p := (2 : ℝ≥0∞)) hU
  let : CompleteSpace T.range := hc.completeSpace_coe
  let e := T.equivRange hi hc
  let y := (InnerProductSpace.toDual ℝ T.range).symm (L.comp e.symm.toContinuousLinearMap)
  refine ⟨e.symm y, fun z => ?_⟩
  change inner ℝ (e (e.symm y)) (e z) = L z
  rw [e.apply_symm_apply]
  unfold y
  rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, e.symm_apply_apply]

private theorem norm_projection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (h : inner ℝ x x = inner ℝ y x) : ‖x‖ ≤ ‖y‖ := by
  by_cases hx : ‖x‖ = 0
  · rw [hx]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx))
  rw [← sq, ← real_inner_self_eq_norm_sq, h]
  exact real_inner_le_norm _ _

/-- Hilbert solution with its energy estimate, on every bounded open set. -/
theorem solve_two [NeZero d] (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {F : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict U)) :
    ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), H01 U u g ∧
      (∀ w G, H01 U w G → (∫ x in U, dot (g x) (G x)) = ∫ x in U, dot (F x) (G x)) ∧
      (∫ x in U, euclideanSq (g x)) ≤ ∫ x in U, euclideanSq (F x) := by
  obtain ⟨_,hp⟩ := graphPoincareTwo hU hb
  have hF' : PDE.GradMemLpOn U 2 F := fun i => hF.eval i
  let y := hF'.toHilbertVectorLp
  let T := PDE.h10GradientCLM hU
  let L := (InnerProductSpace.toDual ℝ _ y).comp T
  obtain ⟨w,hw⟩ := exists_graph_zeroBoundary_two hU hp L
  obtain ⟨v,rfl⟩ := PDE.H10Graph.exists_toH10Function hU w
  let u := v.toH1Function
  have he (z : PDE.H10Graph hU) : inner ℝ (T (v.toH10Graph hU)) (T z) =
      inner ℝ y (T z) := hw z
  refine ⟨u.toFun, u.grad, H01_of_h10Function hb.measure_lt_top.ne v, ?_, ?_⟩
  · intro ψ G hψ
    let z := hψ.toH10Function
    have hpair := PDE.setIntegral_vecDot_eq_inner_of_ae_eq y (T (z.toH10Graph hU)) F G
      hF'.coeFn_toHilbertVectorLp z.toH1Function.toW1pFunction.coeFn_toW1pGraph_snd
    exact (u.setIntegral_vecDot_grad_eq_inner z.toH1Function).trans
      ((he (z.toH10Graph hU)).trans hpair.symm)
  · have hpair := PDE.setIntegral_vecDot_eq_inner_of_ae_eq y y F F
      hF'.coeFn_toHilbertVectorLp hF'.coeFn_toHilbertVectorLp
    have hn := norm_projection (he (v.toH10Graph hU))
    exact u.setIntegral_vecNormSq_grad_eq_norm_sq.le.trans
      ((pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq
        (hpair.trans (real_inner_self_eq_norm_sq _)).symm)

end QSH.Dirichlet
