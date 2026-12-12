import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331HalfSpaceGeometry
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331DataExtension
import QuantitativeStochasticHomogenization.AppB.C11Flattening

/-!
# Lemma 3.31 at the half space: the extension `g ∘ π_e` of the boundary data

Filled gap (AKM 7679-7687, the boundary Meyers estimate of the printed proof of Lemma 3.31 at
`U = H_e`). The library's proof of the boundary Meyers estimate replaces `g` by `g̃ = g ∘ π`, `π`
the projection onto the graph of a boundary chart (`exists_chartExtension`, for bounded `U` and
small scales, with a constant depending on `U`). For `U = H_e` the chart is flat and `π = π_e`,
`π_e(x) = x − (x·e) e`, the orthogonal projection onto `∂H_e`, at every scale `t` and with the
constant `1`:
* `π_e(B_{15t/16}) ⊆ B_t ∩ ∂H_e`, `|∇(g ∘ π_e)(x)| = |π_e ∇g(π_e x)| ≤ |∇g(π_e x)|`;
* `u = g` on `B_t ∩ ∂H_e` gives `u = g ∘ π_e` on `B_t ∩ ∂H_e`: `g − g ∘ π_e` is `C¹` and vanishes on
  `∂H_e`, so its zero extension `1_{H_e}(g − g ∘ π_e)` is Lipschitz on `B_t` with weak gradient
  `1_{H_e} ∇(g − g ∘ π_e)` (`hasWeakGradient_indicator_of_contDiff`, the argument of
  `exists_chartExtension` with `∂H_e` a null hyperplane).
-/

open MeasureTheory Set Filter Topology
open scoped Matrix NNReal ENNReal

noncomputable section

namespace QSH

namespace HalfSpaceL331

open Lemma331DataExtension

variable {d : ℕ}

/-- The orthogonal projection `π_e(x) = x − (x·e) e` onto `∂H_e`. -/
def proj (e x : Vec d) : Vec d := x - dot x e • e

/-- The matrix `I − e eᵀ` of `π_e`. -/
def projMat (e : Vec d) : Mat d := 1 - Matrix.vecMulVec e e

theorem projMat_mulVec (e x : Vec d) : projMat e *ᵥ x = proj e x := by
  rw [projMat, Matrix.sub_mulVec, Matrix.one_mulVec]
  funext k
  simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, dot, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

theorem projMat_transpose (e : Vec d) : (projMat e)ᵀ = projMat e := by
  rw [projMat, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_vecMulVec]

theorem proj_zero (e : Vec d) : proj e 0 = 0 := by simp [proj, dot]

theorem proj_eq_self {e x : Vec d} (hx : dot x e = 0) : proj e x = x := by simp [proj, hx]

theorem dot_proj {e : Vec d} (he : euclideanNorm e = 1) (x : Vec d) : dot (proj e x) e = 0 := by
  rw [proj, dot_sub_left', dot_smul_left', dot_self_of_unit he, mul_one, sub_self]

theorem euclideanSq_proj {e : Vec d} (he : euclideanNorm e = 1) (x : Vec d) :
    euclideanSq (proj e x) = euclideanSq x - dot x e ^ 2 := by
  have h1 := dot_proj he x
  have h2 : dot (proj e x) x = euclideanSq x - dot x e ^ 2 := by
    rw [proj, dot_sub_left', dot_smul_left', dot_comm' e x, euclideanSq]; ring
  calc euclideanSq (proj e x) = dot (proj e x) x - dot x e * dot (proj e x) e := by
        rw [euclideanSq]
        conv_lhs => rw [show proj e x = x - dot x e • e from rfl]
        rw [dot_comm', dot_sub_left', dot_smul_left', dot_comm' x, dot_comm' e]
        rfl
    _ = _ := by rw [h1, h2, mul_zero, sub_zero]

theorem euclideanNorm_proj_le {e : Vec d} (he : euclideanNorm e = 1) (x : Vec d) :
    euclideanNorm (proj e x) ≤ euclideanNorm x := by
  unfold euclideanNorm
  exact Real.sqrt_le_sqrt (by rw [euclideanSq_proj he]; nlinarith [sq_nonneg (dot x e)])

theorem proj_eq_clm (e : Vec d) :
    proj e = ⇑(LinearMap.toContinuousLinearMap (Matrix.toLin' (projMat e))) := by
  funext x
  simp [projMat_mulVec]

theorem contDiff_proj (e : Vec d) : ContDiff ℝ 1 (proj e) := by
  rw [proj_eq_clm]; exact ContinuousLinearMap.contDiff _

/-- `∇(g ∘ π_e)(x) = π_e ∇g(π_e x)`. -/
theorem gradient_comp_proj (e : Vec d) {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) (x : Vec d) :
    gradient (fun y => g (proj e y)) x = proj e (gradient g (proj e x)) := by
  have hf : HasFDerivAt (proj e) (LinearMap.toContinuousLinearMap (Matrix.toLin' (projMat e)))
      x := by
    rw [proj_eq_clm]; exact ContinuousLinearMap.hasFDerivAt _
  rw [gradient_comp_of_hasFDerivAt (hg.differentiable one_ne_zero _) hf, projMat_transpose,
    projMat_mulVec]

theorem euclideanNorm_gradient_comp_proj_le {e : Vec d} (he : euclideanNorm e = 1)
    {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) (x : Vec d) :
    euclideanNorm (gradient (fun y => g (proj e y)) x) ≤
      1 * euclideanNorm (gradient g (proj e x)) := by
  rw [gradient_comp_proj e hg, one_mul]; exact euclideanNorm_proj_le he _

theorem proj_mem_ball_inter_frontier {e : Vec d} (he : euclideanNorm e = 1) {t : ℝ}
    (ht : 0 < t) {x : Vec d} (hx : x ∈ ball (0 : Vec d) (15 / 16 * t)) :
    proj e x ∈ ball 0 t ∩ frontier (halfSpace e) := by
  refine ⟨mem_ball_zero_iff''.2 ((euclideanNorm_proj_le he x).trans_lt
    ((mem_ball_zero_iff''.1 hx).trans (by linarith))), ?_⟩
  rw [frontier_halfSpace he]
  exact dot_proj he x

/-- `∂H_e` is a null set. -/
theorem volume_frontier_halfSpace {e : Vec d} (he : euclideanNorm e = 1) :
    volume (frontier (halfSpace e)) = 0 := by
  have hker : frontier (halfSpace e) = (LinearMap.ker (dotCLM e).toLinearMap : Set (Vec d)) := by
    rw [frontier_halfSpace he]
    ext x
    simp [dotCLM_apply]
  rw [hker]
  refine Measure.addHaar_submodule _ _ fun h => ?_
  have he' : e ∈ LinearMap.ker (dotCLM e).toLinearMap := h ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, dotCLM_apply, dot_self_of_unit he] at he'
  exact one_ne_zero he'

/-- Filled gap (the argument of `exists_chartExtension`): the zero extension of a `C¹` function
vanishing on `B_t ∩ ∂U` is Lipschitz on `B_t`, with weak gradient `1_U ∇φ` when `∂U` is null. -/
theorem hasWeakGradient_indicator_of_contDiff {U : Set (Vec d)} (hUo : IsOpen U)
    (hfr : volume (frontier U) = 0) {t : ℝ} {φ : Vec d → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ0 : ∀ z ∈ ball (0 : Vec d) t, z ∈ frontier U → φ z = 0) :
    HasWeakGradient (ball 0 t) (U.indicator φ) (U.indicator (gradient φ)) := by
  -- `Metric.closedBall 0 t` is the sup-norm cube `⊇ B_t`, compact and convex.
  set S : Set (Vec d) := Metric.closedBall 0 t
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec d) t).exists_bound_of_continuousOn
    ((hφ.continuous_fderiv one_ne_zero).continuousOn (s := S))
  have hφL : LipschitzOnWith (Real.toNNReal M) φ S := by
    refine (convex_closedBall _ _).lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      (fun x _ => hφ.differentiable one_ne_zero x) fun x hx => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hM x hx).trans (Real.le_coe_toNNReal M)
  have hBS : ∀ x ∈ ball (0 : Vec d) t, x ∈ S := fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact (norm_le_of_mem_ball hx).le
  set L : ℝ := (Real.toNNReal M : ℝ) with hL
  have hL0 : 0 ≤ L := NNReal.coe_nonneg _
  have hφL' : ∀ x ∈ ball (0 : Vec d) t, ∀ y ∈ ball (0 : Vec d) t, |φ x - φ y| ≤ L * dist x y :=
    fun x hx y hy => by
      have h1 := hφL.dist_le_mul x (hBS x hx) y (hBS y hy)
      rwa [Real.dist_eq] at h1
  have hcross : ∀ x ∈ ball (0 : Vec d) t, x ∈ U → ∀ y ∈ ball (0 : Vec d) t, y ∉ U →
      |φ x| ≤ L * dist x y := fun x hx hxU y hy hyU => by
    obtain ⟨z, hzs, hzf⟩ := exists_mem_segment_frontier hUo hxU hyU
    have hzb : z ∈ ball (0 : Vec d) t := (convex_ball' 0 t).segment_subset hx hy hzs
    have h := hφL' x hx z hzb
    rw [hφ0 z hzb hzf, sub_zero] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hL0)
    rw [← dist_add_dist_of_mem_segment hzs]
    exact le_add_of_nonneg_right dist_nonneg
  -- the zero extension `w = 1_U φ` is Lipschitz on `B_t`
  set w : Vec d → ℝ := U.indicator φ with hw
  have hwL : LipschitzOnWith (Real.toNNReal L) w (ball 0 t) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.coe_toNNReal _ hL0, Real.dist_eq]
    by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
    · rw [hw, indicator_of_mem hxU, indicator_of_mem hyU]; exact hφL' x hx y hy
    · rw [hw, indicator_of_mem hxU, indicator_of_notMem hyU, sub_zero]
      exact hcross x hx hxU y hy hyU
    · rw [hw, indicator_of_notMem hxU, indicator_of_mem hyU, zero_sub, abs_neg, dist_comm]
      exact hcross y hy hyU x hx hxU
    · rw [hw, indicator_of_notMem hxU, indicator_of_notMem hyU, sub_zero, abs_zero]
      positivity
  obtain ⟨c, hc, hcw⟩ := hwL.extend_real
  have hcg := LipschitzWith.hasWeakGradient_lineDerivGradient hc (ball (0 : Vec d) t)
  -- the derivative of `c` off `∂U`
  have hfrnull : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) t)), x ∉ frontier U :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hfr)
  have hgrad : lineDerivGradient c =ᵐ[volume.restrict (ball (0 : Vec d) t)]
      U.indicator (gradient φ) := by
    filter_upwards [hfrnull, ae_restrict_mem (isOpen_ball (0 : Vec d) t).measurableSet]
      with x hxf hxb
    funext k
    by_cases hxU : x ∈ U
    · have hev : c =ᶠ[𝓝 x] φ := by
        filter_upwards [(hUo.inter (isOpen_ball 0 t)).mem_nhds ⟨hxU, hxb⟩] with y hy
        rw [← hcw hy.2, hw, indicator_of_mem hy.1]
      rw [indicator_of_mem hxU, lineDerivGradient, hev.lineDeriv_eq,
        (hφ.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
      rfl
    · have hxc : x ∉ closure U := fun h => hxf ⟨h, by rwa [hUo.interior_eq]⟩
      have hev : c =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_closure.isOpen_compl.inter (isOpen_ball 0 t)).mem_nhds
          ⟨hxc, hxb⟩] with y hy
        rw [← hcw hy.2, hw, indicator_of_notMem fun h => hy.1 (subset_closure h)]
      rw [indicator_of_notMem hxU, lineDerivGradient, hev.lineDeriv_eq,
        (differentiableAt_const (0 : ℝ)).lineDeriv_eq_fderiv, fderiv_const_apply]
      rfl
  exact hcg.congr_ae ((ae_restrict_mem (isOpen_ball (0 : Vec d) t).measurableSet).mono
    fun x hx => (hcw hx).symm) hgrad

/-- `u = g` on `B_t ∩ ∂H_e` gives `u = g ∘ π_e` on `B_t ∩ ∂H_e`. -/
theorem vanishesOnFrontierWithin_comp_proj {e : Vec d} (he : euclideanNorm e = 1) {t : ℝ}
    {g : Vec d → ℝ} (hg : ContDiff ℝ 1 g) {u : Vec d → ℝ} {G : Vec d → Vec d}
    (h : VanishesOnFrontierWithin (ball 0 t) (halfSpace e) (fun x => u x - g x)
      (fun x => G x - gradient g x)) :
    VanishesOnFrontierWithin (ball 0 t) (halfSpace e) (fun x => u x - g (proj e x))
      (fun x => G x - gradient (fun y => g (proj e y)) x) := by
  have hgπ : ContDiff ℝ 1 (fun y => g (proj e y)) := hg.comp (contDiff_proj e)
  have hφ := hasWeakGradient_indicator_of_contDiff (isOpen_halfSpace' e)
    (volume_frontier_halfSpace he) (t := t) (hg.sub hgπ) fun z _ hz => by
      rw [frontier_halfSpace he] at hz
      simp only [proj_eq_self hz, sub_self]
  have hsum := hasWeakGradient_add h hφ
  refine hsum.congr_ae (ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · by_cases hxU : x ∈ halfSpace e
    · simp only [indicator_of_mem hxU]; ring
    · simp only [indicator_of_notMem hxU, add_zero]
  · by_cases hxU : x ∈ halfSpace e
    · simp only [indicator_of_mem hxU]
      have hgx : gradient (fun y => g y - g (proj e y)) x =
          gradient g x - gradient (fun y => g (proj e y)) x := by
        funext k
        simp only [gradient, coordinateDerivative, Pi.sub_apply]
        rw [fderiv_fun_sub (hg.differentiable one_ne_zero x) (hgπ.differentiable one_ne_zero x)]
        rfl
      rw [hgx]
      funext k
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    · simp only [indicator_of_notMem hxU, add_zero]

end HalfSpaceL331

end QSH
