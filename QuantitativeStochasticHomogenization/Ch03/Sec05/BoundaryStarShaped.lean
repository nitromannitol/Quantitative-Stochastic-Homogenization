import QuantitativeStochasticHomogenization.AppB.C11Flattening
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import QuantitativeStochasticHomogenization.Ch03.Sec05.BoundaryChartNormal

/-!
# Small boundary balls of a `C¹` domain are star-shaped with respect to a ball

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 3.5. This is the standard fill behind the boundary Caccioppoli inequality of Remark 3.27
(3.115) and the proof of Lemma 3.31 (3.136): there the test function `(u - g)φ²` must be an
`H¹₀(B_R ∩ U)` function, and the dilation argument (`Ch03/Sec05/StarShapedH01.lean`) uses
that `B_ρ ∩ U` is star-shaped with respect to a ball for small `ρ`.

Let `U` be a `C^{1,γ}` domain (Definition B.1; only the `C¹` regularity of the chart is used) with
`0 ∈ ∂U`. In the chart of Definition B.1, `U ∩ N = {F > 0}` with
`F(y) = (Qy)_i - ψ((Qy)')`, `F(0) = 0` and `∇F(0) = m ≠ 0`. For `ρ` small, `|∇F - m| ≤ |m|/16`
on `B_ρ`, and then (`exists_starShaped_ball_inter`): with `p = (ρ / 2|m|) m`,
* `B_{ρ/8}(p) ⊆ B_ρ ∩ U`, and
* for every `y ∈ B_ρ ∩ U` and `w ∈ B_{ρ/8}(p)` the segment `[w, y]` lies in `B_ρ ∩ U`.

The estimate along the segment `x_t = (1 - t)w + ty`: with `G = F - ⟨m, ·⟩`,
`F(x_t) ≥ t F(y) + (1 - t)(⟨m, w⟩ - 3ηρ) ≥ (1 - t)(3/8 - 3/16)ρ|m| > 0` for `t < 1`. The
computation is done in `EuclideanSpace ℝ (Fin d)` (`center`, `pos_of_mem_segment`) and
transported to `Vec d`, whose `ball` is the Euclidean ball.

The radius is that of a chart ball `(Q, i, ψ)` at `0` (`IsC1HolderChartBall`) and of a ball `B_η`
of horizontal coordinates on which `|∇ψ − ∇ψ(0)| ≤ 1/16` (`exists_linearApprox_of_chartBall`,
`starShaped_ball_inter_of_chartBall`); for a `C^{1,γ}` chart with Hölder constant `H`, for
`γ > 0`, it depends only on the radii of the chart ball, `H` and `γ`.
-/

open Set Filter Topology
open scoped RealInnerProductSpace Matrix

noncomputable section

namespace QSH

namespace BoundaryStarShaped

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The center `p = (ρ / 2|m|) m` of the ball of star-shapedness. -/
def center (m : E) (ρ : ℝ) : E := (ρ / (2 * ‖m‖)) • m

theorem inner_center {m : E} (hm : m ≠ 0) (ρ : ℝ) : ⟪m, center m ρ⟫ = ρ / 2 * ‖m‖ := by
  have hm0 : ‖m‖ ≠ 0 := norm_ne_zero_iff.2 hm
  rw [center, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

theorem norm_center {m : E} (hm : m ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ) : ‖center m ρ‖ = ρ / 2 := by
  have hm0 : 0 < ‖m‖ := norm_pos_iff.2 hm
  rw [center, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

/-- `B_{ρ/8}(p) ⊆ B_ρ`. -/
theorem mem_ball_zero_of_mem_ball_center {m : E} (hm : m ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) {w : E}
    (hw : w ∈ Metric.ball (center m ρ) (ρ / 8)) : w ∈ Metric.ball (0 : E) ρ := by
  rw [Metric.mem_ball, dist_eq_norm] at hw
  rw [mem_ball_zero_iff]
  have h1 : ‖w‖ ≤ ‖center m ρ‖ + ‖w - center m ρ‖ := by
    calc ‖w‖ = ‖center m ρ + (w - center m ρ)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  rw [norm_center hm hρ.le] at h1
  linarith

/-- `⟨m, w⟩ ≥ (3/8) ρ |m|` on `B_{ρ/8}(p)`. -/
theorem inner_ge_of_mem_ball_center {m : E} (hm : m ≠ 0) {ρ : ℝ} {w : E}
    (hw : w ∈ Metric.ball (center m ρ) (ρ / 8)) : 3 * ρ / 8 * ‖m‖ ≤ ⟪m, w⟫ := by
  rw [Metric.mem_ball, dist_eq_norm] at hw
  have h1 : ⟪m, w⟫ = ⟪m, center m ρ⟫ + ⟪m, w - center m ρ⟫ := by
    rw [inner_sub_right]
    ring
  have h2 := neg_abs_le ⟪m, w - center m ρ⟫
  have h3 : |⟪m, w - center m ρ⟫| ≤ ‖m‖ * ‖w - center m ρ‖ := abs_real_inner_le_norm _ _
  have h4 : ‖m‖ * ‖w - center m ρ‖ ≤ ‖m‖ * (ρ / 8) :=
    mul_le_mul_of_nonneg_left hw.le (norm_nonneg m)
  rw [h1, inner_center hm]
  linarith

variable {F : E → ℝ} {m : E} {η ρ : ℝ}

/-- The linear approximation of `F` at `0` with slope `m`, up to `η |x - y|` on `B_ρ`. -/
def IsLinearApprox (F : E → ℝ) (m : E) (η ρ : ℝ) : Prop :=
  F 0 = 0 ∧ ∀ x ∈ Metric.ball (0 : E) ρ, ∀ y ∈ Metric.ball (0 : E) ρ,
    |(F x - ⟪m, x⟫) - (F y - ⟪m, y⟫)| ≤ η * ‖x - y‖

theorem IsLinearApprox.lower (h : IsLinearApprox F m η ρ) {y : E}
    (hy : y ∈ Metric.ball (0 : E) ρ) (hη : 0 ≤ η) : -(η * ρ) ≤ F y - ⟪m, y⟫ := by
  have h0 := h.2 y hy 0 (Metric.mem_ball_self (by
    rw [mem_ball_zero_iff] at hy
    exact (norm_nonneg y).trans_lt hy))
  rw [h.1, inner_zero_right, sub_zero, sub_zero, sub_zero] at h0
  rw [mem_ball_zero_iff] at hy
  have := neg_abs_le (F y - ⟪m, y⟫)
  nlinarith

/-- **The ball `B_{ρ/8}(p)` lies in `{F > 0}`.** -/
theorem pos_of_mem_ball_center (h : IsLinearApprox F m η ρ) (hm : m ≠ 0) (hρ : 0 < ρ)
    (hη0 : 0 ≤ η) (hη : 16 * η ≤ ‖m‖) {w : E} (hw : w ∈ Metric.ball (center m ρ) (ρ / 8)) :
    0 < F w := by
  have hw0 := mem_ball_zero_of_mem_ball_center hm hρ hw
  have h1 := inner_ge_of_mem_ball_center hm hw
  have h2 := h.lower hw0 hη0
  have hm0 : 0 < ‖m‖ := norm_pos_iff.2 hm
  nlinarith

/-- **The segment estimate.** For `w ∈ B_{ρ/8}(p)`, `y ∈ B_ρ` with `F(y) ≥ 0` and `t ∈ [0, 1)`,
`x_t = (1 - t)w + ty ∈ B_ρ` and `F(x_t) > 0`. -/
theorem pos_of_mem_segment (h : IsLinearApprox F m η ρ) (hm : m ≠ 0) (hρ : 0 < ρ)
    (hη0 : 0 ≤ η) (hη : 16 * η ≤ ‖m‖) {w y : E} (hw : w ∈ Metric.ball (center m ρ) (ρ / 8))
    (hy : y ∈ Metric.ball (0 : E) ρ) (hFy : 0 ≤ F y) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) • w + t • y ∈ Metric.ball (0 : E) ρ ∧ 0 < F ((1 - t) • w + t • y) := by
  have hw0 := mem_ball_zero_of_mem_ball_center hm hρ hw
  set x := (1 - t) • w + t • y with hxdef
  have hx : x ∈ Metric.ball (0 : E) ρ :=
    convex_ball (0 : E) ρ hw0 hy (by linarith) ht0 (by ring)
  refine ⟨hx, ?_⟩
  have hm0 : 0 < ‖m‖ := norm_pos_iff.2 hm
  -- the increment of `G = F - ⟨m, ·⟩` from `y` to `x`
  have hxy : x - y = (1 - t) • (w - y) := by
    rw [hxdef]
    module
  have hnxy : ‖x - y‖ ≤ (1 - t) * (2 * ρ) := by
    rw [hxy, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [mem_ball_zero_iff] at hw0 hy
    linarith [norm_sub_le w y]
  have hG := h.2 x hx y hy
  have hG' : -(η * ((1 - t) * (2 * ρ))) ≤ (F x - ⟪m, x⟫) - (F y - ⟪m, y⟫) := by
    have := neg_abs_le ((F x - ⟪m, x⟫) - (F y - ⟪m, y⟫))
    have := mul_le_mul_of_nonneg_left hnxy hη0
    linarith
  have hGy := h.lower hy hη0
  have hinner : ⟪m, x⟫ = (1 - t) * ⟪m, w⟫ + t * ⟪m, y⟫ := by
    rw [hxdef, inner_add_right, inner_smul_right, inner_smul_right]
  have hw1 := inner_ge_of_mem_ball_center hm hw
  have h1t : 0 < 1 - t := by linarith
  have ha : (1 - t) * (3 * ρ / 8 * ‖m‖) ≤ (1 - t) * ⟪m, w⟫ :=
    mul_le_mul_of_nonneg_left hw1 h1t.le
  have hb : 0 ≤ t * F y := mul_nonneg ht0 hFy
  have hc : (1 - t) * (-(η * ρ)) ≤ (1 - t) * (F y - ⟪m, y⟫) :=
    mul_le_mul_of_nonneg_left hGy h1t.le
  have hd : (1 - t) * (ρ * (16 * η)) ≤ (1 - t) * (ρ * ‖m‖) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη hρ.le) h1t.le
  have he : 0 < (1 - t) * (ρ * ‖m‖) := by positivity
  nlinarith

end InnerProduct

/-! ## Transport to `Vec d` -/

variable {d : ℕ}

/-- The isometry `Vec d → EuclideanSpace ℝ (Fin d)` for the Euclidean norm. -/
abbrev toE (d : ℕ) : Vec d ≃L[ℝ] EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm

theorem norm_toE (x : Vec d) : ‖toE d x‖ = euclideanNorm x := by
  rw [euclideanNorm_eq_norm_toLp]
  rfl

theorem mem_ball_iff_toE {x z : Vec d} {r : ℝ} :
    x ∈ ball z r ↔ toE d x ∈ Metric.ball (toE d z) r := by
  rw [Metric.mem_ball, dist_eq_norm, ← map_sub, norm_toE]
  rfl

end BoundaryStarShaped

open BoundaryStarShaped

variable {d : ℕ}

open BoundaryChartNormal in
/-- **The chart function of a chart ball is approximated by its differential at `0`.** For a
chart ball `(Q, i, ψ)` at `0 ∈ ∂U` (`IsC1HolderChartBall`) and `η` with `|∇ψ − ∇ψ(0)| ≤ 1/16` on
the ball `B_η` of horizontal coordinates, the function `F(v) = (Qy)_i − ψ((Qy)')`, `y = toE⁻¹ v`,
satisfies `U ∩ B_ρc = {F > 0}`, and with `m = ∇F(0)` (`|m| ≥ 1`) it is approximated by `⟨m, ·⟩`
up to `(|m|/16) |x − y|` on every ball `B_ρ`, `ρ ≤ min ρc η`. -/
theorem exists_linearApprox_of_chartBall {U : Set (Vec d)} {γ : NNReal} {H ρc ε η : ℝ}
    {Q : Mat d} {i : Fin d} {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
    (hch : IsC1HolderChartBall U γ H 0 ρc Q i ψ ε) (hUo : IsOpen U)
    (h0 : (0 : Vec d) ∈ frontier U)
    (hslope : ∀ a ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) η,
      ‖fderiv ℝ ψ a - fderiv ℝ ψ 0‖ ≤ 1 / 16) :
    ∃ (F : EuclideanSpace ℝ (Fin d) → ℝ) (m : EuclideanSpace ℝ (Fin d)), m ≠ 0 ∧
      (∀ y ∈ ball (0 : Vec d) ρc, (y ∈ U ↔ 0 < F (toE d y))) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ min ρc η → IsLinearApprox F m (‖m‖ / 16) ρ := by
  have hz0 : coordsExcept i (Q *ᵥ (0 : Vec d)) = 0 := by rw [Matrix.mulVec_zero]; rfl
  have hψ0 : ψ 0 = 0 := by
    have h := hch.apply_eq hUo h0
    rwa [hz0, Matrix.mulVec_zero, Pi.zero_apply] at h
  obtain ⟨-, hQ, hmaps, hψC, -, hset⟩ := hch
  rw [hz0] at hmaps hψC
  set A : Vec d →L[ℝ] Vec d := (Matrix.toLin' Q).toContinuousLinearMap with hAdef
  have hA : ∀ y, A y = Q *ᵥ y := fun y => rfl
  set ℓ2 : Vec d →L[ℝ] ({j : Fin d // j ≠ i} → ℝ) := (coordsExceptCLM i).comp A with hℓ2
  set ℓ1 : Vec d →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp A with hℓ1
  have hℓ2v : ∀ y, ℓ2 y = coordsExcept i (Q *ᵥ y) := fun y => by
    rw [hℓ2, ContinuousLinearMap.comp_apply, coordsExceptCLM_apply, hA]
  have hℓ1v : ∀ y, ℓ1 y = (Q *ᵥ y) i := fun y => rfl
  have hℓ2n : ∀ v : EuclideanSpace ℝ (Fin d), ‖ℓ2 ((toE d).symm v)‖ ≤ ‖v‖ := fun v => by
    rw [hℓ2v]
    refine (norm_coordsExcept_le i _).trans (le_of_eq ?_)
    rw [euclideanNorm_mulVec hQ, ← norm_toE, (toE d).apply_symm_apply]
  have hball : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ < ρc → (toE d).symm v ∈ ball (0 : Vec d) ρc :=
    fun v hv => by
      show euclideanNorm ((toE d).symm v - 0) < ρc
      rw [sub_zero, ← norm_toE, (toE d).apply_symm_apply]
      exact hv
  -- the chart function `F` and its derivative `D`
  set F : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun v => ℓ1 ((toE d).symm v) - ψ (ℓ2 ((toE d).symm v)) with hFdef
  set D : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun v =>
    (ℓ1 - (fderiv ℝ ψ (ℓ2 ((toE d).symm v))).comp ℓ2).comp
      ((toE d).symm : EuclideanSpace ℝ (Fin d) →L[ℝ] Vec d) with hDdef
  have hFd : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ < ρc → HasFDerivAt F (D v) v := fun v hv => by
    have hw : ℓ2 ((toE d).symm v) ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) ε := by
      rw [hℓ2v]; exact hmaps (hball v hv)
    have hψd : HasFDerivAt ψ (fderiv ℝ ψ (ℓ2 ((toE d).symm v))) (ℓ2 ((toE d).symm v)) :=
      ((hψC.1.differentiableOn one_ne_zero).differentiableAt
        (Metric.isOpen_ball.mem_nhds hw)).hasFDerivAt
    exact (ℓ1.hasFDerivAt.sub (hψd.comp ((toE d).symm v) ℓ2.hasFDerivAt)).comp v
      (toE d).symm.hasFDerivAt
  have hF0 : F 0 = 0 := by
    show ℓ1 ((toE d).symm 0) - ψ (ℓ2 ((toE d).symm 0)) = 0
    simp only [map_zero, hψ0, sub_self]
  -- `m = ∇F(0)`, with `|m| ≥ 1` (its value in the direction `toE (Qᵀ e_i)` is `1`)
  set w : Vec d := Qᵀ *ᵥ Pi.single i 1 with hwdef
  have hQw : Q *ᵥ w = Pi.single i 1 := mulVec_transpose_mulVec_of_mem_orthogonalGroup hQ _
  have hD01 : D 0 (toE d w) = 1 := by
    have e1 : ℓ1 w = 1 := by rw [hℓ1v, hQw]; simp
    have e2 : ℓ2 w = 0 := by rw [hℓ2v, hQw, coordsExcept_single_self]
    show (ℓ1 - (fderiv ℝ ψ (ℓ2 ((toE d).symm 0))).comp ℓ2) ((toE d).symm (toE d w)) = 1
    rw [(toE d).symm_apply_apply, sub_apply]
    show ℓ1 w - fderiv ℝ ψ (ℓ2 ((toE d).symm 0)) (ℓ2 w) = 1
    rw [e1, e2, map_zero, sub_zero]
  set m : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm (D 0) with hmdef
  have hmL : ∀ v, ⟪m, v⟫ = D 0 v := fun v => by
    rw [hmdef, InnerProductSpace.toDual_symm_apply]
  have hw1 : ‖toE d w‖ = 1 := by
    rw [norm_toE, ← euclideanNorm_mulVec hQ, hQw]
    simp [euclideanNorm, euclideanSq, dot, Pi.single_apply]
  have hm1 : 1 ≤ ‖m‖ := by
    have h := real_inner_le_norm m (toE d w)
    rwa [hmL, hD01, hw1, mul_one] at h
  have hm : m ≠ 0 := fun h => by
    rw [h, norm_zero] at hm1
    norm_num at hm1
  -- `|∇F − m| ≤ |m|/16` on `B_{min ρc η}`
  have hD : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ < min ρc η → ‖D v - D 0‖ ≤ ‖m‖ / 16 :=
    fun v hv => by
      have h1 : ‖fderiv ℝ ψ 0 - fderiv ℝ ψ (ℓ2 ((toE d).symm v))‖ ≤ 1 / 16 := by
        rw [norm_sub_rev]
        exact hslope _ (mem_ball_zero_iff.2 ((hℓ2n v).trans_lt (hv.trans_le (min_le_right _ _))))
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      have e : (D v - D 0) u =
          (fderiv ℝ ψ 0 - fderiv ℝ ψ (ℓ2 ((toE d).symm v))) (ℓ2 ((toE d).symm u)) := by
        simp only [hDdef, sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, map_zero]
        ring
      rw [e]
      refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul h1 (hℓ2n u) (norm_nonneg _)
        (by norm_num))).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u))
  refine ⟨F, m, hm, fun y hy => ?_, fun ρ hρ hρm => ⟨hF0, fun x hx y hy => ?_⟩⟩
  · have hFy : F (toE d y) = (Q *ᵥ y) i - ψ (coordsExcept i (Q *ᵥ y)) := by
      show ℓ1 ((toE d).symm (toE d y)) - ψ (ℓ2 ((toE d).symm (toE d y))) = _
      rw [(toE d).symm_apply_apply, hℓ1v, hℓ2v]
    rw [hFy, sub_pos]
    have hUy := Set.ext_iff.1 hset y
    simp only [mem_inter_iff] at hUy
    exact ⟨fun h => (hUy.1 ⟨h, hy⟩).2, fun h => (hUy.2 ⟨hy, h⟩).1⟩
  · -- the mean value inequality for `F - ⟨m, ·⟩` on `B_ρ`
    set G : EuclideanSpace ℝ (Fin d) → ℝ := fun v => F v - D 0 v with hGdef
    have hsub : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ, ‖v‖ < min ρc η :=
      fun v hv => (mem_ball_zero_iff.1 hv).trans_le hρm
    have hGd : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ,
        HasFDerivWithinAt G (D v - D 0) (Metric.ball 0 ρ) v := fun v hv =>
      ((hFd v ((hsub v hv).trans_le (min_le_left _ _))).sub
        (D 0).hasFDerivAt).hasFDerivWithinAt
    have hmv :=
      (convex_ball (0 : EuclideanSpace ℝ (Fin d)) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
        hGd (fun v hv => hD v (hsub v hv)) hy hx
    rw [Real.norm_eq_abs] at hmv
    simpa only [hGdef, hmL] using hmv

/-- **Small boundary balls are star-shaped with respect to a ball, in a chart ball.** For a chart
ball `(Q, i, ψ)` of radius `ρc` at `0 ∈ ∂U` and `η` with `|∇ψ − ∇ψ(0)| ≤ 1/16` on `B_η`: for
every `ρ ∈ (0, min ρc η]` there is a point `p` with `B_{ρ/8}(p) ⊆ B_ρ ∩ U` and
`[w, y] ⊆ B_ρ ∩ U` for all `w ∈ B_{ρ/8}(p)` and `y ∈ B_ρ ∩ U`. -/
theorem starShaped_ball_inter_of_chartBall {U : Set (Vec d)} {γ : NNReal} {H ρc ε η : ℝ}
    {Q : Mat d} {i : Fin d} {ψ : ({k : Fin d // k ≠ i} → ℝ) → ℝ}
    (hch : IsC1HolderChartBall U γ H 0 ρc Q i ψ ε) (hUo : IsOpen U)
    (h0 : (0 : Vec d) ∈ frontier U)
    (hslope : ∀ a ∈ Metric.ball (0 : {k : Fin d // k ≠ i} → ℝ) η,
      ‖fderiv ℝ ψ a - fderiv ℝ ψ 0‖ ≤ 1 / 16) :
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ min ρc η → ∃ p : Vec d,
      ball p (ρ / 8) ⊆ ball 0 ρ ∩ U ∧
      ∀ y ∈ ball 0 ρ ∩ U, ∀ w ∈ ball p (ρ / 8), segment ℝ w y ⊆ ball 0 ρ ∩ U := by
  obtain ⟨F, m, hm, hUF, happ⟩ := exists_linearApprox_of_chartBall hch hUo h0 hslope
  intro ρ hρ hρm
  have happrox := happ ρ hρ hρm
  have hη0 : (0 : ℝ) ≤ ‖m‖ / 16 := by positivity
  have hη : 16 * (‖m‖ / 16) ≤ ‖m‖ := by linarith
  have hUNF : ∀ y ∈ ball (0 : Vec d) ρ, (y ∈ U ↔ 0 < F (toE d y)) := fun y hy => by
    refine hUF y ?_
    have h : euclideanNorm (y - 0) < ρ := hy
    exact h.trans_le (hρm.trans (min_le_left _ _))
  refine ⟨(toE d).symm (center m ρ), ?_, ?_⟩
  · intro w hw
    have hw' : toE d w ∈ Metric.ball (center m ρ) (ρ / 8) := by
      simpa using (mem_ball_iff_toE).1 hw
    have hw0 : w ∈ ball 0 ρ := by
      rw [mem_ball_iff_toE]
      simpa using mem_ball_zero_of_mem_ball_center hm hρ hw'
    refine ⟨hw0, (hUNF w hw0).2 ?_⟩
    exact pos_of_mem_ball_center happrox hm hρ hη0 hη hw'
  · rintro y ⟨hy, hyU⟩ w hw z ⟨a, b, ha, hb, hab, rfl⟩
    have hw' : toE d w ∈ Metric.ball (center m ρ) (ρ / 8) := by
      simpa using (mem_ball_iff_toE).1 hw
    have hy' : toE d y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ := by
      simpa using (mem_ball_iff_toE (z := 0)).1 hy
    have hFy : 0 ≤ F (toE d y) := ((hUNF y hy).1 hyU).le
    rcases eq_or_lt_of_le (show b ≤ 1 by linarith) with hb2 | hb2
    · subst hb2
      have : a = 0 := by linarith
      subst this
      simpa using (⟨hy, hyU⟩ : y ∈ ball 0 ρ ∩ U)
    have ha' : a = 1 - b := by linarith
    subst ha'
    obtain ⟨hzB, hzF⟩ := pos_of_mem_segment happrox hm hρ hη0 hη hw' hy' hFy hb hb2
    have hmap : toE d ((1 - b) • w + b • y) = (1 - b) • toE d w + b • toE d y := by
      simp only [map_add, map_smul]
    have hz0 : (1 - b) • w + b • y ∈ ball 0 ρ := by
      rw [mem_ball_iff_toE, hmap]
      simpa using hzB
    refine ⟨hz0, (hUNF _ hz0).2 ?_⟩
    rw [hmap]
    exact hzF

/-- **Small boundary balls are star-shaped with respect to a ball.** Let `U` be a `C^{1,γ}`
domain with `0 ∈ ∂U`. There is `ρ₀ > 0` such that for every `ρ ∈ (0, ρ₀]` there is a point `p`
with `B_{ρ/8}(p) ⊆ B_ρ ∩ U` and `[w, y] ⊆ B_ρ ∩ U` for all `w ∈ B_{ρ/8}(p)` and `y ∈ B_ρ ∩ U`.

This is the standard fill behind (3.115) and (3.136) (the test function `(u - g)φ²`). The
radius `ρ₀ = min ρc η` is that of a chart ball `B_ρc` at `0` and of the continuity of `∇ψ` at
`0` (`starShaped_ball_inter_of_chartBall`). -/
theorem exists_starShaped_ball_inter {U : Set (Vec d)} {γ : NNReal}
    (hU : IsCkAlphaDomain 1 γ U) (h0 : (0 : Vec d) ∈ frontier U) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∃ p : Vec d,
      ball p (ρ / 8) ⊆ ball 0 ρ ∩ U ∧
      ∀ y ∈ ball 0 ρ ∩ U, ∀ w ∈ ball p (ρ / 8), segment ℝ w y ⊆ ball 0 ρ ∩ U := by
  obtain ⟨H, ρc, ε, Q, i, ψ, -, hch⟩ := exists_c1HolderChartBall hU h0
  obtain ⟨-, η, hη, hηc⟩ := hch.exists_slope_radius (c := 1 / 16) (by norm_num)
  exact ⟨min ρc η, lt_min hch.1 hη,
    starShaped_ball_inter_of_chartBall hch hU.1 h0 fun a ha => (hηc a ha).le⟩

end QSH
