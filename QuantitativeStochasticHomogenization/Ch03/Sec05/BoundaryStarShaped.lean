import QuantitativeStochasticHomogenization.AppB.C11Flattening
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp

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

/-- **Small boundary balls are star-shaped with respect to a ball.** Let `U` be a `C^{1,γ}`
domain with `0 ∈ ∂U`. There is `ρ₀ > 0` such that for every `ρ ∈ (0, ρ₀]` there is a point `p`
with `B_{ρ/8}(p) ⊆ B_ρ ∩ U` and `[w, y] ⊆ B_ρ ∩ U` for all `w ∈ B_{ρ/8}(p)` and `y ∈ B_ρ ∩ U`.

This is the standard fill behind (3.115) and (3.136) (the test function `(u - g)φ²`). -/
theorem exists_starShaped_ball_inter {U : Set (Vec d)} {γ : NNReal}
    (hU : IsCkAlphaDomain 1 γ U) (h0 : (0 : Vec d) ∈ frontier U) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∃ p : Vec d,
      ball p (ρ / 8) ⊆ ball 0 ρ ∩ U ∧
      ∀ y ∈ ball 0 ρ ∩ U, ∀ w ∈ ball p (ρ / 8), segment ℝ w y ⊆ ball 0 ρ ∩ U := by
  obtain ⟨N, hNo, h0N, Q, hQ, i, ψ, W, hWo, hNW, hψ, hUN⟩ := hU.2.2 0 h0
  -- the chart function `F(y) = (Qy)_i - ψ((Qy)')` and its transport `F̃ = F ∘ toE⁻¹`
  set A : Vec d →L[ℝ] Vec d := (Matrix.toLin' Q).toContinuousLinearMap with hAdef
  have hA : ∀ y, A y = Q *ᵥ y := fun y => rfl
  set Fv : Vec d → ℝ := fun y => (Q *ᵥ y) i - ψ (coordsExcept i (Q *ᵥ y)) with hFv
  have hUNF : ∀ y ∈ N, (y ∈ U ↔ 0 < Fv y) := by
    intro y hy
    constructor
    · intro hyU
      have := (hUN.subset ⟨hyU, hy⟩).2
      simp only [hFv]
      linarith
    · intro hpos
      refine (hUN.superset ⟨hy, ?_⟩).1
      simp only [hFv] at hpos
      linarith
  -- `Fv` is `C¹` on `N`
  have hψC : ContDiffOn ℝ 1 ψ W := hψ.1
  have hcx : ContDiff ℝ 1 fun y : Vec d => coordsExcept i (Q *ᵥ y) :=
    ((coordsExceptCLM i).comp A).contDiff
  have hci : ContDiff ℝ 1 fun y : Vec d => (Q *ᵥ y) i :=
    ((ContinuousLinearMap.proj i).comp A).contDiff
  have hFvC : ContDiffOn ℝ 1 Fv N :=
    hci.contDiffOn.sub (hψC.comp hcx.contDiffOn hNW)
  set F : EuclideanSpace ℝ (Fin d) → ℝ := fun v => Fv ((toE d).symm v) with hFdef
  set O : Set (EuclideanSpace ℝ (Fin d)) := (toE d).symm ⁻¹' N with hOdef
  have hOo : IsOpen O := hNo.preimage (toE d).symm.continuous
  have h0O : (0 : EuclideanSpace ℝ (Fin d)) ∈ O := by simpa [hOdef] using h0N
  have hFC : ContDiffOn ℝ 1 F O :=
    hFvC.comp (toE d).symm.contDiff.contDiffOn (fun v hv => hv)
  have hFd : DifferentiableOn ℝ F O := hFC.differentiableOn one_ne_zero
  -- `F(0) = 0`
  have hF0 : F 0 = 0 := by
    have hFv0 : Fv 0 = 0 := by
      have hnot : (0 : Vec d) ∉ U := by
        intro h
        have := h0.2
        rw [hU.1.interior_eq] at this
        exact this h
      have hle : Fv 0 ≤ 0 := not_lt.1 fun h => hnot ((hUNF 0 h0N).2 h)
      refine le_antisymm hle (not_lt.1 fun hneg => ?_)
      have hcont : ContinuousAt Fv 0 := hFvC.continuousOn.continuousAt (hNo.mem_nhds h0N)
      have hev : ∀ᶠ y in 𝓝 (0 : Vec d), y ∈ N ∧ Fv y < 0 :=
        (hNo.eventually_mem h0N).and (hcont.eventually (gt_mem_nhds hneg))
      obtain ⟨y, ⟨hyN, hyneg⟩, hyU⟩ :=
        (mem_closure_iff_nhds.1 (frontier_subset_closure h0) _ hev)
      exact absurd ((hUNF y hyN).1 hyU) (not_lt.2 hyneg.le)
    simpa [hFdef] using hFv0
  -- the derivative at `0` is nonzero: it is `1` in the direction `toE (Qᵀ e_i)`
  set L := fderiv ℝ F 0 with hLdef
  have hL1 : L (toE d (Qᵀ *ᵥ Pi.single i 1)) = 1 := by
    have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 hQ
    have hv : Q *ᵥ (Qᵀ *ᵥ Pi.single i 1) = Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
    set c0 := coordsExcept i (Q *ᵥ (0 : Vec d)) with hc0
    have hc0W : c0 ∈ W := hNW h0N
    have hψd : HasFDerivAt ψ (fderiv ℝ ψ c0) c0 :=
      (((hψC.differentiableOn one_ne_zero) c0 hc0W).differentiableAt
        (hWo.mem_nhds hc0W)).hasFDerivAt
    set ℓ2 : Vec d →L[ℝ] ({j : Fin d // j ≠ i} → ℝ) := (coordsExceptCLM i).comp A with hℓ2
    set ℓ1 : Vec d →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp A with hℓ1
    have hFv' : HasFDerivAt Fv (ℓ1 - (fderiv ℝ ψ c0).comp ℓ2) ((toE d).symm 0) := by
      rw [map_zero]
      exact ℓ1.hasFDerivAt.sub (hψd.comp (0 : Vec d) ℓ2.hasFDerivAt)
    have hF' : HasFDerivAt F
        ((ℓ1 - (fderiv ℝ ψ c0).comp ℓ2).comp
          ((toE d).symm : EuclideanSpace ℝ (Fin d) →L[ℝ] Vec d)) 0 :=
      hFv'.comp (0 : EuclideanSpace ℝ (Fin d)) (toE d).symm.hasFDerivAt
    have e1 : (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ) (A (Qᵀ *ᵥ Pi.single i 1)) = 1 := by
      rw [hA, hv]
      simp
    have e2 : ℓ2 (Qᵀ *ᵥ Pi.single i 1) = 0 := by
      rw [hℓ2, ContinuousLinearMap.comp_apply, hA, hv, coordsExceptCLM_apply,
        coordsExcept_single_self]
    rw [hLdef, hF'.fderiv, ContinuousLinearMap.comp_apply]
    change (ℓ1 - (fderiv ℝ ψ c0).comp ℓ2) ((toE d).symm (toE d (Qᵀ *ᵥ Pi.single i 1))) = 1
    rw [(toE d).symm_apply_apply, sub_apply, ContinuousLinearMap.comp_apply,
      e1, ContinuousLinearMap.comp_apply, e2, map_zero, sub_zero]
  set m : EuclideanSpace ℝ (Fin d) := (InnerProductSpace.toDual ℝ _).symm L with hmdef
  have hmL : ∀ v, ⟪m, v⟫ = L v := fun v => by
    rw [hmdef, InnerProductSpace.toDual_symm_apply]
  have hm : m ≠ 0 := by
    intro hm0
    have := hmL (toE d (Qᵀ *ᵥ Pi.single i 1))
    rw [hm0, inner_zero_left, hL1] at this
    exact zero_ne_one this
  have hm0 : 0 < ‖m‖ := norm_pos_iff.2 hm
  -- a ball where `|∇F - L| ≤ |m|/16`
  have hcontL : ContinuousAt (fderiv ℝ F) 0 :=
    (hFC.continuousOn_fderiv_of_isOpen hOo (by exact_mod_cast le_rfl)).continuousAt
      (hOo.mem_nhds h0O)
  have hev : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin d)),
      v ∈ O ∧ ‖fderiv ℝ F v - L‖ < ‖m‖ / 16 := by
    refine (hOo.eventually_mem h0O).and ?_
    have := hcontL.sub (continuousAt_const (y := L))
    simp only [hLdef] at this
    exact this.norm.eventually (by simpa using gt_mem_nhds (by positivity : (0 : ℝ) < ‖m‖ / 16))
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.mem_nhds_iff.1 hev
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρρ₀ => ?_⟩
  have hBsub : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ ⊆ Metric.ball 0 ρ₀ :=
    Metric.ball_subset_ball hρρ₀
  -- the linear approximation on `B_ρ`
  have happrox : IsLinearApprox F m (‖m‖ / 16) ρ := by
    refine ⟨hF0, fun x hx y hy => ?_⟩
    set G : EuclideanSpace ℝ (Fin d) → ℝ := fun v => F v - L v with hGdef
    have hGd : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ,
        HasFDerivWithinAt G (fderiv ℝ F v - L) (Metric.ball 0 ρ) v := by
      intro v hv
      have hvO := (hball (hBsub hv)).1
      exact (((hFd v hvO).differentiableAt (hOo.mem_nhds hvO)).hasFDerivAt.sub
        L.hasFDerivAt).hasFDerivWithinAt
    have hGb : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ,
        ‖fderiv ℝ F v - L‖ ≤ ‖m‖ / 16 := fun v hv => (hball (hBsub hv)).2.le
    have hmv :=
      (convex_ball (0 : EuclideanSpace ℝ (Fin d)) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
        hGd hGb hy hx
    rw [Real.norm_eq_abs] at hmv
    simpa only [hGdef, hmL] using hmv
  have hη0 : (0 : ℝ) ≤ ‖m‖ / 16 := by positivity
  have hη : 16 * (‖m‖ / 16) ≤ ‖m‖ := by linarith
  -- `B_ρ ⊆ N`, so on `B_ρ`, `U = {F > 0}`
  have hBN : ∀ y : Vec d, y ∈ ball 0 ρ → y ∈ N := fun y hy => by
    have h1 : toE d y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ := by
      simpa using (mem_ball_iff_toE (z := 0)).1 hy
    have h2 : (toE d).symm (toE d y) ∈ N := (hball (hBsub h1)).1
    rwa [(toE d).symm_apply_apply] at h2
  have hFeq : ∀ y : Vec d, F (toE d y) = Fv y := fun y => by
    simp only [hFdef, (toE d).symm_apply_apply]
  refine ⟨(toE d).symm (center m ρ), ?_, ?_⟩
  · intro w hw
    have hw' : toE d w ∈ Metric.ball (center m ρ) (ρ / 8) := by
      simpa using (mem_ball_iff_toE).1 hw
    have hw0 : w ∈ ball 0 ρ := by
      rw [mem_ball_iff_toE]
      simpa using mem_ball_zero_of_mem_ball_center hm hρ hw'
    refine ⟨hw0, (hUNF w (hBN w hw0)).2 ?_⟩
    rw [← hFeq]
    exact pos_of_mem_ball_center happrox hm hρ hη0 hη hw'
  · rintro y ⟨hy, hyU⟩ w hw z ⟨a, b, ha, hb, hab, rfl⟩
    have hw' : toE d w ∈ Metric.ball (center m ρ) (ρ / 8) := by
      simpa using (mem_ball_iff_toE).1 hw
    have hy' : toE d y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ρ := by
      simpa using (mem_ball_iff_toE (z := 0)).1 hy
    have hFy : 0 ≤ F (toE d y) := by
      rw [hFeq]
      exact ((hUNF y (hBN y hy)).1 hyU).le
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
    refine ⟨hz0, (hUNF _ (hBN _ hz0)).2 ?_⟩
    rw [← hFeq, hmap]
    exact hzF

end QSH
