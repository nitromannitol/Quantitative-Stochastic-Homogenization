import QuantitativeStochasticHomogenization.AppB.SteinExtensionConvexLipschitz
import QuantitativeStochasticHomogenization.AppB.LipschitzProduct

/-!
# Proposition B.14 on convex domains: Stein's extension of a smooth function is in `H²(ℝ^d)`

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.14 (AKM 28487-28505: citation of Stein;
statement), the extension theorem. Filled gap: the book gives no proof and cites Stein, Chapter VI.
The construction versus Stein's weight `ψ`: see the Filled gap note of
`AppB/SteinExtensionConvex.lean`. Plan row X4, the step after
`AppB/SteinExtensionConvexLipschitz.lean` (step 4c, second half). Here `u ∈ C²(ℝ^d)` with `u`,
`Du`, `D²u` bounded, `θ` is the cutoff of `exists_steinCutoff` and `E = θ W = steinExt θ u`.

* `ae_differentiableAt_of_forall_eventually`: a function with local Lipschitz bounds
  `|f z - f x| ≤ (L + ε) ‖z - x‖` at the points of an open set `V` is differentiable at almost
  every point of `V` (Rademacher, `LipschitzWith.ae_differentiableAt`, on the boxes of a countable
  cover of `V`, after the clamp `supBallClamp` onto each box).
* `steinExtGrad`, `steinExtHess`: the gradient of `E` and the line derivatives of its components;
  the latter are the weak second derivatives (`LipschitzWith.hasWeakGradient_lineDerivGradient`,
  the components of `DE` being Lipschitz by `exists_abs_steinExtDeriv_sub_le`).
* `hasFDerivAt_steinExtDeriv_apply_of_notMem`: outside `Ū`, at a point where
  `x ↦ DW(x) v` is differentiable, the derivative of `x ↦ DE(x) v` is bounded by the bound of
  `norm_le_steinHessConst_mul_steinHessBound` and the sup bounds of `θ`.
* `ae_abs_lineDeriv_steinExtDeriv_le`: the identification almost everywhere (ra180 item 3):
  on `U` the second derivatives of `E` are bounded by `‖D²u‖`; outside `Ū` on `{δ < r/8}` by
  `C (steinHessBound + ‖DW‖ + |W|)`, since `x ↦ DW(x) v` is differentiable almost everywhere there
  (`eventually_abs_steinGlueDeriv_sub_le_of_notMem` and the first item); they vanish on
  `{δ > r/16}`; and `∂U` is null (`Convex.addHaar_frontier`).
* `exists_steinExt_isW2p`: `E ∈ H²(ℝ^d)`, `E = u` and `DE = Du` on `U`, and
  `∫ E², ∫ (∂_k E)², ∫ (∂_j ∂_k E)² ≤ C ∫_U (u² + ‖Du‖² + ‖D²u‖²)`, with `C` independent of `u`
  and of the sup bounds of `u` (the `L²` bounds of `AppB/SteinExtensionConvexL2.lean`,
  `AppB/SteinExtensionConvexDeriv.lean` and `AppB/SteinExtensionConvexHessian.lean`).
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Local Lipschitz bounds on an open set give differentiability almost everywhere -/

/-- The coordinatewise clamp onto the closed box `{z : ‖z - c‖ ≤ ρ}` (sup norm). -/
def supBallClamp (c : Vec d) {ρ : ℝ} (hρ : 0 ≤ ρ) (z : Vec d) : Vec d :=
  fun i => (projIcc (c i - ρ) (c i + ρ) (by linarith) (z i) : ℝ)

theorem norm_supBallClamp_sub_le (c : Vec d) {ρ : ℝ} (hρ : 0 ≤ ρ) (z w : Vec d) :
    ‖supBallClamp c hρ z - supBallClamp c hρ w‖ ≤ ‖z - w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    rw [Pi.sub_apply, Real.norm_eq_abs]
    calc |(projIcc (c i - ρ) (c i + ρ) (by linarith) (z i) : ℝ) -
          projIcc (c i - ρ) (c i + ρ) (by linarith) (w i)| ≤ |z i - w i| :=
          Set.abs_projIcc_sub_projIcc _
      _ = ‖(z - w) i‖ := by rw [Pi.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖z - w‖ := norm_le_pi_norm _ i

theorem norm_supBallClamp_sub_center_le (c : Vec d) {ρ : ℝ} (hρ : 0 ≤ ρ) (z : Vec d) :
    ‖supBallClamp c hρ z - c‖ ≤ ρ :=
  (pi_norm_le_iff_of_nonneg hρ).2 fun i => by
    have h := (projIcc (c i - ρ) (c i + ρ) (by linarith) (z i)).2
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact abs_sub_le_iff.2 ⟨by simp only [supBallClamp]; linarith [h.2],
      by simp only [supBallClamp]; linarith [h.1]⟩

theorem supBallClamp_of_norm_le (c : Vec d) {ρ : ℝ} (hρ : 0 ≤ ρ) {z : Vec d} (hz : ‖z - c‖ ≤ ρ) :
    supBallClamp c hρ z = z := by
  funext i
  have hi : |z i - c i| ≤ ρ := by
    have := (norm_le_pi_norm (z - c) i).trans hz
    rwa [Pi.sub_apply, Real.norm_eq_abs] at this
  have hm : z i ∈ Icc (c i - ρ) (c i + ρ) :=
    ⟨by linarith [(abs_sub_le_iff.1 hi).2], by linarith [(abs_sub_le_iff.1 hi).1]⟩
  simp only [supBallClamp, projIcc_of_mem _ hm]

theorem continuous_supBallClamp (c : Vec d) {ρ : ℝ} (hρ : 0 ≤ ρ) : Continuous (supBallClamp c hρ) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_projIcc.comp (continuous_apply i))

/-- **Rademacher for local Lipschitz bounds on an open set**: if `f` satisfies
`|f z - f x| ≤ (L + ε) ‖z - x‖` near every point `x` of the open set `V`, then `f` is
differentiable at almost every point of `V`. On a closed box `B ⊆ V` the function `f ∘ clamp_B`
satisfies the local bounds everywhere, hence is Lipschitz (`abs_sub_le_of_forall_eventually`) and
differentiable almost everywhere; it equals `f` on the interior of `B`, and countably many boxes
cover `V`. -/
theorem ae_differentiableAt_of_forall_eventually {f : Vec d → ℝ} {V : Set (Vec d)}
    (hV : IsOpen V) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x ∈ V, ∀ ε > 0, ∀ᶠ z in 𝓝 x, |f z - f x| ≤ (L + ε) * ‖z - x‖) :
    ∀ᵐ x, x ∈ V → DifferentiableAt ℝ f x := by
  have hρ : ∀ x ∈ V, ∃ ρ : ℝ, 0 < ρ ∧ Metric.closedBall x ρ ⊆ V := fun x hx => by
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV x hx
    exact ⟨ε / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hεV⟩
  choose! ρ hρ0 hρV using hρ
  have key : ∀ x ∈ V, ∀ᵐ y, y ∈ Metric.ball x (ρ x) → DifferentiableAt ℝ f y := by
    intro x hx
    have h0 : 0 ≤ ρ x := (hρ0 x hx).le
    set g : Vec d → ℝ := fun z => f (supBallClamp x h0 z) with hg
    have hloc : ∀ y, ∀ ε > 0, ∀ᶠ z in 𝓝 y, |g z - g y| ≤ (L + ε) * ‖z - y‖ := by
      intro y ε hε
      have hp : supBallClamp x h0 y ∈ V := hρV x hx (by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact norm_supBallClamp_sub_center_le x h0 y)
      have h1 := ((continuous_supBallClamp x h0).tendsto y).eventually (h _ hp ε hε)
      filter_upwards [h1] with z hz
      exact hz.trans (mul_le_mul_of_nonneg_left (norm_supBallClamp_sub_le x h0 z y) (by linarith))
    have hgc : Continuous g := continuous_of_forall_eventually hloc
    have hgL : LipschitzWith (Real.toNNReal L) g := LipschitzWith.of_dist_le' fun y z => by
      rw [Real.dist_eq, dist_eq_norm]
      exact abs_sub_le_of_forall_eventually hgc hloc z y
    filter_upwards [hgL.ae_differentiableAt] with y hy hyb
    have heq : f =ᶠ[𝓝 y] g := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hyb] with z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      show f z = f (supBallClamp x h0 z)
      rw [supBallClamp_of_norm_le x h0 hz.le]
    exact hy.congr_of_eventuallyEq heq
  obtain ⟨T, hTV, hTc, hTU⟩ :=
    TopologicalSpace.isOpen_biUnion_countable V (fun x => Metric.ball x (ρ x))
      fun x _ => Metric.isOpen_ball
  have hall : ∀ᵐ y, ∀ x ∈ T, y ∈ Metric.ball x (ρ x) → DifferentiableAt ℝ f y :=
    (ae_ball_iff hTc).2 fun x hx => key x (hTV hx)
  filter_upwards [hall] with y hy hyV
  have hmem : y ∈ ⋃ x ∈ V, Metric.ball x (ρ x) :=
    mem_biUnion hyV (Metric.mem_ball_self (hρ0 y hyV))
  rw [← hTU] at hmem
  obtain ⟨x, hxT, hyx⟩ := mem_iUnion₂.1 hmem
  exact hy x hxT hyx

/-! ## The gradient and the second derivatives of the extension -/

variable {U : Set (Vec d)} {a : Vec d} {r : ℝ}

/-- The gradient of `E = θ W`: `∂_k E = D(θW) e_k`. -/
def steinExtGrad (U : Set (Vec d)) (a : Vec d) (r : ℝ) (θ u : Vec d → ℝ) (x : Vec d) : Vec d :=
  fun k => steinExtDeriv U a r θ u x (Pi.single k 1)

/-- The second derivatives of `E`: the line derivatives of the components of `DE`. -/
def steinExtHess (U : Set (Vec d)) (a : Vec d) (r : ℝ) (θ u : Vec d → ℝ) (k : Fin d) :
    Vec d → Vec d :=
  lineDerivGradient fun x => steinExtGrad U a r θ u x k

private theorem norm_single_le_one_h2 (k : Fin d) : ‖(Pi.single k (1 : ℝ) : Vec d)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    simp only [Pi.single_apply]
    split_ifs <;> simp

private theorem abs_apply_le_norm_h2 (L : Vec d →L[ℝ] ℝ) {w : Vec d} (hw : ‖w‖ ≤ 1) :
    |L w| ≤ ‖L‖ := by
  rw [← Real.norm_eq_abs]
  exact (L.le_opNorm w).trans (mul_le_of_le_one_right (norm_nonneg _) hw)

private theorem nonneg_of_ball_h2 (hne : U.Nonempty) {R₀ : ℝ} (hR : U ⊆ ball a R₀) : 0 ≤ R₀ := by
  obtain ⟨y, hy⟩ := hne
  exact (euclideanNorm_nonneg _).trans (hR hy).le

/-- On `U` (open), `E = u` and `DE = Du`: `θ = 1` on `Ū`. -/
theorem steinExt_eq_of_mem (hUo : IsOpen U) {θ u : Vec d → ℝ} (hθ1 : EqOn θ 1 (closure U))
    {x : Vec d} (hx : x ∈ U) :
    steinExt U a r θ u x = u x ∧ steinExtDeriv U a r θ u x = fderiv ℝ u x := by
  have hxc : x ∈ closure U := subset_closure hx
  have hθx : θ x = 1 := hθ1 hxc
  have hθe : θ =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (hUo.mem_nhds hx) fun y hy => hθ1 (subset_closure hy)
  have hd : fderiv ℝ θ x = 0 := by
    rw [hθe.fderiv_eq]
    exact fderiv_const_apply _
  refine ⟨?_, ?_⟩
  · simp [steinExt, steinGlue, hxc, hθx]
  · simp [steinExtDeriv, steinGlueDeriv, hxc, hθx, hd]

/-- Where `θ` vanishes near `x`, so do `E` and `DE`. -/
theorem steinExt_eq_zero_of_eventually {θ u : Vec d → ℝ} {x : Vec d}
    (h : θ =ᶠ[𝓝 x] 0) :
    steinExt U a r θ u x = 0 ∧ steinExtDeriv U a r θ u x = 0 := by
  have hθx : θ x = 0 := h.eq_of_nhds
  have hd : fderiv ℝ θ x = 0 := by
    rw [h.fderiv_eq]
    exact fderiv_const_apply _
  refine ⟨?_, ?_⟩
  · simp [steinExt, hθx]
  · simp [steinExtDeriv, hθx, hd]

/-- Where `θ` vanishes near `x`, `x ↦ DE(x) v` vanishes near `x`. -/
theorem steinExtDeriv_eventuallyEq_zero {θ u : Vec d → ℝ} {x : Vec d}
    (h : θ =ᶠ[𝓝 x] 0) (v : Vec d) :
    (fun y => steinExtDeriv U a r θ u y v) =ᶠ[𝓝 x] 0 := by
  filter_upwards [h.eventually_nhds] with y hy
  rw [(steinExt_eq_zero_of_eventually (U := U) (a := a) (r := r) (u := u) hy).2]
  rfl

/-- `θ` vanishes near the points of `{δ > r/16}`. -/
theorem eventuallyEq_zero_of_lt {θ : Vec d → ℝ}
    (hθ0 : EqOn θ 0 {x | r / 16 ≤ euclideanInfDist U x}) {x : Vec d}
    (hx : r / 16 < euclideanInfDist U x) : θ =ᶠ[𝓝 x] 0 :=
  Filter.eventually_of_mem
    ((isOpen_lt continuous_const (continuous_euclideanInfDist U)).mem_nhds hx)
    fun y hy => hθ0 (show r / 16 ≤ euclideanInfDist U y from le_of_lt hy)

/-- **The second derivatives outside `Ū`** where `x ↦ DW(x) v` is differentiable:
`D(DE(·) v)(x) = θ D(DW v) + (DW v) Dθ + W D(∂_v θ) + (∂_v θ) DW`, bounded by
`C steinHessBound + 2 N₁ ‖DW‖ + N₂ |W|`. -/
theorem hasFDerivAt_steinExtDeriv_apply_of_notMem (hU : Convex ℝ U) (hne : U.Nonempty)
    (hr : 0 < r) {R₀ : ℝ} (hR : U ⊆ ball a R₀) {u θ : Vec d → ℝ} (hu : ContDiff ℝ 2 u)
    (hθ : ContDiff ℝ 2 θ) (hθI : ∀ x, |θ x| ≤ 1) {M₁ M N₁ N₂ : ℝ}
    (hM₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁) (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M)
    (hN₁ : ∀ y, ‖fderiv ℝ θ y‖ ≤ N₁) (hN₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ θ) y‖ ≤ N₂)
    {v : Vec d} (hv : ‖v‖ ≤ 1) {x : Vec d} (hx : x ∈ steinRegion U r)
    (hH : DifferentiableAt ℝ (fun y => steinGlueDeriv U a r u y v) x) :
    ∃ L : Vec d →L[ℝ] ℝ, HasFDerivAt (fun y => steinExtDeriv U a r θ u y v) L x ∧
      ‖L‖ ≤ steinHessConst d r R₀ * steinHessBound U a r u v x +
        2 * N₁ * ‖fderiv ℝ (steinRaw U a r u) x‖ + N₂ * |steinRaw U a r u x| := by
  have hxU := hx.1
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hopen : ∀ᶠ y in 𝓝 x, y ∉ closure U := isClosed_closure.isOpen_compl.mem_nhds hxU
  set G : Vec d → ℝ := fun y => fderiv ℝ (steinRaw U a r u) y v with hGdef
  have hGe : G =ᶠ[𝓝 x] fun y => steinGlueDeriv U a r u y v :=
    hopen.mono fun y hy => by simp [hGdef, steinGlueDeriv, hy]
  set LG := fderiv ℝ (fun y => steinGlueDeriv U a r u y v) x
  have hG : HasFDerivAt G LG x := hH.hasFDerivAt.congr_of_eventuallyEq hGe
  have hLG : ‖LG‖ ≤ steinHessConst d r R₀ * steinHessBound U a r u v x :=
    norm_le_steinHessConst_mul_steinHessBound hU hne hr hR hu hM₁ hM hv hx hG
  have hW : HasFDerivAt (steinRaw U a r u) (fderiv ℝ (steinRaw U a r u) x) x :=
    (hasFDerivAt_steinRaw (a := a) (r := r) hU hne hu1 hM₁ hxU).differentiableAt.hasFDerivAt
  have hθd : HasFDerivAt θ (fderiv ℝ θ x) x :=
    ((hθ.differentiable (by norm_num)) x).hasFDerivAt
  set κ : Vec d → ℝ := fun y => fderiv ℝ θ y v with hκdef
  have hκ : HasFDerivAt κ (fderiv ℝ κ x) x :=
    ((contDiff_fderiv_apply hθ v).differentiable one_ne_zero x).hasFDerivAt
  have hF : (fun y => steinExtDeriv U a r θ u y v) =ᶠ[𝓝 x]
      fun y => θ y * G y + steinRaw U a r u y * κ y :=
    hopen.mono fun y hy => by
      simp only [steinExtDeriv, add_apply, smul_apply,
        smul_eq_mul, steinGlueDeriv, steinGlue, hy, ↓reduceIte, hGdef, hκdef]
  refine ⟨θ x • LG + G x • fderiv ℝ θ x +
    (steinRaw U a r u x • fderiv ℝ κ x + κ x • fderiv ℝ (steinRaw U a r u) x),
    ((hθd.mul hG).add (hW.mul hκ)).congr_of_eventuallyEq hF, ?_⟩
  have hGx : |G x| ≤ ‖fderiv ℝ (steinRaw U a r u) x‖ := abs_apply_le_norm_h2 _ hv
  have hκx : |κ x| ≤ N₁ := (abs_apply_le_norm_h2 _ hv).trans (hN₁ x)
  have hDκ : ‖fderiv ℝ κ x‖ ≤ N₂ :=
    (norm_fderiv_fderiv_apply_le hθ v x).trans
      ((mul_le_of_le_one_right (norm_nonneg (fderiv ℝ (fderiv ℝ θ) x)) hv).trans (hN₂ x))
  have hN10 : 0 ≤ N₁ := (norm_nonneg _).trans (hN₁ x)
  have hN20 : 0 ≤ N₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ θ) x)).trans (hN₂ x)
  set DW := ‖fderiv ℝ (steinRaw U a r u) x‖
  calc ‖θ x • LG + G x • fderiv ℝ θ x +
        (steinRaw U a r u x • fderiv ℝ κ x + κ x • fderiv ℝ (steinRaw U a r u) x)‖
      ≤ ‖θ x • LG‖ + ‖G x • fderiv ℝ θ x‖ +
        (‖steinRaw U a r u x • fderiv ℝ κ x‖ + ‖κ x • fderiv ℝ (steinRaw U a r u) x‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ = |θ x| * ‖LG‖ + |G x| * ‖fderiv ℝ θ x‖ +
        (|steinRaw U a r u x| * ‖fderiv ℝ κ x‖ + |κ x| * DW) := by
        simp only [norm_smul, Real.norm_eq_abs, DW]
    _ ≤ 1 * (steinHessConst d r R₀ * steinHessBound U a r u v x) + DW * N₁ +
        (|steinRaw U a r u x| * N₂ + N₁ * DW) := by
        gcongr
        · exact hθI x
        · exact hN₁ x
    _ = _ := by ring

/-- **The second derivatives of `E` almost everywhere** (ra180 item 3): for `‖v‖, ‖w‖ ≤ 1`, at
almost every `x`, the line derivative of `x ↦ DE(x) v` in the direction `w` is bounded by
`‖D²u(x)‖` on `U`, by `C steinHessBound + 2 N₁ ‖DW‖ + N₂ |W|` outside `Ū` on `{δ < r/8}`, and
vanishes on `{δ > r/16}`. -/
theorem ae_abs_lineDeriv_steinExtDeriv_le (hU : Convex ℝ U) (hUo : IsOpen U) (hne : U.Nonempty)
    (hr : 0 < r) {R₀ : ℝ} (hR : U ⊆ ball a R₀) {u θ : Vec d → ℝ} (hu : ContDiff ℝ 2 u)
    (hθ : ContDiff ℝ 2 θ) (hθ1 : EqOn θ 1 (closure U))
    (hθ0 : EqOn θ 0 {x | r / 16 ≤ euclideanInfDist U x}) (hθI : ∀ x, |θ x| ≤ 1)
    {M₁ M N₁ N₂ : ℝ} (hM₁ : ∀ y, ‖fderiv ℝ u y‖ ≤ M₁) (hM : ∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M)
    (hN₁ : ∀ y, ‖fderiv ℝ θ y‖ ≤ N₁) (hN₂ : ∀ y, ‖fderiv ℝ (fderiv ℝ θ) y‖ ≤ N₂)
    {v w : Vec d} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ∀ᵐ x, (x ∈ U → |lineDeriv ℝ (fun y => steinExtDeriv U a r θ u y v) x w| ≤
        ‖fderiv ℝ (fderiv ℝ u) x‖) ∧
      (x ∉ closure U → euclideanInfDist U x < r / 8 →
        |lineDeriv ℝ (fun y => steinExtDeriv U a r θ u y v) x w| ≤
          steinHessConst d r R₀ * steinHessBound U a r u v x +
            2 * N₁ * ‖fderiv ℝ (steinRaw U a r u) x‖ + N₂ * |steinRaw U a r u x|) ∧
      (r / 16 < euclideanInfDist U x →
        lineDeriv ℝ (fun y => steinExtDeriv U a r θ u y v) x w = 0) := by
  have hR0 := nonneg_of_ball_h2 hne hR
  have hM0 : 0 ≤ M := (norm_nonneg (fderiv ℝ (fderiv ℝ u) a)).trans (hM a)
  have hκ0 : 0 ≤ steinLipConst d r R₀ := steinLipConst_nonneg hr (by linarith)
  have hgc0 : 0 ≤ steinGlueConst d r R₀ := by
    unfold steinGlueConst
    have := steinNormalConst_nonneg (d := d) hr hR0
    positivity
  have hEL := one_add_le_steinExtLipConst (d := d) hr hR0
  have hLG0 : 0 ≤ steinExtLipConst d r R₀ * M :=
    mul_nonneg (le_trans (by positivity) hEL) hM0
  have hVo : IsOpen {x : Vec d | x ∉ closure U ∧ euclideanInfDist U x < r / 8} :=
    isClosed_closure.isOpen_compl.inter (isOpen_lt (continuous_euclideanInfDist U)
      continuous_const)
  have hHae := ae_differentiableAt_of_forall_eventually
    (f := fun y => steinGlueDeriv U a r u y v) hVo hLG0 fun x hx ε hε =>
      eventually_abs_steinGlueDeriv_sub_le_of_notMem hU hne hr hR hu hM₁ hM hx.1 hx.2 hv hε
  filter_upwards [hHae] with x hxH
  refine ⟨fun hx => ?_, fun hx1 hx2 => ?_, fun hx => ?_⟩
  · -- on `U`, `DE(·) v = Du(·) v` near `x`
    have he : (fun y => steinExtDeriv U a r θ u y v) =ᶠ[𝓝 x] fun y => fderiv ℝ u y v :=
      Filter.eventually_of_mem (hUo.mem_nhds hx) fun y hy => by
        show steinExtDeriv U a r θ u y v = fderiv ℝ u y v
        rw [(steinExt_eq_of_mem (a := a) (r := r) hUo hθ1 hy).2]
    have hd : HasFDerivAt (fun y => fderiv ℝ u y v)
        (fderiv ℝ (fun y => fderiv ℝ u y v) x) x :=
      ((contDiff_fderiv_apply hu v).differentiable one_ne_zero x).hasFDerivAt
    rw [((hd.congr_of_eventuallyEq he).hasLineDerivAt w).lineDeriv]
    exact (abs_apply_le_norm_h2 _ hw).trans ((norm_fderiv_fderiv_apply_le hu v x).trans
      (mul_le_of_le_one_right (norm_nonneg (fderiv ℝ (fderiv ℝ u) x)) hv))
  · obtain ⟨L, hL, hLb⟩ := hasFDerivAt_steinExtDeriv_apply_of_notMem hU hne hr hR hu hθ hθI
      hM₁ hM hN₁ hN₂ hv ⟨hx1, hx2.le⟩ (hxH ⟨hx1, hx2⟩)
    rw [(hL.hasLineDerivAt w).lineDeriv]
    exact (abs_apply_le_norm_h2 _ hw).trans hLb
  · have h0 : HasFDerivAt (fun y => steinExtDeriv U a r θ u y v) (0 : Vec d →L[ℝ] ℝ) x :=
      (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
        (steinExtDeriv_eventuallyEq_zero (eventuallyEq_zero_of_lt hθ0 hx) v)
    rw [(h0.hasLineDerivAt w).lineDeriv]
    rfl


/-! ## The `L²` bounds -/

/-- **Splitting `∫ g²` along `U`, `{x ∉ Ū, δ < r/8}`, `{δ > r/16}` and `∂U`** (the last is null):
`|g| ≤ B₀` on `U`, `|g| ≤ A₁ + A₂ + A₃` on `V`, `g = 0` on `S`. -/
theorem lintegral_sq_le_of_regions (hU : Convex ℝ U) (hUo : IsOpen U)
    {g B₀ A₁ A₂ A₃ : Vec d → ℝ} {V S : Set (Vec d)}
    (hcov : ∀ x, x ∈ U ∨ x ∈ V ∨ x ∈ S ∨ x ∈ frontier U) (hVm : MeasurableSet V)
    (hSm : MeasurableSet S)
    (h : ∀ᵐ x, (x ∈ U → |g x| ≤ B₀ x) ∧ (x ∈ V → |g x| ≤ A₁ x + A₂ x + A₃ x) ∧
      (x ∈ S → g x = 0))
    (hA₂ : AEMeasurable (fun x => ENNReal.ofReal (A₂ x ^ 2)) (volume.restrict V))
    (hA₃ : AEMeasurable (fun x => ENNReal.ofReal (A₃ x ^ 2)) (volume.restrict V)) :
    ∫⁻ x, ENNReal.ofReal (g x ^ 2) ≤ (∫⁻ x in U, ENNReal.ofReal (B₀ x ^ 2)) +
      (3 * (∫⁻ x in V, ENNReal.ofReal (A₁ x ^ 2)) + 3 * (∫⁻ x in V, ENNReal.ofReal (A₂ x ^ 2)) +
        3 * ∫⁻ x in V, ENNReal.ofReal (A₃ x ^ 2)) := by
  have hsq : ∀ {t s : ℝ}, |t| ≤ s → ENNReal.ofReal (t ^ 2) ≤ ENNReal.ofReal (s ^ 2) :=
    fun {t s} hts => ENNReal.ofReal_le_ofReal (by
      rw [← sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg t) hts 2)
  have h3 : ∀ {t A B C : ℝ}, |t| ≤ A + B + C → ENNReal.ofReal (t ^ 2) ≤
      3 * ENNReal.ofReal (A ^ 2) + 3 * ENNReal.ofReal (B ^ 2) + 3 * ENNReal.ofReal (C ^ 2) :=
    fun {t A B C} hts => by
      have hS : t ^ 2 ≤ (A + B + C) ^ 2 := by
        rw [← sq_abs t]
        exact pow_le_pow_left₀ (abs_nonneg t) hts 2
      calc ENNReal.ofReal (t ^ 2) ≤ ENNReal.ofReal (3 * A ^ 2 + 3 * B ^ 2 + 3 * C ^ 2) :=
            ENNReal.ofReal_le_ofReal (by
              nlinarith [sq_nonneg (A - B), sq_nonneg (B - C), sq_nonneg (A - C)])
        _ = _ := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_ofNat]
  set f : Vec d → ℝ≥0∞ := fun x => ENNReal.ofReal (g x ^ 2) with hf
  have hcov' : (univ : Set (Vec d)) ⊆ U ∪ V ∪ S ∪ frontier U := fun x _ => by
    rcases hcov x with hx | hx | hx | hx
    · exact Or.inl (Or.inl (Or.inl hx))
    · exact Or.inl (Or.inl (Or.inr hx))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  have hUle : ∫⁻ x in U, f x ≤ ∫⁻ x in U, ENNReal.ofReal (B₀ x ^ 2) :=
    lintegral_mono_ae ((ae_restrict_iff' hUo.measurableSet).2
      (h.mono fun x hx hxU => hsq (hx.1 hxU)))
  have hVle : ∫⁻ x in V, f x ≤ ∫⁻ x in V, (3 * ENNReal.ofReal (A₁ x ^ 2) +
      3 * ENNReal.ofReal (A₂ x ^ 2) + 3 * ENNReal.ofReal (A₃ x ^ 2)) :=
    lintegral_mono_ae ((ae_restrict_iff' hVm).2 (h.mono fun x hx hxV => h3 (hx.2.1 hxV)))
  have hVeq : ∫⁻ x in V, (3 * ENNReal.ofReal (A₁ x ^ 2) + 3 * ENNReal.ofReal (A₂ x ^ 2) +
      3 * ENNReal.ofReal (A₃ x ^ 2)) = 3 * (∫⁻ x in V, ENNReal.ofReal (A₁ x ^ 2)) +
        3 * (∫⁻ x in V, ENNReal.ofReal (A₂ x ^ 2)) + 3 * ∫⁻ x in V, ENNReal.ofReal (A₃ x ^ 2) := by
    rw [lintegral_add_right' _ (hA₃.const_mul 3), lintegral_add_right' _ (hA₂.const_mul 3),
      lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp),
      lintegral_const_mul' _ _ (by simp)]
  have hS0 : ∫⁻ x in S, f x = 0 :=
    (lintegral_congr_ae ((ae_restrict_iff' hSm).2
      (h.mono fun x hx hxS => by simp [hf, hx.2.2 hxS]))).trans lintegral_zero
  have hF0 : ∫⁻ x in frontier U, f x = 0 :=
    setLIntegral_measure_zero _ _ (Convex.addHaar_frontier volume hU)
  calc ∫⁻ x, f x = ∫⁻ x in univ, f x := (setLIntegral_univ f).symm
    _ ≤ ∫⁻ x in U ∪ V ∪ S ∪ frontier U, f x := lintegral_mono_set hcov'
    _ ≤ (∫⁻ x in U, f x) + (∫⁻ x in V, f x) + (∫⁻ x in S, f x) + ∫⁻ x in frontier U, f x :=
        (lintegral_union_le _ _ _).trans (add_le_add ((lintegral_union_le _ _ _).trans
          (add_le_add (lintegral_union_le _ _ _) le_rfl)) le_rfl)
    _ ≤ _ := by
        rw [hS0, hF0, add_zero, add_zero]
        exact add_le_add hUle (hVle.trans_eq hVeq)

theorem setLIntegral_sq_const_mul_le {c : ℝ} {X : Vec d → ℝ} {V T : Set (Vec d)} (hVT : V ⊆ T)
    {J : ℝ≥0∞} (hX : ∫⁻ x in T, ENNReal.ofReal (X x ^ 2) ≤ J) :
    ∫⁻ x in V, ENNReal.ofReal ((c * X x) ^ 2) ≤ ENNReal.ofReal (c ^ 2) * J := by
  simp_rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg c)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul' le_rfl ((lintegral_mono_set hVT).trans hX)

private theorem three_mul_le_h2 {c C' K : ℝ} (hK : 3 * c ^ 2 * C' ≤ K)
    {I Q : ℝ≥0∞} (hIQ : I ≤ Q) :
    3 * (ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal C' * I)) ≤ ENNReal.ofReal K * Q := by
  have e : 3 * (ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal C' * I)) =
      ENNReal.ofReal (3 * c ^ 2 * C') * I := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
    ring
  rw [e]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hK) hIQ

private theorem one_mul_le_h2 {K : ℝ} (hK : 1 ≤ K) {I Q : ℝ≥0∞} (hIQ : I ≤ Q) :
    I ≤ ENNReal.ofReal K * Q :=
  hIQ.trans (le_mul_of_one_le_left' (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hK))

private theorem sum4_le_h2 {K : ℝ} {Q t₁ t₂ t₃ t₄ : ℝ≥0∞} (h₁ : t₁ ≤ ENNReal.ofReal K * Q)
    (h₂ : t₂ ≤ ENNReal.ofReal K * Q) (h₃ : t₃ ≤ ENNReal.ofReal K * Q)
    (h₄ : t₄ ≤ ENNReal.ofReal K * Q) : t₁ + (t₂ + t₃ + t₄) ≤ ENNReal.ofReal (4 * K) * Q := by
  calc t₁ + (t₂ + t₃ + t₄) ≤ ENNReal.ofReal K * Q +
        (ENNReal.ofReal K * Q + ENNReal.ofReal K * Q + ENNReal.ofReal K * Q) :=
        add_le_add h₁ (add_le_add (add_le_add h₂ h₃) h₄)
    _ = ENNReal.ofReal (4 * K) * Q := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring

private theorem norm_le_sum_abs_single_h2 (L : Vec d →L[ℝ] ℝ) :
    ‖L‖ ≤ ∑ k, |L (Pi.single k 1)| := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun k _ => abs_nonneg _) fun v => ?_
  have hv : v = ∑ k, v k • (Pi.single k 1 : Vec d) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]
  calc ‖∑ k, v k * L (Pi.single k 1)‖ ≤ ∑ k, ‖v k * L (Pi.single k 1)‖ := norm_sum_le _ _
    _ ≤ ∑ k, |L (Pi.single k 1)| * ‖v‖ := Finset.sum_le_sum fun k _ => by
        rw [norm_mul, Real.norm_eq_abs (L _), mul_comm]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v k) (abs_nonneg _)
    _ = (∑ k, |L (Pi.single k 1)|) * ‖v‖ := (Finset.sum_mul _ _ _).symm

/-- The `L²(U)` quantity of the bound: `∫_U u² + ∫_U ‖Du‖² + ∫_U ‖D²u‖²`. Here `‖Du‖` and `‖D²u‖`
are operator norms (for the sup norm on `ℝ^d`), which are equivalent up to factors depending on `d`
to the coordinate norms of `proposition_B_14_H2_statement` (`w2pNorm`); the comparison used for
Proposition B.14 is `steinH2Energy_le_w2pNorm_sq` (`AppB/PropositionB14Convex.lean`). -/
def steinH2Energy (U : Set (Vec d)) (u : Vec d → ℝ) : ℝ≥0∞ :=
  (∫⁻ y in U, ENNReal.ofReal (u y ^ 2)) + (∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ u y‖ ^ 2)) +
    ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ (fderiv ℝ u) y‖ ^ 2)

/-- **Stein's extension of a smooth function is in `H²(ℝ^d)`** (plan row X4, step 4c): for the
cutoff `θ` of `exists_steinCutoff` there is `C` such that for every `u ∈ C²` with `u`, `Du`,
`D²u` bounded, `E = θ W` is in `W^{2,2}(ℝ^d)` with gradient `steinExtGrad` and second
derivatives `steinExtHess`, `E = u`, `DE = Du`, `D²E = D²u` on `U`, and the `L²` norms of `E`,
of `∂_k E` and of `∂_j ∂_k E` are bounded by `C ∫_U (u² + ‖Du‖² + ‖D²u‖²)`. -/
theorem exists_steinExt_isW2p (hU : Convex ℝ U) (hUo : IsOpen U) (hne : U.Nonempty)
    (hr : 0 < r) (ha : ball a r ⊆ U) {R₀ : ℝ} (hR : U ⊆ ball a R₀) {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ 2 θ) (hθ1 : EqOn θ 1 (closure U))
    (hθ0 : EqOn θ 0 {x | r / 16 ≤ euclideanInfDist U x}) (hθI : ∀ x, θ x ∈ Icc (0 : ℝ) 1)
    (hθs : HasCompactSupport θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : Vec d → ℝ, ContDiff ℝ 2 u → ∀ M₀ M₁ M : ℝ, (∀ y, |u y| ≤ M₀) →
      (∀ y, ‖fderiv ℝ u y‖ ≤ M₁) → (∀ y, ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ M) →
      IsW2p univ 2 (steinExt U a r θ u) (steinExtGrad U a r θ u) (steinExtHess U a r θ u) ∧
      (∀ x ∈ U, steinExt U a r θ u x = u x ∧
        steinExtGrad U a r θ u x = (fun k => fderiv ℝ u x (Pi.single k 1)) ∧
        ∀ k, steinExtHess U a r θ u k x =
          fun j => fderiv ℝ (fun y => fderiv ℝ u y (Pi.single k 1)) x (Pi.single j 1)) ∧
      ∫⁻ x, ENNReal.ofReal (steinExt U a r θ u x ^ 2) ≤
        ENNReal.ofReal C * steinH2Energy U u ∧
      (∀ k, ∫⁻ x, ENNReal.ofReal (steinExtGrad U a r θ u x k ^ 2) ≤
        ENNReal.ofReal C * steinH2Energy U u) ∧
      ∀ k j, ∫⁻ x, ENNReal.ofReal (steinExtHess U a r θ u k x j ^ 2) ≤
        ENNReal.ofReal C * steinH2Energy U u := by
  have hθd : Differentiable ℝ θ := hθ.differentiable (by norm_num)
  have hθI' : ∀ x, |θ x| ≤ 1 := fun x => abs_le.2 ⟨by linarith [(hθI x).1], (hθI x).2⟩
  obtain ⟨N₁, hN₁⟩ :=
    (hθ.continuous_fderiv (by norm_num)).bounded_above_of_compact_support (hθs.fderiv (𝕜 := ℝ))
  obtain ⟨N₂, hN₂⟩ := ((hθ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
    (by norm_num)).bounded_above_of_compact_support
    ((hθs.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  have hN10 : 0 ≤ N₁ := (norm_nonneg (fderiv ℝ θ a)).trans (hN₁ a)
  have hN20 : 0 ≤ N₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ θ) a)).trans (hN₂ a)
  obtain ⟨CW, hCW, hW2⟩ := exists_lintegral_steinRegion_sq_steinRaw_le (a := a) hU hUo hne hr ha hR
  obtain ⟨CD, hCD, hD2⟩ :=
    exists_lintegral_steinRegion_sq_fderiv_steinRaw_le (a := a) hU hUo hne hr ha hR
  obtain ⟨CB, hCB, hB2⟩ :=
    exists_lintegral_steinRegion_sq_steinHessBound_le (a := a) hU hUo hne hr ha hR
  set CH := steinHessConst d r R₀ with hCH
  set K := 1 + 3 * 1 ^ 2 * CW + 3 * 1 ^ 2 * CD + 3 * N₁ ^ 2 * CW + 3 * CH ^ 2 * CB +
    3 * (2 * N₁) ^ 2 * CD + 3 * N₂ ^ 2 * CW with hK
  have p1 : 0 ≤ 3 * 1 ^ 2 * CW := by positivity
  have p2 : 0 ≤ 3 * 1 ^ 2 * CD := by positivity
  have p3 : 0 ≤ 3 * N₁ ^ 2 * CW := by positivity
  have p4 : 0 ≤ 3 * CH ^ 2 * CB := by positivity
  have p5 : 0 ≤ 3 * (2 * N₁) ^ 2 * CD := by positivity
  have p6 : 0 ≤ 3 * N₂ ^ 2 * CW := by positivity
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  have c1 : 3 * 1 ^ 2 * CW ≤ K := by rw [hK]; linarith
  have c2 : 3 * 1 ^ 2 * CD ≤ K := by rw [hK]; linarith
  have c3 : 3 * N₁ ^ 2 * CW ≤ K := by rw [hK]; linarith
  have c4 : 3 * CH ^ 2 * CB ≤ K := by rw [hK]; linarith
  have c5 : 3 * (2 * N₁) ^ 2 * CD ≤ K := by rw [hK]; linarith
  have c6 : 3 * N₂ ^ 2 * CW ≤ K := by rw [hK]; linarith
  refine ⟨4 * K, by linarith, fun u hu M₀ M₁ M hM₀ hM₁ hM => ?_⟩
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  set E := steinExt U a r θ u with hEdef
  set W := steinRaw U a r u with hWdef
  set T := steinRegion U r
  set V : Set (Vec d) := {x | x ∉ closure U ∧ euclideanInfDist U x < r / 8} with hVdef
  set S : Set (Vec d) := {x | r / 16 < euclideanInfDist U x} with hSdef
  have hVo : IsOpen V := isClosed_closure.isOpen_compl.inter
    (isOpen_lt (continuous_euclideanInfDist U) continuous_const)
  have hSo : IsOpen S := isOpen_lt continuous_const (continuous_euclideanInfDist U)
  have hVT : V ⊆ T := fun x hx => ⟨hx.1, hx.2.le⟩
  have hcov : ∀ x, x ∈ U ∨ x ∈ V ∨ x ∈ S ∨ x ∈ frontier U := fun x => by
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    by_cases hxc : x ∈ closure U
    · refine Or.inr (Or.inr (Or.inr ?_))
      rw [frontier, hUo.interior_eq]
      exact ⟨hxc, hxU⟩
    by_cases hδ : euclideanInfDist U x < r / 8
    · exact Or.inr (Or.inl ⟨hxc, hδ⟩)
    · exact Or.inr (Or.inr (Or.inl (show r / 16 < euclideanInfDist U x by
        linarith [not_lt.1 hδ])))
  set I0 := ∫⁻ y in U, ENNReal.ofReal (u y ^ 2)
  set I1 := ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ u y‖ ^ 2)
  set I2 := ∫⁻ y in U, ENNReal.ofReal (‖fderiv ℝ (fderiv ℝ u) y‖ ^ 2)
  have hQ : steinH2Energy U u = I0 + I1 + I2 := rfl
  have hI0 : I0 ≤ steinH2Energy U u := hQ ▸ le_self_add.trans le_self_add
  have hI1 : I1 ≤ steinH2Energy U u := hQ ▸ le_add_self.trans le_self_add
  have hI2 : I2 ≤ steinH2Energy U u := hQ ▸ le_add_self
  have hTW : ∫⁻ x in T, ENNReal.ofReal (|W x| ^ 2) ≤ ENNReal.ofReal CW * I0 := by
    simp_rw [sq_abs]
    exact hW2 u hu.continuous.aestronglyMeasurable
  have hTD : ∫⁻ x in T, ENNReal.ofReal (‖fderiv ℝ W x‖ ^ 2) ≤ ENNReal.ofReal CD * I1 :=
    hD2 u hu1 M₁ hM₁
  have hWc : ContinuousOn W V := fun x hx =>
    (hasFDerivAt_steinRaw (a := a) (r := r) hU hne hu1 hM₁ hx.1).continuousAt.continuousWithinAt
  have hWm : AEMeasurable W (volume.restrict V) := hWc.aemeasurable hVo.measurableSet
  have mW : ∀ c : ℝ, AEMeasurable (fun x => ENNReal.ofReal ((c * |W x|) ^ 2))
      (volume.restrict V) := fun c => by
    have e : (fun x => ENNReal.ofReal ((c * |W x|) ^ 2)) =
        fun x => ENNReal.ofReal ((c * W x) ^ 2) := funext fun x => by
      rw [mul_pow, mul_pow, sq_abs]
    rw [e]
    exact ((hWm.const_mul c).pow_const 2).ennreal_ofReal
  have mD : ∀ c : ℝ, AEMeasurable (fun x => ENNReal.ofReal ((c * ‖fderiv ℝ W x‖) ^ 2))
      (volume.restrict V) := fun c =>
    ((((measurable_fderiv ℝ W).norm.const_mul c).pow_const 2).ennreal_ofReal).aemeasurable
  have m0 : AEMeasurable (fun _ : Vec d => ENNReal.ofReal ((0 : ℝ) ^ 2)) (volume.restrict V) :=
    aemeasurable_const
  -- values outside `Ū`
  have hEV : ∀ x ∈ V, E x = θ x * W x := fun x hx => by
    simp [hEdef, steinExt, steinGlue, hx.1, hWdef]
  have hDV : ∀ x ∈ V, ∀ v, steinExtDeriv U a r θ u x v =
      θ x * fderiv ℝ W x v + W x * fderiv ℝ θ x v := fun x hx v => by
    simp only [steinExtDeriv, add_apply, smul_apply,
      smul_eq_mul, steinGlueDeriv, steinGlue, hx.1, ↓reduceIte, hWdef]
  have hS0 : ∀ x ∈ S, θ =ᶠ[𝓝 x] 0 := fun x hx => eventuallyEq_zero_of_lt hθ0 hx
  -- the Lipschitz components of the gradient
  obtain ⟨LL, hLL⟩ := exists_abs_steinExtDeriv_sub_le (a := a) hU hne hr hR hu hθ hθ0 hθI'
    hM₀ hM₁ hM hN₁ hN₂
  have hFL : ∀ k, LipschitzWith (Real.toNNReal LL) fun x => steinExtGrad U a r θ u x k :=
    fun k => LipschitzWith.of_dist_le' fun x y => by
      rw [Real.dist_eq, dist_eq_norm]
      exact hLL _ (norm_single_le_one_h2 k) y x
  have hE : ∀ x, HasFDerivAt E (steinExtDeriv U a r θ u x) x := fun x =>
    hasFDerivAt_steinExt hU hne hr hR hu hθd hM₁ hM x
  have hsupp : ∀ x, x ∉ tsupport θ → θ =ᶠ[𝓝 x] 0 := fun x hx =>
    notMem_tsupport_iff_eventuallyEq.1 hx
  have hgradc : Continuous (steinExtGrad U a r θ u) :=
    continuous_pi fun k => (hFL k).continuous
  have hgrads : HasCompactSupport (steinExtGrad U a r θ u) :=
    HasCompactSupport.intro hθs fun x hx => funext fun k => by
      show steinExtDeriv U a r θ u x (Pi.single k 1) = 0
      rw [(steinExt_eq_zero_of_eventually (U := U) (a := a) (r := r) (u := u) (hsupp x hx)).2]
      rfl
  obtain ⟨Bg, hBg⟩ := hgradc.bounded_above_of_compact_support hgrads
  have hEL : LipschitzWith (Real.toNNReal (d * Bg)) E := by
    refine lipschitzWith_of_nnnorm_fderiv_le (fun x => (hE x).differentiableAt) fun x => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, (hE x).fderiv]
    refine ((norm_le_sum_abs_single_h2 _).trans ?_).trans (Real.le_coe_toNNReal _)
    calc ∑ k, |steinExtDeriv U a r θ u x (Pi.single k 1)| ≤ ∑ _k : Fin d, Bg :=
          Finset.sum_le_sum fun k _ => by
            have h1 := norm_le_pi_norm (steinExtGrad U a r θ u x) k
            rw [Real.norm_eq_abs] at h1
            exact h1.trans (hBg x)
      _ = d * Bg := by simp
  have hgradE : lineDerivGradient E = steinExtGrad U a r θ u :=
    funext fun x => funext fun k => ((hE x).hasLineDerivAt _).lineDeriv
  have hHess0 : ∀ k x, x ∉ tsupport θ → steinExtHess U a r θ u k x = 0 := fun k x hx =>
    funext fun j => by
      have h0 : HasFDerivAt (fun y => steinExtGrad U a r θ u y k) (0 : Vec d →L[ℝ] ℝ) x :=
        (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq
          (steinExtDeriv_eventuallyEq_zero (hsupp x hx) (Pi.single k 1))
      show lineDeriv ℝ (fun y => steinExtGrad U a r θ u y k) x (Pi.single j 1) = 0
      rw [(h0.hasLineDerivAt _).lineDeriv]
      rfl
  have hHessLp : ∀ k, MemLp (steinExtHess U a r θ u k) 2 volume := fun k => by
    have hm : Measurable (steinExtHess U a r θ u k) :=
      measurable_pi_iff.2 fun j =>
        measurable_lineDeriv (𝕜 := ℝ) (v := (Pi.single j 1 : Vec d)) (hFL k).continuous
    have hb : ∀ x, ‖steinExtHess U a r θ u k x‖ ≤ Real.toNNReal LL := fun x =>
      (pi_norm_le_iff_of_nonneg NNReal.zero_le_coe).2 fun j =>
        (norm_lineDeriv_le_of_lipschitz ℝ (hFL k)).trans
          (mul_le_of_le_one_right NNReal.zero_le_coe (norm_single_le_one_h2 j))
    exact (memLp_top_of_bound hm.aestronglyMeasurable _
      (Eventually.of_forall hb)).mono_exponent_of_measure_support_ne_top
      (hHess0 k) (IsCompact.measure_lt_top hθs).ne le_top
  -- the identification on `U`
  have hHU : ∀ x ∈ U, ∀ k, steinExtHess U a r θ u k x =
      fun j => fderiv ℝ (fun y => fderiv ℝ u y (Pi.single k 1)) x (Pi.single j 1) :=
    fun x hx k => funext fun j => by
      have he : (fun y => steinExtGrad U a r θ u y k) =ᶠ[𝓝 x]
          fun y => fderiv ℝ u y (Pi.single k 1) :=
        Filter.eventually_of_mem (hUo.mem_nhds hx) fun y hy => by
          show steinExtDeriv U a r θ u y (Pi.single k 1) = _
          rw [(steinExt_eq_of_mem (a := a) (r := r) hUo hθ1 hy).2]
      have hd : HasFDerivAt (fun y => fderiv ℝ u y (Pi.single k 1))
          (fderiv ℝ (fun y => fderiv ℝ u y (Pi.single k 1)) x) x :=
        ((contDiff_fderiv_apply hu _).differentiable one_ne_zero x).hasFDerivAt
      exact ((hd.congr_of_eventuallyEq he).hasLineDerivAt _).lineDeriv
  refine ⟨⟨⟨?_, ?_, ?_⟩, fun k => ⟨?_, ?_, ?_⟩⟩, fun x hx => ⟨?_, ?_, hHU x hx⟩, ?_, ?_, ?_⟩
  · rw [Measure.restrict_univ]
    exact hEL.continuous.memLp_of_hasCompactSupport (HasCompactSupport.intro hθs fun x hx =>
      (steinExt_eq_zero_of_eventually (U := U) (a := a) (r := r) (u := u) (hsupp x hx)).1)
  · rw [Measure.restrict_univ]
    exact hgradc.memLp_of_hasCompactSupport hgrads
  · rw [← hgradE]
    exact LipschitzWith.hasWeakGradient_lineDerivGradient hEL univ
  · rw [Measure.restrict_univ]
    exact (hFL k).continuous.memLp_of_hasCompactSupport (HasCompactSupport.intro hθs
      fun x hx => congrFun (show steinExtGrad U a r θ u x = 0 by
        funext k'
        show steinExtDeriv U a r θ u x (Pi.single k' 1) = 0
        rw [(steinExt_eq_zero_of_eventually (U := U) (a := a) (r := r) (u := u)
          (hsupp x hx)).2]
        rfl) k)
  · rw [Measure.restrict_univ]
    exact hHessLp k
  · exact LipschitzWith.hasWeakGradient_lineDerivGradient (hFL k) univ
  · exact (steinExt_eq_of_mem (a := a) (r := r) hUo hθ1 hx).1
  · funext k
    show steinExtDeriv U a r θ u x (Pi.single k 1) = _
    rw [(steinExt_eq_of_mem (a := a) (r := r) hUo hθ1 hx).2]
  · -- `∫ E²`
    have h := lintegral_sq_le_of_regions (g := E) (B₀ := fun x => |u x|)
      (A₁ := fun _ => 0) (A₂ := fun _ => 0) (A₃ := fun x => 1 * |W x|) hU hUo hcov
      hVo.measurableSet hSo.measurableSet (Eventually.of_forall fun x => ⟨fun hx => by
        rw [hEdef, (steinExt_eq_of_mem (a := a) (r := r) hUo hθ1 hx).1], fun hx => by
        show |E x| ≤ 0 + 0 + 1 * |W x|
        rw [hEV x hx, abs_mul, zero_add, zero_add]
        exact mul_le_mul_of_nonneg_right (hθI' x) (abs_nonneg _), fun hx =>
        (steinExt_eq_zero_of_eventually (U := U) (a := a) (r := r) (u := u) (hS0 x hx)).1⟩)
      m0 (mW 1)
    have hI0' : ∫⁻ x in U, ENNReal.ofReal (|u x| ^ 2) ≤ steinH2Energy U u := by
      simp_rw [sq_abs]
      exact hI0
    exact h.trans (sum4_le_h2 (one_mul_le_h2 hK1 hI0') (by simp) (by simp)
      ((mul_le_mul' le_rfl (setLIntegral_sq_const_mul_le hVT hTW)).trans
        (three_mul_le_h2 c1 hI0)))
  · intro k
    have h := lintegral_sq_le_of_regions (g := fun x => steinExtGrad U a r θ u x k)
      (B₀ := fun x => ‖fderiv ℝ u x‖) (A₁ := fun _ => 0)
      (A₂ := fun x => 1 * ‖fderiv ℝ W x‖) (A₃ := fun x => N₁ * |W x|) hU hUo hcov
      hVo.measurableSet hSo.measurableSet (Eventually.of_forall fun x => ⟨fun hx => by
        show |steinExtDeriv U a r θ u x (Pi.single k 1)| ≤ _
        rw [(steinExt_eq_of_mem (a := a) (r := r) hUo hθ1 hx).2]
        exact abs_apply_le_norm_h2 _ (norm_single_le_one_h2 k), fun hx => by
        show |steinExtDeriv U a r θ u x (Pi.single k 1)| ≤ 0 + 1 * ‖fderiv ℝ W x‖ + N₁ * |W x|
        rw [hDV x hx, zero_add, one_mul]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hθI' x)).trans
            (abs_apply_le_norm_h2 _ (norm_single_le_one_h2 k))
        · rw [abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right ((abs_apply_le_norm_h2 _
            (norm_single_le_one_h2 k)).trans (hN₁ x)) (abs_nonneg _), fun hx => by
        show steinExtDeriv U a r θ u x (Pi.single k 1) = 0
        rw [(steinExt_eq_zero_of_eventually (U := U) (a := a) (r := r) (u := u)
          (hS0 x hx)).2]
        rfl⟩)
      (mD 1) (mW N₁)
    exact h.trans (sum4_le_h2 (one_mul_le_h2 hK1 hI1) (by simp)
      ((mul_le_mul' le_rfl (setLIntegral_sq_const_mul_le hVT hTD)).trans
        (three_mul_le_h2 c2 hI1))
      ((mul_le_mul' le_rfl (setLIntegral_sq_const_mul_le hVT hTW)).trans
        (three_mul_le_h2 c3 hI0)))
  · intro k j
    have hae := ae_abs_lineDeriv_steinExtDeriv_le (a := a) hU hUo hne hr hR hu hθ hθ1 hθ0 hθI'
      hM₁ hM hN₁ hN₂ (norm_single_le_one_h2 k) (norm_single_le_one_h2 j)
    have h := lintegral_sq_le_of_regions (g := fun x => steinExtHess U a r θ u k x j)
      (B₀ := fun x => ‖fderiv ℝ (fderiv ℝ u) x‖)
      (A₁ := fun x => CH * steinHessBound U a r u (Pi.single k 1) x)
      (A₂ := fun x => 2 * N₁ * ‖fderiv ℝ W x‖) (A₃ := fun x => N₂ * |W x|) hU hUo hcov
      hVo.measurableSet hSo.measurableSet (hae.mono fun x hx =>
        ⟨hx.1, fun hxV => hx.2.1 hxV.1 hxV.2, hx.2.2⟩) (mD (2 * N₁)) (mW N₂)
    exact h.trans (sum4_le_h2 (one_mul_le_h2 hK1 hI2)
      ((mul_le_mul' le_rfl (setLIntegral_sq_const_mul_le hVT (hB2 u hu _
        (norm_single_le_one_h2 k)))).trans (three_mul_le_h2 c4 hI2))
      ((mul_le_mul' le_rfl (setLIntegral_sq_const_mul_le hVT hTD)).trans
        (three_mul_le_h2 c5 hI1))
      ((mul_le_mul' le_rfl (setLIntegral_sq_const_mul_le hVT hTW)).trans
        (three_mul_le_h2 c6 hI0)))

end QSH
