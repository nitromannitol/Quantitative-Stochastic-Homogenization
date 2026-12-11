import QuantitativeStochasticHomogenization.Ch07.Sec02.UtildeDomain
import QuantitativeStochasticHomogenization.Ch07.Sec02.TransversalSphere
import QuantitativeStochasticHomogenization.Ch07.Sec02.SmoothMax
import QuantitativeStochasticHomogenization.Ch07.Sec02.LevelSetC1Gamma
import QuantitativeStochasticHomogenization.Ch07.Sec02.Statements

/-!
# The domain `Ũ` of Lemma 7.15: the existence statement

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Lemma 7.15, the choice of the domain `Ũ` (AKM.txt 18109–18113). Filled gap
(AKM.txt 18109–18113): the print gives no construction of `Ũ`. This module assembles the
construction (route §2.4-2.5) and proves `lemma715Domain_exists_statement` (`Statements.lean`).

* The push-in `G` of `PushIn.lean` (row U4), with the smooth level set `S`.
* The cut (row U5, `exists_transversal_sphere`): the unit normal `n = ∇ρ_ε / |∇ρ_ε|` is
  differentiable near `S` (`differentiableAt_unitNormal`), so there is a centre `c`, `|c| < 1/64`,
  such that the sphere `∂B_{27/32}(c)` meets `S` at an angle `θ₀ > 0` (`exists_sphere`).
* The angle near `T = S ∩ ∂B_{27/32}(c)`: by compactness, there is `ε₀ > 0` such that every point
  of `Ū ∩ B̄_1` with `|G|, |ψ| < 2ε₀`, `ψ = |x - c|² - (27/32)²`, lies in an open set around `T`
  where the angle bound still holds (`exists_eps`, `AngleNbhd`).
* The smooth maximum (row U6): `H = smax_η(G, ψ)` with `η = min(1/32, ε₀)` (`Hfun`). Its
  properties: `{H < 0} ⊆ U ∩ B_{55/64}`, `{H < 0} = U` on `B_{25/32}`, and `∇H ≠ 0` at the boundary
  points of `{H < 0}` (`gradient_Hfun_ne_zero`). The case analysis is that of
  `gradient_smoothMax_ne_zero`, with `∇ψ ≠ 0` needed only where `ψ = 0`
  (`gradient_smoothMax_ne_zero'`, the bridge lemma).
* The charts (row U7, `exists_levelSet_oneSidedChart`), with `H` `C^{1,γ}` near every point
  (`isCkAlphaOn_one_comp`: a smooth function after a `C^{1,γ}` one).
* The assembly (row U8, `UtildeDomain.isUtildeDomain_of_level`) and the statement
  (`lemma715Domain_exists`). In dimension `0`, `Ũ = U`.

Euclidean balls are `originBall`/`ball`. `Metric.ball` on `Vec d` (a sup-norm cube) appears only
as an auxiliary convex neighbourhood in `exists_isCkAlphaOn_Hfun`.
-/

open Set Filter MeasureTheory
open scoped NNReal Topology

noncomputable section

namespace QSH

namespace UtildeDomainMain

variable {d : ℕ}

/-! ## Euclidean facts -/

theorem dot_smul_left (t : ℝ) (u v : Vec d) : dot (t • u) v = t * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem dot_smul_right (t : ℝ) (u v : Vec d) : dot u (t • v) = t * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem continuous_dot {X : Type*} [TopologicalSpace X] {f g : X → Vec d} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => dot (f x) (g x) := by
  unfold dot
  exact continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp hf).mul ((continuous_apply k).comp hg)

/-- `|x| ≤ |c| + |x - c|`. -/
theorem norm_le_add_sub (x c : Vec d) :
    euclideanNorm x ≤ euclideanNorm c + euclideanNorm (x - c) := by
  have h := PushIn.euclidean_triangle c (x - c)
  have e : c + (x - c) = x := by abel
  rwa [e] at h

/-- `|x - c| ≤ |x| + |c|`. -/
theorem norm_sub_le_add (x c : Vec d) :
    euclideanNorm (x - c) ≤ euclideanNorm x + euclideanNorm c := by
  have h := PushIn.euclidean_triangle x (-c)
  rwa [← sub_eq_add_neg, PushIn.euclidean_norm_neg] at h

theorem ne_zero_of_lt_euclideanNorm {v : Vec d} {a : ℝ} (h : a < euclideanNorm v) (ha : 0 ≤ a) :
    v ≠ 0 := by
  rintro rfl
  have h0 : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
  linarith

/-! ## The function `ψ(x) = |x - c|² - r²` -/

/-- `ψ(x) = |x - c|² - r²`, negative exactly in `B_r(c)`. -/
def psi (c : Vec d) (r : ℝ) (x : Vec d) : ℝ := euclideanSq (x - c) - r ^ 2

theorem contDiff_psi (c : Vec d) (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (psi c r) := by
  show ContDiff ℝ (⊤ : ℕ∞) fun x => euclideanSq (x - c) - r ^ 2
  exact (PushIn.contDiff_euclideanSq.comp (contDiff_id.sub contDiff_const)).sub contDiff_const

theorem hasFDerivAt_psi (c : Vec d) (r : ℝ) (x : Vec d) :
    HasFDerivAt (psi c r)
      (∑ k, (2 * (x k - c k)) • (ContinuousLinearMap.proj k : Vec d →L[ℝ] ℝ)) x := by
  have hk : ∀ k : Fin d, HasFDerivAt (fun y : Vec d => (y k - c k) * (y k - c k))
      ((2 * (x k - c k)) • (ContinuousLinearMap.proj k : Vec d →L[ℝ] ℝ)) x := by
    intro k
    have h1 : HasFDerivAt (fun y : Vec d => y k - c k)
        (ContinuousLinearMap.proj k : Vec d →L[ℝ] ℝ) x :=
      (ContinuousLinearMap.proj k : Vec d →L[ℝ] ℝ).hasFDerivAt.sub_const (c k)
    convert h1.mul h1 using 1
    ext v
    simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul]
    ring
  have hs := (HasFDerivAt.sum (u := Finset.univ) fun k _ => hk k).sub_const (r ^ 2)
  have e : psi c r = fun y => (∑ k, fun y : Vec d => (y k - c k) * (y k - c k)) y - r ^ 2 := by
    funext y
    simp only [psi, euclideanSq, dot, Finset.sum_apply, Pi.sub_apply]
  rw [e]
  exact hs

/-- `∇ψ(x) = 2 (x - c)`. -/
theorem gradient_psi (c : Vec d) (r : ℝ) (x : Vec d) :
    gradient (psi c r) x = (2 : ℝ) • (x - c) := by
  funext i
  simp [gradient, coordinateDerivative, (hasFDerivAt_psi c r x).fderiv, unitVector,
    Pi.single_apply]

theorem euclideanNorm_gradient_psi (c x : Vec d) (r : ℝ) :
    euclideanNorm (gradient (psi c r) x) = 2 * euclideanNorm (x - c) := by
  rw [gradient_psi, DefiningFunction.euclideanNorm_smul, abs_two]

theorem euclideanNorm_sub_of_psi_eq_zero {c x : Vec d} {r : ℝ} (hr : 0 ≤ r)
    (h : psi c r x = 0) : euclideanNorm (x - c) = r := by
  have h' : euclideanSq (x - c) = r ^ 2 := by unfold psi at h; linarith
  rw [euclideanNorm, h', Real.sqrt_sq hr]

theorem euclideanNorm_sub_lt_of_psi_neg {c x : Vec d} {r : ℝ} (hr : 0 < r)
    (h : psi c r x < 0) : euclideanNorm (x - c) < r := by
  have h' : euclideanSq (x - c) < r ^ 2 := by unfold psi at h; linarith
  exact (Real.sqrt_lt' hr).2 h'

/-- On `B̄_{25/32}`, `ψ < -315/4096` (for `|c| < 1/64`). -/
theorem psi_lt_of_norm_le {c x : Vec d} (hc : euclideanNorm c < 1 / 64)
    (hx : euclideanNorm x ≤ 25 / 32) : psi c (27 / 32) x < -(315 / 4096) := by
  have h1 := norm_sub_le_add x c
  have h0 := PushIn.euclidean_norm_nonneg (x - c)
  have h2 : euclideanNorm (x - c) < 51 / 64 := by linarith
  rw [psi, PushIn.euclideanSq_eq_sq]
  nlinarith

/-! ## A smooth function after a `C^{1,γ}` function -/

/-- **`m ∘ f` is `C^{1,α}`** on an open, convex, bounded set where `f` is, for `m` of class `C²`:
`(m ∘ f)' = m'(f) f'`, a product of bounded Hölder functions (`m'` is Lipschitz on the bounded
range of `f`). -/
theorem isCkAlphaOn_one_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℝ → ℝ} (hm : ContDiff ℝ 2 m) {f : E → ℝ} {α : ℝ≥0} {s : Set E} (hs : IsOpen s)
    (hsc : Convex ℝ s) (hsb : Bornology.IsBounded s) (hα : α ≤ 1) (hf : IsCkAlphaOn 1 α f s) :
    IsCkAlphaOn 1 α (fun x => m (f x)) s := by
  obtain ⟨Cf, hfC⟩ := HolderCalculus.exists_holderOnWith_of_isCkAlphaOn_one hs hsc hsb hα hf
  rw [HolderCalculus.isCkAlphaOn_one_iff] at hf ⊢
  obtain ⟨hf1, Cf', hf'⟩ := hf
  obtain ⟨M, hM⟩ := HolderCalculus.exists_norm_le_of_holderOnWith hfC hsb
  obtain ⟨Mf', hMf'⟩ := HolderCalculus.exists_norm_le_of_holderOnWith hf' hsb
  have hm1 : ContDiff ℝ 1 m := hm.of_le one_le_two
  have hk1 : ContDiff ℝ 1 fun t => fderiv ℝ m t 1 :=
    (hm.fderiv_right one_add_one_eq_two.le).clm_apply contDiff_const
  have hKc : IsCompact (Metric.closedBall (0 : ℝ) M) := isCompact_closedBall 0 M
  obtain ⟨Lk, hLk⟩ :=
    hk1.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 M) hKc
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn hk1.continuous.continuousOn
  have hmaps : MapsTo f s (Metric.closedBall (0 : ℝ) M) := fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hM x hx
  have hkf := HolderCalculus.holderOnWith_lipschitz_comp hLk hfC hmaps
  have hkb : ∀ x ∈ s, ‖((fun t => fderiv ℝ m t 1) ∘ f) x‖ ≤ B.toNNReal := fun x hx =>
    (hB _ (hmaps hx)).trans (Real.le_coe_toNNReal B)
  have hprod := HolderCalculus.holderOnWith_smul hkf hf' hkb hMf'
  refine ⟨hm1.comp_contDiffOn hf1, _, (HolderCalculus.holderOnWith_congr ?_).2 hprod⟩
  intro x hx
  have hfd := HolderCalculus.differentiableAt_of_contDiffOn_one hs hf1 hx
  have hch :=
    ((hm1.differentiable one_ne_zero (f x)).hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
  show fderiv ℝ (fun x => m (f x)) x = fderiv ℝ m (f x) 1 • fderiv ℝ f x
  rw [show (fun x => m (f x)) = m ∘ f from rfl, hch]
  ext v
  have h := (fderiv ℝ m (f x)).map_smul (fderiv ℝ f x v) (1 : ℝ)
  simp only [smul_eq_mul, mul_one] at h
  rw [ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul, h]
  ring

/-! ## The unit normal of the smooth level set -/

/-- The unit normal `∇f / |∇f|`. -/
def unitNormal (f : Vec d → ℝ) (x : Vec d) : Vec d :=
  (euclideanNorm (gradient f x))⁻¹ • gradient f x

theorem differentiable_gradient {f : Vec d → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (gradient f) := by
  have h1 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right one_add_one_eq_two.le).differentiable one_ne_zero
  intro x
  exact differentiableAt_pi.2 fun k => (h1 x).clm_apply (differentiableAt_const _)

theorem differentiableAt_euclideanNorm {v : Vec d} (hv : euclideanNorm v ≠ 0) :
    DifferentiableAt ℝ (euclideanNorm : Vec d → ℝ) v := by
  have hsq : euclideanSq v ≠ 0 := fun h => hv (by rw [euclideanNorm, h, Real.sqrt_zero])
  exact (((PushIn.contDiff_one_of_smooth PushIn.contDiff_euclideanSq).differentiable
    one_ne_zero) v).sqrt hsq

theorem differentiableAt_unitNormal {f : Vec d → ℝ} (hf : ContDiff ℝ 2 f) {p : Vec d}
    (hp : euclideanNorm (gradient f p) ≠ 0) : DifferentiableAt ℝ (unitNormal f) p := by
  have hg := differentiable_gradient hf p
  have hn : DifferentiableAt ℝ (fun x => euclideanNorm (gradient f x)) p :=
    (differentiableAt_euclideanNorm hp).comp p hg
  exact (hn.inv hp).smul hg

theorem euclideanSq_unitNormal {f : Vec d → ℝ} {p : Vec d}
    (hp : euclideanNorm (gradient f p) ≠ 0) : euclideanSq (unitNormal f p) = 1 := by
  have h0 : 0 ≤ euclideanNorm (gradient f p) := PushIn.euclidean_norm_nonneg _
  rw [PushIn.euclideanSq_eq_sq, unitNormal, DefiningFunction.euclideanNorm_smul,
    abs_of_nonneg (inv_nonneg.2 h0), inv_mul_cancel₀ hp, one_pow]

/-! ## The smooth maximum: the gradient away from zero -/

/-- **The case analysis of (iii)**, as `gradient_smoothMax_ne_zero` (`SmoothMax.lean`), with
`∇g(x) ≠ 0` needed only when `g(x) = 0`: where `f - g < -η/2`, `smax_η(f, g) = g` near `x`, so
`g(x) = 0` there. In the construction `g = ψ`, whose gradient vanishes at the centre `c`. -/
theorem gradient_smoothMax_ne_zero' {η : ℝ} {m : ℝ → ℝ} (hm : IsSmoothAbs η m)
    {f g : Vec d → ℝ} {x : Vec d} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hH : smoothMax m (f x) (g x) = 0) (hf0 : f x = 0 → gradient f x ≠ 0)
    (hg0 : g x = 0 → gradient g x ≠ 0) {m₀ θ : ℝ} (hm₀ : 0 < m₀) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hangle : |f x - g x| ≤ η / 2 →
      m₀ ≤ euclideanNorm (gradient f x) ∧ m₀ ≤ euclideanNorm (gradient g x) ∧
        -(1 - θ) * (euclideanNorm (gradient f x) * euclideanNorm (gradient g x)) ≤
          dot (gradient f x) (gradient g x)) :
    gradient (fun y => smoothMax m (f y) (g y)) x ≠ 0 := by
  rw [gradient_smoothMax hm hf hg]
  rcases lt_or_ge (η / 2) (f x - g x) with h1 | h1
  · have hw : smoothMaxWeight m (f x) (g x) = 1 := smoothMaxWeight_eq_one hm h1
    have hfx : f x = 0 := by
      rw [← smoothMax_eq_left hm (a := f x) (b := g x) (by linarith)]
      exact hH
    rw [hw, sub_self, zero_smul, add_zero, one_smul]
    exact hf0 hfx
  rcases lt_or_ge (f x - g x) (-(η / 2)) with h2 | h2
  · have hw : smoothMaxWeight m (f x) (g x) = 0 := smoothMaxWeight_eq_zero hm h2
    have hgx : g x = 0 := by
      rw [← smoothMax_eq_right hm (a := f x) (b := g x) (by linarith)]
      exact hH
    rw [hw, zero_smul, zero_add, sub_zero, one_smul]
    exact hg0 hgx
  · obtain ⟨ha, hb, hab⟩ := hangle (abs_le.2 ⟨by linarith, h1⟩)
    exact convexComb_ne_zero (smoothMaxWeight_nonneg hm _ _) (smoothMaxWeight_le_one hm _ _)
      hθ0 hθ1 hm₀ ha hb hab

/-! ## The construction -/

section Construction

variable {U : Set (Vec d)} {γ : ℝ≥0} (P : PushIn.PushInData U γ)

theorem tau_lt_quarter : P.τ < 1 / 4 := by
  have h1 := P.small
  have h2 := mul_nonneg P.A_nonneg (show 0 ≤ P.s + P.τ by linarith [P.τ_pos, P.two_τ_lt_s])
  linarith

/-- `∇G = ∇ρ_ε` on `|x| > 13/16`, where `G = ρ_ε + s`. -/
theorem gradient_G_eq {x : Vec d} (hx : 13 / 16 < euclideanNorm x) :
    gradient P.G x = gradient P.ρε x := by
  have hev : P.G =ᶠ[𝓝 x] fun y => P.ρε y + P.s := by
    filter_upwards [(isOpen_lt continuous_const C1GammaBall.continuous_euclideanNorm).mem_nhds
      hx] with y hy
    exact P.G_eq_add (show 13 / 16 < euclideanNorm y from hy).le
  funext k
  simp only [gradient, coordinateDerivative, hev.fderiv_eq, fderiv_add_const]

/-- **The cut (row U5).** A centre `c`, `|c| < 1/64`, and an angle `θ₀ > 0` such that at every
point `p` of `S ∩ ∂B_{27/32}(c)`, `∇ρ_ε(p) · (p - c) ≥ -(1 - 2θ₀) (27/32) |∇ρ_ε(p)|`. -/
theorem exists_sphere : ∃ c : Vec d, euclideanNorm c < 1 / 64 ∧ ∃ θ₀ : ℝ, 0 < θ₀ ∧
    ∀ p ∈ P.S, euclideanSq (p - c) = (27 / 32) ^ 2 →
      -((1 - 2 * θ₀) * (27 / 32) * euclideanNorm (gradient P.ρε p)) ≤
        dot (gradient P.ρε p) (p - c) := by
  have hτ := tau_lt_quarter P
  have hpos : ∀ p ∈ P.S, 1 / 4 < euclideanNorm (gradient P.ρε p) := fun p hp => by
    have := P.lt_gradient_ρε_of_mem_S hp
    linarith
  have hne : ∀ p ∈ P.S, euclideanNorm (gradient P.ρε p) ≠ 0 := fun p hp =>
    (lt_trans (by norm_num) (hpos p hp)).ne'
  have h2 : ContDiff ℝ 2 P.ρε := PushIn.contDiff_two_of_smooth P.smooth
  obtain ⟨c, hc, θ₀, hθ₀, hT⟩ := exists_transversal_sphere (r := 27 / 32)
    (n := unitNormal P.ρε) (by norm_num) P.isCompact_S P.volume_S
    (fun p hp => (differentiableAt_unitNormal h2 (hne p hp)).differentiableWithinAt)
    (fun p hp => euclideanSq_unitNormal (hne p hp))
  refine ⟨c, hc, θ₀, hθ₀, fun p hp hpr => ?_⟩
  have h := hT p hp hpr
  have ha0 : 0 < euclideanNorm (gradient P.ρε p) := lt_trans (by norm_num) (hpos p hp)
  rw [unitNormal, dot_smul_left] at h
  have h' := (abs_le.1 h).1
  have hkey : dot (gradient P.ρε p) (p - c) = euclideanNorm (gradient P.ρε p) *
      ((euclideanNorm (gradient P.ρε p))⁻¹ * dot (gradient P.ρε p) (p - c)) := by
    rw [← mul_assoc, mul_inv_cancel₀ ha0.ne', one_mul]
  rw [hkey]
  have := mul_le_mul_of_nonneg_left h' ha0.le
  linarith

/-- The angle function `∇f(x) · (x - c) + (1 - θ) |∇f(x)| |x - c|`. -/
def angleFn (f : Vec d → ℝ) (c : Vec d) (θ : ℝ) (x : Vec d) : ℝ :=
  dot (gradient f x) (x - c) + (1 - θ) * (euclideanNorm (gradient f x) * euclideanNorm (x - c))

/-- The points of `Ū ∩ B̄_1` with `|G|, |ψ| < 2ε₀` lie where `|x| > 13/16`, `|∇ρ_ε| > 1/4` and the
angle function is positive. -/
def AngleNbhd (c : Vec d) (θ ε₀ : ℝ) : Prop :=
  ∀ x ∈ closure U, euclideanNorm x ≤ 1 → |P.G x| < 2 * ε₀ → |psi c (27 / 32) x| < 2 * ε₀ →
    13 / 16 < euclideanNorm x ∧ 1 / 4 < euclideanNorm (gradient P.ρε x) ∧
      0 < angleFn P.ρε c θ x

/-- **The angle near `T` (route §2.4, by compactness).** The open set `O'` where `|x| > 13/16`,
`|∇ρ_ε| > 1/4` and the angle function (with `θ ≤ θ₀`) is positive contains
`T = S ∩ ∂B_{27/32}(c)`, and `T` is the common zero set of `G` and `ψ` in `Ū ∩ B̄_1`. So
`max(|G|, |ψ|)` has a positive minimum `2ε₀` on the compact `(Ū ∩ B̄_1) \ O'`. -/
theorem exists_eps {c : Vec d} (hc : euclideanNorm c < 1 / 64) {θ₀ θ : ℝ} (hθ₀ : 0 < θ₀)
    (hθ : θ ≤ θ₀) (hT : ∀ p ∈ P.S, euclideanSq (p - c) = (27 / 32) ^ 2 →
      -((1 - 2 * θ₀) * (27 / 32) * euclideanNorm (gradient P.ρε p)) ≤
        dot (gradient P.ρε p) (p - c)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ AngleNbhd P c θ ε₀ := by
  have hnc := C1GammaBall.continuous_euclideanNorm (d := d)
  have hgc : Continuous (gradient P.ρε) :=
    PushIn.continuous_gradient (PushIn.contDiff_one_of_smooth P.smooth)
  have hsc : Continuous fun x : Vec d => x - c := continuous_id.sub continuous_const
  have hFc : Continuous (angleFn P.ρε c θ) := by
    unfold angleFn
    exact (continuous_dot hgc hsc).add
      (continuous_const.mul ((hnc.comp hgc).mul (hnc.comp hsc)))
  set O' : Set (Vec d) := {x | 13 / 16 < euclideanNorm x ∧
    1 / 4 < euclideanNorm (gradient P.ρε x) ∧ 0 < angleFn P.ρε c θ x}
  have hO' : IsOpen O' := (isOpen_lt continuous_const hnc).inter
    ((isOpen_lt continuous_const (hnc.comp hgc)).inter (isOpen_lt continuous_const hFc))
  have hψc : Continuous (psi c (27 / 32)) := (contDiff_psi c _).continuous
  have hGc : Continuous P.G := P.contDiff_G.continuous
  have hK : IsCompact ((closure U ∩ PushIn.closedOriginBall d 1) \ O') :=
    ((PushIn.isCompact_closedOriginBall 1).inter_left isClosed_closure).diff hO'
  have hτ := tau_lt_quarter P
  have hT' : ∀ x ∈ closure U, P.G x = 0 → psi c (27 / 32) x = 0 → x ∈ O' := by
    intro x hxU hG hψ
    have hxc := euclideanNorm_sub_of_psi_eq_zero (by norm_num) hψ
    have h1 := norm_sub_le_add x c
    have h2 := norm_le_add_sub x c
    have hx13 : 13 / 16 ≤ euclideanNorm x := by linarith
    have hρ : P.ρε x = -P.s := by
      have := P.G_eq_add hx13
      linarith
    have hxS : x ∈ P.S := ⟨⟨⟨hρ, hx13⟩, show euclideanNorm x ≤ 7 / 8 by linarith⟩, hxU⟩
    have ha := P.lt_gradient_ρε_of_mem_S hxS
    have hdot := hT x hxS (by unfold psi at hψ; linarith)
    refine ⟨by linarith, by linarith, ?_⟩
    show 0 < dot (gradient P.ρε x) (x - c) +
      (1 - θ) * (euclideanNorm (gradient P.ρε x) * euclideanNorm (x - c))
    rw [hxc]
    have ha0 : 0 < euclideanNorm (gradient P.ρε x) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hθ ha0.le, mul_pos ha0 hθ₀]
  have hpos : ∀ x ∈ (closure U ∩ PushIn.closedOriginBall d 1) \ O',
      0 < max |P.G x| |psi c (27 / 32) x| := by
    rintro x ⟨⟨hxU, -⟩, hxO⟩
    by_contra hle
    push Not at hle
    have hG : P.G x = 0 :=
      abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans hle) (abs_nonneg _))
    have hψ : psi c (27 / 32) x = 0 :=
      abs_eq_zero.1 (le_antisymm ((le_max_right _ _).trans hle) (abs_nonneg _))
    exact hxO (hT' x hxU hG hψ)
  obtain ⟨ε₀, hε₀, hle⟩ := exists_two_mul_le_of_isCompact hK
    (hGc.abs.max hψc.abs).continuousOn hpos
  refine ⟨ε₀, hε₀, fun x hxU hx1 hG hψ => ?_⟩
  by_contra hx
  have h1 := hle x ⟨⟨hxU, hx1⟩, hx⟩
  have h2 := max_lt hG hψ
  linarith

/-- **The smooth maximum** `H = smax_η(G, ψ)`, `ψ(x) = |x - c|² - (27/32)²` (route §2.5). -/
def Hfun (m : ℝ → ℝ) (c : Vec d) (x : Vec d) : ℝ :=
  smoothMax m (P.G x) (psi c (27 / 32) x)

variable {η : ℝ} {m : ℝ → ℝ}

theorem continuous_Hfun (hm : IsSmoothAbs η m) (c : Vec d) : Continuous (Hfun P m c) := by
  have hGc : Continuous P.G := P.contDiff_G.continuous
  have hψc : Continuous (psi c (27 / 32)) := (contDiff_psi c _).continuous
  show Continuous fun x => (P.G x + psi c (27 / 32) x + m (P.G x - psi c (27 / 32) x)) / 2
  exact ((hGc.add hψc).add (hm.contDiff.continuous.comp (hGc.sub hψc))).div_const 2

/-- **(i), (f)** `{H < 0} ⊆ {G < 0} ⊆ U`. -/
theorem mem_of_Hfun_neg (hm : IsSmoothAbs η m) {c x : Vec d} (h : Hfun P m c x < 0) : x ∈ U :=
  P.mem_of_G_neg (neg_of_smoothMax_neg hm
    (show smoothMax m (P.G x) (psi c (27 / 32) x) < 0 from h)).1

/-- **(i)** `{H < 0} ⊆ B_{27/32}(c) ⊆ B_{55/64}`. -/
theorem norm_lt_of_Hfun_neg (hm : IsSmoothAbs η m) {c : Vec d} (hc : euclideanNorm c < 1 / 64)
    {x : Vec d} (h : Hfun P m c x < 0) : euclideanNorm x < 55 / 64 := by
  have hψ := (neg_of_smoothMax_neg hm
    (show smoothMax m (P.G x) (psi c (27 / 32) x) < 0 from h)).2
  have h1 := euclideanNorm_sub_lt_of_psi_neg (by norm_num) hψ
  have h2 := norm_le_add_sub x c
  linarith

/-- **(ii)** On `B_{25/32}`, `H < 0` if and only if `x ∈ U`: there `ψ ≤ -3η/4`, so `H < 0 ⟺ G < 0`,
and `G = ρ`. -/
theorem Hfun_neg_iff (hm : IsSmoothAbs η m) {c : Vec d} (hc : euclideanNorm c < 1 / 64)
    (hη : 0 < η) (hη32 : η ≤ 1 / 32) {x : Vec d} (hx : euclideanNorm x < 25 / 32) :
    Hfun P m c x < 0 ↔ x ∈ U := by
  have hψ := psi_lt_of_norm_le hc hx.le
  rw [Hfun, smoothMax_neg_iff hm hη (b := psi c (27 / 32) x) (by linarith), P.G_eq_rho hx.le]
  refine ⟨fun h => DefiningFunction.DefiningData.mem_of_rho_neg h, fun h => ?_⟩
  exact DefiningFunction.DefiningData.rho_neg h
    (P.subset_O ⟨show euclideanNorm x ≤ 1 by linarith, subset_closure h⟩)

/-- **(iii)** `∇H ≠ 0` at the zeros of `H` in `Ū ∩ B̄_1`. Where `|G - ψ| ≤ η/2`, both `|G|` and
`|ψ|` are at most `3η/4 < 2ε₀`, so the point lies near `T`, where `∇G = ∇ρ_ε` and `∇ψ = 2(x - c)`
are not opposite. -/
theorem gradient_Hfun_ne_zero (hm : IsSmoothAbs η m) {c : Vec d} (hc : euclideanNorm c < 1 / 64)
    (hη : 0 < η) {ε₀ θ : ℝ} (hηε : η ≤ ε₀) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hε : AngleNbhd P c θ ε₀) {x : Vec d} (hxU : x ∈ closure U) (hx1 : euclideanNorm x ≤ 1)
    (hH : Hfun P m c x = 0) : gradient (Hfun P m c) x ≠ 0 := by
  have hGd : DifferentiableAt ℝ P.G x := P.contDiff_G.differentiable one_ne_zero x
  have hψd : DifferentiableAt ℝ (psi c (27 / 32)) x := (hasFDerivAt_psi c _ x).differentiableAt
  have hgψ := euclideanNorm_gradient_psi c x (27 / 32)
  refine gradient_smoothMax_ne_zero' hm hGd hψd hH (fun h0 => ne_zero_of_lt_euclideanNorm
    (P.quarter_lt_gradient_G hxU hx1 h0) (by norm_num)) (fun h0 => ?_) (m₀ := 1 / 4)
    (by norm_num) hθ0 hθ1 (fun hlt => ?_)
  · have hxc := euclideanNorm_sub_of_psi_eq_zero (by norm_num) h0
    refine ne_zero_of_lt_euclideanNorm (a := 1 / 4) ?_ (by norm_num)
    rw [hgψ, hxc]
    norm_num
  · have h1 := max_le_smoothMax hm (P.G x) (psi c (27 / 32) x)
    have h2 := smoothMax_le_max_add hm (P.G x) (psi c (27 / 32) x)
    rw [show smoothMax m (P.G x) (psi c (27 / 32) x) = 0 from hH] at h1 h2
    obtain ⟨hl, hr⟩ := abs_le.1 hlt
    have hab : |P.G x| < 2 * ε₀ ∧ |psi c (27 / 32) x| < 2 * ε₀ := by
      rcases le_total (P.G x) (psi c (27 / 32) x) with h | h
      · rw [max_eq_right h] at h1 h2
        exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
      · rw [max_eq_left h] at h1 h2
        exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    obtain ⟨h13, hgr, hF⟩ := hε x hxU hx1 hab.1 hab.2
    have h4 := norm_le_add_sub x c
    rw [gradient_G_eq P h13, hgψ, gradient_psi, dot_smul_right]
    refine ⟨hgr.le, by linarith, ?_⟩
    have hF' : 0 < dot (gradient P.ρε x) (x - c) +
        (1 - θ) * (euclideanNorm (gradient P.ρε x) * euclideanNorm (x - c)) := hF
    nlinarith [hF']

/-- **(iv)** `H` is `C^{1,γ}` near every point: `H = (G + ψ + m(G - ψ))/2`. -/
theorem exists_isCkAlphaOn_Hfun (hm : IsSmoothAbs η m) (c x₀ : Vec d) :
    ∃ O : Set (Vec d), IsOpen O ∧ x₀ ∈ O ∧ IsCkAlphaOn 1 γ (Hfun P m c) O := by
  obtain ⟨V₁, hV₁o, hx₁, hV₁⟩ := P.exists_isCkAlphaOn_G x₀
  obtain ⟨V₂, hV₂o, hx₂, hV₂⟩ := PushIn.exists_isCkAlphaOn_of_contDiff_two P.le_one
    (PushIn.contDiff_two_of_smooth (contDiff_psi c (27 / 32))) x₀
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 (hV₁o.inter hV₂o) x₀ ⟨hx₁, hx₂⟩
  have hWo : IsOpen (Metric.ball x₀ ε) := Metric.isOpen_ball
  have h1 := HolderCalculus.isCkAlphaOn_mono hV₁ (hεV.trans inter_subset_left)
  have h2 := HolderCalculus.isCkAlphaOn_mono hV₂ (hεV.trans inter_subset_right)
  have hm2 : ContDiff ℝ 2 m := by simpa using contDiff_infty.1 hm.contDiff 2
  have hd := HolderCalculus.isCkAlphaOn_one_sub hWo h1 h2
  have hmd := isCkAlphaOn_one_comp hm2 hWo (convex_ball x₀ ε) Metric.isBounded_ball P.le_one hd
  have hs := HolderCalculus.isCkAlphaOn_one_add hWo (HolderCalculus.isCkAlphaOn_one_add hWo h1 h2)
    hmd
  have hh := HolderCalculus.isCkAlphaOn_one_const_mul hWo (1 / 2) hs
  refine ⟨Metric.ball x₀ ε, hWo, Metric.mem_ball_self hε,
    DefiningFunction.isCkAlphaOn_one_congr hWo (fun y _ => ?_) hh⟩
  show smoothMax m (P.G y) (psi c (27 / 32) y) =
    1 / 2 * (P.G y + psi c (27 / 32) y + m (P.G y - psi c (27 / 32) y))
  unfold smoothMax
  ring

/-- A continuous function vanishes on the boundary of its negative set. -/
theorem eq_zero_of_mem_frontier {H : Vec d → ℝ} (hH : Continuous H) {x : Vec d}
    (hx : x ∈ frontier {y | H y < 0}) : H x = 0 := by
  rw [(isOpen_lt hH continuous_const).frontier_eq] at hx
  have h1 : H x ≤ 0 := closure_lt_subset_le hH continuous_const hx.1
  have h2 : ¬ H x < 0 := hx.2
  linarith [not_lt.1 h2]

/-- **(v) Charts.** At every boundary point of `{H < 0}` the set has a one-sided `C^{1,γ}` chart,
by the level-set chart lemma of `LevelSetC1Gamma.lean` (row U7). -/
theorem exists_chart (hm : IsSmoothAbs η m) {c : Vec d} (hc : euclideanNorm c < 1 / 64)
    (hη : 0 < η) {ε₀ θ : ℝ} (hηε : η ≤ ε₀) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hε : AngleNbhd P c θ ε₀) {x₀ : Vec d} (hx : x₀ ∈ frontier {y | Hfun P m c y < 0}) :
    ∃ N : Set (Vec d), x₀ ∈ N ∧ UtildeDomain.IsC1GammaChartOn γ {y | Hfun P m c y < 0} N := by
  have hHc := continuous_Hfun P hm c
  have h0 := eq_zero_of_mem_frontier hHc hx
  have hcl : x₀ ∈ closure {y | Hfun P m c y < 0} := frontier_subset_closure hx
  have hxU : x₀ ∈ closure U := closure_mono (fun y hy => mem_of_Hfun_neg P hm hy) hcl
  have hx1 : euclideanNorm x₀ ≤ 1 := by
    have hsub : {y | Hfun P m c y < 0} ⊆ {y : Vec d | euclideanNorm y ≤ 1} := fun y hy =>
      (norm_lt_of_Hfun_neg P hm hc hy).le.trans (by norm_num)
    exact closure_minimal hsub
      (isClosed_le C1GammaBall.continuous_euclideanNorm continuous_const) hcl
  have hg := gradient_Hfun_ne_zero P hm hc hη hηε hθ0 hθ1 hε hxU hx1 h0
  have hfd : fderiv ℝ (Hfun P m c) x₀ ≠ 0 := fun h =>
    hg (by funext i; simp [gradient, coordinateDerivative, h])
  obtain ⟨O, hOo, hxO, hO⟩ := exists_isCkAlphaOn_Hfun P hm c x₀
  obtain ⟨N, hNo, hxN, -, Q, hQ, i, g, W, hWo, hmaps, hg', hUN⟩ :=
    exists_levelSet_oneSidedChart hOo hO hxO h0 hfd (U := {y | Hfun P m c y < 0})
      (Set.ext fun y => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩)
  exact ⟨N, hxN, hNo, Q, hQ, i, g, W, hWo, hmaps, hg', hUN⟩

end Construction

/-- **The set `Ũ` exists** for `d ≥ 1`: `Ũ = {H < 0}` with the properties of `IsUtildeDomain`. -/
theorem exists_isUtildeDomain (hd : 1 ≤ d) {γ : ℝ≥0} {U : Set (Vec d)}
    (hU : IsCkAlphaDomain 1 γ U) (hγ : γ ≤ 1) : ∃ Ũ, UtildeDomain.IsUtildeDomain γ U Ũ := by
  obtain ⟨P⟩ := PushIn.exists_pushInData hU hγ
  obtain ⟨c, hc, θ₀, hθ₀, hT⟩ := exists_sphere P
  obtain ⟨ε₀, hε₀, hε⟩ := exists_eps P hc hθ₀ (min_le_left θ₀ 1) hT
  have hη : 0 < min (1 / 32) ε₀ := lt_min (by norm_num) hε₀
  obtain ⟨m, hm⟩ := exists_isSmoothAbs hη
  have hθ : 0 < min θ₀ 1 := lt_min hθ₀ one_pos
  exact ⟨_, UtildeDomain.isUtildeDomain_of_level hd (continuous_Hfun P hm c)
    (fun x h => mem_of_Hfun_neg P hm h)
    (fun x h => (norm_lt_of_Hfun_neg P hm hc h).trans (by norm_num))
    (fun x hx => Hfun_neg_iff P hm hc hη (min_le_left _ _) hx)
    (fun x hx => exists_chart P hm hc hη (min_le_right _ _) hθ (min_le_right _ _) hε hx)⟩

end UtildeDomainMain

/-- **The existence of `Ũ`** (`lemma715Domain_exists_statement`, the choice in the proof of the
book's Lemma 7.15, AKM.txt 18109–18113). For `d ≥ 1`, `Ũ = {H < 0}` of `exists_isUtildeDomain`.
For `d = 0`, `Vec 0` is a point and `Ũ = U`. -/
theorem lemma715Domain_exists : lemma715Domain_exists_statement := by
  intro d γ U _ hγ hU
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨U, hU.isCkAlphaOpenSet, inter_subset_right, fun y hy => ⟨?_, hy⟩, rfl⟩
    show euclideanNorm (y - 0) < 7 / 8
    norm_num [euclideanNorm, euclideanSq, dot]
  · obtain ⟨V, hV, -, h34, h78, hfr, -⟩ := UtildeDomainMain.exists_isUtildeDomain hd hU hγ
    have hb : ∀ R : ℝ, ball (0 : Vec d) R = originBall d R := fun R => by
      ext y
      show euclideanNorm (y - 0) < R ↔ euclideanNorm y < R
      rw [sub_zero]
    refine ⟨V, ⟨hV.1, fun x hx => ?_⟩, by rw [hb]; exact h34, by rw [hb]; exact h78,
      by rw [hb]; exact hfr⟩
    obtain ⟨N, hxN, hNo, rest⟩ := hV.2 x hx
    exact ⟨N, hNo, hxN, rest⟩

end QSH
