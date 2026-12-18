import QuantitativeStochasticHomogenization.Ch08.Sec01.CaccioppoliEnergy
import QuantitativeStochasticHomogenization.Ch01.Sec02.TestPoincare
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizer
import PDEFoundation.Sobolev.Cutoff.Ball

/-!
# Tools for the energy estimate of Appendix E (Lemma E.4)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix E, proof of Lemma E.4. The book tests the equation with `uψ²`, where `uψ` vanishes on the
lateral boundary `(t₁, t₂) × ∂B_r`. Here the identity is obtained from the energy identity for
cutoffs with compact support (`fluxEnergyIdentity`) applied to `ζ ψ`, with `ζ` a cutoff of a ball
`B_{r-2δ}` in `B_{r-δ}`, and `δ → 0`. The error term contains `w ∇ζ` with `w = uψ ∈ H¹₀(B_r)`; it is
controlled by a boundary-layer (Hardy-type) inequality on the ball.

* `hardy_test`: for a test `v` of `B_r`, `∫ v² W ≤ 2 ∫ |∇v|²` with
  `W = d/(r² - |x|²) + 2|x|²/(r² - |x|²)²`, by integration by parts against the field
  `V(x) = x/(r² - |x|²)` (`div V = W`) and Young's inequality (`|V|² ≤ W/2`).
* `integral_sq_mul_layer_le`: for `f ∈ H¹₀(B_r)` with gradient `g` and the cutoff `ζ` of
  `B_{r-2δ}` in `B_{r-δ}`, `0 < δ ≤ r/4`: `∫_{B_r} f² |∇ζ|² ≤ 65536 ∫_{B_r} |g|²`.
* `tendsto_integral_sq_mul_layer`: `∫_{B_r} f² |∇ζ_δ|² → 0` as `δ → 0`.
* `young_flux_lower`: the pointwise Young inequality of the book's proof,
  `ε η² |g|² - Λ/(1-ε) w² |e|² ≤ a g · (η² g + 2 η w e)`.
* `neg_cross_le`: the second Young split, with a parameter `κ > 0`, for the cross term
  `-2ζψ²u ∇ζ·a∇u` of the cutoff `ζ`: `≤ Λκ² ζ²ψ²|∇u|² + Λ/κ² (uψ)²|∇ζ|²`. In the proof of
  Lemma E.4 the second part tends to `0` as `δ → 0` (`tendsto_integral_sq_mul_layer`) and the first
  is removed by `κ → 0`; both splits and the two limits are part of the filled gap recorded in the
  docstring of `lemma_E_4`.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

namespace EnergyE4

variable {d : ℕ}

/-! ### Products with a function of support inside an open set -/

theorem continuous_mul_of_tsupport_subset {E : Type*} [TopologicalSpace E] {f g : E → ℝ}
    {O : Set E} (hO : IsOpen O) (hf : Continuous f) (hfO : tsupport f ⊆ O)
    (hg : ContinuousOn g O) : Continuous fun x => f x * g x := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ O
  · exact hf.continuousAt.mul (hg.continuousAt (hO.mem_nhds hx))
  · have hx' : x ∉ tsupport f := fun h => hx (hfO h)
    have h0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx'
    have h1 : (fun _ => (0 : ℝ)) =ᶠ[𝓝 x] fun x => f x * g x :=
      h0.mono fun y hy => by simp [hy]
    exact continuousAt_const.congr h1

theorem contDiff_mul_of_tsupport_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g : E → ℝ} {O : Set E} (hO : IsOpen O) (hf : ContDiff ℝ n f)
    (hfO : tsupport f ⊆ O) (hg : ContDiffOn ℝ n g O) : ContDiff ℝ n fun x => f x * g x := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ O
  · exact hf.contDiffAt.mul (hg.contDiffAt (hO.mem_nhds hx))
  · have hx' : x ∉ tsupport f := fun h => hx (hfO h)
    have h0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx'
    have h1 : (fun x => f x * g x) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      h0.mono fun y hy => by simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq h1

/-! ### The Euclidean ball -/

theorem euclideanSq_eq_vecNormSq (x : Vec d) : euclideanSq x = PDE.vecNormSq x := rfl

theorem continuous_euclideanSq' : Continuous (euclideanSq : Vec d → ℝ) := by
  unfold euclideanSq dot
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)

theorem euclideanSq_nonneg' (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem mem_ball_zero_iff_sq {r : ℝ} (hr : 0 < r) {x : Vec d} :
    x ∈ ball (0 : Vec d) r ↔ euclideanSq x < r ^ 2 := by
  simp only [ball, Set.mem_ofPred_eq, sub_zero, euclideanNorm]
  exact Real.sqrt_lt' hr

theorem isOpen_ball_zero {r : ℝ} (hr : 0 < r) : IsOpen (ball (0 : Vec d) r) := by
  have : ball (0 : Vec d) r = {x | euclideanSq x < r ^ 2} :=
    Set.ext fun x => mem_ball_zero_iff_sq hr
  rw [this]
  exact isOpen_lt continuous_euclideanSq' continuous_const

theorem mem_euclideanBall_zero_iff {ρ : ℝ} {x : Vec d} :
    x ∈ PDE.euclideanBall (0 : Vec d) ρ ↔ euclideanSq x < ρ ^ 2 := by
  simp only [PDE.euclideanBall, PDE.euclideanSqDist, sub_zero, Set.mem_ofPred_eq]
  rfl

/-! ### The Hardy weight of the ball -/

/-- `q(x) = r² - |x|²`. -/
def hq (r : ℝ) (x : Vec d) : ℝ := r ^ 2 - euclideanSq x

/-- The field `V_i(x) = x_i / (r² - |x|²)`. -/
def hV (r : ℝ) (i : Fin d) (x : Vec d) : ℝ := x i * (hq r x)⁻¹

/-- `∂_i V_i = 1/q + 2 x_i²/q²`. -/
def dV (r : ℝ) (i : Fin d) (x : Vec d) : ℝ := (hq r x)⁻¹ + 2 * x i ^ 2 * ((hq r x) ^ 2)⁻¹

/-- The weight `W = div V = d/q + 2|x|²/q²`. -/
def hW (r : ℝ) (x : Vec d) : ℝ := (d : ℝ) * (hq r x)⁻¹ + 2 * euclideanSq x * ((hq r x) ^ 2)⁻¹

theorem hq_pos {r : ℝ} (hr : 0 < r) {x : Vec d} (hx : x ∈ ball (0 : Vec d) r) : 0 < hq r x := by
  have := (mem_ball_zero_iff_sq hr).1 hx
  unfold hq; linarith

theorem continuous_hq (r : ℝ) : Continuous (hq (d := d) r) :=
  continuous_const.sub continuous_euclideanSq'

/-- The Fréchet derivative of `x ↦ |x|²`. -/
def sqFDeriv (x : Vec d) : Vec d →L[ℝ] ℝ :=
  ∑ i, (2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i

theorem sqFDeriv_unitVector (x : Vec d) (j : Fin d) : sqFDeriv x (unitVector j) = 2 * x j := by
  simp [sqFDeriv, unitVector, Pi.single_apply]

theorem hasFDerivAt_euclideanSq (x : Vec d) :
    HasFDerivAt (euclideanSq : Vec d → ℝ) (sqFDeriv x) x := by
  have e : (euclideanSq : Vec d → ℝ) = fun x => ∑ i, x i ^ 2 := by
    funext y; simp [euclideanSq, dot, sq]
  rw [e]
  have h : ∀ i ∈ Finset.univ, HasFDerivAt (fun y : Vec d => y i ^ 2)
      ((2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x := by
    intro i _
    have := (hasFDerivAt_apply (𝕜 := ℝ) i x).pow 2
    simpa using this
  exact HasFDerivAt.fun_sum h

theorem hasFDerivAt_hq (r : ℝ) (x : Vec d) :
    HasFDerivAt (hq (d := d) r) (-sqFDeriv x) x := by
  have h := (hasFDerivAt_const (r ^ 2) x).sub (hasFDerivAt_euclideanSq x)
  rw [zero_sub] at h
  exact h

theorem hasFDerivAt_hV {r : ℝ} {x : Vec d} (hx : hq r x ≠ 0) (i : Fin d) :
    HasFDerivAt (hV r i) (x i • ((-(hq r x ^ 2)⁻¹) • -sqFDeriv x) +
      (hq r x)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x := by
  have h1 : HasFDerivAt (fun y : Vec d => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x :=
    hasFDerivAt_apply (𝕜 := ℝ) i x
  have h2 := (hasDerivAt_inv hx).comp_hasFDerivAt x (hasFDerivAt_hq r x)
  exact h1.fun_mul h2

theorem fderiv_hV_apply {r : ℝ} {x : Vec d} (hx : hq r x ≠ 0) (i : Fin d) :
    fderiv ℝ (hV r i) x (unitVector i) = dV r i x := by
  rw [(hasFDerivAt_hV hx i).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply,
    _root_.neg_apply, ContinuousLinearMap.proj_apply,
    sqFDeriv_unitVector, smul_eq_mul, dV]
  simp [unitVector]
  ring

theorem sum_dV (r : ℝ) (x : Vec d) : ∑ i, dV r i x = hW r x := by
  have h2 : ∑ i, 2 * x i ^ 2 * ((hq r x) ^ 2)⁻¹ = 2 * euclideanSq x * ((hq r x) ^ 2)⁻¹ := by
    simp only [euclideanSq, dot, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [dV, hW, Finset.sum_add_distrib, h2, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

theorem continuousOn_hV {r : ℝ} (hr : 0 < r) (i : Fin d) :
    ContinuousOn (hV r i) (ball (0 : Vec d) r) :=
  (continuous_apply i).continuousOn.mul
    ((continuous_hq r).continuousOn.inv₀ fun _x hx => (hq_pos hr hx).ne')

theorem continuousOn_dV {r : ℝ} (hr : 0 < r) (i : Fin d) :
    ContinuousOn (dV r i) (ball (0 : Vec d) r) := by
  have hq0 : ∀ x ∈ ball (0 : Vec d) r, hq r x ≠ 0 := fun x hx => (hq_pos hr hx).ne'
  exact ((continuous_hq r).continuousOn.inv₀ hq0).add
    ((continuous_const.mul ((continuous_apply i).pow 2)).continuousOn.mul
      (((continuous_hq r).pow 2).continuousOn.inv₀ fun x hx => pow_ne_zero 2 (hq0 x hx)))

theorem continuousOn_hW {r : ℝ} (hr : 0 < r) : ContinuousOn (hW (d := d) r) (ball 0 r) := by
  have hq0 : ∀ x ∈ ball (0 : Vec d) r, hq r x ≠ 0 := fun x hx => (hq_pos hr hx).ne'
  exact (continuous_const.continuousOn.mul ((continuous_hq r).continuousOn.inv₀ hq0)).add
    ((continuous_const.mul continuous_euclideanSq').continuousOn.mul
      (((continuous_hq r).pow 2).continuousOn.inv₀ fun x hx => pow_ne_zero 2 (hq0 x hx)))

theorem hW_nonneg {r : ℝ} (hr : 0 < r) {x : Vec d} (hx : x ∈ ball (0 : Vec d) r) :
    0 ≤ hW r x := by
  have hq0 := hq_pos hr hx
  have h0 := euclideanSq_nonneg' x
  have h1 : 0 ≤ (hq r x)⁻¹ := inv_nonneg.2 hq0.le
  have h2 : 0 ≤ ((hq r x) ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg _)
  unfold hW
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg d) h1)
    (mul_nonneg (mul_nonneg (by norm_num) h0) h2)

/-- `|V|² ≤ W/2` on the ball. -/
theorem two_mul_sum_hV_sq_le {r : ℝ} (hr : 0 < r) {x : Vec d} (hx : x ∈ ball (0 : Vec d) r) :
    2 * ∑ i, hV r i x ^ 2 ≤ hW r x := by
  have h1 : ∑ i, hV r i x ^ 2 = euclideanSq x * ((hq r x) ^ 2)⁻¹ := by
    simp only [hV, euclideanSq, dot, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, inv_pow]; ring
  rw [h1]
  have h2 : 0 ≤ (d : ℝ) * (hq r x)⁻¹ :=
    mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 (hq_pos hr hx).le)
  unfold hW; linarith

/-- `-2 v X ≤ ½ v² W + G` when `X² ≤ G S` and `2S ≤ W`. -/
theorem neg_two_mul_le_of_sq_le {v X G W S : ℝ} (hG : 0 ≤ G) (hS0 : 0 ≤ S) (hSW : 2 * S ≤ W)
    (hX : X ^ 2 ≤ G * S) : -(2 * v * X) ≤ 1 / 2 * v ^ 2 * W + G := by
  rcases eq_or_lt_of_le (hS0.trans (by linarith : S ≤ W)) with hW0 | hWpos
  · have hS : S = 0 := by linarith
    rw [hS, mul_zero] at hX
    have hX0 : X = 0 := by nlinarith [sq_nonneg X]
    rw [hX0, ← hW0]; simp [hG]
  · have h : 0 ≤ W * (1 / 2 * v ^ 2 * W + G + 2 * v * X) := by
      nlinarith [sq_nonneg (W * v + 2 * X), mul_le_mul_of_nonneg_left hSW hG]
    have := (mul_nonneg_iff_of_pos_left hWpos).1 h
    linarith

/-! ### The Hardy inequality for tests of the ball -/

/-- **Hardy's inequality on the ball for tests**: `∫ v² W ≤ 2 ∫ |∇v|²`. -/
theorem hardy_test {r : ℝ} (hr : 0 < r) {v : Vec d → ℝ}
    (hv : IsSpatialTest (ball (0 : Vec d) r) v) :
    ∫ x, v x ^ 2 * hW r x ≤ 2 * ∫ x, euclideanSq (gradient v x) := by
  set U := ball (0 : Vec d) r with hU
  have hUo : IsOpen U := isOpen_ball_zero hr
  have hvc : Continuous v := hv.1.continuous
  have hvd : Differentiable ℝ v := hv.differentiable
  have hvcs : HasCompactSupport v := hv.2.1
  have hvU : tsupport v ⊆ U := hv.2.2
  have hgc : ∀ i, Continuous fun x => gradient v x i := fun i =>
    (continuous_apply i).comp hv.continuous_gradient
  have hv0 : ∀ x, x ∉ U → v x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hvU h)
  -- integrability of products `v * G` with `G` continuous on `U`
  have hint : ∀ G : Vec d → ℝ, ContinuousOn G U → Integrable fun x => v x * G x := fun G hG =>
    (continuous_mul_of_tsupport_subset hUo hvc hvU hG).integrable_of_hasCompactSupport
      hvcs.mul_right
  -- the derivative of `v²`
  have hdsq : ∀ i x, fderiv ℝ (fun y => v y * v y) x (unitVector i) =
      v x * (2 * gradient v x i) := by
    intro i x
    have h := (hvd x).hasFDerivAt.fun_mul (hvd x).hasFDerivAt
    rw [h.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      gradient, coordinateDerivative]
    ring
  have hi1 : ∀ i, Integrable fun x => v x * (v x * dV r i x) := fun i =>
    hint (fun x => v x * dV r i x) (hvc.continuousOn.mul (continuousOn_dV hr i))
  have hi2 : ∀ i, Integrable fun x => v x * (2 * gradient v x i * hV r i x) := fun i =>
    hint (fun x => 2 * gradient v x i * hV r i x)
      ((continuous_const.mul (hgc i)).continuousOn.mul (continuousOn_hV hr i))
  -- integration by parts in each direction
  have hIBP : ∀ i, ∫ x, v x * (v x * dV r i x) = -∫ x, v x * (2 * gradient v x i * hV r i x) := by
    intro i
    have e1 : (fun x => (v x * v x) * fderiv ℝ (hV r i) x (unitVector i)) =
        fun x => v x * (v x * dV r i x) := by
      funext x
      by_cases hx : x ∈ U
      · rw [fderiv_hV_apply (hq_pos hr hx).ne' i]; ring
      · rw [hv0 x hx]; ring
    have e2 : (fun x => fderiv ℝ (fun y => v y * v y) x (unitVector i) * hV r i x) =
        fun x => v x * (2 * gradient v x i * hV r i x) := by
      funext x; rw [hdsq]; ring
    have e3 : (fun x => (v x * v x) * hV r i x) = fun x => v x * (v x * hV r i x) := by
      funext x; ring
    have hcV := continuousOn_hV hr i
    have i1 := hi1 i
    have i2 := hi2 i
    have i3 : Integrable fun x => v x * (v x * hV r i x) :=
      hint (fun x => v x * hV r i x) (hvc.continuousOn.mul hcV)
    have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun y => v y * v y) (g := hV r i) (v := unitVector i) (μ := volume)
      (by rw [e2]; exact i2) (by rw [e1]; exact i1) (by rw [e3]; exact i3)
      (fun x _ => (hvd x).mul (hvd x)) (fun x hx => ?_)
    · rw [e1, e2] at key; exact key
    · have hxU : x ∈ U := by
        have h1 : tsupport (fun y => v y * v y) ⊆ tsupport v :=
          closure_mono fun y hy h => hy (by simp [h])
        exact hvU (h1 hx)
      exact (hasFDerivAt_hV (hq_pos hr hxU).ne' i).differentiableAt
  -- summing the directions
  have hsumW : ∫ x, v x ^ 2 * hW r x = -∫ x, 2 * v x * ∑ i, gradient v x i * hV r i x := by
    have e1 : (fun x => v x ^ 2 * hW r x) = fun x => ∑ i, v x * (v x * dV r i x) := by
      funext x; rw [← sum_dV, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : (fun x => 2 * v x * ∑ i, gradient v x i * hV r i x) =
        fun x => ∑ i, v x * (2 * gradient v x i * hV r i x) := by
      funext x; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, integral_finsetSum _ fun i _ => hi1 i,
      integral_finsetSum _ fun i _ => hi2 i, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hIBP i
  -- the pointwise bound
  have hpt : ∀ x, -(2 * v x * ∑ i, gradient v x i * hV r i x) ≤
      1 / 2 * (v x ^ 2 * hW r x) + euclideanSq (gradient v x) := by
    intro x
    have hG : 0 ≤ euclideanSq (gradient v x) := euclideanSq_nonneg' _
    by_cases hx : x ∈ U
    · have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => gradient v x i)
        (fun i => hV r i x)
      have hG' : ∑ i, gradient v x i ^ 2 = euclideanSq (gradient v x) := by
        simp [euclideanSq, dot, sq]
      rw [hG'] at hCS
      have := neg_two_mul_le_of_sq_le (v := v x) hG
        (Finset.sum_nonneg fun i _ => sq_nonneg (hV r i x)) (two_mul_sum_hV_sq_le hr hx) hCS
      linarith
    · rw [hv0 x hx]; simp [hG]
  have hA : Integrable fun x => v x ^ 2 * hW r x := by
    have : (fun x => v x ^ 2 * hW r x) = fun x => v x * (v x * hW r x) := by funext x; ring
    rw [this]; exact hint (fun x => v x * hW r x) (hvc.continuousOn.mul (continuousOn_hW hr))
  have hB : Integrable fun x => -(2 * v x * ∑ i, gradient v x i * hV r i x) := by
    have : (fun x => -(2 * v x * ∑ i, gradient v x i * hV r i x)) =
        fun x => v x * (-(2 * ∑ i, gradient v x i * hV r i x)) := by funext x; ring
    rw [this]
    exact hint (fun x => -(2 * ∑ i, gradient v x i * hV r i x))
      ((continuousOn_const.mul (continuousOn_finsetSum _ fun i _ =>
        (hgc i).continuousOn.mul (continuousOn_hV hr i))).neg)
  have hC : Integrable fun x => euclideanSq (gradient v x) :=
    integrable_euclideanSq_of_memLp (hv.memLp_gradient _)
  have hmono : ∫ x, -(2 * v x * ∑ i, gradient v x i * hV r i x) ≤
      ∫ x, (1 / 2 * (v x ^ 2 * hW r x) + euclideanSq (gradient v x)) :=
    integral_mono hB ((hA.const_mul (1 / 2)).add hC) hpt
  rw [integral_neg, ← hsumW, integral_add (hA.const_mul _) hC, integral_const_mul] at hmono
  linarith

/-- `v² W` is integrable for a test `v` of the ball. -/
theorem integrable_sq_mul_hW {r : ℝ} (hr : 0 < r) {v : Vec d → ℝ}
    (hv : IsSpatialTest (ball (0 : Vec d) r) v) : Integrable fun x => v x ^ 2 * hW r x := by
  have : (fun x => v x ^ 2 * hW r x) = fun x => v x * (v x * hW r x) := by funext x; ring
  rw [this]
  exact (continuous_mul_of_tsupport_subset (isOpen_ball_zero hr) hv.1.continuous hv.2.2
    (hv.1.continuous.continuousOn.mul (continuousOn_hW hr))).integrable_of_hasCompactSupport
    hv.2.1.mul_right

/-! ### The cutoffs of the boundary layer -/

/-- The cutoff `ζ_δ` of `B_{r-2δ}` in `B_{r-δ}`. -/
def layerCutoff (r δ : ℝ) : Vec d → ℝ := PDE.canonicalBallCutoff (0 : Vec d) (r - 2 * δ) (r - δ)

theorem layerCutoff_spec {r δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r / 4) :
    ContDiff ℝ (⊤ : ℕ∞) (layerCutoff (d := d) r δ) ∧ HasCompactSupport (layerCutoff (d := d) r δ) ∧
      tsupport (layerCutoff (d := d) r δ) ⊆ PDE.euclideanBall 0 (r - δ) ∧
      (∀ x, 0 ≤ layerCutoff (d := d) r δ x) ∧ (∀ x, layerCutoff (d := d) r δ x ≤ 1) ∧
      (∀ x ∈ PDE.euclideanBall 0 (r - 2 * δ), layerCutoff (d := d) r δ x = 1) ∧
      ∀ x, PDE.vecNormSq (PDE.classicalGradient (layerCutoff (d := d) r δ) x) ≤ (32 / δ) ^ 2 := by
  let c := PDE.quantitativeBallCutoff (0 : Vec d) (r := r - 2 * δ) (R := r - δ)
    (by linarith) (by linarith)
  have e : (r - δ) - (r - 2 * δ) = δ := by ring
  refine ⟨c.smooth, c.hasCompactSupport, c.tsupport_subset, c.nonneg, c.le_one,
    c.eq_one_on_inner, fun x => ?_⟩
  have h1 : PDE.vecEuclideanNorm (PDE.classicalGradient (layerCutoff (d := d) r δ) x) ≤
      32 / ((r - δ) - (r - 2 * δ)) := c.gradient_bound x
  rw [e] at h1
  have h2 : PDE.vecEuclideanNorm (PDE.classicalGradient (layerCutoff (d := d) r δ) x) ^ 2 =
      PDE.vecNormSq (PDE.classicalGradient (layerCutoff (d := d) r δ) x) :=
    Real.sq_sqrt (PDE.vecNormSq_nonneg _)
  rw [← h2]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2

theorem classicalGradient_layerCutoff_of_inner {r δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r / 4)
    {x : Vec d} (hx : euclideanSq x < (r - 2 * δ) ^ 2) :
    PDE.classicalGradient (layerCutoff (d := d) r δ) x = 0 := by
  obtain ⟨-, -, -, -, -, hone, -⟩ := layerCutoff_spec (d := d) hδ hδr
  have hxB : x ∈ PDE.euclideanBall (0 : Vec d) (r - 2 * δ) := mem_euclideanBall_zero_iff.2 hx
  have hev : layerCutoff (d := d) r δ =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem ((PDE.isOpen_euclideanBall 0 _).mem_nhds hxB) fun y hy => hone y hy
  funext i
  simp only [PDE.classicalGradient, hev.fderiv_eq, Pi.zero_apply]
  simp

/-- On the ball, `|∇ζ_δ|² ≤ 32768 W`. -/
theorem vecNormSq_grad_layerCutoff_le {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδr : δ ≤ r / 4)
    {x : Vec d} (hx : x ∈ ball (0 : Vec d) r) :
    PDE.vecNormSq (PDE.classicalGradient (layerCutoff (d := d) r δ) x) ≤ 32768 * hW r x := by
  by_cases hin : euclideanSq x < (r - 2 * δ) ^ 2
  · rw [classicalGradient_layerCutoff_of_inner hδ hδr hin]
    have := hW_nonneg hr hx
    simp only [PDE.vecNormSq, PDE.vecDot, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    positivity
  · obtain ⟨-, -, -, -, -, -, hg⟩ := layerCutoff_spec (d := d) hδ hδr
    refine (hg x).trans ?_
    have hs : (r - 2 * δ) ^ 2 ≤ euclideanSq x := not_lt.1 hin
    have hsr := (mem_ball_zero_iff_sq hr).1 hx
    have hq0 : 0 < hq r x := hq_pos hr hx
    have hqle : hq r x ≤ 4 * r * δ := by unfold hq; nlinarith
    have hs4 : r ^ 2 / 4 ≤ euclideanSq x := by nlinarith
    have hd0 : 0 ≤ (d : ℝ) * (hq r x)⁻¹ := mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.2 hq0.le)
    have key : 1024 * hq r x ^ 2 ≤ 65536 * euclideanSq x * δ ^ 2 := by
      have : hq r x ^ 2 ≤ (4 * r * δ) ^ 2 := pow_le_pow_left₀ hq0.le hqle 2
      nlinarith
    calc (32 / δ) ^ 2 = 1024 / δ ^ 2 := by rw [div_pow]; norm_num
      _ ≤ 65536 * euclideanSq x / hq r x ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (pow_pos hq0 2)]; linarith
      _ = 32768 * (2 * euclideanSq x * ((hq r x) ^ 2)⁻¹) := by ring
      _ ≤ 32768 * hW r x := by unfold hW; linarith

theorem gradient_eq_zero_of_notMem_tsupport' {v : Vec d → ℝ} {x : Vec d} (hx : x ∉ tsupport v) :
    gradient v x = 0 := by
  funext i
  simp [gradient, coordinateDerivative, fderiv_of_notMem_tsupport ℝ hx]

/-- The boundary-layer bound for tests: `∫_{B_r} v² |∇ζ_δ|² ≤ 65536 ∫_{B_r} |∇v|²`. -/
theorem integral_sq_mul_layer_le_test {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδr : δ ≤ r / 4)
    {v : Vec d → ℝ} (hv : IsSpatialTest (ball (0 : Vec d) r) v) :
    ∫ x in ball (0 : Vec d) r, v x ^ 2 *
        PDE.vecNormSq (PDE.classicalGradient (layerCutoff (d := d) r δ) x) ≤
      65536 * ∫ x in ball (0 : Vec d) r, euclideanSq (gradient v x) := by
  set U := ball (0 : Vec d) r
  obtain ⟨hζs, -, -, -, -, -, -⟩ := layerCutoff_spec (d := d) hδ hδr
  have hv0 : ∀ x, x ∉ U → v x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hv.2.2 h)
  have hgc : Continuous fun x => PDE.vecNormSq (PDE.classicalGradient (layerCutoff (d := d) r δ) x) := by
    unfold PDE.vecNormSq PDE.vecDot PDE.classicalGradient
    exact continuous_finsetSum _ fun i _ =>
      (((hζs.continuous_fderiv (by simp)).clm_apply continuous_const)).mul
        (((hζs.continuous_fderiv (by simp)).clm_apply continuous_const))
  have hA : Integrable (fun x => v x ^ 2 *
      PDE.vecNormSq (PDE.classicalGradient (layerCutoff (d := d) r δ) x)) := by
    have : (fun x => v x ^ 2 *
        PDE.vecNormSq (PDE.classicalGradient (layerCutoff (d := d) r δ) x)) =
        fun x => v x * (v x * PDE.vecNormSq (PDE.classicalGradient (layerCutoff (d := d) r δ) x)) := by
      funext x; ring
    rw [this]
    exact (hv.1.continuous.mul (hv.1.continuous.mul hgc)).integrable_of_hasCompactSupport
      hv.2.1.mul_right
  have hB := (integrable_sq_mul_hW hr hv).const_mul 32768
  have h1 : ∫ x in U, v x ^ 2 *
      PDE.vecNormSq (PDE.classicalGradient (layerCutoff (d := d) r δ) x) ≤
      ∫ x in U, 32768 * (v x ^ 2 * hW r x) :=
    setIntegral_mono_on hA.integrableOn hB.integrableOn (isOpen_ball_zero hr).measurableSet
      fun x hx => by
        have := vecNormSq_grad_layerCutoff_le (d := d) hr hδ hδr hx
        nlinarith [sq_nonneg (v x)]
  have h2 : ∫ x in U, 32768 * (v x ^ 2 * hW r x) = 32768 * ∫ x, v x ^ 2 * hW r x := by
    rw [integral_const_mul]
    congr 1
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [hv0 x hx]; ring
  have h3 : ∫ x in U, euclideanSq (gradient v x) = ∫ x, euclideanSq (gradient v x) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [gradient_eq_zero_of_notMem_tsupport' fun h => hx (hv.2.2 h)]
    simp [euclideanSq, dot]
  have h4 := hardy_test hr hv
  rw [h3]; rw [h2] at h1; linarith

/-- **The boundary-layer bound in `H¹₀(B_r)`**: `∫_{B_r} f² |∇ζ_δ|² ≤ 65536 ∫_{B_r} |g|²`. -/
theorem integral_sq_mul_layer_le {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδr : δ ≤ r / 4)
    {f : Vec d → ℝ} {g : Vec d → Vec d} (hf : H01 (ball (0 : Vec d) r) f g) :
    ∫ x in ball (0 : Vec d) r, f x ^ 2 *
        PDE.vecNormSq (PDE.classicalGradient (layerCutoff (d := d) r δ) x) ≤
      65536 * ∫ x in ball (0 : Vec d) r, euclideanSq (g x) := by
  set U := ball (0 : Vec d) r
  obtain ⟨hf2, hg2, -, v, hv, hconv, hgconv⟩ := hf
  obtain ⟨hζs, -, -, -, -, -, hζg⟩ := layerCutoff_spec (d := d) hδ hδr
  set h : Vec d → ℝ := fun x => PDE.vecNormSq (PDE.classicalGradient (layerCutoff (d := d) r δ) x)
  have hh0 : ∀ x, 0 ≤ h x := fun x => PDE.vecNormSq_nonneg _
  have hhc : Continuous h := by
    simp only [h, PDE.vecNormSq, PDE.vecDot, PDE.classicalGradient]
    exact continuous_finsetSum _ fun i _ =>
      (((hζs.continuous_fderiv (by simp)).clm_apply continuous_const)).mul
        (((hζs.continuous_fderiv (by simp)).clm_apply continuous_const))
  set k : Vec d → ℝ := fun x => Real.sqrt (h x)
  have hkc : Continuous k := hhc.sqrt
  have hkb : ∀ x, ‖k x‖ ≤ 32 / δ := fun x => by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (h x) ≤ Real.sqrt ((32 / δ) ^ 2) := Real.sqrt_le_sqrt (hζg x)
      _ = 32 / δ := Real.sqrt_sq (by positivity)
  have hk2 : ∀ x, k x ^ 2 = h x := fun x => Real.sq_sqrt (hh0 x)
  have hvU : ∀ n, MemLp (v n) 2 (volume.restrict U) := fun n => (hv n).memLp_two _
  have hmk : ∀ {F : Vec d → ℝ}, MemLp F 2 (volume.restrict U) →
      MemLp (fun x => F x * k x) 2 (volume.restrict U) := fun {F} hF =>
    hF.of_le_mul (c := 32 / δ) (hF.aestronglyMeasurable.mul hkc.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hkb x) (norm_nonneg _))
  have t1 : Tendsto (fun n => ∫ x in U, (v n x * k x) ^ 2) atTop
      (𝓝 (∫ x in U, (f x * k x) ^ 2)) := by
    refine tendsto_integral_sq_of_tendsto_integral_sq_sub (hmk hf2) (fun n => hmk (hvU n)) ?_
    have hle : ∀ n, ∫ x in U, (v n x * k x - f x * k x) ^ 2 ≤
        (32 / δ) ^ 2 * ∫ x in U, (v n x - f x) ^ 2 := by
      intro n
      rw [← integral_const_mul]
      refine integral_mono (((hmk (hvU n)).sub (hmk hf2)).integrable_sq)
        (((hvU n).sub hf2).integrable_sq.const_mul _) fun x => ?_
      have e : (v n x * k x - f x * k x) ^ 2 = (v n x - f x) ^ 2 * k x ^ 2 := by ring
      rw [e, mul_comm]
      have : k x ^ 2 ≤ (32 / δ) ^ 2 := by
        have := hkb x
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at this
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have hz : Tendsto (fun n => (32 / δ) ^ 2 * ∫ x in U, (v n x - f x) ^ 2) atTop (𝓝 0) := by
      simpa using hconv.const_mul ((32 / δ) ^ 2)
    exact squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) hle hz
  have hdvU : ∀ n, MemLp (gradient (v n)) 2 (volume.restrict U) := fun n =>
    (hv n).memLp_gradient _
  have hcoord : ∀ i, Tendsto (fun n => ∫ x in U, gradient (v n) x i ^ 2) atTop
      (𝓝 (∫ x in U, g x i ^ 2)) := by
    intro i
    refine tendsto_integral_sq_of_tendsto_integral_sq_sub (MemLp.eval hg2 i)
      (fun n => MemLp.eval (hdvU n) i) ?_
    refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _) (fun n => ?_) hgconv
    refine integral_mono ((MemLp.eval ((hdvU n).sub hg2) i).integrable_sq)
      (integrable_euclideanSq_of_memLp ((hdvU n).sub hg2)) fun x => ?_
    simp only [euclideanSq, dot]
    have := Finset.single_le_sum (f := fun j => (gradient (v n) x - g x) j *
      (gradient (v n) x - g x) j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    simpa [pow_two] using this
  have hsum : ∀ (G : Vec d → Vec d), MemLp G 2 (volume.restrict U) →
      ∫ x in U, euclideanSq (G x) = ∑ i, ∫ x in U, G x i ^ 2 := by
    intro G hG
    rw [← integral_finsetSum _ fun i _ => (MemLp.eval hG i).integrable_sq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [euclideanSq, dot, pow_two]
  have t2 : Tendsto (fun n => ∫ x in U, euclideanSq (gradient (v n) x)) atTop
      (𝓝 (∫ x in U, euclideanSq (g x))) := by
    rw [hsum g hg2]
    refine (tendsto_finsetSum _ fun i _ => hcoord i).congr fun n => ?_
    rw [hsum _ (hdvU n)]
  have e : ∀ F : Vec d → ℝ, ∫ x in U, F x ^ 2 * h x = ∫ x in U, (F x * k x) ^ 2 := fun F =>
    integral_congr_ae (Eventually.of_forall fun x => by
      simp only; rw [mul_pow, hk2])
  rw [e f]
  exact le_of_tendsto_of_tendsto' t1 (t2.const_mul _) fun n => by
    rw [← e (v n)]; exact integral_sq_mul_layer_le_test hr hδ hδr (hv n)

/-- The scales `δ_n = r / (4(n+1))`. -/
def layerScale (r : ℝ) (n : ℕ) : ℝ := r / (4 * ((n : ℝ) + 1))

theorem layerScale_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < layerScale r n := by
  unfold layerScale; positivity

theorem layerScale_le {r : ℝ} (hr : 0 < r) (n : ℕ) : layerScale r n ≤ r / 4 := by
  unfold layerScale
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem tendsto_layerScale (r : ℝ) : Tendsto (layerScale r) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r / 4)
  rw [mul_zero] at h
  refine h.congr fun n => ?_
  unfold layerScale
  field_simp

/-- **The boundary layer vanishes**: `∫_{B_r} f² |∇ζ_{δ_n}|² → 0` for `f ∈ H¹₀(B_r)`. -/
theorem tendsto_integral_sq_mul_layer {r : ℝ} (hr : 0 < r) {f : Vec d → ℝ} {g : Vec d → Vec d}
    (hf : H01 (ball (0 : Vec d) r) f g) :
    Tendsto (fun n => ∫ x in ball (0 : Vec d) r, f x ^ 2 *
      PDE.vecNormSq (PDE.classicalGradient (layerCutoff (d := d) r (layerScale r n)) x))
      atTop (𝓝 0) := by
  set U := ball (0 : Vec d) r
  have hf' := hf
  obtain ⟨-, hg2, -, v, hv, -, hgconv⟩ := hf'
  rw [Metric.tendsto_atTop]
  intro η hη
  -- a test close to `f` in energy
  obtain ⟨k, hk⟩ : ∃ k, ∫ x in U, euclideanSq (gradient (v k) x - g x) < η / 65536 :=
    ((hgconv.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / 65536)))).exists
  have hsub : H01 U (fun x => f x - v k x) (fun x => g x - gradient (v k) x) :=
    hf.sub (hv k).h01
  -- its support stays in a smaller ball
  obtain ⟨m, hm0, hmr, hmK⟩ : ∃ m : ℝ, 0 ≤ m ∧ m < r ^ 2 ∧
      ∀ x ∈ tsupport (v k), euclideanSq x ≤ m := by
    rcases (tsupport (v k)).eq_empty_or_nonempty with he | hne
    · exact ⟨0, le_rfl, by positivity, by simp [he]⟩
    · obtain ⟨x₀, hx₀, hmax⟩ := (hv k).2.1.isCompact.exists_isMaxOn hne
        continuous_euclideanSq'.continuousOn
      exact ⟨euclideanSq x₀, euclideanSq_nonneg' _,
        (mem_ball_zero_iff_sq hr).1 ((hv k).2.2 hx₀), fun x hx => hmax hx⟩
  have hsm : Real.sqrt m < r := (Real.sqrt_lt' hr).2 hmr
  have hlim : Tendsto (fun n => r - 2 * layerScale r n) atTop (𝓝 r) := by
    simpa using (tendsto_layerScale r).const_mul 2 |>.const_sub r
  obtain ⟨N, hN⟩ := (hlim.eventually (lt_mem_nhds hsm)).exists_forall_of_atTop
  refine ⟨N, fun n hn => ?_⟩
  have hδ := layerScale_pos hr n
  have hδr := layerScale_le hr n
  set δ := layerScale r n
  have hρ : m < (r - 2 * δ) ^ 2 := by
    have h1 := hN n hn
    have h2 : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm0
    nlinarith [Real.sqrt_nonneg m]
  have hpt : ∀ x, f x ^ 2 * PDE.vecNormSq (PDE.classicalGradient (layerCutoff (d := d) r δ) x) =
      (f x - v k x) ^ 2 * PDE.vecNormSq (PDE.classicalGradient (layerCutoff (d := d) r δ) x) := by
    intro x
    by_cases hx : x ∈ tsupport (v k)
    · rw [classicalGradient_layerCutoff_of_inner hδ hδr (lt_of_le_of_lt (hmK x hx) hρ)]
      simp [PDE.vecNormSq, PDE.vecDot]
    · rw [image_eq_zero_of_notMem_tsupport hx, sub_zero]
  have hle := integral_sq_mul_layer_le hr hδ hδr hsub
  have hnn : 0 ≤ ∫ x in U, f x ^ 2 *
      PDE.vecNormSq (PDE.classicalGradient (layerCutoff (d := d) r δ) x) :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (PDE.vecNormSq_nonneg _)
  have hk' : ∫ x in U, euclideanSq (g x - gradient (v k) x) < η / 65536 := by
    have e : ∀ x, euclideanSq (g x - gradient (v k) x) =
        euclideanSq (gradient (v k) x - g x) := by
      intro x
      simp only [euclideanSq, dot, Pi.sub_apply]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [e]; exact hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, integral_congr_ae (Eventually.of_forall hpt)]
  linarith

/-- The cross term: `-2pq ∇ζ·Ag ≤ Λκ² p²|g|² + Λ/κ² q²|c|²` (Young in the inner product of `A`). -/
theorem neg_cross_le {Λ κ : ℝ} (hκ : 0 < κ) {A : Mat d} (hsym : A.transpose = A)
    (hell : ∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) ∧ dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ)
    (g c : Vec d) (p q : ℝ) :
    -(2 * p * q * ∑ i, (A.mulVec g) i * c i) ≤
      Λ * κ ^ 2 * (p ^ 2 * euclideanSq g) + Λ / κ ^ 2 * (q ^ 2 * euclideanSq c) := by
  have hsymm : dot g (A.mulVec c) = dot c (A.mulVec g) := by
    have h := Matrix.dotProduct_mulVec g A c
    rw [← Matrix.mulVec_transpose, hsym, dotProduct_comm (A.mulVec g) c] at h
    exact h
  have hM : ∑ i, (A.mulVec g) i * c i = dot c (A.mulVec g) := by
    simp only [dot]; exact Finset.sum_congr rfl fun i _ => by ring
  set α := κ * p
  set β := q / κ
  have hexp : dot (α • g + β • c) (A.mulVec (α • g + β • c)) =
      α ^ 2 * dot g (A.mulVec g) + α * β * dot g (A.mulVec c) +
        α * β * dot c (A.mulVec g) + β ^ 2 * dot c (A.mulVec c) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dot, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h0 : 0 ≤ dot (α • g + β • c) (A.mulVec (α • g + β • c)) :=
    (euclideanSq_nonneg' _).trans (hell _).1
  have hαβ : α * β = p * q := by simp only [α, β]; field_simp
  have hα2 : α ^ 2 = κ ^ 2 * p ^ 2 := by simp only [α]; ring
  have hβ2 : β ^ 2 = q ^ 2 / κ ^ 2 := by simp only [β]; rw [div_pow]
  rw [hexp, hαβ, hα2, hβ2, hsymm] at h0
  have hP := mul_le_mul_of_nonneg_left (hell g).2 (by positivity : (0 : ℝ) ≤ κ ^ 2 * p ^ 2)
  have hQ := mul_le_mul_of_nonneg_left (hell c).2 (by positivity : (0 : ℝ) ≤ q ^ 2 / κ ^ 2)
  have e1 : Λ / κ ^ 2 * (q ^ 2 * euclideanSq c) = q ^ 2 / κ ^ 2 * (Λ * euclideanSq c) := by ring
  rw [hM, e1]
  nlinarith

/-- Dominated convergence for multipliers `c_n` with `|c_n| ≤ 1`, eventually `1` on `S`. -/
theorem tendsto_setIntegral_sq_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α}
    (hS : MeasurableSet S) {F : α → ℝ} (hF : IntegrableOn F S μ) {c : ℕ → α → ℝ}
    (hc : ∀ n, AEStronglyMeasurable (c n) (μ.restrict S)) (hc1 : ∀ n x, |c n x| ≤ 1)
    (hlim : ∀ x ∈ S, ∀ᶠ n in atTop, c n x = 1) :
    Tendsto (fun n => ∫ x in S, c n x ^ 2 * F x ∂μ) atTop (𝓝 (∫ x in S, F x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
    (fun n => ((hc n).pow 2).mul hF.aestronglyMeasurable) hF.norm (fun n => ?_) ?_
  · refine Eventually.of_forall fun x => ?_
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    have : c n x ^ 2 ≤ 1 := by
      have := hc1 n x
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
    exact mul_le_of_le_one_left (norm_nonneg _) this
  · refine (ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx => ?_)
    exact tendsto_const_nhds.congr' ((hlim x hx).mono fun n hn => by simp [hn])

theorem layerCutoff_eventually_one {r : ℝ} (hr : 0 < r) {x : Vec d}
    (hx : x ∈ ball (0 : Vec d) r) :
    ∀ᶠ n in atTop, layerCutoff (d := d) r (layerScale r n) x = 1 := by
  have hs := (mem_ball_zero_iff_sq hr).1 hx
  have hsm : Real.sqrt (euclideanSq x) < r := (Real.sqrt_lt' hr).2 hs
  have hlim : Tendsto (fun n => r - 2 * layerScale r n) atTop (𝓝 r) := by
    simpa using (tendsto_layerScale r).const_mul 2 |>.const_sub r
  filter_upwards [hlim.eventually (lt_mem_nhds hsm)] with n hn
  obtain ⟨-, -, -, -, -, hone, -⟩ :=
    layerCutoff_spec (d := d) (layerScale_pos hr n) (layerScale_le hr n)
  refine hone x (mem_euclideanBall_zero_iff.2 ?_)
  have h2 : Real.sqrt (euclideanSq x) ^ 2 = euclideanSq x := Real.sq_sqrt (euclideanSq_nonneg' x)
  nlinarith [Real.sqrt_nonneg (euclideanSq x)]

/-! ### Young's inequality of the book's proof -/

/-- **Young's inequality of (E.14)**: for `A` symmetric with `|ξ|² ≤ ξ·Aξ ≤ Λ|ξ|²` and
`0 < ε < 1`, `ε η² |g|² - Λ/(1-ε) w² |e|² ≤ Ag · (η² g + 2 η w e)`. -/
theorem young_flux_lower {Λ ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {A : Mat d}
    (hsym : A.transpose = A)
    (hell : ∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) ∧ dot ξ (A.mulVec ξ) ≤ Λ * euclideanSq ξ)
    (g e : Vec d) (η w : ℝ) :
    ε * (η ^ 2 * euclideanSq g) - Λ / (1 - ε) * (w ^ 2 * euclideanSq e) ≤
      ∑ i, (A.mulVec g) i * (η ^ 2 * g i + 2 * η * w * e i) := by
  have hsymm : dot g (A.mulVec e) = dot e (A.mulVec g) := by
    have h := Matrix.dotProduct_mulVec g A e
    rw [← Matrix.mulVec_transpose, hsym, dotProduct_comm (A.mulVec g) e] at h
    exact h
  have hexp : ∀ α β : ℝ, dot (α • g + β • e) (A.mulVec (α • g + β • e)) =
      α ^ 2 * dot g (A.mulVec g) + α * β * dot g (A.mulVec e) +
        α * β * dot e (A.mulVec g) + β ^ 2 * dot e (A.mulVec e) := by
    intro α β
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dot, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsum : ∑ i, (A.mulVec g) i * (η ^ 2 * g i + 2 * η * w * e i) =
      η ^ 2 * dot g (A.mulVec g) + 2 * η * w * dot e (A.mulVec g) := by
    simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  have hq0 : 0 ≤ dot (((1 - ε) * η) • g + w • e) (A.mulVec (((1 - ε) * η) • g + w • e)) :=
    (euclideanSq_nonneg' _).trans (hell _).1
  have hq1 := hexp ((1 - ε) * η) w
  have hP := (hell g).1
  have hQ := (hell e).2
  have h1ε : 0 < 1 - ε := by linarith
  have hkey : (1 - ε) * (ε * (η ^ 2 * euclideanSq g) - Λ / (1 - ε) * (w ^ 2 * euclideanSq e)) ≤
      (1 - ε) * (η ^ 2 * dot g (A.mulVec g) + 2 * η * w * dot e (A.mulVec g)) := by
    have e1 : (1 - ε) * (ε * (η ^ 2 * euclideanSq g) - Λ / (1 - ε) * (w ^ 2 * euclideanSq e)) =
        ε * (1 - ε) * η ^ 2 * euclideanSq g - Λ * (w ^ 2 * euclideanSq e) := by
      field_simp
    have hP' := mul_le_mul_of_nonneg_left hP
      (mul_nonneg (mul_nonneg hε0.le h1ε.le) (sq_nonneg η))
    have hQ' := mul_le_mul_of_nonneg_left hQ (sq_nonneg w)
    rw [hsymm] at hq1
    rw [e1]
    linarith [hq0, hq1]
  exact le_of_mul_le_mul_left hkey h1ε

/-! ### The time cutoff -/

/-- A smooth time cutoff, equal to `1` near `[s, t]`, with compact support in `(t₁, t₂)`. -/
theorem exists_timeCutoff {t₁ t₂ s t : ℝ} (h1 : t₁ < s) (h2 : s ≤ t) (h3 : t < t₂) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo t₁ t₂ ∧
      ∀ τ ∈ Icc s t, θ =ᶠ[𝓝 τ] fun _ => 1 := by
  set γ := min (s - t₁) (t₂ - t) / 3 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; exact div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  have hγ1 : 3 * γ ≤ s - t₁ := by rw [hγ]; linarith [min_le_left (s - t₁) (t₂ - t)]
  have hγ2 : 3 * γ ≤ t₂ - t := by rw [hγ]; linarith [min_le_right (s - t₁) (t₂ - t)]
  let f : ContDiffBump ((s + t) / 2) :=
    ⟨(t - s) / 2 + γ, (t - s) / 2 + 2 * γ, by linarith, by linarith⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, ?_, fun τ hτ => ?_⟩
  · rw [f.tsupport_eq, Real.closedBall_eq_Icc]
    intro x hx
    simp only [f, Set.mem_Icc] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have hb : τ ∈ Metric.ball ((s + t) / 2) f.rIn := by
      rw [Real.ball_eq_Ioo]
      simp only [f, Set.mem_Ioo]
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    exact f.eventuallyEq_one_of_mem_ball hb

end EnergyE4

end QSH
