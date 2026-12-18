import QuantitativeStochasticHomogenization.Ch04.Sec03.AnisotropicGaussian

/-!
# Proposition 4.27: the kernels in the metric of `ā`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27 (pp. 182–186), Steps 1-4, in the coordinates `x = Q y` of the gap
erratum E-4.27-S6 (`Q = ā^{1/2}`, `D = det Q`).

Here `Q` is any invertible matrix; the choice `Q = ā^{1/2}` is made where the pieces are used.
Radial functions in the metric of `ā` are written in the variable `v = |Q⁻¹x|²`, which is a smooth
quadratic form (`p427Quad`).

* `p427AdaptedHeatKernel`: `Φ^ā(t, x) = D⁻¹ Φ(t, Q⁻¹x)`; `p427AdaptedHeatPotential`:
  `H^ā = ∫_{r²}^{R²} Φ^ā(t, ·) dt = D⁻¹ H(Q⁻¹ ·)` (`p427AdaptedHeatPotential_eq`).
* `p427Green`: `G^ā(x) = -(2πD)⁻¹ log |Q⁻¹x| = -(4πD)⁻¹ log |Q⁻¹x|²` (`d = 2`, (4.156)).
* `p427Cutoff`: `η^ā(x) = η̂(|Q⁻¹x|²)` for a radial profile `η̂`.
* `p427Psi`: `Ψ(x) = (4πD)⁻¹ ∫_{|Q⁻¹x|²}^{b} η̂(v)/v dv`, the potential of item 4 of the erratum.
  It is smooth with compact support (`isSpatialTest_p427Psi`) and `∇Ψ = η^ā ∇G^ā`
  (`coordinateDerivative_p427Psi_eq`).
* The change of variables for the derivative bounds (4.152), (4.155) and (4.158):
  `‖∇^m [A f(Q ·)](x)‖ ≤ ‖A‖ ‖∇^m f(Qx)‖ ‖Q‖^m` (`norm_iteratedFDeriv_adapted_le`), and the chain
  rule for gradients `∇[f(Q ·)](x) = Qᵀ ∇f(Qx)` (`p427_gradient_comp_mulVec`).
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The linear change of variables -/

/-- `x ↦ Q x` as a continuous linear map. -/
def p427MulVecCLM (Q : Mat d) : Vec d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin Q)

theorem p427MulVecCLM_apply (Q : Mat d) (x : Vec d) : p427MulVecCLM Q x = Q *ᵥ x := rfl

/-- **Change of variables in the derivatives** (fill):
`‖∇^m [f(Q ·)](x)‖ ≤ ‖∇^m f(Qx)‖ ‖Q‖^m`. -/
theorem norm_iteratedFDeriv_comp_mulVec_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] (Q : Mat d) {f : Vec d → G} (hf : ContDiff ℝ ∞ f) (m : ℕ) (x : Vec d) :
    ‖iteratedFDeriv ℝ m (fun y => f (Q *ᵥ y)) x‖ ≤
      ‖iteratedFDeriv ℝ m f (Q *ᵥ x)‖ * ‖p427MulVecCLM Q‖ ^ m := by
  have h := (p427MulVecCLM Q).iteratedFDeriv_comp_right hf x (i := m)
    (by exact_mod_cast le_top)
  have e : (fun y => f (Q *ᵥ y)) = f ∘ p427MulVecCLM Q := rfl
  rw [e, h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
  simp [p427MulVecCLM_apply]

/-- `‖∇^m [A f(Q ·)](x)‖ ≤ ‖A‖ ‖∇^m f(Qx)‖ ‖Q‖^m` for vector fields. -/
theorem norm_iteratedFDeriv_mulVec_comp_le (A Q : Mat d) {f : Vec d → Vec d}
    (hf : ContDiff ℝ ∞ f) (m : ℕ) (x : Vec d) :
    ‖iteratedFDeriv ℝ m (fun y => A *ᵥ f (Q *ᵥ y)) x‖ ≤
      ‖p427MulVecCLM A‖ * (‖iteratedFDeriv ℝ m f (Q *ᵥ x)‖ * ‖p427MulVecCLM Q‖ ^ m) := by
  have hg : ContDiff ℝ ∞ (fun y => f (Q *ᵥ y)) := hf.comp (p427MulVecCLM Q).contDiff
  have e : (fun y => A *ᵥ f (Q *ᵥ y)) = p427MulVecCLM A ∘ fun y => f (Q *ᵥ y) := rfl
  rw [e]
  refine ((p427MulVecCLM A).norm_iteratedFDeriv_comp_left (x := x) (n := m) hg.contDiffAt
    (by exact_mod_cast le_top)).trans ?_
  exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_comp_mulVec_le Q hf m x) (norm_nonneg _)

/-- Departure from the printed proof (erratum E-4.27-S6): the printed bounds (4.152), (4.155) and (4.158) are
stated for the isotropic pieces; in the metric of `ā` the pieces are `y ↦ A f(Q⁻¹ y)` (with
`A = D⁻¹ Q⁻ᵀ` for gradients, `A = 1` for cutoffs), and every bound `‖∇^m f‖ ≤ B` on a set `S`
gives `‖∇^m [A f(Q⁻¹ ·)]‖ ≤ ‖A‖ B ‖Q⁻¹‖^m` on `Q S` (change of variables `x = Q y`, constants
`C(Λ)`). Printed proof otherwise. -/
theorem norm_iteratedFDeriv_adapted_le (A Q : Mat d) {f : Vec d → Vec d} (hf : ContDiff ℝ ∞ f)
    {S : Set (Vec d)} {m : ℕ} {B : ℝ} (hB : ∀ y ∈ S, ‖iteratedFDeriv ℝ m f y‖ ≤ B)
    {x : Vec d} (hx : Q *ᵥ x ∈ S) :
    ‖iteratedFDeriv ℝ m (fun y => A *ᵥ f (Q *ᵥ y)) x‖ ≤
      ‖p427MulVecCLM A‖ * (B * ‖p427MulVecCLM Q‖ ^ m) :=
  (norm_iteratedFDeriv_mulVec_comp_le A Q hf m x).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hB _ hx) (pow_nonneg (norm_nonneg _) _)) (norm_nonneg _))

/-- **The chain rule for gradients**: `∇[f(Q ·)](x) = Qᵀ ∇f(Qx)`. -/
theorem p427_gradient_comp_mulVec (Q : Mat d) {f : Vec d → ℝ} (hf : Differentiable ℝ f)
    (x : Vec d) :
    gradient (fun y => f (Q *ᵥ y)) x = Q.transpose *ᵥ gradient f (Q *ᵥ x) := by
  funext i
  have h : HasFDerivAt (fun y => f (Q *ᵥ y)) ((fderiv ℝ f (Q *ᵥ x)).comp (p427MulVecCLM Q)) x :=
    (hf (Q *ᵥ x)).hasFDerivAt.comp x (p427MulVecCLM Q).hasFDerivAt
  show coordinateDerivative i (fun y => f (Q *ᵥ y)) x =
    ∑ j, Q.transpose i j * coordinateDerivative j f (Q *ᵥ x)
  unfold coordinateDerivative
  rw [h.fderiv, ContinuousLinearMap.comp_apply, p427MulVecCLM_apply,
    fderiv_apply_eq_sum_coordinateDerivative (χ := f)]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp [Matrix.mulVec, dotProduct, unitVector, Pi.single_apply, Matrix.transpose_apply]

/-! ## The heat kernel and the heat potential in the metric of `ā` -/

/-- Departure from the printed proof (erratum E-4.27-S6): the heat kernel of `∂_t = ∇·ā∇`,
`Φ^ā(t, x) = D⁻¹ Φ(t, Q⁻¹x)` with `Q = ā^{1/2}` and `D = det Q`, in place of the printed `Φ`. -/
def p427AdaptedHeatKernel (Q : Mat d) (t : ℝ) (x : Vec d) : ℝ :=
  |Q.det|⁻¹ * euclideanHeatKernel t (Q⁻¹ *ᵥ x)

/-- The printed `H = ∫_{r²}^{R²} Φ(t, ·) dt` of (4.150). -/
def p427HeatPotential (r R : ℝ) (y : Vec d) : ℝ :=
  ∫ t in r ^ 2..R ^ 2, euclideanHeatKernel t y

/-- Departure from the printed proof (erratum E-4.27-S6): `H^ā = ∫_{r²}^{R²} Φ^ā(t, ·) dt`, in place of the
printed `H` of (4.150). -/
def p427AdaptedHeatPotential (Q : Mat d) (r R : ℝ) (x : Vec d) : ℝ :=
  ∫ t in r ^ 2..R ^ 2, p427AdaptedHeatKernel Q t x

/-- Departure from the printed proof (erratum E-4.27-S6): `H^ā = D⁻¹ H(Q⁻¹ ·)`, so the printed bounds on `H`
transfer through `norm_iteratedFDeriv_adapted_le`. -/
theorem p427AdaptedHeatPotential_eq (Q : Mat d) (r R : ℝ) (x : Vec d) :
    p427AdaptedHeatPotential Q r R x = |Q.det|⁻¹ * p427HeatPotential r R (Q⁻¹ *ᵥ x) := by
  unfold p427AdaptedHeatPotential p427AdaptedHeatKernel p427HeatPotential
  exact intervalIntegral.integral_const_mul _ _

/-! ## The radial profiles -/

/-- Departure from the printed proof (erratum E-4.27-S6): the radial variable of the metric of `ā` is the quadratic
form `|Q⁻¹x|²`, in place of the printed `|x|` of the radial pieces `η_k` and `G`. -/
def p427Quad (Q : Mat d) (x : Vec d) : ℝ := euclideanSq (Q⁻¹ *ᵥ x)

/-- Departure from the printed proof (erratum E-4.27-S6): the variable `|Q⁻¹x|²` of the metric of `ā` is smooth
(fill: a quadratic form), where the printed `|x|` is smooth only away from `0`. -/
theorem contDiff_p427Quad (Q : Mat d) : ContDiff ℝ ∞ (p427Quad Q) := by
  have hL : ContDiff ℝ ∞ fun x : Vec d => Q⁻¹ *ᵥ x := contDiff_mulVec Q⁻¹
  have h : p427Quad Q = fun x => ∑ i, (Q⁻¹ *ᵥ x) i * (Q⁻¹ *ᵥ x) i := rfl
  rw [h]
  exact ContDiff.sum fun i _ =>
    ((contDiff_apply ℝ ℝ i).comp hL).mul ((contDiff_apply ℝ ℝ i).comp hL)

/-- Departure from the printed proof (erratum E-4.27-S6): the Green function of `-∇·ā∇` in `d = 2`,
`G^ā(x) = D⁻¹ G(Q⁻¹x) = -(4πD)⁻¹ log |Q⁻¹x|²`, in place of the printed `G` of (4.156). -/
def p427Green (Q : Mat d) (x : Vec d) : ℝ :=
  -(4 * Real.pi * |Q.det|)⁻¹ * Real.log (p427Quad Q x)

/-- Departure from the printed proof (erratum E-4.27-S6): the cutoff `η^ā = η ∘ Q⁻¹` of a radial cutoff `η`,
written with the profile `η̂(v) = η(√v)`: `η^ā(x) = η̂(|Q⁻¹x|²)`. -/
def p427Cutoff (Q : Mat d) (η : ℝ → ℝ) (x : Vec d) : ℝ := η (p427Quad Q x)

/-- The density `η̂(v)/v`. -/
def p427RadialDensity (η : ℝ → ℝ) (v : ℝ) : ℝ := η v / v

/-- The primitive `∫_0^u η̂(v)/v dv`. -/
def p427RadialPrimitive (η : ℝ → ℝ) (u : ℝ) : ℝ := ∫ v in (0 : ℝ)..u, p427RadialDensity η v

theorem contDiff_p427RadialDensity {η : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hη : ContDiff ℝ ∞ η)
    (h0 : ∀ v, v < a → η v = 0) : ContDiff ℝ ∞ (p427RadialDensity η) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  rcases lt_or_ge v a with hv | hv
  · have hev : p427RadialDensity η =ᶠ[𝓝 v] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hv] with w hw
      simp only [p427RadialDensity, h0 w hw, zero_div]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · exact hη.contDiffAt.div contDiffAt_id (ha.trans_le hv).ne'

theorem hasDerivAt_p427RadialPrimitive {η : ℝ → ℝ} (hc : Continuous (p427RadialDensity η))
    (u : ℝ) : HasDerivAt (p427RadialPrimitive η) (p427RadialDensity η u) u :=
  (hc.integral_hasStrictDerivAt 0 u).hasDerivAt

theorem contDiff_p427RadialPrimitive {η : ℝ → ℝ} (hk : ContDiff ℝ ∞ (p427RadialDensity η)) :
    ContDiff ℝ ∞ (p427RadialPrimitive η) := by
  have hc := hk.continuous
  have hd : deriv (p427RadialPrimitive η) = p427RadialDensity η :=
    funext fun u => (hasDerivAt_p427RadialPrimitive hc u).deriv
  rw [contDiff_infty_iff_deriv, hd]
  exact ⟨fun u => (hasDerivAt_p427RadialPrimitive hc u).differentiableAt, hk⟩

/-! ## The potential `Ψ` of item 4 of the erratum -/

/-- Departure from the printed proof (erratum E-4.27-S6), item 4: the potential
`Ψ(x) = -∫_{|Q⁻¹x|}^∞ η(σ) g'(σ) dσ` with `g(ρ) = -(2πD)⁻¹ log ρ`, written in the variable
`v = σ²`: `Ψ(x) = (4πD)⁻¹ ∫_{|Q⁻¹x|²}^{b} η̂(v)/v dv` when `η̂ = 0` beyond `b`. New: the printed
proof has no `Ψ`. -/
def p427Psi (Q : Mat d) (η : ℝ → ℝ) (b : ℝ) (x : Vec d) : ℝ :=
  (4 * Real.pi * |Q.det|)⁻¹ * (p427RadialPrimitive η b - p427RadialPrimitive η (p427Quad Q x))

/-- Departure from the printed proof (erratum E-4.27-S6), item 4: `Ψ` is smooth (fill: the primitive of the smooth
density `η̂(v)/v` composed with `|Q⁻¹x|²`). New: the printed proof has no `Ψ`. -/
theorem contDiff_p427Psi (Q : Mat d) {η : ℝ → ℝ} (hk : ContDiff ℝ ∞ (p427RadialDensity η))
    (b : ℝ) : ContDiff ℝ ∞ (p427Psi Q η b) :=
  contDiff_const.mul (contDiff_const.sub
    ((contDiff_p427RadialPrimitive hk).comp (contDiff_p427Quad Q)))

/-- Departure from the printed proof (erratum E-4.27-S6), item 4: the chain rule for `Ψ` in the variable
`v = |Q⁻¹x|²`, `∂_iΨ = -(4πD)⁻¹ (η̂(v)/v) ∂_i v`. New: the printed proof has no `Ψ`. -/
theorem coordinateDerivative_p427Psi (Q : Mat d) {η : ℝ → ℝ}
    (hc : Continuous (p427RadialDensity η)) (b : ℝ) (i : Fin d) (x : Vec d) :
    coordinateDerivative i (p427Psi Q η b) x =
      -(4 * Real.pi * |Q.det|)⁻¹ *
        (p427RadialDensity η (p427Quad Q x) * coordinateDerivative i (p427Quad Q) x) := by
  have hq : HasFDerivAt (p427Quad Q) (fderiv ℝ (p427Quad Q) x) x :=
    ((contDiff_p427Quad Q).differentiable (by simp) x).hasFDerivAt
  have hP := (hasDerivAt_p427RadialPrimitive hc (p427Quad Q x)).comp_hasFDerivAt x hq
  have hΨ : HasFDerivAt (p427Psi Q η b) ((4 * Real.pi * |Q.det|)⁻¹ •
      -(p427RadialDensity η (p427Quad Q x) • fderiv ℝ (p427Quad Q) x)) x :=
    (hP.const_sub (p427RadialPrimitive η b)).const_mul ((4 * Real.pi * |Q.det|)⁻¹)
  unfold coordinateDerivative
  rw [hΨ.fderiv, smul_apply, neg_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Departure from the printed proof (erratum E-4.27-S6): the gradient of `G^ā` in the variable `v = |Q⁻¹x|²`,
`∂_iG^ā = -(4πD)⁻¹ v⁻¹ ∂_i v` for `v ≠ 0`, in place of the gradient of `G` of (4.156). -/
theorem coordinateDerivative_p427Green (Q : Mat d) (i : Fin d) {x : Vec d}
    (hx : p427Quad Q x ≠ 0) :
    coordinateDerivative i (p427Green Q) x =
      -(4 * Real.pi * |Q.det|)⁻¹ *
        ((p427Quad Q x)⁻¹ * coordinateDerivative i (p427Quad Q) x) := by
  have hq : HasFDerivAt (p427Quad Q) (fderiv ℝ (p427Quad Q) x) x :=
    ((contDiff_p427Quad Q).differentiable (by simp) x).hasFDerivAt
  have hl := (Real.hasDerivAt_log hx).comp_hasFDerivAt x hq
  have hG : HasFDerivAt (p427Green Q) ((-(4 * Real.pi * |Q.det|)⁻¹) •
      ((p427Quad Q x)⁻¹ • fderiv ℝ (p427Quad Q) x)) x :=
    hl.const_mul (-(4 * Real.pi * |Q.det|)⁻¹)
  unfold coordinateDerivative
  rw [hG.fderiv, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

/-- Departure from the printed proof (erratum E-4.27-S6), item 4: `∇Ψ = η^ā ∇G^ā` (fill: the chain rule in the
variable `v = |Q⁻¹x|²`; both sides vanish where `η̂(|Q⁻¹x|²) = 0`, in particular near `x = 0`). -/
theorem coordinateDerivative_p427Psi_eq (Q : Mat d) {η : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0) (b : ℝ) (i : Fin d) (x : Vec d) :
    coordinateDerivative i (p427Psi Q η b) x =
      p427Cutoff Q η x * coordinateDerivative i (p427Green Q) x := by
  have hk := contDiff_p427RadialDensity ha hη h0
  rw [coordinateDerivative_p427Psi Q hk.continuous]
  rcases lt_or_ge (p427Quad Q x) a with hlt | hge
  · simp only [p427Cutoff, p427RadialDensity, h0 _ hlt, zero_div, zero_mul, mul_zero]
  · have hpos : 0 < p427Quad Q x := ha.trans_le hge
    rw [coordinateDerivative_p427Green Q i hpos.ne']
    simp only [p427Cutoff, p427RadialDensity]
    ring

/-- Departure from the printed proof (erratum E-4.27-S6), item 4: `Ψ = 0` where `|Q⁻¹x|² ≥ b`, i.e. outside an
ellipse of the metric of `ā` in place of a ball. New: the printed proof has no `Ψ`. -/
theorem p427Psi_eq_zero (Q : Mat d) {η : ℝ → ℝ} (hc : Continuous (p427RadialDensity η))
    {b : ℝ} (h1 : ∀ v, b ≤ v → η v = 0) {x : Vec d} (hx : b ≤ p427Quad Q x) :
    p427Psi Q η b x = 0 := by
  have hz : ∫ v in b..p427Quad Q x, p427RadialDensity η v = 0 := by
    have heq : EqOn (p427RadialDensity η) (fun _ => (0 : ℝ)) (uIcc b (p427Quad Q x)) :=
      fun v hv => by
        rw [Set.uIcc_of_le hx] at hv
        simp only [p427RadialDensity, h1 v hv.1, zero_div]
    rw [intervalIntegral.integral_congr heq]
    simp
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 b)
    (hc.intervalIntegrable b (p427Quad Q x))
  unfold p427Psi p427RadialPrimitive
  rw [← hadd, hz, add_zero, sub_self, mul_zero]

theorem p427_abs_apply_le (v : Vec d) (i : Fin d) : |v i| ≤ euclideanNorm v := by
  unfold euclideanNorm euclideanSq dot
  apply Real.abs_le_sqrt
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

theorem p427_norm_le_euclideanNorm (v : Vec d) : ‖v‖ ≤ euclideanNorm v :=
  (pi_norm_le_iff_of_nonneg (BaseExponent.euclideanNorm_nonneg v)).mpr fun i => by
    rw [Real.norm_eq_abs]
    exact p427_abs_apply_le v i

/-- Departure from the printed proof (erratum E-4.27-S6), item 4: `Ψ` has compact support, in the ball of radius
`‖Q‖ √|b|` that contains the ellipse `{|Q⁻¹x|² < b}` (fill). New: the printed proof has no `Ψ`. -/
theorem hasCompactSupport_p427Psi {Q : Mat d} (hQ : IsUnit Q.det) {η : ℝ → ℝ}
    (hc : Continuous (p427RadialDensity η)) {b : ℝ} (h1 : ∀ v, b ≤ v → η v = 0) :
    HasCompactSupport (p427Psi Q η b) := by
  refine HasCompactSupport.intro
    (isCompact_closedBall (0 : Vec d) (‖p427MulVecCLM Q‖ * Real.sqrt |b|)) fun x hx => ?_
  refine p427Psi_eq_zero Q hc h1 ?_
  by_contra hlt0
  have hlt : p427Quad Q x < b := not_le.mp hlt0
  apply hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx' : x = Q *ᵥ (Q⁻¹ *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hQ, Matrix.one_mulVec]
  calc ‖x‖ = ‖p427MulVecCLM Q (Q⁻¹ *ᵥ x)‖ := by rw [p427MulVecCLM_apply, ← hx']
    _ ≤ ‖p427MulVecCLM Q‖ * ‖Q⁻¹ *ᵥ x‖ := (p427MulVecCLM Q).le_opNorm _
    _ ≤ ‖p427MulVecCLM Q‖ * Real.sqrt |b| := by
        refine mul_le_mul_of_nonneg_left ((p427_norm_le_euclideanNorm _).trans ?_)
          (norm_nonneg _)
        unfold euclideanNorm
        exact Real.sqrt_le_sqrt (hlt.le.trans (le_abs_self b))

/-- Departure from the printed proof (erratum E-4.27-S6), item 4: `Ψ ∈ C_c^∞(ℝ^d)` for an invertible `Q` and a
smooth profile `η̂` vanishing on `(-∞, a)` and on `[b, ∞)`, `a > 0`. With
`coordinateDerivative_p427Psi_eq` this is the test function of the corrector equation in
`Y_k = -∫ ∇Ψ_k · Ξ_e`. -/
theorem isSpatialTest_p427Psi {Q : Mat d} (hQ : IsUnit Q.det) {η : ℝ → ℝ} {a b : ℝ}
    (ha : 0 < a) (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0)
    (h1 : ∀ v, b ≤ v → η v = 0) : IsSpatialTest Set.univ (p427Psi Q η b) := by
  have hk := contDiff_p427RadialDensity ha hη h0
  exact ⟨contDiff_p427Psi Q hk b, hasCompactSupport_p427Psi hQ hk.continuous h1,
    Set.subset_univ _⟩

end QSH
