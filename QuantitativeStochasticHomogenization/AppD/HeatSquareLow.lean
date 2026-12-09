import QuantitativeStochasticHomogenization.AppD.HeatSquareMaximal
import QuantitativeStochasticHomogenization.AppD.HeatEnergyIdentity
import QuantitativeStochasticHomogenization.AppD.HeatFlowLp
import QuantitativeStochasticHomogenization.AppD.HeatKernelMajorant
import QuantitativeStochasticHomogenization.AppD.PropositionD2
import PDEFoundation.Sobolev.Trace.Model.ExtJensen

/-!
# Appendix D: Proposition D.2 for `α ∈ ℕ`, the estimate (D.8) for `q ∈ (1, 2]`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, proof of Proposition D.2 for `α ∈ ℕ`, Step 2: for `q ∈ (1, 2]` and `k ≥ 1` there is
`C(k, q, d)` such that for every smooth compactly supported `f`,
`‖(∫_0^∞ t^k |∇^k(Φ(t, ·) ∗ f)|² dt/t)^{1/2}‖_{L^q(ℝ^d)} ≤ C ‖f‖_{L^q(ℝ^d)}` (D.8)
(`heatSquareFunction_lq_le_of_le_two`).

We follow the book, with `v(t, x) = (Φ(t, ·) ∗ f)(x)`, step by step.
* (D.11), regularized as in the book: `|v|^{q-2} v` is replaced by `(|v| + ε)^{q-2} v`
  (`regPowDeriv`), with primitive `φ_ε` (`regPow`) and dissipation `W_ε = φ_ε''(v) |∇v|²`, which is
  `(Δ - ∂ₜ) φ_ε(v)` since `v` solves the heat equation; then
  `|∇v|² ≤ (|v| + ε)^{2-q} W_ε / (q(q - 1))` (`regPowDeriv2_mul_rpow_ge`).
* Integration by parts, `∇^{k+1} v(t) = ∇^k Φ(t/2, ·) ∗ ∇v(t/2)`, and Hölder's inequality with the
  weights `g_k(t, ·)` and `Φ(t, ·)` (`heatGradSq_succ_pointwise_le`).
* (D.9) for `g_k` (`lintegral_heatMaximalKernel_mul_regBase_le`, whose docstring writes out the
  steps the book leaves implicit, marked FILL), giving the pointwise bound.
* Hölder's inequality in `x` with the exponents `2/(2 - q)` and `2/q`, the contraction of the `L¹`
  norm `∫_0^∞ ∫ W_ε ≤ ‖f‖^q_{L^q}` (`lintegral_dissipation_le`), and Lemma D.4
  (`lintegral_heatSquare_rpow_le_of_le_two`). The limit `ε → 0` is taken at the end, on balls (which
  have finite measure); for `q = 2` there is no `ε`-dependence left and no Hölder inequality.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The book's regularization `(|v| + ε)^{q-2} v` of `|v|^{q-2} v` -/

section RegPow

variable {q ε : ℝ}

/-- `Ψ(a) = a^q - ε^q - q/(q-1) ε (a^{q-1} - ε^{q-1})`, with `Ψ'(a) = q a^{q-2} (a - ε)`. -/
def regPowAux (q ε a : ℝ) : ℝ := a ^ q - ε ^ q - q / (q - 1) * ε * (a ^ (q - 1) - ε ^ (q - 1))

/-- `φ_ε(z) = Ψ(|z| + ε)`, the primitive vanishing at `0` of the book's regularization
`φ_ε'(z) = q (|z| + ε)^{q-2} z` of `q |z|^{q-2} z`. -/
def regPow (q ε z : ℝ) : ℝ := regPowAux q ε (|z| + ε)

/-- `φ_ε'(z) = q (|z| + ε)^{q-2} z`: the book's `(|v| + ε)^{q-2} v` in place of `|v|^{q-2} v`. -/
def regPowDeriv (q ε z : ℝ) : ℝ := q * (|z| + ε) ^ (q - 2) * z

/-- `φ_ε''(z) = q (|z| + ε)^{q-3} ((q - 1) |z| + ε)`. -/
def regPowDeriv2 (q ε z : ℝ) : ℝ := q * (|z| + ε) ^ (q - 3) * ((q - 1) * |z| + ε)

theorem regBase_pos (hε : 0 < ε) (z : ℝ) : 0 < |z| + ε := by positivity

theorem hasDerivAt_regPowAux (hq : 1 < q) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (regPowAux q ε) (q * a ^ (q - 2) * (a - ε)) a := by
  have h1 := Real.hasDerivAt_rpow_const (x := a) (p := q) (Or.inl ha.ne')
  have h2 := Real.hasDerivAt_rpow_const (x := a) (p := q - 1) (Or.inl ha.ne')
  have h := (h1.sub_const (ε ^ q)).sub
    ((h2.sub_const (ε ^ (q - 1))).const_mul (q / (q - 1) * ε))
  refine h.congr_deriv ?_
  have hq1 : q - 1 ≠ 0 := by linarith
  have e1 : a ^ (q - 1) = a ^ (q - 2) * a := by
    rw [← Real.rpow_add_one ha.ne']
    ring_nf
  have e2 : q - 1 - 1 = q - 2 := by ring
  have e3 : q / (q - 1) * ε * ((q - 1) * a ^ (q - 2)) = q * ε * a ^ (q - 2) := by
    rw [show q / (q - 1) * ε * ((q - 1) * a ^ (q - 2)) =
      q / (q - 1) * (q - 1) * ε * a ^ (q - 2) by ring, div_mul_cancel₀ q hq1]
  rw [e2, e3, e1]
  ring

theorem regPowAux_self : regPowAux q ε ε = 0 := by
  simp [regPowAux]

/-- A function of `|z|` given by `g` on `z ≥ 0` and by `h` on `z ≤ 0` has the common derivative
of the two pieces. -/
theorem hasDerivAt_of_branches {f g h : ℝ → ℝ} {z D : ℝ} (hfg : ∀ y, 0 ≤ y → f y = g y)
    (hfh : ∀ y, y ≤ 0 → f y = h y) (hg : 0 ≤ z → HasDerivAt g D z)
    (hh : z ≤ 0 → HasDerivAt h D z) : HasDerivAt f D z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · refine (hh hz.le).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hz] with y hy
    exact hfh y (le_of_lt hy)
  · have h1 : HasDerivWithinAt f D (Ici 0) 0 :=
      (hg le_rfl).hasDerivWithinAt.congr (fun y hy => hfg y hy) (hfg 0 le_rfl)
    have h2 : HasDerivWithinAt f D (Iic 0) 0 :=
      (hh le_rfl).hasDerivWithinAt.congr (fun y hy => hfh y hy) (hfh 0 le_rfl)
    have h3 := h2.union h1
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h3
  · refine (hg hz.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz] with y hy
    exact hfg y (le_of_lt hy)

theorem hasDerivAt_regPow (hε : 0 < ε) (hq : 1 < q) (z : ℝ) :
    HasDerivAt (regPow q ε) (regPowDeriv q ε z) z := by
  refine hasDerivAt_of_branches (g := fun y => regPowAux q ε (y + ε))
    (h := fun y => regPowAux q ε (ε - y)) (fun y hy => ?_) (fun y hy => ?_) (fun hz => ?_)
    (fun hz => ?_)
  · show regPowAux q ε (|y| + ε) = regPowAux q ε (y + ε)
    rw [abs_of_nonneg hy]
  · show regPowAux q ε (|y| + ε) = regPowAux q ε (ε - y)
    rw [abs_of_nonpos hy, neg_add_eq_sub]
  · refine (HasDerivAt.comp_add_const z ε (hasDerivAt_regPowAux hq (by positivity))).congr_deriv ?_
    unfold regPowDeriv
    rw [abs_of_nonneg hz]
    ring
  · refine (HasDerivAt.comp_const_sub ε z
      (hasDerivAt_regPowAux hq (by linarith))).congr_deriv ?_
    unfold regPowDeriv
    rw [abs_of_nonpos hz, neg_add_eq_sub]
    ring

theorem hasDerivAt_regPowDeriv (hε : 0 < ε) (z : ℝ) :
    HasDerivAt (regPowDeriv q ε) (regPowDeriv2 q ε z) z := by
  refine hasDerivAt_of_branches (g := fun y => q * (y + ε) ^ (q - 2) * y)
    (h := fun y => q * (ε - y) ^ (q - 2) * y) (fun y hy => ?_) (fun y hy => ?_) (fun hz => ?_)
    (fun hz => ?_)
  · show q * (|y| + ε) ^ (q - 2) * y = q * (y + ε) ^ (q - 2) * y
    rw [abs_of_nonneg hy]
  · show q * (|y| + ε) ^ (q - 2) * y = q * (ε - y) ^ (q - 2) * y
    rw [abs_of_nonpos hy, neg_add_eq_sub]
  · have hA : 0 < z + ε := by positivity
    have h := ((HasDerivAt.comp_add_const z ε
      (Real.hasDerivAt_rpow_const (p := q - 2) (Or.inl hA.ne'))).const_mul q).mul
      (hasDerivAt_id' z)
    refine h.congr_deriv ?_
    have e : (z + ε) ^ (q - 2) = (z + ε) ^ (q - 3) * (z + ε) := by
      rw [← Real.rpow_add_one hA.ne']
      ring_nf
    unfold regPowDeriv2
    rw [abs_of_nonneg hz, show q - 2 - 1 = q - 3 by ring, e]
    ring
  · have hA : 0 < ε - z := by linarith
    have h := ((HasDerivAt.comp_const_sub ε z
      (Real.hasDerivAt_rpow_const (p := q - 2) (Or.inl hA.ne'))).const_mul q).mul
      (hasDerivAt_id' z)
    refine h.congr_deriv ?_
    have e : (ε - z) ^ (q - 2) = (ε - z) ^ (q - 3) * (ε - z) := by
      rw [← Real.rpow_add_one hA.ne']
      ring_nf
    unfold regPowDeriv2
    rw [abs_of_nonpos hz, neg_add_eq_sub, show q - 2 - 1 = q - 3 by ring, e]
    ring

theorem continuous_regPowDeriv (hε : 0 < ε) : Continuous (regPowDeriv q ε) :=
  continuous_iff_continuousAt.2 fun z => (hasDerivAt_regPowDeriv hε z).continuousAt

theorem continuous_regPowDeriv2 (hε : 0 < ε) : Continuous (regPowDeriv2 q ε) := by
  unfold regPowDeriv2
  exact (continuous_const.mul ((continuous_abs.add continuous_const).rpow_const fun z =>
    Or.inl (regBase_pos hε z).ne')).mul ((continuous_const.mul continuous_abs).add continuous_const)

/-- `φ_ε ≥ 0`. -/
theorem regPow_nonneg (hε : 0 < ε) (hq : 1 < q) (z : ℝ) : 0 ≤ regPow q ε z := by
  have hmono : MonotoneOn (regPowAux q ε) (Ici ε) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici ε) (fun a ha => ?_) ?_ ?_
    · exact (hasDerivAt_regPowAux hq (lt_of_lt_of_le hε ha)).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      exact fun a ha => (hasDerivAt_regPowAux hq (hε.trans ha)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro a ha
      have ha' : ε < a := ha
      rw [(hasDerivAt_regPowAux hq (hε.trans ha')).deriv]
      exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (hε.trans ha').le _))
        (by linarith)
  have h := hmono self_mem_Ici (show ε ≤ |z| + ε by linarith [abs_nonneg z])
    (show ε ≤ |z| + ε by linarith [abs_nonneg z])
  rw [regPowAux_self] at h
  exact h

/-- `φ_ε(z) ≤ |z|^q` for `q ≤ 2`. -/
theorem regPow_le (hε : 0 < ε) (hq : 1 < q) (hq2 : q ≤ 2) (z : ℝ) : regPow q ε z ≤ |z| ^ q := by
  have hq0 : 0 < q := by linarith
  have hc : Continuous fun a : ℝ => (a - ε) ^ q :=
    (continuous_id.sub continuous_const).rpow_const fun _ => Or.inr hq0.le
  have hmono : MonotoneOn (fun a => (a - ε) ^ q - regPowAux q ε a) (Ici ε) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici ε) (fun a ha => ?_) ?_ ?_
    · exact (hc.continuousAt.sub
        (hasDerivAt_regPowAux hq (lt_of_lt_of_le hε ha)).continuousAt).continuousWithinAt
    · rw [interior_Ici]
      intro a ha
      have ha' : ε < a := ha
      exact ((HasDerivAt.comp_sub_const a ε (Real.hasDerivAt_rpow_const (p := q)
        (Or.inl (sub_pos.2 ha').ne'))).sub
        (hasDerivAt_regPowAux hq (hε.trans ha'))).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro a ha
      have ha' : ε < a := ha
      have hb : 0 < a - ε := sub_pos.2 ha'
      have hd : HasDerivAt (fun a => (a - ε) ^ q - regPowAux q ε a)
          (q * (a - ε) ^ (q - 1) - q * a ^ (q - 2) * (a - ε)) a :=
        (HasDerivAt.comp_sub_const a ε (Real.hasDerivAt_rpow_const (p := q)
          (Or.inl hb.ne'))).sub (hasDerivAt_regPowAux hq (hε.trans ha'))
      rw [hd.deriv]
      have e : (a - ε) ^ (q - 1) = (a - ε) ^ (q - 2) * (a - ε) := by
        rw [← Real.rpow_add_one hb.ne']
        ring_nf
      have hle : a ^ (q - 2) ≤ (a - ε) ^ (q - 2) :=
        Real.rpow_le_rpow_of_nonpos hb (by linarith) (by linarith)
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hle (mul_nonneg hq0.le hb.le)]
  have h := hmono self_mem_Ici (show ε ≤ |z| + ε by linarith [abs_nonneg z])
    (show ε ≤ |z| + ε by linarith [abs_nonneg z])
  simp only [sub_self, Real.zero_rpow hq0.ne', regPowAux_self, add_sub_cancel_right] at h
  unfold regPow
  linarith

/-- `φ_ε'(z) = q (|z| + ε)^{q-2} · z`. -/
theorem regPowDeriv_eq (z : ℝ) : regPowDeriv q ε z = (q * (|z| + ε) ^ (q - 2)) * z := rfl

/-- `(|z| + ε)^{q-2} ≤ ε^{q-2}` for `q ≤ 2`. -/
theorem rpow_sub_two_le (hε : 0 < ε) (hq2 : q ≤ 2) (z : ℝ) : (|z| + ε) ^ (q - 2) ≤ ε ^ (q - 2) :=
  Real.rpow_le_rpow_of_nonpos hε (by linarith [abs_nonneg z]) (by linarith)

theorem abs_regPowFactor_le (hε : 0 < ε) (hq : 0 ≤ q) (hq2 : q ≤ 2) (z : ℝ) :
    ‖q * (|z| + ε) ^ (q - 2)‖ ≤ q * ε ^ (q - 2) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hq (Real.rpow_nonneg (regBase_pos hε z).le _))]
  exact mul_le_mul_of_nonneg_left (rpow_sub_two_le hε hq2 z) hq

theorem regPowDeriv2_nonneg (hε : 0 < ε) (hq : 1 ≤ q) (z : ℝ) : 0 ≤ regPowDeriv2 q ε z := by
  unfold regPowDeriv2
  have : 0 ≤ (q - 1) * |z| := mul_nonneg (by linarith) (abs_nonneg z)
  exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (regBase_pos hε z).le _))
    (by linarith)

theorem regPowDeriv2_le (hε : 0 < ε) (hq : 1 ≤ q) (hq2 : q ≤ 2) (z : ℝ) :
    regPowDeriv2 q ε z ≤ q * ε ^ (q - 2) := by
  have hA := regBase_pos hε z
  unfold regPowDeriv2
  have h1 : (q - 1) * |z| + ε ≤ |z| + ε := by
    nlinarith [mul_nonneg (sub_nonneg.2 hq2) (abs_nonneg z)]
  have e : (|z| + ε) ^ (q - 3) * (|z| + ε) = (|z| + ε) ^ (q - 2) := by
    rw [← Real.rpow_add_one hA.ne']
    ring_nf
  calc q * (|z| + ε) ^ (q - 3) * ((q - 1) * |z| + ε)
      ≤ q * (|z| + ε) ^ (q - 3) * (|z| + ε) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith) (Real.rpow_nonneg hA.le _))
    _ = q * (|z| + ε) ^ (q - 2) := by rw [mul_assoc, e]
    _ ≤ q * ε ^ (q - 2) := mul_le_mul_of_nonneg_left (rpow_sub_two_le hε hq2 z) (by linarith)

theorem norm_regPowDeriv2_le (hε : 0 < ε) (hq : 1 ≤ q) (hq2 : q ≤ 2) (z : ℝ) :
    ‖regPowDeriv2 q ε z‖ ≤ q * ε ^ (q - 2) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (regPowDeriv2_nonneg hε hq z)]
  exact regPowDeriv2_le hε hq hq2 z

/-- **The regularized form of (D.11)**: `q (q - 1) ≤ φ_ε''(z) (|z| + ε)^{2-q}`, so that
`|∇v|² ≤ (|v| + ε)^{2-q} φ_ε''(v) |∇v|² / (q(q - 1))`. -/
theorem regPowDeriv2_mul_rpow_ge (hε : 0 < ε) (hq : 1 ≤ q) (hq2 : q ≤ 2) (z : ℝ) :
    q * (q - 1) ≤ regPowDeriv2 q ε z * (|z| + ε) ^ (2 - q) := by
  have hA := regBase_pos hε z
  unfold regPowDeriv2
  have h2 : q * (|z| + ε) ^ (q - 3) * ((q - 1) * |z| + ε) * (|z| + ε) ^ (2 - q) =
      q * ((q - 1) * |z| + ε) * (|z| + ε)⁻¹ := by
    rw [show q * (|z| + ε) ^ (q - 3) * ((q - 1) * |z| + ε) * (|z| + ε) ^ (2 - q) =
        q * ((q - 1) * |z| + ε) * ((|z| + ε) ^ (q - 3) * (|z| + ε) ^ (2 - q)) by ring,
      ← Real.rpow_add hA, show q - 3 + (2 - q) = -1 by ring, Real.rpow_neg_one]
  rw [h2, ← div_eq_mul_inv, le_div_iff₀ hA]
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ q) hε.le) (sub_nonneg.2 hq2)]

end RegPow

/-! ## The dissipation `W_ε = φ_ε''(v) |∇v|²` and its space-time integral -/

/-- `|∇v(t, x)|² = ∑ⱼ |(Φ(t, ·) ∗ ∂ⱼ f)(x)|²` for `v(t, ·) = Φ(t, ·) ∗ f`. -/
def heatGradNormSq (t : ℝ) (ψ : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∑ j, heatSmooth t (coordinateDerivative j ψ) x ^ 2

/-- The dissipation `W_ε(t, x) = φ_ε''(v(t, x)) |∇v(t, x)|²`, which is `(Δ - ∂ₜ) φ_ε(v)`. -/
def dissipation (q ε t : ℝ) (ψ : Vec d → ℝ) (x : Vec d) : ℝ :=
  regPowDeriv2 q ε (heatSmooth t ψ x) * heatGradNormSq t ψ x

theorem heatGradNormSq_nonneg (t : ℝ) (ψ : Vec d → ℝ) (x : Vec d) : 0 ≤ heatGradNormSq t ψ x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dissipation_nonneg {q ε : ℝ} (hε : 0 < ε) (hq : 1 ≤ q) (t : ℝ) (ψ : Vec d → ℝ)
    (x : Vec d) : 0 ≤ dissipation q ε t ψ x :=
  mul_nonneg (regPowDeriv2_nonneg hε hq _) (heatGradNormSq_nonneg t ψ x)

section TestFunction

variable {ψ : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) {q ε : ℝ}

include hψ hcψ

theorem continuous_heatSmooth_of_compact (t : ℝ) : Continuous (heatSmooth t ψ) :=
  continuous_kconv_of_hasCompactSupport (continuous_euclideanHeatKernel t) hψ.continuous hcψ

/-- **Integration by parts**: `∫ φ_ε'(v) Δv = -∫ φ_ε''(v) |∇v|²` at every time `t > 0`. -/
theorem integral_regPowDeriv_mul_coordLaplacian (hε : 0 < ε) (hq : 1 ≤ q) (hq2 : q ≤ 2) {t : ℝ}
    (ht : 0 < t) :
    ∫ x, regPowDeriv q ε (heatSmooth t ψ x) * heatSmooth t (coordLaplacian ψ) x =
      -∫ x, dissipation q ε t ψ x := by
  have hs : IsSmoothCompact ψ := ⟨hψ, hcψ⟩
  have hκm := measurable_euclideanHeatKernel (d := d) t
  have hκ1 := lintegral_enorm_euclideanHeatKernel_ne_top (d := d) ht
  have hκ : LocallyIntegrable (euclideanHeatKernel (d := d) t) volume :=
    (integrable_euclideanHeatKernel ht).locallyIntegrable
  have hD : ∀ j, IsSmoothCompact (coordinateDerivative j ψ) := fun j => hs.coordinateDerivative j
  have hDD : ∀ j, IsSmoothCompact (coordinateDerivative j (coordinateDerivative j ψ)) := fun j =>
    (hD j).coordinateDerivative j
  have hq0 : 0 ≤ q := by linarith
  have hcont : Continuous fun z : ℝ => q * (|z| + ε) ^ (q - 2) :=
    continuous_const.mul ((continuous_abs.add continuous_const).rpow_const fun z =>
      Or.inl (regBase_pos hε z).ne')
  have hv : Continuous (heatSmooth t ψ) := continuous_heatSmooth_of_compact hψ hcψ t
  -- the integrability of `φ_ε'(v) h` for `h = Φ(t) ∗ H`, `H` a test function
  have hint : ∀ H, IsSmoothCompact H → Integrable (fun x =>
      regPowDeriv q ε (heatSmooth t ψ x) * kconv (euclideanHeatKernel t) H x) := by
    intro H hH
    have h := (integrable_kconv_mul hκm hκ1 hs hH).bdd_mul (c := q * ε ^ (q - 2))
      (hcont.comp hv).aestronglyMeasurable
      (Eventually.of_forall fun x => abs_regPowFactor_le hε hq0 hq2 _)
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, regPowDeriv_eq, heatSmooth_eq_kconv]
    ring
  have hsum : ∀ x, heatSmooth t (coordLaplacian ψ) x =
      ∑ j, heatSmooth t (coordinateDerivative j (coordinateDerivative j ψ)) x := fun x =>
    heatSmooth_finsetSum Finset.univ (fun j _ => ⟨(hDD j).1.continuous, (hDD j).2⟩) x
  -- one coordinate
  have hj : ∀ j : Fin d,
      ∫ x, regPowDeriv q ε (heatSmooth t ψ x) *
          heatSmooth t (coordinateDerivative j (coordinateDerivative j ψ)) x =
        -∫ x, regPowDeriv2 q ε (heatSmooth t ψ x) *
          heatSmooth t (coordinateDerivative j ψ) x ^ 2 := by
    intro j
    set g := heatSmooth t (coordinateDerivative j ψ) with hg
    have hvd : ∀ x, HasFDerivAt (heatSmooth t ψ) (fderiv ℝ (heatSmooth t ψ) x) x := fun x =>
      (differentiable_kconv hκ hs x).hasFDerivAt
    have hvj : ∀ x, fderiv ℝ (heatSmooth t ψ) x (unitVector j) = g x := fun x => by
      have h := congrFun (coordinateDerivative_kconv hκ hs j) x
      exact h
    have hgj : ∀ x, fderiv ℝ g x (unitVector j) =
        heatSmooth t (coordinateDerivative j (coordinateDerivative j ψ)) x := fun x => by
      have h := congrFun (coordinateDerivative_kconv hκ (hD j) j) x
      exact h
    have hfd : ∀ x, HasFDerivAt (fun y => regPowDeriv q ε (heatSmooth t ψ y))
        (regPowDeriv2 q ε (heatSmooth t ψ x) • fderiv ℝ (heatSmooth t ψ) x) x := fun x =>
      (hasDerivAt_regPowDeriv hε _).comp_hasFDerivAt x (hvd x)
    have hfj : ∀ x, fderiv ℝ (fun y => regPowDeriv q ε (heatSmooth t ψ y)) x (unitVector j) =
        regPowDeriv2 q ε (heatSmooth t ψ x) * g x := fun x => by
      rw [(hfd x).fderiv, smul_apply, hvj, smul_eq_mul]
    have hgg : Integrable (fun x => g x * g x) := integrable_kconv_mul hκm hκ1 (hD j) (hD j)
    have h1 : Integrable (fun x =>
        fderiv ℝ (fun y => regPowDeriv q ε (heatSmooth t ψ y)) x (unitVector j) * g x) := by
      simp_rw [hfj]
      have h := hgg.bdd_mul (c := q * ε ^ (q - 2))
        ((continuous_regPowDeriv2 hε).comp hv).aestronglyMeasurable
        (Eventually.of_forall fun x => norm_regPowDeriv2_le hε hq hq2 _)
      refine h.congr (Eventually.of_forall fun x => ?_)
      simp only [Function.comp_apply]
      ring
    have h2 : Integrable (fun x =>
        regPowDeriv q ε (heatSmooth t ψ x) * fderiv ℝ g x (unitVector j)) := by
      simp_rw [hgj]
      exact hint _ (hDD j)
    have h3 : Integrable (fun x => regPowDeriv q ε (heatSmooth t ψ x) * g x) := hint _ (hD j)
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun y => regPowDeriv q ε (heatSmooth t ψ y)) (g := g) (v := unitVector j) h1 h2 h3
      (fun x _ => (hfd x).differentiableAt)
      (fun x _ => (differentiable_kconv hκ (hD j) x))
    simp_rw [hgj, hfj] at hibp
    rw [hibp]
    congr 1
    congr 1
    funext x
    ring
  have hint2 : ∀ j : Fin d, Integrable (fun x => regPowDeriv q ε (heatSmooth t ψ x) *
      heatSmooth t (coordinateDerivative j (coordinateDerivative j ψ)) x) := fun j =>
    hint _ (hDD j)
  have hint3 : ∀ j : Fin d, Integrable (fun x => regPowDeriv2 q ε (heatSmooth t ψ x) *
      heatSmooth t (coordinateDerivative j ψ) x ^ 2) := fun j => by
    have h := (integrable_kconv_mul hκm hκ1 (hD j) (hD j)).bdd_mul (c := q * ε ^ (q - 2))
      ((continuous_regPowDeriv2 hε).comp hv).aestronglyMeasurable
      (Eventually.of_forall fun x => norm_regPowDeriv2_le hε hq hq2 _)
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, heatSmooth_eq_kconv]
    ring
  simp_rw [hsum, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => hint2 j]
  simp_rw [hj]
  unfold dissipation heatGradNormSq
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => hint3 j, Finset.sum_neg_distrib]

theorem integrable_dissipation (hε : 0 < ε) (hq : 1 ≤ q) (hq2 : q ≤ 2) {t : ℝ} (ht : 0 < t) :
    Integrable (dissipation q ε t ψ) := by
  have hs : IsSmoothCompact ψ := ⟨hψ, hcψ⟩
  have hκm := measurable_euclideanHeatKernel (d := d) t
  have hκ1 := lintegral_enorm_euclideanHeatKernel_ne_top (d := d) ht
  have hv : Continuous (heatSmooth t ψ) := continuous_heatSmooth_of_compact hψ hcψ t
  have hG : Integrable (heatGradNormSq t ψ) := by
    unfold heatGradNormSq
    refine integrable_finsetSum _ fun j _ => ?_
    refine (integrable_kconv_mul hκm hκ1 (hs.coordinateDerivative j)
      (hs.coordinateDerivative j)).congr (Eventually.of_forall fun x => ?_)
    simp only [heatSmooth_eq_kconv]
    ring
  exact hG.bdd_mul (c := q * ε ^ (q - 2))
    ((continuous_regPowDeriv2 hε).comp hv).aestronglyMeasurable
    (Eventually.of_forall fun x => norm_regPowDeriv2_le hε hq hq2 _)

/-- **The time integral at a point**: `φ_ε(v(b)) - φ_ε(v(a)) = ∫_a^b φ_ε'(v) Δv`. -/
theorem regPow_heatSmooth_sub_eq_integral (hε : 0 < ε) (hq : 1 < q) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b)
    (x : Vec d) :
    regPow q ε (heatSmooth b ψ x) - regPow q ε (heatSmooth a ψ x) =
      ∫ t in a..b, regPowDeriv q ε (heatSmooth t ψ x) * heatSmooth t (coordLaplacian ψ) x := by
  have hΔ := contDiff_coordLaplacian hψ
  have hcΔ := hasCompactSupport_coordLaplacian hcψ
  have hpos : ∀ t ∈ uIcc a b, 0 < t := fun t ht => by
    rw [uIcc_of_le hab] at ht
    exact ha.trans_le ht.1
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (fun τ => regPow q ε (heatSmooth τ ψ x))
      (regPowDeriv q ε (heatSmooth t ψ x) * heatSmooth t (coordLaplacian ψ) x) t := fun t ht =>
    (hasDerivAt_regPow hε hq _).comp t (hasDerivAt_heatSmooth (hpos t ht) hψ hcψ x)
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ?_).symm
  refine ContinuousOn.intervalIntegrable fun t ht => ?_
  exact (((continuous_regPowDeriv hε).continuousAt.comp
    (hasDerivAt_heatSmooth (hpos t ht) hψ hcψ x).continuousAt).mul
    (hasDerivAt_heatSmooth (hpos t ht) hΔ hcΔ x).continuousAt).continuousWithinAt

/-- The integrand `φ_ε'(v) Δv` is integrable on `(a, b] × ℝ^d`. -/
theorem integrable_regPowDeriv_mul_coordLaplacian (hε : 0 < ε) (hq : 0 ≤ q) (hq2 : q ≤ 2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Integrable (Function.uncurry fun (t : ℝ) (x : Vec d) =>
      regPowDeriv q ε (heatSmooth t ψ x) * heatSmooth t (coordLaplacian ψ) x)
      ((volume.restrict (Ioc a b)).prod volume) := by
  have hΔ := contDiff_coordLaplacian hψ
  have h := (integrable_heatSmooth_mul_coordLaplacian hψ hcψ ha hab).norm.const_mul
    (q * ε ^ (q - 2) / 2)
  have h1 := (stronglyMeasurable_heatSmooth_uncurry hψ.continuous.measurable).comp_measurable
    measurable_swap
  have h2 := (stronglyMeasurable_heatSmooth_uncurry hΔ.continuous.measurable).comp_measurable
    measurable_swap
  have hmeas : AEStronglyMeasurable (Function.uncurry fun (t : ℝ) (x : Vec d) =>
      regPowDeriv q ε (heatSmooth t ψ x) * heatSmooth t (coordLaplacian ψ) x)
      ((volume.restrict (Ioc a b)).prod volume) :=
    (((continuous_regPowDeriv hε).comp_stronglyMeasurable h1).mul h2).aestronglyMeasurable
  refine h.mono' hmeas (Eventually.of_forall fun p => ?_)
  obtain ⟨t, x⟩ := p
  simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_two]
  rw [regPowDeriv_eq, abs_mul]
  have hf := abs_regPowFactor_le hε hq hq2 (heatSmooth t ψ x)
  rw [Real.norm_eq_abs] at hf
  calc |q * (|heatSmooth t ψ x| + ε) ^ (q - 2)| * |heatSmooth t ψ x| *
        |heatSmooth t (coordLaplacian ψ) x|
      ≤ q * ε ^ (q - 2) * |heatSmooth t ψ x| * |heatSmooth t (coordLaplacian ψ) x| := by
        gcongr
    _ = q * ε ^ (q - 2) / 2 * (2 * |heatSmooth t ψ x| * |heatSmooth t (coordLaplacian ψ) x|) := by
        ring

/-- `φ_ε(v(t))` is integrable, being between `0` and `|v(t)|^q`. -/
theorem integrable_regPow_heatSmooth (hε : 0 < ε) (hq : 1 < q) (hq2 : q ≤ 2) {t : ℝ}
    (ht : 0 < t) : Integrable (fun x => regPow q ε (heatSmooth t ψ x)) := by
  have hψq : MemLp ψ (ENNReal.ofReal q) volume := hψ.continuous.memLp_of_hasCompactSupport hcψ
  have hvq := (memLp_kconv_of_memLp hq (integrable_euclideanHeatKernel ht)
    (measurable_euclideanHeatKernel t) hψq).1
  have hq0 : 0 < q := by linarith
  have hi := hvq.integrable_norm_rpow (by simp [hq0]) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hq0.le] at hi
  have hv : Continuous (heatSmooth t ψ) := continuous_heatSmooth_of_compact hψ hcψ t
  have hreg : Continuous (regPow q ε) :=
    continuous_iff_continuousAt.2 fun z => (hasDerivAt_regPow hε hq z).continuousAt
  refine hi.mono' (hreg.comp hv).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have h1 := regPow_nonneg hε hq (heatSmooth t ψ x)
  have h2 := regPow_le hε hq hq2 (heatSmooth t ψ x)
  rw [Real.norm_eq_abs, abs_of_nonneg h1, Real.norm_eq_abs]
  exact h2

/-- **The integrated form of (D.11)**:
`∫ φ_ε(v(b)) - ∫ φ_ε(v(a)) = -∫_a^b ∫ W_ε`. -/
theorem integral_regPow_sub_eq (hε : 0 < ε) (hq : 1 < q) (hq2 : q ≤ 2) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    (∫ x, regPow q ε (heatSmooth b ψ x)) - ∫ x, regPow q ε (heatSmooth a ψ x) =
      -∫ t in Ioc a b, ∫ x, dissipation q ε t ψ x := by
  rw [← integral_sub (integrable_regPow_heatSmooth hψ hcψ hε hq hq2 (ha.trans_le hab))
    (integrable_regPow_heatSmooth hψ hcψ hε hq hq2 ha)]
  simp_rw [regPow_heatSmooth_sub_eq_integral hψ hcψ hε hq ha hab,
    intervalIntegral.integral_of_le hab]
  rw [← integral_integral_swap (integrable_regPowDeriv_mul_coordLaplacian hψ hcψ hε (by linarith)
    hq2 ha hab), ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  exact integral_regPowDeriv_mul_coordLaplacian hψ hcψ hε hq.le hq2 (ha.trans ht.1)

omit hcψ in
/-- The heat flow contracts `∫ |·|^q`. -/
theorem lintegral_enorm_heatSmooth_rpow_le (hq : 1 < q) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x, ‖heatSmooth t ψ x‖ₑ ^ q ≤ ∫⁻ x, ‖ψ x‖ₑ ^ q := by
  have h := lintegral_conv_rpow_le hq (K := fun z => ‖euclideanHeatKernel (d := d) t z‖ₑ)
    (f := fun y => ‖ψ y‖ₑ) (measurable_euclideanHeatKernel t).enorm
    hψ.continuous.measurable.enorm
  rw [lintegral_enorm_euclideanHeatKernel ht, ENNReal.one_rpow, one_mul] at h
  refine le_trans (lintegral_mono fun x => ?_) h
  exact ENNReal.rpow_le_rpow (enorm_kconv_le (euclideanHeatKernel t) ψ x) (by linarith)

/-- **The contraction of the `L¹` norm in Step 2**: `∫_0^∞ ∫ W_ε ≤ ‖f‖^q_{L^q}`. -/
theorem lintegral_dissipation_le (hε : 0 < ε) (hq : 1 < q) (hq2 : q ≤ 2) :
    ∫⁻ t in Ioi 0, ∫⁻ x, ENNReal.ofReal (dissipation q ε t ψ x) ≤ ∫⁻ x, ‖ψ x‖ₑ ^ q := by
  have hU : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
    ext t
    simp only [mem_Ioi, mem_iUnion, mem_Ioc]
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_gt (max t (1 / t))
      refine ⟨n, ?_, ?_⟩
      · have h1 : 1 / t < n + 1 := by linarith [le_max_right t (1 / t)]
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ ht] at h1
        linarith
      · linarith [le_max_left t (1 / t)]
    · rintro ⟨n, hn, -⟩
      exact lt_trans (by positivity) hn
  have hdir : Directed (· ⊆ ·) fun n : ℕ => Ioc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
    refine Monotone.directed_le fun m n hmn => Ioc_subset_Ioc ?_ ?_
    · have : (m : ℝ) + 1 ≤ n + 1 := by
        have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        linarith
      exact one_div_le_one_div_of_le (by positivity) this
    · have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith
  rw [hU, setLIntegral_iUnion_of_directed _ hdir]
  refine iSup_le fun n => ?_
  set a : ℝ := 1 / ((n : ℝ) + 1) with ha_def
  set b : ℝ := (n : ℝ) + 1 with hb_def
  have ha : (0 : ℝ) < a := by positivity
  have hab : a ≤ b := by
    have h1 : a ≤ 1 := by
      rw [ha_def, div_le_one (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hq1 : 1 ≤ q := hq.le
  have hW : ∀ t ∈ Ioc a b, ∫⁻ x, ENNReal.ofReal (dissipation q ε t ψ x) =
      ENNReal.ofReal (∫ x, dissipation q ε t ψ x) := fun t ht =>
    (ofReal_integral_eq_lintegral_ofReal (integrable_dissipation hψ hcψ hε hq1 hq2 (ha.trans ht.1))
      (Eventually.of_forall fun x => dissipation_nonneg hε hq1 t ψ x)).symm
  have hIo : IntegrableOn (fun t => ∫ x, dissipation q ε t ψ x) (Ioc a b) := by
    have h := ((integrable_regPowDeriv_mul_coordLaplacian hψ hcψ hε (by linarith) hq2 ha
      hab).integral_prod_left).neg
    refine h.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [Function.uncurry_apply_pair, Pi.neg_apply]
    rw [integral_regPowDeriv_mul_coordLaplacian hψ hcψ hε hq1 hq2 (ha.trans ht.1), neg_neg]
  rw [setLIntegral_congr_fun measurableSet_Ioc hW, ← ofReal_integral_eq_lintegral_ofReal hIo
    (Eventually.of_forall fun t => integral_nonneg fun x => dissipation_nonneg hε hq1 t ψ x)]
  have heq := integral_regPow_sub_eq hψ hcψ hε hq hq2 ha hab
  have hb0 : 0 ≤ ∫ x, regPow q ε (heatSmooth b ψ x) :=
    integral_nonneg fun x => regPow_nonneg hε hq _
  have hq0 : 0 ≤ q := by linarith
  calc ENNReal.ofReal (∫ t in Ioc a b, ∫ x, dissipation q ε t ψ x)
      ≤ ENNReal.ofReal (∫ x, regPow q ε (heatSmooth a ψ x)) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = ∫⁻ x, ENNReal.ofReal (regPow q ε (heatSmooth a ψ x)) :=
        ofReal_integral_eq_lintegral_ofReal (integrable_regPow_heatSmooth hψ hcψ hε hq hq2 ha)
          (Eventually.of_forall fun x => regPow_nonneg hε hq _)
    _ ≤ ∫⁻ x, ‖heatSmooth a ψ x‖ₑ ^ q := by
        refine lintegral_mono fun x => ?_
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0]
        exact ENNReal.ofReal_le_ofReal (regPow_le hε hq hq2 _)
    _ ≤ _ := lintegral_enorm_heatSmooth_rpow_le hψ hq ha

end TestFunction

/-! ## The pointwise bound -/

/-- **The kernel bound**: `t^{m/2} |∇^m Φ(t/2, y)| ≤ C Φ(t, y)`. -/
theorem heatKernelDeriv_half_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ (w : Fin m → Fin d) (y : Vec d),
      Real.sqrt t ^ m * |heatKernelDeriv (t / 2) (List.ofFn w) y| ≤
        C * euclideanHeatKernel t y := by
  have h := fun w : Fin m → Fin d =>
    abs_multiIndexDerivative_euclideanHeatKernel_le (d := d) (countIndex w)
  choose C hC0 hC using h
  refine ⟨∑ w, C w, Finset.sum_nonneg fun w _ => hC0 w, fun t ht w y => ?_⟩
  have hb := hC w (t / 2) (half_pos ht) y
  rw [sum_countIndex, show 2 * (t / 2) = t by ring] at hb
  rw [heatKernelDeriv_ofFn_eq]
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsm : Real.sqrt t ^ m ≠ 0 := pow_ne_zero _ hs.ne'
  have hCw : C w ≤ ∑ w, C w := Finset.single_le_sum (fun w _ => hC0 w) (Finset.mem_univ w)
  calc Real.sqrt t ^ m * |multiIndexDerivative (countIndex w) (euclideanHeatKernel (t / 2)) y|
      ≤ Real.sqrt t ^ m * (C w * (Real.sqrt t)⁻¹ ^ m * euclideanHeatKernel t y) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = C w * (Real.sqrt t ^ m * (Real.sqrt t ^ m)⁻¹) * euclideanHeatKernel t y := by
        rw [inv_pow]
        ring
    _ = C w * euclideanHeatKernel t y := by rw [mul_inv_cancel₀ hsm, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCw (euclideanHeatKernel_nonneg ht.le y)

/-- **Hölder's inequality** with a weight: `(∫ w |b|)² ≤ (∫ w a) (∫ w b²/a)` for `a > 0`. -/
theorem lintegral_ofReal_mul_sq_le {w a b : Vec d → ℝ} (hw : Measurable w) (ha : Measurable a)
    (hb : Measurable b) (hw0 : ∀ y, 0 ≤ w y) (ha0 : ∀ y, 0 < a y) :
    (∫⁻ y, ENNReal.ofReal (w y * |b y|)) ^ 2 ≤
      (∫⁻ y, ENNReal.ofReal (w y * a y)) * ∫⁻ y, ENNReal.ofReal (w y * b y ^ 2 / a y) := by
  have hwa : ∀ y, 0 ≤ w y * a y := fun y => mul_nonneg (hw0 y) (ha0 y).le
  have hwb : ∀ y, 0 ≤ w y * b y ^ 2 / a y := fun y =>
    div_nonneg (mul_nonneg (hw0 y) (sq_nonneg _)) (ha0 y).le
  have hF : AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (w y * a y))) :=
    (hw.mul ha).sqrt.ennreal_ofReal.aemeasurable
  have hG : AEMeasurable (fun y => ENNReal.ofReal (Real.sqrt (w y * b y ^ 2 / a y))) :=
    ((hw.mul (hb.pow_const 2)).div ha).sqrt.ennreal_ofReal.aemeasurable
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hF hG
  have hFG : ∀ y, ((fun y => ENNReal.ofReal (Real.sqrt (w y * a y))) *
      (fun y => ENNReal.ofReal (Real.sqrt (w y * b y ^ 2 / a y)))) y =
        ENNReal.ofReal (w y * |b y|) := by
    intro y
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (hwa y)]
    congr 1
    have : w y * a y * (w y * b y ^ 2 / a y) = (w y * |b y|) ^ 2 := by
      rw [mul_pow, sq_abs, mul_div_assoc', div_eq_iff (ha0 y).ne']
      ring
    rw [this, Real.sqrt_sq (mul_nonneg (hw0 y) (abs_nonneg _))]
  have hsq : ∀ c : ℝ, 0 ≤ c → ENNReal.ofReal (Real.sqrt c) ^ (2 : ℝ) = ENNReal.ofReal c := by
    intro c hc
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
      Real.sq_sqrt hc]
  have hF2 : ∀ y, ENNReal.ofReal (Real.sqrt (w y * a y)) ^ (2 : ℝ) = ENNReal.ofReal (w y * a y) :=
    fun y => hsq _ (hwa y)
  have hG2 : ∀ y, ENNReal.ofReal (Real.sqrt (w y * b y ^ 2 / a y)) ^ (2 : ℝ) =
      ENNReal.ofReal (w y * b y ^ 2 / a y) := fun y => hsq _ (hwb y)
  simp only [hFG, hF2, hG2] at h
  calc (∫⁻ y, ENNReal.ofReal (w y * |b y|)) ^ 2
      ≤ ((∫⁻ y, ENNReal.ofReal (w y * a y)) ^ (1 / 2 : ℝ) *
          (∫⁻ y, ENNReal.ofReal (w y * b y ^ 2 / a y)) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

theorem lintegral_ofReal_euclideanHeatKernel_appD {t : ℝ} (ht : 0 < t) :
    ∫⁻ z : Vec d, ENNReal.ofReal (euclideanHeatKernel t z) = 1 := by
  rw [← lintegral_enorm_euclideanHeatKernel ht]
  refine lintegral_congr fun z => ?_
  rw [Real.enorm_eq_ofReal (euclideanHeatKernel_nonneg ht.le z)]

/-- `∫ Φ(t, x - y) dy = 1`. -/
theorem lintegral_ofReal_euclideanHeatKernel_sub {t : ℝ} (ht : 0 < t) (x : Vec d) :
    ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (x - y)) = 1 := by
  rw [lintegral_sub_left_eq_self (fun z => ENNReal.ofReal (euclideanHeatKernel t z)) x,
    lintegral_ofReal_euclideanHeatKernel_appD ht]

/-- **The pointwise bound of Step 2, before (D.9)**:
`t^k |∇^{k+1} v(t, x)|² ≤ C (g_k(t, ·) ∗ a_ε)(x) (Φ(t, ·) ∗ W_ε(t/2))(x)` with
`a_ε = (|v(t/2)| + ε)^{2-q}` and `g_k` of (D.10). As in the book: integration by parts
`∇^{k+1} v(t) = ∇^k Φ(t/2, ·) ∗ ∇v(t/2)`, the regularized (D.11)
`|∇v|² ≤ a_ε W_ε / (q(q - 1))`, and Hölder's inequality, with the weight
`t^k |∇^k Φ(t/2, ·)|² / Φ(t, ·) ≤ C g_k(t, ·)` on the first factor. -/
theorem heatGradSq_succ_pointwise_le (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ψ : Vec d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∀ {q ε : ℝ}, 0 < ε → 1 < q → q ≤ 2 → ∀ {t : ℝ}, 0 < t → ∀ x : Vec d,
        ENNReal.ofReal (t ^ m * heatGradSq (m + 1) t ψ x) ≤
          ENNReal.ofReal (K / (q * (q - 1))) *
            ((∫⁻ y, ENNReal.ofReal (heatMaximalKernel m t (x - y) *
              (|heatSmooth (t / 2) ψ y| + ε) ^ (2 - q))) *
            ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (x - y) *
              dissipation q ε (t / 2) ψ y)) := by
  obtain ⟨C, hC0, hC⟩ := heatKernelDeriv_half_le (d := d) m
  refine ⟨C ^ 2 * (Fintype.card (Fin m → Fin d) : ℝ), by positivity, ?_⟩
  intro ψ hψ hcψ q ε hε hq hq2 t ht x
  have hq0 : 0 < q * (q - 1) := mul_pos (by linarith) (by linarith)
  have hv : Continuous (heatSmooth (t / 2) ψ) := continuous_heatSmooth_of_compact hψ hcψ _
  have hgc : ∀ j : Fin d, Continuous (heatSmooth (t / 2) (coordinateDerivative j ψ)) := fun j =>
    continuous_heatSmooth_of_compact (contDiff_coordinateDerivative hψ j)
      (hasCompactSupport_coordinateDerivative hcψ j) _
  have hwc : Continuous fun y => euclideanHeatKernel (d := d) t (x - y) :=
    (continuous_euclideanHeatKernel t).comp (continuous_const.sub continuous_id)
  have hac : Continuous fun y => (|heatSmooth (t / 2) ψ y| + ε) ^ (2 - q) :=
    (hv.abs.add continuous_const).rpow_const fun y => Or.inl (regBase_pos hε _).ne'
  have ha0 : ∀ y, 0 < (|heatSmooth (t / 2) ψ y| + ε) ^ (2 - q) := fun y =>
    Real.rpow_pos_of_pos (regBase_pos hε _) _
  have hw0 : ∀ y, 0 ≤ euclideanHeatKernel (d := d) t (x - y) := fun y =>
    euclideanHeatKernel_nonneg ht.le _
  set P := ∫⁻ y, ENNReal.ofReal (heatMaximalKernel m t (x - y) *
    (|heatSmooth (t / 2) ψ y| + ε) ^ (2 - q)) with hP
  -- `Φ(t, ·) ≤ g_k(t, ·)`
  have hPw : ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (x - y) *
      (|heatSmooth (t / 2) ψ y| + ε) ^ (2 - q)) ≤ P :=
    lintegral_mono fun y => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (euclideanHeatKernel_le_heatMaximalKernel m ht _) (ha0 y).le)
  set Q := ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (x - y) * dissipation q ε (t / 2) ψ y)
    with hQ
  -- one term of the sum
  have hterm : ∀ (j : Fin d) (u : Fin m → Fin d),
      ENNReal.ofReal (t ^ m *
          kconv (heatKernelDeriv t (List.ofFn (Fin.cons j u : Fin (m + 1) → Fin d))) ψ x ^ 2) ≤
        ENNReal.ofReal (C ^ 2) * (P * ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (x - y) *
          heatSmooth (t / 2) (coordinateDerivative j ψ) y ^ 2 /
            (|heatSmooth (t / 2) ψ y| + ε) ^ (2 - q))) := by
    intro j u
    have hlist : List.ofFn (Fin.cons j u : Fin (m + 1) → Fin d) = j :: List.ofFn u := by
      simp [List.ofFn_succ]
    rw [hlist, kconv_heatKernelDeriv_cons_heatSmooth hψ hcψ ht j (List.ofFn u) x]
    have htm : t ^ m = (Real.sqrt t ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt ht.le]
    rw [htm, ← mul_pow, ofReal_sq_eq_enorm_sq, ← integral_const_mul]
    have h1 : ‖∫ y, Real.sqrt t ^ m * (heatKernelDeriv (t / 2) (List.ofFn u) (x - y) *
          heatSmooth (t / 2) (coordinateDerivative j ψ) y)‖ₑ ≤
        ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (x - y) *
          |heatSmooth (t / 2) (coordinateDerivative j ψ) y|) := by
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y => ?_
      rw [← ENNReal.ofReal_mul hC0, Real.enorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_assoc, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt t ^ m)]
      calc Real.sqrt t ^ m * |heatKernelDeriv (t / 2) (List.ofFn u) (x - y)| *
            |heatSmooth (t / 2) (coordinateDerivative j ψ) y|
          ≤ C * euclideanHeatKernel t (x - y) *
              |heatSmooth (t / 2) (coordinateDerivative j ψ) y| :=
            mul_le_mul_of_nonneg_right (hC t ht u (x - y)) (abs_nonneg _)
        _ = _ := by ring
    have hcs := lintegral_ofReal_mul_sq_le hwc.measurable hac.measurable (hgc j).measurable hw0 ha0
    calc ‖∫ y, Real.sqrt t ^ m * (heatKernelDeriv (t / 2) (List.ofFn u) (x - y) *
          heatSmooth (t / 2) (coordinateDerivative j ψ) y)‖ₑ ^ 2
        ≤ (ENNReal.ofReal C * ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (x - y) *
            |heatSmooth (t / 2) (coordinateDerivative j ψ) y|)) ^ 2 := by gcongr
      _ = ENNReal.ofReal (C ^ 2) * (∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (x - y) *
            |heatSmooth (t / 2) (coordinateDerivative j ψ) y|)) ^ 2 := by
          rw [mul_pow, ← ENNReal.ofReal_pow hC0]
      _ ≤ _ := mul_le_mul' le_rfl (hcs.trans (mul_le_mul' hPw le_rfl))
  -- the sum over the gradient
  have hgrad : ∑ j : Fin d, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (x - y) *
        heatSmooth (t / 2) (coordinateDerivative j ψ) y ^ 2 /
          (|heatSmooth (t / 2) ψ y| + ε) ^ (2 - q)) ≤
      ENNReal.ofReal (1 / (q * (q - 1))) * Q := by
    have hmj : ∀ j : Fin d, AEMeasurable (fun y => ENNReal.ofReal (euclideanHeatKernel t (x - y) *
        heatSmooth (t / 2) (coordinateDerivative j ψ) y ^ 2 /
          (|heatSmooth (t / 2) ψ y| + ε) ^ (2 - q))) volume := fun j =>
      (show Continuous fun y => euclideanHeatKernel t (x - y) *
          heatSmooth (t / 2) (coordinateDerivative j ψ) y ^ 2 /
            (|heatSmooth (t / 2) ψ y| + ε) ^ (2 - q) from
        (hwc.mul ((hgc j).pow 2)).div hac fun y => (ha0 y).ne').measurable.ennreal_ofReal.aemeasurable
    rw [← lintegral_finsetSum' _ fun j _ => hmj j, hQ,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ =>
      div_nonneg (mul_nonneg (hw0 y) (sq_nonneg _)) (ha0 y).le,
      ← ENNReal.ofReal_mul (one_div_pos.2 hq0).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.sum_div, ← Finset.mul_sum]
    have hG := heatGradNormSq_nonneg (t / 2) ψ y
    have hkey := regPowDeriv2_mul_rpow_ge hε hq.le hq2 (heatSmooth (t / 2) ψ y)
    change euclideanHeatKernel t (x - y) * heatGradNormSq (t / 2) ψ y /
        (|heatSmooth (t / 2) ψ y| + ε) ^ (2 - q) ≤
      1 / (q * (q - 1)) * (euclideanHeatKernel t (x - y) *
        (regPowDeriv2 q ε (heatSmooth (t / 2) ψ y) * heatGradNormSq (t / 2) ψ y))
    rw [div_le_iff₀ (ha0 y)]
    have h1 : heatGradNormSq (t / 2) ψ y * (q * (q - 1)) ≤
        regPowDeriv2 q ε (heatSmooth (t / 2) ψ y) * heatGradNormSq (t / 2) ψ y *
          (|heatSmooth (t / 2) ψ y| + ε) ^ (2 - q) := by
      linarith [mul_le_mul_of_nonneg_left hkey hG]
    have h3 : euclideanHeatKernel t (x - y) * heatGradNormSq (t / 2) ψ y =
        1 / (q * (q - 1)) * (euclideanHeatKernel t (x - y) *
          (heatGradNormSq (t / 2) ψ y * (q * (q - 1)))) := by
      rw [show 1 / (q * (q - 1)) * (euclideanHeatKernel t (x - y) *
          (heatGradNormSq (t / 2) ψ y * (q * (q - 1)))) = euclideanHeatKernel t (x - y) *
            heatGradNormSq (t / 2) ψ y * ((q * (q - 1)) / (q * (q - 1))) by ring,
        div_self hq0.ne', mul_one]
    rw [h3]
    calc 1 / (q * (q - 1)) * (euclideanHeatKernel t (x - y) *
          (heatGradNormSq (t / 2) ψ y * (q * (q - 1))))
        ≤ 1 / (q * (q - 1)) * (euclideanHeatKernel t (x - y) *
          (regPowDeriv2 q ε (heatSmooth (t / 2) ψ y) * heatGradNormSq (t / 2) ψ y *
            (|heatSmooth (t / 2) ψ y| + ε) ^ (2 - q))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (hw0 y)) (one_div_pos.2 hq0).le
      _ = _ := by ring
  -- assembling
  have hsum : heatGradSq (m + 1) t ψ x = ∑ j : Fin d, ∑ u : Fin m → Fin d,
      kconv (heatKernelDeriv t (List.ofFn (Fin.cons j u : Fin (m + 1) → Fin d))) ψ x ^ 2 := by
    rw [heatGradSq, sum_fun_succ]
  have hnn : ∀ j : Fin d, ∀ u : Fin m → Fin d, 0 ≤ t ^ m *
      kconv (heatKernelDeriv t (List.ofFn (Fin.cons j u : Fin (m + 1) → Fin d))) ψ x ^ 2 :=
    fun j u => mul_nonneg (pow_nonneg ht.le m) (sq_nonneg _)
  rw [hsum]
  simp_rw [Finset.mul_sum]
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun u _ => hnn j u]
  calc ∑ j : Fin d, ENNReal.ofReal (∑ u : Fin m → Fin d, t ^ m *
        kconv (heatKernelDeriv t (List.ofFn (Fin.cons j u : Fin (m + 1) → Fin d))) ψ x ^ 2)
      = ∑ j : Fin d, ∑ u : Fin m → Fin d, ENNReal.ofReal (t ^ m *
          kconv (heatKernelDeriv t (List.ofFn (Fin.cons j u : Fin (m + 1) → Fin d))) ψ x ^ 2) :=
        Finset.sum_congr rfl fun j _ => ENNReal.ofReal_sum_of_nonneg fun u _ => hnn j u
    _ ≤ ∑ j : Fin d, ∑ _u : Fin m → Fin d, ENNReal.ofReal (C ^ 2) * (P *
          ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (x - y) *
            heatSmooth (t / 2) (coordinateDerivative j ψ) y ^ 2 /
              (|heatSmooth (t / 2) ψ y| + ε) ^ (2 - q))) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun u _ => hterm j u
    _ = ENNReal.ofReal (C ^ 2) * (Fintype.card (Fin m → Fin d) : ℝ≥0∞) * P *
          ∑ j : Fin d, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (x - y) *
            heatSmooth (t / 2) (coordinateDerivative j ψ) y ^ 2 /
              (|heatSmooth (t / 2) ψ y| + ε) ^ (2 - q)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ ≤ ENNReal.ofReal (C ^ 2) * (Fintype.card (Fin m → Fin d) : ℝ≥0∞) * P *
          (ENNReal.ofReal (1 / (q * (q - 1))) * Q) := by gcongr
    _ = _ := by
        have hc : ENNReal.ofReal (C ^ 2 * (Fintype.card (Fin m → Fin d) : ℝ) / (q * (q - 1))) =
            ENNReal.ofReal (C ^ 2) * (Fintype.card (Fin m → Fin d) : ℝ≥0∞) *
              ENNReal.ofReal (1 / (q * (q - 1))) := by
          rw [div_eq_mul_one_div, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        rw [hc]
        ring

theorem measurable_heatSmooth_at {f : Vec d → ℝ} (hf : Measurable f) (s : ℝ) :
    Measurable fun y : Vec d => heatSmooth s f y := by
  have e : (fun y : Vec d => heatSmooth s f y) =
      (fun p : Vec d × ℝ => heatSmooth p.2 f p.1) ∘ (fun y : Vec d => (y, s)) := by
    funext y
    rfl
  rw [e]
  exact (stronglyMeasurable_heatSmooth_uncurry hf).measurable.comp
    (measurable_id'.prodMk measurable_const)

/-- **The step "By (D.9)" of Step 2**: `g_k(t, ·) ∗ (|v(t/2)| + ε)^{2-q} ≤ C ((C₀ M f)^{2-q} + ε^{2-q})`.

FILL: the book states `sup_{t>0} (g_k(t, ·) ∗ |v(t, ·)|^{2-q})(x) ≤ C (M f(x))^{2-q}` "by (D.9)"
(AKM.txt, Appendix D, proof of Proposition D.2 for `α ∈ ℕ`, Step 2). The omitted steps, written out:
(a) `g_k(t, ·) ≤ C Φ(2t, ·)` (`heatMaximalKernel_le_heat_two`) and
`(|v| + ε)^{2-q} ≤ |v|^{2-q} + ε^{2-q}`;
(b) Jensen's inequality for the concave power `2 - q` and the probability density `Φ(2t, x - ·)`;
(c) `|v(t/2)| ≤ Φ(t/2, ·) ∗ |f|` and the semigroup property `Φ(2t, ·) ∗ Φ(t/2, ·) = Φ(5t/2, ·)`;
(d) `Φ(5t/2, ·) ≤ g_k(5t/2, ·)` and (D.9) for `g_k`. -/
theorem lintegral_heatMaximalKernel_mul_regBase_le {k : ℕ} {C₀ Ck : ℝ} (hCk0 : 0 ≤ Ck)
    (hCk : ∀ t : ℝ, 0 < t → ∀ y : Vec d,
      heatMaximalKernel k t y ≤ Ck * euclideanHeatKernel (2 * t) y)
    (hC₀ : ∀ f : Vec d → ℝ, AEStronglyMeasurable f volume → ∀ t : ℝ, 0 < t → ∀ x : Vec d,
      ∫⁻ z, ENNReal.ofReal (heatMaximalKernel k t (x - z)) * ‖f z‖ₑ ≤
        ENNReal.ofReal C₀ * maximalFunction f x)
    {ψ : Vec d → ℝ} (hψ : Continuous ψ) {q ε : ℝ} (hε : 0 < ε) (hq1 : 1 < q) (hq2 : q ≤ 2)
    {t : ℝ} (ht : 0 < t) (x : Vec d) :
    ∫⁻ y, ENNReal.ofReal (heatMaximalKernel k t (x - y) * (|heatSmooth (t / 2) ψ y| + ε) ^ (2 - q)) ≤
      ENNReal.ofReal Ck *
        ((ENNReal.ofReal C₀ * maximalFunction ψ x) ^ (2 - q) + ENNReal.ofReal (ε ^ (2 - q))) := by
  have hs : 0 < t / 2 := half_pos ht
  have h2t : 0 < 2 * t := by positivity
  have hw0 : ∀ y, 0 ≤ euclideanHeatKernel (d := d) (2 * t) (x - y) := fun y =>
    euclideanHeatKernel_nonneg h2t.le _
  have hwm : Measurable fun y => ENNReal.ofReal (euclideanHeatKernel (d := d) (2 * t) (x - y)) :=
    ((continuous_euclideanHeatKernel (2 * t)).comp
      (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
  rcases hq2.lt_or_eq with hq2 | rfl
  swap
  · -- `q = 2`: the power `2 - q` vanishes
    simp only [sub_self, Real.rpow_zero, ENNReal.rpow_zero, mul_one, ENNReal.ofReal_one]
    calc ∫⁻ y, ENNReal.ofReal (heatMaximalKernel k t (x - y))
        ≤ ∫⁻ y, ENNReal.ofReal Ck * ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) :=
          lintegral_mono fun y => by
            rw [← ENNReal.ofReal_mul hCk0]
            exact ENNReal.ofReal_le_ofReal (hCk t ht _)
      _ = ENNReal.ofReal Ck * 1 := by
          rw [lintegral_const_mul _ hwm, lintegral_ofReal_euclideanHeatKernel_sub h2t x]
      _ ≤ ENNReal.ofReal Ck * (1 + 1) := mul_le_mul' le_rfl le_self_add
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 2 - q := ⟨_, rfl⟩
  rw [← hr]
  have hr0 : 0 < r := by linarith
  have hr1 : r < 1 := by linarith
  have hvm : Measurable fun y => heatSmooth (t / 2) ψ y :=
    measurable_heatSmooth_at hψ.measurable (t / 2)
  -- (a) the kernel bound and the subadditivity of the concave power
  have h1 : ∀ y, ENNReal.ofReal (heatMaximalKernel k t (x - y) *
      (|heatSmooth (t / 2) ψ y| + ε) ^ r) ≤
      ENNReal.ofReal Ck * (ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) *
        ‖heatSmooth (t / 2) ψ y‖ₑ ^ r +
        ENNReal.ofReal (ε ^ r) * ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y))) := by
    intro y
    have hsplit := Real.rpow_add_le_add_rpow (abs_nonneg (heatSmooth (t / 2) ψ y)) hε.le hr0.le
      hr1.le
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr0.le,
      ← ENNReal.ofReal_mul (hw0 y), ← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le r),
      ← ENNReal.ofReal_add (mul_nonneg (hw0 y) (Real.rpow_nonneg (abs_nonneg _) r))
        (mul_nonneg (Real.rpow_nonneg hε.le r) (hw0 y)), ← ENNReal.ofReal_mul hCk0]
    refine ENNReal.ofReal_le_ofReal ?_
    calc heatMaximalKernel k t (x - y) * (|heatSmooth (t / 2) ψ y| + ε) ^ r
        ≤ (Ck * euclideanHeatKernel (2 * t) (x - y)) * (|heatSmooth (t / 2) ψ y| ^ r + ε ^ r) :=
          mul_le_mul (hCk t ht _) hsplit (Real.rpow_nonneg (regBase_pos hε _).le _)
            (mul_nonneg hCk0 (hw0 y))
      _ = _ := by ring
  -- (b) Jensen's inequality
  have hJ : ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) *
        ‖heatSmooth (t / 2) ψ y‖ₑ ^ r ≤
      (∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) *
        ‖heatSmooth (t / 2) ψ y‖ₑ) ^ r := by
    have h := PDE.TraceLane.lintegral_mul_rpow_le volume (p := 1 / r)
      (by rw [lt_one_div one_pos hr0]; simpa using hr1) hwm.aemeasurable
      (hvm.enorm.pow_const r).aemeasurable
    rw [lintegral_ofReal_euclideanHeatKernel_sub h2t x, ENNReal.one_rpow, one_mul] at h
    have hrr : ∀ y, (‖heatSmooth (t / 2) ψ y‖ₑ ^ r) ^ (1 / r) = ‖heatSmooth (t / 2) ψ y‖ₑ :=
      fun y => by rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
    simp only [hrr] at h
    calc ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) * ‖heatSmooth (t / 2) ψ y‖ₑ ^ r
        = ((∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) *
            ‖heatSmooth (t / 2) ψ y‖ₑ ^ r) ^ (1 / r)) ^ r := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow h hr0.le
  -- (c) `|v(t/2)| ≤ Φ(t/2) ∗ |f|`, the semigroup property, and (d) `Φ ≤ g_k` and (D.9)
  have hM : ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) *
        ‖heatSmooth (t / 2) ψ y‖ₑ ≤ ENNReal.ofReal C₀ * maximalFunction ψ x := by
    have hin : ∀ z, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) *
        ‖euclideanHeatKernel (t / 2) (y - z)‖ₑ =
        ENNReal.ofReal (euclideanHeatKernel (2 * t + t / 2) (x - z)) := by
      intro z
      have hint : Integrable (fun y => euclideanHeatKernel (d := d) (2 * t) (x - y) *
          euclideanHeatKernel (t / 2) (y - z)) :=
        ((integrable_euclideanHeatKernel hs).comp_sub_right z).bdd_mul
          (c := (2 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2))
          ((continuous_euclideanHeatKernel (2 * t)).comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hw0 y)]
            exact euclideanHeatKernel_le_of_mem h2t ⟨by linarith, by linarith⟩ _)
      simp_rw [Real.enorm_eq_ofReal (euclideanHeatKernel_nonneg hs.le _),
        ← ENNReal.ofReal_mul (hw0 _)]
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y =>
        mul_nonneg (hw0 y) (euclideanHeatKernel_nonneg hs.le _)),
        integral_euclideanHeatKernel_mul h2t hs x z]
    have hmeas : AEMeasurable (Function.uncurry fun (y z : Vec d) =>
        ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) *
          (‖euclideanHeatKernel (t / 2) (y - z)‖ₑ * ‖ψ z‖ₑ)) (volume.prod volume) :=
      ((hwm.comp measurable_fst).mul
        ((((continuous_euclideanHeatKernel (t / 2)).measurable.comp
          (measurable_fst.sub measurable_snd)).enorm).mul
          (hψ.measurable.comp measurable_snd).enorm)).aemeasurable
    calc ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) * ‖heatSmooth (t / 2) ψ y‖ₑ
        ≤ ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) *
            ∫⁻ z, ‖euclideanHeatKernel (t / 2) (y - z)‖ₑ * ‖ψ z‖ₑ :=
          lintegral_mono fun y => mul_le_mul' le_rfl (enorm_kconv_le _ _ y)
      _ = ∫⁻ y, ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) *
            (‖euclideanHeatKernel (t / 2) (y - z)‖ₑ * ‖ψ z‖ₑ) :=
          lintegral_congr fun y => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ = ∫⁻ z, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) *
            (‖euclideanHeatKernel (t / 2) (y - z)‖ₑ * ‖ψ z‖ₑ) := lintegral_lintegral_swap hmeas
      _ = ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (2 * t + t / 2) (x - z)) * ‖ψ z‖ₑ := by
          refine lintegral_congr fun z => ?_
          simp_rw [← mul_assoc]
          rw [lintegral_mul_const' _ _ enorm_ne_top, hin z]
      _ ≤ ∫⁻ z, ENNReal.ofReal (heatMaximalKernel k (2 * t + t / 2) (x - z)) * ‖ψ z‖ₑ :=
          lintegral_mono fun z => mul_le_mul' (ENNReal.ofReal_le_ofReal
            (euclideanHeatKernel_le_heatMaximalKernel k (by positivity) _)) le_rfl
      _ ≤ _ := hC₀ ψ hψ.aestronglyMeasurable (2 * t + t / 2) (by positivity) x
  calc ∫⁻ y, ENNReal.ofReal (heatMaximalKernel k t (x - y) * (|heatSmooth (t / 2) ψ y| + ε) ^ r)
      ≤ ∫⁻ y, ENNReal.ofReal Ck * (ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) *
          ‖heatSmooth (t / 2) ψ y‖ₑ ^ r +
          ENNReal.ofReal (ε ^ r) * ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y))) :=
        lintegral_mono h1
    _ = ENNReal.ofReal Ck * ((∫⁻ y, ENNReal.ofReal (euclideanHeatKernel (2 * t) (x - y)) *
          ‖heatSmooth (t / 2) ψ y‖ₑ ^ r) + ENNReal.ofReal (ε ^ r)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right _ (hwm.const_mul _), lintegral_const_mul _ hwm,
          lintegral_ofReal_euclideanHeatKernel_sub h2t x, mul_one]
    _ ≤ ENNReal.ofReal Ck * ((ENNReal.ofReal C₀ * maximalFunction ψ x) ^ r +
          ENNReal.ofReal (ε ^ r)) := by
        gcongr
        exact hJ.trans (ENNReal.rpow_le_rpow hM hr0.le)

/-! ## The estimate (D.8) -/

/-- **Hölder's inequality** with the exponents `2/(2 - q)` and `2/q`. -/
theorem lintegral_rpow_mul_rpow_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {q : ℝ}
    (hq0 : 0 < q) (hq2 : q < 2) {F G : α → ℝ≥0∞} (hF : AEMeasurable F μ) (hG : AEMeasurable G μ) :
    ∫⁻ a, F a ^ ((2 - q) / 2) * G a ^ (q / 2) ∂μ ≤
      (∫⁻ a, F a ∂μ) ^ ((2 - q) / 2) * (∫⁻ a, G a ∂μ) ^ (q / 2) := by
  have hr0 : 0 < 2 - q := by linarith
  have hr0' : 2 - q ≠ 0 := hr0.ne'
  have hq0' : q ≠ 0 := hq0.ne'
  have hpq : Real.HolderConjugate (2 / (2 - q)) (2 / q) :=
    ⟨by rw [inv_div, inv_div, inv_one]; ring, div_pos two_pos hr0, div_pos two_pos hq0⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (hF.pow_const ((2 - q) / 2))
    (hG.pow_const (q / 2))
  have e1 : ∀ a, (F a ^ ((2 - q) / 2)) ^ (2 / (2 - q)) = F a := fun a => by
    rw [← ENNReal.rpow_mul, show (2 - q) / 2 * (2 / (2 - q)) = 1 by field_simp, ENNReal.rpow_one]
  have e2 : ∀ a, (G a ^ (q / 2)) ^ (2 / q) = G a := fun a => by
    rw [← ENNReal.rpow_mul, show q / 2 * (2 / q) = 1 by field_simp, ENNReal.rpow_one]
  simp only [Pi.mul_apply, e1, e2, one_div_div] at h
  exact h

theorem measurable_heatSmooth_swap {f : Vec d → ℝ} (hf : Measurable f) :
    Measurable fun p : ℝ × Vec d => heatSmooth p.1 f p.2 := by
  have e : (fun p : ℝ × Vec d => heatSmooth p.1 f p.2) =
      (fun q : Vec d × ℝ => heatSmooth q.2 f q.1) ∘ (fun p : ℝ × Vec d => (p.2, p.1)) := by
    funext p
    rfl
  rw [e]
  exact (stronglyMeasurable_heatSmooth_uncurry hf).measurable.comp
    (measurable_snd.prodMk measurable_fst)

/-- The dissipation is jointly measurable in time and space. -/
theorem measurable_dissipation_uncurry {ψ : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ) {q ε : ℝ}
    (hε : 0 < ε) : Measurable fun p : ℝ × Vec d => dissipation q ε p.1 ψ p.2 := by
  have h0 : Measurable fun p : ℝ × Vec d => heatSmooth p.1 ψ p.2 :=
    measurable_heatSmooth_swap hψ.continuous.measurable
  have hj : ∀ j : Fin d, Measurable fun p : ℝ × Vec d =>
      heatSmooth p.1 (coordinateDerivative j ψ) p.2 := fun j =>
    measurable_heatSmooth_swap (contDiff_coordinateDerivative hψ j).continuous.measurable
  show Measurable fun p : ℝ × Vec d => regPowDeriv2 q ε (heatSmooth p.1 ψ p.2) *
    ∑ j, heatSmooth p.1 (coordinateDerivative j ψ) p.2 ^ 2
  refine Measurable.mul ((continuous_regPowDeriv2 hε).measurable.comp h0) ?_
  exact Finset.measurable_sum _ fun j _ => (hj j).pow_const 2

/-- The space-time integral `∫_0^∞ (Φ(t, ·) ∗ W_ε(t/2))(x) dt` of the dissipation. -/
def heatDissipationTotal (q ε : ℝ) (ψ : Vec d → ℝ) (x : Vec d) : ℝ≥0∞ :=
  ∫⁻ t in Ioi 0, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (x - y) * dissipation q ε (t / 2) ψ y)

theorem measurable_heatDissipationIntegrand {ψ : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ) {q ε : ℝ}
    (hε : 0 < ε) : Measurable fun p : (Vec d × ℝ) × Vec d =>
      ENNReal.ofReal (euclideanHeatKernel p.1.2 (p.1.1 - p.2) * dissipation q ε (p.1.2 / 2) ψ p.2) :=
  ((measurable_euclideanHeatKernel_uncurry.comp ((measurable_snd.comp measurable_fst).prodMk
    ((measurable_fst.comp measurable_fst).sub measurable_snd))).mul
    ((measurable_dissipation_uncurry hψ hε).comp
      (((measurable_snd.comp measurable_fst).div_const 2).prodMk measurable_snd))).ennreal_ofReal

theorem measurable_heatDissipationTotal {ψ : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ) {q ε : ℝ}
    (hε : 0 < ε) : Measurable (heatDissipationTotal q ε ψ) :=
  (measurable_heatDissipationIntegrand hψ hε).lintegral_prod_right'.lintegral_prod_right'

/-- `∫ (∫_0^∞ (Φ(t, ·) ∗ W_ε(t/2)) dt) dx = 2 ∫_0^∞ ∫ W_ε ≤ 2 ‖f‖^q_{L^q}`. -/
theorem lintegral_heatDissipationTotal_le {ψ : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcψ : HasCompactSupport ψ) {q ε : ℝ} (hε : 0 < ε) (hq1 : 1 < q) (hq2 : q ≤ 2) :
    ∫⁻ x, heatDissipationTotal q ε ψ x ≤ 2 * ∫⁻ x, ‖ψ x‖ₑ ^ q := by
  have hFm := measurable_heatDissipationIntegrand hψ (q := q) hε
  have hm1 : AEMeasurable (Function.uncurry fun (x : Vec d) (t : ℝ) =>
      ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (x - y) * dissipation q ε (t / 2) ψ y))
      (volume.prod (volume.restrict (Ioi 0))) := hFm.lintegral_prod_right'.aemeasurable
  unfold heatDissipationTotal
  calc ∫⁻ x, ∫⁻ t in Ioi 0, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (x - y) *
        dissipation q ε (t / 2) ψ y)
      = ∫⁻ t in Ioi 0, ∫⁻ x, ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (x - y) *
          dissipation q ε (t / 2) ψ y) := lintegral_lintegral_swap hm1
    _ = ∫⁻ t in Ioi 0, ∫⁻ y, ENNReal.ofReal (dissipation q ε (t / 2) ψ y) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have ht : 0 < t := ht
        have hm2 : AEMeasurable (Function.uncurry fun (x y : Vec d) =>
            ENNReal.ofReal (euclideanHeatKernel t (x - y) * dissipation q ε (t / 2) ψ y))
            (volume.prod volume) :=
          (hFm.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)).aemeasurable
        rw [lintegral_lintegral_swap hm2]
        refine lintegral_congr fun y => ?_
        simp_rw [ENNReal.ofReal_mul (euclideanHeatKernel_nonneg ht.le _)]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (euclideanHeatKernel t z)) y,
          lintegral_ofReal_euclideanHeatKernel_appD ht, one_mul]
    _ = 2 * ∫⁻ s in Ioi 0, ∫⁻ y, ENNReal.ofReal (dissipation q ε s ψ y) :=
        lintegral_Ioi_comp_half fun s => ∫⁻ y, ENNReal.ofReal (dissipation q ε s ψ y)
    _ ≤ 2 * ∫⁻ x, ‖ψ x‖ₑ ^ q := by
        gcongr
        exact lintegral_dissipation_le hψ hcψ hε hq1 hq2

/-- **Lemma D.4** in the form `∫ (C₀ M f)^q ≤ C₀^q c^q ∫ |f|^q`. -/
theorem lintegral_maximalFunction_rpow_le_appD {ψ : Vec d → ℝ} {q : ℝ} (hq1 : 1 < q)
    (hψq : MemLp ψ (ENNReal.ofReal q) volume) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∫⁻ x, (ENNReal.ofReal C₀ * maximalFunction ψ x) ^ q ≤
      ENNReal.ofReal (C₀ ^ q * maximalConstant d (ENNReal.ofReal q) ^ q) * ∫⁻ x, ‖ψ x‖ₑ ^ q := by
  have hq0 : 0 < q := by linarith
  have hcM0 : 0 ≤ maximalConstant d (ENNReal.ofReal q) := by
    rw [maximalConstant]
    simp only [ENNReal.ofReal_ne_top, ↓reduceIte]
    exact mul_nonneg zero_le_two (Real.rpow_nonneg (div_nonneg
      (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      (by rw [ENNReal.toReal_ofReal hq0.le]; linarith)) _)
  have h := lemmaD4 (p := ENNReal.ofReal q) (ENNReal.one_lt_ofReal.2 hq1) hψq
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hq0]) ENNReal.ofReal_ne_top
      (measurable_maximalFunction ψ).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp [hq0]) ENNReal.ofReal_ne_top
      hψq.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le] at h
  simp only [enorm_eq_self] at h
  have h' := ENNReal.rpow_le_rpow h hq0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at h'
  calc ∫⁻ x, (ENNReal.ofReal C₀ * maximalFunction ψ x) ^ q
      = ENNReal.ofReal C₀ ^ q * ∫⁻ x, maximalFunction ψ x ^ q := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
        exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal C₀ ^ q *
          (ENNReal.ofReal (maximalConstant d (ENNReal.ofReal q)) ^ q * ∫⁻ x, ‖ψ x‖ₑ ^ q) := by
        gcongr
    _ = _ := by
        rw [← mul_assoc, ENNReal.ofReal_rpow_of_nonneg hC₀ hq0.le,
          ENNReal.ofReal_rpow_of_nonneg hcM0 hq0.le, ← ENNReal.ofReal_mul (by positivity)]

/-- **(D.8) for `q ∈ (1, 2]`**, in integrated form:
`∫ (∫_0^∞ t^{m+1} |∇^{m+1}(Φ(t, ·) ∗ f)|² dt/t)^{q/2} dx ≤ C ∫ |f|^q`. The pointwise bound
`t^m |∇^{m+1} v(t, x)|² ≤ C ((M f)^{2-q} + ε^{2-q}) (Φ(t, ·) ∗ W_ε(t/2))(x)`, Hölder's inequality
in `x` with the exponents `2/(2 - q)` and `2/q`, the contraction `∫∫ Φ ∗ W_ε ≤ 2 ‖f‖^q_{L^q}`
and Lemma D.4, then `ε → 0`. FILL: the limit `ε → 0` is taken on balls, which have finite measure
(the book takes it on `ℝ^d` directly). For `q = 2` the factor
`(M f)^{2-q}` is `1` and Hölder's inequality is not needed. -/
theorem lintegral_heatSquare_rpow_le_of_le_two (m : ℕ) {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Vec d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (m + 1) / t) *
          ENNReal.ofReal (heatGradSq (m + 1) t ψ x)) ^ (q / 2) ≤
        ENNReal.ofReal C * ∫⁻ x, ‖ψ x‖ₑ ^ q := by
  obtain ⟨K, hK0, hK⟩ := heatGradSq_succ_pointwise_le (d := d) m
  obtain ⟨C₀, hC₀0, hC₀⟩ := heatSquareFunction_maximal_bound (d := d) m
  obtain ⟨Ck, hCk0, hCk⟩ := heatMaximalKernel_le_heat_two (d := d) m
  have hq0 : 0 < q := by linarith
  have hqq : 0 < q * (q - 1) := mul_pos hq0 (by linarith)
  obtain ⟨K', hK'def⟩ : ∃ c : ℝ, c = K / (q * (q - 1)) * Ck := ⟨_, rfl⟩
  have hK'0 : 0 ≤ K' := hK'def ▸ mul_nonneg (div_nonneg hK0 hqq.le) hCk0
  obtain ⟨L, hLdef⟩ : ∃ c : ℝ, c = C₀ ^ q * maximalConstant d (ENNReal.ofReal q) ^ q := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by
    rw [hLdef]
    refine mul_nonneg (Real.rpow_nonneg hC₀0 _) (Real.rpow_nonneg ?_ _)
    rw [maximalConstant]
    simp only [ENNReal.ofReal_ne_top, ↓reduceIte]
    exact mul_nonneg zero_le_two (Real.rpow_nonneg (div_nonneg
      (mul_nonneg (by positivity) ENNReal.toReal_nonneg)
      (by rw [ENNReal.toReal_ofReal hq0.le]; linarith)) _)
  have hc0 : 0 ≤ K' ^ (q / 2) * L ^ ((2 - q) / 2) * 2 ^ (q / 2) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hK'0 _) (Real.rpow_nonneg hL0 _))
      (Real.rpow_nonneg zero_le_two _)
  refine ⟨2 * (K' ^ (q / 2) * L ^ ((2 - q) / 2) * 2 ^ (q / 2)), mul_nonneg zero_le_two hc0,
    fun ψ hψ hcψ => ?_⟩
  have hψq : MemLp ψ (ENNReal.ofReal q) volume := hψ.continuous.memLp_of_hasCompactSupport hcψ
  obtain ⟨I, hIdef⟩ : ∃ c : ℝ≥0∞, c = ∫⁻ x, ‖ψ x‖ₑ ^ q := ⟨_, rfl⟩
  rw [← hIdef]
  have hItop : I ≠ ⊤ := by
    have h := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp [hq0])
      ENNReal.ofReal_ne_top hψq.aestronglyMeasurable).1 hψq.eLpNorm_lt_top
    rw [ENNReal.toReal_ofReal hq0.le, ← hIdef] at h
    exact h.ne
  have hMxm : Measurable fun x => ENNReal.ofReal C₀ * maximalFunction ψ x :=
    (measurable_maximalFunction ψ).const_mul _
  -- Step (i): the pointwise bound in `x`
  have hSB : ∀ ε, 0 < ε → ∀ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (m + 1) / t) *
        ENNReal.ofReal (heatGradSq (m + 1) t ψ x)) ≤
      ENNReal.ofReal K' * ((ENNReal.ofReal C₀ * maximalFunction ψ x) ^ (2 - q) +
        ENNReal.ofReal (ε ^ (2 - q))) * heatDissipationTotal q ε ψ x := by
    intro ε hε x
    have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ (m + 1) / t) *
        ENNReal.ofReal (heatGradSq (m + 1) t ψ x) ≤
        ENNReal.ofReal K' * ((ENNReal.ofReal C₀ * maximalFunction ψ x) ^ (2 - q) +
          ENNReal.ofReal (ε ^ (2 - q))) * ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (x - y) *
            dissipation q ε (t / 2) ψ y) := by
      intro t ht
      have ht : 0 < t := ht
      rw [← ENNReal.ofReal_mul (div_nonneg (pow_nonneg ht.le _) ht.le), pow_succ,
        mul_div_cancel_right₀ _ ht.ne']
      have h1 := hK ψ hψ hcψ hε hq1 hq2 ht x
      have h2 := lintegral_heatMaximalKernel_mul_regBase_le hCk0 hCk hC₀ hψ.continuous hε hq1 hq2
        ht x
      refine h1.trans ((mul_le_mul' le_rfl (mul_le_mul' h2 le_rfl)).trans (le_of_eq ?_))
      rw [hK'def, ENNReal.ofReal_mul (div_nonneg hK0 hqq.le)]
      ring
    unfold heatDissipationTotal
    calc (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (m + 1) / t) *
          ENNReal.ofReal (heatGradSq (m + 1) t ψ x))
        ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal K' * ((ENNReal.ofReal C₀ * maximalFunction ψ x) ^ (2 - q) +
            ENNReal.ofReal (ε ^ (2 - q))) * ∫⁻ y, ENNReal.ofReal (euclideanHeatKernel t (x - y) *
              dissipation q ε (t / 2) ψ y) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact hpt t ht
      _ = _ := lintegral_const_mul'' _
          ((measurable_heatDissipationIntegrand hψ hε).lintegral_prod_right'.comp
            (measurable_const.prodMk measurable_id)).aemeasurable
  rcases hq2.lt_or_eq with hq2 | rfl
  swap
  · -- `q = 2`: no Hölder inequality, `ε = 1`
    have h1 : ∀ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (m + 1) / t) *
          ENNReal.ofReal (heatGradSq (m + 1) t ψ x)) ^ ((2 : ℝ) / 2) ≤
        ENNReal.ofReal K' * 2 * heatDissipationTotal 2 1 ψ x := fun x => by
      rw [div_self two_ne_zero, ENNReal.rpow_one]
      have h := hSB 1 one_pos x
      simp only [sub_self, ENNReal.rpow_zero, Real.rpow_zero, ENNReal.ofReal_one,
        one_add_one_eq_two] at h
      exact h
    have hB := lintegral_heatDissipationTotal_le hψ hcψ one_pos hq1 le_rfl
    rw [← hIdef] at hB
    calc ∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (m + 1) / t) *
          ENNReal.ofReal (heatGradSq (m + 1) t ψ x)) ^ ((2 : ℝ) / 2)
        ≤ ∫⁻ x, ENNReal.ofReal K' * 2 * heatDissipationTotal 2 1 ψ x := lintegral_mono h1
      _ = ENNReal.ofReal K' * 2 * ∫⁻ x, heatDissipationTotal 2 1 ψ x :=
          lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofNat_ne_top)
      _ ≤ ENNReal.ofReal K' * 2 * (2 * I) := mul_le_mul' le_rfl hB
      _ = _ := by
          rw [div_self two_ne_zero, sub_self, zero_div, Real.rpow_one, Real.rpow_zero,
            Real.rpow_one, show (2 : ℝ) * (K' * 1 * 2) = K' * 4 by ring,
            ENNReal.ofReal_mul hK'0, ENNReal.ofReal_ofNat]
          ring
  have hr0 : 0 < 2 - q := by linarith
  -- Steps (ii)-(v): on a ball, and `ε → 0`
  have hball : ∀ n : ℕ, ∫⁻ x in Metric.ball (0 : Vec d) n, (∫⁻ t in Ioi 0,
        ENNReal.ofReal (t ^ (m + 1) / t) * ENNReal.ofReal (heatGradSq (m + 1) t ψ x)) ^ (q / 2) ≤
      ENNReal.ofReal K' ^ (q / 2) * (ENNReal.ofReal L * I) ^ ((2 - q) / 2) *
        (2 * I) ^ (q / 2) := by
    intro n
    have hUtop : volume (Metric.ball (0 : Vec d) n) ≠ ⊤ := measure_ball_lt_top.ne
    have hDtop : ENNReal.ofReal K' ^ (q / 2) * volume (Metric.ball (0 : Vec d) n) ^ ((2 - q) / 2) *
        (2 * I) ^ (q / 2) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hUtop))
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hItop))
    have hε : ∀ ε, 0 < ε → ∫⁻ x in Metric.ball (0 : Vec d) n, (∫⁻ t in Ioi 0,
          ENNReal.ofReal (t ^ (m + 1) / t) * ENNReal.ofReal (heatGradSq (m + 1) t ψ x)) ^ (q / 2) ≤
        ENNReal.ofReal K' ^ (q / 2) * (ENNReal.ofReal L * I) ^ ((2 - q) / 2) *
          (2 * I) ^ (q / 2) + ENNReal.ofReal ((ε ^ (2 - q)) ^ (q / 2)) *
          (ENNReal.ofReal K' ^ (q / 2) * volume (Metric.ball (0 : Vec d) n) ^ ((2 - q) / 2) *
            (2 * I) ^ (q / 2)) := by
      intro ε hε
      have hBm := measurable_heatDissipationTotal hψ (q := q) hε
      have hrq : ∀ x, ((ENNReal.ofReal C₀ * maximalFunction ψ x) ^ (2 - q)) ^ (q / 2) =
          ((ENNReal.ofReal C₀ * maximalFunction ψ x) ^ q) ^ ((2 - q) / 2) := fun x => by
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
        ring_nf
      have hpt : ∀ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (m + 1) / t) *
            ENNReal.ofReal (heatGradSq (m + 1) t ψ x)) ^ (q / 2) ≤
          ENNReal.ofReal K' ^ (q / 2) *
            (((ENNReal.ofReal C₀ * maximalFunction ψ x) ^ q) ^ ((2 - q) / 2) *
                heatDissipationTotal q ε ψ x ^ (q / 2) +
              ENNReal.ofReal ((ε ^ (2 - q)) ^ (q / 2)) *
                (1 ^ ((2 - q) / 2) * heatDissipationTotal q ε ψ x ^ (q / 2))) := by
        intro x
        calc _ ≤ (ENNReal.ofReal K' * ((ENNReal.ofReal C₀ * maximalFunction ψ x) ^ (2 - q) +
                ENNReal.ofReal (ε ^ (2 - q))) * heatDissipationTotal q ε ψ x) ^ (q / 2) :=
              ENNReal.rpow_le_rpow (hSB ε hε x) (by positivity)
          _ = ENNReal.ofReal K' ^ (q / 2) * (((ENNReal.ofReal C₀ * maximalFunction ψ x) ^ (2 - q) +
                ENNReal.ofReal (ε ^ (2 - q))) ^ (q / 2) * heatDissipationTotal q ε ψ x ^ (q / 2)) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
                ENNReal.mul_rpow_of_nonneg _ _ (by positivity), mul_assoc]
          _ ≤ ENNReal.ofReal K' ^ (q / 2) * ((((ENNReal.ofReal C₀ * maximalFunction ψ x) ^ (2 - q))
                ^ (q / 2) + ENNReal.ofReal (ε ^ (2 - q)) ^ (q / 2)) *
                  heatDissipationTotal q ε ψ x ^ (q / 2)) := by
              gcongr
              exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity) (by linarith)
          _ = _ := by
              rw [hrq, ENNReal.ofReal_rpow_of_nonneg (x := ε ^ (2 - q)) (by positivity)
                (by positivity), ENNReal.one_rpow, one_mul, add_mul]
      have hB1 : ∫⁻ x in Metric.ball (0 : Vec d) n, heatDissipationTotal q ε ψ x ≤ 2 * I :=
        (setLIntegral_le_lintegral _ _).trans (hIdef ▸ lintegral_heatDissipationTotal_le hψ hcψ hε
          hq1 hq2.le)
      have hM1 : ∫⁻ x in Metric.ball (0 : Vec d) n, (ENNReal.ofReal C₀ * maximalFunction ψ x) ^ q ≤
          ENNReal.ofReal L * I :=
        (setLIntegral_le_lintegral _ _).trans
          (hLdef ▸ hIdef ▸ lintegral_maximalFunction_rpow_le_appD hq1 hψq hC₀0)
      have hH1 := lintegral_rpow_mul_rpow_le (volume.restrict (Metric.ball (0 : Vec d) n)) hq0 hq2
        (hMxm.pow_const q).aemeasurable hBm.aemeasurable
      have hH2 := lintegral_rpow_mul_rpow_le (volume.restrict (Metric.ball (0 : Vec d) n)) hq0 hq2
        (aemeasurable_const (b := (1 : ℝ≥0∞))) hBm.aemeasurable
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul] at hH2
      calc _ ≤ ∫⁻ x in Metric.ball (0 : Vec d) n, ENNReal.ofReal K' ^ (q / 2) *
              (((ENNReal.ofReal C₀ * maximalFunction ψ x) ^ q) ^ ((2 - q) / 2) *
                  heatDissipationTotal q ε ψ x ^ (q / 2) +
                ENNReal.ofReal ((ε ^ (2 - q)) ^ (q / 2)) *
                  (1 ^ ((2 - q) / 2) * heatDissipationTotal q ε ψ x ^ (q / 2))) :=
            lintegral_mono hpt
        _ = ENNReal.ofReal K' ^ (q / 2) * ((∫⁻ x in Metric.ball (0 : Vec d) n,
              ((ENNReal.ofReal C₀ * maximalFunction ψ x) ^ q) ^ ((2 - q) / 2) *
                heatDissipationTotal q ε ψ x ^ (q / 2)) +
              ENNReal.ofReal ((ε ^ (2 - q)) ^ (q / 2)) * ∫⁻ x in Metric.ball (0 : Vec d) n,
                1 ^ ((2 - q) / 2) * heatDissipationTotal q ε ψ x ^ (q / 2)) := by
            have hm : Measurable fun x =>
                ((ENNReal.ofReal C₀ * maximalFunction ψ x) ^ q) ^ ((2 - q) / 2) *
                  heatDissipationTotal q ε ψ x ^ (q / 2) :=
              ((hMxm.pow_const q).pow_const _).mul (hBm.pow_const _)
            rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by positivity)
              ENNReal.ofReal_ne_top), lintegral_add_left hm,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal K' ^ (q / 2) *
              ((ENNReal.ofReal L * I) ^ ((2 - q) / 2) * (2 * I) ^ (q / 2) +
                ENNReal.ofReal ((ε ^ (2 - q)) ^ (q / 2)) *
                  (volume (Metric.ball (0 : Vec d) n) ^ ((2 - q) / 2) * (2 * I) ^ (q / 2))) := by
            refine mul_le_mul' le_rfl (add_le_add ?_ (mul_le_mul' le_rfl ?_))
            · exact hH1.trans (mul_le_mul' (ENNReal.rpow_le_rpow hM1 (by positivity))
                (ENNReal.rpow_le_rpow hB1 (by positivity)))
            · exact hH2.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hB1 (by positivity)))
        _ = _ := by ring
    -- `ε → 0`
    have htend : Tendsto (fun k : ℕ => ENNReal.ofReal K' ^ (q / 2) *
          (ENNReal.ofReal L * I) ^ ((2 - q) / 2) * (2 * I) ^ (q / 2) +
          ENNReal.ofReal (((1 / ((k : ℝ) + 1)) ^ (2 - q)) ^ (q / 2)) *
          (ENNReal.ofReal K' ^ (q / 2) * volume (Metric.ball (0 : Vec d) n) ^ ((2 - q) / 2) *
            (2 * I) ^ (q / 2)))
        atTop (𝓝 (ENNReal.ofReal K' ^ (q / 2) * (ENNReal.ofReal L * I) ^ ((2 - q) / 2) *
          (2 * I) ^ (q / 2) + 0 * (ENNReal.ofReal K' ^ (q / 2) *
            volume (Metric.ball (0 : Vec d) n) ^ ((2 - q) / 2) * (2 * I) ^ (q / 2)))) := by
      refine tendsto_const_nhds.add (ENNReal.Tendsto.mul_const ?_ (Or.inr hDtop))
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      have h0 : ((0 : ℝ) ^ (2 - q)) ^ (q / 2) = 0 := by
        rw [Real.zero_rpow hr0.ne', Real.zero_rpow (by positivity)]
      rw [← h0]
      exact (tendsto_one_div_add_atTop_nhds_zero_nat.rpow_const (Or.inr hr0.le)).rpow_const
        (Or.inr (by positivity))
    rw [zero_mul, add_zero] at htend
    exact ge_of_tendsto' htend fun k => hε _ (by positivity)
  -- Step (vi): balls exhaust the space
  have hdir : Directed (· ⊆ ·) fun n : ℕ => Metric.ball (0 : Vec d) n :=
    Monotone.directed_le fun a b hab => Metric.ball_subset_ball (Nat.cast_le.2 hab)
  have hall : ∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (m + 1) / t) *
        ENNReal.ofReal (heatGradSq (m + 1) t ψ x)) ^ (q / 2) ≤
      ENNReal.ofReal K' ^ (q / 2) * (ENNReal.ofReal L * I) ^ ((2 - q) / 2) *
        (2 * I) ^ (q / 2) := by
    rw [← setLIntegral_univ, ← Metric.iUnion_ball_nat (0 : Vec d),
      setLIntegral_iUnion_of_directed _ hdir]
    exact iSup_le hball
  -- Step (vii): the constants
  refine hall.trans ((le_of_eq ?_).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (le_mul_of_one_le_left hc0 one_le_two)) le_rfl))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hK'0 (by positivity),
    ENNReal.ofReal_rpow_of_nonneg hL0 (by positivity),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ENNReal.ofReal_rpow_of_nonneg zero_le_two (by positivity)]
  have hII : I ^ ((2 - q) / 2) * I ^ (q / 2) = I := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
      show (2 - q) / 2 + q / 2 = 1 by ring, ENNReal.rpow_one]
  calc ENNReal.ofReal (K' ^ (q / 2)) * (ENNReal.ofReal (L ^ ((2 - q) / 2)) *
        I ^ ((2 - q) / 2)) * (ENNReal.ofReal (2 ^ (q / 2)) * I ^ (q / 2))
      = (ENNReal.ofReal (K' ^ (q / 2)) * ENNReal.ofReal (L ^ ((2 - q) / 2)) *
          ENNReal.ofReal (2 ^ (q / 2))) * (I ^ ((2 - q) / 2) * I ^ (q / 2)) := by ring
    _ = _ := by
        rw [hII, ← ENNReal.ofReal_mul (Real.rpow_nonneg hK'0 _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hK'0 _) (Real.rpow_nonneg hL0 _))]

/-- **(D.8) for `q ∈ (1, 2]`.** For `k ≥ 1` and `q ∈ (1, 2]` there is `C(k, q, d)` such that for
every smooth compactly supported `f`,
`‖(∫_0^∞ t^k |∇^k(Φ(t, ·) ∗ f)|² dt/t)^{1/2}‖_{L^q(ℝ^d)} ≤ C ‖f‖_{L^q(ℝ^d)}`. -/
theorem heatSquareFunction_lq_le_of_le_two (k : ℕ) (hk : 1 ≤ k) {q : ℝ} (hq1 : 1 < q)
    (hq2 : q ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k / t) *
          ENNReal.ofReal (heatGradSq k t f x)) ^ (q / 2)) ^ (1 / q) ≤
        ENNReal.ofReal C * (∫⁻ x, ‖f x‖ₑ ^ q) ^ (1 / q) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hq0 : 0 < q := by linarith
  obtain ⟨C, hC0, hC⟩ := lintegral_heatSquare_rpow_le_of_le_two (d := d) m hq1 hq2
  refine ⟨C ^ (1 / q), Real.rpow_nonneg hC0 _, fun f hf hcf => ?_⟩
  calc _ ≤ (ENNReal.ofReal C * ∫⁻ x, ‖f x‖ₑ ^ q) ^ (1 / q) :=
        ENNReal.rpow_le_rpow (hC f hf hcf) (by positivity)
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg hC0 (by positivity)]

end QSH
