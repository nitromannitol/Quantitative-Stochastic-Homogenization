import QuantitativeStochasticHomogenization.AppB.ConvexDistance

/-!
# Proposition B.14 on convex domains: Stein's operator, values in `U`, linearity

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.14 (AKM 28493-28505), the extension theorem.
Filled gap: AKM 28493-28505 gives no proof and cites Stein, Chapter VI.5. This file and its
sequel give the cited construction on a bounded convex domain `U`, in the radial form with the
Euclidean distance `δ = dist(·, U)` of `AppB/ConvexDistance.lean` (plan row X4).

Normalization: `B_r(a) ⊆ U ⊆ B_{R₀}(a)` with Euclidean balls (`ball`). For `x ∉ Ū` the sample
centers are `c_λ(x) = x - λ (2/r) δ(x) (x - a)`, `λ ∈ [1, 2]`: the point `x` moved towards `a` by
a multiple of `δ(x)`. The operator is `S u = u` on `U`, `S u = 0` on `∂U`, and outside `Ū`

  `S u (x) = θ(x) (2 A_1 u(x) - A_2 u(x))`,  `A_λ u(x) = ∫ φ(w) u(c_λ(x) + ρ(x) w) dw`,

where `ρ(x) = δ(x) / (2d + 2)`, `φ` is a smooth even bump with `∫ φ = 1` supported in the unit
ball of the sup norm, and `θ` is a cutoff supported where `δ ≤ r/8`.

Filled gap: the construction versus Stein's. Stein's operator (the one the citation names) is
`∫_1^2 u(x - λ c δ(x) x/|x|) ψ(λ) dλ` with a weight `ψ` of moments `∫ ψ = 1`, `∫ λ ψ = 0`. Here
the λ-measure is the two-point measure `2 δ_1 - δ_2`, which has the same two moments
`∑ c_λ = 1`, `∑ c_λ λ = 0`, and each sample is averaged against a bump `φ` at scale `ρ ∝ δ`, with
`∫ φ = 1`, `∫ φ(w) w dw = 0`; the average makes `A_λ u(x)` depend only on the class of `u` in
`L¹(U)`. These four moments are all that two derivatives use: the values and gradients of the two
sides match on `∂U`, the `∇²δ = O(1/δ)` term multiplied by `λ` cancels through `∑ c_λ λ = 0` (a
difference along a segment of length `O(δ)` in the convex `U`), and the one multiplied by `w`
through `∫ φ w = 0` (Poincaré on the sample balls). The displacement is `λ (2/r) δ(x) (x - a)`,
towards the center `a` of the inner ball, in place of the plan's `λ c δ(x) x/|x|`: its length is
`(2/r) |x - a| δ(x)` with `|x - a| ∈ [r, R₀ + r/8]`, and it is smooth outside `Ū` like `δ`. Ruling
of 10 Dec (plan row X4, audit ra155).

* `ball_steinCenter_subset`: values in `U` (step 1 of the row): `B_{δ(x)}(c_λ(x)) ⊆ U` when
  `δ(x) ≤ r/8`, from the cone `conv(B_r(a) ∪ {P x}) ⊆ U`.
* `steinSample_mem`, `ball_steinSample_subset`: the samples `c_λ(x) + ρ(x) w`, `‖w‖ ≤ 1`, lie in
  `U` with margin `δ(x)/2`.
* `integral_steinBump`, `integral_steinBump_mul_apply`: `∫ φ = 1`, `∫ φ(w) w_j dw = 0`.
* `exists_steinExtension`: linearity (step 2 of the row): a linear `Ext` on all functions, equal
  to `S` on the functions integrable on `U` (`LinearMap.exists_extend`).
* `steinPre_eq_zero_of_le`: `S u` vanishes outside `B_{R₀ + r}(a)`.
* `steinRaw_affine`: `2 A_1 - A_2` reproduces affine functions (the two moments), the input of
  the derivative bounds.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Euclidean helpers -/

private theorem continuous_euclideanNorm_se : Continuous (euclideanNorm : Vec d → ℝ) := by
  have : Continuous fun v : Vec d => Real.sqrt (∑ k, v k * v k) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun k _ =>
      (continuous_apply k).mul (continuous_apply k))
  exact this

private theorem euclideanNorm_le_mul_norm_se (v : Vec d) : euclideanNorm v ≤ d * ‖v‖ := by
  have h2 : euclideanNorm v ≤ ∑ j, |v j| := euclideanNorm_le_sum_abs_apply v
  have h3 : ∑ j, |v j| ≤ ∑ _j : Fin d, ‖v‖ := Finset.sum_le_sum fun j _ => by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm v j
  have h4 : ∑ _j : Fin d, ‖v‖ = d * ‖v‖ := by simp
  linarith

private theorem euclideanNorm_sub_le_of_mem_closure_se {U : Set (Vec d)} {a : Vec d} {R₀ : ℝ}
    (hR : U ⊆ ball a R₀) {p : Vec d} (hp : p ∈ closure U) : euclideanNorm (p - a) ≤ R₀ := by
  have hc : IsClosed {y : Vec d | euclideanNorm (y - a) ≤ R₀} :=
    isClosed_le (continuous_euclideanNorm_se.comp (continuous_id.sub continuous_const))
      continuous_const
  refine closure_minimal (fun y hy => ?_) hc hp
  have h : euclideanNorm (y - a) < R₀ := hR hy
  exact h.le

/-- The cone of a ball and a point of the closure: for `t ∈ (0, 1]` and `p ∈ Ū`, the ball
`B_{tr}(t a + (1 - t) p)` lies in the open convex `U ⊇ B_r(a)`. -/
private theorem ball_combo_subset_se {U : Set (Vec d)} {a : Vec d} {r : ℝ} (hU : Convex ℝ U)
    (hUo : IsOpen U) (ha : ball a r ⊆ U) {p : Vec d} (hp : p ∈ closure U) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) : ball (t • a + (1 - t) • p) (t * r) ⊆ U := by
  intro y hy
  have hy' : euclideanNorm (y - (t • a + (1 - t) • p)) < t * r := hy
  have hv : a + t⁻¹ • (y - (t • a + (1 - t) • p)) ∈ interior U := by
    rw [hUo.interior_eq]
    apply ha
    show euclideanNorm (a + t⁻¹ • (y - (t • a + (1 - t) • p)) - a) < r
    rw [add_sub_cancel_left, euclideanNorm_smul_abs, abs_inv, abs_of_pos ht0,
      inv_mul_lt_iff₀ ht0]
    exact hy'
  have hy_eq : t • (a + t⁻¹ • (y - (t • a + (1 - t) • p))) + (1 - t) • p = y := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    abel
  have hmem := hU.combo_interior_closure_mem_interior hv hp ht0 (sub_nonneg.2 ht1)
    (by ring)
  rw [hUo.interior_eq, hy_eq] at hmem
  exact hmem

/-! ## The sample centers and values in `U` -/

/-- The sample center `c_λ(x) = x - λ (2/r) δ(x) (x - a)`. -/
def steinCenter (U : Set (Vec d)) (a : Vec d) (r lam : ℝ) (x : Vec d) : Vec d :=
  x - (lam * (2 / r) * euclideanInfDist U x) • (x - a)

variable {U : Set (Vec d)} {a : Vec d} {r : ℝ}

/-- **Values in `U`** (step 1 of plan row X4). If `B_r(a) ⊆ U`, `x ∉ Ū`, `δ(x) ≤ r/8` and
`λ ∈ [1, 2]`, the ball of radius `δ(x)` around `c_λ(x)` lies in `U`. With `P x ∈ Ū` the nearest
point and `t = λ (2/r) δ(x) ≤ 1/2`, the ball `B_{tr}(t a + (1 - t) P x)` lies in `U` by
convexity, its center is at distance `(1 - t) δ(x)` from `c_λ(x)`, and `tr = 2λ δ(x) ≥ 2 δ(x)`. -/
theorem ball_steinCenter_subset (hU : Convex ℝ U) (hUo : IsOpen U) (hne : U.Nonempty)
    (hr : 0 < r) (ha : ball a r ⊆ U) {x : Vec d} (hx : x ∉ closure U)
    (hδ : euclideanInfDist U x ≤ r / 8) {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam ≤ 2) :
    ball (steinCenter U a r lam x) (euclideanInfDist U x) ⊆ U := by
  have hδ0 : 0 < euclideanInfDist U x := (euclideanInfDist_pos_iff hne).2 hx
  have hp := convexProjection_mem_closure hU hne x
  have hxp := euclideanNorm_sub_convexProjection hU hne x
  generalize convexProjection U x = p at hp hxp
  have hc : steinCenter U a r lam x = x - (lam * (2 / r) * euclideanInfDist U x) • (x - a) :=
    rfl
  rw [hc]
  generalize euclideanInfDist U x = δ at hδ0 hδ hxp ⊢
  have hl : 0 < lam := by linarith
  have ht0 : 0 < lam * (2 / r) * δ := mul_pos (mul_pos hl (div_pos two_pos hr)) hδ0
  have ht1 : lam * (2 / r) * δ ≤ 1 / 2 := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_right h2 (div_pos two_pos hr).le) hδ hδ0.le
      (mul_pos two_pos (div_pos two_pos hr)).le
    have e : 2 * (2 / r) * (r / 8) = 1 / 2 := by
      rw [show (2 : ℝ) * (2 / r) * (r / 8) = r / r / 2 by ring, div_self hr.ne']
    linarith
  have htr : lam * (2 / r) * δ * r = 2 * lam * δ := by
    rw [show lam * (2 / r) * δ * r = 2 * lam * δ * (r / r) by ring, div_self hr.ne', mul_one]
  generalize lam * (2 / r) * δ = t at ht0 ht1 htr ⊢
  have hq := ball_combo_subset_se hU hUo ha hp ht0 (by linarith)
  intro z hz
  apply hq
  have hz' : euclideanNorm (z - (x - t • (x - a))) < δ := hz
  have hcq : x - t • (x - a) - (t • a + (1 - t) • p) = (1 - t) • (x - p) := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  have e1 : z - (t • a + (1 - t) • p) =
      (z - (x - t • (x - a))) + (x - t • (x - a) - (t • a + (1 - t) • p)) := by abel
  show euclideanNorm (z - (t • a + (1 - t) • p)) < t * r
  rw [e1, hcq]
  refine (euclideanNorm_add_le _ _).trans_lt ?_
  rw [euclideanNorm_smul_abs, abs_of_nonneg (by linarith), hxp, htr]
  nlinarith [mul_pos ht0 hδ0, mul_le_mul_of_nonneg_right h1 hδ0.le]

/-- The displacement of the sample center: `|x - c_λ(x)| = |λ (2/r) δ(x)| |x - a|`. -/
theorem euclideanNorm_sub_steinCenter (U : Set (Vec d)) (a : Vec d) (r lam : ℝ) (x : Vec d) :
    euclideanNorm (x - steinCenter U a r lam x) =
      |lam * (2 / r) * euclideanInfDist U x| * euclideanNorm (x - a) := by
  rw [steinCenter, sub_sub_cancel, euclideanNorm_smul_abs]

/-- `|x - a| ≤ δ(x) + R₀` when `U ⊆ B_{R₀}(a)`. -/
theorem euclideanNorm_sub_le_steinDist (hU : Convex ℝ U) (hne : U.Nonempty) {R₀ : ℝ}
    (hR : U ⊆ ball a R₀) (x : Vec d) :
    euclideanNorm (x - a) ≤ euclideanInfDist U x + R₀ := by
  have h1 := euclideanNorm_sub_convexProjection hU hne x
  have h2 := euclideanNorm_sub_le_of_mem_closure_se hR (convexProjection_mem_closure hU hne x)
  have e : x - a = (x - convexProjection U x) + (convexProjection U x - a) := by abel
  rw [e]
  exact (euclideanNorm_add_le _ _).trans (by linarith)

/-! ## The mollifier -/

/-- The bump of `Vec d` with radii `1/2` and `1` (sup norm), centered at `0`. -/
def steinBumpData (d : ℕ) : ContDiffBump (0 : Vec d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The mollifier `φ` of the Stein operator: the normalized bump, `∫ φ = 1`, supported in the
unit ball of the sup norm, even. -/
def steinBump (d : ℕ) : Vec d → ℝ := (steinBumpData d).normed volume

theorem steinBump_nonneg (w : Vec d) : 0 ≤ steinBump d w := (steinBumpData d).nonneg_normed w

theorem integral_steinBump : ∫ w, steinBump d w = 1 := (steinBumpData d).integral_normed

theorem steinBump_neg (w : Vec d) : steinBump d (-w) = steinBump d w :=
  (steinBumpData d).normed_neg w

theorem continuous_steinBump : Continuous (steinBump d) := (steinBumpData d).continuous_normed

theorem hasCompactSupport_steinBump : HasCompactSupport (steinBump d) :=
  (steinBumpData d).hasCompactSupport_normed

theorem integrable_steinBump : Integrable (steinBump d) := (steinBumpData d).integrable_normed

theorem norm_lt_one_of_steinBump_ne_zero {w : Vec d} (h : steinBump d w ≠ 0) : ‖w‖ < 1 := by
  have hw : w ∈ Function.support ((steinBumpData d).normed volume) := h
  rw [(steinBumpData d).support_normed_eq, Metric.mem_ball, dist_zero_right] at hw
  exact hw

theorem exists_abs_steinBump_le : ∃ M, ∀ w : Vec d, |steinBump d w| ≤ M := by
  obtain ⟨M, hM⟩ :=
    continuous_steinBump.bounded_above_of_compact_support (hasCompactSupport_steinBump (d := d))
  exact ⟨M, fun w => by rw [← Real.norm_eq_abs]; exact hM w⟩

theorem integrable_steinBump_mul_apply (j : Fin d) :
    Integrable fun w : Vec d => steinBump d w * w j :=
  (continuous_steinBump.mul (continuous_apply j)).integrable_of_hasCompactSupport
    (hasCompactSupport_steinBump.mul_right (f' := fun w : Vec d => w j))

/-- **The first moments of `φ` vanish**: `∫ φ(w) w_j dw = 0`, since `φ` is even. -/
theorem integral_steinBump_mul_apply (j : Fin d) : ∫ w, steinBump d w * w j = 0 := by
  have h := integral_neg_eq_self (fun w : Vec d => steinBump d w * w j) volume
  simp only [steinBump_neg, Pi.neg_apply, mul_neg, integral_neg] at h
  linarith

/-! ## The samples -/

/-- The radius of the average: `ρ(x) = δ(x) / (2d + 2)`. -/
def steinRadius (U : Set (Vec d)) (x : Vec d) : ℝ := euclideanInfDist U x / (2 * d + 2)

theorem euclideanNorm_steinRadius_smul_lt {x : Vec d} (hδ0 : 0 < euclideanInfDist U x)
    {w : Vec d} (hw : ‖w‖ ≤ 1) :
    euclideanNorm (steinRadius U x • w) < euclideanInfDist U x / 2 := by
  have hd : (0 : ℝ) < 2 * d + 2 := by positivity
  have hρ : 0 ≤ steinRadius U x := div_nonneg hδ0.le hd.le
  have hw' : euclideanNorm w ≤ d :=
    (euclideanNorm_le_mul_norm_se w).trans (mul_le_of_le_one_right (Nat.cast_nonneg d) hw)
  rw [euclideanNorm_smul_abs, abs_of_nonneg hρ]
  calc steinRadius U x * euclideanNorm w ≤ steinRadius U x * d :=
        mul_le_mul_of_nonneg_left hw' hρ
    _ < euclideanInfDist U x / 2 := by
        rw [steinRadius, div_mul_eq_mul_div, div_lt_div_iff₀ hd two_pos]
        nlinarith

/-- The sample `c_λ(x) + ρ(x) w`, `‖w‖ ≤ 1`, is within `δ(x)/2` of `c_λ(x)`. -/
theorem steinSample_mem_ball (hne : U.Nonempty) {x : Vec d} (hx : x ∉ closure U) (lam : ℝ)
    {w : Vec d} (hw : ‖w‖ ≤ 1) :
    steinCenter U a r lam x + steinRadius U x • w ∈
      ball (steinCenter U a r lam x) (euclideanInfDist U x / 2) := by
  show euclideanNorm (steinCenter U a r lam x + steinRadius U x • w - steinCenter U a r lam x) <
    euclideanInfDist U x / 2
  rw [add_sub_cancel_left]
  exact euclideanNorm_steinRadius_smul_lt ((euclideanInfDist_pos_iff hne).2 hx) hw

/-- **The samples lie in `U` with margin `δ(x)/2`.** -/
theorem ball_steinSample_subset (hU : Convex ℝ U) (hUo : IsOpen U) (hne : U.Nonempty)
    (hr : 0 < r) (ha : ball a r ⊆ U) {x : Vec d} (hx : x ∉ closure U)
    (hδ : euclideanInfDist U x ≤ r / 8) {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam ≤ 2) {w : Vec d}
    (hw : ‖w‖ ≤ 1) :
    ball (steinCenter U a r lam x + steinRadius U x • w) (euclideanInfDist U x / 2) ⊆ U := by
  refine Subset.trans ?_ (ball_steinCenter_subset hU hUo hne hr ha hx hδ h1 h2)
  intro z hz
  have hz' : euclideanNorm (z - (steinCenter U a r lam x + steinRadius U x • w)) <
      euclideanInfDist U x / 2 := hz
  have hs : euclideanNorm (steinCenter U a r lam x + steinRadius U x • w -
      steinCenter U a r lam x) < euclideanInfDist U x / 2 := steinSample_mem_ball hne hx lam hw
  show euclideanNorm (z - steinCenter U a r lam x) < euclideanInfDist U x
  have e : z - steinCenter U a r lam x = (z - (steinCenter U a r lam x + steinRadius U x • w)) +
      (steinCenter U a r lam x + steinRadius U x • w - steinCenter U a r lam x) := by abel
  rw [e]
  exact (euclideanNorm_add_le _ _).trans_lt (by linarith)

/-- **The samples lie in `U`.** -/
theorem steinSample_mem (hU : Convex ℝ U) (hUo : IsOpen U) (hne : U.Nonempty)
    (hr : 0 < r) (ha : ball a r ⊆ U) {x : Vec d} (hx : x ∉ closure U)
    (hδ : euclideanInfDist U x ≤ r / 8) {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam ≤ 2) {w : Vec d}
    (hw : ‖w‖ ≤ 1) : steinCenter U a r lam x + steinRadius U x • w ∈ U := by
  apply ball_steinCenter_subset hU hUo hne hr ha hx hδ h1 h2
  have h : euclideanNorm (steinCenter U a r lam x + steinRadius U x • w -
      steinCenter U a r lam x) < euclideanInfDist U x / 2 := steinSample_mem_ball hne hx lam hw
  have hδ0 := (euclideanInfDist_pos_iff hne).2 hx
  show euclideanNorm (steinCenter U a r lam x + steinRadius U x • w -
    steinCenter U a r lam x) < euclideanInfDist U x
  linarith

/-! ## The operator -/

/-- The average `A_λ u(x) = ∫ φ(w) u(c_λ(x) + ρ(x) w) dw`. -/
def steinAvg (U : Set (Vec d)) (a : Vec d) (r lam : ℝ) (u : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ w, steinBump d w * u (steinCenter U a r lam x + steinRadius U x • w)

/-- Stein's combination `2 A_1 u - A_2 u`. -/
def steinRaw (U : Set (Vec d)) (a : Vec d) (r : ℝ) (u : Vec d → ℝ) (x : Vec d) : ℝ :=
  2 * steinAvg U a r 1 u x - steinAvg U a r 2 u x

/-- The operator before its extension to all functions: `u` on `U`, `θ (2 A_1 u - A_2 u)`
outside `Ū`, and `0` on `∂U`. -/
def steinPre (U : Set (Vec d)) (a : Vec d) (r : ℝ) (θ u : Vec d → ℝ) : Vec d → ℝ :=
  U.indicator u + (closure U)ᶜ.indicator fun x => θ x * steinRaw U a r u x

theorem steinPre_of_mem {θ u : Vec d → ℝ} {x : Vec d} (hx : x ∈ U) :
    steinPre U a r θ u x = u x := by
  have hxc : x ∉ (closure U)ᶜ := fun h => h (subset_closure hx)
  simp only [steinPre, Pi.add_apply, Set.indicator_of_mem hx, Set.indicator_of_notMem hxc,
    add_zero]

theorem steinPre_of_notMem_closure {θ u : Vec d → ℝ} {x : Vec d} (hx : x ∉ closure U) :
    steinPre U a r θ u x = θ x * steinRaw U a r u x := by
  have hxU : x ∉ U := fun h => hx (subset_closure h)
  have hxc : x ∈ (closure U)ᶜ := hx
  simp only [steinPre, Pi.add_apply, Set.indicator_of_notMem hxU, Set.indicator_of_mem hxc,
    zero_add]

private theorem integrable_bdd_mul_se {f g : Vec d → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ w, |f w| ≤ M) (hg : Integrable g) : Integrable fun w => f w * g w :=
  (hg.norm.const_mul M).mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun w => by
      rw [norm_mul, Real.norm_eq_abs (f w)]
      exact mul_le_mul_of_nonneg_right (hM w) (norm_nonneg _))

/-- For `u` integrable on `U`, the integrand of `A_λ u(x)` is integrable: the samples lie in `U`
and `w ↦ c + ρ w` is an affine change of variables. -/
theorem integrable_steinBump_mul_comp (hU : Convex ℝ U) (hUo : IsOpen U) (hne : U.Nonempty)
    (hr : 0 < r) (ha : ball a r ⊆ U) {x : Vec d} (hx : x ∉ closure U)
    (hδ : euclideanInfDist U x ≤ r / 8) {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam ≤ 2)
    {u : Vec d → ℝ} (hu : IntegrableOn u U) :
    Integrable fun w => steinBump d w * u (steinCenter U a r lam x + steinRadius U x • w) := by
  have hδ0 : 0 < euclideanInfDist U x := (euclideanInfDist_pos_iff hne).2 hx
  have hρ : steinRadius U x ≠ 0 := (div_pos hδ0 (by positivity)).ne'
  have hi : Integrable (U.indicator u) := (integrable_indicator_iff hUo.measurableSet).2 hu
  have hc : Integrable fun w : Vec d =>
      U.indicator u (steinCenter U a r lam x + steinRadius U x • w) :=
    (hi.comp_add_left (steinCenter U a r lam x)).comp_smul hρ
  obtain ⟨M, hM⟩ := exists_abs_steinBump_le (d := d)
  refine (integrable_bdd_mul_se continuous_steinBump hM hc).congr
    (Eventually.of_forall fun w => ?_)
  show steinBump d w * U.indicator u (steinCenter U a r lam x + steinRadius U x • w) =
    steinBump d w * u (steinCenter U a r lam x + steinRadius U x • w)
  by_cases hw : steinBump d w = 0
  · rw [hw, zero_mul, zero_mul]
  · rw [Set.indicator_of_mem (steinSample_mem hU hUo hne hr ha hx hδ h1 h2
      (norm_lt_one_of_steinBump_ne_zero hw).le)]

theorem steinAvg_add (hU : Convex ℝ U) (hUo : IsOpen U) (hne : U.Nonempty)
    (hr : 0 < r) (ha : ball a r ⊆ U) {x : Vec d} (hx : x ∉ closure U)
    (hδ : euclideanInfDist U x ≤ r / 8) {lam : ℝ} (h1 : 1 ≤ lam) (h2 : lam ≤ 2)
    {u v : Vec d → ℝ} (hu : IntegrableOn u U) (hv : IntegrableOn v U) :
    steinAvg U a r lam (u + v) x = steinAvg U a r lam u x + steinAvg U a r lam v x := by
  simp only [steinAvg, Pi.add_apply, mul_add]
  exact integral_add (integrable_steinBump_mul_comp hU hUo hne hr ha hx hδ h1 h2 hu)
    (integrable_steinBump_mul_comp hU hUo hne hr ha hx hδ h1 h2 hv)

theorem steinAvg_smul (c : ℝ) (u : Vec d → ℝ) (lam : ℝ) (x : Vec d) :
    steinAvg U a r lam (c • u) x = c * steinAvg U a r lam u x := by
  simp only [steinAvg, Pi.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext w
  ring

theorem steinRaw_add (hU : Convex ℝ U) (hUo : IsOpen U) (hne : U.Nonempty)
    (hr : 0 < r) (ha : ball a r ⊆ U) {x : Vec d} (hx : x ∉ closure U)
    (hδ : euclideanInfDist U x ≤ r / 8) {u v : Vec d → ℝ} (hu : IntegrableOn u U)
    (hv : IntegrableOn v U) :
    steinRaw U a r (u + v) x = steinRaw U a r u x + steinRaw U a r v x := by
  rw [steinRaw, steinRaw, steinRaw,
    steinAvg_add hU hUo hne hr ha hx hδ le_rfl one_le_two hu hv,
    steinAvg_add hU hUo hne hr ha hx hδ one_le_two le_rfl hu hv]
  ring

theorem steinRaw_smul (c : ℝ) (u : Vec d → ℝ) (x : Vec d) :
    steinRaw U a r (c • u) x = c * steinRaw U a r u x := by
  rw [steinRaw, steinRaw, steinAvg_smul, steinAvg_smul]
  ring

/-- `S` is additive on the functions integrable on `U`. -/
theorem steinPre_add (hU : Convex ℝ U) (hUo : IsOpen U) (hne : U.Nonempty)
    (hr : 0 < r) (ha : ball a r ⊆ U) {θ : Vec d → ℝ}
    (hθ : ∀ x, θ x ≠ 0 → euclideanInfDist U x ≤ r / 8) {u v : Vec d → ℝ}
    (hu : IntegrableOn u U) (hv : IntegrableOn v U) :
    steinPre U a r θ (u + v) = steinPre U a r θ u + steinPre U a r θ v := by
  funext x
  rw [Pi.add_apply]
  by_cases hxU : x ∈ U
  · rw [steinPre_of_mem hxU, steinPre_of_mem hxU, steinPre_of_mem hxU, Pi.add_apply]
  · by_cases hxc : x ∈ closure U
    · have hxc' : x ∉ (closure U)ᶜ := fun h => h hxc
      simp only [steinPre, Pi.add_apply, Set.indicator_of_notMem hxU,
        Set.indicator_of_notMem hxc', add_zero]
    · rw [steinPre_of_notMem_closure hxc, steinPre_of_notMem_closure hxc,
        steinPre_of_notMem_closure hxc]
      by_cases hθ0 : θ x = 0
      · rw [hθ0, zero_mul, zero_mul, zero_mul, add_zero]
      · rw [steinRaw_add hU hUo hne hr ha hxc (hθ x hθ0) hu hv]
        ring

/-- `S` is homogeneous. -/
theorem steinPre_smul (θ : Vec d → ℝ) (c : ℝ) (u : Vec d → ℝ) :
    steinPre U a r θ (c • u) = c • steinPre U a r θ u := by
  funext x
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hxU : x ∈ U
  · rw [steinPre_of_mem hxU, steinPre_of_mem hxU, Pi.smul_apply, smul_eq_mul]
  · by_cases hxc : x ∈ closure U
    · have hxc' : x ∉ (closure U)ᶜ := fun h => h hxc
      simp only [steinPre, Pi.add_apply, Set.indicator_of_notMem hxU,
        Set.indicator_of_notMem hxc', add_zero, mul_zero]
    · rw [steinPre_of_notMem_closure hxc, steinPre_of_notMem_closure hxc, steinRaw_smul]
      ring

/-- The functions integrable on `U`, a subspace of the functions `Vec d → ℝ`. -/
def steinIntegrableSubmodule (U : Set (Vec d)) : Submodule ℝ (Vec d → ℝ) where
  carrier := {u | IntegrableOn u U volume}
  add_mem' := fun {u v} (hu : IntegrableOn u U volume) (hv : IntegrableOn v U volume) =>
    Integrable.add (μ := volume.restrict U) hu hv
  zero_mem' := integrableOn_zero
  smul_mem' := fun c {u} (hu : IntegrableOn u U volume) =>
    Integrable.smul (μ := volume.restrict U) c hu

/-- **Linearity** (step 2 of plan row X4). There is a linear map `Ext` on all functions
`Vec d → ℝ` which equals `S` on the functions integrable on `U` (a linear extension of `S` from
that subspace, `LinearMap.exists_extend`). -/
theorem exists_steinExtension (hU : Convex ℝ U) (hUo : IsOpen U) (hne : U.Nonempty)
    (hr : 0 < r) (ha : ball a r ⊆ U) {θ : Vec d → ℝ}
    (hθ : ∀ x, θ x ≠ 0 → euclideanInfDist U x ≤ r / 8) :
    ∃ Ext : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ),
      ∀ u : Vec d → ℝ, IntegrableOn u U → Ext u = steinPre U a r θ u := by
  let S : steinIntegrableSubmodule U →ₗ[ℝ] (Vec d → ℝ) :=
    { toFun := fun u => steinPre U a r θ u.1
      map_add' := fun u v => steinPre_add hU hUo hne hr ha hθ u.2 v.2
      map_smul' := fun c u => steinPre_smul θ c u.1 }
  obtain ⟨g, hg⟩ := LinearMap.exists_extend S
  refine ⟨g, fun u hu => ?_⟩
  have h := LinearMap.congr_fun hg ⟨u, hu⟩
  exact h

/-- **Support**: `S u` vanishes outside `B_{R₀ + r}(a)`, where `θ = 0` and `u` is not used. -/
theorem steinPre_eq_zero_of_le (hU : Convex ℝ U) (hne : U.Nonempty) (hr : 0 < r) {R₀ : ℝ}
    (hR : U ⊆ ball a R₀) {θ : Vec d → ℝ} (hθ : ∀ x, θ x ≠ 0 → euclideanInfDist U x ≤ r / 8)
    (u : Vec d → ℝ) {x : Vec d} (hx : R₀ + r ≤ euclideanNorm (x - a)) :
    steinPre U a r θ u x = 0 := by
  have hxU : x ∉ U := fun h => by
    have h' : euclideanNorm (x - a) < R₀ := hR h
    linarith
  have hθ0 : θ x = 0 := by
    by_contra h
    have h1 := hθ x h
    have h2 := euclideanNorm_sub_le_steinDist hU hne hR x
    linarith
  by_cases hxc : x ∈ closure U
  · have hxc' : x ∉ (closure U)ᶜ := fun h => h hxc
    simp only [steinPre, Pi.add_apply, Set.indicator_of_notMem hxU,
      Set.indicator_of_notMem hxc', add_zero]
  · rw [steinPre_of_notMem_closure hxc, hθ0, zero_mul]

/-! ## Affine functions -/

/-- `A_λ` maps the affine function `y ↦ c + β · y` to its value at the center `c_λ(x)`, by
`∫ φ = 1` and `∫ φ(w) w dw = 0`. -/
theorem steinAvg_affine (c : ℝ) (β : Vec d) (lam : ℝ) (x : Vec d) :
    steinAvg U a r lam (fun y => c + dot β y) x = c + dot β (steinCenter U a r lam x) := by
  have e : ∀ w : Vec d,
      steinBump d w * (c + dot β (steinCenter U a r lam x + steinRadius U x • w)) =
        (c + dot β (steinCenter U a r lam x)) * steinBump d w +
          ∑ j, steinRadius U x * β j * (steinBump d w * w j) := by
    intro w
    have h : dot β (steinCenter U a r lam x + steinRadius U x • w) =
        dot β (steinCenter U a r lam x) + ∑ j, steinRadius U x * β j * w j := by
      simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h, show ∑ j, steinRadius U x * β j * (steinBump d w * w j) =
      steinBump d w * ∑ j, steinRadius U x * β j * w j by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring]
    ring
  have hi : ∀ j ∈ (Finset.univ : Finset (Fin d)), Integrable
      (fun w : Vec d => steinRadius U x * β j * (steinBump d w * w j)) :=
    fun j _ => (integrable_steinBump_mul_apply j).const_mul _
  show ∫ w, steinBump d w * (c + dot β (steinCenter U a r lam x + steinRadius U x • w)) = _
  rw [integral_congr_ae (Eventually.of_forall e),
    integral_add (integrable_steinBump.const_mul _) (integrable_finsetSum _ hi),
    integral_const_mul, integral_steinBump, mul_one,
    integral_finsetSum (f := fun j w => steinRadius U x * β j * (steinBump d w * w j)) _ hi]
  simp [integral_const_mul, integral_steinBump_mul_apply]

/-- **`2 A_1 - A_2` reproduces affine functions**: `∑ = 2 - 1 = 1` and `∑ λ = 2 - 2 = 0` give
`2 c_1(x) - c_2(x) = x`. -/
theorem steinRaw_affine (c : ℝ) (β : Vec d) (x : Vec d) :
    steinRaw U a r (fun y => c + dot β y) x = c + dot β x := by
  rw [steinRaw, steinAvg_affine, steinAvg_affine]
  have h : 2 * dot β (steinCenter U a r 1 x) - dot β (steinCenter U a r 2 x) = dot β x := by
    simp only [dot, steinCenter, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

end QSH
