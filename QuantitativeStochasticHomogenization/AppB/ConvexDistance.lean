import QuantitativeStochasticHomogenization.AppB.LipschitzProduct
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp

/-!
# The distance to a convex set

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.14 (the extension operator of Stein,
Chapter VI.5, cited by the book), on a bounded convex domain `U`. Stein's radial operator is built
from the distance `δ = dist(·, U)`; for a convex `U` this distance is `C^{1,1}` outside `Ū`, which
replaces Stein's regularized distance.

Filled gap (proof of the cited Grisvard 3.1.2.1 / Stein VI.5 construction, RULING-B18-B14 §2).

* The nearest point `metricProjection K u` of `closure K` in a real inner product space, for a
  convex `K`: it realizes `infDist u K`, it is characterized by `⟪u - P u, w - P u⟫ ≤ 0` on
  `closure K`, it is firmly nonexpansive, so `P` and `I - P` are `1`-Lipschitz.
* `infDist (·) K` is differentiable at every `u` with `0 < infDist u K`, with derivative
  `⟪(u - P u) / infDist u K, ·⟫` (`hasFDerivAt_infDist_of_convex`): the square `infDist² ` has
  derivative `2 ⟪u - P u, ·⟫` with a remainder at most `3 ‖h‖²`.
* On `ℝ^d` with the Euclidean norm: `euclideanInfDist U`, `convexProjection U`, and the unit
  normal `convexNormal U = (x - P x) / δ(x)`, which is the gradient of `δ` outside `Ū`
  (`gradient_euclideanInfDist`), with `|∇δ(x) - ∇δ(y)| ≤ (2/δ(x)) |x - y|`
  (`euclideanNorm_convexNormal_sub_le`). Hence `δ ∈ C¹` outside `Ū` with a locally Lipschitz
  gradient (`contDiffOn_euclideanInfDist`).
* Weak derivatives outside `Ū`: `∇δ = convexNormal U` weakly (`hasWeakGradient_euclideanInfDist`),
  and each `∂_k δ` has the weak gradient `lineDerivGradient (∂_k δ)`
  (`hasWeakGradient_convexNormal`), bounded entrywise by `2 / δ`
  (`abs_lineDerivGradient_convexNormal_le`).
-/

open MeasureTheory Set Filter Metric WithLp
open scoped NNReal Topology RealInnerProductSpace

noncomputable section

namespace QSH

/-! ## The nearest point of a closed convex set in a real inner product space -/

section InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The nearest point of `closure K` to `u`: a point of `closure K` at distance `infDist u K` from
`u` when there is one (always, for a nonempty convex `K` in a complete space), and `u` itself
otherwise. -/
def metricProjection (K : Set F) (u : F) : F :=
  open scoped Classical in
  if h : ∃ v ∈ closure K, ‖u - v‖ = infDist u K then h.choose else u

omit [InnerProductSpace ℝ F] in
private theorem iInf_closure_norm_sub_eq_infDist (K : Set F) (u : F) :
    (⨅ w : closure K, ‖u - (w : F)‖) = infDist u K := by
  rw [← infDist_closure, infDist_eq_iInf]
  simp only [dist_eq_norm]

/-- A nearest point exists for a nonempty convex set in a complete space. -/
theorem exists_mem_closure_norm_sub_eq_infDist [CompleteSpace F] {K : Set F}
    (hK : Convex ℝ K) (hne : K.Nonempty) (u : F) :
    ∃ v ∈ closure K, ‖u - v‖ = infDist u K := by
  obtain ⟨v, hv, h⟩ := exists_norm_eq_iInf_of_complete_convex hne.closure
    isClosed_closure.isComplete hK.closure u
  exact ⟨v, hv, h.trans (iInf_closure_norm_sub_eq_infDist K u)⟩

variable [CompleteSpace F] {K : Set F}

theorem metricProjection_spec (hK : Convex ℝ K) (hne : K.Nonempty) (u : F) :
    metricProjection K u ∈ closure K ∧ ‖u - metricProjection K u‖ = infDist u K := by
  have h := exists_mem_closure_norm_sub_eq_infDist hK hne u
  rw [metricProjection, dite_eq_left h]
  exact h.choose_spec

theorem metricProjection_mem_closure (hK : Convex ℝ K) (hne : K.Nonempty) (u : F) :
    metricProjection K u ∈ closure K :=
  (metricProjection_spec hK hne u).1

theorem norm_sub_metricProjection (hK : Convex ℝ K) (hne : K.Nonempty) (u : F) :
    ‖u - metricProjection K u‖ = infDist u K :=
  (metricProjection_spec hK hne u).2

/-- **The variational inequality of the nearest point**: `⟪u - P u, w - P u⟫ ≤ 0` on `closure K`. -/
theorem inner_sub_metricProjection_le (hK : Convex ℝ K) (hne : K.Nonempty) (u : F) {w : F}
    (hw : w ∈ closure K) : ⟪u - metricProjection K u, w - metricProjection K u⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hK.closure (metricProjection_mem_closure hK hne u)).1
    ((norm_sub_metricProjection hK hne u).trans (iInf_closure_norm_sub_eq_infDist K u).symm) w hw

/-- **The nearest point is firmly nonexpansive**: `‖P u - P v‖² ≤ ⟪u - v, P u - P v⟫`. -/
theorem norm_metricProjection_sub_sq_le (hK : Convex ℝ K) (hne : K.Nonempty) (u v : F) :
    ‖metricProjection K u - metricProjection K v‖ ^ 2 ≤
      ⟪u - v, metricProjection K u - metricProjection K v⟫ := by
  set p := metricProjection K u
  set q := metricProjection K v
  have h1 := inner_sub_metricProjection_le hK hne u (metricProjection_mem_closure hK hne v)
  have h2 := inner_sub_metricProjection_le hK hne v (metricProjection_mem_closure hK hne u)
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right] at h1 h2 ⊢
  have e1 : ⟪q, p⟫ = ⟪p, q⟫ := real_inner_comm p q
  linarith

/-- **The nearest point is `1`-Lipschitz.** -/
theorem norm_metricProjection_sub_le (hK : Convex ℝ K) (hne : K.Nonempty) (u v : F) :
    ‖metricProjection K u - metricProjection K v‖ ≤ ‖u - v‖ := by
  have h := (norm_metricProjection_sub_sq_le hK hne u v).trans (real_inner_le_norm _ _)
  nlinarith [norm_nonneg (metricProjection K u - metricProjection K v), norm_nonneg (u - v)]

/-- **`I - P` is `1`-Lipschitz.** -/
theorem norm_sub_metricProjection_sub_le (hK : Convex ℝ K) (hne : K.Nonempty) (u v : F) :
    ‖(u - metricProjection K u) - (v - metricProjection K v)‖ ≤ ‖u - v‖ := by
  have h := norm_metricProjection_sub_sq_le hK hne u v
  have e : (u - metricProjection K u) - (v - metricProjection K v) =
      (u - v) - (metricProjection K u - metricProjection K v) := by abel
  have hsq : ‖(u - metricProjection K u) - (v - metricProjection K v)‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [e, norm_sub_sq_real]
    linarith [sq_nonneg ‖metricProjection K u - metricProjection K v‖]
  nlinarith [norm_nonneg ((u - metricProjection K u) - (v - metricProjection K v)),
    norm_nonneg (u - v)]

/-- The second-order expansion of `infDist² `: its remainder at `u` in the direction `h` is at
most `3 ‖h‖²`. -/
theorem abs_infDist_sq_sub_le (hK : Convex ℝ K) (hne : K.Nonempty) (u h : F) :
    |infDist (u + h) K ^ 2 - infDist u K ^ 2 - 2 * ⟪u - metricProjection K u, h⟫| ≤
      3 * ‖h‖ ^ 2 := by
  set p := metricProjection K u
  set q := metricProjection K (u + h)
  have hp := metricProjection_spec hK hne u
  have hq := metricProjection_spec hK hne (u + h)
  -- the upper bound: `p` is a point of `closure K`
  have hup : infDist (u + h) K ≤ ‖u + h - p‖ := by
    rw [← infDist_closure, ← dist_eq_norm]
    exact infDist_le_dist_of_mem hp.1
  -- the lower bound: `q` is a point of `closure K`
  have hlow : infDist u K ≤ ‖u - q‖ := by
    rw [← infDist_closure, ← dist_eq_norm]
    exact infDist_le_dist_of_mem hq.1
  have h0u : 0 ≤ infDist u K := infDist_nonneg
  have h0uh : 0 ≤ infDist (u + h) K := infDist_nonneg
  have hup2 : infDist (u + h) K ^ 2 ≤ ‖u + h - p‖ ^ 2 := pow_le_pow_left₀ h0uh hup 2
  have hlow2 : infDist u K ^ 2 ≤ ‖u - q‖ ^ 2 := pow_le_pow_left₀ h0u hlow 2
  have eup : u + h - p = (u - p) + h := by abel
  have elow : u - q = (u + h - q) - h := by abel
  rw [eup, norm_add_sq_real, hp.2] at hup2
  rw [elow, norm_sub_sq_real, hq.2] at hlow2
  -- `I - P` is `1`-Lipschitz
  have hlip := norm_sub_metricProjection_sub_le hK hne (u + h) u
  have hcs : ⟪(u + h - q) - (u - p), h⟫ ≥ -‖h‖ ^ 2 := by
    have := neg_le_of_abs_le (abs_real_inner_le_norm ((u + h - q) - (u - p)) h)
    have e : u + h - u = h := by abel
    rw [e] at hlip
    nlinarith [norm_nonneg h, norm_nonneg ((u + h - q) - (u - p))]
  rw [inner_sub_left] at hcs
  rw [abs_le]
  constructor <;> linarith [sq_nonneg ‖h‖]

/-- **The derivative of `infDist² `** is `2 ⟪u - P u, ·⟫`. -/
theorem hasFDerivAt_infDist_sq (hK : Convex ℝ K) (hne : K.Nonempty) (u : F) :
    HasFDerivAt (fun y => infDist y K ^ 2) ((2 : ℝ) • innerSL ℝ (u - metricProjection K u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : F => ‖h‖ ^ 2) ?_
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine Asymptotics.IsBigO.of_bound 3 (Eventually.of_forall fun h => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖)]
  simpa only [_root_.smul_apply, innerSL_apply_apply, smul_eq_mul] using
    abs_infDist_sq_sub_le hK hne u h

/-- **The derivative of the distance to a convex set** outside its closure:
`∇ infDist(u) = (u - P u) / infDist u K`. -/
theorem hasFDerivAt_infDist_of_convex (hK : Convex ℝ K) (hne : K.Nonempty) {u : F}
    (hu : 0 < infDist u K) :
    HasFDerivAt (fun y => infDist y K)
      ((infDist u K)⁻¹ • innerSL ℝ (u - metricProjection K u)) u := by
  have h := (hasFDerivAt_infDist_sq hK hne u).sqrt (pow_pos hu 2).ne'
  simp only [Real.sqrt_sq, infDist_nonneg] at h
  have hne0 : infDist u K ≠ 0 := hu.ne'
  convert h using 1
  rw [smul_smul]
  congr 1
  field_simp

omit [CompleteSpace F] in
/-- The unit vector `a / ‖a‖` moves by at most `2 ‖a - b‖ / ‖a‖`. -/
theorem norm_inv_norm_smul_sub_le {a b : F} (ha : 0 < ‖a‖) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖a‖ := by
  rcases eq_or_ne b 0 with rfl | hb
  · have h1 : ‖‖a‖⁻¹ • a‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ha.ne']
    simp only [norm_zero, inv_zero, smul_zero, sub_zero, h1]
    rw [le_div_iff₀ ha]
    linarith
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  have e : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by
    rw [smul_sub, sub_smul]
    abel
  have h2 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ ≤ ‖a - b‖ / ‖a‖ := by
    rw [norm_smul, inv_sub_inv ha.ne' hb'.ne', Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos ha hb'), div_mul_eq_mul_div, mul_div_mul_right _ _ hb'.ne']
    gcongr
    rw [norm_sub_rev a b]
    exact abs_norm_sub_norm_le b a
  have h1 : ‖‖a‖⁻¹ • (a - b)‖ = ‖a - b‖ / ‖a‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  rw [e]
  calc _ ≤ ‖‖a‖⁻¹ • (a - b)‖ + ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ := norm_add_le _ _
    _ ≤ ‖a - b‖ / ‖a‖ + ‖a - b‖ / ‖a‖ := by rw [h1]; linarith [h2]
    _ = 2 * ‖a - b‖ / ‖a‖ := by ring

end InnerProductSpace

/-! ## The Euclidean distance to a convex set in `ℝ^d` -/

variable {d : ℕ}

/-- The Euclidean distance `δ(x) = dist(x, U)`. -/
def euclideanInfDist (U : Set (Vec d)) (x : Vec d) : ℝ :=
  infDist (toLp 2 x : EuclideanSpace ℝ (Fin d)) (toLp 2 '' U)

/-- The nearest point `P x` of `Ū` to `x` for the Euclidean distance. -/
def convexProjection (U : Set (Vec d)) (x : Vec d) : Vec d :=
  ofLp (metricProjection (toLp 2 '' U : Set (EuclideanSpace ℝ (Fin d))) (toLp 2 x))

/-- The unit outer normal field `(x - P x) / δ(x)`, the gradient of `δ` outside `Ū`. -/
def convexNormal (U : Set (Vec d)) (x : Vec d) : Vec d :=
  (euclideanInfDist U x)⁻¹ • (x - convexProjection U x)

private theorem euclideanNorm_eq (x : Vec d) :
    euclideanNorm x = ‖(toLp 2 x : EuclideanSpace ℝ (Fin d))‖ :=
  euclideanNorm_eq_norm_toLp x

private theorem dot_eq_inner (x y : Vec d) :
    dot x y = ⟪(toLp 2 x : EuclideanSpace ℝ (Fin d)), toLp 2 y⟫ := by
  simp [dot, PiLp.inner_apply, mul_comm]

private theorem abs_apply_le_euclideanNorm_cd (v : Vec d) (i : Fin d) :
    |v i| ≤ euclideanNorm v := by
  rw [euclideanNorm_eq]
  have h := PiLp.norm_apply_le (toLp 2 v : EuclideanSpace ℝ (Fin d)) i
  simpa using h

private theorem euclideanNorm_le_sqrt_mul_norm_cd (v : Vec d) :
    euclideanNorm v ≤ Real.sqrt d * ‖v‖ := by
  have hsq : euclideanSq v ≤ d * ‖v‖ ^ 2 := by
    unfold euclideanSq dot
    calc ∑ l, v l * v l ≤ ∑ _l : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun l _ => by
          have h := norm_le_pi_norm v l
          rw [Real.norm_eq_abs] at h
          nlinarith [abs_nonneg (v l), sq_abs (v l)]
      _ = d * ‖v‖ ^ 2 := by simp
  calc euclideanNorm v ≤ Real.sqrt (d * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt d * ‖v‖ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg v)]

private theorem convex_image_toLp {U : Set (Vec d)} (hU : Convex ℝ U) :
    Convex ℝ (toLp 2 '' U : Set (EuclideanSpace ℝ (Fin d))) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  exact ⟨a • x + b • y, hU hx hy ha hb hab, by simp [WithLp.toLp_add, WithLp.toLp_smul]⟩

private theorem toLp_convexProjection (U : Set (Vec d)) (x : Vec d) :
    (toLp 2 (convexProjection U x) : EuclideanSpace ℝ (Fin d)) =
      metricProjection (toLp 2 '' U : Set (EuclideanSpace ℝ (Fin d))) (toLp 2 x) :=
  toLp_ofLp 2 _

private theorem toLp_sub_convexProjection (U : Set (Vec d)) (x : Vec d) :
    (toLp 2 (x - convexProjection U x) : EuclideanSpace ℝ (Fin d)) =
      toLp 2 x - metricProjection (toLp 2 '' U : Set (EuclideanSpace ℝ (Fin d))) (toLp 2 x) := by
  rw [WithLp.toLp_sub, toLp_convexProjection]

theorem euclideanInfDist_nonneg (U : Set (Vec d)) (x : Vec d) : 0 ≤ euclideanInfDist U x :=
  infDist_nonneg

/-- `δ` is `1`-Lipschitz for the Euclidean norm. -/
theorem abs_euclideanInfDist_sub_le (U : Set (Vec d)) (x y : Vec d) :
    |euclideanInfDist U x - euclideanInfDist U y| ≤ euclideanNorm (x - y) := by
  rw [euclideanNorm_eq, WithLp.toLp_sub, ← dist_eq_norm, ← Real.dist_eq]
  have h := (lipschitz_infDist_pt (toLp 2 '' U : Set (EuclideanSpace ℝ (Fin d)))).dist_le_mul
    (toLp 2 x) (toLp 2 y)
  rw [NNReal.coe_one, one_mul] at h
  exact h

theorem continuous_euclideanInfDist (U : Set (Vec d)) : Continuous (euclideanInfDist U) :=
  (continuous_infDist_pt _).comp (PiLp.continuous_toLp 2 _)

/-- `δ` is `√d`-Lipschitz for the norm of `Vec d`. -/
theorem lipschitzWith_euclideanInfDist (U : Set (Vec d)) :
    LipschitzWith ⟨Real.sqrt d, Real.sqrt_nonneg _⟩ (euclideanInfDist U) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, dist_eq_norm]
    change _ ≤ Real.sqrt d * _
    exact (abs_euclideanInfDist_sub_le U x y).trans (euclideanNorm_le_sqrt_mul_norm_cd _)

private theorem toLp_mem_closure {U : Set (Vec d)} {y : Vec d} (hy : y ∈ closure U) :
    (toLp 2 y : EuclideanSpace ℝ (Fin d)) ∈ closure (toLp 2 '' U) :=
  image_closure_subset_closure_image (PiLp.continuous_toLp 2 _) ⟨y, hy, rfl⟩

private theorem ofLp_mem_closure {U : Set (Vec d)} {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ closure (toLp 2 '' U)) : ofLp p ∈ closure U := by
  have h := image_closure_subset_closure_image (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))
    ⟨p, hp, rfl⟩
  simpa [image_image] using h

theorem euclideanInfDist_le {U : Set (Vec d)} (x : Vec d) {y : Vec d} (hy : y ∈ closure U) :
    euclideanInfDist U x ≤ euclideanNorm (x - y) := by
  rw [euclideanNorm_eq, WithLp.toLp_sub, ← dist_eq_norm, euclideanInfDist, ← infDist_closure]
  exact infDist_le_dist_of_mem (toLp_mem_closure hy)

/-- `δ > 0` exactly outside `Ū`. -/
theorem euclideanInfDist_pos_iff {U : Set (Vec d)} (hne : U.Nonempty) {x : Vec d} :
    0 < euclideanInfDist U x ↔ x ∉ closure U := by
  rw [(euclideanInfDist_nonneg U x).lt_iff_ne', Ne, euclideanInfDist,
    ← mem_closure_iff_infDist_zero (hne.image _)]
  exact ⟨fun h hx => h (toLp_mem_closure hx), fun h hx => h (ofLp_mem_closure hx)⟩

theorem isOpen_compl_closure (U : Set (Vec d)) : IsOpen (closure U)ᶜ :=
  isClosed_closure.isOpen_compl

variable {U : Set (Vec d)}

/-- **The nearest point lies in `Ū`.** -/
theorem convexProjection_mem_closure (hU : Convex ℝ U) (hne : U.Nonempty) (x : Vec d) :
    convexProjection U x ∈ closure U :=
  ofLp_mem_closure
    (metricProjection_mem_closure (convex_image_toLp hU) (hne.image (toLp 2)) (toLp 2 x))

/-- **The nearest point realizes the distance**: `|x - P x| = δ(x)`. -/
theorem euclideanNorm_sub_convexProjection (hU : Convex ℝ U) (hne : U.Nonempty) (x : Vec d) :
    euclideanNorm (x - convexProjection U x) = euclideanInfDist U x := by
  rw [euclideanNorm_eq, toLp_sub_convexProjection]
  exact norm_sub_metricProjection (convex_image_toLp hU) (hne.image (toLp 2)) (toLp 2 x)

/-- **The variational inequality**: `(x - P x) · (y - P x) ≤ 0` for `y ∈ Ū`. -/
theorem dot_sub_convexProjection_le (hU : Convex ℝ U) (hne : U.Nonempty) (x : Vec d)
    {y : Vec d} (hy : y ∈ closure U) :
    dot (x - convexProjection U x) (y - convexProjection U x) ≤ 0 := by
  rw [dot_eq_inner, toLp_sub_convexProjection, WithLp.toLp_sub, toLp_convexProjection]
  exact inner_sub_metricProjection_le (convex_image_toLp hU) (hne.image (toLp 2)) _
    (toLp_mem_closure hy)

/-- **The nearest point is `1`-Lipschitz**: `|P x - P y| ≤ |x - y|`. -/
theorem euclideanNorm_convexProjection_sub_le (hU : Convex ℝ U) (hne : U.Nonempty)
    (x y : Vec d) :
    euclideanNorm (convexProjection U x - convexProjection U y) ≤ euclideanNorm (x - y) := by
  rw [euclideanNorm_eq, euclideanNorm_eq, WithLp.toLp_sub, WithLp.toLp_sub,
    toLp_convexProjection, toLp_convexProjection]
  exact norm_metricProjection_sub_le (convex_image_toLp hU) (hne.image (toLp 2)) _ _

/-- **`I - P` is `1`-Lipschitz**: `|(x - P x) - (y - P y)| ≤ |x - y|`. -/
theorem euclideanNorm_sub_convexProjection_sub_le (hU : Convex ℝ U) (hne : U.Nonempty)
    (x y : Vec d) :
    euclideanNorm ((x - convexProjection U x) - (y - convexProjection U y)) ≤
      euclideanNorm (x - y) := by
  rw [euclideanNorm_eq, euclideanNorm_eq, WithLp.toLp_sub, toLp_sub_convexProjection,
    toLp_sub_convexProjection, WithLp.toLp_sub]
  exact norm_sub_metricProjection_sub_le (convex_image_toLp hU) (hne.image (toLp 2)) _ _

/-- The normal field in `EuclideanSpace`: `n(x) = v / ‖v‖` with `v = x - P x`. -/
private theorem toLp_convexNormal (hU : Convex ℝ U) (hne : U.Nonempty) (x : Vec d) :
    (toLp 2 (convexNormal U x) : EuclideanSpace ℝ (Fin d)) =
      ‖(toLp 2 (x - convexProjection U x) : EuclideanSpace ℝ (Fin d))‖⁻¹ •
        toLp 2 (x - convexProjection U x) := by
  rw [convexNormal, WithLp.toLp_smul, ← euclideanNorm_eq, euclideanNorm_sub_convexProjection hU hne]

/-- **The normal field has unit length outside `Ū`.** -/
theorem euclideanNorm_convexNormal (hU : Convex ℝ U) (hne : U.Nonempty) {x : Vec d}
    (hx : x ∉ closure U) : euclideanNorm (convexNormal U x) = 1 := by
  have hpos := (euclideanInfDist_pos_iff hne).2 hx
  rw [convexNormal, euclideanNorm_smul_abs, euclideanNorm_sub_convexProjection hU hne,
    abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

/-- **`∇δ` is Lipschitz at scale `δ`**: `|n(x) - n(y)| ≤ (2 / δ(x)) |x - y|` for `x ∉ Ū` and every
`y`. -/
theorem euclideanNorm_convexNormal_sub_le (hU : Convex ℝ U) (hne : U.Nonempty) {x : Vec d}
    (hx : x ∉ closure U) (y : Vec d) :
    euclideanNorm (convexNormal U x - convexNormal U y) ≤
      2 / euclideanInfDist U x * euclideanNorm (x - y) := by
  have hpos := (euclideanInfDist_pos_iff hne).2 hx
  have ha : 0 < ‖(toLp 2 (x - convexProjection U x) : EuclideanSpace ℝ (Fin d))‖ := by
    rwa [← euclideanNorm_eq, euclideanNorm_sub_convexProjection hU hne]
  rw [euclideanNorm_eq, WithLp.toLp_sub, toLp_convexNormal hU hne, toLp_convexNormal hU hne]
  refine (norm_inv_norm_smul_sub_le ha).trans ?_
  rw [← WithLp.toLp_sub, ← euclideanNorm_eq, ← euclideanNorm_eq,
    euclideanNorm_sub_convexProjection hU hne, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hpos.le
  linarith [euclideanNorm_sub_convexProjection_sub_le hU hne x y]

/-- The same bound on the set `{δ > t}`, with the constant `2 / t`. -/
theorem euclideanNorm_convexNormal_sub_le_of_lt (hU : Convex ℝ U) (hne : U.Nonempty)
    {t : ℝ} (ht : 0 < t) {x : Vec d} (hx : t < euclideanInfDist U x) (y : Vec d) :
    euclideanNorm (convexNormal U x - convexNormal U y) ≤ 2 / t * euclideanNorm (x - y) := by
  have hxU : x ∉ closure U := (euclideanInfDist_pos_iff hne).1 (ht.trans hx)
  exact (euclideanNorm_convexNormal_sub_le hU hne hxU y).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_two ht hx.le)
      (Real.sqrt_nonneg _))

private theorem euclideanNorm_sub_comm_cd (x y : Vec d) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := by
  rw [euclideanNorm_eq, euclideanNorm_eq, WithLp.toLp_sub, WithLp.toLp_sub, norm_sub_rev]

private theorem norm_le_euclideanNorm_cd (v : Vec d) : ‖v‖ ≤ euclideanNorm v :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    (Real.norm_eq_abs (v i)).le.trans (abs_apply_le_euclideanNorm_cd v i)

private theorem euclideanNorm_single (j : Fin d) :
    euclideanNorm (Pi.single j (1 : ℝ) : Vec d) = 1 := by
  simp [euclideanNorm, euclideanSq, dot, Pi.single_apply]

/-- **The normal field is continuous outside `Ū`.** -/
theorem continuousOn_convexNormal (hU : Convex ℝ U) (hne : U.Nonempty) :
    ContinuousOn (convexNormal U) (closure U)ᶜ := by
  intro x hx
  refine ContinuousAt.continuousWithinAt (continuousAt_of_locally_lipschitz one_pos
    (2 / euclideanInfDist U x * Real.sqrt d) fun y _ => ?_)
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖convexNormal U y - convexNormal U x‖
      ≤ euclideanNorm (convexNormal U y - convexNormal U x) := norm_le_euclideanNorm_cd _
    _ = euclideanNorm (convexNormal U x - convexNormal U y) := euclideanNorm_sub_comm_cd _ _
    _ ≤ 2 / euclideanInfDist U x * euclideanNorm (x - y) :=
      euclideanNorm_convexNormal_sub_le hU hne hx y
    _ ≤ 2 / euclideanInfDist U x * (Real.sqrt d * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (euclideanNorm_le_sqrt_mul_norm_cd _)
        (div_nonneg zero_le_two (euclideanInfDist_nonneg U x))
    _ = 2 / euclideanInfDist U x * Real.sqrt d * ‖y - x‖ := by rw [norm_sub_rev]; ring

/-! ## The derivative of `δ` outside `Ū` -/

private theorem hasFDerivAt_euclideanInfDist (hU : Convex ℝ U) (hne : U.Nonempty) {x : Vec d}
    (hx : x ∉ closure U) :
    HasFDerivAt (euclideanInfDist U)
      (((euclideanInfDist U x)⁻¹ • innerSL ℝ (toLp 2 (x - convexProjection U x) :
          EuclideanSpace ℝ (Fin d))).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap) x := by
  have hpos := (euclideanInfDist_pos_iff hne).2 hx
  have h := hasFDerivAt_infDist_of_convex (convex_image_toLp hU) (hne.image (toLp 2)) hpos
  rw [toLp_sub_convexProjection]
  exact h.comp x (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.hasFDerivAt

/-- **`δ` is differentiable outside `Ū`.** -/
theorem differentiableAt_euclideanInfDist (hU : Convex ℝ U) (hne : U.Nonempty) {x : Vec d}
    (hx : x ∉ closure U) : DifferentiableAt ℝ (euclideanInfDist U) x :=
  (hasFDerivAt_euclideanInfDist hU hne hx).differentiableAt

/-- **The derivative of `δ` outside `Ū`**: `Dδ(x) h = n(x) · h`. -/
theorem fderiv_euclideanInfDist_apply (hU : Convex ℝ U) (hne : U.Nonempty) {x : Vec d}
    (hx : x ∉ closure U) (h : Vec d) :
    fderiv ℝ (euclideanInfDist U) x h = dot (convexNormal U x) h := by
  rw [(hasFDerivAt_euclideanInfDist hU hne hx).fderiv, dot_eq_inner, convexNormal,
    WithLp.toLp_smul, real_inner_smul_left]
  rfl

private theorem dot_single (v : Vec d) (k : Fin d) : dot v (Pi.single k 1) = v k := by
  simp [dot, Pi.single_apply]

/-- **The gradient of `δ` outside `Ū` is the normal field.** -/
theorem gradient_euclideanInfDist (hU : Convex ℝ U) (hne : U.Nonempty) {x : Vec d}
    (hx : x ∉ closure U) : gradient (euclideanInfDist U) x = convexNormal U x := by
  funext k
  show fderiv ℝ (euclideanInfDist U) x (unitVector k) = convexNormal U x k
  rw [fderiv_euclideanInfDist_apply hU hne hx]
  exact dot_single _ k

/-- **`δ` is `C¹` outside `Ū`** (with the locally Lipschitz gradient of
`euclideanNorm_convexNormal_sub_le`). -/
theorem contDiffOn_euclideanInfDist (hU : Convex ℝ U) (hne : U.Nonempty) :
    ContDiffOn ℝ 1 (euclideanInfDist U) (closure U)ᶜ := by
  have hV := isOpen_compl_closure U
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_fderiv_apply hV.uniqueDiffOn]
  refine ⟨fun x hx => (differentiableAt_euclideanInfDist hU hne hx).differentiableWithinAt,
    fun h => by simp at h, fun y => ?_⟩
  rw [contDiffOn_zero]
  have hc : ContinuousOn (fun x => dot (convexNormal U x) y) (closure U)ᶜ := by
    show ContinuousOn (fun x => ∑ i, convexNormal U x i * y i) _
    exact continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn (continuousOn_convexNormal hU hne)).mul
        continuousOn_const
  refine hc.congr fun x hx => ?_
  rw [fderivWithin_of_isOpen hV hx, fderiv_euclideanInfDist_apply hU hne hx]

/-! ## Weak derivatives of `δ` outside `Ū` -/

/-- **`∇δ = n` weakly outside `Ū`.** -/
theorem hasWeakGradient_euclideanInfDist (hU : Convex ℝ U) (hne : U.Nonempty) :
    HasWeakGradient (closure U)ᶜ (euclideanInfDist U) (convexNormal U) := by
  refine (LipschitzWith.hasWeakGradient_lineDerivGradient (lipschitzWith_euclideanInfDist U)
    _).congr_ae
    (ae_of_all _ fun _ => rfl) ?_
  filter_upwards [ae_restrict_mem (isOpen_compl_closure U).measurableSet] with x hx
  funext k
  show lineDeriv ℝ (euclideanInfDist U) x (Pi.single k 1) = convexNormal U x k
  rw [(differentiableAt_euclideanInfDist hU hne hx).lineDeriv_eq_fderiv,
    fderiv_euclideanInfDist_apply hU hne hx]
  exact dot_single _ k

private theorem isOpen_lt_euclideanInfDist (U : Set (Vec d)) (t : ℝ) :
    IsOpen {y | t < euclideanInfDist U y} :=
  isOpen_lt continuous_const (continuous_euclideanInfDist U)

/-- A weak gradient on every `{δ > t}`, `t > 0`, is a weak gradient outside `Ū`. -/
private theorem hasWeakGradient_compl_closure_of_forall_pos (hne : U.Nonempty)
    {f : Vec d → ℝ} {g : Vec d → Vec d}
    (h : ∀ t : ℝ, 0 < t → HasWeakGradient {y | t < euclideanInfDist U y} f g) :
    HasWeakGradient (closure U)ᶜ f g := by
  intro k
  have hloc : ∀ φ : Vec d → ℝ,
      (∀ t : ℝ, 0 < t → LocallyIntegrableOn φ {y | t < euclideanInfDist U y} volume) →
        LocallyIntegrableOn φ (closure U)ᶜ volume := by
    intro φ hφ x hx
    have hpos := (euclideanInfDist_pos_iff hne).2 hx
    have hxW : x ∈ {y | euclideanInfDist U x / 2 < euclideanInfDist U y} := by
      show euclideanInfDist U x / 2 < euclideanInfDist U x
      linarith
    have hi := hφ _ (half_pos hpos) x hxW
    rw [nhdsWithin_eq_nhds.2 ((isOpen_lt_euclideanInfDist U _).mem_nhds hxW)] at hi
    exact hi.filter_mono nhdsWithin_le_nhds
  refine ⟨hloc f fun t ht => (h t ht k).1, hloc _ fun t ht => (h t ht k).2.1, fun φ hφ => ?_⟩
  obtain ⟨t, ht, hsub⟩ : ∃ t : ℝ, 0 < t ∧ tsupport φ ⊆ {y | t < euclideanInfDist U y} := by
    rcases (tsupport φ).eq_empty_or_nonempty with he | hne'
    · exact ⟨1, one_pos, by rw [he]; exact empty_subset _⟩
    obtain ⟨x₀, hx₀, hmin⟩ :=
      hφ.2.1.isCompact.exists_isMinOn hne' (continuous_euclideanInfDist U).continuousOn
    have hpos := (euclideanInfDist_pos_iff hne).2 (hφ.2.2 hx₀)
    refine ⟨euclideanInfDist U x₀ / 2, half_pos hpos, fun y hy => ?_⟩
    have hy' := isMinOn_iff.1 hmin y hy
    show euclideanInfDist U x₀ / 2 < euclideanInfDist U y
    linarith
  have hid := (h t ht k).2.2 φ ⟨hφ.1, hφ.2.1, hsub⟩
  have h0 : ∀ (V : Set (Vec d)) (G : Vec d → ℝ), tsupport φ ⊆ V →
      (∀ x ∉ tsupport φ, G x = 0) → ∫ x in V, G x = ∫ x, G x :=
    fun V G hV hG => setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      hG x fun hx' => hx (hV hx')
  have hG1 : ∀ x ∉ tsupport φ, f x * coordinateDerivative k φ x = 0 := fun x hx => by
    rw [coordinateDerivative_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hG2 : ∀ x ∉ tsupport φ, g x k * φ x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  calc ∫ x in (closure U)ᶜ, f x * coordinateDerivative k φ x
      = ∫ x, f x * coordinateDerivative k φ x := h0 _ _ hφ.2.2 hG1
    _ = ∫ x in {y | t < euclideanInfDist U y}, f x * coordinateDerivative k φ x :=
      (h0 _ _ hsub hG1).symm
    _ = -∫ x in {y | t < euclideanInfDist U y}, g x k * φ x := hid
    _ = -∫ x, g x k * φ x := by rw [h0 _ _ hsub hG2]
    _ = -∫ x in (closure U)ᶜ, g x k * φ x := by rw [h0 _ _ hφ.2.2 hG2]

/-- On `{δ > t}` each component of `n` is Lipschitz, with constant `2 √d / t` for the norm of
`Vec d`. -/
private theorem lipschitzOnWith_convexNormal (hU : Convex ℝ U) (hne : U.Nonempty) {t : ℝ}
    (ht : 0 < t) (k : Fin d) :
    LipschitzOnWith ⟨2 / t * Real.sqrt d, mul_nonneg (div_nonneg zero_le_two ht.le)
      (Real.sqrt_nonneg _)⟩ (fun y => convexNormal U y k) {y | t < euclideanInfDist U y} :=
  LipschitzOnWith.of_dist_le_mul fun x hx y _ => by
    rw [Real.dist_eq, dist_eq_norm]
    change _ ≤ 2 / t * Real.sqrt d * _
    calc |convexNormal U x k - convexNormal U y k|
        ≤ euclideanNorm (convexNormal U x - convexNormal U y) :=
          abs_apply_le_euclideanNorm_cd (convexNormal U x - convexNormal U y) k
      _ ≤ 2 / t * euclideanNorm (x - y) :=
          euclideanNorm_convexNormal_sub_le_of_lt hU hne ht hx y
      _ ≤ 2 / t * (Real.sqrt d * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (euclideanNorm_le_sqrt_mul_norm_cd _)
            (div_nonneg zero_le_two ht.le)
      _ = 2 / t * Real.sqrt d * ‖x - y‖ := by ring

private theorem hasWeakGradient_convexNormal_of_pos (hU : Convex ℝ U) (hne : U.Nonempty)
    {t : ℝ} (ht : 0 < t) (k : Fin d) :
    HasWeakGradient {y | t < euclideanInfDist U y} (fun y => convexNormal U y k)
      (lineDerivGradient fun y => convexNormal U y k) := by
  have hW := isOpen_lt_euclideanInfDist U t
  obtain ⟨c, hc, hcn⟩ := (lipschitzOnWith_convexNormal hU hne ht k).extend_real
  refine (LipschitzWith.hasWeakGradient_lineDerivGradient hc _).congr_ae ?_ ?_
  · filter_upwards [ae_restrict_mem hW.measurableSet] with x hx using (hcn hx).symm
  · filter_upwards [ae_restrict_mem hW.measurableSet] with x hx
    funext j
    have heq : c =ᶠ[𝓝 x] fun y => convexNormal U y k :=
      Filter.eventuallyEq_of_mem (hW.mem_nhds hx) fun y hy => (hcn hy).symm
    exact heq.lineDeriv_eq

/-- **The weak second derivatives of `δ` outside `Ū`**: `∂_k δ = n_k` has the weak gradient
`lineDerivGradient n_k` (its line derivatives, which exist almost everywhere by Rademacher). -/
theorem hasWeakGradient_convexNormal (hU : Convex ℝ U) (hne : U.Nonempty) (k : Fin d) :
    HasWeakGradient (closure U)ᶜ (fun y => convexNormal U y k)
      (lineDerivGradient fun y => convexNormal U y k) :=
  hasWeakGradient_compl_closure_of_forall_pos hne fun _ ht =>
    hasWeakGradient_convexNormal_of_pos hU hne ht k

/-- **The bound `|∇²δ| ≤ 2 / δ`** on the weak second derivatives, entrywise, outside `Ū`. -/
theorem abs_lineDerivGradient_convexNormal_le (hU : Convex ℝ U) (hne : U.Nonempty) {x : Vec d}
    (hx : x ∉ closure U) (k j : Fin d) :
    |lineDerivGradient (fun y => convexNormal U y k) x j| ≤ 2 / euclideanInfDist U x := by
  have hpos := (euclideanInfDist_pos_iff hne).2 hx
  have hbound : ∀ t : ℝ, 0 < t → t < euclideanInfDist U x →
      |lineDerivGradient (fun y => convexNormal U y k) x j| ≤ 2 / t := by
    intro t ht htx
    have hW := isOpen_lt_euclideanInfDist U t
    set γ : ℝ → Vec d := fun s => x + s • (Pi.single j 1 : Vec d) with hγ
    have hγc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hs : γ ⁻¹' {y | t < euclideanInfDist U y} ∈ 𝓝 (0 : ℝ) :=
      (hW.preimage hγc).mem_nhds (by simpa [γ] using htx)
    have hγsub : ∀ s s' : ℝ, euclideanNorm (γ s - γ s') = |s - s'| := fun s s' => by
      simp only [hγ]
      rw [add_sub_add_left_eq_sub, ← sub_smul, euclideanNorm_smul_abs, euclideanNorm_single,
        mul_one]
    have hlip : LipschitzOnWith ⟨2 / t, (div_pos two_pos ht).le⟩
        (fun s => convexNormal U (γ s) k) (γ ⁻¹' {y | t < euclideanInfDist U y}) :=
      LipschitzOnWith.of_dist_le_mul fun s hs s' _ => by
        rw [Real.dist_eq, Real.dist_eq]
        change _ ≤ 2 / t * _
        calc |convexNormal U (γ s) k - convexNormal U (γ s') k|
            ≤ euclideanNorm (convexNormal U (γ s) - convexNormal U (γ s')) :=
              abs_apply_le_euclideanNorm_cd (convexNormal U (γ s) - convexNormal U (γ s')) k
          _ ≤ 2 / t * euclideanNorm (γ s - γ s') :=
              euclideanNorm_convexNormal_sub_le_of_lt hU hne ht hs _
          _ = 2 / t * |s - s'| := by rw [hγsub]
    have hd := norm_deriv_le_of_lipschitzOn hs hlip
    rw [Real.norm_eq_abs] at hd
    exact hd
  have hc : ContinuousAt (fun t : ℝ => 2 / t) (euclideanInfDist U x) :=
    continuousAt_const.div continuousAt_id hpos.ne'
  have hlim : Tendsto (fun t : ℝ => 2 / t) (𝓝[<] euclideanInfDist U x)
      (𝓝 (2 / euclideanInfDist U x)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hpos] with t ht' using hbound t ht'.1 ht'.2

end QSH
