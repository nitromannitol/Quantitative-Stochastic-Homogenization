import QuantitativeStochasticHomogenization.AppB.W2pBasic

/-!
# The higher-order reflection across a coordinate plane: the `H²` extension from a half-ball

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.14 (the extension theorem, cited from Stein,
Chapter VI), in the case `α = 2`, `p = 2`: the local step on a flat boundary. On a `C^{1,1}`
domain the boundary is flattened in charts and the following reflection is applied in each chart.

Fix a coordinate `i`, a center `z` on the plane `{x_i = 0}` and a radius `R`. Write
`B = ball z R`, `B⁺ = B ∩ {x_i > 0}`, `B⁻ = B ∩ {x_i < 0}` and `σ_t x` for the point `x` with its
`i`-th coordinate multiplied by `t` (`halfSpaceScaling i t`). For coefficients `a, b`, the
reflection of a function `f` on `B⁺` is (`higherOrderReflection i a b f`)

  `f(x)` for `x_i > 0`,  `a f(σ_{-1} x) + b f(σ_{-1/2} x)` for `x_i ≤ 0`.

Both `σ_{-1}` and `σ_{-1/2}` map `B⁻` into `B⁺`, since they only shrink or keep the `i`-th
coordinate. The extension of the book is `E u = higherOrderReflection i (-3) 4 u`
(`halfSpaceExtension`): `-3 + 4 = 1` makes the values continuous across the plane and
`3 - 2 = 1` makes the normal derivative continuous.

* `hasWeakGradient_higherOrderReflection` (first order): if `a + b = 1` and `u ∈ H¹(B⁺)`, the
  reflection has on `B` the weak gradient `higherOrderReflectionGradient i a b Du`, whose `j`-th
  component is the reflection of `∂_j u` with coefficients `(a, b)` for `j ≠ i` and `(-a, -b/2)`
  for `j = i` (the chain rule of the two terms). With `isW1p_higherOrderReflection` and
  `w1pNorm_higherOrderReflection_le`: `‖·‖_{W^{1,2}(B)} ≤ (1 + 2|a| + 2|b|) ‖·‖_{W^{1,2}(B⁺)}`.
* `isW2p_halfSpaceExtension`, `w2pNorm_halfSpaceExtension_le` (second order): if
  `u ∈ H²(B⁺)` then `E u ∈ H²(B)` and `‖E u‖_{W^{2,2}(B)} ≤ 15 ‖u‖_{W^{2,2}(B⁺)}`. The derivative
  `∂_k E u` is the reflection of `∂_k u` with coefficients `(-3, 4)` for `k ≠ i` and `(3, -2)`
  for `k = i`; both pairs sum to `1`, so the first-order statement applies to each of them.
* `halfSpaceExtension_linear`: `E (c u + v) = c E u + E v`.

The proof of the first-order statement follows the plane-avoiding argument. For a test function
`φ` on `B`, the changes of variables `x ↦ σ_{-1} x` and `x ↦ σ_{-1/2} x` on `B⁻`
(`setIntegral_lowerHalfBall_comp`, Jacobians `1` and `2`) turn both sides of the weak identity on
`B` into the weak identity on `B⁺` for the single function
`χ = φ + α φ ∘ σ_{-1} + β φ ∘ σ_{-2}`, which is smooth with compact support in `B`; for the normal
derivative `χ` vanishes on the plane because `a + b = 1`. The weak identity on `B⁺` extends to
such `χ` (`integral_upperHalfBall_mul_coordinateDerivative`): truncate by `η(x_i / δ)` with a
smooth step `η` vanishing on `(-∞, 1]` and equal to `1` on `[2, ∞)`, and let `δ → 0`; the error
term `∫ u χ ∂_i η(x_i / δ)` is dominated because `|χ(x)| ≤ L |x_i|` and tends to zero. No trace of
`u` on the plane is used.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The scalings `σ_t` of one coordinate -/

/-- The factor of the `k`-th coordinate in `σ_t`: `t` for `k = i`, `1` otherwise. -/
def reflectionWeight (i : Fin d) (t : ℝ) (k : Fin d) : ℝ := if k = i then t else 1

/-- **The scaling `σ_t`** of the `i`-th coordinate: `(σ_t x)_i = t x_i`, the other coordinates
unchanged. `σ_{-1}` is the reflection across the plane `{x_i = 0}`. -/
def halfSpaceScaling (i : Fin d) (t : ℝ) : Vec d →L[ℝ] Vec d :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.diagonal (reflectionWeight i t)))

variable {i : Fin d}

theorem halfSpaceScaling_apply (t : ℝ) (x : Vec d) (k : Fin d) :
    halfSpaceScaling i t x k = reflectionWeight i t k * x k := by
  simp [halfSpaceScaling, Matrix.mulVec_diagonal]

theorem halfSpaceScaling_apply_self (t : ℝ) (x : Vec d) : halfSpaceScaling i t x i = t * x i := by
  rw [halfSpaceScaling_apply, reflectionWeight, ite_eq_left rfl]

theorem reflectionWeight_one (k : Fin d) : reflectionWeight i 1 k = 1 := by
  unfold reflectionWeight
  split_ifs <;> rfl

theorem reflectionWeight_mul (s t : ℝ) (k : Fin d) :
    reflectionWeight i s k * reflectionWeight i t k = reflectionWeight i (s * t) k := by
  unfold reflectionWeight
  split_ifs <;> ring

theorem abs_reflectionWeight_le {t : ℝ} (ht : |t| ≤ 1) (k : Fin d) :
    |reflectionWeight i t k| ≤ 1 := by
  unfold reflectionWeight
  split_ifs <;> simp [ht]

theorem halfSpaceScaling_halfSpaceScaling (s t : ℝ) (x : Vec d) :
    halfSpaceScaling i s (halfSpaceScaling i t x) = halfSpaceScaling i (s * t) x := by
  funext k
  simp only [halfSpaceScaling_apply, ← mul_assoc, reflectionWeight_mul]

theorem halfSpaceScaling_cancel {s t : ℝ} (h : s * t = 1) (x : Vec d) :
    halfSpaceScaling i s (halfSpaceScaling i t x) = x := by
  funext k
  rw [halfSpaceScaling_halfSpaceScaling, h, halfSpaceScaling_apply, reflectionWeight_one, one_mul]

/-- `σ_t` fixes the points of the plane `{x_i = 0}`. -/
theorem halfSpaceScaling_of_apply_eq_zero (t : ℝ) {x : Vec d} (hx : x i = 0) :
    halfSpaceScaling i t x = x := by
  funext k
  rw [halfSpaceScaling_apply]
  by_cases hk : k = i
  · rw [hk, hx, mul_zero]
  · rw [reflectionWeight, ite_eq_right hk, one_mul]

theorem halfSpaceScaling_unitVector (t : ℝ) (j : Fin d) :
    halfSpaceScaling i t (unitVector j) = reflectionWeight i t j • unitVector j := by
  funext k
  rw [halfSpaceScaling_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hk : k = j
  · rw [hk]
  · simp [unitVector, hk]

theorem det_halfSpaceScaling (t : ℝ) :
    LinearMap.det (halfSpaceScaling i t : Vec d →ₗ[ℝ] Vec d) = t := by
  simp [halfSpaceScaling, LinearMap.det_toLin', Matrix.det_diagonal, reflectionWeight]

/-- For `|t| ≤ 1`, `σ_t` does not increase the Euclidean norm. -/
theorem euclideanNorm_halfSpaceScaling_le {t : ℝ} (ht : |t| ≤ 1) (y : Vec d) :
    euclideanNorm (halfSpaceScaling i t y) ≤ euclideanNorm y := by
  unfold euclideanNorm euclideanSq dot
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun k _ => ?_
  rw [halfSpaceScaling_apply]
  have hw := abs_reflectionWeight_le (i := i) ht k
  have hw2 : reflectionWeight i t k * reflectionWeight i t k ≤ 1 := by
    rw [← abs_mul_abs_self]
    nlinarith [abs_nonneg (reflectionWeight i t k)]
  nlinarith [mul_nonneg (sub_nonneg.2 hw2) (mul_self_nonneg (y k))]

/-- For `|t| ≤ 1` and a center on the plane, `σ_t` maps `B_R(z)` into itself. -/
theorem halfSpaceScaling_mem_ball {t : ℝ} (ht : |t| ≤ 1) {z : Vec d} (hz : z i = 0) {R : ℝ}
    {x : Vec d} (hx : x ∈ ball z R) : halfSpaceScaling i t x ∈ ball z R := by
  have hsub : halfSpaceScaling i t x - z = halfSpaceScaling i t (x - z) := by
    rw [map_sub, halfSpaceScaling_of_apply_eq_zero t hz]
  show euclideanNorm (halfSpaceScaling i t x - z) < R
  rw [hsub]
  exact (euclideanNorm_halfSpaceScaling_le ht _).trans_lt hx

/-- `σ_t` for `t ≠ 0` as a continuous linear equivalence, with inverse `σ_{t⁻¹}`. -/
private def halfSpaceScalingEquiv (i : Fin d) {t : ℝ} (ht : t ≠ 0) : Vec d ≃L[ℝ] Vec d :=
  ContinuousLinearEquiv.equivOfInverse (halfSpaceScaling i t) (halfSpaceScaling i t⁻¹)
    (fun x => halfSpaceScaling_cancel (inv_mul_cancel₀ ht) x)
    (fun x => halfSpaceScaling_cancel (mul_inv_cancel₀ ht) x)

private theorem measurableEmbedding_halfSpaceScaling {t : ℝ} (ht : t ≠ 0) :
    MeasurableEmbedding (halfSpaceScaling i t) :=
  (halfSpaceScalingEquiv i ht).toHomeomorph.measurableEmbedding

/-! ## Balls, half-balls and the plane -/

private theorem continuous_euclideanNorm_reflection : Continuous (euclideanNorm : Vec d → ℝ) := by
  have : Continuous fun v : Vec d => Real.sqrt (∑ k, v k * v k) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun k _ =>
      (continuous_apply k).mul (continuous_apply k))
  exact this

private theorem isOpen_ball_reflection (z : Vec d) (R : ℝ) : IsOpen (ball z R) :=
  isOpen_lt (continuous_euclideanNorm_reflection.comp (continuous_id.sub continuous_const))
    continuous_const

private theorem measurableSet_upperHalfBall (i : Fin d) (z : Vec d) (R : ℝ) :
    MeasurableSet (ball z R ∩ {x : Vec d | 0 < x i}) :=
  ((isOpen_ball_reflection z R).inter (isOpen_lt continuous_const (continuous_apply i))).measurableSet

private theorem measurableSet_lowerHalfBall (i : Fin d) (z : Vec d) (R : ℝ) :
    MeasurableSet (ball z R ∩ {x : Vec d | x i < 0}) :=
  ((isOpen_ball_reflection z R).inter (isOpen_lt (continuous_apply i) continuous_const)).measurableSet

private theorem volume_ball_lt_top_reflection (z : Vec d) (R : ℝ) : volume (ball z R) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono fun y hy => ?_) (measure_closedBall_lt_top (x := z)
    (r := max R 0))
  rw [Metric.mem_closedBall, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun k => ?_
  exact ((norm_apply_le_euclideanNorm (y - z) k).trans
    (show euclideanNorm (y - z) < R from hy).le).trans (le_max_left _ _)

private theorem isFiniteMeasure_restrict_of_subset_ball {S : Set (Vec d)} {z : Vec d} {R : ℝ}
    (hS : S ⊆ ball z R) : IsFiniteMeasure (volume.restrict S) :=
  isFiniteMeasure_restrict.2 ((measure_mono hS).trans_lt (volume_ball_lt_top_reflection z R)).ne

/-- The plane `{x_i = 0}` is a Lebesgue null set. -/
theorem volume_coordinatePlane (i : Fin d) : volume {x : Vec d | x i = 0} = 0 := by
  have h : {x : Vec d | x i = 0} =
      (LinearMap.ker (LinearMap.proj i : Vec d →ₗ[ℝ] ℝ) : Set (Vec d)) := by
    ext x
    simp
  rw [h]
  refine Measure.addHaar_submodule volume _ fun htop => ?_
  have : unitVector i ∈ LinearMap.ker (LinearMap.proj i : Vec d →ₗ[ℝ] ℝ) :=
    htop ▸ Submodule.mem_top
  simp [unitVector] at this

private theorem ball_ae_eq_union (i : Fin d) (z : Vec d) (R : ℝ) :
    (ball z R : Set (Vec d)) =ᵐ[volume]
      (ball z R ∩ {x | 0 < x i}) ∪ (ball z R ∩ {x | x i < 0}) := by
  refine ae_eq_set.2 ⟨measure_mono_null (fun x hx => ?_) (volume_coordinatePlane i),
    measure_mono_null (fun x hx => ?_) (volume_coordinatePlane i)⟩
  · obtain ⟨hxB, hx⟩ := hx
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, not_or, not_and] at hx
    exact le_antisymm (not_lt.1 (hx.1 hxB)) (not_lt.1 (hx.2 hxB))
  · obtain ⟨hx, hxB⟩ := hx
    rcases hx with hx | hx
    exacts [absurd hx.1 hxB, absurd hx.1 hxB]

/-- Splitting an integral over `B` into the two half-balls. -/
theorem setIntegral_ball_eq_add (i : Fin d) (z : Vec d) (R : ℝ) {F : Vec d → ℝ}
    (h1 : IntegrableOn F (ball z R ∩ {x | 0 < x i})) (h2 : IntegrableOn F (ball z R ∩ {x | x i < 0})) :
    ∫ x in ball z R, F x =
      (∫ x in ball z R ∩ {x | 0 < x i}, F x) + ∫ x in ball z R ∩ {x | x i < 0}, F x := by
  have hdisj : Disjoint (ball z R ∩ {x : Vec d | 0 < x i}) (ball z R ∩ {x | x i < 0}) := by
    rw [Set.disjoint_left]
    rintro x ⟨-, hx1⟩ ⟨-, hx2⟩
    exact lt_asymm (show (0 : ℝ) < x i from hx1) (show x i < 0 from hx2)
  rw [setIntegral_congr_set (ball_ae_eq_union i z R),
    setIntegral_union hdisj (measurableSet_lowerHalfBall i z R) h1 h2]

private theorem ae_eq_indicator_add_indicator (i : Fin d) (z : Vec d) (R : ℝ) (f : Vec d → ℝ) :
    f =ᵐ[volume.restrict (ball z R)] fun x =>
      (ball z R ∩ {x | 0 < x i}).indicator f x + (ball z R ∩ {x | x i < 0}).indicator f x := by
  have h0 : ∀ᵐ x ∂(volume : Measure (Vec d)), x ∉ {x : Vec d | x i = 0} :=
    measure_eq_zero_iff_ae_notMem.1 (volume_coordinatePlane i)
  filter_upwards [ae_restrict_mem (isOpen_ball_reflection z R).measurableSet,
    ae_restrict_of_ae h0] with x hxB hx0
  have hx0' : x i ≠ 0 := hx0
  rcases lt_or_gt_of_ne hx0' with h | h
  · have hm1 : x ∉ ball z R ∩ {x : Vec d | 0 < x i} := fun h' =>
      absurd (show (0 : ℝ) < x i from h'.2) (not_lt.2 h.le)
    have hm2 : x ∈ ball z R ∩ {x : Vec d | x i < 0} := ⟨hxB, h⟩
    rw [indicator_of_notMem hm1, indicator_of_mem hm2, zero_add]
  · have hm1 : x ∈ ball z R ∩ {x : Vec d | 0 < x i} := ⟨hxB, h⟩
    have hm2 : x ∉ ball z R ∩ {x : Vec d | x i < 0} := fun h' =>
      absurd (show x i < 0 from h'.2) (not_lt.2 h.le)
    rw [indicator_of_mem hm1, indicator_of_notMem hm2, add_zero]

private theorem restrict_ball_restrict_of_subset {S : Set (Vec d)} {z : Vec d} {R : ℝ}
    (hS : MeasurableSet S) (hSB : S ⊆ ball z R) :
    (volume.restrict (ball z R)).restrict S = volume.restrict S := by
  rw [Measure.restrict_restrict hS, inter_eq_left.2 hSB]

/-- A function in `L²` of both half-balls is in `L²(B)`. -/
theorem memLp_ball_of_halves (i : Fin d) (z : Vec d) (R : ℝ) {f : Vec d → ℝ}
    (h1 : MemLp f 2 (volume.restrict (ball z R ∩ {x | 0 < x i})))
    (h2 : MemLp f 2 (volume.restrict (ball z R ∩ {x | x i < 0}))) :
    MemLp f 2 (volume.restrict (ball z R)) := by
  have hp := measurableSet_upperHalfBall i z R
  have hm := measurableSet_lowerHalfBall i z R
  refine MemLp.ae_eq (ae_eq_indicator_add_indicator i z R f).symm (MemLp.add ?_ ?_)
  · rw [memLp_indicator_iff_restrict hp, restrict_ball_restrict_of_subset hp inter_subset_left]
    exact h1
  · rw [memLp_indicator_iff_restrict hm, restrict_ball_restrict_of_subset hm inter_subset_left]
    exact h2

/-- `‖f‖_{L²(B)} ≤ ‖f‖_{L²(B⁺)} + ‖f‖_{L²(B⁻)}`. -/
theorem eLpNorm_ball_le_of_halves (i : Fin d) (z : Vec d) (R : ℝ) (f : Vec d → ℝ) :
    eLpNorm f 2 (volume.restrict (ball z R)) ≤
      eLpNorm f 2 (volume.restrict (ball z R ∩ {x | 0 < x i})) +
        eLpNorm f 2 (volume.restrict (ball z R ∩ {x | x i < 0})) := by
  have hp := measurableSet_upperHalfBall i z R
  have hm := measurableSet_lowerHalfBall i z R
  have e1 := restrict_ball_restrict_of_subset hp (inter_subset_left (s := ball z R))
  have e2 := restrict_ball_restrict_of_subset hm (inter_subset_left (s := ball z R))
  rw [eLpNorm_congr_ae (ae_eq_indicator_add_indicator i z R f)]
  refine (eLpNorm_add_le one_le_two).trans ?_
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hp, eLpNorm_indicator_eq_eLpNorm_restrict hm, e1, e2]

/-! ## Change of variables `x ↦ σ_t x` on the lower half-ball -/

theorem map_halfSpaceScaling_volume {t : ℝ} (ht : t ≠ 0) :
    Measure.map (halfSpaceScaling i t) (volume : Measure (Vec d)) =
      ENNReal.ofReal |t⁻¹| • volume := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Vec d))
    (f := (halfSpaceScaling i t : Vec d →ₗ[ℝ] Vec d)) (by rw [det_halfSpaceScaling]; exact ht)
  rw [det_halfSpaceScaling] at h
  exact h

theorem map_halfSpaceScaling_restrict {t s : ℝ} (hts : t * s = 1) {S : Set (Vec d)}
    (hS : MeasurableSet S) :
    Measure.map (halfSpaceScaling i t) (volume.restrict S) =
      ENNReal.ofReal |s| • volume.restrict (halfSpaceScaling i s ⁻¹' S) := by
  have ht : t ≠ 0 := left_ne_zero_of_mul_eq_one hts
  have hst : s * t = 1 := by rw [mul_comm]; exact hts
  have hs' : t⁻¹ = s := (eq_inv_of_mul_eq_one_right hts).symm
  have hm : Measurable (halfSpaceScaling i t) := (halfSpaceScaling i t).continuous.measurable
  have hm' : Measurable (halfSpaceScaling i s) := (halfSpaceScaling i s).continuous.measurable
  have hmap : Measure.map (halfSpaceScaling i t) (volume : Measure (Vec d)) =
      ENNReal.ofReal |s| • volume := by
    rw [← hs']
    exact map_halfSpaceScaling_volume ht
  ext A hA
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA), Measure.smul_apply,
    Measure.restrict_apply hA, ← Measure.smul_apply, ← hmap,
    Measure.map_apply hm (hA.inter (hm' hS))]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, halfSpaceScaling_cancel hst]

/-- For `-1 ≤ t < 0` and `t s = 1`, `σ_s⁻¹(B⁻) ⊆ B⁺`. -/
theorem preimage_lowerHalfBall_subset {t s : ℝ} (hts : t * s = 1) (ht : -1 ≤ t) (ht0 : t < 0)
    {z : Vec d} (hz : z i = 0) (R : ℝ) :
    halfSpaceScaling i s ⁻¹' (ball z R ∩ {x | x i < 0}) ⊆ ball z R ∩ {x | 0 < x i} := by
  rintro y ⟨hyB, hyi⟩
  have hs : s < 0 := by nlinarith
  refine ⟨?_, ?_⟩
  · have := halfSpaceScaling_mem_ball (i := i) (t := t) (abs_le.2 ⟨ht, by linarith⟩) hz hyB
    rwa [halfSpaceScaling_cancel hts] at this
  · have h : s * y i < 0 := by
      have h' : halfSpaceScaling i s y i < 0 := hyi
      rwa [halfSpaceScaling_apply_self] at h'
    by_contra hy
    have := mul_nonneg_of_nonpos_of_nonpos hs.le (not_lt.1 hy)
    linarith

theorem map_halfSpaceScaling_lowerHalfBall_le {t s : ℝ} (hts : t * s = 1) (ht : -1 ≤ t)
    (ht0 : t < 0) {z : Vec d} (hz : z i = 0) (R : ℝ) :
    Measure.map (halfSpaceScaling i t) (volume.restrict (ball z R ∩ {x | x i < 0})) ≤
      ENNReal.ofReal |s| • volume.restrict (ball z R ∩ {x | 0 < x i}) := by
  rw [map_halfSpaceScaling_restrict hts (measurableSet_lowerHalfBall i z R)]
  refine Measure.le_iff'.2 fun A => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  gcongr
  exact preimage_lowerHalfBall_subset hts ht ht0 hz R

/-- **Change of variables on the lower half-ball**: for `-1 ≤ t < 0`, `t s = 1` and `ψ` vanishing
outside `B`, `∫_{B⁻} F(σ_t x) ψ(x) dx = |s| ∫_{B⁺} F(y) ψ(σ_s y) dy`. -/
theorem setIntegral_lowerHalfBall_comp {t s : ℝ} (hts : t * s = 1) (ht : -1 ≤ t) (ht0 : t < 0)
    {z : Vec d} (hz : z i = 0) {R : ℝ} (F ψ : Vec d → ℝ) (hψ : ∀ x, x ∉ ball z R → ψ x = 0) :
    ∫ x in ball z R ∩ {x | x i < 0}, F (halfSpaceScaling i t x) * ψ x =
      |s| * ∫ y in ball z R ∩ {x | 0 < x i}, F y * ψ (halfSpaceScaling i s y) := by
  have hst : s * t = 1 := by rw [mul_comm]; exact hts
  have hs : s < 0 := by nlinarith
  have hemb := measurableEmbedding_halfSpaceScaling (i := i) (left_ne_zero_of_mul_eq_one hts)
  calc ∫ x in ball z R ∩ {x | x i < 0}, F (halfSpaceScaling i t x) * ψ x
      = ∫ x in ball z R ∩ {x | x i < 0}, F (halfSpaceScaling i t x) *
          ψ (halfSpaceScaling i s (halfSpaceScaling i t x)) := by
        simp only [halfSpaceScaling_cancel hst]
    _ = ∫ y, F y * ψ (halfSpaceScaling i s y) ∂(Measure.map (halfSpaceScaling i t)
          (volume.restrict (ball z R ∩ {x | x i < 0}))) :=
        (hemb.integral_map (fun y => F y * ψ (halfSpaceScaling i s y))).symm
    _ = ∫ y, F y * ψ (halfSpaceScaling i s y) ∂(ENNReal.ofReal |s| •
          volume.restrict (halfSpaceScaling i s ⁻¹' (ball z R ∩ {x | x i < 0}))) := by
        rw [map_halfSpaceScaling_restrict hts (measurableSet_lowerHalfBall i z R)]
    _ = |s| * ∫ y in halfSpaceScaling i s ⁻¹' (ball z R ∩ {x | x i < 0}),
          F y * ψ (halfSpaceScaling i s y) := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
    _ = |s| * ∫ y in ball z R ∩ {x | 0 < x i}, F y * ψ (halfSpaceScaling i s y) := by
        congr 1
        refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
          (measurableSet_upperHalfBall i z R) (preimage_lowerHalfBall_subset hts ht ht0 hz R)
          fun y hy => ?_).symm
        rw [hψ _ fun hB => hy.2 ⟨hB, ?_⟩, mul_zero]
        show halfSpaceScaling i s y i < 0
        rw [halfSpaceScaling_apply_self]
        exact mul_neg_of_neg_of_pos hs (hy.1.2 : 0 < y i)

theorem memLp_comp_halfSpaceScaling {t s : ℝ} (hts : t * s = 1) (ht : -1 ≤ t) (ht0 : t < 0)
    {z : Vec d} (hz : z i = 0) {R : ℝ} {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (ball z R ∩ {x | 0 < x i}))) :
    MemLp (fun x => f (halfSpaceScaling i t x)) 2 (volume.restrict (ball z R ∩ {x | x i < 0})) :=
  (hf.of_measure_le_smul ENNReal.ofReal_ne_top
    (map_halfSpaceScaling_lowerHalfBall_le hts ht ht0 hz R)).comp_of_map
    (halfSpaceScaling i t).continuous.measurable.aemeasurable

/-- `‖f ∘ σ_t‖_{L²(B⁻)} ≤ 2 ‖f‖_{L²(B⁺)}` for `-1 ≤ t < 0` with `|t⁻¹| ≤ 2`. -/
theorem eLpNorm_comp_halfSpaceScaling_le {t s : ℝ} (hts : t * s = 1) (ht : -1 ≤ t) (ht0 : t < 0)
    (hs2 : |s| ≤ 2) {z : Vec d} (hz : z i = 0) {R : ℝ} {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (ball z R ∩ {x | 0 < x i}))) :
    eLpNorm (fun x => f (halfSpaceScaling i t x)) 2 (volume.restrict (ball z R ∩ {x | x i < 0})) ≤
      2 * eLpNorm f 2 (volume.restrict (ball z R ∩ {x | 0 < x i})) := by
  have hle := map_halfSpaceScaling_lowerHalfBall_le hts ht ht0 hz R
  have hf' := (hf.smul_measure (ENNReal.ofReal |s|)).mono_measure hle
  rw [show (fun x => f (halfSpaceScaling i t x)) = f ∘ halfSpaceScaling i t from rfl,
    ← eLpNorm_map_measure hf' (halfSpaceScaling i t).continuous.measurable.aemeasurable]
  refine (eLpNorm_mono_measure f hle).trans ?_
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num) f _ hf, smul_eq_mul]
  gcongr
  have hx : (1 / (2 : ℝ≥0∞)).toReal = 1 / 2 := by
    rw [one_div, ENNReal.toReal_inv]
    norm_num
  rw [hx]
  calc ENNReal.ofReal |s| ^ (1 / 2 : ℝ) ≤ (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow ((ENNReal.ofReal_le_ofReal hs2).trans_eq (by norm_num)) (by norm_num)
    _ ≤ (2 : ℝ≥0∞) ^ (1 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    _ = 2 := ENNReal.rpow_one 2

/-! ## The truncation away from the plane -/

/-- The smooth one-sided step: `0` on `(-∞, 1]` and `1` on `[2, ∞)`. -/
private def halfSpaceStep (s : ℝ) : ℝ := Real.smoothTransition (s - 1)

private theorem contDiff_halfSpaceStep : ContDiff ℝ (⊤ : ℕ∞) halfSpaceStep :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

private theorem halfSpaceStep_eq_zero {s : ℝ} (hs : s ≤ 1) : halfSpaceStep s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem halfSpaceStep_eq_one {s : ℝ} (hs : 2 ≤ s) : halfSpaceStep s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private theorem norm_halfSpaceStep_le (s : ℝ) : ‖halfSpaceStep s‖ ≤ 1 := by
  unfold halfSpaceStep
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private theorem deriv_halfSpaceStep_eq_zero {s : ℝ} (hs : s < 1 ∨ 2 < s) :
    deriv halfSpaceStep s = 0 := by
  rcases hs with hs | hs
  · have h : halfSpaceStep =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with r hr
      exact halfSpaceStep_eq_zero (le_of_lt hr)
    rw [h.deriv_eq, deriv_const]
  · have h : halfSpaceStep =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hs] with r hr
      exact halfSpaceStep_eq_one (le_of_lt hr)
    rw [h.deriv_eq, deriv_const]

private theorem exists_bound_deriv_halfSpaceStep :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, |deriv halfSpaceStep s| ≤ C := by
  have hc : HasCompactSupport (deriv halfSpaceStep) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 2))
      fun s hs => ?_
    by_contra h
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    exact hs (deriv_halfSpaceStep_eq_zero h)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous
    (contDiff_halfSpaceStep.continuous_deriv (by simp))
  exact ⟨C, (norm_nonneg _).trans (hC 0), fun s => by simpa only [Real.norm_eq_abs] using hC s⟩

/-- The cutoff `x ↦ η(x_i / δ)`. -/
private def halfSpaceCutoff (i : Fin d) (δ : ℝ) (x : Vec d) : ℝ := halfSpaceStep (x i / δ)

private theorem contDiff_halfSpaceCutoff (i : Fin d) (δ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (halfSpaceCutoff i δ) :=
  contDiff_halfSpaceStep.comp ((contDiff_apply ℝ ℝ i).div_const δ)

private theorem coordinateDerivative_halfSpaceCutoff (j : Fin d) (δ : ℝ) (x : Vec d) :
    coordinateDerivative j (halfSpaceCutoff i δ) x =
      if j = i then deriv halfSpaceStep (x i / δ) * (1 / δ) else 0 := by
  have hstep : HasDerivAt halfSpaceStep (deriv halfSpaceStep (x i / δ)) (x i / δ) :=
    ((contDiff_halfSpaceStep.differentiable (by simp)) (x i / δ)).hasDerivAt
  have hg : HasDerivAt (halfSpaceStep ∘ fun s : ℝ => s / δ)
      (deriv halfSpaceStep (x i / δ) * (1 / δ)) (x i) :=
    hstep.comp (x i) ((hasDerivAt_id' (x i)).div_const δ)
  have h0 := hg.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) i x)
  have h : HasFDerivAt (halfSpaceCutoff i δ)
      ((deriv halfSpaceStep (x i / δ) * (1 / δ)) •
        (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)) x := h0
  unfold coordinateDerivative
  rw [h.fderiv, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  by_cases hj : j = i
  · rw [ite_eq_left hj, hj]
    simp [unitVector]
  · rw [ite_eq_right hj]
    simp [unitVector, Ne.symm hj]

private theorem norm_halfSpaceCutoff_le (δ : ℝ) (x : Vec d) : ‖halfSpaceCutoff i δ x‖ ≤ 1 :=
  norm_halfSpaceStep_le _

private theorem integrable_mul_of_norm_le {μ : Measure (Vec d)} {f : Vec d → ℝ} (g : Vec d → ℝ)
    (hf : Integrable f μ) (hg : Continuous g) {K : ℝ} (hK : ∀ x, ‖g x‖ ≤ K) :
    Integrable (fun x => f x * g x) μ :=
  hf.mul_bdd hg.aestronglyMeasurable (Eventually.of_forall hK)

/-- **The weak identity on `B⁺` for tests that are only compactly supported in `B`.** If
`u ∈ H¹(B⁺)` with weak gradient `Du`, and `χ` is smooth with compact support in `B`, then
`∫_{B⁺} u ∂_j χ = -∫_{B⁺} ∂_j u χ` for every tangential direction `j ≠ i`, and for the normal
direction `j = i` provided `χ` vanishes on the plane `{x_i = 0}`. -/
theorem integral_upperHalfBall_mul_coordinateDerivative {z : Vec d} {R : ℝ} {u : Vec d → ℝ}
    {Du : Vec d → Vec d} (hu : IsW1p (ball z R ∩ {x | 0 < x i}) 2 u Du) {χ : Vec d → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (hχB : tsupport χ ⊆ ball z R)
    (j : Fin d) (hχ0 : j = i → ∀ x : Vec d, x i = 0 → χ x = 0) :
    (∫ x in ball z R ∩ {x | 0 < x i}, u x * coordinateDerivative j χ x) =
      -∫ x in ball z R ∩ {x | 0 < x i}, Du x j * χ x := by
  have hBp := measurableSet_upperHalfBall i z R
  have := isFiniteMeasure_restrict_of_subset_ball (inter_subset_left (s := ball z R)
    (t := {x : Vec d | 0 < x i}))
  have hu1 : Integrable u (volume.restrict (ball z R ∩ {x | 0 < x i})) :=
    hu.1.integrable one_le_two
  have hDu1 : Integrable (fun x => Du x j) (volume.restrict (ball z R ∩ {x | 0 < x i})) :=
    (hu.2.1.eval j).integrable one_le_two
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_halfSpaceStep
  obtain ⟨L, hL⟩ := (hχc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hχ.continuous_fderiv (by simp))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hdχ := contDiff_top_coordinateDerivative hχ j
  obtain ⟨M, hM⟩ := hdχ.continuous.bounded_above_of_compact_support
    (HasCompactSupport.coordinateDerivative hχc j)
  obtain ⟨M', hM'⟩ := hχ.continuous.bounded_above_of_compact_support hχc
  -- the scales `δ_n = 1 / (n + 1)`
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδdef
  have hδ : ∀ n, 0 < δ n := fun n => one_div_pos.2 (by positivity)
  have hδt : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hev : ∀ x : Vec d, 0 < x i → ∀ᶠ n in atTop, 2 * δ n < x i := by
    intro x hx
    filter_upwards [(tendsto_order.1 hδt).2 (x i / 2) (by linarith)] with n hn
    linarith
  have hcut1 : ∀ n (x : Vec d), 2 * δ n < x i → halfSpaceCutoff i (δ n) x = 1 := fun n x hx =>
    halfSpaceStep_eq_one (by rw [le_div_iff₀ (hδ n)]; linarith)
  have hdcut0 : ∀ n (x : Vec d), 2 * δ n < x i → coordinateDerivative j (halfSpaceCutoff i (δ n)) x = 0 := by
    intro n x hx
    rw [coordinateDerivative_halfSpaceCutoff]
    split_ifs
    · rw [deriv_halfSpaceStep_eq_zero (Or.inr (by rw [lt_div_iff₀ (hδ n)]; linarith)), zero_mul]
    · rfl
  have hdcutc : ∀ n, Continuous (coordinateDerivative j (halfSpaceCutoff i (δ n))) := fun n =>
    (contDiff_top_coordinateDerivative (contDiff_halfSpaceCutoff i (δ n)) j).continuous
  -- `|χ(x)| ≤ L |x_i|` when `χ` vanishes on the plane
  have hmv : j = i → ∀ x : Vec d, |χ x| ≤ L * |x i| := by
    intro hj x
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (hχ.differentiable (by simp)) y) (fun y _ => hL y)
      (mem_univ (Function.update x i 0)) (mem_univ x)
    rw [hχ0 hj (Function.update x i 0) (by simp), sub_zero, Real.norm_eq_abs] at h
    have hn : x - Function.update x i 0 = Pi.single i (x i) := by
      funext k
      by_cases hk : k = i
      · rw [hk]
        simp
      · simp [hk]
    rwa [hn, Pi.norm_single, Real.norm_eq_abs] at h
  -- the error integrand is bounded by `2 L C`
  have hEb : ∀ n x, ‖χ x * coordinateDerivative j (halfSpaceCutoff i (δ n)) x‖ ≤ 2 * L * C := by
    intro n x
    rw [coordinateDerivative_halfSpaceCutoff]
    by_cases hj : j = i
    · rw [ite_eq_left hj]
      by_cases hd : deriv halfSpaceStep (x i / δ n) = 0
      · rw [hd, zero_mul, mul_zero, norm_zero]
        positivity
      · have hs : 1 ≤ x i / δ n ∧ x i / δ n ≤ 2 := by
          by_contra h
          rw [not_and_or, not_le, not_le] at h
          exact hd (deriv_halfSpaceStep_eq_zero h)
        have hx1 : 1 * δ n ≤ x i := (le_div_iff₀ (hδ n)).1 hs.1
        have hx2 : x i ≤ 2 * δ n := (div_le_iff₀ (hδ n)).1 hs.2
        have habs : |x i| ≤ 2 * δ n := abs_le.2 ⟨by linarith [hδ n], hx2⟩
        calc ‖χ x * (deriv halfSpaceStep (x i / δ n) * (1 / δ n))‖
            = |χ x| * (|deriv halfSpaceStep (x i / δ n)| * (1 / δ n)) := by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (one_div_pos.2 (hδ n))]
          _ ≤ (L * (2 * δ n)) * (C * (1 / δ n)) :=
              mul_le_mul ((hmv hj x).trans (mul_le_mul_of_nonneg_left habs hL0))
                (mul_le_mul_of_nonneg_right (hC _) (one_div_pos.2 (hδ n)).le)
                (by positivity) (by positivity)
          _ = 2 * L * C := by
              rw [show L * (2 * δ n) * (C * (1 / δ n)) = 2 * L * C * (δ n * (1 / δ n)) by ring,
                mul_one_div_cancel (hδ n).ne', mul_one]
    · rw [ite_eq_right hj, mul_zero, norm_zero]
      positivity
  -- the truncated tests
  have htest : ∀ n, IsSpatialTest (ball z R ∩ {x | 0 < x i})
      (fun x => χ x * halfSpaceCutoff i (δ n) x) := by
    intro n
    refine ⟨hχ.mul (contDiff_halfSpaceCutoff i _), hχc.mul_right, fun x hx => ?_⟩
    have h1 : x ∈ tsupport χ := tsupport_mul_subset_left hx
    have h2 : x ∈ tsupport (halfSpaceCutoff i (δ n)) := tsupport_mul_subset_right hx
    have hcl : tsupport (halfSpaceCutoff i (δ n)) ⊆ {y : Vec d | δ n ≤ y i} :=
      closure_minimal (fun y hy => by
        by_contra hlt
        exact hy (halfSpaceStep_eq_zero (by
          rw [div_le_iff₀ (hδ n)]
          linarith [not_le.mp (show ¬δ n ≤ y i from hlt)])))
        (isClosed_le continuous_const (continuous_apply i))
    exact ⟨hχB h1, lt_of_lt_of_le (hδ n) (hcl h2)⟩
  have I1 : ∀ n, Integrable (fun x => u x * (halfSpaceCutoff i (δ n) x * coordinateDerivative j χ x))
      (volume.restrict (ball z R ∩ {x | 0 < x i})) := fun n =>
    integrable_mul_of_norm_le (fun x => halfSpaceCutoff i (δ n) x * coordinateDerivative j χ x)
      hu1 ((contDiff_halfSpaceCutoff i _).continuous.mul hdχ.continuous) (K := M) fun x => by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_halfSpaceCutoff_le _ x)).trans (hM x)
  have I2 : ∀ n, Integrable (fun x => u x * (χ x * coordinateDerivative j (halfSpaceCutoff i (δ n)) x))
      (volume.restrict (ball z R ∩ {x | 0 < x i})) := fun n =>
    integrable_mul_of_norm_le (fun x => χ x * coordinateDerivative j (halfSpaceCutoff i (δ n)) x)
      hu1 (hχ.continuous.mul (hdcutc n)) (hEb n)
  have I3 : ∀ n, Integrable (fun x => Du x j * (χ x * halfSpaceCutoff i (δ n) x))
      (volume.restrict (ball z R ∩ {x | 0 < x i})) := fun n =>
    integrable_mul_of_norm_le (fun x => χ x * halfSpaceCutoff i (δ n) x) hDu1
      (hχ.continuous.mul (contDiff_halfSpaceCutoff i _).continuous) (K := M') fun x => by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (norm_halfSpaceCutoff_le _ x)).trans (hM' x)
  have hn : ∀ n, (∫ x in ball z R ∩ {x | 0 < x i},
        u x * (halfSpaceCutoff i (δ n) x * coordinateDerivative j χ x)) +
      (∫ x in ball z R ∩ {x | 0 < x i},
        u x * (χ x * coordinateDerivative j (halfSpaceCutoff i (δ n)) x)) =
      -∫ x in ball z R ∩ {x | 0 < x i}, Du x j * (χ x * halfSpaceCutoff i (δ n) x) := by
    intro n
    have h : (∫ x in ball z R ∩ {x | 0 < x i},
        u x * coordinateDerivative j (fun y => χ y * halfSpaceCutoff i (δ n) y) x) =
        -∫ x in ball z R ∩ {x | 0 < x i}, Du x j * (χ x * halfSpaceCutoff i (δ n) x) :=
      (hu.2.2 j).2.2 _ (htest n)
    rw [← integral_add (I1 n) (I2 n), ← h]
    congr 1
    funext x
    rw [coordinateDerivative_mul' (hχ.differentiable (by simp))
      ((contDiff_halfSpaceCutoff i _).differentiable (by simp)) j x]
    ring
  -- the three limits
  have hA : Tendsto (fun n => ∫ x in ball z R ∩ {x | 0 < x i},
      u x * (halfSpaceCutoff i (δ n) x * coordinateDerivative j χ x)) atTop
      (𝓝 (∫ x in ball z R ∩ {x | 0 < x i}, u x * coordinateDerivative j χ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖u x‖ * M)
      (fun n => (I1 n).aestronglyMeasurable) (hu1.norm.mul_const M)
      (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_halfSpaceCutoff_le _ x)).trans (hM x)
    · filter_upwards [ae_restrict_mem hBp] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev x hx.2] with n hn
      rw [hcut1 n x hn, one_mul]
  have hE : Tendsto (fun n => ∫ x in ball z R ∩ {x | 0 < x i},
      u x * (χ x * coordinateDerivative j (halfSpaceCutoff i (δ n)) x)) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (ball z R ∩ {x | 0 < x i}))
      (F := fun n x => u x * (χ x * coordinateDerivative j (halfSpaceCutoff i (δ n)) x))
      (f := fun _ => (0 : ℝ)) (fun x => ‖u x‖ * (2 * L * C))
      (fun n => (I2 n).aestronglyMeasurable) (hu1.norm.mul_const _)
      (fun n => Eventually.of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hEb n x) (norm_nonneg _)) (by
        filter_upwards [ae_restrict_mem hBp] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev x hx.2] with n hn
        rw [hdcut0 n x hn, mul_zero, mul_zero])
    simpa only [integral_zero] using h
  have hG : Tendsto (fun n => ∫ x in ball z R ∩ {x | 0 < x i},
      Du x j * (χ x * halfSpaceCutoff i (δ n) x)) atTop
      (𝓝 (∫ x in ball z R ∩ {x | 0 < x i}, Du x j * χ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖Du x j‖ * M')
      (fun n => (I3 n).aestronglyMeasurable)
      (hDu1.norm.mul_const M') (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_halfSpaceCutoff_le _ x)).trans (hM' x)
    · filter_upwards [ae_restrict_mem hBp] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev x hx.2] with n hn
      rw [hcut1 n x hn, mul_one]
  have hlim := tendsto_nhds_unique (hA.add hE) (hG.neg.congr fun n => (hn n).symm)
  rw [add_zero] at hlim
  exact hlim

/-! ## The reflection -/

/-- **The higher-order reflection** of `f` across `{x_i = 0}` with coefficients `(a, b)`:
`f(x)` for `x_i > 0` and `a f(σ_{-1} x) + b f(σ_{-1/2} x)` for `x_i ≤ 0`. -/
def higherOrderReflection (i : Fin d) (a b : ℝ) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  if 0 < x i then f x
  else a * f (halfSpaceScaling i (-1) x) + b * f (halfSpaceScaling i (-1 / 2) x)

/-- The weak gradient of `higherOrderReflection i a b u`: its `j`-th component is the reflection
of `∂_j u` with coefficients `(a, b)` for `j ≠ i` and `(-a, -b/2)` for `j = i`. -/
def higherOrderReflectionGradient (i : Fin d) (a b : ℝ) (Du : Vec d → Vec d) (x : Vec d) :
    Vec d := fun j =>
  higherOrderReflection i (a * reflectionWeight i (-1) j) (b * reflectionWeight i (-1 / 2) j)
    (fun y => Du y j) x

variable {a b : ℝ}

theorem higherOrderReflection_of_pos (f : Vec d → ℝ) {x : Vec d} (hx : 0 < x i) :
    higherOrderReflection i a b f x = f x :=
  ite_eq_left hx

theorem higherOrderReflection_of_neg (f : Vec d → ℝ) {x : Vec d} (hx : x i < 0) :
    higherOrderReflection i a b f x =
      a * f (halfSpaceScaling i (-1) x) + b * f (halfSpaceScaling i (-1 / 2) x) :=
  ite_eq_right (not_lt.2 hx.le)

/-- **Linearity**: the reflection of `c u + v` is `c` times the reflection of `u` plus that of
`v`. -/
theorem higherOrderReflection_linear (c : ℝ) (u v : Vec d → ℝ) :
    higherOrderReflection i a b (fun x => c * u x + v x) =
      fun x => c * higherOrderReflection i a b u x + higherOrderReflection i a b v x := by
  funext x
  unfold higherOrderReflection
  split_ifs <;> ring

/-- Linearity of the reflected gradient. -/
theorem higherOrderReflectionGradient_linear (c : ℝ) (Du Dv : Vec d → Vec d) :
    higherOrderReflectionGradient i a b (fun x => c • Du x + Dv x) =
      fun x => c • higherOrderReflectionGradient i a b Du x +
        higherOrderReflectionGradient i a b Dv x := by
  funext x j
  simp only [higherOrderReflectionGradient, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold higherOrderReflection
  split_ifs <;> ring

theorem memLp_higherOrderReflection {z : Vec d} (hz : z i = 0) {R : ℝ} (a b : ℝ)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (ball z R ∩ {x | 0 < x i}))) :
    MemLp (higherOrderReflection i a b f) 2 (volume.restrict (ball z R)) := by
  refine memLp_ball_of_halves i z R (hf.ae_eq ?_) ?_
  · exact ae_restrict_of_forall_mem (measurableSet_upperHalfBall i z R) fun x hx =>
      (higherOrderReflection_of_pos f hx.2).symm
  · refine MemLp.ae_eq (ae_restrict_of_forall_mem (measurableSet_lowerHalfBall i z R)
      fun x hx => (higherOrderReflection_of_neg (a := a) (b := b) f hx.2).symm) ?_
    exact ((memLp_comp_halfSpaceScaling (t := -1) (s := -1) (by norm_num) le_rfl (by norm_num)
      hz hf).const_mul a).add ((memLp_comp_halfSpaceScaling (t := -1 / 2) (s := -2) (by norm_num)
      (by norm_num) (by norm_num) hz hf).const_mul b)

/-- **`L²` bound for the reflection**: for `|a| ≤ A` and `|b| ≤ B`,
`‖higherOrderReflection i a b f‖_{L²(B)} ≤ (1 + 2A + 2B) ‖f‖_{L²(B⁺)}`. -/
theorem eLpNorm_higherOrderReflection_le {z : Vec d} (hz : z i = 0) {R : ℝ} {A B : ℝ}
    (ha : |a| ≤ A) (hb : |b| ≤ B) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (ball z R ∩ {x | 0 < x i}))) :
    eLpNorm (higherOrderReflection i a b f) 2 (volume.restrict (ball z R)) ≤
      ENNReal.ofReal (1 + 2 * A + 2 * B) *
        eLpNorm f 2 (volume.restrict (ball z R ∩ {x | 0 < x i})) := by
  have hBp := measurableSet_upperHalfBall i z R
  have hBm := measurableSet_lowerHalfBall i z R
  have e1 : higherOrderReflection i a b f =ᵐ[volume.restrict (ball z R ∩ {x | 0 < x i})] f :=
    ae_restrict_of_forall_mem hBp fun x hx => higherOrderReflection_of_pos f hx.2
  have e2 : higherOrderReflection i a b f =ᵐ[volume.restrict (ball z R ∩ {x | x i < 0})]
      fun x => a * f (halfSpaceScaling i (-1) x) + b * f (halfSpaceScaling i (-1 / 2) x) :=
    ae_restrict_of_forall_mem hBm fun x hx => higherOrderReflection_of_neg f hx.2
  have n1 := eLpNorm_comp_halfSpaceScaling_le (t := -1) (s := -1) (by norm_num) le_rfl
    (by norm_num) (by norm_num) hz hf
  have n2 := eLpNorm_comp_halfSpaceScaling_le (t := -1 / 2) (s := -2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hz hf
  have hA0 : 0 ≤ A := (abs_nonneg a).trans ha
  have hB0 : 0 ≤ B := (abs_nonneg b).trans hb
  have hea : ‖a‖ₑ ≤ ENNReal.ofReal A := by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ha
  have heb : ‖b‖ₑ ≤ ENNReal.ofReal B := by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hb
  have hc : ENNReal.ofReal (1 + 2 * A + 2 * B) =
      1 + 2 * ENNReal.ofReal A + 2 * ENNReal.ofReal B := by
    have h1 : (0 : ℝ) ≤ 1 + 2 * A := by positivity
    have h2 : (0 : ℝ) ≤ 2 * B := by positivity
    have h3 : (0 : ℝ) ≤ 2 * A := by positivity
    rw [ENNReal.ofReal_add h1 h2, ENNReal.ofReal_add zero_le_one h3,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
  have hs1 : eLpNorm (fun x => a * f (halfSpaceScaling i (-1) x)) 2
      (volume.restrict (ball z R ∩ {x | x i < 0})) =
      ‖a‖ₑ * eLpNorm (fun x => f (halfSpaceScaling i (-1) x)) 2
        (volume.restrict (ball z R ∩ {x | x i < 0})) := eLpNorm_const_smul a _ 2 _
  have hs2 : eLpNorm (fun x => b * f (halfSpaceScaling i (-1 / 2) x)) 2
      (volume.restrict (ball z R ∩ {x | x i < 0})) =
      ‖b‖ₑ * eLpNorm (fun x => f (halfSpaceScaling i (-1 / 2) x)) 2
        (volume.restrict (ball z R ∩ {x | x i < 0})) := eLpNorm_const_smul b _ 2 _
  refine (eLpNorm_ball_le_of_halves i z R _).trans ?_
  rw [eLpNorm_congr_ae e1, eLpNorm_congr_ae e2, hc]
  set X := eLpNorm f 2 (volume.restrict (ball z R ∩ {x | 0 < x i}))
  calc X + eLpNorm (fun x => a * f (halfSpaceScaling i (-1) x) +
        b * f (halfSpaceScaling i (-1 / 2) x)) 2 (volume.restrict (ball z R ∩ {x | x i < 0}))
      ≤ X + (‖a‖ₑ * (2 * X) + ‖b‖ₑ * (2 * X)) := by
        gcongr
        refine (eLpNorm_add_le (f := fun x => a * f (halfSpaceScaling i (-1) x))
          (g := fun x => b * f (halfSpaceScaling i (-1 / 2) x)) one_le_two).trans ?_
        rw [hs1, hs2]
        exact add_le_add (mul_le_mul' le_rfl n1) (mul_le_mul' le_rfl n2)
    _ ≤ X + (ENNReal.ofReal A * (2 * X) + ENNReal.ofReal B * (2 * X)) := by gcongr
    _ = (1 + 2 * ENNReal.ofReal A + 2 * ENNReal.ofReal B) * X := by ring

/-- **The pairing of the reflection with a function vanishing outside `B`**, after the changes of
variables on `B⁻`:
`∫_B (R_{a,b} f) ψ = ∫_{B⁺} f ψ + a ∫_{B⁺} f ψ∘σ_{-1} + 2b ∫_{B⁺} f ψ∘σ_{-2}`. -/
theorem setIntegral_higherOrderReflection_mul {z : Vec d} (hz : z i = 0) {R : ℝ} (a b : ℝ)
    {f ψ : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (ball z R ∩ {x | 0 < x i})))
    (hψ : Continuous ψ) {M : ℝ} (hM : ∀ x, ‖ψ x‖ ≤ M) (hψ0 : ∀ x, x ∉ ball z R → ψ x = 0) :
    ∫ x in ball z R, higherOrderReflection i a b f x * ψ x =
      (∫ y in ball z R ∩ {x | 0 < x i}, f y * ψ y) +
        a * (∫ y in ball z R ∩ {x | 0 < x i}, f y * ψ (halfSpaceScaling i (-1) y)) +
        2 * b * ∫ y in ball z R ∩ {x | 0 < x i}, f y * ψ (halfSpaceScaling i (-2) y) := by
  have hBp := measurableSet_upperHalfBall i z R
  have hBm := measurableSet_lowerHalfBall i z R
  have := isFiniteMeasure_restrict_of_subset_ball (le_refl (ball z R))
  have := isFiniteMeasure_restrict_of_subset_ball (inter_subset_left (s := ball z R)
    (t := {x : Vec d | x i < 0}))
  have hI : IntegrableOn (fun x => higherOrderReflection i a b f x * ψ x) (ball z R) :=
    ((memLp_higherOrderReflection hz a b hf).integrable one_le_two).mul_bdd
      hψ.aestronglyMeasurable (Eventually.of_forall hM)
  have hc1 : Integrable (fun x => f (halfSpaceScaling i (-1) x) * ψ x)
      (volume.restrict (ball z R ∩ {x | x i < 0})) :=
    ((memLp_comp_halfSpaceScaling (t := -1) (s := -1) (by norm_num) le_rfl (by norm_num) hz
      hf).integrable one_le_two).mul_bdd hψ.aestronglyMeasurable (Eventually.of_forall hM)
  have hc2 : Integrable (fun x => f (halfSpaceScaling i (-1 / 2) x) * ψ x)
      (volume.restrict (ball z R ∩ {x | x i < 0})) :=
    ((memLp_comp_halfSpaceScaling (t := -1 / 2) (s := -2) (by norm_num) (by norm_num)
      (by norm_num) hz hf).integrable one_le_two).mul_bdd hψ.aestronglyMeasurable
      (Eventually.of_forall hM)
  have h1 : (∫ x in ball z R ∩ {x | x i < 0}, f (halfSpaceScaling i (-1) x) * ψ x) =
      ∫ y in ball z R ∩ {x | 0 < x i}, f y * ψ (halfSpaceScaling i (-1) y) := by
    rw [setIntegral_lowerHalfBall_comp (t := -1) (s := -1) (by norm_num) le_rfl (by norm_num) hz
      f ψ hψ0]
    norm_num
  have h2 : (∫ x in ball z R ∩ {x | x i < 0}, f (halfSpaceScaling i (-1 / 2) x) * ψ x) =
      2 * ∫ y in ball z R ∩ {x | 0 < x i}, f y * ψ (halfSpaceScaling i (-2) y) := by
    rw [setIntegral_lowerHalfBall_comp (t := -1 / 2) (s := -2) (by norm_num) (by norm_num)
      (by norm_num) hz f ψ hψ0]
    norm_num
  have ep : (∫ x in ball z R ∩ {x | 0 < x i}, higherOrderReflection i a b f x * ψ x) =
      ∫ x in ball z R ∩ {x | 0 < x i}, f x * ψ x :=
    setIntegral_congr_fun hBp fun x hx => by simp only [higherOrderReflection_of_pos f hx.2]
  have em : (∫ x in ball z R ∩ {x | x i < 0}, higherOrderReflection i a b f x * ψ x) =
      ∫ x in ball z R ∩ {x | x i < 0},
        (a * f (halfSpaceScaling i (-1) x) + b * f (halfSpaceScaling i (-1 / 2) x)) * ψ x :=
    setIntegral_congr_fun hBm fun x hx => by simp only [higherOrderReflection_of_neg f hx.2]
  have em' : (∫ x in ball z R ∩ {x | x i < 0},
        (a * f (halfSpaceScaling i (-1) x) + b * f (halfSpaceScaling i (-1 / 2) x)) * ψ x) =
      a * (∫ x in ball z R ∩ {x | x i < 0}, f (halfSpaceScaling i (-1) x) * ψ x) +
        b * ∫ x in ball z R ∩ {x | x i < 0}, f (halfSpaceScaling i (-1 / 2) x) * ψ x := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hc1.const_mul a)
      (hc2.const_mul b)]
    congr 1
    funext x
    ring
  rw [setIntegral_ball_eq_add i z R (hI.mono_set inter_subset_left)
    (hI.mono_set inter_subset_left), ep, em, em', h1, h2]
  ring

/-! ## The test function of the reflected identity -/

/-- The test `χ = φ + α φ ∘ σ_{-1} + β φ ∘ σ_{-2}` on `B⁺`. -/
private def higherOrderReflectionTest (i : Fin d) (α β : ℝ) (φ : Vec d → ℝ) (y : Vec d) : ℝ :=
  φ y + α * φ (halfSpaceScaling i (-1) y) + β * φ (halfSpaceScaling i (-2) y)

theorem coordinateDerivative_comp_halfSpaceScaling {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (t : ℝ) (j : Fin d) (x : Vec d) :
    coordinateDerivative j (fun y => φ (halfSpaceScaling i t y)) x =
      reflectionWeight i t j * coordinateDerivative j φ (halfSpaceScaling i t x) := by
  have h := ((hφ.differentiable (by simp)) (halfSpaceScaling i t x)).hasFDerivAt.comp x
    (halfSpaceScaling i t).hasFDerivAt
  unfold coordinateDerivative
  change fderiv ℝ (φ ∘ halfSpaceScaling i t) x (unitVector j) = _
  rw [h.fderiv, ContinuousLinearMap.comp_apply, halfSpaceScaling_unitVector, map_smul,
    smul_eq_mul]

private theorem tsupport_comp_halfSpaceScaling_subset {φ : Vec d → ℝ} {z : Vec d} (hz : z i = 0)
    {R : ℝ} (hφ : tsupport φ ⊆ ball z R) {t : ℝ} (ht : 1 ≤ |t|) :
    tsupport (fun y => φ (halfSpaceScaling i t y)) ⊆ ball z R := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    norm_num at ht
  have hsub : tsupport (fun y => φ (halfSpaceScaling i t y)) ⊆
      halfSpaceScaling i t ⁻¹' tsupport φ :=
    closure_minimal (fun y hy => subset_tsupport φ hy)
      ((isClosed_tsupport φ).preimage (halfSpaceScaling i t).continuous)
  refine hsub.trans fun y hy => ?_
  have := halfSpaceScaling_mem_ball (i := i) (t := t⁻¹)
    (by rw [abs_inv]; exact inv_le_one_of_one_le₀ ht) hz (hφ hy)
  rwa [halfSpaceScaling_cancel (inv_mul_cancel₀ ht0)] at this

private theorem higherOrderReflectionTest_properties {φ : Vec d → ℝ} {z : Vec d} (hz : z i = 0)
    {R : ℝ} (hφ : IsSpatialTest (ball z R) φ) (α β : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (higherOrderReflectionTest i α β φ) ∧
      HasCompactSupport (higherOrderReflectionTest i α β φ) ∧
      tsupport (higherOrderReflectionTest i α β φ) ⊆ ball z R := by
  have h1 : (-1 : ℝ) ≠ 0 := by norm_num
  have h2 : (-2 : ℝ) ≠ 0 := by norm_num
  have hc1 : HasCompactSupport (fun y => φ (halfSpaceScaling i (-1) y)) :=
    hφ.2.1.comp_homeomorph (halfSpaceScalingEquiv i h1).toHomeomorph
  have hc2 : HasCompactSupport (fun y => φ (halfSpaceScaling i (-2) y)) :=
    hφ.2.1.comp_homeomorph (halfSpaceScalingEquiv i h2).toHomeomorph
  refine ⟨(hφ.1.add (contDiff_const.mul (hφ.1.comp (halfSpaceScaling i (-1)).contDiff))).add
    (contDiff_const.mul (hφ.1.comp (halfSpaceScaling i (-2)).contDiff)), ?_, ?_⟩
  · exact (hφ.2.1.add (hc1.mul_left (f := fun _ => α))).add (hc2.mul_left (f := fun _ => β))
  · refine (tsupport_add _ _).trans (union_subset ((tsupport_add _ _).trans
      (union_subset hφ.2.2 ?_)) ?_)
    · exact (tsupport_mul_subset_right (f := fun _ => α)).trans
        (tsupport_comp_halfSpaceScaling_subset hz hφ.2.2 (by norm_num))
    · exact (tsupport_mul_subset_right (f := fun _ => β)).trans
        (tsupport_comp_halfSpaceScaling_subset hz hφ.2.2 (by norm_num))

private theorem coordinateDerivative_higherOrderReflectionTest {φ : Vec d → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (α β : ℝ) (j : Fin d) (y : Vec d) :
    coordinateDerivative j (higherOrderReflectionTest i α β φ) y =
      coordinateDerivative j φ y +
        α * (reflectionWeight i (-1) j * coordinateDerivative j φ (halfSpaceScaling i (-1) y)) +
        β * (reflectionWeight i (-2) j * coordinateDerivative j φ (halfSpaceScaling i (-2) y)) := by
  have hd : ∀ t, Differentiable ℝ (fun y => φ (halfSpaceScaling i t y)) := fun t =>
    (hφ.comp (halfSpaceScaling i t).contDiff).differentiable (by simp)
  have hd0 : Differentiable ℝ φ := hφ.differentiable (by simp)
  rw [← coordinateDerivative_comp_halfSpaceScaling hφ, ← coordinateDerivative_comp_halfSpaceScaling hφ]
  unfold coordinateDerivative higherOrderReflectionTest
  have hd1 : DifferentiableAt ℝ (fun y => α * φ (halfSpaceScaling i (-1) y)) y :=
    (hd _ y).const_mul α
  have hd2 : DifferentiableAt ℝ (fun y => β * φ (halfSpaceScaling i (-2) y)) y :=
    (hd _ y).const_mul β
  have hd01 : DifferentiableAt ℝ (fun y => φ y + α * φ (halfSpaceScaling i (-1) y)) y :=
    (hd0 y).add hd1
  rw [fderiv_fun_add hd01 hd2, fderiv_fun_add (hd0 y) hd1, fderiv_const_mul (hd _ y),
    fderiv_const_mul (hd _ y)]
  simp only [add_apply, smul_apply, smul_eq_mul]

private theorem integral_mul_add_three {μ : Measure (Vec d)} {f g₀ g₁ g₂ : Vec d → ℝ}
    (h0 : Integrable (fun x => f x * g₀ x) μ) (h1 : Integrable (fun x => f x * g₁ x) μ)
    (h2 : Integrable (fun x => f x * g₂ x) μ) (α β : ℝ) :
    ∫ x, f x * (g₀ x + α * g₁ x + β * g₂ x) ∂μ =
      (∫ x, f x * g₀ x ∂μ) + α * (∫ x, f x * g₁ x ∂μ) + β * ∫ x, f x * g₂ x ∂μ := by
  have e : ∀ x, f x * (g₀ x + α * g₁ x + β * g₂ x) =
      f x * g₀ x + α * (f x * g₁ x) + β * (f x * g₂ x) := fun x => by ring
  have h01 : Integrable (fun x => f x * g₀ x + α * (f x * g₁ x)) μ := h0.add (h1.const_mul α)
  simp_rw [e]
  rw [integral_add h01 (h2.const_mul β), integral_add h0 (h1.const_mul α),
    integral_const_mul, integral_const_mul]

/-! ## First order: the reflection is in `H¹(B)` -/

/-- **The weak gradient of the reflection** (first order): if `a + b = 1` and `u ∈ H¹(B⁺)` with weak
gradient `Du`, then `higherOrderReflection i a b u` has weak gradient
`higherOrderReflectionGradient i a b Du` on the whole ball `B`. -/
theorem hasWeakGradient_higherOrderReflection {z : Vec d} (hz : z i = 0) {R : ℝ}
    (hab : a + b = 1) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsW1p (ball z R ∩ {x | 0 < x i}) 2 u Du) :
    HasWeakGradient (ball z R) (higherOrderReflection i a b u)
      (higherOrderReflectionGradient i a b Du) := by
  intro j
  have := isFiniteMeasure_restrict_of_subset_ball (le_refl (ball z R))
  have := isFiniteMeasure_restrict_of_subset_ball (inter_subset_left (s := ball z R)
    (t := {x : Vec d | 0 < x i}))
  have hEu := memLp_higherOrderReflection hz a b hu.1
  have hDEu : MemLp (fun x => higherOrderReflectionGradient i a b Du x j) 2
      (volume.restrict (ball z R)) :=
    memLp_higherOrderReflection hz _ _ (hu.2.1.eval j)
  have hEu' : IntegrableOn (higherOrderReflection i a b u) (ball z R) volume :=
    hEu.integrable one_le_two
  have hDEu' : IntegrableOn (fun x => higherOrderReflectionGradient i a b Du x j) (ball z R)
      volume := hDEu.integrable one_le_two
  refine ⟨hEu'.locallyIntegrableOn, hDEu'.locallyIntegrableOn, fun φ hφ => ?_⟩
  have hu1 : Integrable u (volume.restrict (ball z R ∩ {x | 0 < x i})) :=
    hu.1.integrable one_le_two
  have hDu1 : Integrable (fun x => Du x j) (volume.restrict (ball z R ∩ {x | 0 < x i})) :=
    (hu.2.1.eval j).integrable one_le_two
  have hψs := isSpatialTest_coordinateDerivative hφ j
  obtain ⟨M, hM⟩ := hψs.1.continuous.bounded_above_of_compact_support hψs.2.1
  obtain ⟨M', hM'⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
  have hψ0 : ∀ x, x ∉ ball z R → coordinateDerivative j φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hψs.2.2 h)
  have hφ0 : ∀ x, x ∉ ball z R → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.2 h)
  -- the test `χ`
  set α : ℝ := a * reflectionWeight i (-1) j with hα
  set β : ℝ := 2 * b * reflectionWeight i (-1 / 2) j with hβ
  obtain ⟨hχ1, hχ2, hχ3⟩ := higherOrderReflectionTest_properties hz hφ α β
  have hw1 : reflectionWeight i (-1) j * reflectionWeight i (-1) j = 1 := by
    rw [reflectionWeight_mul, show (-1 : ℝ) * -1 = 1 by norm_num, reflectionWeight_one]
  have hw2 : reflectionWeight i (-1 / 2) j * reflectionWeight i (-2) j = 1 := by
    rw [reflectionWeight_mul, show (-1 / 2 : ℝ) * -2 = 1 by norm_num, reflectionWeight_one]
  have hχ0 : j = i → ∀ x : Vec d, x i = 0 → higherOrderReflectionTest i α β φ x = 0 := by
    intro hj x hx
    have e1 : reflectionWeight i (-1) j = -1 := by rw [hj, reflectionWeight, ite_eq_left rfl]
    have e2 : reflectionWeight i (-1 / 2) j = -1 / 2 := by rw [hj, reflectionWeight, ite_eq_left rfl]
    simp only [higherOrderReflectionTest, halfSpaceScaling_of_apply_eq_zero _ hx, hα, hβ, e1, e2]
    linear_combination (-φ x) * hab
  have hχd : ∀ y, coordinateDerivative j (higherOrderReflectionTest i α β φ) y =
      coordinateDerivative j φ y + a * coordinateDerivative j φ (halfSpaceScaling i (-1) y) +
        2 * b * coordinateDerivative j φ (halfSpaceScaling i (-2) y) := by
    intro y
    rw [coordinateDerivative_higherOrderReflectionTest hφ.1, hα, hβ]
    linear_combination (a * coordinateDerivative j φ (halfSpaceScaling i (-1) y)) * hw1 +
      (2 * b * coordinateDerivative j φ (halfSpaceScaling i (-2) y)) * hw2
  have hIL := integral_upperHalfBall_mul_coordinateDerivative hu hχ1 hχ2 hχ3 j hχ0
  -- integrability on `B⁺`
  have ib : ∀ {g : Vec d → ℝ} {h : Vec d → ℝ}, Integrable g
      (volume.restrict (ball z R ∩ {x | 0 < x i})) → Continuous h → ∀ {K : ℝ},
      (∀ x, ‖h x‖ ≤ K) → ∀ t : ℝ, Integrable (fun x => g x * h (halfSpaceScaling i t x))
        (volume.restrict (ball z R ∩ {x | 0 < x i})) := fun hg hh _ hK t =>
    hg.mul_bdd (hh.comp (halfSpaceScaling i t).continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => hK _)
  have ib0 : ∀ {g : Vec d → ℝ} {h : Vec d → ℝ}, Integrable g
      (volume.restrict (ball z R ∩ {x | 0 < x i})) → Continuous h → ∀ {K : ℝ},
      (∀ x, ‖h x‖ ≤ K) → Integrable (fun x => g x * h x)
        (volume.restrict (ball z R ∩ {x | 0 < x i})) := fun hg hh _ hK =>
    hg.mul_bdd hh.aestronglyMeasurable (Eventually.of_forall hK)
  have hL : (∫ y in ball z R ∩ {x | 0 < x i}, u y * coordinateDerivative j φ y) +
      a * (∫ y in ball z R ∩ {x | 0 < x i},
        u y * coordinateDerivative j φ (halfSpaceScaling i (-1) y)) +
      2 * b * (∫ y in ball z R ∩ {x | 0 < x i},
        u y * coordinateDerivative j φ (halfSpaceScaling i (-2) y)) =
      ∫ y in ball z R ∩ {x | 0 < x i},
        u y * coordinateDerivative j (higherOrderReflectionTest i α β φ) y := by
    simp_rw [hχd]
    exact (integral_mul_add_three (ib0 hu1 hψs.1.continuous hM)
      (ib hu1 hψs.1.continuous hM (-1)) (ib hu1 hψs.1.continuous hM (-2)) a (2 * b)).symm
  have hR : (∫ y in ball z R ∩ {x | 0 < x i}, Du y j * higherOrderReflectionTest i α β φ y) =
      (∫ y in ball z R ∩ {x | 0 < x i}, Du y j * φ y) +
        α * (∫ y in ball z R ∩ {x | 0 < x i}, Du y j * φ (halfSpaceScaling i (-1) y)) +
        β * ∫ y in ball z R ∩ {x | 0 < x i}, Du y j * φ (halfSpaceScaling i (-2) y) :=
    integral_mul_add_three (ib0 hDu1 hφ.1.continuous hM') (ib hDu1 hφ.1.continuous hM' (-1))
      (ib hDu1 hφ.1.continuous hM' (-2)) α β
  show (∫ x in ball z R, higherOrderReflection i a b u x * coordinateDerivative j φ x) =
    -∫ x in ball z R, higherOrderReflection i (a * reflectionWeight i (-1) j)
      (b * reflectionWeight i (-1 / 2) j) (fun y => Du y j) x * φ x
  rw [setIntegral_higherOrderReflection_mul hz a b hu.1 hψs.1.continuous hM hψ0,
    setIntegral_higherOrderReflection_mul hz _ _ (hu.2.1.eval j) hφ.1.continuous hM' hφ0, hL,
    hIL, hR, hα, hβ]
  ring

/-- **First order**: for `a + b = 1`, the reflection of `u ∈ H¹(B⁺)` is in `H¹(B)`. -/
theorem isW1p_higherOrderReflection {z : Vec d} (hz : z i = 0) {R : ℝ} (hab : a + b = 1)
    {u : Vec d → ℝ} {Du : Vec d → Vec d} (hu : IsW1p (ball z R ∩ {x | 0 < x i}) 2 u Du) :
    IsW1p (ball z R) 2 (higherOrderReflection i a b u) (higherOrderReflectionGradient i a b Du) :=
  ⟨memLp_higherOrderReflection hz a b hu.1,
    memLp_pi_iff.2 fun j => memLp_higherOrderReflection hz _ _ (hu.2.1.eval j),
    hasWeakGradient_higherOrderReflection hz hab hu⟩

private theorem abs_mul_reflectionWeight_le {c C t : ℝ} (hc : |c| ≤ C) (ht : |t| ≤ 1)
    (k : Fin d) : |c * reflectionWeight i t k| ≤ C := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_reflectionWeight_le ht k)).trans hc

/-- **First order, the norm**: `‖R_{a,b} u‖_{W^{1,2}(B)} ≤ (1 + 2|a| + 2|b|) ‖u‖_{W^{1,2}(B⁺)}`. -/
theorem w1pNorm_higherOrderReflection_le {z : Vec d} (hz : z i = 0) {R : ℝ} (a b : ℝ)
    {u : Vec d → ℝ} {Du : Vec d → Vec d} (hu : IsW1p (ball z R ∩ {x | 0 < x i}) 2 u Du) :
    w1pNorm (ball z R) 2 (higherOrderReflection i a b u) (higherOrderReflectionGradient i a b Du) ≤
      ENNReal.ofReal (1 + 2 * |a| + 2 * |b|) * w1pNorm (ball z R ∩ {x | 0 < x i}) 2 u Du := by
  unfold w1pNorm
  rw [mul_add, Finset.mul_sum]
  refine add_le_add (eLpNorm_higherOrderReflection_le hz le_rfl le_rfl hu.1.aestronglyMeasurable)
    (Finset.sum_le_sum fun j _ => eLpNorm_higherOrderReflection_le hz
      (abs_mul_reflectionWeight_le le_rfl (by norm_num) j)
      (abs_mul_reflectionWeight_le le_rfl (by norm_num) j) (hu.2.1.eval j).aestronglyMeasurable)

/-! ## Second order: the extension `E u = -3 u ∘ σ_{-1} + 4 u ∘ σ_{-1/2}` -/

/-- **The extension `E u`** across `{x_i = 0}`: `u` on `{x_i > 0}` and
`-3 u(σ_{-1} x) + 4 u(σ_{-1/2} x)` on `{x_i ≤ 0}`. -/
def halfSpaceExtension (i : Fin d) (u : Vec d → ℝ) : Vec d → ℝ :=
  higherOrderReflection i (-3) 4 u

/-- The weak gradient of `E u`. -/
def halfSpaceExtensionGradient (i : Fin d) (Du : Vec d → Vec d) : Vec d → Vec d :=
  higherOrderReflectionGradient i (-3) 4 Du

/-- The weak second derivatives of `E u`: `∇ ∂_k (E u)` is the reflected gradient of `∂_k u`
with the coefficients `(-3, 4)` for `k ≠ i` and `(3, -2)` for `k = i`. -/
def halfSpaceExtensionHessian (i : Fin d) (D2u : Fin d → Vec d → Vec d) :
    Fin d → Vec d → Vec d := fun k =>
  higherOrderReflectionGradient i (-3 * reflectionWeight i (-1) k)
    (4 * reflectionWeight i (-1 / 2) k) (D2u k)

/-- **Linearity of the extension**: `E (c u + v) = c E u + E v`. -/
theorem halfSpaceExtension_linear (c : ℝ) (u v : Vec d → ℝ) :
    halfSpaceExtension i (fun x => c * u x + v x) =
      fun x => c * halfSpaceExtension i u x + halfSpaceExtension i v x :=
  higherOrderReflection_linear c u v

private theorem reflection_coefficients_sum (k : Fin d) :
    -3 * reflectionWeight i (-1) k + 4 * reflectionWeight i (-1 / 2) k = 1 := by
  unfold reflectionWeight
  split_ifs <;> norm_num

/-- **Second order**: the extension of `u ∈ H²(B⁺)` is in `H²(B)`. -/
theorem isW2p_halfSpaceExtension {z : Vec d} (hz : z i = 0) {R : ℝ} {u : Vec d → ℝ}
    {Du : Vec d → Vec d} {D2u : Fin d → Vec d → Vec d}
    (hu : IsW2p (ball z R ∩ {x | 0 < x i}) 2 u Du D2u) :
    IsW2p (ball z R) 2 (halfSpaceExtension i u) (halfSpaceExtensionGradient i Du)
      (halfSpaceExtensionHessian i D2u) :=
  ⟨isW1p_higherOrderReflection hz (by norm_num) hu.1, fun k =>
    isW1p_higherOrderReflection hz (reflection_coefficients_sum k) (hu.2 k)⟩

/-- **Second order, the norm**: `‖E u‖_{W^{2,2}(B)} ≤ 15 ‖u‖_{W^{2,2}(B⁺)}`. -/
theorem w2pNorm_halfSpaceExtension_le {z : Vec d} (hz : z i = 0) {R : ℝ} {u : Vec d → ℝ}
    {Du : Vec d → Vec d} {D2u : Fin d → Vec d → Vec d}
    (hu : IsW2p (ball z R ∩ {x | 0 < x i}) 2 u Du D2u) :
    w2pNorm (ball z R) 2 (halfSpaceExtension i u) (halfSpaceExtensionGradient i Du)
      (halfSpaceExtensionHessian i D2u) ≤ 15 * w2pNorm (ball z R ∩ {x | 0 < x i}) 2 u Du D2u := by
  have h15 : ENNReal.ofReal (1 + 2 * 3 + 2 * 4) = 15 := by norm_num
  have hw1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have hw2 : |(-1 / 2 : ℝ)| ≤ 1 := by norm_num
  have ha : ∀ k : Fin d, |-3 * reflectionWeight i (-1) k| ≤ 3 := fun k =>
    abs_mul_reflectionWeight_le (by norm_num) hw1 k
  have hb : ∀ k : Fin d, |4 * reflectionWeight i (-1 / 2) k| ≤ 4 := fun k =>
    abs_mul_reflectionWeight_le (by norm_num) hw2 k
  unfold w2pNorm
  rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (add_le_add ?_ (Finset.sum_le_sum fun k _ => ?_))
    (Finset.sum_le_sum fun k _ => ?_)
  · rw [← h15]
    exact eLpNorm_higherOrderReflection_le hz (by norm_num) (by norm_num)
      hu.1.1.aestronglyMeasurable
  · rw [← h15]
    exact eLpNorm_higherOrderReflection_le hz (ha k) (hb k) (hu.1.2.1.eval k).aestronglyMeasurable
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← h15]
    exact eLpNorm_higherOrderReflection_le hz (abs_mul_reflectionWeight_le (ha k) hw1 j)
      (abs_mul_reflectionWeight_le (hb k) hw2 j) ((hu.2 k).2.1.eval j).aestronglyMeasurable

end QSH
