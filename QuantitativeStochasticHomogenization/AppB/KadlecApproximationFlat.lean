import QuantitativeStochasticHomogenization.AppB.ExtensionH2C11
import QuantitativeStochasticHomogenization.AppB.KadlecInequality
import QuantitativeStochasticHomogenization.AppB.KadlecIdentitySign
import QuantitativeStochasticHomogenization.Ch03.Sec04.ZeroBoundaryExtension
import QuantitativeStochasticHomogenization.Ch01.Sec04.DivCurlBounds
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace
import PDEFoundation.Sobolev.Inequalities.SobolevWholeSpaceCutoff
import PDEFoundation.Sobolev.W1p.ConvexApprox.Kernel
import Homogenization.Sobolev.W1p.GlobalMollifierLp

/-!
# Approximation of `H² ∩ H¹₀` on a half-ball by smooth functions vanishing on the plane

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.18 on convex domains (p. 471, which
cite Grisvard 3.1.2.1). Step 2 (density) of the route of `AppB/KadlecInequality.lean`, the flat part of the route "flatten, odd
reflection, mollify, unflatten": on the half-ball `B⁺ = B_R(z) ∩ {x_i > 0}` (`z_i = 0`), a function
`w ∈ H²(B⁺) ∩ H¹₀(B⁺)` vanishing outside a compact subset of `B_R(z)` is the limit in `W^{2,2}(B⁺)`
of smooth functions with compact support in `B_R(z)` that vanish on the plane `{x_i = 0}`.

Filled gap (p. 471 cite the result without proof).

* `oddReflection i w`: `w(x)` for `x_i > 0`, `-w(σx)` for `x_i < 0`, `0` on the plane, where `σ`
  is the reflection `halfSpaceScaling i (-1)`. It is odd: `w̃(σx) = -w̃(x)`.
* `hasWeakPartialDerivative_oddReflection`: the reflection of `f` with coefficient `-1` has on
  `B_R(z)` the weak `∂_j` given by the reflection of `g` with the sign of `∂_j` under `σ`, as soon as
  `∫_{B⁺} f ∂_j χ = -∫_{B⁺} g χ` for all tests `χ` of the whole ball. This holds for `j ≠ i` and
  `f ∈ H¹(B⁺)` (`integral_upperHalfBall_mul_coordinateDerivative`), and for all `j` when
  `f ∈ H¹₀(B⁺)` (`integral_upperHalfBall_mul_coordinateDerivative_of_H01`, by extension by zero).
* `IsW2p.ae_hessian_symm`: the weak second derivatives are symmetric a.e.
* `isW2p_ball_oddReflection`: `w ∈ H²(B⁺) ∩ H¹₀(B⁺)` gives `w̃ ∈ H²(B_R(z))`; the mixed derivatives
  `∂_i ∂_k w̃`, `k ≠ i`, come from `∂_k ∂_i w̃` (`HasWeakPartialDerivative.swap`).
* `oddMollifierKernel`: the unit mollifier symmetrized under `σ`, so that the mollification of an
  odd function vanishes on the plane (`convolution_eq_zero_of_odd`).
* `exists_smooth_approx_halfBall`: the approximation.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology Convolution

noncomputable section

namespace QSH

variable {d : ℕ} {i : Fin d}

/-! ## The reflection `σ = σ_{-1}` -/

private theorem reflection_reflection_kf (x : Vec d) :
    halfSpaceScaling i (-1) (halfSpaceScaling i (-1) x) = x :=
  halfSpaceScaling_cancel (by norm_num) x

private theorem reflection_apply_self_kf (x : Vec d) : halfSpaceScaling i (-1) x i = -x i := by
  rw [halfSpaceScaling_apply_self]
  ring

private def reflectionEquivKf (i : Fin d) : Vec d ≃L[ℝ] Vec d :=
  ContinuousLinearEquiv.equivOfInverse (halfSpaceScaling i (-1)) (halfSpaceScaling i (-1))
    (fun x => reflection_reflection_kf x) (fun x => reflection_reflection_kf x)

private theorem measurePreserving_reflection_kf :
    MeasurePreserving (halfSpaceScaling i (-1) : Vec d → Vec d) volume volume := by
  refine ⟨(halfSpaceScaling i (-1)).continuous.measurable, ?_⟩
  rw [map_halfSpaceScaling_volume (by norm_num : (-1 : ℝ) ≠ 0)]
  simp

/-- `∫ f(σy) dy = ∫ f(y) dy`. -/
theorem integral_comp_reflection (f : Vec d → ℝ) :
    ∫ y, f (halfSpaceScaling i (-1) y) = ∫ y, f y :=
  measurePreserving_reflection_kf.integral_comp
    (reflectionEquivKf i).toHomeomorph.measurableEmbedding f

private theorem norm_reflection_le_kf (y : Vec d) : ‖halfSpaceScaling i (-1) y‖ ≤ ‖y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2 fun k => ?_
  rw [halfSpaceScaling_apply, norm_mul]
  calc ‖reflectionWeight i (-1) k‖ * ‖y k‖ ≤ 1 * ‖y k‖ := by
        gcongr
        rw [Real.norm_eq_abs]
        exact abs_reflectionWeight_le (by norm_num) k
    _ = ‖y k‖ := one_mul _
    _ ≤ ‖y‖ := norm_le_pi_norm y k

/-! ## The odd reflection -/

/-- **The odd reflection** of `f` across `{x_i = 0}`: `f(x)` for `x_i > 0`, `-f(σx)` for `x_i < 0`
and `0` on the plane. -/
def oddReflection (i : Fin d) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  if 0 < x i then f x else if x i < 0 then -f (halfSpaceScaling i (-1) x) else 0

/-- The odd reflection is odd under `σ`. -/
theorem oddReflection_reflection (f : Vec d → ℝ) (x : Vec d) :
    oddReflection i f (halfSpaceScaling i (-1) x) = -oddReflection i f x := by
  unfold oddReflection
  rw [reflection_apply_self_kf, reflection_reflection_kf]
  split_ifs <;> first | ring1 | (exfalso; linarith)

/-- Off the plane, the odd reflection is the reflection of `HalfSpaceReflectionH2` with the
coefficients `(-1, 0)`. -/
theorem oddReflection_ae_eq (f : Vec d → ℝ) :
    oddReflection i f =ᵐ[volume] higherOrderReflection i (-1) 0 f := by
  have hae : ∀ᵐ x ∂(volume : Measure (Vec d)), x i ≠ 0 := by
    rw [ae_iff]
    simpa only [ne_eq, not_not] using volume_coordinatePlane i
  filter_upwards [hae] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · rw [higherOrderReflection_of_neg f h]
    simp only [oddReflection, not_lt.2 h.le, h, ↓reduceIte]
    ring
  · rw [higherOrderReflection_of_pos f h]
    simp only [oddReflection, h, ↓reduceIte]

/-! ## Weak derivatives of the reflection -/

private theorem isFiniteMeasure_restrict_kf (z : Vec d) (R : ℝ) {S : Set (Vec d)}
    (hS : S ⊆ ball z R) : IsFiniteMeasure (volume.restrict S) :=
  isFiniteMeasure_restrict.2 ((measure_mono hS).trans_lt (volume_ball_lt_top z R)).ne

private theorem isOpen_upperHalfBall_kf (z : Vec d) (R : ℝ) :
    IsOpen (ball z R ∩ {x : Vec d | 0 < x i}) :=
  (isOpen_ball z R).inter (isOpen_lt continuous_const (continuous_apply i))

/-- **The weak identity of an `H¹₀(B⁺)` function against tests of the whole ball**: for
`f ∈ H¹₀(B⁺)` and `χ` smooth with compact support in `B_R(z)` (not necessarily vanishing on the
plane), `∫_{B⁺} f ∂_j χ = -∫_{B⁺} ∂_j f χ`. The extension of `f` by zero is in `H¹₀(B_R(z))`. -/
theorem integral_upperHalfBall_mul_coordinateDerivative_of_H01 {z : Vec d} {R : ℝ}
    {f : Vec d → ℝ} {Df : Vec d → Vec d} (hf : H01 (ball z R ∩ {x | 0 < x i}) f Df)
    {χ : Vec d → ℝ} (hχ : IsSpatialTest (ball z R) χ) (j : Fin d) :
    (∫ x in ball z R ∩ {x | 0 < x i}, f x * coordinateDerivative j χ x) =
      -∫ x in ball z R ∩ {x | 0 < x i}, Df x j * χ x := by
  set P := ball z R ∩ {x : Vec d | 0 < x i} with hP
  have hPo : IsOpen P := isOpen_upperHalfBall_kf z R
  have hext := hf.zero_extend hPo (isOpen_ball z R) (isBounded_ball z R) inter_subset_left
  have h := (hext.2.2.1 j).2.2 χ hχ
  have e1 : (fun x => P.indicator f x * coordinateDerivative j χ x) =
      P.indicator (fun x => f x * coordinateDerivative j χ x) := by
    funext x
    by_cases hx : x ∈ P <;> simp [hx]
  have e2 : (fun x => P.indicator Df x j * χ x) = P.indicator (fun x => Df x j * χ x) := by
    funext x
    by_cases hx : x ∈ P <;> simp [hx]
  have hBP : ball z R ∩ P = P := inter_eq_right.2 inter_subset_left
  simp only at h
  rw [e1, e2, setIntegral_indicator hPo.measurableSet, setIntegral_indicator hPo.measurableSet,
    hBP] at h
  exact h

/-- **The weak derivative of the odd reflection.** If `f, g ∈ L²(B⁺)` and
`∫_{B⁺} f ∂_j χ = -∫_{B⁺} g χ` for every test `χ` of `B_R(z)`, then the reflection of `f` with the
coefficients `(-1, 0)` has on `B_R(z)` the weak `∂_j` equal to the reflection of `g` with the
coefficients `(-c_j, 0)`, `c_j = ±1` the factor of the `j`-th coordinate in `σ`. -/
theorem hasWeakPartialDerivative_oddReflection {z : Vec d} (hz : z i = 0) {R : ℝ}
    {f g : Vec d → ℝ} (j : Fin d)
    (hf : MemLp f 2 (volume.restrict (ball z R ∩ {x | 0 < x i})))
    (hg : MemLp g 2 (volume.restrict (ball z R ∩ {x | 0 < x i})))
    (hE : ∀ χ, IsSpatialTest (ball z R) χ →
      (∫ x in ball z R ∩ {x | 0 < x i}, f x * coordinateDerivative j χ x) =
        -∫ x in ball z R ∩ {x | 0 < x i}, g x * χ x) :
    HasWeakPartialDerivative (ball z R) j (higherOrderReflection i (-1) 0 f)
      (higherOrderReflection i (-reflectionWeight i (-1) j) 0 g) := by
  have := isFiniteMeasure_restrict_kf z R (le_refl (ball z R))
  have := isFiniteMeasure_restrict_kf z R (inter_subset_left (s := ball z R)
    (t := {x : Vec d | 0 < x i}))
  have hEf := memLp_higherOrderReflection hz (-1) 0 hf
  have hEg := memLp_higherOrderReflection hz (-reflectionWeight i (-1) j) 0 hg
  refine ⟨IntegrableOn.locallyIntegrableOn (hEf.integrable one_le_two),
    IntegrableOn.locallyIntegrableOn (hEg.integrable one_le_two), fun φ hφ => ?_⟩
  set c := reflectionWeight i (-1) j with hc
  have hc2 : c * c = 1 := by
    rw [hc, reflectionWeight_mul, show (-1 : ℝ) * -1 = 1 by norm_num, reflectionWeight_one]
  have hψs := isSpatialTest_coordinateDerivative hφ j
  obtain ⟨M, hM⟩ := hψs.1.continuous.bounded_above_of_compact_support hψs.2.1
  obtain ⟨M', hM'⟩ := hφ.1.continuous.bounded_above_of_compact_support hφ.2.1
  have hψ0 : ∀ x, x ∉ ball z R → coordinateDerivative j φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hψs.2.2 h)
  have hφ0 : ∀ x, x ∉ ball z R → φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.2 h)
  -- the test `χ = φ - c φ ∘ σ`
  have hσc : ContDiff ℝ (⊤ : ℕ∞) fun y => φ (halfSpaceScaling i (-1) y) :=
    hφ.1.comp (halfSpaceScaling i (-1)).contDiff
  have hc1 : HasCompactSupport fun y => φ (halfSpaceScaling i (-1) y) :=
    hφ.2.1.comp_homeomorph (reflectionEquivKf i).toHomeomorph
  have hsub1 : tsupport (fun y => φ (halfSpaceScaling i (-1) y)) ⊆ ball z R := by
    have h1 : tsupport (fun y => φ (halfSpaceScaling i (-1) y)) ⊆
        halfSpaceScaling i (-1) ⁻¹' tsupport φ :=
      closure_minimal (fun y hy => subset_tsupport φ hy)
        ((isClosed_tsupport φ).preimage (halfSpaceScaling i (-1)).continuous)
    refine h1.trans fun y hy => ?_
    have := halfSpaceScaling_mem_ball (i := i) (t := -1) (by norm_num) hz (hφ.2.2 hy)
    rwa [reflection_reflection_kf] at this
  have hχ : IsSpatialTest (ball z R) fun y => φ y + -c * φ (halfSpaceScaling i (-1) y) :=
    ⟨hφ.1.add (contDiff_const.mul hσc), hφ.2.1.add (hc1.mul_left (f := fun _ => -c)),
      (tsupport_add _ _).trans (union_subset hφ.2.2
        ((tsupport_mul_subset_right (f := fun _ => -c)).trans hsub1))⟩
  have hχd : ∀ y, coordinateDerivative j (fun y => φ y + -c * φ (halfSpaceScaling i (-1) y)) y =
      coordinateDerivative j φ y - coordinateDerivative j φ (halfSpaceScaling i (-1) y) := by
    intro y
    have hd0 : DifferentiableAt ℝ φ y := hφ.1.differentiable (by simp) y
    have hdσ : DifferentiableAt ℝ (fun y => φ (halfSpaceScaling i (-1) y)) y :=
      hσc.differentiable (by simp) y
    have hd1 : DifferentiableAt ℝ (fun y => -c * φ (halfSpaceScaling i (-1) y)) y :=
      hdσ.const_mul (-c)
    have h1 := coordinateDerivative_comp_halfSpaceScaling (i := i) hφ.1 (-1) j y
    have h2 : coordinateDerivative j (fun y => φ y + -c * φ (halfSpaceScaling i (-1) y)) y =
        coordinateDerivative j φ y +
          coordinateDerivative j (fun y => -c * φ (halfSpaceScaling i (-1) y)) y := by
      unfold coordinateDerivative
      rw [fderiv_fun_add hd0 hd1]
      rfl
    rw [h2, coordinateDerivative_const_mul_apply hdσ, h1, ← hc]
    linear_combination (-coordinateDerivative j φ (halfSpaceScaling i (-1) y)) * hc2
  -- integrability on `B⁺`
  have hf1 := hf.integrable one_le_two
  have hg1 := hg.integrable one_le_two
  have I1 : Integrable (fun y => f y * coordinateDerivative j φ y)
      (volume.restrict (ball z R ∩ {x | 0 < x i})) :=
    hf1.mul_bdd hψs.1.continuous.aestronglyMeasurable (Eventually.of_forall hM)
  have I2 : Integrable (fun y => f y * coordinateDerivative j φ (halfSpaceScaling i (-1) y))
      (volume.restrict (ball z R ∩ {x | 0 < x i})) :=
    hf1.mul_bdd (hψs.1.continuous.comp (halfSpaceScaling i (-1)).continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => hM _)
  have J1 : Integrable (fun y => g y * φ y) (volume.restrict (ball z R ∩ {x | 0 < x i})) :=
    hg1.mul_bdd hφ.1.continuous.aestronglyMeasurable (Eventually.of_forall hM')
  have J2 : Integrable (fun y => g y * φ (halfSpaceScaling i (-1) y))
      (volume.restrict (ball z R ∩ {x | 0 < x i})) :=
    hg1.mul_bdd (hφ.1.continuous.comp (halfSpaceScaling i (-1)).continuous).aestronglyMeasurable
      (Eventually.of_forall fun x => hM' _)
  have hL : (∫ y in ball z R ∩ {x | 0 < x i},
      f y * coordinateDerivative j (fun y => φ y + -c * φ (halfSpaceScaling i (-1) y)) y) =
      (∫ y in ball z R ∩ {x | 0 < x i}, f y * coordinateDerivative j φ y) -
        ∫ y in ball z R ∩ {x | 0 < x i},
          f y * coordinateDerivative j φ (halfSpaceScaling i (-1) y) := by
    rw [← integral_sub I1 I2]
    congr 1
    funext y
    rw [hχd]
    ring
  have hR : (∫ y in ball z R ∩ {x | 0 < x i},
      g y * (φ y + -c * φ (halfSpaceScaling i (-1) y))) =
      (∫ y in ball z R ∩ {x | 0 < x i}, g y * φ y) -
        c * ∫ y in ball z R ∩ {x | 0 < x i}, g y * φ (halfSpaceScaling i (-1) y) := by
    rw [← integral_const_mul, ← integral_sub J1 (J2.const_mul c)]
    congr 1
    funext y
    ring
  have hEχ := hE _ hχ
  rw [hL, hR] at hEχ
  show (∫ x in ball z R, higherOrderReflection i (-1) 0 f x * coordinateDerivative j φ x) =
    -∫ x in ball z R, higherOrderReflection i (-c) 0 g x * φ x
  rw [setIntegral_higherOrderReflection_mul hz (-1) 0 hf hψs.1.continuous hM hψ0,
    setIntegral_higherOrderReflection_mul hz (-c) 0 hg hφ.1.continuous hM' hφ0]
  linear_combination hEχ

/-- **Symmetry of mixed weak derivatives.** If `∂_k f = g_k`, `∂_j f = g_j` and `∂_k g_j = h`
weakly in `U`, then `∂_j g_k = h` weakly in `U`. -/
theorem HasWeakPartialDerivative.swap {U : Set (Vec d)} {k j : Fin d} {f gk gj h : Vec d → ℝ}
    (hk : HasWeakPartialDerivative U k f gk) (hj : HasWeakPartialDerivative U j f gj)
    (hh : HasWeakPartialDerivative U k gj h) : HasWeakPartialDerivative U j gk h := by
  refine ⟨hk.2.1, hh.2.1, fun φ hφ => ?_⟩
  have e1 := hk.2.2 _ (isSpatialTest_coordinateDerivative hφ j)
  have e2 := hj.2.2 _ (isSpatialTest_coordinateDerivative hφ k)
  have e3 := hh.2.2 φ hφ
  rw [coordinateDerivative_comm_of_contDiff hφ.1 k j] at e1
  linarith

/-- **The weak second derivatives are symmetric** a.e. in an open set. -/
theorem IsW2p.ae_hessian_symm {U : Set (Vec d)} (hU : IsOpen U) {p : ℝ≥0∞} {u : Vec d → ℝ}
    {Du : Vec d → Vec d} {D2u : Fin d → Vec d → Vec d} (h : IsW2p U p u Du D2u) (k j : Fin d) :
    ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ U → D2u k x j = D2u j x k := by
  have h1 : HasWeakPartialDerivative U j (fun x => Du x k) (fun x => D2u k x j) := (h.2 k).2.2 j
  have h2 : HasWeakPartialDerivative U j (fun x => Du x k) (fun x => D2u j x k) :=
    HasWeakPartialDerivative.swap (h.1.2.2 k) (h.1.2.2 j) ((h.2 j).2.2 k)
  exact h1.ae_eq hU h2

/-! ## The odd reflection is in `H²` of the ball -/

/-- The weak gradient of the odd reflection: the reflection of `∂_j u` with the coefficient `-1`
for `j ≠ i` (odd) and `1` for `j = i` (even). -/
def oddReflectionGradient (i : Fin d) (Du : Vec d → Vec d) (x : Vec d) : Vec d := fun j =>
  higherOrderReflection i (-reflectionWeight i (-1) j) 0 (fun y => Du y j) x

/-- The weak second derivatives of the odd reflection. The row `k = i` is the reflected gradient of
the even function `∂_i u`; for `k ≠ i` the entry `j = i` is `∂_k ∂_i` (symmetry), and the entries
`j ≠ i` are odd reflections. -/
def oddReflectionHessian (i : Fin d) (D2u : Fin d → Vec d → Vec d) (k : Fin d) (x : Vec d) :
    Vec d := fun j =>
  if k = i then higherOrderReflectionGradient i 1 0 (D2u i) x j
  else if j = i then higherOrderReflectionGradient i 1 0 (D2u i) x k
  else oddReflectionGradient i (D2u k) x j

theorem oddReflectionGradient_self (Du : Vec d → Vec d) :
    (fun x => oddReflectionGradient i Du x i) = higherOrderReflection i 1 0 fun y => Du y i := by
  funext x
  simp [oddReflectionGradient, reflectionWeight]

theorem oddReflectionGradient_of_ne (Du : Vec d → Vec d) {k : Fin d} (hk : k ≠ i) :
    (fun x => oddReflectionGradient i Du x k) = higherOrderReflection i (-1) 0 fun y => Du y k := by
  funext x
  simp [oddReflectionGradient, reflectionWeight, hk]

/-- **First order**: `w ∈ H¹₀(B⁺)` gives the odd reflection in `H¹(B_R(z))`. -/
theorem isW1p_ball_oddReflection {z : Vec d} (hz : z i = 0) {R : ℝ} {w : Vec d → ℝ}
    {Dw : Vec d → Vec d} (hw0 : H01 (ball z R ∩ {x | 0 < x i}) w Dw)
    (hw : IsW1p (ball z R ∩ {x | 0 < x i}) 2 w Dw) :
    IsW1p (ball z R) 2 (higherOrderReflection i (-1) 0 w) (oddReflectionGradient i Dw) :=
  ⟨memLp_higherOrderReflection hz _ _ hw.1,
    memLp_pi_iff.2 fun j => memLp_higherOrderReflection hz _ _ (hw.2.1.eval j),
    fun j => hasWeakPartialDerivative_oddReflection hz j hw.1 (hw.2.1.eval j) fun _ hχ =>
      integral_upperHalfBall_mul_coordinateDerivative_of_H01 hw0 hχ j⟩

/-- **Second order**: `w ∈ H²(B⁺) ∩ H¹₀(B⁺)` gives the odd reflection in `H²(B_R(z))`. -/
theorem isW2p_ball_oddReflection {z : Vec d} (hz : z i = 0) {R : ℝ} {w : Vec d → ℝ}
    {Dw : Vec d → Vec d} {D2w : Fin d → Vec d → Vec d}
    (hw0 : H01 (ball z R ∩ {x | 0 < x i}) w Dw)
    (hw : IsW2p (ball z R ∩ {x | 0 < x i}) 2 w Dw D2w) :
    IsW2p (ball z R) 2 (higherOrderReflection i (-1) 0 w) (oddReflectionGradient i Dw)
      (oddReflectionHessian i D2w) := by
  have h1 := isW1p_ball_oddReflection hz hw0 hw.1
  have hi : IsW1p (ball z R) 2 (fun x => oddReflectionGradient i Dw x i)
      (higherOrderReflectionGradient i 1 0 (D2w i)) := by
    rw [oddReflectionGradient_self]
    exact isW1p_higherOrderReflection hz (by norm_num) (hw.2 i)
  refine ⟨h1, fun k => ?_⟩
  by_cases hk : k = i
  · have e : oddReflectionHessian i D2w k = higherOrderReflectionGradient i 1 0 (D2w i) := by
      funext x j
      simp [oddReflectionHessian, hk]
    rw [e, hk]
    exact hi
  · have hfk := oddReflectionGradient_of_ne Dw hk
    refine ⟨?_, memLp_pi_iff.2 fun j => ?_, fun j => ?_⟩
    · rw [hfk]
      exact memLp_higherOrderReflection hz _ _ (hw.1.2.1.eval k)
    · by_cases hj : j = i
      · have e : (fun x => oddReflectionHessian i D2w k x j) =
            fun x => higherOrderReflectionGradient i 1 0 (D2w i) x k := by
          funext x
          simp [oddReflectionHessian, hk, hj]
        rw [e]
        exact hi.2.1.eval k
      · have e : (fun x => oddReflectionHessian i D2w k x j) =
            fun x => oddReflectionGradient i (D2w k) x j := by
          funext x
          simp [oddReflectionHessian, hk, hj]
        rw [e]
        exact memLp_higherOrderReflection hz _ _ ((hw.2 k).2.1.eval j)
    · by_cases hj : j = i
      · have e : (fun x => oddReflectionHessian i D2w k x j) =
            fun x => higherOrderReflectionGradient i 1 0 (D2w i) x k := by
          funext x
          simp [oddReflectionHessian, hk, hj]
        rw [e, hj]
        exact HasWeakPartialDerivative.swap (h1.2.2 k) (h1.2.2 i) (hi.2.2 k)
      · have e : (fun x => oddReflectionHessian i D2w k x j) =
            fun x => oddReflectionGradient i (D2w k) x j := by
          funext x
          simp [oddReflectionHessian, hk, hj]
        rw [e, hfk]
        exact hasWeakPartialDerivative_oddReflection hz j (hw.1.2.1.eval k) ((hw.2 k).2.1.eval j)
          fun χ hχ => integral_upperHalfBall_mul_coordinateDerivative (hw.2 k) hχ.1 hχ.2.1
            hχ.2.2 j fun h => absurd h hj

/-- **The odd reflection is in `H²(ℝ^d)`** when `w` vanishes outside a compact subset `K` of the
ball: it vanishes outside `K ∪ σ(K)`, and its derivatives are extended by zero outside the ball. -/
theorem isW2p_univ_oddReflection {z : Vec d} (hz : z i = 0) {R : ℝ} {K : Set (Vec d)}
    (hK : IsCompact K) (hKB : K ⊆ ball z R) {w : Vec d → ℝ} {Dw : Vec d → Vec d}
    {D2w : Fin d → Vec d → Vec d} (hw0 : H01 (ball z R ∩ {x | 0 < x i}) w Dw)
    (hw : IsW2p (ball z R ∩ {x | 0 < x i}) 2 w Dw D2w) (hwK : ∀ x, x ∉ K → w x = 0) :
    IsW2p univ 2 (oddReflection i w) ((ball z R).indicator (oddReflectionGradient i Dw))
      (fun k => (ball z R).indicator (oddReflectionHessian i D2w k)) := by
  have h := (isW2p_ball_oddReflection hz hw0 hw).congr_ae
    (ae_restrict_of_ae (oddReflection_ae_eq w).symm) EventuallyEq.rfl fun _ => EventuallyEq.rfl
  have hK₁ : IsCompact (K ∪ halfSpaceScaling i (-1) '' K) :=
    hK.union (hK.image (halfSpaceScaling i (-1)).continuous)
  have hK₁B : K ∪ halfSpaceScaling i (-1) '' K ⊆ ball z R :=
    union_subset hKB (image_subset_iff.2 fun x hx =>
      halfSpaceScaling_mem_ball (by norm_num) hz (hKB hx))
  refine (IsW2p.univ_of_forall_notMem_eq_zero (isOpen_ball z R) hK₁ hK₁B h fun x hx => ?_).1
  unfold oddReflection
  split_ifs
  · exact hwK x fun h => hx (Or.inl h)
  · rw [hwK _ fun h => hx (Or.inr ⟨_, h, reflection_reflection_kf x⟩), neg_zero]
  · rfl

/-! ## The symmetrized mollifier -/

/-- **The mollifier symmetrized under `σ`**: `(ρ + ρ ∘ σ)/2` with `ρ` the unit kernel. -/
def oddMollifierKernel (i : Fin d) (y : Vec d) : ℝ :=
  2⁻¹ * (PDE.unitConvexApproxKernel y + PDE.unitConvexApproxKernel (halfSpaceScaling i (-1) y))

theorem oddMollifierKernel_reflection (y : Vec d) :
    oddMollifierKernel i (halfSpaceScaling i (-1) y) = oddMollifierKernel i y := by
  unfold oddMollifierKernel
  rw [reflection_reflection_kf]
  ring

theorem isConvexApproxKernel_oddMollifierKernel :
    PDE.IsConvexApproxKernel (oddMollifierKernel (d := d) i) := by
  have hρ := PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)
  have hσc : ContDiff ℝ (⊤ : ℕ∞) fun y => PDE.unitConvexApproxKernel (halfSpaceScaling i (-1) y) :=
    hρ.smooth.comp (halfSpaceScaling i (-1)).contDiff
  have hcσ : HasCompactSupport fun y => PDE.unitConvexApproxKernel (halfSpaceScaling i (-1) y) :=
    hρ.compactSupport.comp_homeomorph (reflectionEquivKf i).toHomeomorph
  have hsupp : Function.support (oddMollifierKernel (d := d) i) ⊆ Metric.closedBall 0 1 := by
    intro y hy
    have hy' : PDE.unitConvexApproxKernel y ≠ 0 ∨
        PDE.unitConvexApproxKernel (halfSpaceScaling i (-1) y) ≠ 0 := by
      by_contra hc
      simp only [not_or, ne_eq, not_not] at hc
      exact hy (by simp [oddMollifierKernel, hc.1, hc.2])
    rcases hy' with h | h
    · exact hρ.support_subset_closedBall (subset_tsupport _ h)
    · have h1 := hρ.support_subset_closedBall (subset_tsupport _ h)
      rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
      calc ‖y‖ = ‖halfSpaceScaling i (-1) (halfSpaceScaling i (-1) y)‖ := by
            rw [reflection_reflection_kf]
        _ ≤ ‖halfSpaceScaling i (-1) y‖ := norm_reflection_le_kf _
        _ ≤ 1 := h1
  have hint0 : ∫ y, PDE.unitConvexApproxKernel (d := d) y = 1 := by
    rw [← hρ.setIntegral_one]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
      image_eq_zero_of_notMem_tsupport hy).symm
  have hI0 : Integrable (PDE.unitConvexApproxKernel (d := d)) :=
    hρ.continuous.integrable_of_hasCompactSupport hρ.compactSupport
  have hIσ : Integrable fun y => PDE.unitConvexApproxKernel (d := d) (halfSpaceScaling i (-1) y) :=
    hσc.continuous.integrable_of_hasCompactSupport hcσ
  refine ⟨contDiff_const.mul (hρ.smooth.add hσc),
    (hρ.compactSupport.add hcσ).mul_left (f := fun _ => (2⁻¹ : ℝ)),
    closure_minimal hsupp Metric.isClosed_closedBall,
    fun y => mul_nonneg (by norm_num) (add_nonneg (hρ.nonneg _) (hρ.nonneg _)), ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
    image_eq_zero_of_notMem_tsupport hy]
  unfold oddMollifierKernel
  rw [integral_const_mul, integral_add hI0 hIσ,
    integral_comp_reflection (i := i) (PDE.unitConvexApproxKernel (d := d)), hint0]
  norm_num

/-- The same kernel property, in the vocabulary of `Homogenization`. -/
theorem isConvexApproxKernel_oddMollifierKernel' :
    Homogenization.IsConvexApproxKernel (oddMollifierKernel (d := d) i) :=
  let h := isConvexApproxKernel_oddMollifierKernel (d := d) (i := i)
  ⟨h.smooth, h.compactSupport, h.support_subset_closedBall, h.nonneg, h.setIntegral_one⟩

theorem scaledOddMollifier_reflection (a : ℝ) (y : Vec d) :
    PDE.scaledConvexApproxKernel (oddMollifierKernel i) a (halfSpaceScaling i (-1) y) =
      PDE.scaledConvexApproxKernel (oddMollifierKernel i) a y := by
  unfold PDE.scaledConvexApproxKernel
  rw [← map_smul, oddMollifierKernel_reflection]

theorem scaledOddMollifier_eq_zero {a : ℝ} (ha : 0 < a) {y : Vec d} (hy : a < ‖y‖) :
    PDE.scaledConvexApproxKernel (oddMollifierKernel i) a y = 0 := by
  have hρ := isConvexApproxKernel_oddMollifierKernel (d := d) (i := i)
  have hn : a⁻¹ • y ∉ tsupport (oddMollifierKernel i) := fun h => by
    have h1 := hρ.support_subset_closedBall h
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg ha.le,
      inv_mul_le_iff₀ ha, mul_one] at h1
    linarith
  simp [PDE.scaledConvexApproxKernel, image_eq_zero_of_notMem_tsupport hn]

/-- **The mollification of an odd function by the symmetrized kernel vanishes on the plane.** -/
theorem convolution_eq_zero_of_odd (a : ℝ) {W : Vec d → ℝ}
    (hW : ∀ v, W (halfSpaceScaling i (-1) v) = -W v) {x : Vec d} (hx : x i = 0) :
    (PDE.scaledConvexApproxKernel (oddMollifierKernel i) a ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      W) x = 0 := by
  rw [convolution_def]
  have h := integral_comp_reflection (i := i) fun y =>
    (ContinuousLinearMap.lsmul ℝ ℝ) (PDE.scaledConvexApproxKernel (oddMollifierKernel i) a y)
      (W (x - y))
  have e : ∀ y, (ContinuousLinearMap.lsmul ℝ ℝ)
      (PDE.scaledConvexApproxKernel (oddMollifierKernel i) a (halfSpaceScaling i (-1) y))
      (W (x - halfSpaceScaling i (-1) y)) =
      -(ContinuousLinearMap.lsmul ℝ ℝ) (PDE.scaledConvexApproxKernel (oddMollifierKernel i) a y)
        (W (x - y)) := by
    intro y
    have hxy : x - halfSpaceScaling i (-1) y = halfSpaceScaling i (-1) (x - y) := by
      rw [map_sub, halfSpaceScaling_of_apply_eq_zero (-1) hx]
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, scaledOddMollifier_reflection, hxy, hW]
    ring
  simp only [e, integral_neg] at h
  linarith

/-! ## Mollification and weak derivatives -/

/-- The derivative of a convolution with a smooth compactly supported kernel is the convolution
with the weak derivative. -/
theorem coordinateDerivative_convolution_of_hasWeakPartialDerivative {Kf u g : Vec d → ℝ}
    (hKc : HasCompactSupport Kf) (hK : ContDiff ℝ (⊤ : ℕ∞) Kf) (hu : LocallyIntegrable u volume)
    {k : Fin d} (hw : HasWeakPartialDerivative univ k u g) :
    coordinateDerivative k (Kf ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) =
      Kf ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g := by
  have hw' : PDE.HasWeakPartialDerivOn univ k u g := fun φ h1 h2 h3 => hw.2.2 φ ⟨h1, h2, h3⟩
  exact PDE.euclideanCoordDeriv_convolution_eq_of_hasWeakPartialDerivOn hKc hK hu hw'

/-! ## The approximation on the half-ball -/

/-- **Smooth approximation on a half-ball, vanishing on the plane** (the flat step).
Let `z_i = 0`, `B⁺ = B_R(z) ∩ {x_i > 0}`, and let `w ∈ H²(B⁺) ∩ H¹₀(B⁺)` vanish outside a compact
set `K ⊆ B_R(z)`. Then there are smooth `ψ_n`, all supported in one compact subset of `B_R(z)` and
vanishing on the plane `{x_i = 0}`, with `ψ_n → w` in `W^{2,2}(B⁺)`. The `ψ_n` are the mollifications
of the odd reflection of `w` by the symmetrized kernel. -/
theorem exists_smooth_approx_halfBall {z : Vec d} (hz : z i = 0) {R : ℝ} {K : Set (Vec d)}
    (hK : IsCompact K) (hKB : K ⊆ ball z R) {w : Vec d → ℝ} {Dw : Vec d → Vec d}
    {D2w : Fin d → Vec d → Vec d} (hw0 : H01 (ball z R ∩ {x | 0 < x i}) w Dw)
    (hw : IsW2p (ball z R ∩ {x | 0 < x i}) 2 w Dw D2w) (hwK : ∀ x, x ∉ K → w x = 0) :
    ∃ (K' : Set (Vec d)) (ψ : ℕ → Vec d → ℝ), IsCompact K' ∧ K' ⊆ ball z R ∧
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧ (∀ n, tsupport (ψ n) ⊆ K') ∧
      (∀ n x, x i = 0 → ψ n x = 0) ∧
      Tendsto (fun n => w2pNorm (ball z R ∩ {x | 0 < x i}) 2 (fun x => ψ n x - w x)
        (fun x => gradient (ψ n) x - Dw x) (fun k x => smoothHess (ψ n) k x - D2w k x))
        atTop (𝓝 0) := by
  set P := ball z R ∩ {x : Vec d | 0 < x i} with hP
  have hPo : IsOpen P := isOpen_upperHalfBall_kf z R
  -- the support of the odd reflection
  set K₁ := K ∪ halfSpaceScaling i (-1) '' K with hK₁
  have hK₁c : IsCompact K₁ := hK.union (hK.image (halfSpaceScaling i (-1)).continuous)
  have hK₁B : K₁ ⊆ ball z R :=
    union_subset hKB (image_subset_iff.2 fun x hx =>
      halfSpaceScaling_mem_ball (by norm_num) hz (hKB hx))
  obtain ⟨δ, hδ, hδB⟩ := hK₁c.exists_cthickening_subset_open (isOpen_ball z R) hK₁B
  set W := oddReflection i w with hWdef
  have hW0 : ∀ x, W x ≠ 0 → x ∈ K₁ := by
    intro x hx
    by_contra hxK
    apply hx
    simp only [hWdef, oddReflection]
    split_ifs
    · exact hwK x fun h => hxK (Or.inl h)
    · rw [hwK _ fun h => hxK (Or.inr ⟨_, h, reflection_reflection_kf x⟩), neg_zero]
    · rfl
  have hWu := isW2p_univ_oddReflection hz hK hKB hw0 hw hwK
  set G := (ball z R).indicator (oddReflectionGradient i Dw) with hG
  set H : Fin d → Vec d → Vec d := fun k => (ball z R).indicator (oddReflectionHessian i D2w k)
    with hH
  have hWm : MemLp W 2 volume := by simpa using hWu.1.1
  have hGm : ∀ k, MemLp (fun x => G x k) 2 volume := fun k => by
    simpa using hWu.1.2.1.eval k
  have hHm : ∀ k j, MemLp (fun x => H k x j) 2 volume := fun k j => by
    simpa using (hWu.2 k).2.1.eval j
  -- the kernels
  set a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) * δ with ha_def
  have ha : ∀ n, 0 < a n := fun n => by positivity
  have haδ : ∀ n, a n ≤ δ := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    exact mul_le_of_le_one_left hδ.le h1
  have hρ := isConvexApproxKernel_oddMollifierKernel (d := d) (i := i)
  set Kn : ℕ → Vec d → ℝ := fun n => PDE.scaledConvexApproxKernel (oddMollifierKernel i) (a n)
    with hKn
  have hKc : ∀ n, HasCompactSupport (Kn n) := fun n =>
    PDE.hasCompactSupport_scaledConvexApproxKernel hρ.compactSupport (ha n)
  have hKs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (Kn n) := fun n =>
    PDE.contDiff_scaledConvexApproxKernel hρ _
  set ψ : ℕ → Vec d → ℝ := fun n => Kn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W with hψ
  have hd1 : ∀ n k, coordinateDerivative k (ψ n) =
      Kn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun x => G x k := fun n k =>
    coordinateDerivative_convolution_of_hasWeakPartialDerivative (hKc n) (hKs n)
      (hWm.locallyIntegrable one_le_two) (hWu.1.2.2 k)
  have hd2 : ∀ n k j, coordinateDerivative j (coordinateDerivative k (ψ n)) =
      Kn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun x => H k x j := fun n k j => by
    rw [hd1 n k]
    exact coordinateDerivative_convolution_of_hasWeakPartialDerivative (hKc n) (hKs n)
      ((hGm k).locallyIntegrable one_le_two) ((hWu.2 k).2.2 j)
  refine ⟨Metric.cthickening δ K₁, ψ, hK₁c.cthickening, hδB, fun n =>
    (hKc n).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hKs n) (hWm.locallyIntegrable one_le_two), fun n => ?_,
    fun n x hx => convolution_eq_zero_of_odd (a n) (oddReflection_reflection w) hx, ?_⟩
  · -- the supports
    refine closure_minimal ?_ Metric.isClosed_cthickening
    refine (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)).trans ?_
    rintro x ⟨y, hy, v, hv, rfl⟩
    have hya : ‖y‖ ≤ a n := by
      by_contra h
      exact hy (scaledOddMollifier_eq_zero (ha n) (not_le.1 h))
    exact Metric.mem_cthickening_of_dist_le (y + v) v δ K₁ (hW0 v hv)
      (by rw [dist_eq_norm, add_sub_cancel_right]; exact hya.trans (haδ n))
  · -- the convergence
    have hrw : ∀ g : Vec d → ℝ, MemLp g 2 volume → Tendsto (fun n => eLpNorm
        (fun x => (Kn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x) 2 volume)
        atTop (𝓝 0) := fun g hg =>
      Homogenization.tendsto_eLpNorm_sub_zero_convolution_scaledConvexApproxKernel
        (isConvexApproxKernel_oddMollifierKernel' (d := d) (i := i)) one_le_two (by norm_num) hg
        hδ tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun n => by positivity)
    have hWP : ∀ x ∈ P, W x = w x := fun x hx => by
      have hxi : 0 < x i := hx.2
      simp only [hWdef, oddReflection, hxi, ↓reduceIte]
    have hGP : ∀ x ∈ P, ∀ k, G x k = Dw x k := fun x hx k => by
      have hxi : 0 < x i := hx.2
      simp only [hG, indicator_of_mem hx.1, oddReflectionGradient, higherOrderReflection,
        hxi, ↓reduceIte]
    have hHP : ∀ k j, ∀ᵐ x ∂(volume.restrict P), H k x j = D2w k x j := by
      intro k j
      filter_upwards [ae_restrict_mem hPo.measurableSet,
        ae_restrict_of_ae (hw.ae_hessian_symm hPo k j)] with x hx hs
      have hxi : 0 < x i := hx.2
      simp only [hH, indicator_of_mem hx.1, oddReflectionHessian]
      by_cases hk : k = i
      · subst hk
        simp only [higherOrderReflectionGradient, higherOrderReflection, hxi, ↓reduceIte]
      · by_cases hj : j = i
        · subst hj
          simp only [hk, higherOrderReflectionGradient, higherOrderReflection, hxi, ↓reduceIte]
          exact (hs hx).symm
        · simp only [hk, hj, oddReflectionGradient, higherOrderReflection, hxi, ↓reduceIte]
    have hle : ∀ n, w2pNorm P 2 (fun x => ψ n x - w x) (fun x => gradient (ψ n) x - Dw x)
        (fun k x => smoothHess (ψ n) k x - D2w k x) ≤
        eLpNorm (fun x => (Kn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) x - W x) 2 volume +
          ∑ k : Fin d, eLpNorm (fun x => (Kn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
            fun y => G y k) x - G x k) 2 volume +
          ∑ k : Fin d, ∑ j : Fin d, eLpNorm (fun x => (Kn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ,
            volume] fun y => H k y j) x - H k x j) 2 volume := by
      intro n
      unfold w2pNorm
      refine add_le_add (add_le_add ?_ (Finset.sum_le_sum fun k _ => ?_))
        (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ?_)
      · refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
        filter_upwards [ae_restrict_mem hPo.measurableSet] with x hx
        rw [hWP x hx]
      · refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
        filter_upwards [ae_restrict_mem hPo.measurableSet] with x hx
        simp only [Pi.sub_apply, gradient]
        rw [hd1 n k, hGP x hx k]
      · refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
        filter_upwards [hHP k j] with x hx
        simp only [Pi.sub_apply, smoothHess]
        rw [hd2 n k j, hx]
    have hsum := ((hrw W hWm).add (tendsto_finsetSum Finset.univ fun k _ => hrw _ (hGm k))).add
      (tendsto_finsetSum Finset.univ fun k _ => tendsto_finsetSum Finset.univ fun j _ =>
        hrw _ (hHm k j))
    simp only [add_zero, Finset.sum_const_zero] at hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le)
      hle

end QSH
