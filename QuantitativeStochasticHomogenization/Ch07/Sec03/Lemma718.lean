import QuantitativeStochasticHomogenization.Ch07.Sec03.Statements
import QuantitativeStochasticHomogenization.Ch07.Sec03.LocalTwoScaleBounds
import QuantitativeStochasticHomogenization.Ch06.Sec03.Lemma613
import QuantitativeStochasticHomogenization.Ch06.Sec03.Lemma614
import QuantitativeStochasticHomogenization.Ch03.Sec04.WeakGradientDilation
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientSigma
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianWeightedEnergy

/-!
# Lemma 7.18: the boundary layer in `L^{p/2}` after a second mollification

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 7, Section 7.3, Lemma 7.18, (7.48), in the deterministic form `lemma_7_18_statement`:
for `p ∈ (2, ∞)`, `q ∈ (p, ∞]`, `α ∈ (0, 1]`, `γ ∈ [0, 1/q]` with `γ < α` and a bounded Lipschitz
domain `U`,
`‖ζ_ε ∗ 1_U |∇T_ε|²‖^{1/2}_{L^{p/2}(U)} ≤ C Z_ε ‖u‖_{W^{1+α,q}(ℝ^d)}`,
with `Z_ε = R^{1/p} ε^α R^{-1/q} X¹_ε + R^{1/p + γ - 1/q} (ε/R X¹_ε + X²_ε)` (`lpBoundaryLayerZ`).

The proof is the print's.

* (7.50): on the open layer `L = {x ∈ U : dist(x, ∂U) < 3R(ε)}` the weak gradient of `T_ε` is
  bounded by `∑_k |∇φ_{e_k}(·/ε)| |ζ_ε ∗ ∂_k u| + ε |φ^ε_{e_k}| |∇(ζ_ε ∗ ∂_k u)|
  + C (ε/R) |φ^ε_{e_k}| |ζ_ε ∗ ∂_k u|` (`euclideanNorm_boundaryLayerTestGradient_le`), and it
  vanishes on `U \ L`; hence `1_U |∇T_ε|² ≤ 3d ∑_k 1_L (…)²` almost everywhere.
* The mollification is monotone and linear on these terms, which are integrable: the correctors
  and the gradients of the correctors are locally square integrable, and `ζ_ε ∗ ∂_k u` and its
  gradient are continuous.
* Each of the `3d` terms is bounded by Lemma 6.9 "with `U = B_ε(z)`" at every centre `z` of the
  layer, Hölder's inequality over the centres with the exponents `q` and `qp/(q-p)` and Jensen's
  inequality for the local norms (`exists_eLpNorm_mollifierConv_indicator_sq_mul_mollifierConv_le`,
  `exists_eLpNorm_mollifierConv_indicator_sq_mul_gradient_le`, with `κ = 1`), the lattice norm of the
  layer being `R^{1/p - 1/q}` times the layer norms `X¹_ε`, `X²_ε` of (6.46) at the exponent `p'` of
  `lpTwoScaleExponent`.

Difference of form (AKM 18451-18487): as in Proposition 7.17, the print integrates the local norms of the
correctors over the centres, and the approved statement measures them by the lattice norms of (6.46), which
forces a comparison of the continuous and the lattice sums (`lintegral_localLatticeMajorant_eq`).
* `‖∂_k u‖_{L^q(L + 3ε □₀)} ≤ C R^γ ‖∂_k u‖_{W^{α,q}}` is Lemma 6.14 with `β = γ`
  (`exists_eLpNorm_cubeThickening_boundaryLayer_le`); for `γ = 0`, in particular for `q = ∞`, it is
  the trivial bound.
-/

open MeasureTheory Filter
open scoped ENNReal Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Local square integrability of the terms -/

private theorem exists_subset_ball_zero_l718 {L : Set (Vec d)} (hLb : Bornology.IsBounded L) :
    ∃ R : ℝ, 0 < R ∧ L ⊆ ball 0 R := by
  obtain ⟨r, hr⟩ := hLb.subset_closedBall (0 : Vec d)
  refine ⟨d * |r| + 1, by positivity, fun x hx => ?_⟩
  have hxr : ‖x‖ ≤ |r| := (mem_closedBall_zero_iff.1 (hr hx)).trans (le_abs_self r)
  have h1 : euclideanNorm x ≤ d * |r| :=
    euclideanNorm_le_card_mul (abs_nonneg r) fun i =>
      (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans hxr
  show euclideanNorm (x - 0) < d * |r| + 1
  rw [sub_zero]
  linarith

private theorem memLp_comp_inv_smul_ball_l718 {E : Type*} [NormedAddCommGroup E] {f : Vec d → E}
    (hf : ∀ R : ℝ, 0 < R → MemLp f 2 (volume.restrict (ball 0 R))) {ε : ℝ} (hε : 0 < ε) {R : ℝ}
    (hR : 0 < R) : MemLp (fun x => f (ε⁻¹ • x)) 2 (volume.restrict (ball 0 R)) := by
  have hsub : ε⁻¹ • ball (0 : Vec d) R ⊆ ball 0 (ε⁻¹ * R) := by
    rintro y ⟨x, hx, rfl⟩
    have hx' : euclideanNorm x < R := by simpa [ball] using hx
    show euclideanNorm (ε⁻¹ • x - 0) < ε⁻¹ * R
    rw [sub_zero, euclideanNorm_smul_of_zero_le _ (inv_nonneg.2 hε.le)]
    exact mul_lt_mul_of_pos_left hx' (inv_pos.2 hε)
  exact MemLp.comp_smul_restrict (inv_pos.2 hε).ne' (measurableSet_ball_zero (d := d) R)
    ((hf (ε⁻¹ * R) (mul_pos (inv_pos.2 hε) hR)).mono_measure (Measure.restrict_mono hsub le_rfl))

private theorem euclideanNorm_unitVector_l718 (i : Fin d) :
    euclideanNorm (unitVector i : Vec d) = 1 := by
  simp [euclideanNorm, euclideanSq, dot, unitVector, Pi.single_apply]

/-- The rescaled correctors are square integrable on bounded sets. -/
theorem memLp_rescaledCorrector_of_isBounded {Λ : ℝ} {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) {L : Set (Vec d)} (hLb : Bornology.IsBounded L) {ε : ℝ}
    (hε : 0 < ε) (k : Fin d) :
    MemLp (rescaledCorrector ε (D.φ (unitVector k))) 2 (volume.restrict L) := by
  obtain ⟨R, hR, hLR⟩ := exists_subset_ball_zero_l718 hLb
  have : IsFiniteMeasure (volume.restrict L) :=
    isFiniteMeasure_restrict.2 hLb.measure_lt_top.ne
  have h := D.corrector_h1 (unitVector k) (euclideanNorm_unitVector_l718 k)
  have h1 : MemLp (fun x => D.φ (unitVector k) (ε⁻¹ • x)) 2 (volume.restrict L) :=
    (memLp_comp_inv_smul_ball_l718 (fun R hR => (h.1 R hR).1) hε hR).mono_measure
      (Measure.restrict_mono hLR le_rfl)
  exact h1.sub (memLp_const _)

/-- The lengths of the rescaled corrector gradients `|∇φ_{e_k}(·/ε)|` are square integrable on
bounded sets. -/
theorem memLp_euclideanNorm_correctorGradient_of_isBounded {Λ : ℝ} {a : CoefficientField d Λ}
    {aBar : Mat d} (D : CorrectorData a aBar) {L : Set (Vec d)} (hLb : Bornology.IsBounded L)
    {ε : ℝ} (hε : 0 < ε) (k : Fin d) :
    MemLp (fun x => euclideanNorm (D.Dφ (unitVector k) (ε⁻¹ • x))) 2 (volume.restrict L) := by
  obtain ⟨R, hR, hLR⟩ := exists_subset_ball_zero_l718 hLb
  have h := D.corrector_h1 (unitVector k) (euclideanNorm_unitVector_l718 k)
  have h1 : MemLp (fun x => D.Dφ (unitVector k) (ε⁻¹ • x)) 2 (volume.restrict L) :=
    (memLp_comp_inv_smul_ball_l718 (fun R hR => (h.1 R hR).2) hε hR).mono_measure
      (Measure.restrict_mono hLR le_rfl)
  refine h1.of_le_mul (c := d)
    (mollifier_continuous_euclideanNorm.comp_aestronglyMeasurable h1.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ euclideanNorm (D.Dφ (unitVector k) (ε⁻¹ • x)) from
    Real.sqrt_nonneg _)]
  exact euclideanNorm_le_card_mul (norm_nonneg _) fun i =>
    (Real.norm_eq_abs (D.Dφ (unitVector k) (ε⁻¹ • x) i) ▸
      norm_le_pi_norm (D.Dφ (unitVector k) (ε⁻¹ • x)) i)

private theorem integrable_indicator_sq_mul_l718 {L : Set (Vec d)} (hLb : Bornology.IsBounded L)
    (hLm : MeasurableSet L) {f g : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict L))
    (hg : Continuous g) : Integrable (L.indicator fun x => (f x * g x) ^ 2) := by
  obtain ⟨C, hC⟩ := hLb.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  have hfg : MemLp (fun x => f x * g x) 2 (volume.restrict L) := by
    refine hf.of_le_mul (c := C) (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hLm] with x hx
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x (subset_closure hx)) (norm_nonneg _)
  exact (integrable_indicator_iff hLm).2 hfg.integrable_sq

/-! ## Monotonicity and linearity of the mollification on the terms -/

private theorem mollifierConv_const_mul_sum_three {ε : ℝ} (hε : 0 < ε) (c c2 c3 : ℝ)
    (h1 h2 h3 : Fin d → Vec d → ℝ) (hi1 : ∀ k, Integrable (h1 k)) (hi2 : ∀ k, Integrable (h2 k))
    (hi3 : ∀ k, Integrable (h3 k)) (x : Vec d) :
    mollifierConv ε (fun y => c * ∑ k, (h1 k y + c2 * h2 k y + c3 * h3 k y)) x =
      c * ∑ k, (mollifierConv ε (h1 k) x + c2 * mollifierConv ε (h2 k) x +
        c3 * mollifierConv ε (h3 k) x) := by
  unfold mollifierConv
  have i1 := fun k => integrable_scaledMollifier_sub_mul hε (x := x) (hi1 k).integrableOn
  have i2 := fun k => integrable_scaledMollifier_sub_mul hε (x := x) (hi2 k).integrableOn
  have i3 := fun k => integrable_scaledMollifier_sub_mul hε (x := x) (hi3 k).integrableOn
  have e : (fun y => scaledMollifier ε (x - y) * (c * ∑ k, (h1 k y + c2 * h2 k y + c3 * h3 k y))) =
      fun y => c * ∑ k, (scaledMollifier ε (x - y) * h1 k y +
        c2 * (scaledMollifier ε (x - y) * h2 k y) + c3 * (scaledMollifier ε (x - y) * h3 k y)) := by
    funext y
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, integral_const_mul, integral_finsetSum (f := fun k y =>
      scaledMollifier ε (x - y) * h1 k y + c2 * (scaledMollifier ε (x - y) * h2 k y) +
        c3 * (scaledMollifier ε (x - y) * h3 k y)) _ fun k _ =>
    ((i1 k).add ((i2 k).const_mul c2)).add ((i3 k).const_mul c3)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_add (f := fun y => scaledMollifier ε (x - y) * h1 k y +
      c2 * (scaledMollifier ε (x - y) * h2 k y))
      (g := fun y => c3 * (scaledMollifier ε (x - y) * h3 k y))
      ((i1 k).add ((i2 k).const_mul c2)) ((i3 k).const_mul c3),
    integral_add (f := fun y => scaledMollifier ε (x - y) * h1 k y)
      (g := fun y => c2 * (scaledMollifier ε (x - y) * h2 k y)) (i1 k) ((i2 k).const_mul c2),
    integral_const_mul, integral_const_mul]

private theorem eLpNorm_const_mul_sum_three_le {t : ℝ≥0∞} (ht : 1 ≤ t) {c c2 c3 : ℝ}
    (hc : 0 ≤ c) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) (m1 m2 m3 : Fin d → Vec d → ℝ) :
    eLpNorm (fun x => c * ∑ k, (m1 k x + c2 * m2 k x + c3 * m3 k x)) t volume ≤
      ENNReal.ofReal c * ∑ k, (eLpNorm (m1 k) t volume +
        ENNReal.ofReal c2 * eLpNorm (m2 k) t volume +
        ENNReal.ofReal c3 * eLpNorm (m3 k) t volume) := by
  have hfun : (fun x => c * ∑ k, (m1 k x + c2 * m2 k x + c3 * m3 k x)) =
      c • ∑ k, (m1 k + c2 • m2 k + c3 • m3 k) := by
    funext x
    simp [Finset.sum_apply]
  rw [hfun, eLpNorm_const_smul, Real.enorm_eq_ofReal hc]
  refine mul_le_mul' le_rfl ((eLpNorm_sum_le ht).trans (Finset.sum_le_sum fun k _ => ?_))
  refine (eLpNorm_add_le ht).trans (add_le_add ((eLpNorm_add_le ht).trans
    (add_le_add le_rfl (le_of_eq ?_))) (le_of_eq ?_))
  · rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hc2]
  · rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hc3]

/-! ## Pointwise algebra -/

private theorem sq_le_three_mul_sum_l718 (a b c : Fin d → ℝ) {β κ S : ℝ} (hS0 : 0 ≤ S)
    (hS : S ≤ ∑ k, (‖a k‖ + β * ‖b k‖ + κ * ‖c k‖)) :
    S ^ 2 ≤ 3 * d * ∑ k, (a k ^ 2 + β ^ 2 * b k ^ 2 + κ ^ 2 * c k ^ 2) := by
  have hcs : (∑ k, (‖a k‖ + β * ‖b k‖ + κ * ‖c k‖)) ^ 2 ≤
      d * ∑ k, (‖a k‖ + β * ‖b k‖ + κ * ‖c k‖) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d)))
      (f := fun k => ‖a k‖ + β * ‖b k‖ + κ * ‖c k‖)
    simpa using this
  have h3 : ∀ k, (‖a k‖ + β * ‖b k‖ + κ * ‖c k‖) ^ 2 ≤
      3 * (a k ^ 2 + β ^ 2 * b k ^ 2 + κ ^ 2 * c k ^ 2) := fun k => by
    have ea : ‖a k‖ ^ 2 = a k ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    have eb : (β * ‖b k‖) ^ 2 = β ^ 2 * b k ^ 2 := by rw [mul_pow, Real.norm_eq_abs, sq_abs]
    have ec : (κ * ‖c k‖) ^ 2 = κ ^ 2 * c k ^ 2 := by rw [mul_pow, Real.norm_eq_abs, sq_abs]
    rw [← ea, ← eb, ← ec]
    nlinarith [sq_nonneg (‖a k‖ - β * ‖b k‖), sq_nonneg (β * ‖b k‖ - κ * ‖c k‖),
      sq_nonneg (‖a k‖ - κ * ‖c k‖)]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc S ^ 2 ≤ (∑ k, (‖a k‖ + β * ‖b k‖ + κ * ‖c k‖)) ^ 2 := pow_le_pow_left₀ hS0 hS 2
    _ ≤ d * ∑ k, (‖a k‖ + β * ‖b k‖ + κ * ‖c k‖) ^ 2 := hcs
    _ ≤ d * ∑ k, 3 * (a k ^ 2 + β ^ 2 * b k ^ 2 + κ ^ 2 * c k ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h3 k) hd0
    _ = _ := by rw [← Finset.mul_sum]; ring

private theorem euclideanSq_eq_sq_l718 (v : Vec d) : euclideanSq v = euclideanNorm v ^ 2 := by
  have h0 : 0 ≤ euclideanSq v := by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact (Real.sq_sqrt h0).symm

private theorem sum_sq_three_le_sq_sum (x y z : Fin d → ℝ≥0∞) :
    ∑ k, (x k ^ 2 + y k ^ 2 + z k ^ 2) ≤ (∑ k, (x k + y k + z k)) ^ 2 := by
  have h1 : ∀ k, x k ^ 2 + y k ^ 2 + z k ^ 2 ≤ (x k + y k + z k) * (x k + y k + z k) :=
    fun k => by
      have hx : x k ≤ x k + y k + z k := le_self_add.trans le_self_add
      have hy : y k ≤ x k + y k + z k := le_add_self.trans le_self_add
      have hz : z k ≤ x k + y k + z k := le_add_self
      calc x k ^ 2 + y k ^ 2 + z k ^ 2 ≤ x k * (x k + y k + z k) + y k * (x k + y k + z k) +
            z k * (x k + y k + z k) := by
            rw [sq, sq, sq]
            exact add_le_add (add_le_add (mul_le_mul' le_rfl hx) (mul_le_mul' le_rfl hy))
              (mul_le_mul' le_rfl hz)
        _ = (x k + y k + z k) * (x k + y k + z k) := by ring
  have h2 : ∀ k, (x k + y k + z k) * (x k + y k + z k) ≤
      (x k + y k + z k) * ∑ j, (x j + y j + z j) := fun k =>
    mul_le_mul' le_rfl (Finset.single_le_sum (f := fun j => x j + y j + z j)
      (fun _ _ => zero_le) (Finset.mem_univ k))
  calc _ ≤ ∑ k, (x k + y k + z k) * ∑ j, (x j + y j + z j) :=
        Finset.sum_le_sum fun k _ => (h1 k).trans (h2 k)
    _ = (∑ k, (x k + y k + z k)) ^ 2 := by rw [← Finset.sum_mul, sq]

/-! ## The lattice norms of the layer at the exponent `qp/(q-p)` -/

/-- The lattice norm of the layer with the exponent `qp/(q-p)` is `R^{1/p - 1/q}` times the
normalized layer norm at the exponent `p'` of `lpTwoScaleExponent`. -/
theorem latticeLqNorm_boundaryLayer_eq_lpTwoScaleExponent {U : Set (Vec d)} {ε p : ℝ} (hp : 2 < p)
    {q : ℝ≥0∞} (hq : ENNReal.ofReal p < q) (hR : 0 < boundaryLayerWidth d ε)
    (A : Vec d → ℝ≥0∞) :
    latticeLqNorm ε (cubeThickening (boundaryLayer U (3 * boundaryLayerWidth d ε)) ε)
        (1 / p - 1 / q.toReal)⁻¹ A =
      ENNReal.ofReal (boundaryLayerWidth d ε ^ (1 / p - 1 / q.toReal)) *
        boundaryLayerLatticeNorm U ε (lpTwoScaleExponent p q) A := by
  unfold boundaryLayerLatticeNorm
  rw [dualExponent_lpTwoScaleExponent hp hq, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _), ← Real.rpow_add hR]
  simp

/-! ## Lemma 7.18 -/


/-- **Lemma 7.18** (7.48), deterministic form.

Difference of form (lc-chk3, 8 Dec, ra24 F-a; AKM 18451-18487): the norm on the layer is passed to `ζ_ε∗(1_L ·)` on
`ℝ^d` with `κ = 1`, and Lemma 6.9 is applied on `B_ε(z) ∩ L` at every centre; for centres in the layer this is the
printed `U = B_ε(z)`; the extra centres only enlarge the right side. -/
theorem lemma_7_18 : lemma_7_18_statement := by
  intro d p α γ q hd hp hq hα0 hα1 hγ0 hγq hγα U hU hb
  have : NeZero d := ⟨by omega⟩
  have hd0 : 0 < d := by omega
  have hp0 : 0 < p := by linarith
  have hq2 : 2 < q := by
    have h2 : (2 : ℝ≥0∞) < ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_ofNat 2]
      exact (ENNReal.ofReal_lt_ofReal_iff hp0).2 hp
    exact h2.trans hq
  have hq1 : 1 ≤ q := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hq2.le
  have hsqnn : ∀ v : Vec d, 0 ≤ euclideanSq v := fun v => by
    rw [euclideanSq_eq_sq_l718]
    exact sq_nonneg _
  -- the constants
  obtain ⟨C1, hC1, hT1⟩ := exists_eLpNorm_mollifierConv_indicator_sq_mul_mollifierConv_le hd0 hp hq
    (κ := 1) le_rfl
  obtain ⟨C2, hC2, hT2⟩ :=
    exists_eLpNorm_mollifierConv_indicator_sq_mul_gradient_le hd0 hp hq hα0.le hα1
      (κ := 1) le_rfl
  obtain ⟨CL, hCL, hL14⟩ := exists_eLpNorm_cubeThickening_boundaryLayer_le lemma_6_14 hU hb hq2
    hα0 hα1 hγ0 hγq hγα
  obtain ⟨Cη, hCη, hCηb⟩ := exists_abs_coordinateDerivative_boundaryLayerCutoff_le (d := d)
  have hK0 : 0 ≤ (d : ℝ) * Cη * C1 * CL := by positivity
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = C1 * CL + C2 + d * Cη * C1 * CL := ⟨_, rfl⟩
  have hM : 0 < M := by rw [hM_def]; positivity
  refine ⟨(3 * d) ^ (1 / 2 : ℝ) * M,
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) hM, ?_⟩
  intro Λ a aBar D ε hε hε2 u Du D2u hu hD2u DT hDT
  have hR := boundaryLayerWidth_pos (d := d) hε hε2
  have hlat : ∀ A : Vec d → ℝ≥0∞,
      latticeLqNorm ε (cubeThickening (boundaryLayer U (3 * boundaryLayerWidth d ε)) ε)
        (1 / p - 1 / q.toReal)⁻¹ A =
      ENNReal.ofReal (boundaryLayerWidth d ε ^ (1 / p - 1 / q.toReal)) *
        boundaryLayerLatticeNorm U ε (lpTwoScaleExponent p q) A := fun A =>
    latticeLqNorm_boundaryLayer_eq_lpTwoScaleExponent hp hq hR A
  have hUo : IsOpen U := hU.1
  have hUm : MeasurableSet U := hUo.measurableSet
  set R := boundaryLayerWidth d ε with hR_def
  set L := boundaryLayer U (3 * R) with hL_def
  have hLo : IsOpen L := isOpen_boundaryLayer hUo _
  have hLm : MeasurableSet L := hLo.measurableSet
  have hLb : Bornology.IsBounded L := hb.subset fun x hx => hx.1
  -- the weak gradient of `T_ε`
  have hG := hasWeakGradient_boundaryLayerTest_of_isW1p hUm D hε hε2 hq2.le hu
  have hae : DT =ᵐ[volume.restrict U] boundaryLayerTestGradient U ε u Du D.φ D.Dφ :=
    hasWeakGradient_ae_eq_of_isOpen hUo hDT (hG.mono (Set.subset_univ U))
  -- the data
  have hDuMem : MemLp Du q volume := by
    have h := hu.2.1
    rwa [Measure.restrict_univ] at h
  have hDuk : ∀ k, MemLp (fun x => Du x k) q volume := fun k =>
    hDuMem.of_le ((continuous_apply k).comp_aestronglyMeasurable hDuMem.aestronglyMeasurable)
      (Eventually.of_forall fun x => norm_le_pi_norm (Du x) k)
  have hDwk : ∀ k, α = 1 → HasWeakGradient Set.univ (fun x => Du x k) (D2u k) :=
    fun k h => (hD2u h k).2.2
  have hmc : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (mollifierConv ε fun y => Du y k) := fun k =>
    contDiff_mollifierConv hε ((hDuk k).locallyIntegrable hq1)
  have hHc : ∀ k, Continuous fun x =>
      euclideanNorm (gradient (mollifierConv ε fun y => Du y k) x) := fun k =>
    mollifier_continuous_euclideanNorm.comp
      (continuous_pi fun j => (contDiff_coordinateDerivative_top (hmc k) j).continuous)
  obtain ⟨s, hs⟩ : ∃ s, s = sobolevOnePlusNorm α q u Du D2u := ⟨_, rfl⟩
  have hsemk : ∀ k, sobolevSeminorm α q Set.univ (fun x => Du x k) (D2u k) ≤ s := fun k => by
    rw [hs, sobolevOnePlusNorm]
    exact (Finset.single_le_sum
      (f := fun k => sobolevSeminorm α q Set.univ (fun x => Du x k) (D2u k))
      (fun _ _ => zero_le) (Finset.mem_univ k)).trans le_add_self
  have hNk : ∀ k, eLpNorm (fun x => Du x k) q volume +
      sobolevSeminorm α q Set.univ (fun x => Du x k) (D2u k) ≤ s := fun k => by
    rw [hs, sobolevOnePlusNorm]
    have h1 := Finset.single_le_sum (f := fun k => eLpNorm (fun x => Du x k) q volume)
      (fun _ _ => zero_le) (Finset.mem_univ k)
    have h2 := Finset.single_le_sum
      (f := fun k => sobolevSeminorm α q Set.univ (fun x => Du x k) (D2u k))
      (fun _ _ => zero_le) (Finset.mem_univ k)
    refine (add_le_add h1 h2).trans ?_
    gcongr
    exact le_add_self
  -- `‖∂_k u‖_{L^q(L + 3ε □₀)} ≤ C R^γ ‖u‖` (Lemma 6.14) and the seminorm on `L + 3ε □₀`
  have hgq : ∀ k, eLpNorm (fun x => Du x k) q (volume.restrict (cubeThickening L (3 * ε))) ≤
      ENNReal.ofReal (CL * R ^ γ) * s := fun k =>
    (hL14 ε hε hε2 _ (D2u k) (hDuk k) (hDwk k)).trans (mul_le_mul' le_rfl (hNk k))
  have hsq : ∀ k, sobolevSeminorm α q (cubeThickening L (3 * ε)) (fun x => Du x k) (D2u k) ≤ s :=
    fun k => (sobolevSeminorm_mono (Set.subset_univ _) _ _).trans (hsemk k)
  -- the layer norms
  obtain ⟨A, hA⟩ : ∃ A : Fin d → ℝ≥0∞, ∀ k, A k = boundaryLayerLatticeNorm U ε
      (lpTwoScaleExponent p q) (cubeMeanL2 ε (rescaledCorrector ε (D.φ (unitVector k)))) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin d → ℝ≥0∞, ∀ k, B k = boundaryLayerLatticeNorm U ε
      (lpTwoScaleExponent p q)
      (cubeMeanL2 ε fun x => euclideanNorm (D.Dφ (unitVector k) (ε⁻¹ • x))) := ⟨_, fun _ => rfl⟩
  have hX1 : boundaryLayerCorrectorX U ε (lpTwoScaleExponent p q) D.φ = ∑ k, A k := by
    simp only [boundaryLayerCorrectorX, hA]
  have hX2 : boundaryLayerCorrectorGradX U ε (lpTwoScaleExponent p q) D.Dφ = ∑ k, B k := by
    simp only [boundaryLayerCorrectorGradX, hB]
  -- the three terms and their bounds
  set h1 : Fin d → Vec d → ℝ := fun k => L.indicator fun x =>
    (boundaryLayerGradTerm ε D.Dφ Du k x) ^ 2 with hh1_def
  set h2 : Fin d → Vec d → ℝ := fun k => L.indicator fun x =>
    (boundaryLayerHessTerm ε D.φ Du k x) ^ 2 with hh2_def
  set h3 : Fin d → Vec d → ℝ := fun k => L.indicator fun x =>
    (boundaryLayerPotTerm ε D.φ Du k x) ^ 2 with hh3_def
  have hi1 : ∀ k, Integrable (h1 k) := fun k =>
    integrable_indicator_sq_mul_l718 hLb hLm
      (memLp_euclideanNorm_correctorGradient_of_isBounded D hLb hε k) (hmc k).continuous
  have hi2 : ∀ k, Integrable (h2 k) := fun k =>
    integrable_indicator_sq_mul_l718 hLb hLm (memLp_rescaledCorrector_of_isBounded D hLb hε k)
      (hHc k)
  have hi3 : ∀ k, Integrable (h3 k) := fun k =>
    integrable_indicator_sq_mul_l718 hLb hLm (memLp_rescaledCorrector_of_isBounded D hLb hε k)
      (hmc k).continuous
  set t : ℝ≥0∞ := ENNReal.ofReal (p / 2) with ht_def
  have ht1 : 1 ≤ t := by
    rw [ht_def, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have e1 : ∀ k, eLpNorm (mollifierConv ε (h1 k)) t volume ≤
      (ENNReal.ofReal C1 * (ENNReal.ofReal (R ^ (1 / p - 1 / q.toReal)) * B k) *
        (ENNReal.ofReal (CL * R ^ γ) * s)) ^ 2 := fun k => by
    have h := hT1 L hLo hLb ε hε (fun x => euclideanNorm (D.Dφ (unitVector k) (ε⁻¹ • x)))
      (fun y => Du y k)
    rw [hlat, ← hB k] at h
    refine h.trans ?_
    gcongr
    exact hgq k
  have e2 : ∀ k, eLpNorm (mollifierConv ε (h2 k)) t volume ≤
      (ENNReal.ofReal (C2 * ε ^ (α - 1)) *
        (ENNReal.ofReal (R ^ (1 / p - 1 / q.toReal)) * A k) * s) ^ 2 := fun k => by
    have h := hT2 L hLo hLb ε hε (rescaledCorrector ε (D.φ (unitVector k))) (fun y => Du y k)
      (D2u k) ((hDuk k).mono_measure Measure.restrict_le_self)
      (fun hα => (hDwk k hα).mono (Set.subset_univ _))
    rw [hlat, ← hA k] at h
    refine h.trans ?_
    gcongr
    exact hsq k
  have e3 : ∀ k, eLpNorm (mollifierConv ε (h3 k)) t volume ≤
      (ENNReal.ofReal C1 * (ENNReal.ofReal (R ^ (1 / p - 1 / q.toReal)) * A k) *
        (ENNReal.ofReal (CL * R ^ γ) * s)) ^ 2 := fun k => by
    have h := hT1 L hLo hLb ε hε (rescaledCorrector ε (D.φ (unitVector k))) (fun y => Du y k)
    rw [hlat, ← hA k] at h
    refine h.trans ?_
    gcongr
    exact hgq k
  -- (7.50), squared: `1_U |∇T_ε|² ≤ 3d ∑_k 1_L (…)²` almost everywhere
  obtain ⟨κ, hκ_def⟩ : ∃ κ : ℝ, κ = d * (Cη / R) * ε := ⟨_, rfl⟩
  have hκ : 0 ≤ κ := by rw [hκ_def]; positivity
  set F : Vec d → ℝ := fun y => 3 * d * ∑ k, (h1 k y + ε ^ 2 * h2 k y + κ ^ 2 * h3 k y)
    with hF_def
  have hF0 : ∀ y, 0 ≤ F y := fun y => by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
    have a1 : 0 ≤ h1 k y := Set.indicator_nonneg (fun _ _ => sq_nonneg _) y
    have a2 : 0 ≤ h2 k y := Set.indicator_nonneg (fun _ _ => sq_nonneg _) y
    have a3 : 0 ≤ h3 k y := Set.indicator_nonneg (fun _ _ => sq_nonneg _) y
    exact add_nonneg (add_nonneg a1 (mul_nonneg (sq_nonneg _) a2)) (mul_nonneg (sq_nonneg _) a3)
  have hpt : ∀ᵐ y ∂(volume : Measure (Vec d)), indicatorSqNorm U DT y ≤ F y := by
    filter_upwards [(ae_restrict_iff' hUm).1 hae] with y hy
    by_cases hyU : y ∈ U
    · simp only [indicatorSqNorm, Set.indicator_of_mem hyU]
      rw [hy hyU, euclideanSq_eq_sq_l718]
      by_cases hyL : y ∈ L
      · have hbd := euclideanNorm_boundaryLayerTestGradient_le D hε
          (Cη := Cη / R) (div_nonneg hCη.le hR.le) (fun k y => hCηb U hUm _ hR k y)
          (boundaryLayerCutoff_nonneg hR) (boundaryLayerCutoff_le_one hUm hR) u Du y
        rw [← hκ_def] at hbd
        have := sq_le_three_mul_sum_l718 (fun k => boundaryLayerGradTerm ε D.Dφ Du k y)
          (fun k => boundaryLayerHessTerm ε D.φ Du k y)
          (fun k => boundaryLayerPotTerm ε D.φ Du k y) (Real.sqrt_nonneg _) hbd
        rw [hF_def]
        simp only [hh1_def, hh2_def, hh3_def, Set.indicator_of_mem hyL]
        exact this
      · have hx : 3 * R ≤ Metric.infDist y Uᶜ := by
          by_contra h
          exact hyL ⟨hyU, not_le.1 h⟩
        rw [boundaryLayerTestGradient_eq_zero_of_le_infDist hR D.φ D.Dφ u Du hx]
        have h0 : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
        rw [h0]
        simpa using hF0 y
    · simp only [indicatorSqNorm, Set.indicator_of_notMem hyU]
      exact hF0 y
  -- the mollification
  have hGm : AEStronglyMeasurable
      (indicatorSqNorm U (boundaryLayerTestGradient U ε u Du D.φ D.Dφ)) volume := by
    have hc : ∀ i, AEStronglyMeasurable
        (fun x => boundaryLayerTestGradient U ε u Du D.φ D.Dφ x i) volume := fun i =>
      (locallyIntegrableOn_univ.1 (hG i).2.1).aestronglyMeasurable
    have hsq : AEStronglyMeasurable
        (fun x => euclideanSq (boundaryLayerTestGradient U ε u Du D.φ D.Dφ x)) volume := by
      unfold euclideanSq dot
      exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hc i).mul (hc i)
    exact hsq.indicator hUm
  have hDTm : AEStronglyMeasurable (indicatorSqNorm U DT) volume := by
    refine hGm.congr ?_
    filter_upwards [(ae_restrict_iff' hUm).1 hae] with y hy
    by_cases hyU : y ∈ U
    · simp only [indicatorSqNorm, Set.indicator_of_mem hyU, hy hyU]
    · simp only [indicatorSqNorm, Set.indicator_of_notMem hyU]
  have hFi : Integrable F :=
    (integrable_finsetSum _ fun k _ =>
      ((hi1 k).add ((hi2 k).const_mul _)).add ((hi3 k).const_mul _)).const_mul _
  have hmono : ∀ x, ‖mollifierConv ε (indicatorSqNorm U DT) x‖ ≤ mollifierConv ε F x := by
    intro x
    have hnn : ∀ y, 0 ≤ scaledMollifier ε (x - y) * indicatorSqNorm U DT y := fun y =>
      mul_nonneg (scaledMollifier_nonneg hε _)
        (Set.indicator_nonneg (fun z _ => hsqnn (DT z)) y)
    show ‖∫ y, scaledMollifier ε (x - y) * indicatorSqNorm U DT y‖ ≤
      ∫ y, scaledMollifier ε (x - y) * F y
    rw [Real.norm_of_nonneg (integral_nonneg hnn)]
    refine integral_mono_of_nonneg (Eventually.of_forall hnn)
      (integrable_scaledMollifier_sub_mul hε hFi.integrableOn) ?_
    filter_upwards [hpt] with y hy
    exact mul_le_mul_of_nonneg_left hy (scaledMollifier_nonneg hε _)
  have hlin : mollifierConv ε F = fun x => 3 * d * ∑ k, (mollifierConv ε (h1 k) x +
      ε ^ 2 * mollifierConv ε (h2 k) x + κ ^ 2 * mollifierConv ε (h3 k) x) := by
    funext x
    exact mollifierConv_const_mul_sum_three hε (3 * d) (ε ^ 2) (κ ^ 2) h1 h2 h3 hi1 hi2 hi3 x
  -- the `L^{p/2}` bound
  obtain ⟨x1, hx1⟩ : ∃ x1 : Fin d → ℝ≥0∞, ∀ k, x1 k = ENNReal.ofReal C1 *
      (ENNReal.ofReal (R ^ (1 / p - 1 / q.toReal)) * B k) * (ENNReal.ofReal (CL * R ^ γ) * s) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ y1 : Fin d → ℝ≥0∞, ∀ k, y1 k = ENNReal.ofReal ε *
      (ENNReal.ofReal (C2 * ε ^ (α - 1)) * (ENNReal.ofReal (R ^ (1 / p - 1 / q.toReal)) * A k) *
        s) := ⟨_, fun _ => rfl⟩
  obtain ⟨z1, hz1⟩ : ∃ z1 : Fin d → ℝ≥0∞, ∀ k, z1 k = ENNReal.ofReal κ * (ENNReal.ofReal C1 *
      (ENNReal.ofReal (R ^ (1 / p - 1 / q.toReal)) * A k) * (ENNReal.ofReal (CL * R ^ γ) * s)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ≥0∞, W = ∑ k, (x1 k + y1 k + z1 k) := ⟨_, rfl⟩
  have hmain : eLpNorm (mollifierConv ε (indicatorSqNorm U DT)) t (volume.restrict U) ≤
      ENNReal.ofReal (3 * d) * W ^ 2 := by
    calc _ ≤ eLpNorm (mollifierConv ε (indicatorSqNorm U DT)) t volume :=
          eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ eLpNorm (mollifierConv ε F) t volume :=
          eLpNorm_mono_real (aestronglyMeasurable_mollifierConv_of_aestronglyMeasurable hDTm) hmono
      _ ≤ ENNReal.ofReal (3 * d) * ∑ k, (eLpNorm (mollifierConv ε (h1 k)) t volume +
          ENNReal.ofReal (ε ^ 2) * eLpNorm (mollifierConv ε (h2 k)) t volume +
          ENNReal.ofReal (κ ^ 2) * eLpNorm (mollifierConv ε (h3 k)) t volume) := by
          rw [hlin]
          exact eLpNorm_const_mul_sum_three_le ht1 (by positivity) (sq_nonneg _) (sq_nonneg _)
            (fun k => mollifierConv ε (h1 k)) (fun k => mollifierConv ε (h2 k))
            (fun k => mollifierConv ε (h3 k))
      _ ≤ ENNReal.ofReal (3 * d) * ∑ k, (x1 k ^ 2 + y1 k ^ 2 + z1 k ^ 2) := by
          refine mul_le_mul' le_rfl (Finset.sum_le_sum fun k _ => ?_)
          have ey : ENNReal.ofReal (ε ^ 2) * (ENNReal.ofReal (C2 * ε ^ (α - 1)) *
              (ENNReal.ofReal (R ^ (1 / p - 1 / q.toReal)) * A k) * s) ^ 2 = y1 k ^ 2 := by
            rw [hy1 k, ENNReal.ofReal_pow hε.le, ← mul_pow]
          have ez : ENNReal.ofReal (κ ^ 2) * (ENNReal.ofReal C1 *
              (ENNReal.ofReal (R ^ (1 / p - 1 / q.toReal)) * A k) *
              (ENNReal.ofReal (CL * R ^ γ) * s)) ^ 2 = z1 k ^ 2 := by
            rw [hz1 k, ENNReal.ofReal_pow hκ, ← mul_pow]
          rw [hx1 k, ← ey, ← ez]
          exact add_le_add (add_le_add (e1 k) (mul_le_mul' le_rfl (e2 k)))
            (mul_le_mul' le_rfl (e3 k))
      _ ≤ ENNReal.ofReal (3 * d) * W ^ 2 := by
          rw [hW]
          exact mul_le_mul' le_rfl (sum_sq_three_le_sq_sum x1 y1 z1)
  -- the algebra of the exponents
  obtain ⟨P1, hP1⟩ : ∃ P1 : ℝ, P1 = R ^ (1 / p) * ε ^ α * R ^ (-(1 / q.toReal)) := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ P2 : ℝ, P2 = R ^ (1 / p + γ - 1 / q.toReal) := ⟨_, rfl⟩
  have hRθ : 0 ≤ R ^ (1 / p - 1 / q.toReal) := Real.rpow_nonneg hR.le _
  have hQ : 0 ≤ ε / R := div_nonneg hε.le hR.le
  have hθγ : R ^ (1 / p - 1 / q.toReal) * R ^ γ = P2 := by
    rw [hP2, ← Real.rpow_add hR]
    congr 1
    ring
  have hεα : ε * ε ^ (α - 1) = ε ^ α := by
    rw [Real.rpow_sub_one hε.ne']
    field_simp
  have hyr : ε * (C2 * ε ^ (α - 1) * R ^ (1 / p - 1 / q.toReal)) = C2 * P1 := by
    rw [hP1, sub_eq_add_neg (1 / p), Real.rpow_add hR, ← hεα]
    ring
  have hzr : κ * (C1 * R ^ (1 / p - 1 / q.toReal) * (CL * R ^ γ)) =
      d * Cη * C1 * CL * (ε / R) * P2 := by
    rw [← hθγ, hκ_def]
    simp only [div_eq_mul_inv]
    ring
  have ex : ∀ k, x1 k = ENNReal.ofReal (C1 * CL) * ENNReal.ofReal P2 * B k * s := fun k => by
    rw [hx1 k, ← hθγ, ENNReal.ofReal_mul hRθ, ENNReal.ofReal_mul hC1.le,
      ENNReal.ofReal_mul hCL.le]
    ring
  have ey : ∀ k, y1 k = ENNReal.ofReal C2 * ENNReal.ofReal P1 * A k * s := fun k => by
    rw [hy1 k, ← ENNReal.ofReal_mul hC2.le, ← hyr, ENNReal.ofReal_mul hε.le,
      ENNReal.ofReal_mul (mul_nonneg hC2.le (Real.rpow_nonneg hε.le _))]
    ring
  have ez : ∀ k, z1 k = ENNReal.ofReal (d * Cη * C1 * CL) * ENNReal.ofReal (ε / R) *
      ENNReal.ofReal P2 * A k * s := fun k => by
    rw [hz1 k, ← ENNReal.ofReal_mul hK0, ← ENNReal.ofReal_mul (mul_nonneg hK0 hQ), ← hzr,
      ENNReal.ofReal_mul hκ, ENNReal.ofReal_mul (mul_nonneg hC1.le hRθ),
      ENNReal.ofReal_mul hC1.le, ENNReal.ofReal_mul hCL.le]
    ring
  have hm1 : ENNReal.ofReal (C1 * CL) ≤ ENNReal.ofReal M :=
    ENNReal.ofReal_le_ofReal (by rw [hM_def]; linarith)
  have hm2 : ENNReal.ofReal C2 ≤ ENNReal.ofReal M :=
    ENNReal.ofReal_le_ofReal (by rw [hM_def]; nlinarith [mul_pos hC1 hCL])
  have hm3 : ENNReal.ofReal (d * Cη * C1 * CL) ≤ ENNReal.ofReal M :=
    ENNReal.ofReal_le_ofReal (by rw [hM_def]; nlinarith [mul_pos hC1 hCL])
  have hWle : W ≤ ENNReal.ofReal M *
      (ENNReal.ofReal P1 * ∑ k, A k + ENNReal.ofReal P2 *
        (ENNReal.ofReal (ε / R) * ∑ k, A k + ∑ k, B k)) * s := by
    calc W ≤ ∑ k, ENNReal.ofReal M * (ENNReal.ofReal P1 * A k + ENNReal.ofReal P2 *
          (ENNReal.ofReal (ε / R) * A k + B k)) * s := by
          rw [hW]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [ex k, ey k, ez k]
          calc _ ≤ ENNReal.ofReal M * ENNReal.ofReal P2 * B k * s +
                ENNReal.ofReal M * ENNReal.ofReal P1 * A k * s +
                ENNReal.ofReal M * ENNReal.ofReal (ε / R) * ENNReal.ofReal P2 * A k * s :=
                add_le_add (add_le_add
                  (mul_le_mul' (mul_le_mul' (mul_le_mul' hm1 le_rfl) le_rfl) le_rfl)
                  (mul_le_mul' (mul_le_mul' (mul_le_mul' hm2 le_rfl) le_rfl) le_rfl))
                  (mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hm3 le_rfl) le_rfl)
                    le_rfl) le_rfl)
            _ = _ := by ring
      _ = _ := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          congr 2
          simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
  -- the square root
  rw [← hs, lpBoundaryLayerZ, lpBoundaryLayerBound, hX1, hX2, ← hR_def, ← hP1, ← hP2]
  calc eLpNorm (mollifierConv ε (indicatorSqNorm U DT)) t (volume.restrict U) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (3 * d) * W ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hmain (by norm_num)
    _ = ENNReal.ofReal ((3 * d) ^ (1 / 2 : ℝ)) * W := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
          ENNReal.ofReal_rpow_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * d)
            (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
    _ ≤ ENNReal.ofReal ((3 * d) ^ (1 / 2 : ℝ)) * (ENNReal.ofReal M *
        (ENNReal.ofReal P1 * ∑ k, A k + ENNReal.ofReal P2 *
          (ENNReal.ofReal (ε / R) * ∑ k, A k + ∑ k, B k)) * s) := mul_le_mul' le_rfl hWle
    _ = _ := by
        rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 3 * d) _)]
        ring

end QSH
