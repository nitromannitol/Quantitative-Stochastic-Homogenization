import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma76Approx
import QuantitativeStochasticHomogenization.Ch07.Sec01.CoarsenedMaximal
import QuantitativeStochasticHomogenization.Ch03.Sec03.BallDirichletField
import QuantitativeStochasticHomogenization.Ch03.Sec04.ZeroBoundaryExtension
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Approx
import QuantitativeStochasticHomogenization.Ch11.Sec04.DivergencePairing
import QuantitativeStochasticHomogenization.Ch11.Sec04.DifferenceEquation

/-!
# Lemma 7.6, Steps 3-4: the replacement `v_r` and the approximation `f_{x,r}`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 7.1, proof of Lemma 7.6, Steps 3 and 4, and the approximations `f_{x,r}` in the form of the
hypotheses of Lemma 7.2 (`lemma_7_2_ball_center`), for the function `f = lemma76F ρ u g` of Step 1
and a ball `B_r(x)` with `ρ(x) < 4r` (the case `ρ(x) ≥ 4r` is Step 2, `lemma76F_le_mul_scalarRms`).

* Step 3, (7.24): `exists_lemma76_replacement`. For a solution `u` of `-∇·(a∇u) = ∇·F` in `B_1` and
  a ball `B_R(x) ⊆ B_1` there is `w ∈ H¹₀(B_R(x))`, extended by zero to `B_1`, such that
  `v = u + w` solves `-∇·(a∇v) = 0` in `B_R(x)` and `‖∇w‖²_{L²(B_1)} ≤ ‖F‖²_{L²(B_R(x))}`
  (testing both equations with `w`).
* (7.25): `ofReal_vectorRms_le_eLpMeanNormOn_lemma76G`. With
  `G = (M_ρ(1_{B_1}|F|²))^{1/2}` (`lemma76G`), `‖F‖_{L̲²(B_{2r}(x))} ≤ 2^d ‖G‖_{L̲²(B_{2r}(x))}` when
  `ρ(x) < 4r`: for `y ∈ B_{2r}(x)`, `ρ(y) < 8r` and `B_{2r}(x) ⊆ B_{8r}(y)`.
* Step 4, (7.22): `exists_lemma76F_replacement_le`,
  `f_{x,r}(y) = (f_v(y) - ‖∇v‖_{L̲²(B_1)}) + ‖∇u‖_{L̲²(B_1)} ≤ C f_u(z) + C Φ` for `y ∈ B_r(x)`,
  `z ∈ B_{2r}(x)`, where `‖∇w‖²_{L²(B_1)} ≤ |B_r| Φ²`; the additive term `‖∇u‖_{L̲²(B_1)}` is at most
  `f_u(z)` for every `z`. The radii `t ≥ r` are compared with the
  ball `B_{t+7r}(z)` (or bounded by Poincaré when `t + 7r > 1/8`), the radii `t ∈ [ρ(y), r)` with
  the radius `r` by the Lipschitz estimate (3.17) for `v` at the centre `y`.
* The approximation: `exists_lemma76_approximation`, `f_{x,r}` as printed (AKM 17720-17724): the
  maximum over the radii of the oscillations of `v = v_r` (the oscillation part
  `f_v - ‖∇v‖_{L̲²(B_1)}` of `f_v`) plus the additive term `‖∇u‖_{L̲²(B_1)}` of `u`, which cancels in
  `f - f_{x,r}` (Step 5). It satisfies
  `‖f_{x,r}‖_{L^∞(B_r(x))} ≤ A ‖G‖_{L̲²(B_{2r}(x))} + A ‖f‖_{L̲²(B_{2r}(x))}` (7.22) and
  `‖f - f_{x,r}‖_{L̲²(B_r(x))} ≤ A ‖G‖_{L̲²(B_{2r}(x))}` (7.23).

The radii of `f` are at most `1/8` (erratum E-d, see `lemma_7_6`). Filled gap in Step 4: the
balls are compared with `B_{t+7r}(z)` (the print writes `B_{t+2r}(z)`), since `z` ranges over
`B_{2r}(x)` and `ρ(z) < 8r`, so that `t + 7r` lies in the range of radii of `f(z)`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Small facts -/

private theorem dot_comm_76r (x y : Vec d) : dot x y = dot y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem dot_le_half_add_76r (x y : Vec d) :
    dot x y ≤ (euclideanSq x + euclideanSq y) / 2 := by
  have h : 0 ≤ euclideanSq (x - y) := euclideanSq_nonneg' _
  have e : euclideanSq (x - y) = euclideanSq x + euclideanSq y - 2 * dot x y := by
    simp only [euclideanSq, dot, Pi.sub_apply]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

private theorem euclideanSq_neg_76r (x : Vec d) : euclideanSq (-x) = euclideanSq x := by
  simp [euclideanSq, dot]

/-- A weak divergence `0` is unchanged when the field is changed off the (measurable) set. -/
private theorem hasWeakDivergence_congr_on_76r {U : Set (Vec d)} (hU : MeasurableSet U)
    {F F' : Vec d → Vec d} (H : HasWeakDivergence U F (fun _ => 0))
    (hF : ∀ x ∈ U, F x = F' x) : HasWeakDivergence U F' (fun _ => 0) := by
  have hae : F =ᵐ[volume.restrict U] F' :=
    (ae_restrict_iff' hU).2 (Filter.Eventually.of_forall hF)
  refine ⟨fun i => (H.1 i).congr (hae.mono fun x hx => congrFun hx i), H.2.1, fun ψ hψ => ?_⟩
  rw [← H.2.2 ψ hψ]
  exact setIntegral_congr_fun hU fun x hx => by simp only [hF x hx]

/-- The `L^∞` normalized norm is bounded by a pointwise bound on the set. -/
private theorem eLpMeanNormOn_top_le_76r {U : Set (Vec d)} (hU : MeasurableSet U) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict U)) {c : ℝ≥0∞} (h : ∀ y ∈ U, ‖f y‖ₑ ≤ c) :
    PDE.eLpMeanNormOn U ⊤ f ≤ c := by
  have hf' : AEStronglyMeasurable f (PDE.normalizedVolumeOn U) := by
    unfold PDE.normalizedVolumeOn PDE.volumeOn
    exact hf.smul_measure _
  have hae : ∀ᵐ y ∂(PDE.normalizedVolumeOn U), ‖f y‖ₑ ≤ c := by
    unfold PDE.normalizedVolumeOn PDE.volumeOn
    exact Measure.ae_smul_measure ((ae_restrict_iff' hU).2 (Filter.Eventually.of_forall h)) _
  unfold PDE.eLpMeanNormOn
  rw [eLpNorm_exponent_top hf']
  exact eLpNormEssSup_le_of_ae_enorm_bound hae

/-- `‖G‖_{L̲²(B_t(y))} ≤ Φ` when `∫_{B_1} |G|² ≤ |B_r| Φ²`, `r ≤ t` and `B_t(y) ⊆ B_1`. -/
private theorem vectorRms_le_of_integral_le_76r {G : Vec d → Vec d}
    (hG : MemLp G 2 (volume.restrict (ball (0 : Vec d) 1))) {x y : Vec d} {r t Φ : ℝ}
    (hr : 0 < r) (hrt : r ≤ t) (hsub : ball y t ⊆ ball (0 : Vec d) 1) (hΦ : 0 ≤ Φ)
    (hint : ∫ p in ball (0 : Vec d) 1, euclideanSq (G p) ≤ volume.real (ball x r) * Φ ^ 2) :
    vectorRms volume (ball y t) G ≤ Φ := by
  have ht : 0 < t := hr.trans_le hrt
  have hVt : 0 < volume.real (ball y t) :=
    ENNReal.toReal_pos (volume_ball_ne_zero' y ht) (volume_ball_ne_top' _ _)
  have hvol : volume.real (ball x r) ≤ volume.real (ball y t) := by
    rw [volume_real_ball_eq_pow_mul x hr, volume_real_ball_eq_pow_mul y ht]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hrt d) measureReal_nonneg
  have h1 : ∫ p in ball y t, euclideanSq (G p) ≤ ∫ p in ball (0 : Vec d) 1, euclideanSq (G p) :=
    setIntegral_mono_set (integrable_dot_of_memLp_two hG hG)
      (Filter.Eventually.of_forall fun p => euclideanSq_nonneg' _) hsub.eventuallyLE
  have h2 : (volume.real (ball y t))⁻¹ * ∫ p in ball y t, euclideanSq (G p) ≤ Φ ^ 2 :=
    calc (volume.real (ball y t))⁻¹ * ∫ p in ball y t, euclideanSq (G p)
        ≤ (volume.real (ball y t))⁻¹ * (volume.real (ball y t) * Φ ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans (hint.trans
            (mul_le_mul_of_nonneg_right hvol (sq_nonneg _)))) (inv_nonneg.2 hVt.le)
      _ = Φ ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hVt.ne', one_mul]
  unfold vectorRms
  rw [setAverage_eq, smul_eq_mul]
  calc Real.sqrt ((volume.real (ball y t))⁻¹ * ∫ p in ball y t, euclideanSq (G p))
      ≤ Real.sqrt (Φ ^ 2) := Real.sqrt_le_sqrt h2
    _ = Φ := Real.sqrt_sq hΦ

/-- **Comparison of oscillations on nested balls**: for `B_t(y) ⊆ B_{t'}(z) ⊆ B_1` with
`t ≤ t' ≤ k t`, `t⁻¹ ‖u - (u)_{B_t(y)}‖ ≤ k^{1 + d/2} t'⁻¹ ‖u - (u)_{B_{t'}(z)}‖`. -/
private theorem scaledOscillation_le_of_ball_subset_76r {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict (ball (0 : Vec d) 1))) {y z : Vec d} {t t' k : ℝ}
    (ht : 0 < t) (htt : t ≤ t') (htk : t' ≤ k * t) (hsub : ball y t ⊆ ball z t')
    (hz1 : ball z t' ⊆ ball (0 : Vec d) 1) :
    scaledOscillation u y t ≤ k * Real.sqrt (k ^ d) * scaledOscillation u z t' := by
  have ht' : 0 < t' := ht.trans_le htt
  have hk : 0 ≤ k := by
    by_contra hk
    have : k * t < 0 := mul_neg_of_neg_of_pos (not_le.1 hk) ht
    linarith
  have hy1 : ball y t ⊆ ball (0 : Vec d) 1 := hsub.trans hz1
  have huz : MemLp u 2 (volume.restrict (ball z t')) :=
    hu.mono_measure (Measure.restrict_mono hz1 le_rfl)
  have huy : MemLp u 2 (volume.restrict (ball y t)) :=
    hu.mono_measure (Measure.restrict_mono hy1 le_rfl)
  have : IsFiniteMeasure (volume.restrict (ball z t')) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' _ _)
  have hκ : volume.real (ball z t') ≤ k ^ d * volume.real (ball y t) := by
    rw [volume_real_ball_eq_pow_mul z ht', volume_real_ball_eq_pow_mul y ht, ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht'.le htk d) measureReal_nonneg
  have step1 := scalarRms_sub_setAverage_le_sub_const (volume_ball_ne_top' y t) huy
    (⨍ v in ball z t', u v)
  have step2 := scalarRms_le_sqrt_mul_of_subset hsub (volume_ball_ne_zero' y ht)
    (volume_ball_ne_top' z t') hκ (pow_nonneg hk d)
    (g := fun w => u w - ⨍ v in ball z t', u v) (huz.sub (memLp_const _)).integrable_sq
  have hSz : scalarRms volume (ball z t') (fun w => u w - ⨍ v in ball z t', u v) =
      t' * scaledOscillation u z t' := by
    unfold scaledOscillation
    rw [mul_inv_cancel_left₀ ht'.ne']
  have hoz0 : 0 ≤ scaledOscillation u z t' := scaledOscillation_nonneg u z ht'.le
  have hratio : t' * t⁻¹ ≤ k := by
    rw [← div_eq_mul_inv, div_le_iff₀ ht]
    exact htk
  calc scaledOscillation u y t
      = t⁻¹ * scalarRms volume (ball y t) (fun w => u w - ⨍ v in ball y t, u v) := rfl
    _ ≤ t⁻¹ * (Real.sqrt (k ^ d) * (t' * scaledOscillation u z t')) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ht.le)
        rw [← hSz]
        exact step1.trans step2
    _ = (t' * t⁻¹) * (Real.sqrt (k ^ d) * scaledOscillation u z t') := by ring
    _ ≤ k * (Real.sqrt (k ^ d) * scaledOscillation u z t') :=
        mul_le_mul_of_nonneg_right hratio (mul_nonneg (Real.sqrt_nonneg _) hoz0)
    _ = k * Real.sqrt (k ^ d) * scaledOscillation u z t' := by ring

/-! ## Step 3, (7.24): the replacement `v_r = u + w` -/

/-- **Step 3, (7.24)**: for a solution `u ∈ H¹(B_1)` of `-∇·(a∇u) = ∇·F` in `B_1` and a ball
`B_R(x) ⊆ B_1`, there is `w ∈ H¹₀(B_R(x))`, extended by zero to `B_1` (so `w ∈ H¹(B_1)` with
weak gradient `∇w`), such that `v = u + w` solves `-∇·(a∇v) = 0` in `B_R(x)`, with
`‖∇w‖²_{L²(B_1)} ≤ ‖F‖²_{L²(B_R(x))}`. The function `v` is the book's `v_r ∈ u + H¹₀(B_R(x))`. -/
theorem exists_lemma76_replacement {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 1 ≤ d) (a : CoefficientField d Λ)
    {u : Vec d → ℝ} {g F : Vec d → Vec d}
    (hsol : IsDivergenceFormSolution a.field (ball (0 : Vec d) 1) u g F)
    {x : Vec d} {R : ℝ} (hR : 0 < R) (hsub : ball x R ⊆ ball (0 : Vec d) 1) :
    ∃ (w : Vec d → ℝ) (gw : Vec d → Vec d), H1 (ball (0 : Vec d) 1) w gw ∧
      HasWeakDivergence (ball x R) (fun y => (a.field y).mulVec (g y + gw y)) (fun _ => 0) ∧
      ∫ y in ball (0 : Vec d) 1, euclideanSq (gw y) ≤ ∫ y in ball x R, euclideanSq (F y) := by
  obtain ⟨hH, hF, hdiv⟩ := hsol
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hBm : MeasurableSet (ball x R) := measurableSet_ball' x R
  have hmono : volume.restrict (ball x R) ≤ volume.restrict (ball (0 : Vec d) 1) :=
    Measure.restrict_mono hsub le_rfl
  have hgR : MemLp g 2 (volume.restrict (ball x R)) := hH.2.1.mono_measure hmono
  have hFR : MemLp F 2 (volume.restrict (ball x R)) :=
    memLp_pi_iff.2 fun i => (hF i).mono_measure hmono
  -- the Dirichlet problem on `B_R(0)` for the translated field, translated back to `B_R(x)`
  have hg0 : MemLp (fun y => g (x + y)) 2 (volume.restrict (ball 0 R)) :=
    MemLp.ball_add (c := x) (z := x) (z' := 0) (add_zero x) hgR
  obtain ⟨w₀, g₀, hH0, hdiv0⟩ := exists_ballDirichlet_field hΛ (by omega) hR (translate x a)
    (F := fun y => g (x + y)) (fun i => hg0.eval i)
  set w : Vec d → ℝ := fun y => w₀ (y + -x)
  set gw : Vec d → Vec d := fun y => g₀ (y + -x)
  have hwR : H01 (ball x R) w gw := by
    rw [← Lemma415Approx.preimage_sub_neg_ball x R] at hH0
    exact H01.comp_add_of_isOpen (isOpen_ball x R) (-x) hH0
  have hsub' : ∀ p ∈ ball x R, p + -x ∈ ball (0 : Vec d) R := fun p hp => by
    rw [← Lemma415Approx.preimage_sub_neg_ball x R]
    show p + -x - -x ∈ ball x R
    rwa [sub_neg_eq_add, neg_add_cancel_right]
  have hdivR : HasWeakDivergence (ball x R) (fun p => (a.field p).mulVec (gw p + g p))
      (fun _ => 0) := by
    have h : HasWeakDivergence (ball x R) (fun p => (a.field (x + (p + -x))).mulVec
        (g₀ (p + -x) + g (x + (p + -x)))) (fun _ => 0) :=
      hasWeakDivergence_comp_add_of_subset (isOpen_ball 0 R) (isOpen_ball x R) hsub' hdiv0
    simp only [show ∀ p : Vec d, x + (p + -x) = p from fun p => by abel] at h
    exact h
  -- the energy bound: test both equations with `w`
  have hgwR : MemLp gw 2 (volume.restrict (ball x R)) := hwR.2.1
  have hA1 : MemLp (fun p => (a.field p).mulVec (gw p + g p)) 2 (volume.restrict (ball x R)) :=
    memLp_pi_iff.2 fun i => memLp_coefficient_mulVec_apply_of_coord hΛ0 a
      (G := fun p => gw p + g p) (fun j => (hgwR.add hgR).eval j) i
  have hA2 : MemLp (fun p => (a.field p).mulVec (g p) + F p) 2 (volume.restrict (ball x R)) :=
    (memLp_pi_iff.2 fun i => memLp_coefficient_mulVec_apply_of_coord hΛ0 a
      (G := g) (fun j => hgR.eval j) i).add hFR
  have I1 := HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 hA1 hdivR hwR
  have I2 := HasWeakDivergence.setIntegral_dot_eq_zero_of_H01 hA2
    (TwoScale.hasWeakDivergence_mono hsub hdiv) hwR
  have hI1 := integrable_dot_of_memLp_two hA1 hgwR
  have hI2 := integrable_dot_of_memLp_two hA2 hgwR
  have hIgw : Integrable (fun p => euclideanSq (gw p)) (volume.restrict (ball x R)) :=
    integrable_dot_of_memLp_two hgwR hgwR
  have hIF : Integrable (fun p => euclideanSq (F p)) (volume.restrict (ball x R)) :=
    integrable_dot_of_memLp_two hFR hFR
  have hpt : ∀ p, euclideanSq (gw p) ≤
      (dot ((a.field p).mulVec (gw p + g p)) (gw p) -
        dot ((a.field p).mulVec (g p) + F p) (gw p)) +
      (euclideanSq (F p) + euclideanSq (gw p)) / 2 := by
    intro p
    have e1 : dot ((a.field p).mulVec (gw p + g p)) (gw p) =
        dot ((a.field p).mulVec (gw p)) (gw p) + dot ((a.field p).mulVec (g p)) (gw p) := by
      simp only [dot, Matrix.mulVec_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have e2 : dot ((a.field p).mulVec (g p) + F p) (gw p) =
        dot ((a.field p).mulVec (g p)) (gw p) + dot (F p) (gw p) := by
      simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hell := (a.elliptic p (gw p)).1
    rw [dot_comm_76r] at hell
    have hy := dot_le_half_add_76r (F p) (gw p)
    rw [e1, e2]
    linarith
  have hJ : Integrable (fun p => dot ((a.field p).mulVec (gw p + g p)) (gw p) -
      dot ((a.field p).mulVec (g p) + F p) (gw p)) (volume.restrict (ball x R)) := hI1.sub hI2
  have hK : Integrable (fun p => (euclideanSq (F p) + euclideanSq (gw p)) / 2)
      (volume.restrict (ball x R)) := (hIF.add hIgw).div_const 2
  have hJK : Integrable (fun p => (dot ((a.field p).mulVec (gw p + g p)) (gw p) -
      dot ((a.field p).mulVec (g p) + F p) (gw p)) +
      (euclideanSq (F p) + euclideanSq (gw p)) / 2) (volume.restrict (ball x R)) := hJ.add hK
  have hmain := integral_mono hIgw hJK hpt
  rw [integral_add hJ hK, integral_sub hI1 hI2, I1, I2, integral_div, integral_add hIF hIgw]
    at hmain
  have hE : ∫ p in ball x R, euclideanSq (gw p) ≤ ∫ p in ball x R, euclideanSq (F p) := by
    linarith
  -- the extension by zero
  have hext : H01 (ball (0 : Vec d) 1) ((ball x R).indicator w) ((ball x R).indicator gw) :=
    hwR.zero_extend (isOpen_ball x R) (isOpen_ball 0 1) (isBounded_ball 0 1) hsub
  refine ⟨(ball x R).indicator w, (ball x R).indicator gw, hext.h1, ?_, ?_⟩
  · refine hasWeakDivergence_congr_on_76r hBm hdivR fun p hp => ?_
    show (a.field p).mulVec (gw p + g p) = (a.field p).mulVec (g p + (ball x R).indicator gw p)
    rw [indicator_of_mem hp, add_comm]
  · have e : (fun y => euclideanSq ((ball x R).indicator gw y)) =
        (ball x R).indicator (fun y => euclideanSq (gw y)) := by
      funext y
      by_cases hy : y ∈ ball x R
      · rw [indicator_of_mem hy, indicator_of_mem hy]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy]
        simp [euclideanSq, dot]
    rw [e, setIntegral_indicator hBm, inter_eq_right.2 hsub]
    exact hE

/-! ## (7.25): the `F`-term by the coarsened maximal function -/

/-- **The function `G` of (7.25)**: `G = (M_ρ(1_{B_1}|F|²))^{1/2}`, the function `g` to which
Lemma 7.2 is applied (with the value `0` where the maximal function is infinite). -/
def lemma76G (ρ : Vec d → ℝ) (F : Vec d → Vec d) (x : Vec d) : ℝ :=
  Real.sqrt (coarsenedMaximalFunction ρ (indicatorSqNorm (ball 0 1) F) x).toReal

/-- `M_ρ f(y) < ∞` for `f` integrable and `ρ(y) > 0`. -/
private theorem coarsenedMaximalFunction_ne_top_76r {ρ f : Vec d → ℝ} (hf : Integrable f volume)
    {y : Vec d} (hρ : 0 < ρ y) : coarsenedMaximalFunction ρ f y ≠ ⊤ := by
  refine ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (volume_ball_ne_zero' y hρ))
      (hasFiniteIntegral_iff_enorm.1 hf.2).ne) ?_
  unfold coarsenedMaximalFunction
  refine iSup₂_le fun s hs => mul_le_mul' (ENNReal.inv_le_inv.2 (measure_mono fun p hp => ?_))
    (setLIntegral_le_lintegral _ _)
  exact lt_trans (show euclideanNorm (p - y) < ρ y from hp) hs.2

/-- **(7.25)**: if `ρ(x) < 4r` (positive, 2-Lipschitz) and `B_{2r}(x) ⊆ B_1`, then
`‖F‖_{L̲²(B_{2r}(x))} ≤ 2^d ‖G‖_{L̲²(B_{2r}(x))}`, `G = (M_ρ(1_{B_1}|F|²))^{1/2}`. -/
theorem ofReal_vectorRms_le_eLpMeanNormOn_lemma76G {ρ : Vec d → ℝ} (hρpos : ∀ x, 0 < ρ x)
    (hρ : ∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) {F : Vec d → Vec d}
    (hF : ∀ i, MemLp (fun y => F y i) 2 (volume.restrict (ball (0 : Vec d) 1)))
    {x : Vec d} {r : ℝ} (hr : 0 < r) (hx : ρ x < 4 * r)
    (hsub : ball x (2 * r) ⊆ ball (0 : Vec d) 1) :
    ENNReal.ofReal (vectorRms volume (ball x (2 * r)) F) ≤
      ENNReal.ofReal (2 ^ d) * PDE.eLpMeanNormOn (ball x (2 * r)) 2 (lemma76G ρ F) := by
  set V := vectorRms volume (ball x (2 * r)) F
  have hV0 : 0 ≤ V := vectorRms_nonneg _ _
  have h2r : 0 < 2 * r := by linarith
  have h8r : 0 < 8 * r := by linarith
  set f := indicatorSqNorm (ball (0 : Vec d) 1) F
  have hfi : Integrable f volume := integrable_indicatorSqNorm hF
  have hf0 : ∀ p, 0 ≤ f p := indicatorSqNorm_nonneg _ F
  have hc : 0 < volume.real (ball (0 : Vec d) 1) :=
    ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' _ _)
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  -- the pointwise lower bound on `B_{2r}(x)`
  have hpt : ∀ y ∈ ball x (2 * r), V / 2 ^ d ≤ lemma76G ρ F y := by
    intro y hy
    have hyx : euclideanNorm (y - x) < 2 * r := hy
    have hρy : ρ y < 8 * r := by
      have := (abs_le.1 (hρ y x)).2
      linarith
    have hball : ball x (2 * r) ⊆ ball y (8 * r) := fun p hp => by
      have hp' : euclideanNorm (p - x) < 2 * r := hp
      show euclideanNorm (p - y) < 8 * r
      have := euclideanNorm_sub_le_via x p y
      linarith
    have hM := average_ball_le_coarsenedMaximalFunction ρ f y h8r hρy
    rw [inv_volume_mul_lintegral_enorm_eq (volume_ball_ne_zero' y h8r)
      (volume_ball_ne_top' y _) hf0 hfi.integrableOn,
      ENNReal.ofReal_le_iff_le_toReal (coarsenedMaximalFunction_ne_top_76r hfi (hρpos y))] at hM
    -- `⨍_{B_{8r}(y)} f ≥ 4^{-d} ⨍_{B_{2r}(x)} f = (V / 2^d)²`
    have hav : ⨍ p in ball x (2 * r), f p = V ^ 2 := setAverage_indicatorSqNorm_eq hsub F
    have hint2 : ∫ p in ball x (2 * r), f p = volume.real (ball x (2 * r)) * V ^ 2 := by
      have hV2 : 0 < volume.real (ball x (2 * r)) :=
        ENNReal.toReal_pos (volume_ball_ne_zero' x h2r) (volume_ball_ne_top' _ _)
      rw [← hav, setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hV2.ne', one_mul]
    have hmono : ∫ p in ball x (2 * r), f p ≤ ∫ p in ball y (8 * r), f p :=
      setIntegral_mono_set hfi.integrableOn (Filter.Eventually.of_forall hf0) hball.eventuallyLE
    have hlow : (V / 2 ^ d) ^ 2 ≤ ⨍ p in ball y (8 * r), f p := by
      rw [setAverage_eq, smul_eq_mul]
      have h8 : (8 * r) ^ d = 2 ^ d * 2 ^ d * (2 * r) ^ d := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        ring
      have hne : 2 ^ d * 2 ^ d * (2 * r) ^ d * volume.real (ball (0 : Vec d) 1) ≠ 0 :=
        (mul_pos (by positivity) hc).ne'
      have key : (V / 2 ^ d) ^ 2 * (2 ^ d * 2 ^ d) = V ^ 2 := by
        rw [div_pow, sq ((2 : ℝ) ^ d), div_mul_cancel₀ _ (mul_ne_zero h2d.ne' h2d.ne')]
      calc (V / 2 ^ d) ^ 2
          = ((8 * r) ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ *
              ((2 * r) ^ d * volume.real (ball (0 : Vec d) 1) * V ^ 2) := by
            rw [h8, eq_comm, inv_mul_eq_iff_eq_mul₀ hne, ← key]
            ring
        _ ≤ (volume.real (ball y (8 * r)))⁻¹ * ∫ p in ball y (8 * r), f p := by
            rw [volume_real_ball_eq_pow_mul y h8r, ← volume_real_ball_eq_pow_mul x h2r,
              ← hint2]
            exact mul_le_mul_of_nonneg_left hmono
              (inv_nonneg.2 (mul_nonneg (pow_nonneg h8r.le d) measureReal_nonneg))
    unfold lemma76G
    exact Real.le_sqrt_of_sq_le (hlow.trans hM)
  have h := ofReal_le_eLpMeanNormOn_two (volume_ball_ne_zero' x h2r) (volume_ball_ne_top' _ _)
    (measurableSet_ball' x _) hpt
  calc ENNReal.ofReal V = ENNReal.ofReal (2 ^ d) * ENNReal.ofReal (V / 2 ^ d) := by
        rw [← ENNReal.ofReal_mul h2d.le, mul_div_cancel₀ _ h2d.ne']
    _ ≤ _ := mul_le_mul' le_rfl h

/-! ## Step 4, (7.22) -/

/-- **Step 4, (7.22)**: let `ρ` be positive, 2-Lipschitz, with the Lipschitz estimate (3.17) above
`ρ` for `a` (constant `CL`), `u, w ∈ H¹(B_1)`, `B_{2r}(x) ⊆ B_{3/4}`, `r ≤ 1/8`, `ρ(x) < 4r`, such
that `v = u + w` solves `-∇·(a∇v) = 0` in `B_{2r}(x)` and `‖∇w‖²_{L²(B_1)} ≤ |B_r| Φ²`. Then the
printed `f_{x,r}(y) = (f_v(y) - ‖∇v‖_{L̲²(B_1)}) + ‖∇u‖_{L̲²(B_1)}` satisfies
`f_{x,r}(y) ≤ C f_u(z) + C Φ` for all `y ∈ B_r(x)` and `z ∈ B_{2r}(x)`, `C = C(d, CL)`; the additive
term is bounded by `‖∇u‖_{L̲²(B_1)} ≤ f_u(z)`. -/
theorem exists_lemma76F_replacement_le {CL : ℝ} (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Vec d → Mat d) (ρ : Vec d → ℝ), (∀ x, 0 < ρ x) →
      (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → LipschitzEstimateAbove a ρ CL →
      ∀ (u w : Vec d → ℝ) (g gw : Vec d → Vec d), H1 (ball (0 : Vec d) 1) u g →
      H1 (ball (0 : Vec d) 1) w gw → ∀ (x : Vec d) (r Φ : ℝ), 0 < r → r ≤ 1 / 8 →
      ρ x < 4 * r → 0 ≤ Φ → ball x (2 * r) ⊆ ball (0 : Vec d) (3 / 4) →
      HasWeakDivergence (ball x (2 * r)) (fun y => (a y).mulVec (g y + gw y)) (fun _ => 0) →
      ∫ y in ball (0 : Vec d) 1, euclideanSq (gw y) ≤ volume.real (ball x r) * Φ ^ 2 →
      ∀ y ∈ ball x r, ∀ z ∈ ball x (2 * r),
        lemma76F ρ (fun p => u p + w p) (fun p => g p + gw p) y -
            vectorRms volume (ball 0 1) (fun p => g p + gw p) + vectorRms volume (ball 0 1) g ≤
          C * lemma76F ρ u g z + C * Φ := by
  refine ⟨(CL + 1) * (8 * Real.sqrt (8 ^ d) + (2 ^ d * 2) * (Real.sqrt ((1 / 64 : ℝ) ^ d))⁻¹) +
    (CL + 1) * (2 ^ d * 2) + 2, by positivity, ?_⟩
  intro a ρ hρpos hρ hLip u w g gw hu hw x r Φ hr hr8 hx hΦ hsub3 hdiv hE y hy z hz
  set K : ℝ := 2 ^ d * 2
  set Q : ℝ := (Real.sqrt ((1 / 64 : ℝ) ^ d))⁻¹
  set K1 : ℝ := 8 * Real.sqrt (8 ^ d) + K * Q
  have hK0 : 0 ≤ K := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hK10 : 0 ≤ K1 := add_nonneg (by positivity) (mul_nonneg hK0 hQ0)
  have hyx : euclideanNorm (y - x) < r := hy
  have hzx : euclideanNorm (z - x) < 2 * r := hz
  have hsub2 : ball x (2 * r) ⊆ ball (0 : Vec d) 1 := fun p hp => by
    have := euclideanNorm_lt_of_mem_ball_zero (hsub3 hp)
    show euclideanNorm (p - 0) < 1
    rw [sub_zero]
    linarith
  have hxr : ball x r ⊆ ball x (2 * r) := fun p hp => by
    have hp' : euclideanNorm (p - x) < r := hp
    show euclideanNorm (p - x) < 2 * r
    linarith
  have hy' : euclideanNorm y < 7 / 8 := by
    have := euclideanNorm_lt_of_mem_ball_zero (hsub3 (hxr hy))
    linarith
  have hz' : euclideanNorm z < 7 / 8 := by
    have := euclideanNorm_lt_of_mem_ball_zero (hsub3 hz)
    linarith
  have hρz : ρ z < 8 * r := by
    have := (abs_le.1 (hρ z x)).2
    linarith
  have hV0 : 0 ≤ vectorRms volume (ball (0 : Vec d) 1) g := vectorRms_nonneg _ _
  have hVf : vectorRms volume (ball 0 1) g ≤ lemma76F ρ u g z := vectorRms_le_lemma76F (hρpos z)
  have hf0 : 0 ≤ lemma76F ρ u g z := hV0.trans hVf
  -- the radii `t ∈ [r, 1/8]`
  have hlarge : ∀ t : ℝ, r ≤ t → t ≤ 1 / 8 →
      scaledOscillation (fun p => u p + w p) y t ≤ K1 * lemma76F ρ u g z + K * Φ := by
    intro t hrt ht8
    have ht : 0 < t := hr.trans_le hrt
    have hyt : ball y t ⊆ ball (0 : Vec d) 1 := ball_subset_ball_one hy' ht8
    have hmono : volume.restrict (ball y t) ≤ volume.restrict (ball (0 : Vec d) 1) :=
      Measure.restrict_mono hyt le_rfl
    have hadd := scaledOscillation_add_le ht (hu.1.mono_measure hmono) (hw.1.mono_measure hmono)
    -- the `w`-part, by Poincaré
    have hwP : scaledOscillation w y t ≤ K * Φ := by
      have hP := scalarRms_sub_average_le_vectorRms y ht (hw.1.mono_measure hmono)
        (hw.2.1.mono_measure hmono) (HasWeakGradient.mono hyt hw.2.2)
      have hV := vectorRms_le_of_integral_le_76r hw.2.1 hr hrt hyt hΦ hE
      have ht0 : t ≠ 0 := ht.ne'
      calc scaledOscillation w y t
          = t⁻¹ * scalarRms volume (ball y t) (fun p => w p - ⨍ q in ball y t, w q) := rfl
        _ ≤ t⁻¹ * (K * t * vectorRms volume (ball y t) gw) :=
            mul_le_mul_of_nonneg_left hP (inv_nonneg.2 ht.le)
        _ = K * vectorRms volume (ball y t) gw := by
            rw [mul_comm K t, mul_assoc, ← mul_assoc t⁻¹, inv_mul_cancel₀ ht0, one_mul]
        _ ≤ K * Φ := mul_le_mul_of_nonneg_left hV hK0
    -- the `u`-part, by comparison with `B_{t+7r}(z)` or by Poincaré
    have huP : scaledOscillation u y t ≤ K1 * lemma76F ρ u g z := by
      by_cases h7 : t + 7 * r ≤ 1 / 8
      · have hsubB : ball y t ⊆ ball z (t + 7 * r) := fun p hp => by
          have hp' : euclideanNorm (p - y) < t := hp
          show euclideanNorm (p - z) < t + 7 * r
          have h1 := euclideanNorm_sub_le_via y p z
          have h2 := euclideanNorm_sub_le_via x z y
          linarith
        have hcmp := scaledOscillation_le_of_ball_subset_76r hu.1 ht (by linarith)
          (by linarith : t + 7 * r ≤ 8 * t) hsubB (ball_subset_ball_one hz' h7)
        have hosc := scaledOscillation_add_le_lemma76F hu hz' (hρpos z)
          ((min_le_left _ _).trans (by linarith)) h7
        have hs8 : 0 ≤ 8 * Real.sqrt ((8 : ℝ) ^ d) := by positivity
        calc scaledOscillation u y t
            ≤ 8 * Real.sqrt (8 ^ d) * scaledOscillation u z (t + 7 * r) := hcmp
          _ ≤ 8 * Real.sqrt (8 ^ d) * lemma76F ρ u g z :=
              mul_le_mul_of_nonneg_left (by linarith) hs8
          _ ≤ K1 * lemma76F ρ u g z := by
              refine mul_le_mul_of_nonneg_right ?_ hf0
              have : 0 ≤ K * Q := mul_nonneg hK0 hQ0
              linarith
      · have ht64 : (1 / 64 : ℝ) ≤ t := by linarith [not_le.1 h7]
        have hP := scaledOscillation_le_poincare hu ht hyt
        have hQt : (Real.sqrt (t ^ d))⁻¹ ≤ Q :=
          inv_anti₀ (Real.sqrt_pos.2 (by positivity))
            (Real.sqrt_le_sqrt (pow_le_pow_left₀ (by norm_num) ht64 d))
        calc scaledOscillation u y t
            ≤ K * ((Real.sqrt (t ^ d))⁻¹ * vectorRms volume (ball 0 1) g) := hP
          _ ≤ K * (Q * lemma76F ρ u g z) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hQt hVf hV0 hQ0) hK0
          _ ≤ K1 * lemma76F ρ u g z := by
              rw [← mul_assoc]
              refine mul_le_mul_of_nonneg_right ?_ hf0
              have : 0 ≤ 8 * Real.sqrt ((8 : ℝ) ^ d) := by positivity
              linarith
    linarith
  -- all radii of the range
  have hB0 : 0 ≤ K1 * lemma76F ρ u g z + K * Φ :=
    add_nonneg (mul_nonneg hK10 hf0) (mul_nonneg hK0 hΦ)
  have hall : ∀ t : ℝ, min (ρ y) (1 / 8) ≤ t → t ≤ 1 / 8 →
      scaledOscillation (fun p => u p + w p) y t ≤
        (CL + 1) * (K1 * lemma76F ρ u g z + K * Φ) := by
    intro t ht1 ht8
    by_cases hrt : r ≤ t
    · exact (hlarge t hrt ht8).trans (le_mul_of_one_le_left hB0 (by linarith))
    · have htr : t < r := not_le.1 hrt
      have ht : 0 < t := lt_of_lt_of_le (lt_min (hρpos y) (by norm_num)) ht1
      have hρyt : ρ y ≤ t := (min_le_iff.1 ht1).resolve_right (not_le.2 (by linarith))
      have hyr : ball y r ⊆ ball x (2 * r) := fun p hp => by
        have hp' : euclideanNorm (p - y) < r := hp
        show euclideanNorm (p - x) < 2 * r
        have := euclideanNorm_sub_le_via y p x
        have h2 := euclideanNorm_sub_comm x y
        linarith
      have hyr1 : ball y r ⊆ ball (0 : Vec d) 1 := hyr.trans hsub2
      have hmono : volume.restrict (ball y r) ≤ volume.restrict (ball (0 : Vec d) 1) :=
        Measure.restrict_mono hyr1 le_rfl
      have hv := hu.add hw
      have hL : 1 / t * scalarRms volume (ball y t)
            (fun q => u q + w q - ⨍ p in ball y t, (u p + w p)) ≤
          CL / r * scalarRms volume (ball y r)
            (fun q => u q + w q - ⨍ p in ball y r, (u p + w p)) :=
        (hLip y r (hρyt.trans htr.le) (fun p => u p + w p) (fun p => g p + gw p)
          (hv.1.mono_measure hmono) (fun i => (hv.2.1.mono_measure hmono).eval i)
          (HasWeakGradient.mono hyr1 hv.2.2) (TwoScale.hasWeakDivergence_mono hyr hdiv)
          t ht hρyt htr.le).1
      have hlr := hlarge r le_rfl hr8
      calc scaledOscillation (fun p => u p + w p) y t
          = 1 / t * scalarRms volume (ball y t)
              (fun q => u q + w q - ⨍ p in ball y t, (u p + w p)) := by
            simp only [scaledOscillation, one_div]
        _ ≤ CL / r * scalarRms volume (ball y r)
              (fun q => u q + w q - ⨍ p in ball y r, (u p + w p)) := hL
        _ = CL * scaledOscillation (fun p => u p + w p) y r := by
            simp only [scaledOscillation]
            ring
        _ ≤ CL * (K1 * lemma76F ρ u g z + K * Φ) := mul_le_mul_of_nonneg_left hlr hCL.le
        _ ≤ (CL + 1) * (K1 * lemma76F ρ u g z + K * Φ) :=
            mul_le_mul_of_nonneg_right (by linarith) hB0
  have hfv := lemma76F_le_of_forall (ρ := ρ) (u := fun p => u p + w p)
    (g := fun p => g p + gw p) (x := y) hall
  -- the additive term `‖∇u‖_{L̲²(B_1)} ≤ f_u(z)`
  have hc1 : (CL + 1) * K1 + 1 ≤ (CL + 1) * K1 + (CL + 1) * K + 2 := by
    have : 0 ≤ (CL + 1) * K := mul_nonneg (by linarith) hK0
    linarith
  have hc2 : (CL + 1) * K + 1 ≤ (CL + 1) * K1 + (CL + 1) * K + 2 := by
    have : 0 ≤ (CL + 1) * K1 := mul_nonneg (by linarith) hK10
    linarith
  calc lemma76F ρ (fun p => u p + w p) (fun p => g p + gw p) y -
        vectorRms volume (ball 0 1) (fun p => g p + gw p) + vectorRms volume (ball 0 1) g
      ≤ (CL + 1) * (K1 * lemma76F ρ u g z + K * Φ) + lemma76F ρ u g z := by linarith
    _ ≤ ((CL + 1) * K1 + 1) * lemma76F ρ u g z + ((CL + 1) * K + 1) * Φ := by
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ CL + 1) hΦ]
    _ ≤ ((CL + 1) * K1 + (CL + 1) * K + 2) * lemma76F ρ u g z +
          ((CL + 1) * K1 + (CL + 1) * K + 2) * Φ :=
        add_le_add (mul_le_mul_of_nonneg_right hc1 hf0) (mul_le_mul_of_nonneg_right hc2 hΦ)

/-! ## The approximation `f_{x,r}` of Lemma 7.2 -/

/-- **The approximations `f_{x,r}` of Lemma 7.6** in the form of the hypotheses (7.6)-(7.7) of
Lemma 7.2 (`lemma_7_2_ball_center`), on a ball `B_r(x)` with `ρ(x) < 4r`, `r ≤ 1/8` and
`B_{2r}(x) ⊆ B_{3/4}`: `f_{x,r} = (f_v - ‖∇v‖_{L̲²(B_1)}) + ‖∇u‖_{L̲²(B_1)}` as printed (AKM
17720-17724), with `v = v_r` of Step 3, satisfies
`‖f_{x,r}‖_{L^∞(B_r(x))} ≤ A ‖G‖_{L̲²(B_{2r}(x))} + A ‖f‖_{L̲²(B_{2r}(x))}` ((7.22) with (7.24),
(7.25)) and `‖f - f_{x,r}‖_{L̲²(B_r(x))} ≤ A ‖G‖_{L̲²(B_{2r}(x))}` ((7.23)), where
`f = lemma76F ρ u g`, `G = lemma76G ρ F` and `A = A(d, Λ, CL)`. -/
theorem exists_lemma76_approximation (hd : 1 ≤ d) {Λ CL : ℝ} (hΛ : 1 ≤ Λ) (hCL : 0 < CL) :
    ∃ A : ℝ, 0 < A ∧ ∀ (a : CoefficientField d Λ) (ρ : Vec d → ℝ), (∀ x, 0 < ρ x) →
      (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → LipschitzEstimateAbove a.field ρ CL →
      ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d),
      IsDivergenceFormSolution a.field (ball (0 : Vec d) 1) u g F →
      ∀ (x : Vec d) (r : ℝ), 0 < r → r ≤ 1 / 8 → ρ x < 4 * r →
      ball x (2 * r) ⊆ ball (0 : Vec d) (3 / 4) →
      ∃ fxr : Vec d → ℝ, MemLp fxr ⊤ (volume.restrict (ball x r)) ∧
        PDE.eLpMeanNormOn (ball x r) ⊤ fxr ≤
          ENNReal.ofReal A * PDE.eLpMeanNormOn (ball x (2 * r)) 2 (lemma76G ρ F) +
            ENNReal.ofReal A * PDE.eLpMeanNormOn (ball x (2 * r)) 2 (lemma76F ρ u g) ∧
        PDE.eLpMeanNormOn (ball x r) 2 (fun y => lemma76F ρ u g y - fxr y) ≤
          ENNReal.ofReal A * PDE.eLpMeanNormOn (ball x (2 * r)) 2 (lemma76G ρ F) := by
  obtain ⟨C3, hC3, h3⟩ := exists_lemma76F_replacement_le (d := d) hCL
  obtain ⟨C5, hC5, h5⟩ := exists_eLpMeanNormOn_lemma76F_sub_le hd
  set s : ℝ := Real.sqrt (2 ^ d) * 2 ^ d with hsdef
  have hs : 0 ≤ s := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hA3 : C3 ≤ (C3 + 2 * C5 + 1) * (s + 1) := by
    nlinarith [mul_nonneg hC5.le hs, mul_nonneg hC3.le hs]
  have hA3s : C3 * s ≤ (C3 + 2 * C5 + 1) * (s + 1) := by
    nlinarith [mul_nonneg hC5.le hs, mul_nonneg hC3.le hs]
  have hA5 : 2 * C5 * s ≤ (C3 + 2 * C5 + 1) * (s + 1) := by
    nlinarith [mul_nonneg hC5.le hs, mul_nonneg hC3.le hs]
  refine ⟨(C3 + 2 * C5 + 1) * (s + 1), mul_pos (by linarith) (by linarith), ?_⟩
  intro a ρ hρpos hρ hLip u g F hsol x r hr hr8 hx hsub3
  have h2r : 0 < 2 * r := by linarith
  have hsub1 : ball x (2 * r) ⊆ ball (0 : Vec d) 1 := fun p hp => by
    have := euclideanNorm_lt_of_mem_ball_zero (hsub3 hp)
    show euclideanNorm (p - 0) < 1
    rw [sub_zero]
    linarith
  have hxr : ball x r ⊆ ball x (2 * r) := fun p hp => by
    have hp' : euclideanNorm (p - x) < r := hp
    show euclideanNorm (p - x) < 2 * r
    linarith
  have hsub7 : ball x r ⊆ ball (0 : Vec d) (7 / 8) := fun p hp => by
    have := euclideanNorm_lt_of_mem_ball_zero (hsub3 (hxr hp))
    show euclideanNorm (p - 0) < 7 / 8
    rw [sub_zero]
    linarith
  have hH := hsol.1
  have hF := hsol.2.1
  -- Step 3 on `B_{2r}(x)`
  obtain ⟨w, gw, hw, hdivw, hEw⟩ := exists_lemma76_replacement hΛ hd a hsol h2r hsub1
  set VF := vectorRms volume (ball x (2 * r)) F with hVF
  have hVF0 : 0 ≤ VF := vectorRms_nonneg _ _
  set Φ := Real.sqrt (2 ^ d) * VF with hΦdef
  have hΦ : 0 ≤ Φ := mul_nonneg (Real.sqrt_nonneg _) hVF0
  have hEΦ : ∫ y in ball (0 : Vec d) 1, euclideanSq (gw y) ≤ volume.real (ball x r) * Φ ^ 2 := by
    have hV2 : 0 < volume.real (ball x (2 * r)) :=
      ENNReal.toReal_pos (volume_ball_ne_zero' x h2r) (volume_ball_ne_top' _ _)
    have hint : ∫ y in ball x (2 * r), euclideanSq (F y) = volume.real (ball x (2 * r)) * VF ^ 2 := by
      rw [hVF, vectorRms, Real.sq_sqrt (by
        rw [setAverage_eq]
        exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
          (integral_nonneg fun y => euclideanSq_nonneg' _)), setAverage_eq, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hV2.ne', one_mul]
    refine hEw.trans (le_of_eq ?_)
    rw [hint, hΦdef, mul_pow, Real.sq_sqrt (by positivity), volume_real_ball_eq_pow_mul x h2r,
      volume_real_ball_eq_pow_mul x hr, mul_pow]
    ring
  -- (7.25)
  set NG := PDE.eLpMeanNormOn (ball x (2 * r)) 2 (lemma76G ρ F)
  set NF := PDE.eLpMeanNormOn (ball x (2 * r)) 2 (lemma76F ρ u g)
  have hG := ofReal_vectorRms_le_eLpMeanNormOn_lemma76G hρpos hρ hF hr hx hsub1
  have hΦG : ENNReal.ofReal Φ ≤ ENNReal.ofReal s * NG := by
    rw [hΦdef, ENNReal.ofReal_mul (Real.sqrt_nonneg _), hsdef,
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_assoc]
    exact mul_le_mul' le_rfl hG
  -- the function `f_{x,r}`
  have hv := hH.add hw
  have hb := h3 a.field ρ hρpos hρ hLip u w g gw hH hw x r Φ hr hr8 hx hΦ hsub3 hdivw hEΦ
  -- `f_{x,r}` as printed: the oscillation part of `f_v` plus the additive term of `u`
  set fv : Vec d → ℝ := fun y => lemma76F ρ (fun p => u p + w p) (fun p => g p + gw p) y -
    vectorRms volume (ball 0 1) (fun p => g p + gw p) + vectorRms volume (ball 0 1) g with hfvdef
  have hfv0 : ∀ y, 0 ≤ fv y := fun y =>
    add_nonneg (sub_nonneg.2 (vectorRms_le_lemma76F (hρpos y))) (vectorRms_nonneg _ _)
  have hfvm : AEStronglyMeasurable fv (volume.restrict (ball x r)) :=
    (((lemma76F_aestronglyMeasurable hρpos hρ hv).sub aestronglyMeasurable_const).add
      aestronglyMeasurable_const).mono_measure (Measure.restrict_mono hsub7 le_rfl)
  have hb' : ∀ y ∈ ball x r, ∀ z ∈ ball x (2 * r), fv y ≤ C3 * lemma76F ρ u g z + C3 * Φ := hb
  have hxx : x ∈ ball x (2 * r) := by
    show euclideanNorm (x - x) < 2 * r
    simpa [euclideanNorm, euclideanSq, dot] using h2r
  -- the pointwise bound by `‖f‖_{L̲²(B_{2r}(x))}`
  have hpt : ∀ y ∈ ball x r, ENNReal.ofReal (fv y) ≤
      ENNReal.ofReal C3 * NF + ENNReal.ofReal C3 * ENNReal.ofReal Φ := by
    intro y hy
    by_cases hNFt : NF = ⊤
    · rw [hNFt, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC3).ne', top_add]
      exact le_top
    have hz : ∀ z ∈ ball x (2 * r), (fv y - C3 * Φ) / C3 ≤ lemma76F ρ u g z := fun z hz => by
      rw [div_le_iff₀ hC3]
      have := hb' y hy z hz
      linarith
    have h1 := (ENNReal.ofReal_le_iff_le_toReal hNFt).1
      (ofReal_le_eLpMeanNormOn_two (volume_ball_ne_zero' x h2r) (volume_ball_ne_top' _ _)
        (measurableSet_ball' x _) hz)
    rw [div_le_iff₀ hC3] at h1
    calc ENNReal.ofReal (fv y) ≤ ENNReal.ofReal (C3 * NF.toReal + C3 * Φ) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (C3 * NF.toReal) + ENNReal.ofReal (C3 * Φ) := ENNReal.ofReal_add_le
      _ = ENNReal.ofReal C3 * NF + ENNReal.ofReal C3 * ENNReal.ofReal Φ := by
          rw [ENNReal.ofReal_mul hC3.le, ENNReal.ofReal_mul hC3.le, ENNReal.ofReal_toReal hNFt]
  refine ⟨fv, ?_, ?_, ?_⟩
  · -- boundedness on `B_r(x)`
    refine memLp_top_of_bound hfvm (C3 * lemma76F ρ u g x + C3 * Φ)
      ((ae_restrict_iff' (measurableSet_ball' x r)).2 (Filter.Eventually.of_forall fun y hy => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hfv0 y)]
    exact hb' y hy x hxx
  · -- (7.22) in `L^∞`
    have hle : PDE.eLpMeanNormOn (ball x r) ⊤ fv ≤
        ENNReal.ofReal C3 * NF + ENNReal.ofReal C3 * (ENNReal.ofReal s * NG) :=
      eLpMeanNormOn_top_le_76r (measurableSet_ball' x r) hfvm fun y hy => by
        rw [Real.enorm_of_nonneg (hfv0 y)]
        exact (hpt y hy).trans (add_le_add le_rfl (mul_le_mul' le_rfl hΦG))
    refine hle.trans ?_
    rw [add_comm, ← mul_assoc, ← ENNReal.ofReal_mul hC3.le]
    exact add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hA3s) le_rfl)
      (mul_le_mul' (ENNReal.ofReal_le_ofReal hA3) le_rfl)
  · -- (7.23)
    have hρ1 : ∀ y ∈ ball x r, ρ y ≤ 1 := fun y hy => by
      have hy' : euclideanNorm (y - x) < r := hy
      have := (abs_le.1 (hρ y x)).2
      linarith
    have h := h5 ρ u (fun p => u p + w p) g (fun p => g p + gw p) hρpos hρ hH hv x r hr hsub7 hρ1
    simp only [sub_add_cancel_left, euclideanSq_neg_76r] at h
    -- Step 5: `f - f_{x,r}` is the difference of the oscillation parts
    have hdiff : (fun y => lemma76F ρ u g y - fv y) = fun y =>
        (lemma76F ρ u g y - vectorRms volume (ball 0 1) g) -
          (lemma76F ρ (fun p => u p + w p) (fun p => g p + gw p) y -
            vectorRms volume (ball 0 1) (fun p => g p + gw p)) :=
      funext fun y => by simp only [hfvdef]; ring
    rw [hdiff]
    refine h.trans ?_
    have hS1 : Real.sqrt ((volume.real (ball x r))⁻¹ *
        ∫ y in ball (0 : Vec d) 1, euclideanSq (gw y)) ≤ Φ := by
      have hVr : 0 < volume.real (ball x r) :=
        ENNReal.toReal_pos (volume_ball_ne_zero' x hr) (volume_ball_ne_top' _ _)
      calc Real.sqrt ((volume.real (ball x r))⁻¹ * ∫ y in ball (0 : Vec d) 1, euclideanSq (gw y))
          ≤ Real.sqrt ((volume.real (ball x r))⁻¹ * (volume.real (ball x r) * Φ ^ 2)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hEΦ (inv_nonneg.2 hVr.le))
        _ = Φ := by rw [← mul_assoc, inv_mul_cancel₀ hVr.ne', one_mul, Real.sqrt_sq hΦ]
    calc ENNReal.ofReal (C5 * Real.sqrt ((volume.real (ball x r))⁻¹ *
            ∫ y in ball (0 : Vec d) 1, euclideanSq (gw y)))
        ≤ ENNReal.ofReal (2 * C5) * ENNReal.ofReal Φ := by
          rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * C5)]
          refine ENNReal.ofReal_le_ofReal ?_
          nlinarith [mul_le_mul_of_nonneg_left hS1 hC5.le, mul_nonneg hC5.le hΦ]
      _ ≤ ENNReal.ofReal (2 * C5) * (ENNReal.ofReal s * NG) := mul_le_mul' le_rfl hΦG
      _ ≤ ENNReal.ofReal ((C3 + 2 * C5 + 1) * (s + 1)) * NG := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * C5)]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal hA5) le_rfl

end QSH
