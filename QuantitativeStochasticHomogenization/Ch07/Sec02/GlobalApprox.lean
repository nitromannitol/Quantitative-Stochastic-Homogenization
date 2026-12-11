import QuantitativeStochasticHomogenization.Ch07.Sec02.GlobalFBound
import QuantitativeStochasticHomogenization.Ch07.Sec02.BoundaryNear
import QuantitativeStochasticHomogenization.AppC.VitaliCovering

/-!
# Lemma 7.15, Step 2 on `U`: the approximations `f_{x,r}` of Lemma 7.8

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 7.2, proof of Lemma 7.15, Step 2, with `Ũ = U` (the global form of Theorem 7.7,
`theorem_7_7_global_statement`): the hypotheses (7.31)-(7.32) of Lemma 7.8 (`lemma_7_8`) for
`f = lemma715F ρ (1_U u)` and `g = G = (M_ρ(1_U|F|²))^{1/2}`, in the exact form of
`lemma_7_8_statement`, with `q = ∞`. The print says it is "analogous to the proof of Lemma 7.2,
using this time Theorem 3.26"; the analogue followed is the proof of Lemma 7.6 (Steps 2-5,
`Lemma76Replacement.lean`).

Fix `x ∈ U` and `r ∈ (0, 8D)`, `D` a bound of the Euclidean diameter of `U`.

* If `ρ(x) ≥ 4r` (radii below the scale, a case the print does not spell out),
  `f_{x,r} = f`: `f(y) ≤ C ‖f‖_{L̲²(B_r(x) ∩ U)}` on `B_r(x)` (`lemma715F_le_mul_scalarRms`) and the
  doubling (7.30) of `U` give (7.31), and (7.32) is trivial.
* If `ρ(x) < 4r`, `f_{x,r} = f_v` with `v = v_r = u + w`, `w ∈ H¹₀(B_{2r}(x) ∩ U)` the replacement
  of `exists_globalReplacement_of_H01` (`-∇·(a∇v) = 0` in `B_{2r}(x) ∩ U`, `v ∈ H¹₀(U)`,
  `∫_U |∇w|² ≤ ∫_{B_{2r}(x) ∩ U} |F|²`), as in the print. Then
  - Step 4 on `U` (`exists_lemma715F_replacement_le`):
    `f_v(y) ≤ C f(z) + C Φ` for `y ∈ B_r(x) ∩ U`, `z ∈ B_{2r}(x)`, where
    `∫_U |∇w|² ≤ |B_r| Φ²`. The radii `t ≥ r` are compared with the ball `B_{t+7r}(z)` (and the
    `w`-part by Poincaré), the radii `t ∈ [ρ(y), r)` with the radius `r` by the interior and
    boundary Lipschitz estimates at the centre `y` (Theorem 3.26 and Remark 3.28,
    `exists_scaledOscillation_indicator_le_of_H01`);
  - (7.25) on `U`: `‖F‖_{L̲²(B_{2r}(x) ∩ U)} ≤ C ‖G‖_{L̲²(B_{2r}(x) ∩ U)}`
    (`ofReal_vectorRms_inter_le_eLpMeanNormOn_coarsenedMaximal`, with the lower density of the
    Lipschitz domain);
  - (7.23) on `U`: `|f - f_v| ≤ C M(|1_U ∇w|^{2_*})^{1/2_*}` (`exists_ofReal_abs_lemma715F_sub_le`),
    hence `‖f - f_v‖_{L̲²(B_r(x) ∩ U)} ≤ C (|B_r(x) ∩ U|⁻¹ ∫_U |∇w|²)^{1/2}`, bounded by
    `C ‖F‖_{L̲²(B_{2r}(x) ∩ U)}` with (7.30). There is no `δ`-term.

The result is `exists_globalApproximation`, with `A = A(d, Λ, CL, U, D)`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Small facts -/

/-- **Comparison of oscillations on nested balls**: for `B_t(y) ⊆ B_{t'}(z)`, `t ≤ t' ≤ k t`,
`t⁻¹ ‖w - (w)_{B_t(y)}‖ ≤ k^{1 + d/2} t'⁻¹ ‖w - (w)_{B_{t'}(z)}‖`. -/
private theorem scaledOscillation_le_of_ball_subset_ga {w : Vec d → ℝ} {y z : Vec d}
    {t t' k : ℝ} (hw : MemLp w 2 (volume.restrict (ball z t'))) (ht : 0 < t) (htt : t ≤ t')
    (htk : t' ≤ k * t) (hsub : ball y t ⊆ ball z t') :
    scaledOscillation w y t ≤ k * Real.sqrt (k ^ d) * scaledOscillation w z t' := by
  have ht' : 0 < t' := ht.trans_le htt
  have hk : 0 ≤ k := by
    by_contra hk
    have : k * t < 0 := mul_neg_of_neg_of_pos (not_le.1 hk) ht
    linarith
  have hwy : MemLp w 2 (volume.restrict (ball y t)) :=
    hw.mono_measure (Measure.restrict_mono hsub le_rfl)
  have : IsFiniteMeasure (volume.restrict (ball z t')) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' _ _)
  have hκ : volume.real (ball z t') ≤ k ^ d * volume.real (ball y t) := by
    rw [volume_real_ball_eq_pow_mul z ht', volume_real_ball_eq_pow_mul y ht, ← mul_assoc,
      ← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht'.le htk d) measureReal_nonneg
  have step1 := scalarRms_sub_setAverage_le_sub_const (volume_ball_ne_top' y t) hwy
    (⨍ v in ball z t', w v)
  have step2 := scalarRms_le_sqrt_mul_of_subset hsub (volume_ball_ne_zero' y ht)
    (volume_ball_ne_top' z t') hκ (pow_nonneg hk d)
    (g := fun p => w p - ⨍ v in ball z t', w v) (hw.sub (memLp_const _)).integrable_sq
  have hSz : scalarRms volume (ball z t') (fun p => w p - ⨍ v in ball z t', w v) =
      t' * scaledOscillation w z t' := by
    unfold scaledOscillation
    rw [mul_inv_cancel_left₀ ht'.ne']
  have hoz0 : 0 ≤ scaledOscillation w z t' := scaledOscillation_nonneg w z ht'.le
  have hratio : t' * t⁻¹ ≤ k := by
    rw [← div_eq_mul_inv, div_le_iff₀ ht]
    exact htk
  calc scaledOscillation w y t
      = t⁻¹ * scalarRms volume (ball y t) (fun p => w p - ⨍ v in ball y t, w v) := rfl
    _ ≤ t⁻¹ * (Real.sqrt (k ^ d) * (t' * scaledOscillation w z t')) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ht.le)
        rw [← hSz]
        exact step1.trans step2
    _ = (t' * t⁻¹) * (Real.sqrt (k ^ d) * scaledOscillation w z t') := by ring
    _ ≤ k * (Real.sqrt (k ^ d) * scaledOscillation w z t') :=
        mul_le_mul_of_nonneg_right hratio (mul_nonneg (Real.sqrt_nonneg _) hoz0)
    _ = k * Real.sqrt (k ^ d) * scaledOscillation w z t' := by ring

/-- The `L^∞` normalized norm on a measurable set is at most any pointwise bound on the set. -/
private theorem eLpMeanNormOn_top_le_ga {S : Set (Vec d)} (hS : MeasurableSet S)
    {f : Vec d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict S)) {c : ℝ≥0∞}
    (h : ∀ y ∈ S, ‖f y‖ₑ ≤ c) : PDE.eLpMeanNormOn S ⊤ f ≤ c := by
  have hf' : AEStronglyMeasurable f (PDE.normalizedVolumeOn S) := by
    unfold PDE.normalizedVolumeOn PDE.volumeOn
    exact hf.smul_measure _
  have hae : ∀ᵐ y ∂(PDE.normalizedVolumeOn S), ‖f y‖ₑ ≤ c := by
    unfold PDE.normalizedVolumeOn PDE.volumeOn
    exact Measure.ae_smul_measure ((ae_restrict_iff' hS).2 (Filter.Eventually.of_forall h)) _
  unfold PDE.eLpMeanNormOn
  rw [eLpNorm_exponent_top hf']
  exact eLpNormEssSup_le_of_ae_enorm_bound hae

/-- `∫ |1_U G|² = ∫_U |G|²`. -/
private theorem integral_euclideanSq_indicator_ga {U : Set (Vec d)} (hU : MeasurableSet U)
    (G : Vec d → Vec d) :
    ∫ p, euclideanSq (U.indicator G p) = ∫ p in U, euclideanSq (G p) := by
  have hsq : (fun p => euclideanSq (U.indicator G p)) = U.indicator (fun p => euclideanSq (G p)) := by
    funext p
    by_cases hp : p ∈ U
    · rw [indicator_of_mem hp, indicator_of_mem hp]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]
      simp [euclideanSq, dot]
  rw [hsq, integral_indicator hU]

/-- `‖1_U G‖_{L̲²(B_t(y))} ≤ Φ` when `∫_U |G|² ≤ |B_r| Φ²` and `r ≤ t`. -/
private theorem vectorRms_indicator_le_ga {U : Set (Vec d)} (hU : MeasurableSet U)
    {G : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict U)) {x y : Vec d} {r t Φ : ℝ}
    (hr : 0 < r) (hrt : r ≤ t) (hΦ : 0 ≤ Φ)
    (hint : ∫ p in U, euclideanSq (G p) ≤ volume.real (ball x r) * Φ ^ 2) :
    vectorRms volume (ball y t) (U.indicator G) ≤ Φ := by
  have ht : 0 < t := hr.trans_le hrt
  have hVt : 0 < volume.real (ball y t) :=
    ENNReal.toReal_pos (volume_ball_ne_zero' y ht) (volume_ball_ne_top' _ _)
  have hvol : volume.real (ball x r) ≤ volume.real (ball y t) := by
    rw [volume_real_ball_eq_pow_mul x hr, volume_real_ball_eq_pow_mul y ht]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hrt d) measureReal_nonneg
  have hGi : Integrable (fun p => euclideanSq (U.indicator G p)) volume := by
    have hsq : (fun p => euclideanSq (U.indicator G p)) =
        U.indicator (fun p => euclideanSq (G p)) := by
      funext p
      by_cases hp : p ∈ U
      · rw [indicator_of_mem hp, indicator_of_mem hp]
      · rw [indicator_of_notMem hp, indicator_of_notMem hp]
        simp [euclideanSq, dot]
    rw [hsq, integrable_indicator_iff hU]
    exact integrable_dot_of_memLp_two hG hG
  have h1 : ∫ p in ball y t, euclideanSq (U.indicator G p) ≤ ∫ p in U, euclideanSq (G p) := by
    rw [← integral_euclideanSq_indicator_ga hU]
    exact setIntegral_le_integral hGi (Filter.Eventually.of_forall fun p => euclideanSq_nonneg' _)
  have h2 : (volume.real (ball y t))⁻¹ * ∫ p in ball y t, euclideanSq (U.indicator G p) ≤ Φ ^ 2 :=
    calc (volume.real (ball y t))⁻¹ * ∫ p in ball y t, euclideanSq (U.indicator G p)
        ≤ (volume.real (ball y t))⁻¹ * (volume.real (ball y t) * Φ ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans (hint.trans
            (mul_le_mul_of_nonneg_right hvol (sq_nonneg _)))) (inv_nonneg.2 hVt.le)
      _ = Φ ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hVt.ne', one_mul]
  unfold vectorRms
  rw [setAverage_eq, smul_eq_mul]
  calc Real.sqrt ((volume.real (ball y t))⁻¹ * ∫ p in ball y t, euclideanSq (U.indicator G p))
      ≤ Real.sqrt (Φ ^ 2) := Real.sqrt_le_sqrt h2
    _ = Φ := Real.sqrt_sq hΦ

/-- `1_U (u + w) = 1_U u + 1_U w`. -/
private theorem indicator_add_ga (U : Set (Vec d)) (u w : Vec d → ℝ) :
    U.indicator (fun p => u p + w p) = fun p => U.indicator u p + U.indicator w p := by
  funext p
  by_cases hp : p ∈ U
  · simp only [indicator_of_mem hp]
  · simp only [indicator_of_notMem hp, add_zero]

/-! ## Step 4 on `U`, (7.22) -/

/-- **Step 4 on `U`, (7.22)**: let `ρ` be positive and 2-Lipschitz, with the interior and the
boundary Lipschitz estimates above `ρ` (constant `CL`), `U` open, bounded, with boundary density
`c` up to the radius `R₀`, `u, w, v = u + w ∈ H¹₀(U)` such that `v` solves `-∇·(a∇v) = 0` in
`B_{2r}(x) ∩ U`, `r ≤ 2R₀`, `ρ(x) < 4r` and `∫_U |∇w|² ≤ |B_r| Φ²`. Then
`f_v(y) ≤ C f_u(z) + C Φ` for `y ∈ B_r(x) ∩ U` and `z ∈ B_{2r}(x)`, where `f_u = lemma715F ρ (1_U u)`,
`f_v = lemma715F ρ (1_U v)` and `C = C(d, CL, c)`. -/
theorem exists_lemma715F_replacement_le {CL c : ℝ} (hCL : 0 < CL) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Vec d → Mat d) (ρ : Vec d → ℝ) (U : Set (Vec d)) (R₀ : ℝ),
      (∀ x, 0 < ρ x) → (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → IsOpen U →
      Bornology.IsBounded U → LipschitzEstimateAbove a ρ CL →
      BoundaryLipschitzEstimateAbove a U ρ CL → HasBoundaryDensity U c R₀ →
      ∀ (u w : Vec d → ℝ) (g gw : Vec d → Vec d), H01 U u g → H01 U w gw →
      H01 U (fun p => u p + w p) (fun p => g p + gw p) →
      ∀ (x : Vec d) (r Φ : ℝ), 0 < r → r ≤ 2 * R₀ → ρ x < 4 * r → 0 ≤ Φ →
      HasWeakDivergence (ball x (2 * r) ∩ U) (fun p => (a p).mulVec (g p + gw p))
        (fun _ => 0) →
      ∫ p in U, euclideanSq (gw p) ≤ volume.real (ball x r) * Φ ^ 2 →
      ∀ y ∈ ball x r ∩ U, ∀ z ∈ ball x (2 * r),
        lemma715F ρ (U.indicator fun p => u p + w p) y ≤
          C * lemma715F ρ (U.indicator u) z + C * Φ := by
  obtain ⟨C5, hC5, h5⟩ := exists_scaledOscillation_indicator_le_of_H01 (d := d) hCL hc
  set K : ℝ := 2 ^ d * 2 with hKdef
  set K1 : ℝ := 8 * Real.sqrt (8 ^ d) with hK1def
  have hK0 : 0 ≤ K := by positivity
  have hK10 : 0 ≤ K1 := by positivity
  refine ⟨(C5 + 1) * (K1 + K), by positivity, ?_⟩
  intro a ρ U R₀ hρpos hρ hUo hUb hLip hB hden u w g gw hu hw hv x r Φ hr hrR hx hΦ hdiv hE
    y hy z hz
  obtain ⟨hyx, hyU⟩ := hy
  have hyx' : euclideanNorm (y - x) < r := hyx
  have hzx : euclideanNorm (z - x) < 2 * r := hz
  have hUm := hUo.measurableSet
  set ue := U.indicator u with huedef
  set we := U.indicator w with hwedef
  have hue : MemLp ue 2 volume := (memLp_indicator_iff_restrict hUm).2 hu.1
  have hwe : MemLp we 2 volume := (memLp_indicator_iff_restrict hUm).2 hw.1
  have hve := indicator_add_ga U u w
  have hρz : ρ z < 8 * r := by
    have := (abs_le.1 (hρ z x)).2
    linarith
  have hf0 : 0 ≤ lemma715F ρ ue z := lemma715F_nonneg hue (hρpos z)
  -- the radii `t ≥ r`
  have hlarge : ∀ t : ℝ, r ≤ t →
      scaledOscillation (fun p => ue p + we p) y t ≤ K1 * lemma715F ρ ue z + K * Φ := by
    intro t hrt
    have ht : 0 < t := hr.trans_le hrt
    have hadd := scaledOscillation_add_le ht (hue.restrict (ball y t)) (hwe.restrict (ball y t))
    have hH := hw.h1_ball_indicator hUo hUb y t
    have hwP : scaledOscillation we y t ≤ K * Φ := by
      have hP := scalarRms_sub_average_le_vectorRms y ht hH.1 hH.2.1 hH.2.2
      have hV := vectorRms_indicator_le_ga hUm hw.2.1 (y := y) hr hrt hΦ hE
      calc scaledOscillation we y t
          = t⁻¹ * scalarRms volume (ball y t) (fun p => we p - ⨍ q in ball y t, we q) := rfl
        _ ≤ t⁻¹ * (K * t * vectorRms volume (ball y t) (U.indicator gw)) :=
            mul_le_mul_of_nonneg_left hP (inv_nonneg.2 ht.le)
        _ = K * vectorRms volume (ball y t) (U.indicator gw) := by
            field_simp
        _ ≤ K * Φ := mul_le_mul_of_nonneg_left hV hK0
    have hsubB : ball y t ⊆ ball z (t + 7 * r) := fun p hp => by
      have hp' : euclideanNorm (p - y) < t := hp
      show euclideanNorm (p - z) < t + 7 * r
      have h1 := euclideanNorm_sub_le_via y p z
      have h2 := euclideanNorm_sub_le_via x z y
      linarith
    have hcmp := scaledOscillation_le_of_ball_subset_ga (hue.restrict (ball z (t + 7 * r))) ht
      (by linarith) (by linarith : t + 7 * r ≤ 8 * t) hsubB
    have hosc := scaledOscillation_le_lemma715F hue (hρpos z) (by linarith : ρ z ≤ t + 7 * r)
    have huP : scaledOscillation ue y t ≤ K1 * lemma715F ρ ue z :=
      hcmp.trans (mul_le_mul_of_nonneg_left hosc hK10)
    linarith
  -- all radii `t ≥ ρ(y)`
  have hB0 : 0 ≤ K1 * lemma715F ρ ue z + K * Φ :=
    add_nonneg (mul_nonneg hK10 hf0) (mul_nonneg hK0 hΦ)
  have hall : ∀ t : ℝ, ρ y ≤ t → scaledOscillation (U.indicator fun p => u p + w p) y t ≤
      (C5 + 1) * (K1 * lemma715F ρ ue z + K * Φ) := by
    intro t ht
    rw [hve]
    by_cases hrt : r ≤ t
    · exact (hlarge t hrt).trans (le_mul_of_one_le_left hB0 (by linarith))
    · have htr : t < r := not_le.1 hrt
      have hyr : ball y r ⊆ ball x (2 * r) := fun p hp => by
        have hp' : euclideanNorm (p - y) < r := hp
        show euclideanNorm (p - x) < 2 * r
        have := euclideanNorm_sub_le_via y p x
        have h2 := euclideanNorm_sub_comm x y
        linarith
      have hs := h5 a ρ U R₀ hρpos hρ hUo hUb hLip hB hden (fun p => u p + w p)
        (fun p => g p + gw p) x (2 * r) hv hdiv y r hyU hrR hyr t ht htr.le
      rw [hve] at hs
      calc scaledOscillation (fun p => ue p + we p) y t
          ≤ C5 * scaledOscillation (fun p => ue p + we p) y r := hs
        _ ≤ C5 * (K1 * lemma715F ρ ue z + K * Φ) :=
            mul_le_mul_of_nonneg_left (hlarge r le_rfl) hC5.le
        _ ≤ (C5 + 1) * (K1 * lemma715F ρ ue z + K * Φ) :=
            mul_le_mul_of_nonneg_right (by linarith) hB0
  have hfv := lemma715F_le_of_forall hall
  calc lemma715F ρ (U.indicator fun p => u p + w p) y
      ≤ (C5 + 1) * (K1 * lemma715F ρ ue z + K * Φ) := hfv
    _ ≤ (C5 + 1) * (K1 + K) * lemma715F ρ ue z + (C5 + 1) * (K1 + K) * Φ := by
        have h1 : K1 * lemma715F ρ ue z ≤ (K1 + K) * lemma715F ρ ue z :=
          mul_le_mul_of_nonneg_right (by linarith) hf0
        have h2 : K * Φ ≤ (K1 + K) * Φ := mul_le_mul_of_nonneg_right (by linarith) hΦ
        have h3 : (0 : ℝ) ≤ C5 + 1 := by linarith
        nlinarith

/-! ## The approximations `f_{x,r}`: (7.31)-(7.32) -/

/-- **The hypotheses (7.31)-(7.32) of Lemma 7.8 in Step 2 of Lemma 7.15 on `U`**: for a bounded
Lipschitz domain `U` of Euclidean diameter at most `D` there is `A = A(d, Λ, CL, U, D) ≥ 1` such
that, for every `a`, every positive 2-Lipschitz `ρ` above which the interior and the boundary
Lipschitz estimates hold with constant `CL`, every solution `u ∈ H¹₀(U)` of `-∇·(a∇u) = ∇·F` in
`U` and every `δ ≥ 0`, the functions `f = lemma715F ρ (1_U u)` and
`G = (M_ρ(1_U|F|²))^{1/2}` satisfy: for every `x ∈ U` and `r ∈ (0, 8D)` there is
`f_{x,r} ∈ L^∞(B_r(x) ∩ U)` with
`‖f_{x,r}‖_{L^∞(B_r(x) ∩ U)} ≤ A ‖G‖_{L̲²(B_{2r}(x) ∩ U)} + A ‖f‖_{L̲²(B_{2r}(x) ∩ U)}` (7.31) and
`‖f - f_{x,r}‖_{L̲²(B_r(x) ∩ U)} ≤ A ‖G‖_{L̲²(B_{2r}(x) ∩ U)} + δ ‖f‖_{L̲²(B_{2r}(x) ∩ U)}` (7.32).

This is the hypothesis of `lemma_7_8_statement` with `q = ∞`, `g = G`. The function `f_{x,r}` is
`f` if `ρ(x) ≥ 4r` and the function `f_{v_r}` of the print otherwise.

Stated for an open set `U` with Lipschitz boundary (`IsCkAlphaOpenSet 0 1 U`, not necessarily
connected); the form for Lipschitz domains is `exists_globalApproximation`. -/
theorem exists_globalApproximation_of_isLipschitzOpenSet (hd : 1 ≤ d) {Λ CL D : ℝ} (hΛ : 1 ≤ Λ)
    (hCL : 0 < CL)
    {U : Set (Vec d)} (hU : IsCkAlphaOpenSet 0 1 U) (hUb : Bornology.IsBounded U) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (a : CoefficientField d Λ) (ρ : Vec d → ℝ), (∀ x, 0 < ρ x) →
      (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → LipschitzEstimateAbove a.field ρ CL →
      BoundaryLipschitzEstimateAbove a.field U ρ CL →
      ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d), IsDivergenceFormSolution a.field U u g F →
      H01 U u g → ∀ δ : ℝ, 0 ≤ δ →
      ∀ x ∈ U, ∀ r : ℝ, 0 < r → r < 8 * D →
        ∃ fxr : Vec d → ℝ, MemLp fxr ⊤ (volume.restrict (ball x r ∩ U)) ∧
          PDE.eLpMeanNormOn (ball x r ∩ U) ⊤ fxr ≤
            ENNReal.ofReal A * PDE.eLpMeanNormOn (ball x (2 * r) ∩ U) 2
                (fun y => Real.sqrt (coarsenedMaximalFunction ρ (indicatorSqNorm U F) y).toReal) +
              ENNReal.ofReal A * PDE.eLpMeanNormOn (ball x (2 * r) ∩ U) 2
                (lemma715F ρ (U.indicator u)) ∧
          PDE.eLpMeanNormOn (ball x r ∩ U) 2 (lemma715F ρ (U.indicator u) - fxr) ≤
            ENNReal.ofReal A * PDE.eLpMeanNormOn (ball x (2 * r) ∩ U) 2
                (fun y => Real.sqrt (coarsenedMaximalFunction ρ (indicatorSqNorm U F) y).toReal) +
              ENNReal.ofReal δ * PDE.eLpMeanNormOn (ball x (2 * r) ∩ U) 2
                (lemma715F ρ (U.indicator u)) := by
  have hUo : IsOpen U := hU.1
  have hUm : MeasurableSet U := hUo.measurableSet
  obtain ⟨CU, hCU1, hdoub⟩ := exists_isRelativelyDoubling_of_isLipschitzOpenSet hU hUb
  obtain ⟨c, hc, -, hden⟩ := hasBoundaryDensity_of_isLipschitzOpenSet hU hUb (4 * D)
  obtain ⟨c', hc', -, hlow⟩ :=
    exists_volume_real_ball_inter_ge_of_isLipschitzOpenSet hU hUb (lt_max_of_lt_right one_pos :
      (0 : ℝ) < max D 1)
  set κ : ℝ := c' / 16 ^ d with hκdef
  have hκ : 0 < κ := by positivity
  set T : ℝ := 2 ^ d / Real.sqrt κ with hTdef
  have hT : 0 ≤ T := by positivity
  obtain ⟨C3, hC3, h3⟩ := exists_lemma715F_replacement_le (d := d) hCL hc
  obtain ⟨C1, hC1, h1⟩ := exists_ofReal_abs_lemma715F_sub_le hd
  obtain ⟨C2, hC2, h2⟩ := exists_eLpMeanNormOn_two_le_of_maximalFunction (d := d)
  obtain ⟨C4, hC4, h4⟩ := lemma715F_le_mul_scalarRms (d := d)
  set A : ℝ := 1 + C4 * CU + C3 * Real.sqrt (2 ^ d) * T + C3 + C2 * C1 * Real.sqrt CU * T
    with hAdef
  have hA1 : 1 ≤ A := by
    have : 0 ≤ C4 * CU := by positivity
    have : 0 ≤ C3 * Real.sqrt (2 ^ d) * T := by positivity
    have : 0 ≤ C2 * C1 * Real.sqrt CU * T := by positivity
    linarith
  refine ⟨A, hA1, fun a ρ hρpos hρ hLip hB u g F hsol hu δ hδ x hx r hr hrD => ?_⟩
  have hρc := continuous_of_lipschitz_two hρ
  set ue := U.indicator u with huedef
  have hue : MemLp ue 2 volume := (memLp_indicator_iff_restrict hUm).2 hu.1
  set f := lemma715F ρ ue with hfdef
  set G : Vec d → ℝ := fun y =>
    Real.sqrt (coarsenedMaximalFunction ρ (indicatorSqNorm U F) y).toReal with hGdef
  set S1 := ball x r ∩ U with hS1def
  set S2 := ball x (2 * r) ∩ U with hS2def
  have h2r : 0 < 2 * r := by linarith
  have hS1m : MeasurableSet S1 := (measurableSet_ball' x r).inter hUm
  have hS2m : MeasurableSet S2 := (measurableSet_ball' x _).inter hUm
  have hS10 : volume S1 ≠ 0 :=
    ((isOpen_ball_vitali x r).inter hUo).measure_ne_zero volume ⟨x, mem_ball_self_of_pos x hr, hx⟩
  have hS20 : volume S2 ≠ 0 :=
    ((isOpen_ball_vitali x _).inter hUo).measure_ne_zero volume
      ⟨x, mem_ball_self_of_pos x h2r, hx⟩
  have hS1t : volume S1 ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' x r) (measure_mono inter_subset_left)
  have hS2t : volume S2 ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' x _) (measure_mono inter_subset_left)
  have hS12 : S1 ⊆ S2 := inter_subset_inter_left _ fun p hp => by
    have hp' : euclideanNorm (p - x) < r := hp
    show euclideanNorm (p - x) < 2 * r
    linarith
  have hdoubx : volume S2 ≤ ENNReal.ofReal CU * volume S1 := hdoub x hx r hr
  have hfm : Measurable f := measurable_lemma715F hρc.measurable hρpos hue
  have hf0 : ∀ y, 0 ≤ f y := fun y => lemma715F_nonneg hue (hρpos y)
  set NF := PDE.eLpMeanNormOn S2 2 f with hNF
  set NG := PDE.eLpMeanNormOn S2 2 G with hNG
  by_cases hρx : ρ x < 4 * r
  · -- `f_{x,r} = f_{v_r}`
    obtain ⟨w, gw, -, hwU, -, hdiv, hE, hvU⟩ :=
      exists_globalReplacement_of_H01 hΛ a hUo hUb hsol hu x (2 * r)
    have hvL2 : MemLp (U.indicator fun p => u p + w p) 2 volume :=
      (memLp_indicator_iff_restrict hUm).2 hvU.1
    set fv := lemma715F ρ (U.indicator fun p => u p + w p) with hfvdef
    have hfvm : Measurable fv := measurable_lemma715F hρc.measurable hρpos hvL2
    have hfv0 : ∀ y, 0 ≤ fv y := fun y => lemma715F_nonneg hvL2 (hρpos y)
    -- `‖F‖_{L̲²(B_{2r}(x) ∩ U)}` and `Φ`
    set VF := vectorRms volume S2 F with hVF
    have hVF0 : 0 ≤ VF := vectorRms_nonneg _ _
    have hVS2 : 0 < volume.real S2 := ENNReal.toReal_pos hS20 hS2t
    have hintF : ∫ y in S2, euclideanSq (F y) = volume.real S2 * VF ^ 2 := by
      rw [hVF, vectorRms, Real.sq_sqrt (by
        rw [setAverage_eq]
        exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
          (integral_nonneg fun y => euclideanSq_nonneg' _)), setAverage_eq, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hVS2.ne', one_mul]
    have hE' : ∫ y in U, euclideanSq (gw y) ≤ ∫ y in S2, euclideanSq (F y) := hE
    have hS2le : volume.real S2 ≤ 2 ^ d * volume.real (ball x r) := by
      calc volume.real S2 ≤ volume.real (ball x (2 * r)) :=
            measureReal_mono inter_subset_left (volume_ball_ne_top' x _)
        _ = 2 ^ d * volume.real (ball x r) := by
            rw [volume_real_ball_eq_pow_mul x h2r, volume_real_ball_eq_pow_mul x hr, mul_pow]
            ring
    set Φ := Real.sqrt (2 ^ d) * VF with hΦdef
    have hΦ : 0 ≤ Φ := by positivity
    have hEΦ : ∫ y in U, euclideanSq (gw y) ≤ volume.real (ball x r) * Φ ^ 2 := by
      refine hE'.trans ?_
      rw [hintF, hΦdef, mul_pow, Real.sq_sqrt (by positivity)]
      calc volume.real S2 * VF ^ 2 ≤ 2 ^ d * volume.real (ball x r) * VF ^ 2 :=
            mul_le_mul_of_nonneg_right hS2le (sq_nonneg _)
        _ = _ := by ring
    -- (7.25) on `U`
    have hdens : κ * volume.real (ball x (2 * r)) ≤ volume.real (ball x (2 * r) ∩ U) := by
      have hmin : r / 8 ≤ min (2 * r) (max D 1) :=
        le_min (by linarith) ((by linarith : r / 8 ≤ D).trans (le_max_left _ _))
      have hl := hlow x (subset_closure hx) (2 * r) h2r
      have hm : volume.real (ball x (r / 8)) ≤ volume.real (ball x (min (2 * r) (max D 1))) :=
        measureReal_mono (fun p hp => lt_of_lt_of_le hp hmin) (volume_ball_ne_top' x _)
      have hpow : (2 * r) ^ d = 16 ^ d * (r / 8) ^ d := by
        rw [← mul_pow]
        congr 1
        ring
      have h16 : volume.real (ball x (2 * r)) = 16 ^ d * volume.real (ball x (r / 8)) := by
        rw [volume_real_ball_eq_pow_mul x h2r, volume_real_ball_eq_pow_mul x (by positivity), hpow]
        ring
      calc κ * volume.real (ball x (2 * r)) = c' * volume.real (ball x (r / 8)) := by
            rw [h16, hκdef, ← mul_assoc, div_mul_cancel₀ c' (by positivity : (16 : ℝ) ^ d ≠ 0)]
        _ ≤ c' * volume.real (ball x (min (2 * r) (max D 1))) :=
            mul_le_mul_of_nonneg_left hm hc'.le
        _ ≤ _ := hl
    have hFG : ENNReal.ofReal VF ≤ ENNReal.ofReal T * NG :=
      ofReal_vectorRms_inter_le_eLpMeanNormOn_coarsenedMaximal hρpos hρ hUm hsol.2.1 hr hρx hκ
        hdens
    have hΦG : ENNReal.ofReal Φ ≤ ENNReal.ofReal (Real.sqrt (2 ^ d) * T) * NG := by
      rw [hΦdef, ENNReal.ofReal_mul (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        mul_assoc]
      exact mul_le_mul' le_rfl hFG
    -- Step 4, (7.22)
    have hb : ∀ y ∈ S1, ∀ z ∈ ball x (2 * r), fv y ≤ C3 * f z + C3 * Φ :=
      h3 a.field ρ U (4 * D) hρpos hρ hUo hUb hLip hB hden u w g gw hu hwU hvU x r Φ hr
        (by linarith) hρx hΦ hdiv hEΦ
    have hpt : ∀ y ∈ S1, ENNReal.ofReal (fv y) ≤
        ENNReal.ofReal C3 * NF + ENNReal.ofReal C3 * ENNReal.ofReal Φ := by
      intro y hy
      by_cases hNFt : NF = ⊤
      · rw [hNFt, ENNReal.mul_top (ENNReal.ofReal_pos.2 hC3).ne', top_add]
        exact le_top
      have hz : ∀ z ∈ S2, (fv y - C3 * Φ) / C3 ≤ f z := fun z hz => by
        rw [div_le_iff₀ hC3]
        have := hb y hy z hz.1
        linarith
      have h1' := (ENNReal.ofReal_le_iff_le_toReal hNFt).1
        (ofReal_le_eLpMeanNormOn_two hS20 hS2t hS2m hz)
      rw [div_le_iff₀ hC3] at h1'
      calc ENNReal.ofReal (fv y) ≤ ENNReal.ofReal (C3 * NF.toReal + C3 * Φ) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ ≤ ENNReal.ofReal (C3 * NF.toReal) + ENNReal.ofReal (C3 * Φ) := ENNReal.ofReal_add_le
        _ = ENNReal.ofReal C3 * NF + ENNReal.ofReal C3 * ENNReal.ofReal Φ := by
            rw [ENNReal.ofReal_mul hC3.le, ENNReal.ofReal_mul hC3.le, ENNReal.ofReal_toReal hNFt]
    refine ⟨fv, ?_, ?_, ?_⟩
    · refine memLp_top_of_bound hfvm.aestronglyMeasurable (C3 * f x + C3 * Φ)
        ((ae_restrict_iff' hS1m).2 (Filter.Eventually.of_forall fun y hy => ?_))
      rw [Real.norm_of_nonneg (hfv0 y)]
      exact hb y hy x (mem_ball_self_of_pos x h2r)
    · -- (7.31)
      have hle : PDE.eLpMeanNormOn S1 ⊤ fv ≤ ENNReal.ofReal C3 * NF +
          ENNReal.ofReal C3 * (ENNReal.ofReal (Real.sqrt (2 ^ d) * T) * NG) :=
        eLpMeanNormOn_top_le_ga hS1m hfvm.aestronglyMeasurable fun y hy => by
          rw [Real.enorm_of_nonneg (hfv0 y)]
          exact (hpt y hy).trans (add_le_add le_rfl (mul_le_mul' le_rfl hΦG))
      refine hle.trans ?_
      rw [add_comm, ← mul_assoc, ← ENNReal.ofReal_mul hC3.le]
      have hc1 : C3 * (Real.sqrt (2 ^ d) * T) ≤ A := by
        have e : C3 * (Real.sqrt (2 ^ d) * T) = C3 * Real.sqrt (2 ^ d) * T := by ring
        have : 0 ≤ C4 * CU := by positivity
        have : 0 ≤ C2 * C1 * Real.sqrt CU * T := by positivity
        rw [e]
        linarith
      have hc2 : C3 ≤ A := by
        have : 0 ≤ C4 * CU := by positivity
        have : 0 ≤ C3 * Real.sqrt (2 ^ d) * T := by positivity
        have : 0 ≤ C2 * C1 * Real.sqrt CU * T := by positivity
        linarith
      exact add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal hc1) le_rfl)
        (mul_le_mul' (ENNReal.ofReal_le_ofReal hc2) le_rfl)
    · -- (7.32), from (7.23) on `U`
      have hdiff : (fun z => (U.indicator fun p => u p + w p) z - ue z) = U.indicator w := by
        funext p
        by_cases hp : p ∈ U
        · rw [huedef, indicator_of_mem hp, indicator_of_mem hp, indicator_of_mem hp]
          ring
        · rw [huedef, indicator_of_notMem hp, indicator_of_notMem hp, indicator_of_notMem hp,
            sub_zero]
      have hgwL : MemLp (U.indicator gw) 2 volume := (memLp_indicator_iff_restrict hUm).2 hwU.2.1
      have hpt2 : ∀ y ∈ S1, ENNReal.ofReal |(f - fv) y| ≤ ENNReal.ofReal C1 * maximalFunction
          (fun z => euclideanNorm (U.indicator gw z) ^ lowerSobolevExponent d) y ^
            (1 / lowerSobolevExponent d) := by
        intro y _
        have h := h1 ρ (U.indicator fun p => u p + w p) ue (U.indicator gw) hvL2 hue
          (fun y t => (congrArg (fun φ => H1 (ball y t) φ (U.indicator gw)) hdiff).mpr
            (hwU.h1_ball_indicator hUo hUb y t)) y (hρpos y)
        rw [Pi.sub_apply, abs_sub_comm]
        exact h
      have hL := h2 (U.indicator gw) hgwL S1 (f - fv) C1 hS1m hS10 hS1t hC1.le
        (hfm.sub hfvm).aestronglyMeasurable hpt2
      rw [integral_euclideanSq_indicator_ga hUm] at hL
      have hVS1 : 0 < volume.real S1 := ENNReal.toReal_pos hS10 hS1t
      have hdoubR : volume.real S2 ≤ CU * volume.real S1 := by
        have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS1t) hdoubx
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at h
      have hsq : Real.sqrt ((volume.real S1)⁻¹ * ∫ p in U, euclideanSq (gw p)) ≤
          Real.sqrt CU * VF := by
        rw [← Real.sqrt_sq hVF0, ← Real.sqrt_mul (by linarith)]
        refine Real.sqrt_le_sqrt ?_
        rw [inv_mul_le_iff₀ hVS1]
        calc ∫ p in U, euclideanSq (gw p) ≤ volume.real S2 * VF ^ 2 := hE'.trans hintF.le
          _ ≤ CU * volume.real S1 * VF ^ 2 := mul_le_mul_of_nonneg_right hdoubR (sq_nonneg _)
          _ = volume.real S1 * (CU * VF ^ 2) := by ring
      have hc3 : C2 * C1 * Real.sqrt CU * T ≤ A := by
        have : 0 ≤ C4 * CU := by positivity
        have : 0 ≤ C3 * Real.sqrt (2 ^ d) * T := by positivity
        linarith
      calc PDE.eLpMeanNormOn S1 2 (f - fv)
          ≤ ENNReal.ofReal (C2 * C1 * Real.sqrt
              ((volume.real S1)⁻¹ * ∫ p in U, euclideanSq (gw p))) := hL
        _ ≤ ENNReal.ofReal (C2 * C1 * Real.sqrt CU * VF) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mul_assoc (C2 * C1)]
            exact mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = ENNReal.ofReal (C2 * C1 * Real.sqrt CU) * ENNReal.ofReal VF :=
            ENNReal.ofReal_mul (by positivity)
        _ ≤ ENNReal.ofReal (C2 * C1 * Real.sqrt CU) * (ENNReal.ofReal T * NG) :=
            mul_le_mul' le_rfl hFG
        _ = ENNReal.ofReal (C2 * C1 * Real.sqrt CU * T) * NG := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal A * NG := mul_le_mul' (ENNReal.ofReal_le_ofReal hc3) le_rfl
        _ ≤ _ := le_self_add
  · -- `f_{x,r} = f`, radii below the scale
    replace hρx := not_lt.1 hρx
    have hcmp := h4 ρ ue hρpos hρ hue x r hr hρx S1 hS1m inter_subset_left hS10
    have hfL2 : MemLp f 2 (volume.restrict S1) :=
      memLp_lemma715F hρc hρpos hue (hUb.subset inter_subset_right)
    have hbd : ∀ y ∈ S1, ‖f y‖ₑ ≤ ENNReal.ofReal (C4 * scalarRms volume S1 f) := fun y hy => by
      rw [Real.enorm_of_nonneg (hf0 y)]
      exact ENNReal.ofReal_le_ofReal (hcmp y hy.1)
    refine ⟨f, ?_, ?_, ?_⟩
    · refine memLp_top_of_bound hfm.aestronglyMeasurable (C4 * scalarRms volume S1 f)
        ((ae_restrict_iff' hS1m).2 (Filter.Eventually.of_forall fun y hy => ?_))
      rw [Real.norm_of_nonneg (hf0 y)]
      exact hcmp y hy.1
    · have hvol := eLpMeanNormOn_le_of_volume_le hS12 hS10 hS2t hCU1 hdoubx
        (s := 2) one_le_two f
      calc PDE.eLpMeanNormOn S1 ⊤ f
          ≤ ENNReal.ofReal (C4 * scalarRms volume S1 f) :=
            eLpMeanNormOn_top_le_ga hS1m hfm.aestronglyMeasurable hbd
        _ = ENNReal.ofReal C4 * PDE.eLpMeanNormOn S1 2 f := by
            rw [eLpMeanNormOn_two_eq_ofReal_scalarRms hS10 hfL2, ENNReal.ofReal_mul hC4.le]
        _ ≤ ENNReal.ofReal C4 * (ENNReal.ofReal CU * NF) := by gcongr
        _ = ENNReal.ofReal (C4 * CU) * NF := by rw [ENNReal.ofReal_mul hC4.le, mul_assoc]
        _ ≤ ENNReal.ofReal A * NF := by
            gcongr
            have : 0 ≤ C3 * Real.sqrt (2 ^ d) * T := by positivity
            have : 0 ≤ C2 * C1 * Real.sqrt CU * T := by positivity
            linarith
        _ ≤ ENNReal.ofReal A * NG + ENNReal.ofReal A * NF := le_add_self
    · rw [sub_self, PDE.eLpMeanNormOn, eLpNorm_zero]
      exact bot_le

/-- `exists_globalApproximation_of_isLipschitzOpenSet` for a Lipschitz domain (Definition B.1). -/
theorem exists_globalApproximation (hd : 1 ≤ d) {Λ CL D : ℝ} (hΛ : 1 ≤ Λ) (hCL : 0 < CL)
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (a : CoefficientField d Λ) (ρ : Vec d → ℝ), (∀ x, 0 < ρ x) →
      (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → LipschitzEstimateAbove a.field ρ CL →
      BoundaryLipschitzEstimateAbove a.field U ρ CL →
      ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d), IsDivergenceFormSolution a.field U u g F →
      H01 U u g → ∀ δ : ℝ, 0 ≤ δ →
      ∀ x ∈ U, ∀ r : ℝ, 0 < r → r < 8 * D →
        ∃ fxr : Vec d → ℝ, MemLp fxr ⊤ (volume.restrict (ball x r ∩ U)) ∧
          PDE.eLpMeanNormOn (ball x r ∩ U) ⊤ fxr ≤
            ENNReal.ofReal A * PDE.eLpMeanNormOn (ball x (2 * r) ∩ U) 2
                (fun y => Real.sqrt (coarsenedMaximalFunction ρ (indicatorSqNorm U F) y).toReal) +
              ENNReal.ofReal A * PDE.eLpMeanNormOn (ball x (2 * r) ∩ U) 2
                (lemma715F ρ (U.indicator u)) ∧
          PDE.eLpMeanNormOn (ball x r ∩ U) 2 (lemma715F ρ (U.indicator u) - fxr) ≤
            ENNReal.ofReal A * PDE.eLpMeanNormOn (ball x (2 * r) ∩ U) 2
                (fun y => Real.sqrt (coarsenedMaximalFunction ρ (indicatorSqNorm U F) y).toReal) +
              ENNReal.ofReal δ * PDE.eLpMeanNormOn (ball x (2 * r) ∩ U) 2
                (lemma715F ρ (U.indicator u)) :=
  exists_globalApproximation_of_isLipschitzOpenSet hd hΛ hCL (IsCkAlphaDomain.isCkAlphaOpenSet hU)
    hUb

end QSH
