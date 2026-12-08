import QuantitativeStochasticHomogenization.Ch07.Sec02.GlobalReplacement
import QuantitativeStochasticHomogenization.AppC.GlobalReverseHolder
import QuantitativeStochasticHomogenization.AppC.GlobalCaccioppoliLemma
import QuantitativeStochasticHomogenization.Ch03.Sec02.HarmonicGrowth
import QuantitativeStochasticHomogenization.Ch01.Sec04.CubePoincare

/-!
# Lemma 7.15, Step 2 on `U`: the Lipschitz estimate at every centre of `U`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 7.2, proof of Lemma 7.15, Step 2, with `Ũ = U` (the global form
`theorem_7_7_global_statement`): "it is analogous to the proof of Lemma 7.2, using this time
Theorem 3.26, to check assumptions (7.31) and (7.32) of Lemma 7.8". The functions `f` and
`f_{x,r}` of Step 2 are built from `r⁻¹ ‖ṽ - (ṽ)_{B_r(y)}‖_{L̲²(B_r(y))}`, where `ṽ = 1_U v` is the
zero extension of `v` and the balls are full balls of `ℝ^d`. This file gives the Lipschitz
estimate for these oscillations at every centre `y ∈ U` (the combination of Theorem 3.3 and
Theorem 3.26 of Remark 3.28), in the form used by Step 4 of the proof of Lemma 7.6
(`exists_lemma76F_replacement_le`, the radii `t ∈ [ρ(y), r)`).

* `scalarRms_indicator_le_inter`: `‖1_U v‖_{L̲²(B)} ≤ ‖v‖_{L̲²(B ∩ U)}`.
* `scalarRms_indicator_le_of_volume_diff`: the reabsorption of the proof of (7.38),
  `‖1_U v‖_{L̲²(B)} ≤ (1 + κ^{1/2}) ‖1_U v - (1_U v)_B‖_{L̲²(B)}` when `|B| ≤ κ |B \ U|`.
* `scalarRms_indicator_le_near_frontier`: for a ball `B_τ(y)` whose centre is at distance
  `< τ` from a boundary point `z`, `τ ≥ ρ(y)`, `6τ ≤ R`, the boundary estimate (3.114) at `z`
  between the radii `3τ` and `R/2`, the interior density of `U` at `z` and the reabsorption with the
  exterior density give `τ⁻¹ ‖ṽ‖_{L̲²(B_τ(y))} ≤ C R⁻¹ ‖ṽ - (ṽ)_{B_R(y)}‖_{L̲²(B_R(y))}`.
* `exists_scaledOscillation_indicator_le`: for `v ∈ H¹(B_R(y) ∩ U)`, `a`-harmonic in
  `B_R(y) ∩ U` and vanishing on `B_R(y) ∩ ∂U`, `y ∈ U`, and `ρ(y) ≤ t ≤ R`,
  `t⁻¹ ‖ṽ - (ṽ)_{B_t(y)}‖_{L̲²(B_t(y))} ≤ C R⁻¹ ‖ṽ - (ṽ)_{B_R(y)}‖_{L̲²(B_R(y))}`, `C = C(d, CL, c)`.
  The radii up to the largest `σ` with `B_σ(y) ⊆ U` use the interior estimate (3.17); from there,
  the ball `B_{2σ}(y)` meets `∂U` and the previous item applies.
* `exists_scaledOscillation_indicator_le_of_H01`: the same for `v ∈ H¹₀(U)`, `a`-harmonic in
  `B_{R'}(x) ∩ U`, at the balls `B_R(y) ⊆ B_{R'}(x)`; this is the form of `v_r = u + w` given by
  `exists_globalReplacement_of_H01` with `R' = 2r`.

The density of `U` at boundary points is the hypothesis `HasBoundaryDensity U c R₀` (true for
bounded Lipschitz domains with any `R₀`, `hasBoundaryDensity_of_isLipschitzDomain`); the radii
are `R ≤ 2R₀`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Small facts -/

private theorem mem_ball_self_bn (y : Vec d) {r : ℝ} (hr : 0 < r) : y ∈ ball y r := by
  show euclideanNorm (y - y) < r
  simpa [euclideanNorm, euclideanSq, dot] using hr

private theorem ball_subset_ball_of_le_bn {y z : Vec d} {r R : ℝ}
    (h : euclideanNorm (y - z) + r ≤ R) : ball y r ⊆ ball z R := fun p hp => by
  have hp' : euclideanNorm (p - y) < r := hp
  show euclideanNorm (p - z) < R
  have h1 := euclideanNorm_sub_le_via y p z
  have h2 := euclideanNorm_sub_comm z y
  linarith

private theorem ball_mono_bn (y : Vec d) {r R : ℝ} (h : r ≤ R) : ball y r ⊆ ball y R :=
  fun _ hp => lt_of_lt_of_le hp h

private theorem volume_real_ball_mul_bn (y z : Vec d) {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    volume.real (ball z (k * r)) = k ^ d * volume.real (ball y r) := by
  rw [volume_real_ball_eq_pow_mul z (mul_pos hk hr), volume_real_ball_eq_pow_mul y hr, mul_pow,
    mul_assoc]

private theorem volume_real_ball_pos_bn (y : Vec d) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball y r) :=
  ENNReal.toReal_pos (volume_ball_ne_zero' y hr) (volume_ball_ne_top' _ _)

/-- `t⁻¹ ‖w - (w)_{B_t(y)}‖_{L̲²(B_t(y))} ≤ t⁻¹ ‖w‖_{L̲²(B_t(y))}`. -/
private theorem scaledOscillation_le_bn {w : Vec d → ℝ} {y : Vec d} {t : ℝ} (ht : 0 < t)
    (hw : MemLp w 2 (volume.restrict (ball y t))) :
    scaledOscillation w y t ≤ t⁻¹ * scalarRms volume (ball y t) w := by
  have h := scalarRms_sub_setAverage_le_sub_const (volume_ball_ne_top' y t) hw 0
  simp only [sub_zero] at h
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.2 ht.le)

/-- **Comparison of oscillations on nested balls**: for `B_t(y) ⊆ B_{t'}(z)` with
`t ≤ t' ≤ k t`, `t⁻¹ ‖w - (w)_{B_t(y)}‖ ≤ k^{1 + d/2} t'⁻¹ ‖w - (w)_{B_{t'}(z)}‖`. -/
private theorem scaledOscillation_le_of_ball_subset_bn {w : Vec d → ℝ} {y z : Vec d}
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

/-! ## The zero extension -/

/-- **`‖1_U v‖_{L̲²(B)} ≤ ‖v‖_{L̲²(B ∩ U)}`** for `|B| < ∞`: the zero extension spreads the same
integral over the larger set `B`. -/
theorem scalarRms_indicator_le_inter {B U : Set (Vec d)} (hU : MeasurableSet U)
    (hB : volume B ≠ ⊤) (v : Vec d → ℝ) :
    scalarRms volume B (U.indicator v) ≤ scalarRms volume (B ∩ U) v := by
  unfold scalarRms
  apply Real.sqrt_le_sqrt
  have hsq : (fun x => (U.indicator v x) ^ 2) = U.indicator (fun x => v x ^ 2) := by
    funext x
    by_cases hx : x ∈ U <;> simp [hx]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hsq, setIntegral_indicator hU]
  have hI : 0 ≤ ∫ x in B ∩ U, v x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hBUt : volume (B ∩ U) ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hB.lt_top).ne
  by_cases h0 : volume.real (B ∩ U) = 0
  · have hz : volume (B ∩ U) = 0 := (measureReal_eq_zero_iff hBUt).1 h0
    rw [Measure.restrict_eq_zero.2 hz]
    simp
  · have hpos : 0 < volume.real (B ∩ U) := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    have hle : volume.real (B ∩ U) ≤ volume.real B := measureReal_mono inter_subset_left hB
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hpos hle) hI

/-- **The reabsorption in the proof of (7.38)**: if `1_U v` vanishes on the part `B \ U` of `B`
and `|B| ≤ κ |B \ U|`, then `‖1_U v‖_{L̲²(B)} ≤ (1 + κ^{1/2}) ‖1_U v - (1_U v)_B‖_{L̲²(B)}`. The mean
`m = (1_U v)_B` satisfies `|m| = ‖1_U v - m‖_{L̲²(B \ U)} ≤ κ^{1/2} ‖1_U v - m‖_{L̲²(B)}`. -/
theorem scalarRms_indicator_le_of_volume_diff {B U : Set (Vec d)} (hBm : MeasurableSet B)
    (hU : MeasurableSet U) (hB0 : volume B ≠ 0) (hBt : volume B ≠ ⊤) {v : Vec d → ℝ}
    (hv : MemLp (U.indicator v) 2 (volume.restrict B)) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hD0 : volume (B \ U) ≠ 0) (hκ : volume.real B ≤ κ * volume.real (B \ U)) :
    scalarRms volume B (U.indicator v) ≤
      (1 + Real.sqrt κ) *
        scalarRms volume B (fun x => U.indicator v x - ⨍ y in B, U.indicator v y) := by
  have hfin : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hBt
  set m : ℝ := ⨍ y in B, U.indicator v y with hm
  have hc : MemLp (fun _ : Vec d => m) 2 (volume.restrict B) := memLp_const m
  have hfm : MemLp (fun x => U.indicator v x - m) 2 (volume.restrict B) := hv.sub hc
  have hDt : volume (B \ U) ≠ ⊤ := ((measure_mono Set.sdiff_subset).trans_lt hBt.lt_top).ne
  have hconst : ∀ (S : Set (Vec d)) (c : ℝ), volume S ≠ 0 → volume S ≠ ⊤ →
      scalarRms volume S (fun _ => c) = |c| := by
    intro S c h0 ht
    show Real.sqrt (⨍ _ in S, c ^ 2) = |c|
    rw [setAverage_const h0 ht, Real.sqrt_sq_eq_abs]
  have hmD : |m| = scalarRms volume (B \ U) (fun x => U.indicator v x - m) := by
    have hae : ∀ᵐ x ∂(volume.restrict (B \ U)), U.indicator v x - m = -m := by
      refine (ae_restrict_iff' (hBm.diff hU)).2 (Filter.Eventually.of_forall fun x hx => ?_)
      rw [Set.indicator_of_notMem hx.2, zero_sub]
    rw [scalarRms_congr_ae hae, hconst _ _ hD0 hDt, abs_neg]
  have hsub := scalarRms_le_sqrt_mul_of_subset Set.sdiff_subset hD0 hBt hκ hκ0
    (g := fun x => U.indicator v x - m) hfm.integrable_sq
  have hdec : scalarRms volume B (U.indicator v) =
      scalarRms volume B (fun x => (U.indicator v x - m) + m) := by
    congr 1
    funext x
    ring
  have hadd : scalarRms volume B (fun x => (U.indicator v x - m) + m) ≤
      scalarRms volume B (fun x => U.indicator v x - m) + scalarRms volume B (fun _ => m) :=
    scalarRms_add_le hfm hc
  rw [hconst B m hB0 hBt] at hadd
  rw [hdec]
  calc scalarRms volume B (fun x => (U.indicator v x - m) + m)
      ≤ scalarRms volume B (fun x => U.indicator v x - m) + |m| := hadd
    _ ≤ scalarRms volume B (fun x => U.indicator v x - m) +
          Real.sqrt κ * scalarRms volume B (fun x => U.indicator v x - m) := by
        rw [hmD]
        exact add_le_add le_rfl hsub
    _ = (1 + Real.sqrt κ) * scalarRms volume B (fun x => U.indicator v x - m) := by ring

/-! ## Balls near the boundary -/

/-- **A ball near the boundary** (Theorem 3.26 at a boundary point and the reabsorption): let `ρ`
be 2-Lipschitz, with the boundary estimate on `U` above `ρ` (constant `CL`) and boundary density
`c` up to the radius `R₀`. Let `z ∈ ∂U`, `|y - z| < τ`, `ρ(y) ≤ τ`, `6τ ≤ R ≤ 2R₀`, and let
`v ∈ H¹(B_R(y) ∩ U)` vanish on `B_R(y) ∩ ∂U` and solve `-∇·(a∇v) = 0` in `B_R(y) ∩ U`. Then, with
`ṽ = 1_U v`, `τ⁻¹ ‖ṽ‖_{L̲²(B_τ(y))} ≤ C R⁻¹ ‖ṽ - (ṽ)_{B_R(y)}‖_{L̲²(B_R(y))}`,
`C = 6 CL 3^{d/2} κ^{1/2} (1 + κ^{1/2})`, `κ = 2^d / c`. -/
theorem scalarRms_indicator_le_near_frontier {a : Vec d → Mat d} {ρ : Vec d → ℝ}
    {U : Set (Vec d)} {CL c R₀ : ℝ} (hCL : 0 < CL) (hc : 0 < c) (hUo : IsOpen U)
    (hρ : ∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y))
    (hB : BoundaryLipschitzEstimateAbove a U ρ CL) (hden : HasBoundaryDensity U c R₀)
    {v : Vec d → ℝ} {gv : Vec d → Vec d} {y z : Vec d} {R τ : ℝ} (hz : z ∈ frontier U)
    (hyz : euclideanNorm (y - z) < τ) (hτ : ρ y ≤ τ) (hτR : 6 * τ ≤ R) (hR₀ : R ≤ 2 * R₀)
    (hH : H1 (ball y R ∩ U) v gv) (hV : VanishesOnFrontierWithin (ball y R) U v gv)
    (hdiv : HasWeakDivergence (ball y R ∩ U) (fun p => (a p).mulVec (gv p)) (fun _ => 0)) :
    τ⁻¹ * scalarRms volume (ball y τ) (U.indicator v) ≤
      6 * CL * Real.sqrt (3 ^ d) * Real.sqrt (2 ^ d / c) * (1 + Real.sqrt (2 ^ d / c)) *
        scaledOscillation (U.indicator v) y R := by
  have hτ0 : 0 < τ := lt_of_le_of_lt (Real.sqrt_nonneg _) hyz
  have hR : 0 < R := by linarith
  have hR2 : 0 < R / 2 := by linarith
  have hUm : MeasurableSet U := hUo.measurableSet
  have hRne : R ≠ 0 := hR.ne'
  have hcne : c ≠ 0 := hc.ne'
  set κ : ℝ := 2 ^ d / c with hκdef
  have hκ0 : 0 ≤ κ := by rw [hκdef]; positivity
  have hρz : ρ z ≤ 3 * τ := by
    have h1 := (abs_le.1 (hρ z y)).2
    have h2 := euclideanNorm_sub_comm z y
    linarith
  have hsub1 : ball y τ ⊆ ball z (3 * τ) := ball_subset_ball_of_le_bn (by linarith)
  have hsub2 : ball z (R / 2) ⊆ ball y R := ball_subset_ball_of_le_bn (by
    rw [euclideanNorm_sub_comm z y]
    linarith)
  have hsub3 : ball z (3 * τ) ⊆ ball z (R / 2) := ball_mono_bn z (by linarith)
  have hfR : MemLp (U.indicator v) 2 (volume.restrict (ball y R)) := by
    rw [memLp_indicator_iff_restrict hUm, Measure.restrict_restrict hUm, inter_comm]
    exact hH.1
  -- Step A: from `B_τ(y)` to `B_{3τ}(z)`, then to `B_{3τ}(z) ∩ U`
  have hA : scalarRms volume (ball y τ) (U.indicator v) ≤
      Real.sqrt (3 ^ d) * scalarRms volume (ball z (3 * τ)) (U.indicator v) :=
    scalarRms_le_sqrt_mul_of_subset hsub1 (volume_ball_ne_zero' y hτ0) (volume_ball_ne_top' z _)
      (volume_real_ball_mul_bn y z (by norm_num : (0 : ℝ) < 3) hτ0).le (by positivity)
      (hfR.mono_measure (Measure.restrict_mono (hsub3.trans hsub2) le_rfl)).integrable_sq
  have hA' := scalarRms_indicator_le_inter (B := ball z (3 * τ)) hUm (volume_ball_ne_top' _ _) v
  -- Step C: the boundary estimate at `z`
  have hBz := hB z hz (R / 2) (by linarith) v gv (hH.mono (inter_subset_inter_left U hsub2))
    (HasWeakGradient.mono hsub2 hV)
    (TwoScale.hasWeakDivergence_mono (inter_subset_inter_left U hsub2) hdiv) (3 * τ)
    (by positivity) hρz (by linarith)
  -- Step D: the interior density at `z`
  have hden1 := (hden z hz (R / 2) hR2 (by linarith)).1
  have hden2 := (hden z hz (R / 2) hR2 (by linarith)).2
  have hVz := volume_real_ball_pos_bn z hR2
  have hRy : volume.real (ball y R) = 2 ^ d * volume.real (ball z (R / 2)) := by
    have h := volume_real_ball_mul_bn z y (by norm_num : (0 : ℝ) < 2) hR2
    rwa [show 2 * (R / 2) = R by ring] at h
  have hκz : ∀ s : ℝ, c * volume.real (ball z (R / 2)) ≤ s → volume.real (ball y R) ≤ κ * s := by
    intro s hs
    rw [hRy, hκdef]
    calc 2 ^ d * volume.real (ball z (R / 2))
        = 2 ^ d / c * (c * volume.real (ball z (R / 2))) := by field_simp
      _ ≤ 2 ^ d / c * s := mul_le_mul_of_nonneg_left hs (by positivity)
  have hpos1 : 0 < volume.real (ball z (R / 2) ∩ U) := lt_of_lt_of_le (mul_pos hc hVz) hden1
  have hD0 : volume (ball z (R / 2) ∩ U) ≠ 0 := fun h0 => by
    simp [measureReal_def, h0] at hpos1
  have hcongr : scalarRms volume (ball z (R / 2) ∩ U) v =
      scalarRms volume (ball z (R / 2) ∩ U) (U.indicator v) := by
    refine scalarRms_congr_ae ((ae_restrict_iff' ((measurableSet_ball' z _).inter hUm)).2
      (Filter.Eventually.of_forall fun p hp => ?_))
    rw [Set.indicator_of_mem hp.2]
  have hD : scalarRms volume (ball z (R / 2) ∩ U) v ≤
      Real.sqrt κ * scalarRms volume (ball y R) (U.indicator v) := by
    rw [hcongr]
    exact scalarRms_le_sqrt_mul_of_subset (inter_subset_left.trans hsub2) hD0
      (volume_ball_ne_top' y R) (hκz _ hden1) hκ0 hfR.integrable_sq
  -- Step E: the reabsorption with the exterior density at `z`
  have hext : c * volume.real (ball z (R / 2)) ≤ volume.real (ball y R \ U) :=
    hden2.trans (measureReal_mono (Set.sdiff_subset_sdiff_left hsub2)
      (((measure_mono Set.sdiff_subset).trans_lt (volume_ball_ne_top' y R).lt_top).ne))
  have hpos2 : 0 < volume.real (ball y R \ U) := lt_of_lt_of_le (mul_pos hc hVz) hext
  have hE0 : volume (ball y R \ U) ≠ 0 := fun h0 => by
    simp [measureReal_def, h0] at hpos2
  have hE := scalarRms_indicator_le_of_volume_diff (measurableSet_ball' y R) hUm
    (volume_ball_ne_zero' y hR) (volume_ball_ne_top' y R) hfR hκ0 hE0 (hκz _ hext)
  have hF : scalarRms volume (ball y R)
      (fun x => U.indicator v x - ⨍ p in ball y R, U.indicator v p) =
      R * scaledOscillation (U.indicator v) y R := by
    unfold scaledOscillation
    rw [mul_inv_cancel_left₀ hR.ne']
  -- combination
  have hs3 : 0 ≤ Real.sqrt (3 ^ d) := Real.sqrt_nonneg _
  have hsκ : 0 ≤ Real.sqrt κ := Real.sqrt_nonneg _
  have hCR : 0 ≤ CL / (R / 2) := div_nonneg hCL.le hR2.le
  calc τ⁻¹ * scalarRms volume (ball y τ) (U.indicator v)
      ≤ τ⁻¹ * (Real.sqrt (3 ^ d) * scalarRms volume (ball z (3 * τ) ∩ U) v) :=
        mul_le_mul_of_nonneg_left (hA.trans (mul_le_mul_of_nonneg_left hA' hs3))
          (inv_nonneg.2 hτ0.le)
    _ = 3 * Real.sqrt (3 ^ d) * (1 / (3 * τ) * scalarRms volume (ball z (3 * τ) ∩ U) v) := by
        ring
    _ ≤ 3 * Real.sqrt (3 ^ d) * (CL / (R / 2) * scalarRms volume (ball z (R / 2) ∩ U) v) :=
        mul_le_mul_of_nonneg_left hBz (by positivity)
    _ ≤ 3 * Real.sqrt (3 ^ d) * (CL / (R / 2) *
          (Real.sqrt κ * ((1 + Real.sqrt κ) * (R * scaledOscillation (U.indicator v) y R)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hCR) (by positivity)
        rw [← hF]
        exact hD.trans (mul_le_mul_of_nonneg_left hE hsκ)
    _ = 6 * CL * Real.sqrt (3 ^ d) * Real.sqrt κ * (1 + Real.sqrt κ) *
          scaledOscillation (U.indicator v) y R := by
        field_simp
        ring

/-! ## The estimate at every centre of `U` (Remark 3.28) -/

/-- **The Lipschitz estimate for the zero extension at every centre of `U`** (Theorems 3.3 and
3.26 combined as in Remark 3.28): for `CL > 0` and `c > 0` there is `C(d, CL, c)` such that for
every coefficient field `a`, every positive 2-Lipschitz `ρ`, every open `U` with boundary density
`c` up to the radius `R₀`, the interior and boundary Lipschitz estimates above `ρ` with constant
`CL`, every `y ∈ U`, `R ≤ 2R₀`, every `v ∈ H¹(B_R(y) ∩ U)` vanishing on `B_R(y) ∩ ∂U` and solving
`-∇·(a∇v) = 0` in `B_R(y) ∩ U`, and every `t ∈ [ρ(y), R]`,
`t⁻¹ ‖ṽ - (ṽ)_{B_t(y)}‖_{L̲²(B_t(y))} ≤ C R⁻¹ ‖ṽ - (ṽ)_{B_R(y)}‖_{L̲²(B_R(y))}` with `ṽ = 1_U v`. -/
theorem exists_scaledOscillation_indicator_le {CL c : ℝ} (hCL : 0 < CL) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Vec d → Mat d) (ρ : Vec d → ℝ) (U : Set (Vec d)) (R₀ : ℝ),
      (∀ x, 0 < ρ x) → (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → IsOpen U →
      LipschitzEstimateAbove a ρ CL → BoundaryLipschitzEstimateAbove a U ρ CL →
      HasBoundaryDensity U c R₀ →
      ∀ (v : Vec d → ℝ) (gv : Vec d → Vec d) (y : Vec d) (R : ℝ), y ∈ U → R ≤ 2 * R₀ →
      H1 (ball y R ∩ U) v gv → VanishesOnFrontierWithin (ball y R) U v gv →
      HasWeakDivergence (ball y R ∩ U) (fun p => (a p).mulVec (gv p)) (fun _ => 0) →
      ∀ t : ℝ, ρ y ≤ t → t ≤ R →
        scaledOscillation (U.indicator v) y t ≤ C * scaledOscillation (U.indicator v) y R := by
  set KB : ℝ := 6 * CL * Real.sqrt (3 ^ d) * Real.sqrt (2 ^ d / c) * (1 + Real.sqrt (2 ^ d / c))
    with hKB
  set A : ℝ := 12 * Real.sqrt (12 ^ d) with hA
  set B2 : ℝ := 2 * Real.sqrt (2 ^ d) * KB with hB2
  have hKB0 : 0 ≤ KB := by rw [hKB]; positivity
  have hA0 : 0 < A := by rw [hA]; positivity
  have hB20 : 0 ≤ B2 := by rw [hB2]; positivity
  refine ⟨(CL + 1) * (A + B2 + KB), mul_pos (by linarith) (by linarith), ?_⟩
  intro a ρ U R₀ hρpos hρ hUo hLip hBd hden v gv y R hy hR₀ hH hV hdiv t hρt htR
  set C : ℝ := (CL + 1) * (A + B2 + KB) with hC
  have ht : 0 < t := (hρpos y).trans_le hρt
  have hR : 0 < R := ht.trans_le htR
  have hUm : MeasurableSet U := hUo.measurableSet
  have hfR : MemLp (U.indicator v) 2 (volume.restrict (ball y R)) := by
    rw [memLp_indicator_iff_restrict hUm, Measure.restrict_restrict hUm, inter_comm]
    exact hH.1
  have hmemB : ∀ s : ℝ, s ≤ R → MemLp (U.indicator v) 2 (volume.restrict (ball y s)) :=
    fun s hs => hfR.mono_measure (Measure.restrict_mono (fun p hp => lt_of_lt_of_le hp hs) le_rfl)
  have hosc0 : 0 ≤ scaledOscillation (U.indicator v) y R :=
    scaledOscillation_nonneg _ y hR.le
  have hfin : ∀ X : ℝ, X ≤ C → X * scaledOscillation (U.indicator v) y R ≤
      C * scaledOscillation (U.indicator v) y R := fun X hX =>
    mul_le_mul_of_nonneg_right hX hosc0
  have hCL1 : 0 ≤ CL * B2 := mul_nonneg hCL.le hB20
  have hCL2 : 0 ≤ CL * KB := mul_nonneg hCL.le hKB0
  have hCL3 : 0 ≤ CL * A := mul_nonneg hCL.le hA0.le
  have hCeq : C = CL * A + CL * B2 + CL * KB + A + B2 + KB := by rw [hC]; ring
  have hAle : A ≤ C := by rw [hCeq]; linarith
  have hCLAle : CL * A ≤ C := by rw [hCeq]; linarith
  have hCLBle : CL * B2 ≤ C := by rw [hCeq]; linarith
  have hKBle : KB ≤ C := by rw [hCeq]; linarith
  -- the interior estimate (3.17) on a ball of `U`
  have hint : ∀ σ : ℝ, t ≤ σ → σ ≤ R → ball y σ ⊆ U →
      scaledOscillation (U.indicator v) y t ≤ CL * scaledOscillation (U.indicator v) y σ := by
    intro σ htσ hσR hσU
    have hsubσ : ball y σ ⊆ ball y R ∩ U := fun p hp => ⟨lt_of_lt_of_le hp hσR, hσU hp⟩
    have hH' := hH.mono hsubσ
    have hL := (hLip y σ (hρt.trans htσ) v gv hH'.1 (fun i => hH'.2.1.eval i) hH'.2.2
      (TwoScale.hasWeakDivergence_mono hsubσ hdiv) t ht hρt htσ).1
    have hcg : ∀ s : ℝ, s ≤ σ →
        scaledOscillation (U.indicator v) y s = scaledOscillation v y s := fun s hs =>
      scaledOscillation_congr_ae ((ae_restrict_iff' (measurableSet_ball' y s)).2
        (Filter.Eventually.of_forall fun p hp =>
          Set.indicator_of_mem (hσU (lt_of_lt_of_le hp hs)) v))
    rw [hcg t htσ, hcg σ le_rfl]
    calc scaledOscillation v y t
        = 1 / t * scalarRms volume (ball y t) (fun q => v q - ⨍ p in ball y t, v p) := by
          simp only [scaledOscillation, one_div]
      _ ≤ CL / σ * scalarRms volume (ball y σ) (fun q => v q - ⨍ p in ball y σ, v p) := hL
      _ = CL * scaledOscillation v y σ := by
          simp only [scaledOscillation]
          ring
  by_cases h1 : R ≤ 12 * t
  · -- large radii: comparison of the two balls
    have h := scaledOscillation_le_of_ball_subset_bn hfR ht htR h1
      (fun p hp => lt_of_lt_of_le hp htR)
    exact h.trans (hfin _ hAle)
  have ht12 : t < R / 12 := by linarith [not_le.1 h1]
  by_cases h2 : ball y (R / 12) ⊆ U
  · -- `B_{R/12}(y) ⊆ U`: interior estimate, then comparison
    have hR12 : 0 < R / 12 := by linarith
    have hi := hint (R / 12) ht12.le (by linarith) h2
    have hc12 := scaledOscillation_le_of_ball_subset_bn hfR hR12 (by linarith)
      (by linarith : R ≤ 12 * (R / 12)) (ball_mono_bn y (by linarith))
    calc scaledOscillation (U.indicator v) y t
        ≤ CL * scaledOscillation (U.indicator v) y (R / 12) := hi
      _ ≤ CL * (A * scaledOscillation (U.indicator v) y R) :=
          mul_le_mul_of_nonneg_left hc12 hCL.le
      _ = (CL * A) * scaledOscillation (U.indicator v) y R := by ring
      _ ≤ C * scaledOscillation (U.indicator v) y R := hfin _ hCLAle
  by_cases h3 : ball y t ⊆ U
  · -- the largest ball `B_σ(y) ⊆ U`, `σ ≤ R/12`, and a boundary point in `B_{2σ}(y)`
    obtain ⟨S, hmemS⟩ : ∃ S : Set ℝ, ∀ s : ℝ, s ∈ S ↔ (t ≤ s ∧ s ≤ R / 12 ∧ ball y s ⊆ U) :=
      ⟨{s | t ≤ s ∧ s ≤ R / 12 ∧ ball y s ⊆ U}, fun s => Iff.rfl⟩
    have htS : t ∈ S := (hmemS t).2 ⟨le_rfl, ht12.le, h3⟩
    have hSbdd : BddAbove S := ⟨R / 12, fun s hs => ((hmemS s).1 hs).2.1⟩
    obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = sSup S := ⟨_, rfl⟩
    have htσ : t ≤ σ := hσ ▸ le_csSup hSbdd htS
    have hσR : σ ≤ R / 12 := hσ ▸ csSup_le ⟨t, htS⟩ fun s hs => ((hmemS s).1 hs).2.1
    have hσ0 : 0 < σ := ht.trans_le htσ
    have hσU : ball y σ ⊆ U := fun p hp => by
      have hp' : euclideanNorm (p - y) < sSup S := hσ ▸ hp
      obtain ⟨s, hs, hps⟩ := exists_lt_of_lt_csSup ⟨t, htS⟩ hp'
      exact ((hmemS s).1 hs).2.2 hps
    have h2σ : ¬ ball y (2 * σ) ⊆ U := by
      intro h
      by_cases hle : 2 * σ ≤ R / 12
      · have hmem : 2 * σ ∈ S := (hmemS _).2 ⟨by linarith, hle, h⟩
        have := le_csSup hSbdd hmem
        rw [← hσ] at this
        linarith
      · have hlt := not_le.1 hle
        have hsubR : ball y (R / 12) ⊆ ball y (2 * σ) := fun p hp => lt_of_lt_of_le hp hlt.le
        exact h2 (hsubR.trans h)
    obtain ⟨z, hz, hzB⟩ := exists_mem_frontier_of_not_subset hUo
      (isPreconnected_ball y (by linarith)) ⟨y, mem_ball_self_bn y (by linarith), hy⟩ h2σ
    have hyz : euclideanNorm (y - z) < 2 * σ := by
      have : euclideanNorm (z - y) < 2 * σ := hzB
      rwa [euclideanNorm_sub_comm z y] at this
    have hBN := scalarRms_indicator_le_near_frontier hCL hc hUo hρ hBd hden hz hyz
      (by linarith) (by linarith) hR₀ hH hV hdiv
    have hi := hint σ htσ (by linarith) hσU
    have hσ2 : 0 < 2 * σ := by linarith
    have hsq := scalarRms_le_sqrt_mul_of_subset
      (ball_mono_bn y (by linarith : σ ≤ 2 * σ))
      (volume_ball_ne_zero' y hσ0) (volume_ball_ne_top' y _)
      (volume_real_ball_mul_bn y y (by norm_num : (0 : ℝ) < 2) hσ0).le (by positivity)
      (hmemB (2 * σ) (by linarith)).integrable_sq
    have hlo := scaledOscillation_le_bn hσ0 (hmemB σ (by linarith))
    have hs2 : 0 ≤ Real.sqrt (2 ^ d) := Real.sqrt_nonneg _
    calc scaledOscillation (U.indicator v) y t
        ≤ CL * scaledOscillation (U.indicator v) y σ := hi
      _ ≤ CL * (σ⁻¹ * scalarRms volume (ball y σ) (U.indicator v)) :=
          mul_le_mul_of_nonneg_left hlo hCL.le
      _ ≤ CL * (σ⁻¹ * (Real.sqrt (2 ^ d) *
            scalarRms volume (ball y (2 * σ)) (U.indicator v))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (inv_nonneg.2 hσ0.le))
            hCL.le
      _ = CL * (2 * Real.sqrt (2 ^ d)) *
            ((2 * σ)⁻¹ * scalarRms volume (ball y (2 * σ)) (U.indicator v)) := by
          ring
      _ ≤ CL * (2 * Real.sqrt (2 ^ d)) * (KB * scaledOscillation (U.indicator v) y R) :=
          mul_le_mul_of_nonneg_left hBN (by positivity)
      _ = (CL * B2) * scaledOscillation (U.indicator v) y R := by
          rw [hB2]
          ring
      _ ≤ C * scaledOscillation (U.indicator v) y R := hfin _ hCLBle
  · -- `B_t(y)` meets `∂U`
    obtain ⟨z, hz, hzB⟩ := exists_mem_frontier_of_not_subset hUo (isPreconnected_ball y ht)
      ⟨y, mem_ball_self_bn y ht, hy⟩ h3
    have hyz : euclideanNorm (y - z) < t := by
      have : euclideanNorm (z - y) < t := hzB
      rwa [euclideanNorm_sub_comm z y] at this
    have hBN := scalarRms_indicator_le_near_frontier hCL hc hUo hρ hBd hden hz hyz hρt
      (by linarith) hR₀ hH hV hdiv
    have hlo := scaledOscillation_le_bn ht (hmemB t htR)
    exact hlo.trans (hBN.trans (hfin _ hKBle))

/-- **The estimate at every centre of `U`, for `v ∈ H¹₀(U)`**: under the hypotheses of
`exists_scaledOscillation_indicator_le`, with `U` bounded, for `v ∈ H¹₀(U)` solving
`-∇·(a∇v) = 0` in `B_{R'}(x) ∩ U`, every `y ∈ U` and `R ≤ 2R₀` with `B_R(y) ⊆ B_{R'}(x)`, and every
`t ∈ [ρ(y), R]`, `t⁻¹ ‖ṽ - (ṽ)_{B_t(y)}‖_{L̲²(B_t(y))} ≤ C R⁻¹ ‖ṽ - (ṽ)_{B_R(y)}‖_{L̲²(B_R(y))}`,
`ṽ = 1_U v`. This is the form of `v_r = u + w` of `exists_globalReplacement_of_H01` (`R' = 2r`). -/
theorem exists_scaledOscillation_indicator_le_of_H01 {CL c : ℝ} (hCL : 0 < CL) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Vec d → Mat d) (ρ : Vec d → ℝ) (U : Set (Vec d)) (R₀ : ℝ),
      (∀ x, 0 < ρ x) → (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → IsOpen U →
      Bornology.IsBounded U → LipschitzEstimateAbove a ρ CL →
      BoundaryLipschitzEstimateAbove a U ρ CL → HasBoundaryDensity U c R₀ →
      ∀ (v : Vec d → ℝ) (gv : Vec d → Vec d) (x : Vec d) (R' : ℝ), H01 U v gv →
      HasWeakDivergence (ball x R' ∩ U) (fun p => (a p).mulVec (gv p)) (fun _ => 0) →
      ∀ (y : Vec d) (R : ℝ), y ∈ U → R ≤ 2 * R₀ → ball y R ⊆ ball x R' →
      ∀ t : ℝ, ρ y ≤ t → t ≤ R →
        scaledOscillation (U.indicator v) y t ≤ C * scaledOscillation (U.indicator v) y R := by
  obtain ⟨C, hC, h⟩ := exists_scaledOscillation_indicator_le (d := d) hCL hc
  refine ⟨C, hC, ?_⟩
  intro a ρ U R₀ hρpos hρ hUo hUb hLip hBd hden v gv x R' hv hdiv y R hy hR₀ hsub t hρt htR
  exact h a ρ U R₀ hρpos hρ hUo hLip hBd hden v gv y R hy hR₀
    (hv.h1.mono inter_subset_right)
    (hv.vanishesOnFrontierWithin hUo hUb (isOpen_ball y R) (isBounded_ball y R))
    (TwoScale.hasWeakDivergence_mono (inter_subset_inter_left U hsub) hdiv) t hρt htR

end QSH
