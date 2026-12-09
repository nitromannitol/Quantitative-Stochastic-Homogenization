import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma76Setup
import QuantitativeStochasticHomogenization.Ch07.Sec01.CoarsenedMaximal
import QuantitativeStochasticHomogenization.AppB.StarShapedRiesz
import QuantitativeStochasticHomogenization.AppC.ReverseHolder
import QuantitativeStochasticHomogenization.Ch03.Sec03.ScalarRmsCalculus
import QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergy
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma415Iteration
import QuantitativeStochasticHomogenization.Ch01.Sec05.Theorem117

/-!
# Lemma 7.6, Step 5 and the uniform `L²` bound of `f`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 7.1, proof of Lemma 7.6: the estimate (7.27) and its consequences (7.23) and the bound of
`f` used in Step 6, for the function `f = lemma76F ρ u g` of Step 1 (`Lemma76Setup.lean`).

* The exponent `2_*` of (7.27) is `lowerSobolevExponent d`, as printed: `2d/(d+2)` for `d > 2`
  and `3/2` for `d = 2` (and `1` for `d = 1`, outside the book). `exists_sobolevPoincare_ball` is
  the Sobolev–Poincaré inequality on balls
  `‖w - (w)_{B_t(y)}‖_{L̲²(B_t(y))} ≤ C t ‖∇w‖_{L̲^{2_*}(B_t(y))}` (the convex Sobolev–Poincaré
  inequality: for `d > 2` with the Sobolev conjugate `2`; for `d = 2` with the Sobolev conjugate
  `6` of `3/2`, then Hölder's inequality `L̲² ≤ L̲⁶`; for `d = 1`, the Riesz potential bound).
* Step 5, (7.27) as printed, with the coarsened maximal function `M_ρ` (`ρ = εX(·/ε)` in the book):
  `exists_ofReal_scaledOscillation_le_coarsenedMaximalFunction`,
  `t⁻¹ ‖w - (w)_{B_t(y)}‖_{L̲²(B_t(y))} ≤ C M_ρ(1_{B_1}|∇w|^{2_*})(y)^{1/2_*}` for `B_t(y) ⊆ B_1` and
  `ρ(y) ≤ 8t`, which covers every radius `t ∈ [ρ(y) ∧ 1/8, 1/8]` of `f(y)` when `ρ(y) ≤ 1` (for
  `t ≤ ρ(y)` the average over `B_t(y)` is compared with the radius `ρ(y)`,
  `average_ball_le_mul_coarsenedMaximalFunction`). Pointwise for `f`:
  `exists_ofReal_abs_lemma76F_sub_le`,
  `|f_u(y) - f_v(y)| ≤ C M_ρ(1_{B_1}|∇u - ∇v|^{2_*})(y)^{1/2_*} + ‖∇u - ∇v‖_{L̲²(B_1)}` for
  `y ∈ B_{7/8}`, `ρ(y) ≤ 1` (the triangle inequality, then (7.27)).
* The display after (7.27): `M_ρ ≤ M` (`coarsenedMaximalFunction_le_maximalFunction`) and the
  strong `(2/2_*, 2/2_*)` estimate of Lemma D.4 (`lintegral_maximalFunction_rpow_le`), giving the
  `L²` bound `exists_eLpMeanNormOn_two_le_of_maximal`; with it, (7.23) in `L̲²`:
  `exists_eLpMeanNormOn_lemma76F_sub_le`, for any two `u, v ∈ H¹(B_1)` on a ball where `ρ ≤ 1`;
  with `v = v_r` of Step 3 and the energy bound (7.24) this is (7.23).
* The uniform bound (the bound of Step 6, a filled gap: the book uses `f ∈ L²(B_1)` without
  comment): `eLpMeanNormOn_lemma76F_le`, `‖f‖_{L̲²(B_R(z))} ≤ C R^{-d/2} ‖∇u‖_{L̲²(B_1)}` for
  `B_R(z) ⊆ B_{7/8}`, `R ≤ 1`, from the oscillation bound with the plain maximal function
  `M(1_{B_1}|∇u|^{2_*})` (`exists_ofReal_scaledOscillation_le`, pointwise
  `exists_ofReal_lemma76F_le`), since there `ρ(y)` is not bounded.

The maximal functions are those of `1_{B_1}|∇w|^{2_*}`, as in (7.18), since `u` is given on `B_1`
only; for `w = u - v_r` this is `|∇w|^{2_*}` itself, `∇w` vanishing outside `B_{2r}(x)`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem euclideanNorm_nonneg_76 (x : Vec d) : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _

/-! ## Normalized norms -/

/-- The normalized `L²` norm as a Lebesgue integral. -/
theorem eLpMeanNormOn_two_eq_lintegral {U : Set (Vec d)} {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict U)) :
    PDE.eLpMeanNormOn U 2 f = ((volume U)⁻¹ * ∫⁻ y in U, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hf' : AEStronglyMeasurable f (PDE.normalizedVolumeOn U) := by
    unfold PDE.normalizedVolumeOn PDE.volumeOn
    exact hf.smul_measure _
  unfold PDE.eLpMeanNormOn
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf']
  unfold PDE.normalizedVolumeOn PDE.volumeOn
  rw [lintegral_smul_measure, smul_eq_mul, ENNReal.toReal_ofNat]

/-- A lower bound for the normalized `L²` norm by a pointwise lower bound. -/
theorem ofReal_le_eLpMeanNormOn_two {U : Set (Vec d)} (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤)
    (hU : MeasurableSet U) {f : Vec d → ℝ} {c : ℝ} (h : ∀ y ∈ U, c ≤ f y) :
    ENNReal.ofReal c ≤ PDE.eLpMeanNormOn U 2 f := by
  have := PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (pos_iff_ne_zero.2 hU0)
    (lt_top_iff_ne_top.2 hUt)
  have hae : ∀ᵐ y ∂(PDE.normalizedVolumeOn U), c ≤ f y := by
    unfold PDE.normalizedVolumeOn PDE.volumeOn
    exact Measure.ae_smul_measure ((ae_restrict_iff' hU).2 (Filter.Eventually.of_forall h)) _
  calc ENNReal.ofReal c
      = eLpNorm (fun _ : Vec d => ENNReal.ofReal c) 2 (PDE.normalizedVolumeOn U) := by
        rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero _), measure_univ,
          ENNReal.one_rpow, mul_one, enorm_eq_self]
    _ ≤ PDE.eLpMeanNormOn U 2 f := by
        unfold PDE.eLpMeanNormOn
        refine eLpNorm_mono_enorm_ae aestronglyMeasurable_const (hae.mono fun y hy => ?_)
        rw [enorm_eq_self, Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hy.trans (le_abs_self _))

/-! ## Sobolev–Poincaré on balls with the exponent `2_*` -/

/-- **The exponent `2_*` of (7.27)**, as printed (AKM 17790-17797): `2d/(d+2)` for `d > 2` and
`3/2` for `d = 2`; for `d = 1` (outside the book) it is `1`. -/
def lowerSobolevExponent (d : ℕ) : ℝ := if d = 2 then 3 / 2 else max 1 (2 * d / (d + 2))

theorem one_le_lowerSobolevExponent (d : ℕ) : 1 ≤ lowerSobolevExponent d := by
  unfold lowerSobolevExponent
  split_ifs
  · norm_num
  · exact le_max_left _ _

theorem lowerSobolevExponent_lt_two (d : ℕ) : lowerSobolevExponent d < 2 := by
  unfold lowerSobolevExponent
  split_ifs
  · norm_num
  · refine max_lt one_lt_two ?_
    rw [div_lt_iff₀ (by positivity)]
    linarith

theorem integralAverage_eq_setAverage (U : Set (Vec d)) (w : Vec d → ℝ) :
    PDE.integralAverage U w = ⨍ z in U, w z := by
  rw [setAverage_eq, smul_eq_mul, measureReal_def]
  rfl

private theorem sobolevPoincare_ball_of_three_le (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (t : ℝ), 0 < t → ∀ (w : Vec d → ℝ) (gw : Vec d → Vec d),
      H1 (ball y t) w gw →
      PDE.eLpMeanNormOn (ball y t) 2 (fun z => w z - ⨍ z' in ball y t, w z') ≤
        ENNReal.ofReal (C * t) * PDE.eLpMeanNormOn (ball y t)
          (ENNReal.ofReal (lowerSobolevExponent d)) (fun z => euclideanNorm (gw z)) := by
  obtain ⟨C, hC, hSP⟩ := PDE.exists_convexSobolevPoincare_constant d (by omega)
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  set s : ℝ := 2 * d / (d + 2) with hs
  have hs1 : 1 ≤ s := by rw [hs, le_div_iff₀ (by positivity)]; linarith
  have hsd : s < d := by rw [hs, div_lt_iff₀ (by positivity)]; nlinarith
  have hs2 : s < 2 := by rw [hs, div_lt_iff₀ (by positivity)]; linarith
  have hlow : lowerSobolevExponent d = s := by
    unfold lowerSobolevExponent
    rw [ite_eq_right (by omega)]
    exact max_eq_right hs1
  have hconj : PDE.sobolevConjugate d s = 2 := by
    unfold PDE.sobolevConjugate
    rw [hs]
    have h1 : (d : ℝ) + 2 ≠ 0 := by positivity
    have h2 : (d : ℝ) - 2 * d / (d + 2) = d ^ 2 / (d + 2) := by field_simp; ring
    have h3 : (d : ℝ) ^ 2 ≠ 0 := by positivity
    rw [h2]
    field_simp
  set γ : ℝ := s * ((d : ℝ) - 1) / ((d : ℝ) - s) with hγdef
  have hγ : 0 < γ := div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  refine ⟨C * γ * 2, by positivity, fun y t ht w gw hH => ?_⟩
  have hball := ball_eq_euclideanBall y ht
  have hfin : IsFiniteMeasure (volume.restrict (ball y t)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' y t)
  have hsle : ENNReal.ofReal s ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal hs2.le
  have hu := hH.1.mono_exponent hsle
  have hg : ∀ i, MemLp (fun z => gw z i) (ENNReal.ofReal s) (volume.restrict (ball y t)) :=
    fun i => (hH.2.1.eval i).mono_exponent hsle
  have hwg := hH.2.2
  rw [hball] at hu hg hwg ⊢
  let W : PDE.W1pFunction (PDE.euclideanBall y t) (ENNReal.ofReal s) :=
    { toFun := w
      grad := gw
      memLp := hu
      gradMemLp := hg
      hasWeakGradient := fun i φ h1 h2 h3 => (hwg i).2.2 φ ⟨h1, h2, h3⟩ }
  have h := hSP s hs1 hsd (PDE.euclideanBall y t) (2 * t)
    (PDE.isOpenBoundedConvexDomain_euclideanBall y ht) ⟨y, PDE.center_mem_euclideanBall y ht⟩
    (PDE.hasEuclideanDiameterLE_euclideanBall y ht) W
  rw [hconj, ENNReal.ofReal_ofNat] at h
  rw [hlow, ← integralAverage_eq_setAverage, show C * γ * 2 * t = C * γ * (2 * t) by ring]
  exact h

/-- For `d = 2` (`2_* = 3/2`): the convex Sobolev–Poincaré inequality with exponent `3/2`, whose
Sobolev conjugate is `6`, then Hölder's inequality `‖·‖_{L̲²} ≤ ‖·‖_{L̲⁶}` on the ball. -/
private theorem sobolevPoincare_ball_two :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec 2) (t : ℝ), 0 < t → ∀ (w : Vec 2 → ℝ) (gw : Vec 2 → Vec 2),
      H1 (ball y t) w gw →
      PDE.eLpMeanNormOn (ball y t) 2 (fun z => w z - ⨍ z' in ball y t, w z') ≤
        ENNReal.ofReal (C * t) * PDE.eLpMeanNormOn (ball y t)
          (ENNReal.ofReal (lowerSobolevExponent 2)) (fun z => euclideanNorm (gw z)) := by
  obtain ⟨C, hC, hSP⟩ := PDE.exists_convexSobolevPoincare_constant 2 le_rfl
  have hlow : lowerSobolevExponent 2 = 3 / 2 := by
    unfold lowerSobolevExponent
    rw [ite_eq_left rfl]
  have hconj : PDE.sobolevConjugate 2 (3 / 2) = 6 := by
    unfold PDE.sobolevConjugate
    norm_num
  have h3 : (3 / 2 * (((2 : ℕ) : ℝ) - 1) / (((2 : ℕ) : ℝ) - 3 / 2)) = 3 := by norm_num
  refine ⟨C * 3 * 2, by positivity, fun y t ht w gw hH => ?_⟩
  have hball := ball_eq_euclideanBall y ht
  have hfin : IsFiniteMeasure (volume.restrict (ball y t)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' y t)
  -- Hölder: `L̲²` below `L̲⁶` on the ball
  have hmono : PDE.eLpMeanNormOn (ball y t) 2 (fun z => w z - ⨍ z' in ball y t, w z') ≤
      PDE.eLpMeanNormOn (ball y t) (ENNReal.ofReal 6) (fun z => w z - ⨍ z' in ball y t, w z') := by
    have := PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top
      (pos_iff_ne_zero.2 (volume_ball_ne_zero' y ht)) (lt_top_iff_ne_top.2 (volume_ball_ne_top' y t))
    unfold PDE.eLpMeanNormOn
    refine eLpNorm_le_eLpNorm_of_exponent_le ?_
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine hmono.trans ?_
  have hsle : ENNReal.ofReal (3 / 2) ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hu := hH.1.mono_exponent hsle
  have hg : ∀ i, MemLp (fun z => gw z i) (ENNReal.ofReal (3 / 2)) (volume.restrict (ball y t)) :=
    fun i => (hH.2.1.eval i).mono_exponent hsle
  have hwg := hH.2.2
  rw [hball] at hu hg hwg ⊢
  let W : PDE.W1pFunction (PDE.euclideanBall y t) (ENNReal.ofReal (3 / 2)) :=
    { toFun := w
      grad := gw
      memLp := hu
      gradMemLp := hg
      hasWeakGradient := fun i φ h1 h2 h3 => (hwg i).2.2 φ ⟨h1, h2, h3⟩ }
  have h := hSP (3 / 2) (by norm_num) (by norm_num) (PDE.euclideanBall y t) (2 * t)
    (PDE.isOpenBoundedConvexDomain_euclideanBall y ht) ⟨y, PDE.center_mem_euclideanBall y ht⟩
    (PDE.hasEuclideanDiameterLE_euclideanBall y ht) W
  rw [hconj, h3] at h
  rw [hlow, ← integralAverage_eq_setAverage, show C * 3 * 2 * t = C * 3 * (2 * t) by ring]
  exact h

private theorem sobolevPoincare_ball_one :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec 1) (t : ℝ), 0 < t → ∀ (w : Vec 1 → ℝ) (gw : Vec 1 → Vec 1),
      H1 (ball y t) w gw →
      PDE.eLpMeanNormOn (ball y t) 2 (fun z => w z - ⨍ z' in ball y t, w z') ≤
        ENNReal.ofReal (C * t) * PDE.eLpMeanNormOn (ball y t)
          (ENNReal.ofReal (lowerSobolevExponent 1)) (fun z => euclideanNorm (gw z)) := by
  have hlow : lowerSobolevExponent 1 = 1 := by
    unfold lowerSobolevExponent
    rw [ite_eq_right (by norm_num)]
    norm_num
  refine ⟨2, two_pos, fun y t ht w gw hH => ?_⟩
  rw [hlow, ENNReal.ofReal_one]
  have hB0 := volume_ball_ne_zero' y ht
  have hBt := volume_ball_ne_top' y t
  have hBm := measurableSet_ball' y t
  have hfin : IsFiniteMeasure (volume.restrict (ball y t)) := isFiniteMeasure_restrict.2 hBt
  have hBc : Convex ℝ (ball y t) := by
    rw [ball_eq_euclideanBall y ht]; exact PDE.convex_euclideanBall y t
  have hBD : PDE.HasEuclideanDiameterLE (ball y t) (2 * t) := by
    rw [ball_eq_euclideanBall y ht]; exact PDE.hasEuclideanDiameterLE_euclideanBall y ht
  let W : PDE.W1pFunction (ball y t) 1 :=
    { toFun := w
      grad := gw
      memLp := hH.1.mono_exponent one_le_two
      gradMemLp := fun i => (hH.2.1.eval i).mono_exponent one_le_two
      hasWeakGradient := fun i φ h1 h2 h3 => (hH.2.2 i).2.2 φ ⟨h1, h2, h3⟩ }
  have hR := ae_ofReal_abs_sub_integralAverage_le_lintegralRieszOn_of_starShaped one_pos
    (isOpen_ball y t) (isBounded_ball y t) hBD (isOpen_ball y t) hBc ⟨y, mem_ball_self y ht⟩
    (fun a ha b hb => hBc.segment_subset ha hb) W
  set K : ℝ≥0∞ := ∫⁻ z in ball y t, ENNReal.ofReal (euclideanNorm (gw z)) with hK
  have hker : ∀ x, PDE.lintegralRieszOn (ball y t)
      (fun z => ENNReal.ofReal (PDE.vecEuclideanNorm (W.grad z))) x = K := by
    intro x
    unfold PDE.lintegralRieszOn
    simp only [Nat.cast_one, sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    rfl
  set K₀ : ℝ≥0∞ := ENNReal.ofReal ((2 * t) ^ 1 / (((1 : ℕ) : ℝ) * (volume (ball y t)).toReal)) * K
    with hK₀
  have hpt : ∀ᵐ x ∂(volume.restrict (ball y t)),
      ENNReal.ofReal |w x - ⨍ z' in ball y t, w z'| ≤ K₀ := by
    refine hR.mono fun x hx => ?_
    rw [hker, integralAverage_eq_setAverage] at hx
    exact hx
  have := PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (pos_iff_ne_zero.2 hB0)
    (lt_top_iff_ne_top.2 hBt)
  have hpt' : ∀ᵐ x ∂(PDE.normalizedVolumeOn (ball y t)),
      ‖w x - ⨍ z' in ball y t, w z'‖ₑ ≤ ‖K₀‖ₑ := by
    unfold PDE.normalizedVolumeOn PDE.volumeOn
    refine Measure.ae_smul_measure (hpt.mono fun x hx => ?_) _
    rw [Real.enorm_eq_ofReal_abs, enorm_eq_self]
    exact hx
  have hmeas : AEStronglyMeasurable (fun x => w x - ⨍ z' in ball y t, w z')
      (PDE.normalizedVolumeOn (ball y t)) := by
    unfold PDE.normalizedVolumeOn PDE.volumeOn
    exact (hH.1.aestronglyMeasurable.sub aestronglyMeasurable_const).smul_measure _
  have hgm : AEStronglyMeasurable (fun z => euclideanNorm (gw z))
      (PDE.normalizedVolumeOn (ball y t)) := by
    unfold PDE.normalizedVolumeOn PDE.volumeOn
    exact (continuous_euclideanNorm_of_vec.comp_aestronglyMeasurable
      hH.2.1.aestronglyMeasurable).smul_measure _
  have hone : PDE.eLpMeanNormOn (ball y t) 1 (fun z => euclideanNorm (gw z)) =
      (volume (ball y t))⁻¹ * K := by
    unfold PDE.eLpMeanNormOn
    rw [eLpNorm_one_eq_lintegral_enorm hgm]
    unfold PDE.normalizedVolumeOn PDE.volumeOn
    rw [lintegral_smul_measure, smul_eq_mul, hK]
    congr 1
    refine lintegral_congr fun z => ?_
    exact Real.enorm_of_nonneg (euclideanNorm_nonneg_76 _)
  calc PDE.eLpMeanNormOn (ball y t) 2 (fun z => w z - ⨍ z' in ball y t, w z')
      ≤ eLpNorm (fun _ : Vec 1 => K₀) 2 (PDE.normalizedVolumeOn (ball y t)) := by
        unfold PDE.eLpMeanNormOn
        exact eLpNorm_mono_enorm_ae hmeas hpt'
    _ = K₀ := by
        rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero _), measure_univ,
          ENNReal.one_rpow, mul_one, enorm_eq_self]
    _ = ENNReal.ofReal (2 * t) * PDE.eLpMeanNormOn (ball y t) 1
          (fun z => euclideanNorm (gw z)) := by
        rw [hone, hK₀, pow_one, Nat.cast_one, one_mul, div_eq_mul_inv,
          ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hB0 hBt), ENNReal.ofReal_toReal hBt,
          mul_assoc]

/-- **Sobolev–Poincaré on balls with the exponent `2_*`** (AKM 17788-17797): for `d ≥ 1`,
`‖w - (w)_{B_t(y)}‖_{L̲²(B_t(y))} ≤ C t ‖∇w‖_{L̲^{2_*}(B_t(y))}` for `w ∈ H¹(B_t(y))`, `C = C(d)`. -/
theorem exists_sobolevPoincare_ball (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (t : ℝ), 0 < t → ∀ (w : Vec d → ℝ) (gw : Vec d → Vec d),
      H1 (ball y t) w gw →
      PDE.eLpMeanNormOn (ball y t) 2 (fun z => w z - ⨍ z' in ball y t, w z') ≤
        ENNReal.ofReal (C * t) * PDE.eLpMeanNormOn (ball y t)
          (ENNReal.ofReal (lowerSobolevExponent d)) (fun z => euclideanNorm (gw z)) := by
  rcases Nat.lt_or_ge d 2 with h | h
  · obtain rfl : d = 1 := by omega
    exact sobolevPoincare_ball_one
  · rcases h.eq_or_lt with h2 | h2
    · subst h2
      exact sobolevPoincare_ball_two
    · exact sobolevPoincare_ball_of_three_le h2

/-! ## (7.27): the oscillations and the maximal function of `1_{B_1}|∇w|^{2_*}` -/

/-- The function `1_{B_1} |G|^s` whose maximal function enters (7.27). -/
def indicatorNormRpow (s : ℝ) (G : Vec d → Vec d) : Vec d → ℝ :=
  (ball (0 : Vec d) 1).indicator fun x => euclideanNorm (G x) ^ s

/-- The normalized `L^s` norm of `|G|` on a ball `B_t(y) ⊆ B_1` is at most
`M(1_{B_1}|G|^s)(y)^{1/s}`. -/
theorem eLpMeanNormOn_le_maximalFunction_rpow {s : ℝ} (hs : 0 < s) {G : Vec d → Vec d}
    (hG : AEStronglyMeasurable G (volume.restrict (ball (0 : Vec d) 1))) {y : Vec d} {t : ℝ}
    (ht : 0 < t) (hsub : ball y t ⊆ ball (0 : Vec d) 1) :
    PDE.eLpMeanNormOn (ball y t) (ENNReal.ofReal s) (fun z => euclideanNorm (G z)) ≤
      maximalFunction (indicatorNormRpow s G) y ^ (1 / s) := by
  have hm : AEStronglyMeasurable (fun z => euclideanNorm (G z))
      (PDE.normalizedVolumeOn (ball y t)) := by
    unfold PDE.normalizedVolumeOn PDE.volumeOn
    exact ((continuous_euclideanNorm_of_vec.comp_aestronglyMeasurable hG).mono_measure
      (Measure.restrict_mono hsub le_rfl)).smul_measure _
  unfold PDE.eLpMeanNormOn
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top
    hm, ENNReal.toReal_ofReal hs.le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  unfold PDE.normalizedVolumeOn PDE.volumeOn
  rw [lintegral_smul_measure, smul_eq_mul]
  have heq : ∫⁻ z in ball y t, ‖euclideanNorm (G z)‖ₑ ^ s =
      ∫⁻ z in ball y t, ‖indicatorNormRpow s G z‖ₑ := by
    refine setLIntegral_congr_fun (measurableSet_ball' y t) (fun z hz => ?_)
    rw [indicatorNormRpow, indicator_of_mem (hsub hz),
      Real.enorm_of_nonneg (euclideanNorm_nonneg_76 _),
      Real.enorm_of_nonneg (Real.rpow_nonneg (euclideanNorm_nonneg_76 _) _),
      ENNReal.ofReal_rpow_of_nonneg (euclideanNorm_nonneg_76 _) hs.le]
  rw [heq]
  unfold maximalFunction
  exact le_iSup₂_of_le t ht le_rfl

/-- **(7.27) on one ball**: for `w ∈ H¹(B_1)` and `B_t(y) ⊆ B_1`,
`t⁻¹ ‖w - (w)_{B_t(y)}‖_{L̲²(B_t(y))} ≤ C M(1_{B_1}|∇w|^{2_*})(y)^{1/2_*}`, `C = C(d)`. -/
theorem exists_ofReal_scaledOscillation_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Vec d → ℝ) (gw : Vec d → Vec d), H1 (ball (0 : Vec d) 1) w gw →
      ∀ (y : Vec d) (t : ℝ), 0 < t → ball y t ⊆ ball (0 : Vec d) 1 →
        ENNReal.ofReal (scaledOscillation w y t) ≤
          ENNReal.ofReal C * maximalFunction (indicatorNormRpow (lowerSobolevExponent d) gw) y ^
            (1 / lowerSobolevExponent d) := by
  obtain ⟨C, hC, hSP⟩ := exists_sobolevPoincare_ball hd
  refine ⟨C, hC, fun w gw hH y t ht hsub => ?_⟩
  have hmono : volume.restrict (ball y t) ≤ volume.restrict (ball (0 : Vec d) 1) :=
    Measure.restrict_mono hsub le_rfl
  have hHy : H1 (ball y t) w gw :=
    ⟨hH.1.mono_measure hmono, hH.2.1.mono_measure hmono, HasWeakGradient.mono hsub hH.2.2⟩
  have hfin : IsFiniteMeasure (volume.restrict (ball y t)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' y t)
  have hm : MemLp (fun z => w z - ⨍ z' in ball y t, w z') 2 (volume.restrict (ball y t)) :=
    hHy.1.sub (memLp_const _)
  have hrms := eLpMeanNormOn_two_eq_ofReal_scalarRms (volume_ball_ne_zero' y ht) hm
  have h1 := hSP y t ht w gw hHy
  rw [hrms] at h1
  have h2 := eLpMeanNormOn_le_maximalFunction_rpow
    (lt_of_lt_of_le one_pos (one_le_lowerSobolevExponent d)) hH.2.1.aestronglyMeasurable ht hsub
  unfold scaledOscillation
  rw [ENNReal.ofReal_mul (inv_nonneg.2 ht.le)]
  calc ENNReal.ofReal t⁻¹ * ENNReal.ofReal (scalarRms volume (ball y t)
        (fun z => w z - ⨍ z' in ball y t, w z'))
      ≤ ENNReal.ofReal t⁻¹ * (ENNReal.ofReal (C * t) *
          maximalFunction (indicatorNormRpow (lowerSobolevExponent d) gw) y ^
            (1 / lowerSobolevExponent d)) :=
        mul_le_mul_right (h1.trans (mul_le_mul_right h2 _)) _
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le),
          show t⁻¹ * (C * t) = C by field_simp]

/-- The normalized `L^s` norm of `|G|` on a ball `B_t(y) ⊆ B_1` with `ρ(y) ≤ 8t` is at most
`(8^d M_ρ(1_{B_1}|G|^s)(y))^{1/s}`: for `t > ρ(y)` the average over `B_t(y)` enters `M_ρ`, and
for `t ≤ ρ(y)` it is at most `(ρ(y)/t)^d ≤ 8^d` times `M_ρ` (comparison with the radius `ρ(y)`). -/
theorem eLpMeanNormOn_le_coarsenedMaximalFunction_rpow {s : ℝ} (hs : 0 < s) {G : Vec d → Vec d}
    (hG : AEStronglyMeasurable G (volume.restrict (ball (0 : Vec d) 1))) (ρ : Vec d → ℝ)
    {y : Vec d} {t : ℝ} (ht : 0 < t) (hρt : ρ y ≤ 8 * t)
    (hsub : ball y t ⊆ ball (0 : Vec d) 1) :
    PDE.eLpMeanNormOn (ball y t) (ENNReal.ofReal s) (fun z => euclideanNorm (G z)) ≤
      (ENNReal.ofReal (8 ^ d) * coarsenedMaximalFunction ρ (indicatorNormRpow s G) y) ^ (1 / s) := by
  have hm : AEStronglyMeasurable (fun z => euclideanNorm (G z))
      (PDE.normalizedVolumeOn (ball y t)) := by
    unfold PDE.normalizedVolumeOn PDE.volumeOn
    exact ((continuous_euclideanNorm_of_vec.comp_aestronglyMeasurable hG).mono_measure
      (Measure.restrict_mono hsub le_rfl)).smul_measure _
  unfold PDE.eLpMeanNormOn
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top
    hm, ENNReal.toReal_ofReal hs.le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  unfold PDE.normalizedVolumeOn PDE.volumeOn
  rw [lintegral_smul_measure, smul_eq_mul]
  have heq : ∫⁻ z in ball y t, ‖euclideanNorm (G z)‖ₑ ^ s =
      ∫⁻ z in ball y t, ‖indicatorNormRpow s G z‖ₑ := by
    refine setLIntegral_congr_fun (measurableSet_ball' y t) (fun z hz => ?_)
    rw [indicatorNormRpow, indicator_of_mem (hsub hz),
      Real.enorm_of_nonneg (euclideanNorm_nonneg_76 _),
      Real.enorm_of_nonneg (Real.rpow_nonneg (euclideanNorm_nonneg_76 _) _),
      ENNReal.ofReal_rpow_of_nonneg (euclideanNorm_nonneg_76 _) hs.le]
  rw [heq]
  rcases lt_or_ge (ρ y) t with h | h
  · have h8 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (8 ^ d) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by norm_num))
    calc (volume (ball y t))⁻¹ * ∫⁻ z in ball y t, ‖indicatorNormRpow s G z‖ₑ
        ≤ coarsenedMaximalFunction ρ (indicatorNormRpow s G) y :=
          average_ball_le_coarsenedMaximalFunction ρ _ y ht h
      _ = 1 * coarsenedMaximalFunction ρ (indicatorNormRpow s G) y := (one_mul _).symm
      _ ≤ ENNReal.ofReal (8 ^ d) * coarsenedMaximalFunction ρ (indicatorNormRpow s G) y :=
          mul_le_mul' h8 le_rfl
  · refine (average_ball_le_mul_coarsenedMaximalFunction ρ _ y ht h).trans
      (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)
    exact pow_le_pow_left₀ (div_nonneg (ht.le.trans h) ht.le) ((div_le_iff₀ ht).2 hρt) d

/-- **(7.27) on one ball, with the coarsened maximal function** (AKM 17798-17800): for
`w ∈ H¹(B_1)`, `B_t(y) ⊆ B_1` and `ρ(y) ≤ 8t`,
`t⁻¹ ‖w - (w)_{B_t(y)}‖_{L̲²(B_t(y))} ≤ C M_ρ(1_{B_1}|∇w|^{2_*})(y)^{1/2_*}`, `C = C(d)`
(Sobolev–Poincaré with the exponent `2_*`). -/
theorem exists_ofReal_scaledOscillation_le_coarsenedMaximalFunction (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : Vec d → ℝ) (w : Vec d → ℝ) (gw : Vec d → Vec d),
      H1 (ball (0 : Vec d) 1) w gw →
      ∀ (y : Vec d) (t : ℝ), 0 < t → ρ y ≤ 8 * t → ball y t ⊆ ball (0 : Vec d) 1 →
        ENNReal.ofReal (scaledOscillation w y t) ≤
          ENNReal.ofReal C * coarsenedMaximalFunction ρ
            (indicatorNormRpow (lowerSobolevExponent d) gw) y ^ (1 / lowerSobolevExponent d) := by
  obtain ⟨C, hC, hSP⟩ := exists_sobolevPoincare_ball hd
  set s := lowerSobolevExponent d with hsdef
  have hs0 : 0 < s := lt_of_lt_of_le one_pos (one_le_lowerSobolevExponent d)
  have hK : 0 < (8 ^ d : ℝ) ^ (1 / s) := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C * (8 ^ d : ℝ) ^ (1 / s), mul_pos hC hK, fun ρ w gw hH y t ht hρt hsub => ?_⟩
  have hmono : volume.restrict (ball y t) ≤ volume.restrict (ball (0 : Vec d) 1) :=
    Measure.restrict_mono hsub le_rfl
  have hHy : H1 (ball y t) w gw :=
    ⟨hH.1.mono_measure hmono, hH.2.1.mono_measure hmono, HasWeakGradient.mono hsub hH.2.2⟩
  have hfin : IsFiniteMeasure (volume.restrict (ball y t)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' y t)
  have hm : MemLp (fun z => w z - ⨍ z' in ball y t, w z') 2 (volume.restrict (ball y t)) :=
    hHy.1.sub (memLp_const _)
  have hrms := eLpMeanNormOn_two_eq_ofReal_scalarRms (volume_ball_ne_zero' y ht) hm
  have h1 := hSP y t ht w gw hHy
  rw [hrms] at h1
  have h2 := eLpMeanNormOn_le_coarsenedMaximalFunction_rpow hs0 hH.2.1.aestronglyMeasurable ρ ht
    hρt hsub
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at h2
  unfold scaledOscillation
  rw [ENNReal.ofReal_mul (inv_nonneg.2 ht.le)]
  calc ENNReal.ofReal t⁻¹ * ENNReal.ofReal (scalarRms volume (ball y t)
        (fun z => w z - ⨍ z' in ball y t, w z'))
      ≤ ENNReal.ofReal t⁻¹ * (ENNReal.ofReal (C * t) * (ENNReal.ofReal ((8 ^ d : ℝ) ^ (1 / s)) *
          coarsenedMaximalFunction ρ (indicatorNormRpow s gw) y ^ (1 / s))) :=
        mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl h2))
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le),
          ← ENNReal.ofReal_mul (by positivity), show t⁻¹ * (C * t) = C by field_simp]

/-- **The strong `(2/s, 2/s)` estimate (Lemma D.4) for `M(1_{B_1}|G|^s)`**, `1 ≤ s < 2`:
`∫ M(1_{B_1}|G|^s)^{2/s} ≤ K ∫_{B_1} |G|²`. -/
theorem lintegral_maximalFunction_rpow_le {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ G : Vec d → Vec d, MemLp G 2 (volume.restrict (ball (0 : Vec d) 1)) →
      ∫⁻ y, maximalFunction (indicatorNormRpow s G) y ^ (2 / s) ≤
        ENNReal.ofReal K * ∫⁻ y in ball (0 : Vec d) 1, ENNReal.ofReal (euclideanSq (G y)) := by
  have hs0 : 0 < s := by linarith
  set q : ℝ := 2 / s with hqdef
  have hq1 : 1 < q := by rw [hqdef, lt_div_iff₀ hs0]; linarith
  have hq0 : 0 < q := by linarith
  have hp1 : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hq0).2 hq1
  set Km : ℝ≥0∞ := ENNReal.ofReal (maximalConstant d (ENNReal.ofReal q)) ^ q with hKm
  have hKmt : Km ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top
  refine ⟨Km.toReal, ENNReal.toReal_nonneg, fun G hG => ?_⟩
  rw [ENNReal.ofReal_toReal hKmt]
  set h := indicatorNormRpow s G with hhdef
  have hGn : MemLp (fun y => euclideanNorm (G y)) 2 (volume.restrict (ball (0 : Vec d) 1)) :=
    memLp_euclideanNorm_of_coord (fun i => hG.eval i)
  have hpow : MemLp (fun y => euclideanNorm (G y) ^ s) (ENNReal.ofReal q)
      (volume.restrict (ball (0 : Vec d) 1)) := by
    have h1 := hGn.norm_rpow_div (ENNReal.ofReal s)
    rw [ENNReal.toReal_ofReal hs0.le] at h1
    have e : (2 : ℝ≥0∞) / ENNReal.ofReal s = ENNReal.ofReal q := by
      rw [hqdef, ENNReal.ofReal_div_of_pos hs0, ENNReal.ofReal_ofNat]
    have e2 : (fun y => ‖euclideanNorm (G y)‖ ^ s) = fun y => euclideanNorm (G y) ^ s :=
      funext fun y => by rw [Real.norm_of_nonneg (euclideanNorm_nonneg_76 _)]
    rwa [e, e2] at h1
  have hh : MemLp h (ENNReal.ofReal q) volume := by
    rw [hhdef, indicatorNormRpow, memLp_indicator_iff_restrict (measurableSet_ball' 0 1)]
    exact hpow
  have hD := lemmaD4 hp1 hh
  have hM : AEStronglyMeasurable (maximalFunction h) volume :=
    (measurable_maximalFunction h).aestronglyMeasurable
  have hq0' : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have e1 : ∫⁻ y, maximalFunction h y ^ q =
      eLpNorm (maximalFunction h) (ENNReal.ofReal q) volume ^ q := by
    rw [eLpNorm_eq_eLpNorm' hq0' ENNReal.ofReal_ne_top hM, ENNReal.toReal_ofReal hq0.le,
      ← lintegral_rpow_enorm_eq_rpow_eLpNorm' hq0]
    simp only [enorm_eq_self]
  have e2 : eLpNorm h (ENNReal.ofReal q) volume ^ q =
      ∫⁻ y in ball (0 : Vec d) 1, ENNReal.ofReal (euclideanSq (G y)) := by
    rw [eLpNorm_eq_eLpNorm' hq0' ENNReal.ofReal_ne_top hh.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, ← lintegral_rpow_enorm_eq_rpow_eLpNorm' hq0,
      ← lintegral_indicator (measurableSet_ball' 0 1)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ ball (0 : Vec d) 1
    · rw [indicator_of_mem hy, hhdef, indicatorNormRpow, indicator_of_mem hy,
        Real.enorm_of_nonneg (Real.rpow_nonneg (euclideanNorm_nonneg_76 _) _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (euclideanNorm_nonneg_76 _) _) hq0.le,
        ← Real.rpow_mul (euclideanNorm_nonneg_76 _), hqdef, mul_div_cancel₀ _ hs0.ne',
        Real.rpow_two]
      unfold euclideanNorm
      rw [Real.sq_sqrt (euclideanSq_nonneg' _)]
    · rw [indicator_of_notMem hy, hhdef, indicatorNormRpow, indicator_of_notMem hy, enorm_zero,
        ENNReal.zero_rpow_of_pos hq0]
  calc ∫⁻ y, maximalFunction h y ^ q
      = eLpNorm (maximalFunction h) (ENNReal.ofReal q) volume ^ q := e1
    _ ≤ (ENNReal.ofReal (maximalConstant d (ENNReal.ofReal q)) *
          eLpNorm h (ENNReal.ofReal q) volume) ^ q := ENNReal.rpow_le_rpow hD hq0.le
    _ = Km * ∫⁻ y in ball (0 : Vec d) 1, ENNReal.ofReal (euclideanSq (G y)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, e2]

/-- **The `L²` bound from (7.27)**: if `|F| ≤ A M(1_{B_1}|G|^{2_*})^{1/2_*} + b` on `U`, then
`‖F‖_{L̲²(U)} ≤ C (A (|U|⁻¹ ∫_{B_1} |G|²)^{1/2} + b)`, `C = C(d)`. -/
theorem exists_eLpMeanNormOn_two_le_of_maximal :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Vec d → Vec d), MemLp G 2 (volume.restrict (ball (0 : Vec d) 1)) →
      ∀ (U : Set (Vec d)) (F : Vec d → ℝ) (A b : ℝ), MeasurableSet U → volume U ≠ 0 →
        volume U ≠ ⊤ → 0 ≤ A → 0 ≤ b → AEStronglyMeasurable F (volume.restrict U) →
        (∀ y ∈ U, ENNReal.ofReal |F y| ≤ ENNReal.ofReal A *
          maximalFunction (indicatorNormRpow (lowerSobolevExponent d) G) y ^
            (1 / lowerSobolevExponent d) + ENNReal.ofReal b) →
        PDE.eLpMeanNormOn U 2 F ≤ ENNReal.ofReal (C * (A * Real.sqrt
          ((volume.real U)⁻¹ * ∫ y in ball (0 : Vec d) 1, euclideanSq (G y)) + b)) := by
  set s := lowerSobolevExponent d with hsdef
  have hs1 : 1 ≤ s := one_le_lowerSobolevExponent d
  have hs0 : 0 < s := by linarith
  obtain ⟨K, hK0, hK⟩ := lintegral_maximalFunction_rpow_le (d := d) hs1
    (lowerSobolevExponent_lt_two d)
  refine ⟨Real.sqrt (2 * K) + 2, by positivity,
    fun G hG U F A b hU hU0 hUt hA hb hF hpt => ?_⟩
  set M := maximalFunction (indicatorNormRpow s G) with hMdef
  have hMm : Measurable M := measurable_maximalFunction _
  set E := ∫ y in ball (0 : Vec d) 1, euclideanSq (G y) with hEdef
  have hE0 : 0 ≤ E := integral_nonneg fun y => euclideanSq_nonneg' _
  have hEi : Integrable (fun y => euclideanSq (G y)) (volume.restrict (ball (0 : Vec d) 1)) :=
    integrable_dot_of_memLp_two hG hG
  have hEl : ∫⁻ y in ball (0 : Vec d) 1, ENNReal.ofReal (euclideanSq (G y)) = ENNReal.ofReal E :=
    (ofReal_integral_eq_lintegral_ofReal hEi
      (Filter.Eventually.of_forall fun y => euclideanSq_nonneg' _)).symm
  have hVr : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  -- the pointwise bound, squared
  have hsq : ∀ y ∈ U, ‖F y‖ₑ ^ (2 : ℝ) ≤
      2 * ENNReal.ofReal (A ^ 2) * M y ^ (2 / s) + 2 * ENNReal.ofReal (b ^ 2) := by
    intro y hy
    rw [Real.enorm_eq_ofReal_abs]
    calc ENNReal.ofReal |F y| ^ (2 : ℝ)
        ≤ (ENNReal.ofReal A * M y ^ (1 / s) + ENNReal.ofReal b) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (hpt y hy) (by norm_num)
      _ ≤ 2 ^ ((2 : ℝ) - 1) * ((ENNReal.ofReal A * M y ^ (1 / s)) ^ (2 : ℝ) +
            ENNReal.ofReal b ^ (2 : ℝ)) :=
          ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ one_le_two
      _ = 2 * ENNReal.ofReal (A ^ 2) * M y ^ (2 / s) + 2 * ENNReal.ofReal (b ^ 2) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
            ENNReal.ofReal_rpow_of_nonneg hA zero_le_two,
            ENNReal.ofReal_rpow_of_nonneg hb zero_le_two, Real.rpow_two, Real.rpow_two,
            show (1 / s) * 2 = 2 / s by ring, show (2 : ℝ) - 1 = 1 by norm_num,
            ENNReal.rpow_one]
          ring
  -- integrate
  have hint : ∫⁻ y in U, ‖F y‖ₑ ^ (2 : ℝ) ≤
      2 * ENNReal.ofReal (A ^ 2) * (ENNReal.ofReal K * ENNReal.ofReal E) +
        2 * ENNReal.ofReal (b ^ 2) * volume U := by
    calc ∫⁻ y in U, ‖F y‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ y in U, (2 * ENNReal.ofReal (A ^ 2) * M y ^ (2 / s) +
            2 * ENNReal.ofReal (b ^ 2)) := setLIntegral_mono' hU hsq
      _ = 2 * ENNReal.ofReal (A ^ 2) * (∫⁻ y in U, M y ^ (2 / s)) +
            2 * ENNReal.ofReal (b ^ 2) * volume U := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const,
            lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)]
      _ ≤ 2 * ENNReal.ofReal (A ^ 2) * (ENNReal.ofReal K * ENNReal.ofReal E) +
            2 * ENNReal.ofReal (b ^ 2) * volume U := by
          have hI : (∫⁻ y in U, M y ^ (2 / s)) ≤ ENNReal.ofReal K * ENNReal.ofReal E :=
            calc (∫⁻ y in U, M y ^ (2 / s)) ≤ ∫⁻ y, M y ^ (2 / s) := setLIntegral_le_lintegral _ _
              _ ≤ ENNReal.ofReal K * ENNReal.ofReal E := by rw [← hEl]; exact hK G hG
          exact add_le_add_left (mul_le_mul_right hI _) _
  set R : ℝ := (volume.real U)⁻¹ * (2 * A ^ 2 * K * E) + 2 * b ^ 2 with hRdef
  have hQ : (volume U)⁻¹ * ∫⁻ y in U, ‖F y‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal R := by
    have hUe : volume U = ENNReal.ofReal (volume.real U) := by
      rw [measureReal_def, ENNReal.ofReal_toReal hUt]
    have hUi : (volume U)⁻¹ = ENNReal.ofReal (volume.real U)⁻¹ := by
      rw [hUe, ENNReal.ofReal_inv_of_pos hVr]
    calc (volume U)⁻¹ * ∫⁻ y in U, ‖F y‖ₑ ^ (2 : ℝ)
        ≤ (volume U)⁻¹ * (2 * ENNReal.ofReal (A ^ 2) * (ENNReal.ofReal K * ENNReal.ofReal E) +
            2 * ENNReal.ofReal (b ^ 2) * volume U) := mul_le_mul_right hint _
      _ = (volume U)⁻¹ * (2 * ENNReal.ofReal (A ^ 2) * (ENNReal.ofReal K * ENNReal.ofReal E)) +
            2 * ENNReal.ofReal (b ^ 2) := by
          rw [mul_add]
          congr 1
          rw [mul_comm (2 * ENNReal.ofReal (b ^ 2)) (volume U), ← mul_assoc,
            ENNReal.inv_mul_cancel hU0 hUt, one_mul]
      _ = ENNReal.ofReal R := by
          rw [hUi, hRdef, ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat]
          ring
  have hR0 : 0 ≤ R := by positivity
  rw [eLpMeanNormOn_two_eq_lintegral hF]
  calc ((volume U)⁻¹ * ∫⁻ y in U, ‖F y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal R ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hQ (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt R) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hR0 (by norm_num), Real.sqrt_eq_rpow]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        set e := (volume.real U)⁻¹ * E with hedef
        have he0 : 0 ≤ e := by positivity
        have hP : Real.sqrt (2 * K) * A * Real.sqrt e = Real.sqrt (2 * A ^ 2 * K * e) := by
          rw [show 2 * A ^ 2 * K * e = A ^ 2 * (2 * K * e) by ring, Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq hA, Real.sqrt_mul (by positivity) e]
          ring
        have hRe : R = 2 * A ^ 2 * K * e + 2 * b ^ 2 := by rw [hRdef, hedef]; ring
        have hsq1 := Real.sq_sqrt (show 0 ≤ 2 * A ^ 2 * K * e by positivity)
        have hs2 := Real.sqrt_nonneg (2 * A ^ 2 * K * e)
        have hsK := Real.sqrt_nonneg (2 * K)
        have hse := Real.sqrt_nonneg e
        calc Real.sqrt R ≤ Real.sqrt ((Real.sqrt (2 * A ^ 2 * K * e) + 2 * b) ^ 2) := by
              refine Real.sqrt_le_sqrt ?_
              rw [hRe]
              nlinarith
          _ = Real.sqrt (2 * A ^ 2 * K * e) + 2 * b := Real.sqrt_sq (by positivity)
          _ ≤ (Real.sqrt (2 * K) + 2) * (A * Real.sqrt e + b) := by
              rw [← hP]
              nlinarith [mul_nonneg hsK hb, mul_nonneg (mul_nonneg hA hse) zero_le_two]

/-! ## The uniform bound on `f` -/

/-- **(7.27) for `f`**: `f(y) ≤ C M(1_{B_1}|∇u|^{2_*})(y)^{1/2_*} + ‖∇u‖_{L̲²(B_1)}` on `B_{7/8}`. -/
theorem exists_ofReal_lemma76F_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : Vec d → ℝ) (u : Vec d → ℝ) (g : Vec d → Vec d),
      H1 (ball (0 : Vec d) 1) u g → ∀ y : Vec d, euclideanNorm y < 7 / 8 → 0 < ρ y →
        ENNReal.ofReal (lemma76F ρ u g y) ≤
          ENNReal.ofReal C * maximalFunction (indicatorNormRpow (lowerSobolevExponent d) g) y ^
            (1 / lowerSobolevExponent d) + ENNReal.ofReal (vectorRms volume (ball 0 1) g) := by
  obtain ⟨C, hC, hosc⟩ := exists_ofReal_scaledOscillation_le hd
  refine ⟨C, hC, fun ρ u g hH y hy hρ => ?_⟩
  set B := ENNReal.ofReal C * maximalFunction (indicatorNormRpow (lowerSobolevExponent d) g) y ^
    (1 / lowerSobolevExponent d) with hBdef
  by_cases hB : B = ⊤
  · rw [hB, top_add]; exact le_top
  have hc : ∀ t : ℝ, min (ρ y) (1 / 8) ≤ t → t ≤ 1 / 8 → scaledOscillation u y t ≤ B.toReal :=
    fun t ht1 ht2 => (ENNReal.ofReal_le_iff_le_toReal hB).1
      (hosc u g hH y t (lt_of_lt_of_le (lt_min hρ (by norm_num)) ht1) (ball_subset_ball_one hy ht2))
  have hf := lemma76F_le_of_forall (ρ := ρ) (u := u) (g := g) (x := y) hc
  calc ENNReal.ofReal (lemma76F ρ u g y)
      ≤ ENNReal.ofReal (B.toReal + vectorRms volume (ball 0 1) g) := ENNReal.ofReal_le_ofReal hf
    _ ≤ ENNReal.ofReal B.toReal + ENNReal.ofReal (vectorRms volume (ball 0 1) g) :=
        ENNReal.ofReal_add_le
    _ = B + ENNReal.ofReal (vectorRms volume (ball 0 1) g) := by rw [ENNReal.ofReal_toReal hB]

/-- **The uniform `L²` bound of `f`** ((7.27) with `v = 0`, the bound Step 6 needs): for `B_R(z) ⊆
B_{7/8}`, `R ≤ 1`, `‖f‖_{L̲²(B_R(z))} ≤ C R^{-d/2} ‖∇u‖_{L̲²(B_1)}`, `C = C(d)`, for every positive
2-Lipschitz `ρ`. -/
theorem eLpMeanNormOn_lemma76F_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : Vec d → ℝ) (u : Vec d → ℝ) (g : Vec d → Vec d), (∀ x, 0 < ρ x) →
      (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → H1 (ball (0 : Vec d) 1) u g →
      ∀ (z : Vec d) (R : ℝ), 0 < R → R ≤ 1 → ball z R ⊆ ball (0 : Vec d) (7 / 8) →
        PDE.eLpMeanNormOn (ball z R) 2 (lemma76F ρ u g) ≤
          ENNReal.ofReal (C * (Real.sqrt (R ^ d))⁻¹ * vectorRms volume (ball 0 1) g) := by
  obtain ⟨C1, hC1, hpt⟩ := exists_ofReal_lemma76F_le hd
  obtain ⟨C2, hC2, hL2⟩ := exists_eLpMeanNormOn_two_le_of_maximal (d := d)
  refine ⟨C2 * (C1 + 1), by positivity, fun ρ u g hρpos hρ hH z R hR hR1 hsub => ?_⟩
  set V := vectorRms volume (ball (0 : Vec d) 1) g with hVdef
  have hV0 : 0 ≤ V := vectorRms_nonneg _ _
  have hmeas : AEStronglyMeasurable (lemma76F ρ u g) (volume.restrict (ball z R)) :=
    (lemma76F_aestronglyMeasurable hρpos hρ hH).mono_measure (Measure.restrict_mono hsub le_rfl)
  have h := hL2 g hH.2.1 (ball z R) (lemma76F ρ u g) C1 V (measurableSet_ball' z R)
    (volume_ball_ne_zero' z hR) (volume_ball_ne_top' z R) hC1.le hV0 hmeas (fun y hy => by
      have hy' : euclideanNorm y < 7 / 8 := euclideanNorm_lt_of_mem_ball_zero (hsub hy)
      have hf0 : 0 ≤ lemma76F ρ u g y := hV0.trans (vectorRms_le_lemma76F (hρpos y))
      rw [abs_of_nonneg hf0]
      exact hpt ρ u g hH y hy' (hρpos y))
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  -- `|B_R|⁻¹ ∫_{B_1} |∇u|² = R^{-d} V²`
  have hV1 : 0 < volume.real (ball (0 : Vec d) 1) :=
    ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' _ _)
  have hint : ∫ y in ball (0 : Vec d) 1, euclideanSq (g y) =
      volume.real (ball (0 : Vec d) 1) * V ^ 2 := by
    rw [hVdef, vectorRms, Real.sq_sqrt (by
      rw [setAverage_eq]
      exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
        (integral_nonneg fun y => euclideanSq_nonneg' _)), setAverage_eq, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hV1.ne', one_mul]
  have hRd : 0 < R ^ d := pow_pos hR d
  have hsqrt : Real.sqrt ((volume.real (ball z R))⁻¹ * ∫ y in ball (0 : Vec d) 1,
      euclideanSq (g y)) = (Real.sqrt (R ^ d))⁻¹ * V := by
    rw [hint, volume_real_ball_eq_pow_mul z hR,
      show (R ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ * (volume.real (ball (0 : Vec d) 1) *
        V ^ 2) = (R ^ d)⁻¹ * V ^ 2 by field_simp,
      Real.sqrt_mul (inv_nonneg.2 hRd.le), Real.sqrt_inv, Real.sqrt_sq hV0]
  rw [hsqrt]
  have hQ1 : 1 ≤ (Real.sqrt (R ^ d))⁻¹ := by
    rw [one_le_inv₀ (Real.sqrt_pos.2 hRd)]
    calc Real.sqrt (R ^ d) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (pow_le_one₀ hR.le hR1)
      _ = 1 := Real.sqrt_one
  have hQ0 : 0 ≤ (Real.sqrt (R ^ d))⁻¹ := by positivity
  have : V ≤ (Real.sqrt (R ^ d))⁻¹ * V := le_mul_of_one_le_left hV0 hQ1
  calc C2 * (C1 * ((Real.sqrt (R ^ d))⁻¹ * V) + V)
      ≤ C2 * (C1 * ((Real.sqrt (R ^ d))⁻¹ * V) + (Real.sqrt (R ^ d))⁻¹ * V) := by gcongr
    _ = C2 * (C1 + 1) * (Real.sqrt (R ^ d))⁻¹ * V := by ring

/-! ## Step 5, (7.23): the bound for `f - f_{x,r}` -/

theorem scaledOscillation_add_le {u w : Vec d → ℝ} {y : Vec d} {t : ℝ} (ht : 0 < t)
    (hu : MemLp u 2 (volume.restrict (ball y t))) (hw : MemLp w 2 (volume.restrict (ball y t))) :
    scaledOscillation (fun z => u z + w z) y t ≤ scaledOscillation u y t + scaledOscillation w y t := by
  have hfin : IsFiniteMeasure (volume.restrict (ball y t)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' y t)
  have hav : ⨍ z in ball y t, (u z + w z) = (⨍ z in ball y t, u z) + ⨍ z in ball y t, w z :=
    average_fun_add (hu.integrable one_le_two) (hw.integrable one_le_two)
  have e : (fun z => u z + w z - ⨍ z' in ball y t, (u z' + w z')) =
      fun z => (u z - ⨍ z' in ball y t, u z') + (w z - ⨍ z' in ball y t, w z') := by
    funext z; rw [hav]; ring
  show t⁻¹ * scalarRms volume (ball y t) (fun z => u z + w z - ⨍ z' in ball y t, (u z' + w z')) ≤
    t⁻¹ * scalarRms volume (ball y t) (fun z => u z - ⨍ z' in ball y t, u z') +
      t⁻¹ * scalarRms volume (ball y t) (fun z => w z - ⨍ z' in ball y t, w z')
  rw [e, ← mul_add]
  exact mul_le_mul_of_nonneg_left (scalarRms_add_le (hu.sub (memLp_const _))
    (hw.sub (memLp_const _))) (inv_nonneg.2 ht.le)

theorem scaledOscillation_sub_le {u w : Vec d → ℝ} {y : Vec d} {t : ℝ} (ht : 0 < t)
    (hu : MemLp u 2 (volume.restrict (ball y t))) (hw : MemLp w 2 (volume.restrict (ball y t))) :
    scaledOscillation (fun z => u z - w z) y t ≤ scaledOscillation u y t + scaledOscillation w y t := by
  have hfin : IsFiniteMeasure (volume.restrict (ball y t)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' y t)
  have hav : ⨍ z in ball y t, (u z - w z) = (⨍ z in ball y t, u z) - ⨍ z in ball y t, w z :=
    average_fun_sub (hu.integrable one_le_two) (hw.integrable one_le_two)
  have e : (fun z => u z - w z - ⨍ z' in ball y t, (u z' - w z')) =
      fun z => (u z - ⨍ z' in ball y t, u z') - (w z - ⨍ z' in ball y t, w z') := by
    funext z; rw [hav]; ring
  show t⁻¹ * scalarRms volume (ball y t) (fun z => u z - w z - ⨍ z' in ball y t, (u z' - w z')) ≤
    t⁻¹ * scalarRms volume (ball y t) (fun z => u z - ⨍ z' in ball y t, u z') +
      t⁻¹ * scalarRms volume (ball y t) (fun z => w z - ⨍ z' in ball y t, w z')
  rw [e, ← mul_add]
  exact mul_le_mul_of_nonneg_left (scalarRms_sub_le (hu.sub (memLp_const _))
    (hw.sub (memLp_const _))) (inv_nonneg.2 ht.le)

/-- **(7.27), pointwise** (AKM 17788-17800; the triangle inequality, then (7.27) for
`w = u - v`): for `u, v ∈ H¹(B_1)` and `y ∈ B_{7/8}` with `0 < ρ(y) ≤ 1`,
`|f_u(y) - f_v(y)| ≤ C M_ρ(1_{B_1}|∇u - ∇v|^{2_*})(y)^{1/2_*} + ‖∇u - ∇v‖_{L̲²(B_1)}`,
`C = C(d)`. -/
theorem exists_ofReal_abs_lemma76F_sub_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : Vec d → ℝ) (u v : Vec d → ℝ) (g gv : Vec d → Vec d),
      H1 (ball (0 : Vec d) 1) u g → H1 (ball (0 : Vec d) 1) v gv →
      ∀ y : Vec d, euclideanNorm y < 7 / 8 → 0 < ρ y → ρ y ≤ 1 →
        ENNReal.ofReal |lemma76F ρ u g y - lemma76F ρ v gv y| ≤
          ENNReal.ofReal C * coarsenedMaximalFunction ρ (indicatorNormRpow (lowerSobolevExponent d)
            (fun z => g z - gv z)) y ^ (1 / lowerSobolevExponent d) +
          ENNReal.ofReal (vectorRms volume (ball 0 1) (fun z => g z - gv z)) := by
  obtain ⟨C, hC, hosc⟩ := exists_ofReal_scaledOscillation_le_coarsenedMaximalFunction hd
  refine ⟨C, hC, fun ρ u v g gv hu hv y hy hρ hρ1 => ?_⟩
  have hw := hu.sub hv
  set B := ENNReal.ofReal C * coarsenedMaximalFunction ρ
    (indicatorNormRpow (lowerSobolevExponent d) (fun z => g z - gv z)) y ^
      (1 / lowerSobolevExponent d) with hBdef
  by_cases hB : B = ⊤
  · rw [hB, top_add]; exact le_top
  set W := vectorRms volume (ball (0 : Vec d) 1) (fun z => g z - gv z) with hWdef
  have hB10 : volume (ball (0 : Vec d) 1) ≠ 0 := volume_ball_ne_zero' 0 one_pos
  have hB1t := volume_ball_ne_top' (0 : Vec d) 1
  have hVg : vectorRms volume (ball 0 1) g ≤ vectorRms volume (ball 0 1) gv + W := by
    have h := TwoScale.vectorRms_le_sub_add hB10 hB1t (G := g) (H := fun z => g z - gv z)
      (fun i => hu.2.1.eval i) (fun i => hw.2.1.eval i)
    rw [show (fun z => g z - (g z - gv z)) = gv from funext fun z => sub_sub_cancel _ _, ← hWdef] at h
    linarith
  have hVgv : vectorRms volume (ball 0 1) gv ≤ vectorRms volume (ball 0 1) g + W := by
    have h := TwoScale.vectorRms_le_sub_add hB10 hB1t (G := gv) (H := fun z => gv z - g z)
      (fun i => hv.2.1.eval i) (fun i => (hv.sub hu).2.1.eval i)
    rw [show (fun z => gv z - (gv z - g z)) = g from funext fun z => sub_sub_cancel _ _,
      Lemma415Iteration.vectorRms_sub_comm, ← hWdef] at h
    linarith
  -- the three oscillations on a ball of the range
  have hrange : ∀ t, min (ρ y) (1 / 8) ≤ t → t ≤ 1 / 8 →
      0 < t ∧ MemLp u 2 (volume.restrict (ball y t)) ∧ MemLp v 2 (volume.restrict (ball y t)) ∧
        MemLp (fun z => u z - v z) 2 (volume.restrict (ball y t)) ∧
        scaledOscillation (fun z => u z - v z) y t ≤ B.toReal := by
    intro t ht1 ht2
    have ht : 0 < t := lt_of_lt_of_le (lt_min hρ (by norm_num)) ht1
    have hρt : ρ y ≤ 8 * t := by
      rcases le_total (ρ y) (1 / 8) with h | h
      · rw [min_eq_left h] at ht1
        linarith
      · rw [min_eq_right h] at ht1
        linarith
    have hsub := ball_subset_ball_one hy ht2
    have hmono : volume.restrict (ball y t) ≤ volume.restrict (ball (0 : Vec d) 1) :=
      Measure.restrict_mono hsub le_rfl
    exact ⟨ht, hu.1.mono_measure hmono, hv.1.mono_measure hmono, hw.1.mono_measure hmono,
      (ENNReal.ofReal_le_iff_le_toReal hB).1 (hosc ρ _ _ hw y t ht hρt hsub)⟩
  have h1 : lemma76F ρ u g y ≤ lemma76F ρ v gv y + B.toReal + W := by
    have h := lemma76F_le_of_forall (ρ := ρ) (u := u) (g := g) (x := y)
      (c := lemma76F ρ v gv y - vectorRms volume (ball 0 1) gv + B.toReal) fun t ht1 ht2 => by
        obtain ⟨ht, hut, hvt, hwt, hb⟩ := hrange t ht1 ht2
        have e := scaledOscillation_add_le ht hvt hwt
        rw [show (fun z => v z + (u z - v z)) = u from funext fun z => add_sub_cancel _ _] at e
        have := scaledOscillation_add_le_lemma76F hv hy hρ ht1 ht2
        linarith
    linarith
  have h2 : lemma76F ρ v gv y ≤ lemma76F ρ u g y + B.toReal + W := by
    have h := lemma76F_le_of_forall (ρ := ρ) (u := v) (g := gv) (x := y)
      (c := lemma76F ρ u g y - vectorRms volume (ball 0 1) g + B.toReal) fun t ht1 ht2 => by
        obtain ⟨ht, hut, hvt, hwt, hb⟩ := hrange t ht1 ht2
        have e := scaledOscillation_sub_le ht hut hwt
        rw [show (fun z => u z - (u z - v z)) = v from funext fun z => sub_sub_cancel _ _] at e
        have := scaledOscillation_add_le_lemma76F hu hy hρ ht1 ht2
        linarith
    linarith
  calc ENNReal.ofReal |lemma76F ρ u g y - lemma76F ρ v gv y|
      ≤ ENNReal.ofReal (B.toReal + W) :=
        ENNReal.ofReal_le_ofReal (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)
    _ ≤ ENNReal.ofReal B.toReal + ENNReal.ofReal W := ENNReal.ofReal_add_le
    _ = B + ENNReal.ofReal W := by rw [ENNReal.ofReal_toReal hB]

/-- **(7.23)** (AKM 17801-17821): (7.27), `M_ρ ≤ M` and the strong `(2/2_*, 2/2_*)` estimate of
Lemma D.4. For `u, v ∈ H¹(B_1)`, a positive 2-Lipschitz `ρ` and a ball `B_R(z) ⊆ B_{7/8}` on which
`ρ ≤ 1`,
`‖f_u - f_v‖_{L̲²(B_R(z))} ≤ C |B_R|^{-1/2} ‖∇u - ∇v‖_{L²(B_1)} + C ‖∇u - ∇v‖_{L̲²(B_1)}`, `C = C(d)`. -/
theorem exists_eLpMeanNormOn_lemma76F_sub_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : Vec d → ℝ) (u v : Vec d → ℝ) (g gv : Vec d → Vec d), (∀ x, 0 < ρ x) →
      (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) →
      H1 (ball (0 : Vec d) 1) u g → H1 (ball (0 : Vec d) 1) v gv →
      ∀ (z : Vec d) (R : ℝ), 0 < R → ball z R ⊆ ball (0 : Vec d) (7 / 8) →
        (∀ y ∈ ball z R, ρ y ≤ 1) →
        PDE.eLpMeanNormOn (ball z R) 2 (fun y => lemma76F ρ u g y - lemma76F ρ v gv y) ≤
          ENNReal.ofReal (C * (Real.sqrt ((volume.real (ball z R))⁻¹ *
            ∫ y in ball (0 : Vec d) 1, euclideanSq (g y - gv y)) +
              vectorRms volume (ball 0 1) (fun y => g y - gv y))) := by
  obtain ⟨C1, hC1, hpt⟩ := exists_ofReal_abs_lemma76F_sub_le hd
  obtain ⟨C2, hC2, hL2⟩ := exists_eLpMeanNormOn_two_le_of_maximal (d := d)
  refine ⟨C2 * (C1 + 1), by positivity,
    fun ρ u v g gv hρpos hρ hu hv z R hR hsub hρ1 => ?_⟩
  have hmono : volume.restrict (ball z R) ≤ volume.restrict (ball (0 : Vec d) (7 / 8)) :=
    Measure.restrict_mono hsub le_rfl
  have hmeas : AEStronglyMeasurable (fun y => lemma76F ρ u g y - lemma76F ρ v gv y)
      (volume.restrict (ball z R)) :=
    ((lemma76F_aestronglyMeasurable hρpos hρ hu).sub
      (lemma76F_aestronglyMeasurable hρpos hρ hv)).mono_measure hmono
  set W := vectorRms volume (ball (0 : Vec d) 1) (fun y => g y - gv y)
  have h := hL2 (fun y => g y - gv y) (hu.2.1.sub hv.2.1) (ball z R) _ C1 W
    (measurableSet_ball' z R) (volume_ball_ne_zero' z hR) (volume_ball_ne_top' z R) hC1.le
    (vectorRms_nonneg _ _) hmeas (fun y hy =>
      -- (7.27), then `M_ρ ≤ M` before Lemma D.4
      (hpt ρ u v g gv hu hv y (euclideanNorm_lt_of_mem_ball_zero (hsub hy)) (hρpos y)
        (hρ1 y hy)).trans (add_le_add (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
          (coarsenedMaximalFunction_le_maximalFunction _ (hρpos y).le)
          (div_nonneg zero_le_one (lt_of_lt_of_le one_pos
            (one_le_lowerSobolevExponent d)).le))) le_rfl))
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hs := Real.sqrt_nonneg ((volume.real (ball z R))⁻¹ *
    ∫ y in ball (0 : Vec d) 1, euclideanSq (g y - gv y))
  have hW : 0 ≤ W := vectorRms_nonneg _ _
  nlinarith [mul_nonneg hC2.le hs, mul_nonneg hC2.le hW, mul_nonneg (mul_nonneg hC2.le hC1.le) hs]

end QSH
