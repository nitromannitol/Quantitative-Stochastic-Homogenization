import QuantitativeStochasticHomogenization.Ch07.Sec02.GlobalSetup
import QuantitativeStochasticHomogenization.Ch07.Sec01.Lemma76Approx

/-!
# Lemma 7.15, Step 2 on `U`: the `L̲²` bound of `f` uniform in the scale

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 7.2, proof of Lemma 7.15, Step 2, with `Ũ = U` (the global form of Theorem 7.7,
`theorem_7_7_global_statement`), for the function `f = lemma715F ρ w` of `GlobalSetup.lean`.

The right side of Lemma 7.8 contains `‖f‖_{L̲²(U)}`, which has to be bounded by `‖∇u‖_{L̲²(U)}`
with a constant that does not depend on the scale `ρ`. As in Section 7.1 (`Lemma76Approx.lean`)
this goes through the Sobolev–Poincaré inequality with the exponent `2_* < 2` on every ball and
the strong `(2/2_*, 2/2_*)` estimate of the maximal function (Lemma D.4); the coarsened maximal
function on `L¹` would lose a factor `log(1/ρ)`. Here the balls are not contained in `B_1`, and
`w` is in `H¹` of every ball (for `w = 1_U u`, `u ∈ H¹₀(U)`, `H01.h1_ball_indicator`), so the
maximal function is the plain one of `|∇w|^{2_*}` on `ℝ^d`.

* `eLpMeanNormOn_ball_le_maximalFunction_normRpow`: `‖G‖_{L̲^s(B_t(y))} ≤ M(|G|^s)(y)^{1/s}`;
* `exists_ofReal_scaledOscillation_le_maximalFunction` ((7.27) on every ball):
  `t⁻¹ ‖w - (w)_{B_t(y)}‖_{L̲²(B_t(y))} ≤ C M(|∇w|^{2_*})(y)^{1/2_*}`;
* `lintegral_maximalFunction_normRpow_le`: `∫ M(|G|^s)^{2/s} ≤ K ∫ |G|²` for `1 ≤ s < 2`;
* `exists_eLpMeanNormOn_two_le_of_maximalFunction`: a pointwise bound
  `|F| ≤ A M(|G|^{2_*})^{1/2_*}` on `S` gives `‖F‖_{L̲²(S)} ≤ C A (|S|⁻¹ ∫ |G|²)^{1/2}`;
* `exists_ofReal_lemma715F_le`, `exists_ofReal_abs_lemma715F_sub_le`: the pointwise bounds of
  `f_w` and of `f_u - f_v` by `M(|∇w|^{2_*})^{1/2_*}` and `M(|∇u - ∇v|^{2_*})^{1/2_*}` (the
  latter is (7.23) of Section 7.1 on `ℝ^d`, used for `f - f_{x,r}`);
* `exists_eLpMeanNormOn_lemma715F_le`, and for `u ∈ H¹₀(U)`
  `exists_eLpMeanNormOn_lemma715F_indicator_le`: `‖f‖_{L̲²(U)} ≤ C ‖∇u‖_{L̲²(U)}`, `C = C(d)`,
  for every positive 2-Lipschitz `ρ`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem euclideanNorm_nonneg_gf (x : Vec d) : 0 ≤ euclideanNorm x := Real.sqrt_nonneg _

/-! ## (7.27) on every ball -/

/-- The normalized `L^s` norm of `|G|` on a ball `B_t(y)` is at most `M(|G|^s)(y)^{1/s}`. -/
theorem eLpMeanNormOn_ball_le_maximalFunction_normRpow {s : ℝ} (hs : 0 < s) {G : Vec d → Vec d}
    {y : Vec d} {t : ℝ} (ht : 0 < t) (hG : AEStronglyMeasurable G (volume.restrict (ball y t))) :
    PDE.eLpMeanNormOn (ball y t) (ENNReal.ofReal s) (fun z => euclideanNorm (G z)) ≤
      maximalFunction (fun z => euclideanNorm (G z) ^ s) y ^ (1 / s) := by
  have hm : AEStronglyMeasurable (fun z => euclideanNorm (G z))
      (PDE.normalizedVolumeOn (ball y t)) := by
    unfold PDE.normalizedVolumeOn PDE.volumeOn
    exact (continuous_euclideanNorm_of_vec.comp_aestronglyMeasurable hG).smul_measure _
  unfold PDE.eLpMeanNormOn
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top
    hm, ENNReal.toReal_ofReal hs.le]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  unfold PDE.normalizedVolumeOn PDE.volumeOn
  rw [lintegral_smul_measure, smul_eq_mul]
  have heq : ∫⁻ z in ball y t, ‖euclideanNorm (G z)‖ₑ ^ s =
      ∫⁻ z in ball y t, ‖euclideanNorm (G z) ^ s‖ₑ := by
    refine lintegral_congr fun z => ?_
    rw [Real.enorm_of_nonneg (euclideanNorm_nonneg_gf _),
      Real.enorm_of_nonneg (Real.rpow_nonneg (euclideanNorm_nonneg_gf _) _),
      ENNReal.ofReal_rpow_of_nonneg (euclideanNorm_nonneg_gf _) hs.le]
  rw [heq]
  unfold maximalFunction
  exact le_iSup₂_of_le t ht le_rfl

/-- **(7.27) on every ball**: for `w ∈ H¹(B_t(y))`,
`t⁻¹ ‖w - (w)_{B_t(y)}‖_{L̲²(B_t(y))} ≤ C M(|∇w|^{2_*})(y)^{1/2_*}`, `C = C(d)`. -/
theorem exists_ofReal_scaledOscillation_le_maximalFunction (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : Vec d → ℝ) (gw : Vec d → Vec d) (y : Vec d) (t : ℝ), 0 < t →
      H1 (ball y t) w gw →
        ENNReal.ofReal (scaledOscillation w y t) ≤
          ENNReal.ofReal C * maximalFunction
            (fun z => euclideanNorm (gw z) ^ lowerSobolevExponent d) y ^
              (1 / lowerSobolevExponent d) := by
  obtain ⟨C, hC, hSP⟩ := exists_sobolevPoincare_ball hd
  refine ⟨C, hC, fun w gw y t ht hH => ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict (ball y t)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' y t)
  have hm : MemLp (fun z => w z - ⨍ z' in ball y t, w z') 2 (volume.restrict (ball y t)) :=
    hH.1.sub (memLp_const _)
  have hrms := eLpMeanNormOn_two_eq_ofReal_scalarRms (volume_ball_ne_zero' y ht) hm
  have h1 := hSP y t ht w gw hH
  rw [hrms] at h1
  have h2 := eLpMeanNormOn_ball_le_maximalFunction_normRpow
    (lt_of_lt_of_le one_pos (one_le_lowerSobolevExponent d)) ht hH.2.1.aestronglyMeasurable
  unfold scaledOscillation
  rw [ENNReal.ofReal_mul (inv_nonneg.2 ht.le)]
  calc ENNReal.ofReal t⁻¹ * ENNReal.ofReal (scalarRms volume (ball y t)
        (fun z => w z - ⨍ z' in ball y t, w z'))
      ≤ ENNReal.ofReal t⁻¹ * (ENNReal.ofReal (C * t) *
          maximalFunction (fun z => euclideanNorm (gw z) ^ lowerSobolevExponent d) y ^
            (1 / lowerSobolevExponent d)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le),
          show t⁻¹ * (C * t) = C by field_simp]

/-! ## The strong estimate of the maximal function and the `L²` bound -/

/-- **The strong `(2/s, 2/s)` estimate (Lemma D.4) for `M(|G|^s)`**, `1 ≤ s < 2`:
`∫ M(|G|^s)^{2/s} ≤ K ∫ |G|²`. -/
theorem lintegral_maximalFunction_normRpow_le {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ G : Vec d → Vec d, MemLp G 2 volume →
      ∫⁻ y, maximalFunction (fun z => euclideanNorm (G z) ^ s) y ^ (2 / s) ≤
        ENNReal.ofReal K * ∫⁻ y, ENNReal.ofReal (euclideanSq (G y)) := by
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
  set h : Vec d → ℝ := fun z => euclideanNorm (G z) ^ s with hhdef
  have hGn : MemLp (fun y => euclideanNorm (G y)) 2 volume :=
    memLp_euclideanNorm_of_coord (fun i => hG.eval i)
  have hh : MemLp h (ENNReal.ofReal q) volume := by
    have h1 := hGn.norm_rpow_div (ENNReal.ofReal s)
    rw [ENNReal.toReal_ofReal hs0.le] at h1
    have e : (2 : ℝ≥0∞) / ENNReal.ofReal s = ENNReal.ofReal q := by
      rw [hqdef, ENNReal.ofReal_div_of_pos hs0, ENNReal.ofReal_ofNat]
    have e2 : (fun y => ‖euclideanNorm (G y)‖ ^ s) = h :=
      funext fun y => by rw [Real.norm_of_nonneg (euclideanNorm_nonneg_gf _)]
    rwa [e, e2] at h1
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
      ∫⁻ y, ENNReal.ofReal (euclideanSq (G y)) := by
    rw [eLpNorm_eq_eLpNorm' hq0' ENNReal.ofReal_ne_top hh.aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le, ← lintegral_rpow_enorm_eq_rpow_eLpNorm' hq0]
    refine lintegral_congr fun y => ?_
    rw [hhdef, Real.enorm_of_nonneg (Real.rpow_nonneg (euclideanNorm_nonneg_gf _) _),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (euclideanNorm_nonneg_gf _) _) hq0.le,
      ← Real.rpow_mul (euclideanNorm_nonneg_gf _), hqdef, mul_div_cancel₀ _ hs0.ne',
      Real.rpow_two]
    unfold euclideanNorm
    rw [Real.sq_sqrt (euclideanSq_nonneg' _)]
  calc ∫⁻ y, maximalFunction h y ^ q
      = eLpNorm (maximalFunction h) (ENNReal.ofReal q) volume ^ q := e1
    _ ≤ (ENNReal.ofReal (maximalConstant d (ENNReal.ofReal q)) *
          eLpNorm h (ENNReal.ofReal q) volume) ^ q := ENNReal.rpow_le_rpow hD hq0.le
    _ = Km * ∫⁻ y, ENNReal.ofReal (euclideanSq (G y)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, e2]

/-- **The `L²` bound from (7.27)**: if `|F| ≤ A M(|G|^{2_*})^{1/2_*}` on `S`, then
`‖F‖_{L̲²(S)} ≤ C A (|S|⁻¹ ∫ |G|²)^{1/2}`, `C = C(d)`. -/
theorem exists_eLpMeanNormOn_two_le_of_maximalFunction :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Vec d → Vec d), MemLp G 2 volume →
      ∀ (S : Set (Vec d)) (F : Vec d → ℝ) (A : ℝ), MeasurableSet S → volume S ≠ 0 →
        volume S ≠ ⊤ → 0 ≤ A → AEStronglyMeasurable F (volume.restrict S) →
        (∀ y ∈ S, ENNReal.ofReal |F y| ≤ ENNReal.ofReal A *
          maximalFunction (fun z => euclideanNorm (G z) ^ lowerSobolevExponent d) y ^
            (1 / lowerSobolevExponent d)) →
        PDE.eLpMeanNormOn S 2 F ≤ ENNReal.ofReal (C * A * Real.sqrt
          ((volume.real S)⁻¹ * ∫ y, euclideanSq (G y))) := by
  set s := lowerSobolevExponent d with hsdef
  have hs1 : 1 ≤ s := one_le_lowerSobolevExponent d
  obtain ⟨K, hK0, hK⟩ := lintegral_maximalFunction_normRpow_le (d := d) hs1
    (lowerSobolevExponent_lt_two d)
  refine ⟨Real.sqrt K + 1, by positivity, fun G hG S F A hS hS0 hSt hA hF hpt => ?_⟩
  set M := maximalFunction (fun z => euclideanNorm (G z) ^ s) with hMdef
  set E := ∫ y, euclideanSq (G y) with hEdef
  have hE0 : 0 ≤ E := integral_nonneg fun y => euclideanSq_nonneg' _
  have hG' : MemLp G 2 (volume.restrict univ) := by rw [Measure.restrict_univ]; exact hG
  have hEi : Integrable (fun y => euclideanSq (G y)) volume := by
    have := integrable_dot_of_memLp_two hG' hG'
    rwa [Measure.restrict_univ] at this
  have hEl : ∫⁻ y, ENNReal.ofReal (euclideanSq (G y)) = ENNReal.ofReal E :=
    (ofReal_integral_eq_lintegral_ofReal hEi
      (Filter.Eventually.of_forall fun y => euclideanSq_nonneg' _)).symm
  have hVr : 0 < volume.real S := ENNReal.toReal_pos hS0 hSt
  have hsq : ∀ y ∈ S, ‖F y‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (A ^ 2) * M y ^ (2 / s) := by
    intro y hy
    rw [Real.enorm_eq_ofReal_abs]
    calc ENNReal.ofReal |F y| ^ (2 : ℝ)
        ≤ (ENNReal.ofReal A * M y ^ (1 / s)) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (hpt y hy) (by norm_num)
      _ = ENNReal.ofReal (A ^ 2) * M y ^ (2 / s) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
            ENNReal.ofReal_rpow_of_nonneg hA zero_le_two, Real.rpow_two,
            show (1 / s) * 2 = 2 / s by ring]
  have hint : ∫⁻ y in S, ‖F y‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (A ^ 2) * (ENNReal.ofReal K * ENNReal.ofReal E) := by
    calc ∫⁻ y in S, ‖F y‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ y in S, ENNReal.ofReal (A ^ 2) * M y ^ (2 / s) := setLIntegral_mono' hS hsq
      _ = ENNReal.ofReal (A ^ 2) * ∫⁻ y in S, M y ^ (2 / s) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (A ^ 2) * (ENNReal.ofReal K * ENNReal.ofReal E) := by
          gcongr
          calc (∫⁻ y in S, M y ^ (2 / s)) ≤ ∫⁻ y, M y ^ (2 / s) := setLIntegral_le_lintegral _ _
            _ ≤ ENNReal.ofReal K * ENNReal.ofReal E := by rw [← hEl]; exact hK G hG
  set R : ℝ := (volume.real S)⁻¹ * (A ^ 2 * K * E) with hRdef
  have hQ : (volume S)⁻¹ * ∫⁻ y in S, ‖F y‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal R := by
    have hSe : volume S = ENNReal.ofReal (volume.real S) := by
      rw [measureReal_def, ENNReal.ofReal_toReal hSt]
    have hSi : (volume S)⁻¹ = ENNReal.ofReal (volume.real S)⁻¹ := by
      rw [hSe, ENNReal.ofReal_inv_of_pos hVr]
    calc (volume S)⁻¹ * ∫⁻ y in S, ‖F y‖ₑ ^ (2 : ℝ)
        ≤ (volume S)⁻¹ * (ENNReal.ofReal (A ^ 2) * (ENNReal.ofReal K * ENNReal.ofReal E)) := by
          gcongr
      _ = ENNReal.ofReal R := by
          rw [hSi, hRdef, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (by positivity), mul_assoc (ENNReal.ofReal (A ^ 2))]
  have hR0 : 0 ≤ R := by positivity
  rw [eLpMeanNormOn_two_eq_lintegral hF]
  calc ((volume S)⁻¹ * ∫⁻ y in S, ‖F y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal R ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hQ (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt R) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hR0 (by norm_num), Real.sqrt_eq_rpow]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        set e := (volume.real S)⁻¹ * E with hedef
        have he0 : 0 ≤ e := by positivity
        have hRe : R = A ^ 2 * (K * e) := by rw [hRdef, hedef]; ring
        rw [hRe, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA, Real.sqrt_mul hK0]
        have hse := Real.sqrt_nonneg e
        nlinarith [mul_nonneg hA hse]

/-! ## The pointwise bounds of `f` -/

/-- **(7.27) for `f`**: if `w ∈ H¹` of every ball, `f_w(y) ≤ C M(|∇w|^{2_*})(y)^{1/2_*}`,
`C = C(d)`, at every `y` with `ρ(y) > 0`. -/
theorem exists_ofReal_lemma715F_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ w : Vec d → ℝ) (gw : Vec d → Vec d),
      (∀ (y : Vec d) (t : ℝ), H1 (ball y t) w gw) → ∀ y : Vec d, 0 < ρ y →
        ENNReal.ofReal (lemma715F ρ w y) ≤
          ENNReal.ofReal C * maximalFunction
            (fun z => euclideanNorm (gw z) ^ lowerSobolevExponent d) y ^
              (1 / lowerSobolevExponent d) := by
  obtain ⟨C, hC, hosc⟩ := exists_ofReal_scaledOscillation_le_maximalFunction hd
  refine ⟨C, hC, fun ρ w gw hH y hρ => ?_⟩
  set B := ENNReal.ofReal C * maximalFunction
    (fun z => euclideanNorm (gw z) ^ lowerSobolevExponent d) y ^
      (1 / lowerSobolevExponent d) with hBdef
  by_cases hB : B = ⊤
  · rw [hB]; exact le_top
  have hf := lemma715F_le_of_forall (ρ := ρ) (w := w) (x := y) (c := B.toReal) fun t ht =>
    (ENNReal.ofReal_le_iff_le_toReal hB).1 (hosc w gw y t (hρ.trans_le ht) (hH y t))
  calc ENNReal.ofReal (lemma715F ρ w y) ≤ ENNReal.ofReal B.toReal := ENNReal.ofReal_le_ofReal hf
    _ = B := ENNReal.ofReal_toReal hB

/-- **(7.23) on `ℝ^d`, pointwise**: for `u, v ∈ L²(ℝ^d)` with `u - v ∈ H¹` of every ball (weak
gradient `G`), `|f_u(y) - f_v(y)| ≤ C M(|G|^{2_*})(y)^{1/2_*}`, `C = C(d)`, at every `y` with
`ρ(y) > 0`. -/
theorem exists_ofReal_abs_lemma715F_sub_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ u v : Vec d → ℝ) (G : Vec d → Vec d), MemLp u 2 volume →
      MemLp v 2 volume → (∀ (y : Vec d) (t : ℝ), H1 (ball y t) (fun z => u z - v z) G) →
      ∀ y : Vec d, 0 < ρ y →
        ENNReal.ofReal |lemma715F ρ u y - lemma715F ρ v y| ≤
          ENNReal.ofReal C * maximalFunction
            (fun z => euclideanNorm (G z) ^ lowerSobolevExponent d) y ^
              (1 / lowerSobolevExponent d) := by
  obtain ⟨C, hC, hosc⟩ := exists_ofReal_scaledOscillation_le_maximalFunction hd
  refine ⟨C, hC, fun ρ u v G hu hv hH y hρ => ?_⟩
  set B := ENNReal.ofReal C * maximalFunction
    (fun z => euclideanNorm (G z) ^ lowerSobolevExponent d) y ^
      (1 / lowerSobolevExponent d) with hBdef
  by_cases hB : B = ⊤
  · rw [hB]; exact le_top
  have hw : ∀ t : ℝ, ρ y ≤ t → 0 < t ∧ MemLp u 2 (volume.restrict (ball y t)) ∧
      MemLp v 2 (volume.restrict (ball y t)) ∧
      MemLp (fun z => u z - v z) 2 (volume.restrict (ball y t)) ∧
      scaledOscillation (fun z => u z - v z) y t ≤ B.toReal := fun t ht =>
    ⟨hρ.trans_le ht, hu.restrict _, hv.restrict _, (hH y t).1,
      (ENNReal.ofReal_le_iff_le_toReal hB).1 (hosc _ G y t (hρ.trans_le ht) (hH y t))⟩
  have h1 : lemma715F ρ u y ≤ lemma715F ρ v y + B.toReal :=
    lemma715F_le_of_forall fun t ht => by
      obtain ⟨ht0, hut, hvt, hwt, hb⟩ := hw t ht
      have e := scaledOscillation_add_le ht0 hvt hwt
      rw [show (fun z => v z + (u z - v z)) = u from funext fun z => add_sub_cancel _ _] at e
      have := scaledOscillation_le_lemma715F hv hρ ht
      linarith
  have h2 : lemma715F ρ v y ≤ lemma715F ρ u y + B.toReal :=
    lemma715F_le_of_forall fun t ht => by
      obtain ⟨ht0, hut, hvt, hwt, hb⟩ := hw t ht
      have e := scaledOscillation_sub_le ht0 hut hwt
      rw [show (fun z => u z - (u z - v z)) = v from funext fun z => sub_sub_cancel _ _] at e
      have := scaledOscillation_le_lemma715F hu hρ ht
      linarith
  calc ENNReal.ofReal |lemma715F ρ u y - lemma715F ρ v y|
      ≤ ENNReal.ofReal B.toReal :=
        ENNReal.ofReal_le_ofReal (abs_sub_le_iff.2 ⟨by linarith, by linarith⟩)
    _ = B := ENNReal.ofReal_toReal hB

/-! ## The `L̲²` bound of `f`, uniform in the scale -/

/-- **The `L̲²` bound of `f`**: for `w ∈ L²(ℝ^d)` in `H¹` of every ball with weak gradient
`gw ∈ L²(ℝ^d)`, a positive 2-Lipschitz `ρ` and a measurable `S` of finite positive measure,
`‖f_w‖_{L̲²(S)} ≤ C (|S|⁻¹ ∫ |gw|²)^{1/2}`, `C = C(d)`. -/
theorem exists_eLpMeanNormOn_lemma715F_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ w : Vec d → ℝ) (gw : Vec d → Vec d), (∀ x, 0 < ρ x) →
      (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → MemLp w 2 volume →
      MemLp gw 2 volume → (∀ (y : Vec d) (t : ℝ), H1 (ball y t) w gw) →
      ∀ S : Set (Vec d), MeasurableSet S → volume S ≠ 0 → volume S ≠ ⊤ →
        PDE.eLpMeanNormOn S 2 (lemma715F ρ w) ≤
          ENNReal.ofReal (C * Real.sqrt ((volume.real S)⁻¹ * ∫ y, euclideanSq (gw y))) := by
  obtain ⟨C1, hC1, hpt⟩ := exists_ofReal_lemma715F_le hd
  obtain ⟨C2, hC2, hL2⟩ := exists_eLpMeanNormOn_two_le_of_maximalFunction (d := d)
  refine ⟨C2 * C1, by positivity, fun ρ w gw hρpos hρ hw hgw hH S hS hS0 hSt => ?_⟩
  have hmeas : AEStronglyMeasurable (lemma715F ρ w) (volume.restrict S) :=
    (measurable_lemma715F (continuous_of_lipschitz_two hρ).measurable hρpos hw).aestronglyMeasurable
  have h := hL2 gw hgw S (lemma715F ρ w) C1 hS hS0 hSt hC1.le hmeas fun y _ => by
    rw [abs_of_nonneg (lemma715F_nonneg hw (hρpos y))]
    exact hpt ρ w gw hH y (hρpos y)
  exact h.trans_eq (by rw [mul_assoc])

/-- **`‖f‖_{L̲²(U)} ≤ C ‖∇u‖_{L̲²(U)}`** for `u ∈ H¹₀(U)`, `U` open and bounded, and
`f = lemma715F ρ (1_U u)`, with `C = C(d)` for every positive 2-Lipschitz `ρ`. This is the bound
of the term `‖f‖_{L̲²(U)}` on the right side of Lemma 7.8 in the proof of the global form. -/
theorem exists_eLpMeanNormOn_lemma715F_indicator_le (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : Vec d → ℝ) (U : Set (Vec d)) (u : Vec d → ℝ) (g : Vec d → Vec d),
      (∀ x, 0 < ρ x) → (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → IsOpen U →
      Bornology.IsBounded U → H01 U u g →
        PDE.eLpMeanNormOn U 2 (lemma715F ρ (U.indicator u)) ≤
          ENNReal.ofReal C * PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (g x)) := by
  obtain ⟨C, hC, hL⟩ := exists_eLpMeanNormOn_lemma715F_le hd
  refine ⟨C, hC, fun ρ U u g hρpos hρ hUo hUb hu => ?_⟩
  have hUm := hUo.measurableSet
  by_cases hU0 : volume U = 0
  · have hμ : volume.restrict U = 0 := Measure.restrict_eq_zero.mpr hU0
    have hν : PDE.normalizedVolumeOn U = 0 := by
      rw [PDE.normalizedVolumeOn, PDE.volumeOn, hμ, smul_zero]
    rw [PDE.eLpMeanNormOn, hν, eLpNorm_measure_zero]
    exact bot_le
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hw : MemLp (U.indicator u) 2 volume := (memLp_indicator_iff_restrict hUm).2 hu.1
  have hgw : MemLp (U.indicator g) 2 volume := (memLp_indicator_iff_restrict hUm).2 hu.2.1
  have h := hL ρ (U.indicator u) (U.indicator g) hρpos hρ hw hgw
    (fun y t => hu.h1_ball_indicator hUo hUb y t) U hUm hU0 hUt
  have hsq : (fun y => euclideanSq (U.indicator g y)) =
      U.indicator (fun y => euclideanSq (g y)) := by
    funext y
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy, indicator_of_mem hy]
    · rw [indicator_of_notMem hy, indicator_of_notMem hy]
      simp [euclideanSq, dot]
  rw [hsq, integral_indicator hUm] at h
  have hgn : MemLp (fun x => euclideanNorm (g x)) 2 (volume.restrict U) :=
    memLp_euclideanNorm_of_coord (fun i => hu.2.1.eval i)
  have hv : vectorRms volume U g =
      Real.sqrt ((volume.real U)⁻¹ * ∫ y in U, euclideanSq (g y)) := by
    rw [vectorRms, setAverage_eq, smul_eq_mul]
  rw [eLpMeanNormOn_two_eq_ofReal_scalarRms hU0 hgn, scalarRms_euclideanNorm_eq_vectorRms, hv,
    ← ENNReal.ofReal_mul hC.le]
  exact h

end QSH
