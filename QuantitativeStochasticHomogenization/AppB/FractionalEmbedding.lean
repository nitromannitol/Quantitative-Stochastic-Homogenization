import QuantitativeStochasticHomogenization.AppB.TheoremB8
import QuantitativeStochasticHomogenization.Ch03.Sec03.TestMollification
import PDEFoundation.Sobolev.Inequalities.SobolevWholeSpaceDensity
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanSqNonneg
import QuantitativeStochasticHomogenization.Ch06.Sec02.SingularIntegrals
import QuantitativeStochasticHomogenization.Ch06.Sec04.Statements

/-!
# The fractional embedding `H¹ ⊆ W^{α,p}` for compactly supported functions

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B and the proof of Proposition 6.19 (the book cites the fractional Sobolev embedding
[1, Theorem 7.58]).

For `d ≥ 2`, `α ∈ (0, 1)` and `p ≥ 2` with `α < 1 - d (1/2 - 1/p)`, every `g ∈ H¹(ℝ^d)` vanishing
outside a ball satisfies `‖g‖_{L^p} + [g]_{W^{α,p}} ≤ C (‖g‖_{L²} + ‖∇g‖_{L²})`
(`exists_eLpNorm_add_sobolevSeminorm_le`), in particular for `α = 3/4` and the exponent
`p₁ = dualProblemExponent d` (`exists_eLpNorm_add_sobolevSeminorm_le_dualProblem`).

The proof is by difference quotients. Let `τ_h g = g(· + h)`.

* `‖τ_h g - g‖_{L²} ≤ |h| ‖∇g‖_{L²}` for a weak gradient (`eLpNorm_translate_sub_le`);
* the Sobolev inequality (B.8) at an exponent `s < 2` gives `g ∈ L^q`, `q = ds/(d - s)`, with the norm
  bounded by the `H¹` norm, since `g` and `∇g` live on a ball;
* Hölder interpolation `‖τ_h g - g‖_{L^p} ≤ ‖τ_h g - g‖_{L²}^θ ‖τ_h g - g‖_{L^q}^{1-θ}` with
  `1/p = θ/2 + (1 - θ)/q` and `α < θ` (possible by the choice of `s`) makes
  `∫ |h|^{-d-αp} ‖τ_h g - g‖_{L^p}^p dh` converge near `0`, and away from `0` one uses
  `‖τ_h g - g‖_{L^p} ≤ 2 ‖g‖_{L^p}`.
-/

open MeasureTheory Set

open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem measurable_euclideanNorm_fun : Measurable (fun z : Vec d => euclideanNorm z) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

private theorem euclideanNorm_neg_vec (z : Vec d) : euclideanNorm (-z) = euclideanNorm z := by
  simpa using euclideanNorm_smul_abs (-1) z

private theorem euclideanNorm_nonneg_vec (z : Vec d) : 0 ≤ euclideanNorm z := Real.sqrt_nonneg _

/-- Translation does not change the `L^r` norm. -/
private theorem eLpNorm_comp_add_right_vec {g : Vec d → ℝ} (hg : AEStronglyMeasurable g volume) (h : Vec d)
    (r : ℝ≥0∞) : eLpNorm (fun x => g (x + h)) r volume = eLpNorm g r volume :=
  eLpNorm_comp_measurePreserving hg (measurePreserving_add_right volume h)

/-- The `p`-th power of the `L^p` norm as a lower integral, for a real exponent. -/
theorem lintegral_enorm_rpow_eq_eLpNorm_rpow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {q : ℝ} (hq : 0 < q) :
    ∫⁻ x, ‖f x‖ₑ ^ q ∂μ = eLpNorm f (ENNReal.ofReal q) μ ^ q := by
  rw [eLpNorm_eq_eLpNorm' (by simpa using hq) ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hq.le,
    lintegral_rpow_enorm_eq_rpow_eLpNorm' hq]

/-- **Hölder interpolation** in the form `∫ |f|^p ≤ (∫ |f|²)^{pθ/2} (∫ |f|^q)^{p(1-θ)/q}` for
`1/p = θ/2 + (1 - θ)/q`. -/
theorem lintegral_enorm_rpow_le_interp {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : AEMeasurable f μ) {p q θ : ℝ} (hp : 0 < p) (hq : 0 < q) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpq : 1 / p = θ / 2 + (1 - θ) / q) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≤
      (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (p * θ / 2) * (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ^ (p * (1 - θ) / q) := by
  have hs : 0 ≤ p * θ / 2 := by positivity
  have ht : 0 ≤ p * (1 - θ) / q := div_nonneg (mul_nonneg hp.le (by linarith)) hq.le
  have hst : p * θ / 2 + p * (1 - θ) / q = 1 := by
    calc p * θ / 2 + p * (1 - θ) / q = p * (θ / 2 + (1 - θ) / q) := by ring
      _ = p * (1 / p) := by rw [hpq]
      _ = 1 := by field_simp
  have hmeas : AEMeasurable (fun x => ‖f x‖ₑ) μ := hf.enorm
  have hq0 : q ≠ 0 := hq.ne'
  calc ∫⁻ x, ‖f x‖ₑ ^ p ∂μ
      = ∫⁻ x, (‖f x‖ₑ ^ (2 : ℝ)) ^ (p * θ / 2) * (‖f x‖ₑ ^ q) ^ (p * (1 - θ) / q) ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity)
          (by positivity)]
        congr 1
        field_simp
        ring
    _ ≤ _ := ENNReal.lintegral_mul_norm_pow_le (hmeas.pow_const _) (hmeas.pow_const _) hs ht hst

/-- The interpolation inequality in terms of `L²` and `L^q` norms. -/
theorem lintegral_enorm_rpow_le_of_eLpNorm_le {f : Vec d → ℝ} (hf : AEStronglyMeasurable f volume)
    {p q θ : ℝ} (hp : 0 < p) (hq : 0 < q) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpq : 1 / p = θ / 2 + (1 - θ) / q) {A Q : ℝ≥0∞} (hA : eLpNorm f 2 volume ≤ A)
    (hQ : eLpNorm f (ENNReal.ofReal q) volume ≤ Q) :
    ∫⁻ x, ‖f x‖ₑ ^ p ≤ A ^ (p * θ) * Q ^ (p * (1 - θ)) := by
  refine (lintegral_enorm_rpow_le_interp hf.aemeasurable hp hq hθ0 hθ1 hpq).trans ?_
  rw [lintegral_enorm_rpow_eq_eLpNorm_rpow hf two_pos, lintegral_enorm_rpow_eq_eLpNorm_rpow hf hq]
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  rw [h2, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have e1 : (2 : ℝ) * (p * θ / 2) = p * θ := by ring
  have e2 : q * (p * (1 - θ) / q) = p * (1 - θ) := by field_simp
  rw [e1, e2]
  exact mul_le_mul' (ENNReal.rpow_le_rpow hA (by positivity))
    (ENNReal.rpow_le_rpow hQ (mul_nonneg hp.le (by linarith)))

private theorem enorm_rpow_eq_ofReal_abs_rpow (a : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ‖a‖ₑ ^ p = ENNReal.ofReal (|a| ^ p) := by
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp, Real.norm_eq_abs]

/-- **The fractional seminorm from translations.** Suppose `‖τ_h g - g‖_{L²} ≤ |h| B` for all `h`.
Then `[g]_{W^{α,p}} ≤ c (‖g‖_{L²} + B + ‖g‖_{L^q})` when `α < θ` and `1/p = θ/2 + (1 - θ)/q`,
`q ≥ 2`. -/
theorem exists_fractionalSeminormOn_le_of_translation (hd : 0 < d) {α p q θ : ℝ} (hα : 0 < α)
    (hα1 : α < 1) (hp : 0 < p) (hq : 2 ≤ q) (hαθ : α < θ) (hθ1 : θ ≤ 1)
    (hpq : 1 / p = θ / 2 + (1 - θ) / q) :
    ∃ c : ℝ, 0 < c ∧ ∀ (g : Vec d → ℝ) (B : ℝ≥0∞), Measurable g →
      (∀ h : Vec d, eLpNorm (fun x => g (x + h) - g x) 2 volume ≤
        ENNReal.ofReal (euclideanNorm h) * B) →
      fractionalSeminormOn α (ENNReal.ofReal p) Set.univ g ≤
        ENNReal.ofReal c * (eLpNorm g 2 volume + B + eLpNorm g (ENNReal.ofReal q) volume) := by
  have hθ0 : 0 ≤ θ := by linarith
  have hγ : 0 < p * θ - α * p := by nlinarith
  have hs : 0 < α * p := by positivity
  obtain ⟨c1, hc1, hnear⟩ := exists_lintegral_rpow_lt_le (d := d) hd hγ
  obtain ⟨c2, hc2, hfar⟩ := exists_lintegral_rpow_ge_le (d := d) hd hs
  have hα' : 0 < 1 - α := by linarith
  have hC₀pos : 0 < c1 + c2 := by positivity
  refine ⟨2 * ((1 - α) * (c1 + c2)) ^ (1 / p), by positivity, ?_⟩
  intro g B hg hB
  set M := eLpNorm g 2 volume + B + eLpNorm g (ENNReal.ofReal q) volume with hM
  set W : ℝ≥0∞ := (2 * M) ^ p with hW
  have hsplit : ∀ X : ℝ≥0∞, X ^ (p * θ) * X ^ (p * (1 - θ)) = X ^ p := fun X => by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (mul_nonneg hp.le (by linarith))]
    congr 1
    ring
  have hq1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hgm : AEStronglyMeasurable g volume := hg.aestronglyMeasurable
  have hM2 : eLpNorm g 2 volume ≤ M := le_trans le_self_add le_self_add
  have hMq : eLpNorm g (ENNReal.ofReal q) volume ≤ M := le_add_self
  have hMB : B ≤ M := le_trans le_add_self le_self_add
  have hM2M : M ≤ 2 * M := by
    calc M = 1 * M := (one_mul M).symm
      _ ≤ 2 * M := by gcongr; norm_num
  have hT : ∀ h : Vec d, ∫⁻ x, ‖g (x + h) - g x‖ₑ ^ p ≤
      if euclideanNorm h < 1 then ENNReal.ofReal (euclideanNorm h ^ (p * θ)) * W else W := by
    intro h
    have hsh : AEStronglyMeasurable (fun x => g (x + h)) volume :=
      hgm.comp_quasiMeasurePreserving (quasiMeasurePreserving_add_right volume h)
    have hTm : AEStronglyMeasurable (fun x => g (x + h) - g x) volume := hsh.sub hgm
    have hsub : ∀ r : ℝ≥0∞, 1 ≤ r →
        eLpNorm (fun x => g (x + h) - g x) r volume ≤ 2 * eLpNorm g r volume := fun r hr => by
      calc _ ≤ eLpNorm (fun x => g (x + h)) r volume + eLpNorm g r volume :=
            eLpNorm_sub_le hr
        _ = 2 * eLpNorm g r volume := by rw [eLpNorm_comp_add_right_vec hgm, two_mul]
    have hQ : eLpNorm (fun x => g (x + h) - g x) (ENNReal.ofReal q) volume ≤ 2 * M :=
      (hsub _ hq1).trans (mul_le_mul' le_rfl hMq)
    split_ifs with hh
    · have hA : eLpNorm (fun x => g (x + h) - g x) 2 volume ≤
          ENNReal.ofReal (euclideanNorm h) * (2 * M) :=
        (hB h).trans (mul_le_mul' le_rfl (hMB.trans hM2M))
      refine (lintegral_enorm_rpow_le_of_eLpNorm_le hTm hp (by linarith) hθ0 hθ1 hpq hA hQ).trans
        (le_of_eq ?_)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_nonneg (euclideanNorm_nonneg_vec h) (by positivity), mul_assoc,
        hsplit]
    · have hA : eLpNorm (fun x => g (x + h) - g x) 2 volume ≤ 2 * M :=
        (hsub 2 one_le_two).trans (mul_le_mul' le_rfl hM2)
      exact (lintegral_enorm_rpow_le_of_eLpNorm_le hTm hp (by linarith) hθ0 hθ1 hpq hA hQ).trans
        (le_of_eq (hsplit _))
  set e : ℝ := (d : ℝ) + α * p with he
  have hepos : 0 < e := by positivity
  set F : Vec d → Vec d → ℝ≥0∞ :=
    fun x y => ENNReal.ofReal (|g x - g y| ^ p / euclideanNorm (x - y) ^ e) with hF
  have hFm : Measurable (Function.uncurry fun x h : Vec d => F x (x + h)) := by
    have hn : Measurable fun z : Vec d × Vec d => euclideanNorm (z.1 - (z.1 + z.2)) :=
      measurable_euclideanNorm_fun.comp (measurable_fst.sub (measurable_fst.add measurable_snd))
    have hd' : Measurable fun z : Vec d × Vec d => |g z.1 - g (z.1 + z.2)| :=
      ((hg.comp measurable_fst).sub (hg.comp (measurable_fst.add measurable_snd))).abs
    exact ENNReal.measurable_ofReal.comp ((hd'.pow_const p).div (hn.pow_const e))
  have hpt : ∀ h x, F x (x + h) =
      ‖g (x + h) - g x‖ₑ ^ p * ENNReal.ofReal (euclideanNorm h ^ (-e)) := by
    intro h x
    simp only [hF]
    rw [sub_add_cancel_left, euclideanNorm_neg_vec, enorm_rpow_eq_ofReal_abs_rpow _ hp.le, abs_sub_comm,
      div_eq_mul_inv, ← Real.rpow_neg (euclideanNorm_nonneg_vec h),
      ENNReal.ofReal_mul (by positivity)]
  have hswap : ∫⁻ x, ∫⁻ y, F x y = ∫⁻ h, (∫⁻ x, ‖g (x + h) - g x‖ₑ ^ p) *
      ENNReal.ofReal (euclideanNorm h ^ (-e)) := by
    calc ∫⁻ x, ∫⁻ y, F x y = ∫⁻ x, ∫⁻ h, F x (x + h) :=
          lintegral_congr fun x => (lintegral_add_left_eq_self (fun y => F x y) x).symm
      _ = ∫⁻ h, ∫⁻ x, F x (x + h) := lintegral_lintegral_swap hFm.aemeasurable
      _ = _ := by
        refine lintegral_congr fun h => ?_
        simp_rw [hpt h]
        exact lintegral_mul_const _
          (((hg.comp (measurable_id.add_const h)).sub hg).enorm.pow_const p)
  set Sn : Set (Vec d) := {z | 0 < euclideanNorm z ∧ euclideanNorm z < 1} with hSn
  set Sf : Set (Vec d) := {z | 1 ≤ euclideanNorm z} with hSf
  have hSnm : MeasurableSet Sn :=
    (measurableSet_lt measurable_const measurable_euclideanNorm_fun).inter
      (measurableSet_lt measurable_euclideanNorm_fun measurable_const)
  have hSfm : MeasurableSet Sf := measurableSet_le measurable_const measurable_euclideanNorm_fun
  set f1 : Vec d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (euclideanNorm z ^ ((p * θ - α * p) - d)) with hf1
  set f2 : Vec d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (euclideanNorm z ^ (-(d : ℝ) - α * p)) with hf2
  have hf1m : Measurable f1 :=
    ENNReal.measurable_ofReal.comp (measurable_euclideanNorm_fun.pow_const _)
  have hf2m : Measurable f2 :=
    ENNReal.measurable_ofReal.comp (measurable_euclideanNorm_fun.pow_const _)
  have hbound : ∀ h : Vec d, (∫⁻ x, ‖g (x + h) - g x‖ₑ ^ p) *
      ENNReal.ofReal (euclideanNorm h ^ (-e)) ≤
      Sn.indicator (fun z => f1 z * W) h + Sf.indicator (fun z => f2 z * W) h := by
    intro h
    have hr0 := euclideanNorm_nonneg_vec h
    rcases hr0.eq_or_lt with hz | hpos
    · rw [← hz, Real.zero_rpow (neg_ne_zero.2 hepos.ne')]
      simp
    · by_cases h1 : euclideanNorm h < 1
      · have hmem : h ∈ Sn := ⟨hpos, h1⟩
        have hnot : h ∉ Sf := fun h' => absurd h' (not_le.2 h1)
        rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, add_zero]
        have := hT h
        simp only [h1, ↓reduceIte] at this
        calc _ ≤ ENNReal.ofReal (euclideanNorm h ^ (p * θ)) * W *
              ENNReal.ofReal (euclideanNorm h ^ (-e)) := mul_le_mul' this le_rfl
          _ = f1 h * W := by
            rw [mul_right_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0 _), hf1,
              ← Real.rpow_add hpos]
            congr 3
            rw [he]
            ring
      · have hmem : h ∈ Sf := not_lt.1 h1
        have hnot : h ∉ Sn := fun h' => h1 h'.2
        rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot, zero_add]
        have := hT h
        simp only [h1, ↓reduceIte] at this
        calc _ ≤ W * ENNReal.ofReal (euclideanNorm h ^ (-e)) := mul_le_mul' this le_rfl
          _ = f2 h * W := by
            rw [mul_comm, hf2]
            congr 3
            rw [he]
            ring
  have hint : ∫⁻ h, (Sn.indicator (fun z => f1 z * W) h + Sf.indicator (fun z => f2 z * W) h) ≤
      ENNReal.ofReal (c1 + c2) * W := by
    rw [lintegral_add_left ((hf1m.mul_const W).indicator hSnm), lintegral_indicator hSnm,
      lintegral_indicator hSfm, lintegral_mul_const _ hf1m, lintegral_mul_const _ hf2m,
      ENNReal.ofReal_add hc1.le hc2.le, add_mul]
    have h1 := hnear 1 one_pos
    have h2 := hfar 1 one_pos
    rw [Real.one_rpow, mul_one] at h1
    rw [Real.one_rpow, mul_one] at h2
    exact add_le_add (mul_le_mul' h1 le_rfl) (mul_le_mul' h2 le_rfl)
  have hI : ∫⁻ x, ∫⁻ y, F x y ≤ ENNReal.ofReal (c1 + c2) * W := by
    rw [hswap]
    exact (lintegral_mono hbound).trans hint
  have hpt : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold fractionalSeminormOn
  simp only [hpt, ↓reduceIte, ENNReal.toReal_ofReal hp.le, Measure.restrict_univ]
  calc _ ≤ (ENNReal.ofReal (1 - α) * (ENNReal.ofReal (c1 + c2) * W)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hI) (by positivity)
    _ = ENNReal.ofReal (2 * ((1 - α) * (c1 + c2)) ^ (1 / p)) * M := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hα'.le,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), hW, ← ENNReal.rpow_mul,
        mul_one_div_cancel hp.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
        ENNReal.ofReal_mul (by norm_num)]
      simp only [ENNReal.ofReal_ofNat]
      ring

/-! ### Translations of `H¹` functions -/

/-- `‖F‖_{L²}² = ∫ F²`, in the form of a real power. -/
theorem eLpNorm_two_rpow_eq {F : Vec d → ℝ} (hm : AEStronglyMeasurable F volume)
    (hF : Integrable (fun x => F x ^ 2)) :
    eLpNorm F 2 volume ^ (2 : ℝ) = ENNReal.ofReal (∫ x, F x ^ 2) := by
  have h := lintegral_enorm_rpow_eq_eLpNorm_rpow hm (two_pos : (0 : ℝ) < 2)
  have h2 : ENNReal.ofReal 2 = 2 := by simp
  rw [h2] at h
  rw [← h, ofReal_integral_eq_lintegral_ofReal hF (Filter.Eventually.of_forall fun x => sq_nonneg _)]
  refine lintegral_congr fun x => ?_
  rw [enorm_rpow_eq_ofReal_abs_rpow _ (by norm_num), Real.rpow_two, sq_abs]

private theorem euclideanNorm_sq_eq_sum_sq (z : Vec d) : euclideanNorm z ^ 2 = ∑ i, z i ^ 2 := by
  rw [euclideanNorm, Real.sq_sqrt (euclideanSq_nonneg z)]
  simp [euclideanSq, dot, sq]

/-- **Translation estimate for smooth compactly supported functions**:
`‖f(· + h) - f‖_{L²} ≤ |h| ‖∇f‖_{L²}`. -/
theorem eLpNorm_translate_sub_le_of_contDiff {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (h : Vec d) :
    eLpNorm (fun x => f (x + h) - f x) 2 volume ≤
      ENNReal.ofReal (euclideanNorm h) *
        eLpNorm (fun x => euclideanNorm (gradient f x)) 2 volume := by
  have hint := integral_sq_sub_comp_sub_le hf hfc (-h)
  have hsq : euclideanSq (-h) = euclideanNorm h ^ 2 := by
    rw [← euclideanNorm_neg_vec h, euclideanNorm, Real.sq_sqrt (euclideanSq_nonneg _)]
  have hT : ∀ x, (f x - f (x - -h)) ^ 2 = (f (x + h) - f x) ^ 2 := fun x => by
    rw [sub_neg_eq_add]
    ring
  simp_rw [hT] at hint
  rw [hsq] at hint
  have hTc : Continuous fun x => f (x + h) - f x :=
    (hf.continuous.comp (continuous_id.add continuous_const)).sub hf.continuous
  have h1 : HasCompactSupport fun x => f (x + h) := by
    simpa [Function.comp_def] using hfc.comp_homeomorph (Homeomorph.addRight h)
  have hTcs : HasCompactSupport fun x => f (x + h) - f x := h1.sub hfc
  have hT2cs : HasCompactSupport fun x => (f (x + h) - f x) ^ 2 :=
    hTcs.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  have hTint : Integrable fun x => (f (x + h) - f x) ^ 2 :=
    (hTc.pow 2).integrable_of_hasCompactSupport hT2cs
  have hG2 : ∀ x, euclideanNorm (gradient f x) ^ 2 = gradSq f x := fun x => by
    rw [euclideanNorm_sq_eq_sum_sq]
    simp only [gradSq, gradient]
  have hGm : Measurable fun x => euclideanNorm (gradient f x) :=
    measurable_euclideanNorm_fun.comp
      (measurable_pi_iff.2 fun i => (continuous_coordinateDerivative hf i).measurable)
  have hGint : Integrable fun x => euclideanNorm (gradient f x) ^ 2 := by
    simp_rw [hG2]
    exact integrable_gradSq hf hfc
  have e1 := eLpNorm_two_rpow_eq hTc.aestronglyMeasurable hTint
  have e2 := eLpNorm_two_rpow_eq hGm.aestronglyMeasurable hGint
  simp_rw [hG2] at e2
  have hnn : 0 ≤ euclideanNorm h := euclideanNorm_nonneg_vec h
  rw [← ENNReal.rpow_le_rpow_iff (two_pos : (0 : ℝ) < 2), ENNReal.mul_rpow_of_nonneg _ _ two_pos.le,
    e1, e2, ENNReal.ofReal_rpow_of_nonneg hnn two_pos.le, Real.rpow_two,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hint

/-- **Translation estimate for `H¹`**: `‖g(· + h) - g‖_{L²} ≤ |h| ‖∇g‖_{L²}` for `g ∈ H¹(ℝ^d)` with
weak gradient `Dg`. -/
theorem eLpNorm_translate_sub_le {g : Vec d → ℝ} {Dg : Vec d → Vec d}
    (hg : IsW1p Set.univ 2 g Dg) (h : Vec d) :
    eLpNorm (fun x => g (x + h) - g x) 2 volume ≤
      ENNReal.ofReal (euclideanNorm h) * eLpNorm (fun x => euclideanNorm (Dg x)) 2 volume := by
  obtain ⟨A⟩ := PDE.W1pFunction.hasSupportedSmoothApproximation_univ (p := 2) one_le_two
    ENNReal.ofNat_ne_top hg.toW1pFunction
  have hgm : AEStronglyMeasurable g volume := by simpa using hg.1.aestronglyMeasurable
  have hDm : ∀ i, AEStronglyMeasurable (fun x => Dg x i) volume := fun i => by
    simpa using (hg.2.1.eval i).aestronglyMeasurable
  have hDvm : AEStronglyMeasurable Dg volume := by simpa using hg.2.1.aestronglyMeasurable
  set a : ℕ → ℝ≥0∞ := fun n => eLpNorm (A.approx n - g) 2 volume with ha
  set b : ℕ → ℝ≥0∞ := fun n => ∑ i, eLpNorm (fun x => fderiv ℝ (A.approx n) x (PDE.basisVec i) -
    Dg x i) 2 volume with hb
  have ha0 : Filter.Tendsto a Filter.atTop (nhds 0) := by simpa [PDE.volumeOn, a] using A.tendsto_value
  have hb0 : Filter.Tendsto b Filter.atTop (nhds 0) := by
    have := tendsto_finsetSum Finset.univ (fun i _ => by simpa [PDE.volumeOn] using A.tendsto_grad i)
    simpa [b] using this
  set G : ℝ≥0∞ := eLpNorm (fun x => euclideanNorm (Dg x)) 2 volume with hG
  have hbound : ∀ n, eLpNorm (fun x => g (x + h) - g x) 2 volume ≤
      ENNReal.ofReal (euclideanNorm h) * (G + b n) + 2 * a n := by
    intro n
    have hsm : ContDiff ℝ 1 (A.approx n) := (A.approx_smooth n).of_le (by simp)
    have hψ := eLpNorm_translate_sub_le_of_contDiff hsm (A.approx_hasCompactSupport n) h
    have hgrad : eLpNorm (fun x => euclideanNorm (gradient (A.approx n) x)) 2 volume ≤ G + b n := by
      have hvm : AEStronglyMeasurable (fun x => gradient (A.approx n) x - Dg x) volume :=
        ((measurable_pi_iff.2 fun i => (continuous_coordinateDerivative hsm i).measurable).aestronglyMeasurable).sub hDvm
      calc eLpNorm (fun x => euclideanNorm (gradient (A.approx n) x)) 2 volume
          ≤ eLpNorm (fun x => euclideanNorm (Dg x) + euclideanNorm (gradient (A.approx n) x - Dg x)) 2 volume := by
            refine eLpNorm_mono_enorm ?_ fun x => ?_
            · exact (measurable_euclideanNorm_fun.comp
                (measurable_pi_iff.2 fun i => (continuous_coordinateDerivative hsm i).measurable)).aestronglyMeasurable
            · have h1 : euclideanNorm (gradient (A.approx n) x) ≤
                  euclideanNorm (Dg x) + euclideanNorm (gradient (A.approx n) x - Dg x) := by
                have := euclideanNorm_add_le (Dg x) (gradient (A.approx n) x - Dg x)
                simpa using this
              have h2 : 0 ≤ euclideanNorm (gradient (A.approx n) x) := euclideanNorm_nonneg_vec _
              have h3 : 0 ≤ euclideanNorm (Dg x) + euclideanNorm (gradient (A.approx n) x - Dg x) :=
                add_nonneg (euclideanNorm_nonneg_vec _) (euclideanNorm_nonneg_vec _)
              rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg h2, Real.norm_of_nonneg h3]
              exact ENNReal.ofReal_le_ofReal h1
        _ ≤ G + eLpNorm (fun x => euclideanNorm (gradient (A.approx n) x - Dg x)) 2 volume := by
            refine (eLpNorm_add_le (f := fun x => euclideanNorm (Dg x))
              (g := fun x => euclideanNorm (gradient (A.approx n) x - Dg x)) one_le_two).trans ?_
            exact le_rfl
        _ ≤ G + b n := by
            refine add_le_add le_rfl ?_
            exact eLpNorm_euclideanNorm_le_sum (μ := volume) one_le_two hvm
    have hu : AEStronglyMeasurable (A.approx n - g) volume :=
      (A.approx_smooth n).continuous.aestronglyMeasurable.sub hgm
    have hdecomp : (fun x => g (x + h) - g x) =
        ((fun x => A.approx n (x + h) - A.approx n x) - fun x => (A.approx n - g) (x + h)) +
          (A.approx n - g) := by
      funext x
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [hdecomp]
    calc _ ≤ eLpNorm ((fun x => A.approx n (x + h) - A.approx n x) -
            fun x => (A.approx n - g) (x + h)) 2 volume + eLpNorm (A.approx n - g) 2 volume :=
          eLpNorm_add_le one_le_two
      _ ≤ (eLpNorm (fun x => A.approx n (x + h) - A.approx n x) 2 volume +
            eLpNorm (fun x => (A.approx n - g) (x + h)) 2 volume) + a n :=
          add_le_add (eLpNorm_sub_le one_le_two) le_rfl
      _ ≤ (ENNReal.ofReal (euclideanNorm h) * (G + b n) + a n) + a n := by
          rw [eLpNorm_comp_add_right_vec hu]
          exact add_le_add (add_le_add (hψ.trans (mul_le_mul' le_rfl hgrad)) le_rfl) le_rfl
      _ = ENNReal.ofReal (euclideanNorm h) * (G + b n) + 2 * a n := by
          rw [add_assoc, ← two_mul]
  have hlim : Filter.Tendsto (fun n => ENNReal.ofReal (euclideanNorm h) * (G + b n) + 2 * a n)
      Filter.atTop (nhds (ENNReal.ofReal (euclideanNorm h) * (G + 0) + 2 * 0)) :=
    Filter.Tendsto.add
      (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hb0) (Or.inr ENNReal.ofReal_ne_top))
      (ENNReal.Tendsto.const_mul ha0 (Or.inr (by norm_num)))
  simpa using ge_of_tendsto' hlim hbound

/-! ### The `L^q` bound from Sobolev's inequality on a ball -/

private theorem norm_le_euclideanNorm_vec (x : Vec d) : ‖x‖ ≤ euclideanNorm x := by
  rw [euclideanNorm_eq_norm_toLp]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  simpa using PiLp.norm_apply_le (WithLp.toLp 2 x) i

/-- The weak gradient vanishes almost everywhere outside a closed set off which `g` vanishes. -/
theorem ae_weakGradient_eq_zero_off_closed {g : Vec d → ℝ} {Dg : Vec d → Vec d}
    (hw : HasWeakGradient Set.univ g Dg) {S : Set (Vec d)} (hS : IsClosed S)
    (hg0 : ∀ x, x ∉ S → g x = 0) (i : Fin d) : ∀ᵐ x, x ∉ S → Dg x i = 0 := by
  have key := hS.isOpen_compl.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun x => Dg x i) ((locallyIntegrableOn_univ.mp (hw i).2.1).locallyIntegrableOn _) ?_
  · filter_upwards [key] with x hx hxs using hx hxs
  · intro φ hφ hφc hφU
    have e := (hw i).2.2 φ ⟨hφ, hφc, Set.subset_univ _⟩
    simp only [Measure.restrict_univ] at e
    have h0 : ∀ x, g x * coordinateDerivative i φ x = 0 := by
      intro x
      by_cases hx : x ∈ S
      · have hxφ : x ∉ tsupport φ := fun hxφ => hφU hxφ hx
        simp [coordinateDerivative_eq_zero_of_notMem_tsupport hxφ]
      · simp [hg0 x hx]
    simp only [h0, integral_zero] at e
    have e2 : ∫ x, Dg x i * φ x = 0 := by linarith
    simpa [smul_eq_mul, mul_comm] using e2

/-- An `L²` function vanishing (almost everywhere) outside a set `S` has `L^s` norm,
`1 ≤ s ≤ 2`, at most `|S|^{1/s - 1/2}` times its `L²` norm. -/
theorem eLpNorm_le_of_ae_eq_zero_off {S : Set (Vec d)} {f : Vec d → ℝ}
    (hfm : AEStronglyMeasurable f volume) (hf0 : ∀ᵐ x, x ∉ S → f x = 0) {s : ℝ} (hs1 : 1 ≤ s)
    (hs2 : s ≤ 2) :
    eLpNorm f (ENNReal.ofReal s) volume ≤ volume S ^ (1 / s - 1 / 2) * eLpNorm f 2 volume := by
  have hae : f =ᵐ[volume] S.indicator f := by
    filter_upwards [hf0] with x hx
    by_cases hxS : x ∈ S
    · simp [hxS]
    · simp [hxS, hx hxS]
  have hind : AEStronglyMeasurable (S.indicator f) volume := hfm.congr hae
  have hsupp : ∀ r : ℝ≥0∞, eLpNorm (S.indicator f) r (volume.restrict S) =
      eLpNorm (S.indicator f) r volume := fun r =>
    eLpNorm_restrict_eq_of_support_subset hind Set.support_indicator_subset
  have hle : ENNReal.ofReal s ≤ 2 := by
    rw [← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal hs2
  have key := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict S) hle hind.restrict
  rw [Measure.restrict_apply_univ, hsupp, hsupp, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofNat] at key
  rw [eLpNorm_congr_ae hae, eLpNorm_congr_ae hae]
  rw [mul_comm]
  exact key

/-- **The Sobolev inequality on a ball**: for `g ∈ H¹(ℝ^d)` vanishing outside a closed ball `S`
and `1 ≤ s < 2`, `g ∈ W^{1,s}(ℝ^d)` and `‖g‖_{W^{1,s}} ≤ |S|^{1/s - 1/2} ‖g‖_{W^{1,2}}`. -/
theorem isW1p_of_ae_eq_zero_off {S : Set (Vec d)} (hS : volume S ≠ ⊤) (hSc : IsClosed S)
    {g : Vec d → ℝ} {Dg : Vec d → Vec d} (hg : IsW1p Set.univ 2 g Dg)
    (hg0 : ∀ x, x ∉ S → g x = 0) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    IsW1p Set.univ (ENNReal.ofReal s) g Dg ∧
      w1pNorm Set.univ (ENNReal.ofReal s) g Dg ≤
        volume S ^ (1 / s - 1 / 2) * w1pNorm Set.univ 2 g Dg := by
  have hV : volume S ^ (1 / s - 1 / 2) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by
      have : 1 / 2 ≤ 1 / s := one_div_le_one_div_of_le (by linarith) hs2
      linarith) hS
  have hgm : AEStronglyMeasurable g volume := by simpa using hg.1.aestronglyMeasurable
  have hg2 : eLpNorm g 2 volume < ⊤ := (by simpa using hg.1 : MemLp g 2 volume)
  have hDi : ∀ i, MemLp (fun x => Dg x i) 2 volume := fun i => by
    simpa using hg.2.1.eval i
  have hbg := eLpNorm_le_of_ae_eq_zero_off hgm (Filter.Eventually.of_forall hg0) hs1 hs2
  have hbD : ∀ i, eLpNorm (fun x => Dg x i) (ENNReal.ofReal s) volume ≤
      volume S ^ (1 / s - 1 / 2) * eLpNorm (fun x => Dg x i) 2 volume := fun i =>
    eLpNorm_le_of_ae_eq_zero_off (hDi i).aestronglyMeasurable
      (ae_weakGradient_eq_zero_off_closed hg.2.2 hSc hg0 i) hs1 hs2
  refine ⟨⟨?_, ?_, hg.2.2⟩, ?_⟩
  · rw [Measure.restrict_univ]
    exact hbg.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hV) hg2)
  · rw [Measure.restrict_univ]
    exact MemLp.of_eval fun i => (hbD i).trans_lt
      (ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hV) (hDi i))
  · unfold w1pNorm
    simp only [Measure.restrict_univ]
    rw [mul_add, Finset.mul_sum]
    exact add_le_add hbg (Finset.sum_le_sum fun i _ => hbD i)

/-! ### The exponents -/

/-- **The exponents of the interpolation.** If `α < 1 - d(1/2 - 1/p)`, `p ≥ 2`, there are
`1 ≤ s < 2`, `q = ds/(d - s) ≥ 2` and `θ ∈ (α, 1]` with `1/p = θ/2 + (1 - θ)/q`. -/
theorem exists_interpolation_exponents (hd : 2 ≤ d) {α p : ℝ} (hp : 2 ≤ p)
    (hαp : α < 1 - d * (1 / 2 - 1 / p)) :
    ∃ s q θ : ℝ, 1 ≤ s ∧ s < 2 ∧ q = d * s / (d - s) ∧ 2 ≤ q ∧ α < θ ∧ θ ≤ 1 ∧
      1 / p = θ / 2 + (1 - θ) / q := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hp0 : 0 < p := by linarith
  have hp2 : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
  have hd2 : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd'
  set θ₀ : ℝ := 1 - d * (1 / 2 - 1 / p) with hθ₀
  have hθ₀1 : θ₀ ≤ 1 := by nlinarith
  set θ : ℝ := (α + θ₀) / 2 with hθ
  have hαθ : α < θ := by linarith
  have hθθ₀ : θ < θ₀ := by linarith
  have h1θ : 0 < 1 - θ := by linarith
  set r : ℝ := (1 / p - θ / 2) / (1 - θ) with hr
  have hrθ : (1 - θ) * r = 1 / p - θ / 2 := by
    rw [hr]
    field_simp
  have hr1 : 1 / 2 - 1 / (d : ℝ) < r := by
    have key : (1 / p - θ / 2) - (1 / 2 - 1 / (d : ℝ)) * (1 - θ) = (θ₀ - θ) / d := by
      rw [hθ₀]
      field_simp
      ring
    have h2 : 0 < (θ₀ - θ) / d := div_pos (by linarith) hdpos
    by_contra hcon
    have hcon' := not_lt.1 hcon
    nlinarith [mul_le_mul_of_nonneg_left hcon' h1θ.le]
  have hr2 : r ≤ 1 / 2 := by
    by_contra hcon
    have hcon' := not_le.1 hcon
    nlinarith [mul_lt_mul_of_pos_left hcon' h1θ]
  have hr0 : 0 < r := by linarith
  set s : ℝ := d / (r * d + 1) with hs
  have hrd : 0 < r * d + 1 := by positivity
  have hs1 : 1 ≤ s := by
    rw [hs, le_div_iff₀ hrd]
    nlinarith
  have hs2 : s < 2 := by
    rw [hs, div_lt_iff₀ hrd]
    have : (1 / 2 - 1 / (d : ℝ)) * d < r * d := mul_lt_mul_of_pos_right hr1 hdpos
    have e : (1 / 2 - 1 / (d : ℝ)) * d = d / 2 - 1 := by field_simp
    nlinarith
  have hds : 0 < (d : ℝ) - s := by linarith
  have hq : 1 / r = d * s / (d - s) := by
    have e : (d : ℝ) - s = d ^ 2 * r / (r * d + 1) := by
      rw [hs]
      field_simp
      ring
    rw [e, hs]
    field_simp
  refine ⟨s, 1 / r, θ, hs1, hs2, hq, ?_, hαθ, by linarith, ?_⟩
  · rw [le_div_iff₀ hr0]
    linarith
  · have : (1 - θ) / (1 / r) = (1 - θ) * r := by simp [div_eq_mul_inv]
    rw [this, hrθ]
    ring

/-! ### Almost everywhere equal functions -/

theorem fractionalSeminormOn_congr_ae {α : ℝ} {p : ℝ≥0∞} (hp : p ≠ ⊤) {U : Set (Vec d)}
    {g g' : Vec d → ℝ} (h : g =ᵐ[volume] g') :
    fractionalSeminormOn α p U g = fractionalSeminormOn α p U g' := by
  unfold fractionalSeminormOn
  simp only [hp, ↓reduceIte]
  congr 2
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae h] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae h] with y hy
  rw [hx, hy]

/-- The `L^p` norm by interpolation between `L²` and `L^q`. -/
theorem eLpNorm_le_of_interp {f : Vec d → ℝ} (hf : AEStronglyMeasurable f volume) {p q θ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hpq : 1 / p = θ / 2 + (1 - θ) / q) {M : ℝ≥0∞} (h2 : eLpNorm f 2 volume ≤ M)
    (hQ : eLpNorm f (ENNReal.ofReal q) volume ≤ M) : eLpNorm f (ENNReal.ofReal p) volume ≤ M := by
  have key := lintegral_enorm_rpow_le_of_eLpNorm_le hf hp hq hθ0 hθ1 hpq h2 hQ
  rw [lintegral_enorm_rpow_eq_eLpNorm_rpow hf hp, ← ENNReal.rpow_add_of_nonneg _ _
    (mul_nonneg hp.le hθ0) (mul_nonneg hp.le (by linarith))] at key
  have e : p * θ + p * (1 - θ) = p := by ring
  rw [e] at key
  exact (ENNReal.rpow_le_rpow_iff hp).1 key

/-! ### The embedding -/

/-- **The fractional embedding** `H¹ ⊆ W^{α,p}` for functions vanishing outside a ball (the book:
[1, Theorem 7.58]): for `d ≥ 2`, `α ∈ (0, 1)`, `p ≥ 2` with `α < 1 - d (1/2 - 1/p)` there is
`C(d, α, p, R)` such that every `g ∈ H¹(ℝ^d)` with weak gradient `Dg` and `g = 0` outside `B_R` has
`‖g‖_{L^p} + [g]_{W^{α,p}} ≤ C (‖g‖_{L²} + ‖∇g‖_{L²})`. -/
theorem exists_eLpNorm_add_sobolevSeminorm_le (hd : 2 ≤ d) {R α p : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hp : 2 ≤ p) (hαp : α < 1 - d * (1 / 2 - 1 / p)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Vec d → ℝ) (Dg : Vec d → Vec d), IsW1p Set.univ 2 g Dg →
      (∀ x, x ∉ originBall d R → g x = 0) →
      eLpNorm g (ENNReal.ofReal p) volume + sobolevSeminorm α (ENNReal.ofReal p) Set.univ g Dg ≤
        ENNReal.ofReal C * w1pNorm Set.univ 2 g Dg := by
  obtain ⟨s, q, θ, hs1, hs2, hq, hq2, hαθ, hθ1, hpq⟩ := exists_interpolation_exponents hd hp hαp
  have hp0 : 0 < p := by linarith
  have hθ0 : 0 ≤ θ := by linarith
  obtain ⟨c, hc, hfrac⟩ := exists_fractionalSeminormOn_le_of_translation (d := d) (by omega) hα0
    hα1 hp0 hq2 hαθ hθ1 hpq
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨Cs, hCs, hsob⟩ := theorem_B_8_one (d := d) s hs1 (by linarith)
  set S : Set (Vec d) := Metric.closedBall (0 : Vec d) R with hSdef
  have hSfin : volume S ≠ ⊤ := measure_closedBall_lt_top.ne
  have hSc : IsClosed S := Metric.isClosed_closedBall
  have hVtop : volume S ^ (1 / s - 1 / 2) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by
      have : 1 / 2 ≤ 1 / s := one_div_le_one_div_of_le (by linarith) hs2.le
      linarith) hSfin
  set V : ℝ≥0∞ := volume S ^ (1 / s - 1 / 2) with hV
  refine ⟨(1 + c) * (2 + Cs * V.toReal), by positivity, ?_⟩
  intro g Dg hg hg0
  have hgS : ∀ x, x ∉ S → g x = 0 := fun x hx => hg0 x (fun hx' => hx (by
    rw [hSdef, Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_euclideanNorm_vec x).trans hx'.le))
  obtain ⟨hgs, hnorm⟩ := isW1p_of_ae_eq_zero_off hSfin hSc hg hgS hs1 hs2.le
  have hgm : AEStronglyMeasurable g volume := by simpa using hg.1.aestronglyMeasurable
  have hDvm : AEStronglyMeasurable Dg volume := by simpa using hg.2.1.aestronglyMeasurable
  set B : ℝ≥0∞ := eLpNorm (fun x => euclideanNorm (Dg x)) 2 volume with hB
  set w : ℝ≥0∞ := w1pNorm Set.univ 2 g Dg with hw
  have h2w : eLpNorm g 2 volume ≤ w := by
    have := eLpNorm_le_w1pNorm Set.univ 2 g Dg
    simpa using this
  have hBw : B ≤ w := by
    refine (eLpNorm_euclideanNorm_le_sum (μ := volume) one_le_two hDvm).trans ?_
    rw [hw]
    unfold w1pNorm
    simp only [Measure.restrict_univ]
    exact le_add_self
  have hqw : eLpNorm g (ENNReal.ofReal q) volume ≤ ENNReal.ofReal Cs * (V * w) := by
    have h1 := hsob g Dg hgs
    rw [← hq] at h1
    exact h1.trans (mul_le_mul' le_rfl hnorm)
  set M : ℝ≥0∞ := eLpNorm g 2 volume + B + eLpNorm g (ENNReal.ofReal q) volume with hM
  have hMw : M ≤ (2 + ENNReal.ofReal Cs * V) * w := by
    calc M ≤ w + w + ENNReal.ofReal Cs * (V * w) := add_le_add (add_le_add h2w hBw) hqw
      _ = (2 + ENNReal.ofReal Cs * V) * w := by ring
  have hMp : eLpNorm g (ENNReal.ofReal p) volume ≤ M :=
    eLpNorm_le_of_interp hgm hp0 (by linarith) hθ0 hθ1 hpq (le_trans le_self_add le_self_add)
      le_add_self
  -- the fractional seminorm
  set g' := hgm.mk g with hg'
  have hgg' : g =ᵐ[volume] g' := hgm.ae_eq_mk
  have hmeas : Measurable g' := hgm.stronglyMeasurable_mk.measurable
  have htrans : ∀ h : Vec d, eLpNorm (fun x => g' (x + h) - g' x) 2 volume ≤
      ENNReal.ofReal (euclideanNorm h) * B := fun h => by
    have hae : (fun x => g' (x + h) - g' x) =ᵐ[volume] fun x => g (x + h) - g x := by
      have := (quasiMeasurePreserving_add_right volume h).ae_eq_comp hgg'.symm
      filter_upwards [this, hgg'] with x hx1 hx2
      simp only [Function.comp] at hx1
      rw [hx1, hx2]
    rw [eLpNorm_congr_ae hae]
    exact eLpNorm_translate_sub_le hg h
  have hfr := hfrac g' B hmeas htrans
  have hsemi : sobolevSeminorm α (ENNReal.ofReal p) Set.univ g Dg ≤ ENNReal.ofReal c * M := by
    have e : sobolevSeminorm α (ENNReal.ofReal p) Set.univ g Dg =
        fractionalSeminormOn α (ENNReal.ofReal p) Set.univ g := by
      unfold sobolevSeminorm
      simp [hα0.ne', hα1]
    rw [e, fractionalSeminormOn_congr_ae ENNReal.ofReal_ne_top hgg']
    refine hfr.trans (le_of_eq ?_)
    rw [eLpNorm_congr_ae hgg'.symm, eLpNorm_congr_ae hgg'.symm]
  calc _ ≤ M + ENNReal.ofReal c * M := add_le_add hMp hsemi
    _ = (1 + ENNReal.ofReal c) * M := by ring
    _ ≤ (1 + ENNReal.ofReal c) * ((2 + ENNReal.ofReal Cs * V) * w) := mul_le_mul' le_rfl hMw
    _ = ENNReal.ofReal ((1 + c) * (2 + Cs * V.toReal)) * w := by
        rw [← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one hc.le,
          ENNReal.ofReal_add zero_le_two (by positivity), ENNReal.ofReal_one,
          ENNReal.ofReal_mul hCs.le, ENNReal.ofReal_toReal hVtop, ENNReal.ofReal_ofNat]

/-- **The corollary at `α₁ = 3/4`, `p₁ = dualProblemExponent d`**: the case used for the dual
problem in the proof of Proposition 6.19. -/
theorem exists_eLpNorm_add_sobolevSeminorm_le_dualProblem (hd : 2 ≤ d) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : Vec d → ℝ) (Dg : Vec d → Vec d), IsW1p Set.univ 2 g Dg →
      (∀ x, x ∉ originBall d R → g x = 0) →
      eLpNorm g (dualProblemExponent d) volume +
          sobolevSeminorm (3 / 4) (dualProblemExponent d) Set.univ g Dg ≤
        ENNReal.ofReal C * w1pNorm Set.univ 2 g Dg := by
  obtain ⟨h2, -, -, -, hadm⟩ := dualProblem_exponents_admissible (d := d) (by omega)
  have hne : dualProblemExponent d ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp2 : (2 : ℝ) ≤ (dualProblemExponent d).toReal := by
    have := ENNReal.toReal_mono hne h2.le
    simpa using this
  obtain ⟨C, hC, h⟩ := exists_eLpNorm_add_sobolevSeminorm_le hd (R := R) (α := 3 / 4)
    (by norm_num) (by norm_num) hp2 hadm
  rw [ENNReal.ofReal_toReal hne] at h
  exact ⟨C, hC, h⟩

end QSH
