import QuantitativeStochasticHomogenization.AppD.PropositionD2Fractional
import QuantitativeStochasticHomogenization.Ch06.Sec02.SingularIntegrals
import QuantitativeStochasticHomogenization.Front.BallBasics
import QuantitativeStochasticHomogenization.AppB.ConvexMorreySmooth
import QuantitativeStochasticHomogenization.AppD.RemarkB6Euclidean
import QuantitativeStochasticHomogenization.AppD.PropositionD5Fractional

/-!
# Appendix D, the observation of Proposition D.5, `α ∉ ℕ`: the fractional seminorm tools

Part of the filled gap d5l, conjunct F (`α = m + β`, `β ∈ (0, 1)`) of `liftingObservation_statement`
(AKM.txt 30018-30020; FILL ROUTE check lc-chk2 d5l: SOUND). The tools for the seminorm (B.2):
* `lintegral_enorm_translate_sub_rpow_le`: `‖f(· + z) - f‖_{L^p} ≤ ‖z‖ ‖Df‖_{L^p}` for `f ∈ C¹`;
* lemma L, `exists_fractionalSeminorm_le_fderiv`: `[f]_{W^{σ,p}} ≤ C (‖f‖_{L^p} + ‖Df‖_{L^p})`,
  split at `|z| = 1` (`exists_lintegral_kernel_le`, with the power integrals of
  `Ch06/Sec02/SingularIntegrals.lean`);
* `fractionalSeminorm_eq_lintegral_prod`: the seminorm as an `L^p` norm on `ℝ^d × ℝ^d` of the
  quotient `gagliardoQuotient`, and the product rule `exists_fractionalSeminorm_mul_le`:
  `[φ f]_σ ≤ M [f]_σ + C (M + L) ‖f‖_{L^p}` for `|φ| ≤ M`, `φ` `L`-Lipschitz;
* homogeneity of (B.2), (B.3), and `exists_fractionalSobolevNorm_le_integer`:
  `‖g‖_{W^{k'+σ,p}} ≤ C ‖g‖_{W^{k'+1,p}}` (norms (B.3), (B.1)); hence the part F(a) comparison
  `exists_negativeIntegerSobolevNormDistrib_le_fractional`:
  `‖∂_l u‖_{W^{-(k'+1),q}} ≤ C ‖∂_l u‖_{W^{-(k'+σ),q}}`.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `‖L‖ ≤ Σ_i |L e_i|` for a linear form on `Vec d` (sup norm). -/
theorem norm_clm_le_sum_coord (L : Vec d →L[ℝ] ℝ) : ‖L‖ ≤ ∑ i, |L (unitVector i)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => abs_nonneg _)
    fun v => ?_
  have hv : v = ∑ i, v i • unitVector i := by
    ext j
    simp [unitVector, Finset.sum_apply, Pi.single_apply]
  calc ‖L v‖ = |∑ i, v i * L (unitVector i)| := by
        rw [Real.norm_eq_abs]
        conv_lhs => rw [hv]
        simp [map_sum, map_smul, smul_eq_mul]
    _ ≤ ∑ i, |v i| * |L (unitVector i)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp [abs_mul]
    _ ≤ ∑ i, ‖v‖ * |L (unitVector i)| := by
        gcongr with i
        exact norm_le_pi_norm v i
    _ = (∑ i, |L (unitVector i)|) * ‖v‖ := by rw [← Finset.mul_sum, mul_comm]

/-- Pointwise mean value along `[x, x + z]`, from `ConvexMorrey.enorm_sub_le_lintegral_fderiv`:
`‖f(x + z) - f(x)‖ₑ ≤ ‖z‖ₑ ∫_0^1 ‖Df(x + tz)‖ₑ dt`. -/
theorem enorm_translate_sub_le_lintegral {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) (x z : Vec d) :
    ‖f (x + z) - f x‖ₑ ≤
      ‖z‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ f (x + t • z)‖ₑ := by
  have h := ConvexMorrey.enorm_sub_le_lintegral_fderiv hf x (x + z)
  simp only [add_sub_cancel_left] at h
  rw [Real.enorm_eq_ofReal_abs]
  refine h.trans (le_of_eq ?_)
  rw [← lintegral_const_mul' _ _ enorm_ne_top]
  refine lintegral_congr fun t => ?_
  rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, mul_comm]

/-- **Translations in `L^p`**: `‖f(· + z) - f‖_{L^p} ≤ ‖z‖ ‖Df‖_{L^p}` for `f ∈ C¹`, `p ≥ 1`. -/
theorem lintegral_enorm_translate_sub_rpow_le {p : ℝ} (hp : 1 < p) {f : Vec d → ℝ}
    (hf : ContDiff ℝ 1 f) (z : Vec d) :
    ∫⁻ x, ‖f (x + z) - f x‖ₑ ^ p ≤ ‖z‖ₑ ^ p * ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ p := by
  have hp0 : 0 < p := by linarith
  have hcont : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  set g : Vec d → ℝ≥0∞ := fun y => ‖fderiv ℝ f y‖ₑ with hg
  have hgm : Measurable g := hcont.measurable.enorm
  -- Jensen on `(0, 1]`: `(∫ F)^p ≤ ∫ F^p`
  have hJ : ∀ x, (∫⁻ t in Ioc (0 : ℝ) 1, g (x + t • z)) ^ p ≤
      ∫⁻ t in Ioc (0 : ℝ) 1, g (x + t • z) ^ p := by
    intro x
    have hpq : p.HolderConjugate (p / (p - 1)) := Real.HolderConjugate.conjExponent hp
    have hm : AEMeasurable (fun t : ℝ => g (x + t • z)) (volume.restrict (Ioc (0 : ℝ) 1)) :=
      (hgm.comp (measurable_const.add (measurable_id.smul_const z))).aemeasurable
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioc (0 : ℝ) 1)) hpq hm
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_const, Real.volume_Ioc,
      sub_zero, ENNReal.ofReal_one] at h
    calc (∫⁻ t in Ioc (0 : ℝ) 1, g (x + t • z)) ^ p
        ≤ ((∫⁻ t in Ioc (0 : ℝ) 1, g (x + t • z) ^ p) ^ (1 / p)) ^ p := by gcongr
      _ = _ := by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  calc ∫⁻ x, ‖f (x + z) - f x‖ₑ ^ p
      ≤ ∫⁻ x, ‖z‖ₑ ^ p * ∫⁻ t in Ioc (0 : ℝ) 1, g (x + t • z) ^ p := by
        refine lintegral_mono fun x => ?_
        calc ‖f (x + z) - f x‖ₑ ^ p
            ≤ (‖z‖ₑ * ∫⁻ t in Ioc (0 : ℝ) 1, g (x + t • z)) ^ p := by
              gcongr
              exact enorm_translate_sub_le_lintegral hf x z
          _ = ‖z‖ₑ ^ p * (∫⁻ t in Ioc (0 : ℝ) 1, g (x + t • z)) ^ p :=
              ENNReal.mul_rpow_of_nonneg _ _ hp0.le
          _ ≤ _ := by gcongr; exact hJ x
    _ = ‖z‖ₑ ^ p * ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x, g (x + t • z) ^ p := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le enorm_ne_top)]
        congr 1
        refine lintegral_lintegral_swap ?_
        exact ((hgm.comp (measurable_fst.add (measurable_snd.smul_const z))).pow_const
          p).aemeasurable
    _ ≤ ‖z‖ₑ ^ p * ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ x, g x ^ p := by
        gcongr ‖z‖ₑ ^ p * ?_
        refine lintegral_mono fun t => ?_
        exact (lintegral_add_right_eq_self (fun x => g x ^ p) (t • z)).le
    _ ≤ ‖z‖ₑ ^ p * ∫⁻ x, g x ^ p := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]

/-- `‖z‖ ≤ |z|` (sup norm against the Euclidean norm). -/
theorem norm_le_euclideanNorm_lift (z : Vec d) : ‖z‖ ≤ euclideanNorm z :=
  (pi_norm_le_iff_of_nonneg (zero_le_euclideanNorm z)).2 fun i => by
    rw [Real.norm_eq_abs]
    exact abs_coord_le_euclideanNorm z i

/-- `|a|^p / r^e = r^{-e} |a|^p` for `r ≥ 0`, `e ≠ 0` (both sides vanish at `r = 0`). -/
theorem div_rpow_eq_rpow_neg_mul_lift (a : ℝ) {r e : ℝ} (hr : 0 ≤ r) (he : e ≠ 0) (p : ℝ) :
    |a| ^ p / r ^ e = r ^ (-e) * |a| ^ p := by
  rcases hr.lt_or_eq with hr | hr
  · rw [Real.rpow_neg hr.le, div_eq_inv_mul]
  · subst hr
    rw [Real.zero_rpow he, Real.zero_rpow (neg_ne_zero.mpr he), div_zero, zero_mul]

/-- **The integral against `|z|^{-d-σp}`** of a function bounded by `|z|^p B` and by `A`:
`≤ c₁ B + c₂ A` (split at `|z| = 1`). -/
theorem exists_lintegral_kernel_le (hd : 0 < d) {σ p : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hp : 1 < p) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ ∀ (F : Vec d → ℝ≥0∞) (A B : ℝ≥0∞),
      (∀ z, F z ≤ ENNReal.ofReal (euclideanNorm z ^ p) * B) → (∀ z, F z ≤ A) →
      ∫⁻ z, ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + σ * p))) * F z ≤
        ENNReal.ofReal c₁ * B + ENNReal.ofReal c₂ * A := by
  have hp0 : 0 < p := by linarith
  have hγ : 0 < p - σ * p := by nlinarith
  obtain ⟨c₁, hc₁, h₁⟩ := exists_lintegral_rpow_lt_le (d := d) hd hγ
  obtain ⟨c₂, hc₂, h₂⟩ := exists_lintegral_rpow_ge_le (d := d) hd (mul_pos hσ0 hp0)
  refine ⟨c₁, c₂, hc₁.le, hc₂.le, fun F A B hB hA => ?_⟩
  set S₁ : Set (Vec d) := {z | 0 < euclideanNorm z ∧ euclideanNorm z < 1} with hS₁
  set S₂ : Set (Vec d) := {z | 1 ≤ euclideanNorm z} with hS₂
  have hm : Measurable (euclideanNorm : Vec d → ℝ) := euclideanNorm_continuous.measurable
  have hS₁m : MeasurableSet S₁ :=
    (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)
  have hS₂m : MeasurableSet S₂ := measurableSet_le measurable_const hm
  have hpt : ∀ z, ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + σ * p))) * F z ≤
      S₁.indicator (fun z => ENNReal.ofReal (euclideanNorm z ^ (p - σ * p - d)) * B) z +
        S₂.indicator (fun z => ENNReal.ofReal (euclideanNorm z ^ (-(d : ℝ) - σ * p)) * A) z := by
    intro z
    have hr := zero_le_euclideanNorm z
    have he : -((d : ℝ) + σ * p) ≠ 0 := by
      have : (0 : ℝ) < d + σ * p := by positivity
      linarith
    rcases hr.lt_or_eq with hr | hr
    · by_cases h1 : euclideanNorm z < 1
      · have hz : z ∈ S₁ := ⟨hr, h1⟩
        rw [indicator_of_mem hz]
        refine le_add_right ?_
        calc ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + σ * p))) * F z
            ≤ ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + σ * p))) *
                (ENNReal.ofReal (euclideanNorm z ^ p) * B) := by gcongr; exact hB z
          _ = _ := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr]
              congr 3
              ring
      · have hz : z ∈ S₂ := le_of_not_gt h1
        rw [indicator_of_mem hz]
        refine le_add_left ?_
        calc ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + σ * p))) * F z
            ≤ ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + σ * p))) * A := by
              gcongr; exact hA z
          _ = _ := by congr 3; ring
    · rw [← hr, Real.zero_rpow he, ENNReal.ofReal_zero, zero_mul]
      exact zero_le
  calc ∫⁻ z, ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + σ * p))) * F z
      ≤ ∫⁻ z, (S₁.indicator (fun z => ENNReal.ofReal (euclideanNorm z ^ (p - σ * p - d)) * B) z +
          S₂.indicator (fun z => ENNReal.ofReal (euclideanNorm z ^ (-(d : ℝ) - σ * p)) * A) z) :=
        lintegral_mono hpt
    _ = (∫⁻ z in S₁, ENNReal.ofReal (euclideanNorm z ^ (p - σ * p - d))) * B +
          (∫⁻ z in S₂, ENNReal.ofReal (euclideanNorm z ^ (-(d : ℝ) - σ * p))) * A := by
        rw [lintegral_add_left ((((hm.pow_const _).ennreal_ofReal).mul_const _).indicator hS₁m),
          lintegral_indicator hS₁m, lintegral_indicator hS₂m,
          lintegral_mul_const _ (hm.pow_const _).ennreal_ofReal,
          lintegral_mul_const _ (hm.pow_const _).ennreal_ofReal]
    _ ≤ ENNReal.ofReal (c₁ * 1 ^ (p - σ * p)) * B + ENNReal.ofReal (c₂ * 1 ^ (-(σ * p))) * A := by
        gcongr
        · exact h₁ 1 one_pos
        · exact h₂ 1 one_pos
    _ = ENNReal.ofReal c₁ * B + ENNReal.ofReal c₂ * A := by simp

/-- The inner Gagliardo integral after `y = x + z`. -/
theorem lintegral_gagliardo_inner_eq {σ p : ℝ} (hp0 : 0 < p) (he : (d : ℝ) + σ * p ≠ 0)
    (h : Vec d → ℝ) (x : Vec d) :
    ∫⁻ y, ENNReal.ofReal (|h x - h y| ^ p / euclideanNorm (x - y) ^ ((d : ℝ) + σ * p)) =
      ∫⁻ z, ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + σ * p))) * ‖h (x + z) - h x‖ₑ ^ p := by
  rw [← lintegral_add_left_eq_self _ x]
  refine lintegral_congr fun z => ?_
  rw [euclideanNorm_sub_comm, add_sub_cancel_left, abs_sub_comm,
    div_rpow_eq_rpow_neg_mul_lift _ (zero_le_euclideanNorm z) he,
    ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_euclideanNorm z) _),
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← Real.enorm_eq_ofReal_abs]

/-- On `ℝ^0` the seminorm vanishes. -/
theorem fractionalSeminorm_dim_zero {σ p : ℝ} (hp0 : 0 < p) (f : Vec 0 → ℝ) :
    fractionalSeminorm σ p f = 0 := by
  unfold fractionalSeminorm
  have : ∀ x y : Vec 0, ENNReal.ofReal (|f x - f y| ^ p /
      euclideanNorm (x - y) ^ (((0 : ℕ) : ℝ) + σ * p)) = 0 := by
    intro x y
    rw [Subsingleton.elim x y, sub_self, abs_zero, Real.zero_rpow hp0.ne', zero_div,
      ENNReal.ofReal_zero]
  simp only [this, lintegral_zero, mul_zero]
  exact ENNReal.zero_rpow_of_pos (by positivity)

/-- `‖a - b‖ₑ^p ≤ 2^{p-1} (‖a‖ₑ^p + ‖b‖ₑ^p)` for `p ≥ 1`. -/
theorem enorm_sub_rpow_le_lift {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    ‖a - b‖ₑ ^ p ≤ 2 ^ (p - 1) * (‖a‖ₑ ^ p + ‖b‖ₑ ^ p) :=
  (ENNReal.rpow_le_rpow (enorm_sub_le) (by linarith)).trans
    (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)

/-- `2^{p-1} (I + I) = 2^p I`. -/
theorem two_rpow_sub_one_mul_add_self {p : ℝ} (I : ℝ≥0∞) :
    (2 : ℝ≥0∞) ^ (p - 1) * (I + I) = ENNReal.ofReal (2 ^ p) * I := by
  rw [← two_mul, ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
  nth_rewrite 2 [← ENNReal.rpow_one 2]
  rw [← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top, sub_add_cancel]

/-- **Lemma L**: `[f]_{W^{σ,p}(ℝ^d)} ≤ C (‖f‖_{L^p} + ‖Df‖_{L^p})` for `f ∈ C¹`, `σ ∈ (0, 1)`,
`p > 1` (translations in `L^p` and the split at `|z| = 1`). -/
theorem exists_fractionalSeminorm_le_fderiv {σ p : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → ℝ, ContDiff ℝ 1 f →
      fractionalSeminorm σ p f ≤ ENNReal.ofReal C *
        (eLpNorm f (ENNReal.ofReal p) volume +
          eLpNorm (fun x => ‖fderiv ℝ f x‖) (ENNReal.ofReal p) volume) := by
  have hp0 : 0 < p := by linarith
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨0, le_rfl, fun f _ => ?_⟩
    rw [fractionalSeminorm_dim_zero hp0]
    exact zero_le
  obtain ⟨c₁, c₂, hc₁, hc₂, hK⟩ := exists_lintegral_kernel_le (d := d) hd hσ0 hσ1 hp
  set K : ℝ := (1 - σ) * (c₁ + c₂ * 2 ^ p) with hKdef
  have hK0 : 0 ≤ K := by
    have : (0 : ℝ) ≤ 2 ^ p := by positivity
    have : 0 ≤ 1 - σ := by linarith
    positivity
  refine ⟨K ^ (1 / p), by positivity, fun f hf => ?_⟩
  have hfc : Continuous f := hf.continuous
  have hm : Measurable (euclideanNorm : Vec d → ℝ) := euclideanNorm_continuous.measurable
  set I : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ ^ p with hI
  set D : ℝ≥0∞ := ∫⁻ x, ‖fderiv ℝ f x‖ₑ ^ p with hD
  set k : Vec d → ℝ≥0∞ := fun z => ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + σ * p))) with hk
  set F : Vec d → ℝ≥0∞ := fun z => ∫⁻ x, ‖f (x + z) - f x‖ₑ ^ p with hF
  have he : (d : ℝ) + σ * p ≠ 0 := by positivity
  have hinner : ∀ x, ∫⁻ y, ENNReal.ofReal (|f x - f y| ^ p /
      euclideanNorm (x - y) ^ ((d : ℝ) + σ * p)) = ∫⁻ z, k z * ‖f (x + z) - f x‖ₑ ^ p :=
    lintegral_gagliardo_inner_eq hp0 he f
  have hS : ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|f x - f y| ^ p /
      euclideanNorm (x - y) ^ ((d : ℝ) + σ * p)) = ∫⁻ z, k z * F z := by
    simp_rw [hinner]
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun z => ?_
      rw [hF, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · exact ((((hm.comp measurable_snd).pow_const _).ennreal_ofReal).mul
        (((hfc.measurable.comp (measurable_fst.add measurable_snd)).sub
          (hfc.measurable.comp measurable_fst)).enorm.pow_const _)).aemeasurable
  have hB : ∀ z, F z ≤ ENNReal.ofReal (euclideanNorm z ^ p) * D := by
    intro z
    refine (lintegral_enorm_translate_sub_rpow_le hp hf z).trans ?_
    gcongr
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    exact ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (norm_nonneg _) (norm_le_euclideanNorm_lift z) hp0.le)
  have hA : ∀ z, F z ≤ ENNReal.ofReal (2 ^ p) * I := by
    intro z
    have hfm : Measurable fun x => ‖f x‖ₑ ^ p := hfc.measurable.enorm.pow_const _
    calc F z ≤ ∫⁻ x, 2 ^ (p - 1) * (‖f (x + z)‖ₑ ^ p + ‖f x‖ₑ ^ p) :=
          lintegral_mono fun x => enorm_sub_rpow_le_lift hp.le _ _
      _ = 2 ^ (p - 1) * (I + I) := by
          rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right _ hfm,
            lintegral_add_right_eq_self (fun x => ‖f x‖ₑ ^ p) z]
      _ = _ := two_rpow_sub_one_mul_add_self I
  have hmain := hK F _ _ hB hA
  have hX : ENNReal.ofReal (1 - σ) * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|f x - f y| ^ p /
      euclideanNorm (x - y) ^ ((d : ℝ) + σ * p)) ≤ ENNReal.ofReal K * (I + D) := by
    rw [hS]
    calc ENNReal.ofReal (1 - σ) * ∫⁻ z, k z * F z
        ≤ ENNReal.ofReal (1 - σ) * (ENNReal.ofReal c₁ * D + ENNReal.ofReal c₂ *
            (ENNReal.ofReal (2 ^ p) * I)) := by gcongr
      _ = ENNReal.ofReal ((1 - σ) * c₁) * D + ENNReal.ofReal ((1 - σ) * (c₂ * 2 ^ p)) * I := by
          rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul (by linarith),
            ENNReal.ofReal_mul hc₂]
          ring
      _ ≤ ENNReal.ofReal K * D + ENNReal.ofReal K * I := by
          have h2 : (0 : ℝ) ≤ c₂ * 2 ^ p := by positivity
          have h1 : 0 ≤ 1 - σ := by linarith
          gcongr
          · rw [hKdef]; nlinarith
          · rw [hKdef]; nlinarith
      _ = ENNReal.ofReal K * (I + D) := by ring
  have hpT : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp0' : ENNReal.ofReal p ≠ 0 := by simp [hp0]
  have hfL : eLpNorm f (ENNReal.ofReal p) volume = I ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0' hpT hfc.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
  have hDL : eLpNorm (fun x => ‖fderiv ℝ f x‖) (ENNReal.ofReal p) volume = D ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0' hpT
      (hf.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    simp only [enorm_norm, hD]
  unfold fractionalSeminorm
  rw [hfL, hDL]
  calc (ENNReal.ofReal (1 - σ) * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|f x - f y| ^ p /
        euclideanNorm (x - y) ^ ((d : ℝ) + σ * p))) ^ (1 / p)
      ≤ (ENNReal.ofReal K * (I + D)) ^ (1 / p) := by gcongr
    _ = ENNReal.ofReal (K ^ (1 / p)) * (I + D) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg hK0 (by positivity)]
    _ ≤ ENNReal.ofReal (K ^ (1 / p)) * (I ^ (1 / p) + D ^ (1 / p)) := by
        gcongr
        exact ENNReal.rpow_add_le_add_rpow _ _ (by positivity)
          (by rw [div_le_one hp0]; linarith)

/-- The Gagliardo quotient `(h x - h y) / |x - y|^{(d + σ p)/p}` on `ℝ^d × ℝ^d`. -/
def gagliardoQuotient (σ p : ℝ) (h : Vec d → ℝ) (q : Vec d × Vec d) : ℝ :=
  (h q.1 - h q.2) / euclideanNorm (q.1 - q.2) ^ (((d : ℝ) + σ * p) / p)

theorem measurable_gagliardoQuotient (σ p : ℝ) {h : Vec d → ℝ} (hh : Measurable h) :
    Measurable (gagliardoQuotient σ p h) :=
  ((hh.comp measurable_fst).sub (hh.comp measurable_snd)).div
    ((euclideanNorm_continuous.measurable.comp (measurable_fst.sub measurable_snd)).pow_const _)

theorem aemeasurable_gagliardoQuotient (σ p : ℝ) {h : Vec d → ℝ} (hh : AEMeasurable h volume) :
    AEMeasurable (gagliardoQuotient σ p h) (volume.prod volume) :=
  ((hh.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst)).sub
    (hh.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd))).div
    ((euclideanNorm_continuous.measurable.comp (measurable_fst.sub measurable_snd)).pow_const
      _).aemeasurable

/-- `ofReal (|a|^p / r^{d+σp}) = ‖a / r^{(d+σp)/p}‖ₑ^p`. -/
theorem ofReal_div_rpow_eq_enorm_rpow {σ p : ℝ} (hp0 : 0 < p) (a : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (|a| ^ p / r ^ ((d : ℝ) + σ * p)) =
      ‖a / r ^ (((d : ℝ) + σ * p) / p)‖ₑ ^ p := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, abs_div,
    abs_of_nonneg (Real.rpow_nonneg hr _), Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hr _),
    ← Real.rpow_mul hr, div_mul_cancel₀ _ hp0.ne']

/-- **The seminorm as an `L^p` norm on `ℝ^d × ℝ^d`**:
`[h]_{σ,p}^p = (1 - σ) ∫∫ |gagliardoQuotient|^p`. -/
theorem fractionalSeminorm_eq_lintegral_prod {σ p : ℝ} (hp0 : 0 < p) {h : Vec d → ℝ}
    (hh : AEMeasurable h volume) :
    fractionalSeminorm σ p h = (ENNReal.ofReal (1 - σ) *
      ∫⁻ q, ‖gagliardoQuotient σ p h q‖ₑ ^ p ∂(volume.prod volume)) ^ (1 / p) := by
  unfold fractionalSeminorm
  rw [lintegral_prod _ ((aemeasurable_gagliardoQuotient σ p hh).enorm.pow_const _)]
  congr 3
  funext x
  congr 1
  funext y
  exact ofReal_div_rpow_eq_enorm_rpow hp0 _ (zero_le_euclideanNorm _)

/-- **The seminorm of a product**: for `|φ| ≤ M` and `|φ x - φ y| ≤ L |x - y|`,
`[φ f]_{σ,p} ≤ M [f]_{σ,p} + C (M + L) ‖f‖_{L^p}`. -/
theorem exists_fractionalSeminorm_mul_le {σ p : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ f : Vec d → ℝ) (M L : ℝ), Continuous φ → Measurable f → 0 ≤ M →
      0 ≤ L → (∀ x, |φ x| ≤ M) → (∀ x y, |φ x - φ y| ≤ L * euclideanNorm (x - y)) →
      fractionalSeminorm σ p (fun x => φ x * f x) ≤ ENNReal.ofReal M * fractionalSeminorm σ p f +
        ENNReal.ofReal (C * (M + L)) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hp0 : 0 < p := by linarith
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨0, le_rfl, fun φ f M L _ _ _ _ _ _ => ?_⟩
    rw [fractionalSeminorm_dim_zero hp0]
    exact zero_le
  obtain ⟨c₁, c₂, hc₁, hc₂, hK⟩ := exists_lintegral_kernel_le (d := d) hd hσ0 hσ1 hp
  have h1σ : 0 ≤ 1 - σ := by linarith
  set A : ℝ := (1 - σ) * (c₁ + c₂ * 2 ^ p) with hAdef
  have hA0 : 0 ≤ A := by have : (0 : ℝ) ≤ 2 ^ p := by positivity
                         positivity
  refine ⟨A ^ (1 / p), by positivity, fun φ f M L hφ hf hM hL hφM hφL => ?_⟩
  have he : (d : ℝ) + σ * p ≠ 0 := by positivity
  set μ : Measure (Vec d × Vec d) := volume.prod volume with hμ
  set u : Vec d × Vec d → ℝ≥0∞ := fun q => ‖φ q.1 * gagliardoQuotient σ p f q‖ₑ with hu
  set v : Vec d × Vec d → ℝ≥0∞ := fun q => ‖f q.2 * gagliardoQuotient σ p φ q‖ₑ with hv
  have hgf := measurable_gagliardoQuotient σ p hf
  have hgφ := measurable_gagliardoQuotient σ p hφ.measurable
  have hum : AEMeasurable u μ := ((hφ.measurable.comp measurable_fst).mul hgf).enorm.aemeasurable
  have hvm : AEMeasurable v μ := ((hf.comp measurable_snd).mul hgφ).enorm.aemeasurable
  have hsplit : ∀ q, ‖gagliardoQuotient σ p (fun x => φ x * f x) q‖ₑ ≤ u q + v q := by
    intro q
    have : gagliardoQuotient σ p (fun x => φ x * f x) q =
        φ q.1 * gagliardoQuotient σ p f q + f q.2 * gagliardoQuotient σ p φ q := by
      simp only [gagliardoQuotient]
      ring
    rw [this]
    exact enorm_add_le _ _
  have hmeas : Measurable fun x => φ x * f x := hφ.measurable.mul hf
  -- Minkowski
  have hMink : (∫⁻ q, ‖gagliardoQuotient σ p (fun x => φ x * f x) q‖ₑ ^ p ∂μ) ^ (1 / p) ≤
      (∫⁻ q, u q ^ p ∂μ) ^ (1 / p) + (∫⁻ q, v q ^ p ∂μ) ^ (1 / p) := by
    calc (∫⁻ q, ‖gagliardoQuotient σ p (fun x => φ x * f x) q‖ₑ ^ p ∂μ) ^ (1 / p)
        ≤ (∫⁻ q, (u + v) q ^ p ∂μ) ^ (1 / p) := by
          gcongr with q
          exact hsplit q
      _ ≤ _ := ENNReal.lintegral_Lp_add_le hum hvm hp.le
  -- the first term
  have hU : ∫⁻ q, u q ^ p ∂μ ≤ ENNReal.ofReal M ^ p *
      ∫⁻ q, ‖gagliardoQuotient σ p f q‖ₑ ^ p ∂μ := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)]
    refine lintegral_mono fun q => ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    gcongr
    simp only [hu, enorm_mul]
    gcongr
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hφM _)
  -- the second term
  have hV : ∫⁻ q, v q ^ p ∂μ ≤ ENNReal.ofReal ((c₁ + c₂ * 2 ^ p) * (M + L) ^ p) *
      ∫⁻ y, ‖f y‖ₑ ^ p := by
    have hvm' : Measurable fun q : Vec d × Vec d => v q ^ p :=
      (((hf.comp measurable_snd).mul hgφ).enorm).pow_const _
    rw [hμ, lintegral_prod _ hvm'.aemeasurable, lintegral_lintegral_swap hvm'.aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun y => ?_
    have hinn : ∫⁻ x, ‖gagliardoQuotient σ p φ (x, y)‖ₑ ^ p ≤
        ENNReal.ofReal ((c₁ + c₂ * 2 ^ p) * (M + L) ^ p) := by
      have hc : ∀ x, ‖gagliardoQuotient σ p φ (x, y)‖ₑ ^ p = ENNReal.ofReal
          (|φ y - φ x| ^ p / euclideanNorm (y - x) ^ ((d : ℝ) + σ * p)) := by
        intro x
        rw [gagliardoQuotient, ofReal_div_rpow_eq_enorm_rpow hp0 _ (zero_le_euclideanNorm _)]
        simp only
        rw [euclideanNorm_sub_comm x y, ← neg_sub (φ y) (φ x), neg_div, enorm_neg]
      simp_rw [hc]
      rw [lintegral_gagliardo_inner_eq hp0 he φ y]
      have hB : ∀ z, ‖φ (y + z) - φ y‖ₑ ^ p ≤
          ENNReal.ofReal (euclideanNorm z ^ p) * ENNReal.ofReal (L ^ p) := by
        intro z
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_euclideanNorm z) _),
          Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
          ← Real.mul_rpow (zero_le_euclideanNorm z) hL]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le)
        have := hφL (y + z) y
        rw [add_sub_cancel_left] at this
        linarith
      have hA' : ∀ z, ‖φ (y + z) - φ y‖ₑ ^ p ≤ ENNReal.ofReal ((2 * M) ^ p) := by
        intro z
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le)
        have h1 := hφM (y + z)
        have h2 := hφM y
        calc |φ (y + z) - φ y| ≤ |φ (y + z)| + |φ y| := abs_sub _ _
          _ ≤ 2 * M := by linarith
      refine (hK _ _ _ hB hA').trans ?_
      rw [← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_mul hc₂,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hLp : L ^ p ≤ (M + L) ^ p := Real.rpow_le_rpow hL (by linarith) hp0.le
      have hMp : (2 * M) ^ p = 2 ^ p * M ^ p := Real.mul_rpow (by norm_num) hM
      have hMp' : M ^ p ≤ (M + L) ^ p := Real.rpow_le_rpow hM (by linarith) hp0.le
      have h2p : (0 : ℝ) ≤ 2 ^ p := by positivity
      rw [hMp]
      nlinarith [mul_le_mul_of_nonneg_left hLp hc₁, mul_le_mul_of_nonneg_left hMp'
        (mul_nonneg hc₂ h2p)]
    calc ∫⁻ x, v (x, y) ^ p = ‖f y‖ₑ ^ p * ∫⁻ x, ‖gagliardoQuotient σ p φ (x, y)‖ₑ ^ p := by
          rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le enorm_ne_top)]
          refine lintegral_congr fun x => ?_
          simp only [hv, enorm_mul]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      _ ≤ ‖f y‖ₑ ^ p * ENNReal.ofReal ((c₁ + c₂ * 2 ^ p) * (M + L) ^ p) := by gcongr
      _ = _ := mul_comm _ _
  -- assembling
  have hpT : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp0' : ENNReal.ofReal p ≠ 0 := by simp [hp0]
  have hfL : eLpNorm f (ENNReal.ofReal p) volume = (∫⁻ y, ‖f y‖ₑ ^ p) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0' hpT hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le]
  rw [fractionalSeminorm_eq_lintegral_prod hp0 hmeas.aemeasurable,
    fractionalSeminorm_eq_lintegral_prod hp0 hf.aemeasurable,
    hfL]
  have hp1 : 0 ≤ 1 / p := by positivity
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp1, ENNReal.mul_rpow_of_nonneg _ _ hp1]
  calc ENNReal.ofReal (1 - σ) ^ (1 / p) *
        (∫⁻ q, ‖gagliardoQuotient σ p (fun x => φ x * f x) q‖ₑ ^ p ∂μ) ^ (1 / p)
      ≤ ENNReal.ofReal (1 - σ) ^ (1 / p) *
        ((∫⁻ q, u q ^ p ∂μ) ^ (1 / p) + (∫⁻ q, v q ^ p ∂μ) ^ (1 / p)) := by gcongr
    _ ≤ ENNReal.ofReal (1 - σ) ^ (1 / p) *
        ((ENNReal.ofReal M ^ p * ∫⁻ q, ‖gagliardoQuotient σ p f q‖ₑ ^ p ∂μ) ^ (1 / p) +
          (ENNReal.ofReal ((c₁ + c₂ * 2 ^ p) * (M + L) ^ p) * ∫⁻ y, ‖f y‖ₑ ^ p) ^ (1 / p)) := by
        gcongr
    _ = ENNReal.ofReal M * (ENNReal.ofReal (1 - σ) ^ (1 / p) *
          (∫⁻ q, ‖gagliardoQuotient σ p f q‖ₑ ^ p ∂μ) ^ (1 / p)) +
        ENNReal.ofReal (A ^ (1 / p) * (M + L)) * (∫⁻ y, ‖f y‖ₑ ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp1, ENNReal.mul_rpow_of_nonneg _ _ hp1,
          ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one, mul_add]
        congr 1
        · ring
        · rw [← mul_assoc, ENNReal.ofReal_rpow_of_nonneg h1σ hp1,
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hp1, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [hAdef, Real.mul_rpow h1σ (by positivity), Real.mul_rpow (by positivity)
            (by positivity), ← Real.rpow_mul (by linarith), mul_one_div_cancel hp0.ne',
            Real.rpow_one, mul_assoc]

/-- `‖Df‖_{L^p} ≤ Σ_i ‖∂_i f‖_{L^p}`. -/
theorem eLpNorm_norm_fderiv_le_sum {p : ℝ} (hp : 1 ≤ p) {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) :
    eLpNorm (fun x => ‖fderiv ℝ f x‖) (ENNReal.ofReal p) volume ≤
      ∑ i, eLpNorm (coordinateDerivative i f) (ENNReal.ofReal p) volume := by
  have hc : ∀ i, Continuous (coordinateDerivative i f) := fun i =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  calc eLpNorm (fun x => ‖fderiv ℝ f x‖) (ENNReal.ofReal p) volume
      ≤ eLpNorm (∑ i, fun x => ‖coordinateDerivative i f x‖) (ENNReal.ofReal p) volume := by
        refine eLpNorm_mono (hf.continuous_fderiv one_ne_zero).norm.aestronglyMeasurable
          fun x => ?_
        rw [Finset.sum_apply, norm_norm, Real.norm_of_nonneg
          (Finset.sum_nonneg fun i _ => norm_nonneg _)]
        refine (norm_clm_le_sum_coord _).trans (le_of_eq ?_)
        simp [coordinateDerivative, Real.norm_eq_abs]
    _ ≤ ∑ i, eLpNorm (fun x => ‖coordinateDerivative i f x‖) (ENNReal.ofReal p) volume :=
        eLpNorm_sum_le (by simpa using hp)
    _ = _ := Finset.sum_congr rfl fun i _ =>
        eLpNorm_norm _ (hc i).aestronglyMeasurable

/-- The seminorm (B.2) is homogeneous. -/
theorem fractionalSeminorm_const_mul {σ p : ℝ} (hp0 : 0 < p) (c : ℝ) (v : Vec d → ℝ) :
    fractionalSeminorm σ p (fun x => c * v x) = ENNReal.ofReal |c| * fractionalSeminorm σ p v := by
  unfold fractionalSeminorm
  have h : ∀ x y, ENNReal.ofReal (|c * v x - c * v y| ^ p /
      euclideanNorm (x - y) ^ ((d : ℝ) + σ * p)) = ENNReal.ofReal (|c| ^ p) *
        ENNReal.ofReal (|v x - v y| ^ p / euclideanNorm (x - y) ^ ((d : ℝ) + σ * p)) := by
    intro x y
    rw [← mul_sub, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), mul_div_assoc,
      ENNReal.ofReal_mul (by positivity)]
  simp_rw [h, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- The norm (B.3) of a test is homogeneous. -/
theorem fractionalSobolevNorm_const_mul {m : ℕ} {σ p : ℝ} (hp0 : 0 < p) {g : Vec d → ℝ}
    (hg : ContDiff ℝ ∞ g) (c : ℝ) :
    fractionalSobolevNorm m σ p (fun x => c * g x) =
      ENNReal.ofReal |c| * fractionalSobolevNorm m σ p g := by
  unfold fractionalSobolevNorm fractionalSobolevSeminorm
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [foldr_coordinateDerivative_const_mul hg c, ← Real.enorm_eq_ofReal_abs,
      ← eLpNorm_const_smul]
    rfl
  · refine Finset.sum_congr rfl fun w _ => ?_
    simp only [foldr_coordinateDerivative_const_mul hg c]
    exact fractionalSeminorm_const_mul hp0 c _

/-- **The test norms**: `‖g‖_{W^{k'+σ,p}} ≤ C ‖g‖_{W^{k'+1,p}}` for `g ∈ C^∞` (norms (B.3) and
(B.1)), by lemma L on the top derivatives. -/
theorem exists_fractionalSobolevNorm_le_integer (k' : ℕ) {σ p : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Vec d → ℝ, ContDiff ℝ ∞ g →
      fractionalSobolevNorm k' σ p g ≤ ENNReal.ofReal C * integerSobolevNormLp (k' + 1) p g := by
  obtain ⟨CL, hCL, hL⟩ := exists_fractionalSeminorm_le_fderiv (d := d) hσ0 hσ1 hp
  set N₁ : ℕ := ∑ j ∈ Finset.range (k' + 1), Fintype.card (Fin j → Fin d) with hN₁
  set N₂ : ℕ := Fintype.card (Fin k' → Fin d) with hN₂
  refine ⟨N₁ + N₂ * (CL * (1 + d)), by positivity, fun g hg => ?_⟩
  set I := integerSobolevNormLp (k' + 1) p g with hI
  have hw : ∀ w : List (Fin d), w.length ≤ k' + 1 →
      eLpNorm (w.foldr coordinateDerivative g) (ENNReal.ofReal p) volume ≤ I :=
    fun w hw => eLpNorm_foldr_le_integerSobolevNormLp hg w hw
  have hsemi : ∀ w : Fin k' → Fin d,
      fractionalSeminorm σ p ((List.ofFn w).foldr coordinateDerivative g) ≤
        ENNReal.ofReal (CL * (1 + d)) * I := by
    intro w
    have hgw : ContDiff ℝ ∞ ((List.ofFn w).foldr coordinateDerivative g) :=
      foldr_coordinateDerivative_contDiff hg _
    refine (hL _ (hgw.of_le (by simp))).trans ?_
    have h1 := hw (List.ofFn w) (by simp)
    have h2 : eLpNorm (fun x => ‖fderiv ℝ ((List.ofFn w).foldr coordinateDerivative g) x‖)
        (ENNReal.ofReal p) volume ≤ d * I := by
      refine (eLpNorm_norm_fderiv_le_sum hp.le (hgw.of_le (by simp))).trans ?_
      calc ∑ i, eLpNorm (coordinateDerivative i ((List.ofFn w).foldr coordinateDerivative g))
            (ENNReal.ofReal p) volume ≤ ∑ _i : Fin d, I := by
            gcongr with i
            exact hw (i :: List.ofFn w) (by simp)
        _ = d * I := by simp
    calc ENNReal.ofReal CL * (eLpNorm ((List.ofFn w).foldr coordinateDerivative g)
          (ENNReal.ofReal p) volume + eLpNorm (fun x => ‖fderiv ℝ
            ((List.ofFn w).foldr coordinateDerivative g) x‖) (ENNReal.ofReal p) volume)
        ≤ ENNReal.ofReal CL * (I + d * I) := by gcongr
      _ = ENNReal.ofReal (CL * (1 + d)) * I := by
          rw [ENNReal.ofReal_mul hCL, ENNReal.ofReal_add zero_le_one (Nat.cast_nonneg _),
            ENNReal.ofReal_one, ENNReal.ofReal_natCast]
          ring
  unfold fractionalSobolevNorm fractionalSobolevSeminorm
  calc (∑ j ∈ Finset.range (k' + 1), ∑ w : Fin j → Fin d,
        eLpNorm ((List.ofFn w).foldr coordinateDerivative g) (ENNReal.ofReal p) volume) +
        ∑ w : Fin k' → Fin d, fractionalSeminorm σ p
          ((fun l => l.foldr coordinateDerivative g) (List.ofFn w))
      ≤ (∑ j ∈ Finset.range (k' + 1), ∑ _w : Fin j → Fin d, I) +
          ∑ _w : Fin k' → Fin d, ENNReal.ofReal (CL * (1 + d)) * I := by
        gcongr with j hj w w
        · exact hw _ (by simp at hj ⊢; omega)
        · exact hsemi w
    _ = ENNReal.ofReal (N₁ + N₂ * (CL * (1 + d))) * I := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← Finset.sum_mul, ← mul_assoc, ← add_mul,
          ENNReal.ofReal_add (Nat.cast_nonneg _) (by positivity),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
          hN₁, hN₂]
        push_cast
        rfl

/-- **F(a), the comparison of the negative norms**: for `σ ∈ (0, 1)`,
`‖∂_ω u‖_{W^{-(k'+1),q}} ≤ C ‖∂_ω u‖_{W^{-(k'+σ),q}}` (norms (B.4) against (B.1) and (B.3)): a test
of norm (B.1) `≤ 1` at order `k' + 1` has norm (B.3) `≤ C` at order `k' + σ`. -/
theorem exists_negativeIntegerSobolevNormDistrib_le_fractional (k' : ℕ) {σ q : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (l : List (Fin d)) (u : Vec d → ℝ),
      negativeIntegerSobolevNormDistrib (k' + 1) q {l} (fun _ => u) ≤
        ENNReal.ofReal C * negativeFractionalSobolevNormDeriv k' σ q l u := by
  have hq' : 1 < q / (q - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨C₀, hC₀, h₀⟩ := exists_fractionalSobolevNorm_le_integer (d := d) k' hσ0 hσ1 hq'
  refine ⟨C₀ + 1, by positivity, fun l u => ?_⟩
  set C := C₀ + 1 with hC
  have hCpos : 0 < C := by positivity
  unfold negativeIntegerSobolevNormDistrib
  refine iSup_le fun g => ?_
  obtain ⟨g, hg, hgc, hgn⟩ := g
  have hpair : |distribPairing {l} (fun _ => u) g| =
      |∫ x, u x * l.foldr coordinateDerivative g x| := by
    simp [distribPairing, abs_mul]
  set g' : Vec d → ℝ := fun x => C⁻¹ * g x with hg'
  have hg's : ContDiff ℝ ∞ g' := contDiff_const.mul hg
  have hg'c : HasCompactSupport g' := hgc.mul_left
  have hg'n : fractionalSobolevNorm k' σ (q / (q - 1)) g' ≤ 1 := by
    rw [hg', fractionalSobolevNorm_const_mul (by linarith) hg, abs_of_pos (inv_pos.mpr hCpos)]
    calc ENNReal.ofReal C⁻¹ * fractionalSobolevNorm k' σ (q / (q - 1)) g
        ≤ ENNReal.ofReal C⁻¹ * (ENNReal.ofReal C₀ * 1) := by
          gcongr
          exact (h₀ g hg).trans (by gcongr)
      _ ≤ ENNReal.ofReal C⁻¹ * ENNReal.ofReal C := by
          rw [mul_one]
          gcongr
          linarith
      _ = 1 := by
          rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hCpos.ne', ENNReal.ofReal_one]
  have hle := le_iSup (fun g : {g : Vec d → ℝ // ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      fractionalSobolevNorm k' σ (q / (q - 1)) g ≤ 1} =>
    ENNReal.ofReal |∫ x, u x * l.foldr coordinateDerivative g.1 x|) ⟨g', hg's, hg'c, hg'n⟩
  have hint : ∫ x, u x * l.foldr coordinateDerivative g' x =
      C⁻¹ * ∫ x, u x * l.foldr coordinateDerivative g x := by
    rw [hg', foldr_coordinateDerivative_const_mul hg, ← integral_const_mul]
    congr 1
    funext x
    ring
  simp only at hle ⊢
  rw [hpair]
  calc ENNReal.ofReal |∫ x, u x * l.foldr coordinateDerivative g x|
      = ENNReal.ofReal C * ENNReal.ofReal |∫ x, u x * l.foldr coordinateDerivative g' x| := by
        rw [hint, abs_mul, abs_of_pos (inv_pos.mpr hCpos), ← ENNReal.ofReal_mul hCpos.le,
          ← mul_assoc, mul_inv_cancel₀ hCpos.ne', one_mul]
    _ ≤ _ := by
        gcongr
        exact hle

end QSH
