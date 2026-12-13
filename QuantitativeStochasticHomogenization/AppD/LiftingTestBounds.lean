import QuantitativeStochasticHomogenization.AppD.LiftingDualKernel

/-!
# Appendix D, the observation of Proposition D.5, `α ∉ ℕ`: uniform bounds for the tests

Part of the filled gap d5l, conjunct F (`α = m + β`, `β ∈ (0, 1)`) of `liftingObservation_statement`
(AKM.txt 30018-30020; FILL ROUTE check lc-chk2 d5l: SOUND), step 6 of the route (second half).
`T` is the dual operator `gagliardoDual β q`, `p = q/(q-1)` and `σ = 1 - β`.

* `‖K ∗ TH‖_{L^p} ≤ c C ‖H‖_{L^p(ℝ^d × ℝ^d)}` when `‖K(· + y) - K‖_{L¹} ≤ C min(1, |y|^θ)`,
  `β < θ` (`exists_lintegral_kconv_gagliardoDual_le`): Hölder in `y` against the weight
  `min(1, |y|^θ) |y|^{-d/q-β} ∈ L^q`.
* `[K ∗ TH]_{σ,p} ≤ c C ‖H‖_{L^p}` when `‖δ_z δ_y K‖_{L¹} ≤ C |y|^{1-ε} |z|^ε`
  (`exists_fractionalSeminorm_kconv_gagliardoDual_le`): the Schur test of `LiftingSchurTest`
  with `κ₁ = σ - ε`, `κ₂ = β - ε`.
* The low terms: `|∫ (∂_A Φ(1/2) ∗ u) (∂_B Φ(1/2) ∗ TH)| ≤ c ‖u‖_{L^q} ‖H‖_{L^p}`
  (`exists_abs_integral_low_le`).
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The profile `A(y) = ‖H(·, · + y)‖_{L^p}` of a function on `ℝ^d × ℝ^d`. -/
def shearProfile (p : ℝ) (H : Vec d × Vec d → ℝ) (y : Vec d) : ℝ≥0∞ :=
  (∫⁻ a, ‖H (a, a + y)‖ₑ ^ p) ^ (1 / p)

theorem measurable_shearProfile (p : ℝ) {H : Vec d × Vec d → ℝ} (hH : Measurable H) :
    Measurable (shearProfile p H) :=
  (Measurable.lintegral_prod_right' (f := fun r : Vec d × Vec d => ‖H (r.2, r.2 + r.1)‖ₑ ^ p)
    ((hH.comp (measurable_snd.prodMk (measurable_snd.add measurable_fst))).enorm.pow_const
      p)).pow_const _

theorem lintegral_shearProfile_rpow {p : ℝ} (hp : 0 < p) {H : Vec d × Vec d → ℝ}
    (hH : Measurable H) :
    ∫⁻ y, shearProfile p H y ^ p = ∫⁻ r, ‖H r‖ₑ ^ p ∂(volume.prod volume) := by
  rw [lintegral_prod_shear (hH.enorm.pow_const p)]
  refine lintegral_congr fun y => ?_
  rw [shearProfile, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- The sections of `gagliardoWeight`: `‖κ(·, · + y)‖_{L^p} ≤ |y|^{-d/q-β} A(y)`. -/
theorem lintegral_gagliardoWeight_shear_le {p q β : ℝ} (hp : 0 < p) (hq : 0 < q) (hβ : 0 < β)
    (H : Vec d × Vec d → ℝ) (y : Vec d) :
    (∫⁻ a, ‖gagliardoWeight β q H (a, a + y)‖ₑ ^ p) ^ (1 / p) ≤
      ENNReal.ofReal (euclideanNorm y ^ (-(((d : ℝ) + β * q) / q))) * shearProfile p H y := by
  set e := ((d : ℝ) + β * q) / q with he
  have he0 : 0 < e := by positivity
  have hpt : ∀ a, ‖gagliardoWeight β q H (a, a + y)‖ₑ ≤
      ENNReal.ofReal (euclideanNorm y ^ (-e)) * ‖H (a, a + y)‖ₑ := fun a => by
    rw [gagliardoWeight, euclideanNorm_sub_comm, add_sub_cancel_left]
    rcases (zero_le_euclideanNorm y).eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow he0.ne', div_zero, enorm_zero]; exact zero_le
    · rw [div_eq_mul_inv, mul_comm, ← Real.rpow_neg h0.le, enorm_mul,
        Real.enorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg h0.le _)]
  calc (∫⁻ a, ‖gagliardoWeight β q H (a, a + y)‖ₑ ^ p) ^ (1 / p)
      ≤ (∫⁻ a, (ENNReal.ofReal (euclideanNorm y ^ (-e)) * ‖H (a, a + y)‖ₑ) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun a => ENNReal.rpow_le_rpow (hpt a) hp.le)
          (by positivity)
    _ = _ := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le]
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp.ne', ENNReal.rpow_one, shearProfile]

/-- **Hölder against the weight** `min(1, |y|^θ) |y|^{-d/q-β}`, which is in `L^q` for `β < θ`. -/
theorem exists_lintegral_weight_mul_shearProfile_le (hd : 0 < d) {p q β θ : ℝ}
    (hpq : p.HolderConjugate q) (hβ : 0 < β) (hθ : β < θ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (H : Vec d × Vec d → ℝ), Measurable H → ∀ C : ℝ, 0 ≤ C →
      ∫⁻ y, ENNReal.ofReal (C * min 1 (euclideanNorm y ^ θ)) *
          (ENNReal.ofReal (euclideanNorm y ^ (-(((d : ℝ) + β * q) / q))) * shearProfile p H y) ≤
        ENNReal.ofReal (c * C) * (∫⁻ r, ‖H r‖ₑ ^ p ∂(volume.prod volume)) ^ (1 / p) := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  set e := ((d : ℝ) + β * q) / q with he
  have heq : e * q = d + β * q := by rw [he]; field_simp
  obtain ⟨c₁, hc₁, H₁⟩ := exists_lintegral_rpow_le_le (d := d) hd
    (mul_pos (sub_pos.2 hθ) hq)
  obtain ⟨c₂, hc₂, H₂⟩ := exists_lintegral_rpow_ge_le (d := d) hd (mul_pos hβ hq)
  refine ⟨(c₁ + c₂) ^ (1 / q), by positivity, fun H hH C hC => ?_⟩
  set w : Vec d → ℝ := fun y => if euclideanNorm y ≤ 1 then euclideanNorm y ^ (θ - e)
    else euclideanNorm y ^ (-e) with hw
  have hw0 : ∀ y, 0 ≤ w y := fun y => by
    simp only [hw]; split_ifs <;> exact Real.rpow_nonneg (zero_le_euclideanNorm y) _
  have hwm : Measurable w := Measurable.ite (measurableSet_le euclideanNorm_continuous.measurable
    measurable_const) (euclideanNorm_continuous.measurable.pow_const _)
    (euclideanNorm_continuous.measurable.pow_const _)
  -- the pointwise bound by the weight
  have hpt : ∀ y, ENNReal.ofReal (C * min 1 (euclideanNorm y ^ θ)) *
      ENNReal.ofReal (euclideanNorm y ^ (-e)) ≤ ENNReal.ofReal (C * w y) := fun y => by
    have hr := zero_le_euclideanNorm y
    rw [← ENNReal.ofReal_mul (mul_nonneg hC (le_min zero_le_one (Real.rpow_nonneg hr _))),
      mul_assoc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC)
    simp only [hw]
    split_ifs with h1
    · rcases hr.eq_or_lt with h0 | h0
      · rw [← h0, Real.zero_rpow (neg_ne_zero.2 (by positivity : (0:ℝ) < e).ne'), mul_zero]
        exact Real.rpow_nonneg le_rfl _
      · rw [sub_eq_add_neg, Real.rpow_add h0]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hr _)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hr _)).trans
        (le_of_eq (one_mul _))
  -- the `L^q` norm of the weight
  have hint : ∫⁻ y, ENNReal.ofReal (w y ^ q) ≤ ENNReal.ofReal (c₁ + c₂) := by
    have hA : MeasurableSet {y : Vec d | euclideanNorm y ≤ 1} :=
      measurableSet_le euclideanNorm_continuous.measurable measurable_const
    rw [← lintegral_add_compl _ hA, ENNReal.ofReal_add hc₁.le hc₂.le]
    refine add_le_add ?_ ?_
    · refine le_trans (le_of_eq (setLIntegral_congr_fun hA fun y hy => ?_))
        ((H₁ 1 one_pos).trans (by rw [Real.one_rpow, mul_one]))
      change euclideanNorm y ≤ 1 at hy
      simp only [hw, hy, ↓reduceIte]
      rw [← Real.rpow_mul (zero_le_euclideanNorm y)]
      congr 2
      linarith
    · refine le_trans (lintegral_mono_set fun y hy => ?_)
        (le_trans (le_of_eq (setLIntegral_congr_fun (measurableSet_le measurable_const
          euclideanNorm_continuous.measurable) fun y hy => ?_))
          ((H₂ 1 one_pos).trans (by rw [Real.one_rpow, mul_one])))
      · change ¬ euclideanNorm y ≤ 1 at hy
        change 1 ≤ euclideanNorm y
        linarith
      · change 1 ≤ euclideanNorm y at hy
        by_cases h1 : euclideanNorm y ≤ 1
        · have : euclideanNorm y = 1 := le_antisymm h1 hy
          simp only [hw, this, le_refl, ↓reduceIte, Real.one_rpow]
        · simp only [hw, h1, ↓reduceIte]
          rw [← Real.rpow_mul (zero_le_euclideanNorm y)]
          congr 2
          linarith
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (C * w y) * shearProfile p H y :=
        lintegral_mono fun y => by rw [← mul_assoc]; exact mul_le_mul' (hpt y) le_rfl
    _ ≤ (∫⁻ y, ENNReal.ofReal (C * w y) ^ q) ^ (1 / q) *
          (∫⁻ y, shearProfile p H y ^ p) ^ (1 / p) :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq.symm
          (ENNReal.measurable_ofReal.comp (measurable_const.mul hwm)).aemeasurable
          (measurable_shearProfile p hH).aemeasurable
    _ ≤ _ := by
        rw [lintegral_shearProfile_rpow hp hH]
        refine mul_le_mul' ?_ le_rfl
        have h1 : ∫⁻ y, ENNReal.ofReal (C * w y) ^ q =
            ENNReal.ofReal (C ^ q) * ∫⁻ y, ENNReal.ofReal (w y ^ q) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun y => ?_
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC (hw0 y)) hq.le,
            Real.mul_rpow hC (hw0 y), ENNReal.ofReal_mul (Real.rpow_nonneg hC _)]
        rw [h1]
        refine (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl hint) (by positivity)).trans
          (le_of_eq ?_)
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hC _),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          Real.mul_rpow (Real.rpow_nonneg hC _) (by positivity), one_div,
          Real.rpow_rpow_inv hC hq.ne', mul_comm]

/-- **The `L^p` part of the test norm**: `‖K ∗ TH‖_{L^p} ≤ c C ‖H‖_{L^p(ℝ^d × ℝ^d)}` when
`‖K(· + y) - K‖_{L¹} ≤ C min(1, |y|^θ)` with `β < θ`. -/
theorem exists_lintegral_kconv_gagliardoDual_le (hd : 0 < d) {p q β θ : ℝ}
    (hpq : p.HolderConjugate q) (hβ : 0 < β) (hθ : β < θ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (K : Vec d → ℝ) (C : ℝ), 0 ≤ C → Integrable K → Measurable K →
      (∀ y, ∫⁻ t, ‖K (t + y) - K t‖ₑ ≤ ENNReal.ofReal (C * min 1 (euclideanNorm y ^ θ))) →
      ∀ H : Vec d × Vec d → ℝ, ContDiff ℝ ∞ H → HasCompactSupport H →
        tsupport H ⊆ offDiagonal d →
        (∫⁻ x, ‖kconv K (gagliardoDual β q H) x‖ₑ ^ p) ^ (1 / p) ≤
          ENNReal.ofReal (c * C) * (∫⁻ r, ‖H r‖ₑ ^ p ∂(volume.prod volume)) ^ (1 / p) := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  obtain ⟨c, hc, hw⟩ := exists_lintegral_weight_mul_shearProfile_le hd hpq hβ hθ
  refine ⟨c, hc, fun K C hC hK hKm hKd H hH hHc hsupp => ?_⟩
  set κ := gagliardoWeight β q H with hκdef
  have hκ : Continuous κ := (contDiff_gagliardoWeight β q hH hsupp).continuous
  have hκc := hasCompactSupport_gagliardoWeight β q hHc
  have hE : Measurable (Function.uncurry fun t y : Vec d => ‖K t - K (t - y)‖ₑ) :=
    ((hKm.comp measurable_fst).sub (hKm.comp (measurable_fst.sub measurable_snd))).enorm
  have hk : Measurable (Function.uncurry fun a y : Vec d => ‖κ (a, a + y)‖ₑ) :=
    (hκ.measurable.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))).enorm
  rw [gagliardoDual_eq_dualOp]
  calc (∫⁻ x, ‖kconv K (dualOp κ) x‖ₑ ^ p) ^ (1 / p)
      ≤ (∫⁻ x, (∫⁻ y, ∫⁻ a, ‖K (x - a) - K (x - a - y)‖ₑ * ‖κ (a, a + y)‖ₑ) ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow
          (enorm_kconv_dualOp_le hK hKm hκ hκc x) hp.le) (by positivity)
    _ ≤ ∫⁻ y, (∫⁻ t, ‖K t - K (t - y)‖ₑ) * (∫⁻ a, ‖κ (a, a + y)‖ₑ ^ p) ^ (1 / p) :=
        lintegral_conv_family_le hpq.lt hE hk
    _ ≤ ∫⁻ y, ENNReal.ofReal (C * min 1 (euclideanNorm y ^ θ)) *
          (ENNReal.ofReal (euclideanNorm y ^ (-(((d : ℝ) + β * q) / q))) * shearProfile p H y) :=
        lintegral_mono fun y => mul_le_mul' (by
          rw [← lintegral_add_right_eq_self _ y]
          simpa only [add_sub_cancel_right] using hKd y)
          (lintegral_gagliardoWeight_shear_le hp hq hβ H y)
    _ ≤ _ := hw H hH.continuous.measurable C hC

/-- The two homogeneous regions: `r^a (C t^b r^c) t^e = C r^{a+c} t^{b+e}`. -/
private theorem rpow_region_eq {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (C a b c e : ℝ) :
    r ^ a * (C * (t ^ b * r ^ c)) * t ^ e = C * (r ^ (a + c) * t ^ (b + e)) := by
  rw [Real.rpow_add hr, Real.rpow_add ht]; ring

/-- **The seminorm part of the test norm**: `[K ∗ TH]_{1-β,p} ≤ c C ‖H‖_{L^p(ℝ^d × ℝ^d)}` when
`‖δ_z δ_y K‖_{L¹} ≤ C |y|^{1-ε} |z|^ε`, `0 < ε < min(β, 1 - β)`. -/
theorem exists_fractionalSeminorm_kconv_gagliardoDual_le (hd : 0 < d) {p q β ε : ℝ}
    (hpq : p.HolderConjugate q) (hβ : 0 < β) (hε : 0 < ε) (hεβ : ε < β) (hεσ : ε < 1 - β) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (K : Vec d → ℝ) (C : ℝ), 0 ≤ C → Integrable K → Measurable K →
      (∀ y z, ∫⁻ t, ‖K (t + z + y) - K (t + z) - (K (t + y) - K t)‖ₑ ≤
        ENNReal.ofReal (C * euclideanNorm y ^ (1 - ε) * euclideanNorm z ^ ε)) →
      ∀ H : Vec d × Vec d → ℝ, ContDiff ℝ ∞ H → HasCompactSupport H →
        tsupport H ⊆ offDiagonal d →
        fractionalSeminorm (1 - β) p (kconv K (gagliardoDual β q H)) ≤
          ENNReal.ofReal (c * C) * (∫⁻ r, ‖H r‖ₑ ^ p ∂(volume.prod volume)) ^ (1 / p) := by
  have hp := hpq.pos
  have hq := hpq.symm.pos
  obtain ⟨Cs, hCs, hS⟩ := exists_lintegral_schurKernel_le hd hpq (sub_pos.2 hεσ)
    (sub_pos.2 hεβ)
  refine ⟨(β * Cs) ^ (1 / p), by positivity, fun K C hC hK hKm hKd H hH hHc hsupp => ?_⟩
  set κ := gagliardoWeight β q H with hκdef
  have hκ : Continuous κ := (contDiff_gagliardoWeight β q hH hsupp).continuous
  have hκc := hasCompactSupport_gagliardoWeight β q hHc
  set f := kconv K (gagliardoDual β q H) with hfdef
  have hf : Continuous f := (contDiff_kconv hK.locallyIntegrable
    (contDiff_gagliardoDual β q hH hHc hsupp) (hasCompactSupport_gagliardoDual β q hHc)).continuous
  set e := ((d : ℝ) + β * q) / q with he
  have he' : e = d / q + β := by rw [he, add_div, mul_div_assoc, div_self hq.ne', mul_one]
  set S := shearProfile p H with hSdef
  have hSm : Measurable S := measurable_shearProfile p hH.continuous.measurable
  set B : Vec d → Vec d → ℝ := fun y z => C * (if euclideanNorm y < euclideanNorm z then
    euclideanNorm y ^ (1 - ε) * euclideanNorm z ^ ε
    else euclideanNorm y ^ ε * euclideanNorm z ^ (1 - ε)) with hB
  -- the double differences
  have hD : ∀ y z, ∫⁻ t, ‖K (t + z) - K (t - y + z) - (K t - K (t - y))‖ₑ ≤
      ENNReal.ofReal (B y z) := fun y z => by
    rw [← lintegral_add_right_eq_self _ y]
    simp only [add_sub_cancel_right]
    simp only [hB]
    split_ifs
    · refine le_trans (le_of_eq (lintegral_congr fun t => ?_)) ((hKd y z).trans_eq (by ring_nf))
      rw [add_right_comm]
    · refine le_trans (le_of_eq (lintegral_congr fun t => ?_)) ((hKd z y).trans_eq (by ring_nf))
      congr 1; ring
  -- the bound for each `z`
  have hz : ∀ z, ∫⁻ x, ‖f (x + z) - f x‖ₑ ^ p ≤
      (∫⁻ y, ENNReal.ofReal (B y z) *
        (ENNReal.ofReal (euclideanNorm y ^ (-e)) * S y)) ^ p := fun z => by
    have hE : Measurable (Function.uncurry fun t y : Vec d =>
        ‖K (t + z) - K (t - y + z) - (K t - K (t - y))‖ₑ) :=
      (((hKm.comp (measurable_fst.add_const z)).sub (hKm.comp ((measurable_fst.sub
        measurable_snd).add_const z))).sub ((hKm.comp measurable_fst).sub
        (hKm.comp (measurable_fst.sub measurable_snd)))).enorm
    have hk : Measurable (Function.uncurry fun a y : Vec d => ‖κ (a, a + y)‖ₑ) :=
      (hκ.measurable.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))).enorm
    refine (ENNReal.rpow_inv_le_iff hp).1 ?_
    rw [← one_div]
    calc (∫⁻ x, ‖f (x + z) - f x‖ₑ ^ p) ^ (1 / p)
        ≤ (∫⁻ x, (∫⁻ y, ∫⁻ a, ‖K (x - a + z) - K (x - a - y + z) -
            (K (x - a) - K (x - a - y))‖ₑ * ‖κ (a, a + y)‖ₑ) ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow
            (enorm_kconv_dualOp_sub_le hK hKm hκ hκc x z) hp.le) (by positivity)
      _ ≤ _ := lintegral_conv_family_le hpq.lt hE hk
      _ ≤ _ := lintegral_mono fun y => mul_le_mul' (hD y z)
          (lintegral_gagliardoWeight_shear_le hp hq hβ H y)
  -- the kernel against the Schur kernel
  have hkey : ∀ z y, ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) / p + (1 - β)))) *
      (ENNReal.ofReal (B y z) * (ENNReal.ofReal (euclideanNorm y ^ (-e)) * S y)) ≤
      ENNReal.ofReal C * (schurKernel p q (1 - β - ε) (β - ε) z y * S y) := fun z y => by
    have hr := zero_le_euclideanNorm z
    have ht := zero_le_euclideanNorm y
    have hB0 : 0 ≤ B y z := mul_nonneg hC (by split_ifs <;> positivity)
    calc _ = ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) / p + (1 - β))) * B y z *
          euclideanNorm y ^ (-e)) * S y := by
          rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hr _) hB0),
            ENNReal.ofReal_mul (Real.rpow_nonneg hr _)]
          ring
      _ ≤ _ := by
          rw [← mul_assoc (ENNReal.ofReal C)]
          refine mul_le_mul' ?_ le_rfl
          simp only [schurKernel, hB]
          have h1ε : (1 - ε) ≠ 0 := by linarith
          split_ifs with h1 h2 h2
          · exact absurd h2 (not_le.2 h1)
          · rw [add_zero, ← ENNReal.ofReal_mul hC]
            refine ENNReal.ofReal_le_ofReal ?_
            rcases ht.eq_or_lt with h0 | h0
            · rw [← h0, Real.zero_rpow h1ε, zero_mul, mul_zero, mul_zero, zero_mul]
              positivity
            rw [rpow_region_eq (h0.trans h1) h0]
            refine le_of_eq (congrArg _ (congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_))) <;>
              linarith [neg_div p (d : ℝ), neg_div q (d : ℝ)]
          · rw [zero_add, ← ENNReal.ofReal_mul hC]
            refine ENNReal.ofReal_le_ofReal ?_
            rcases hr.eq_or_lt with h0 | h0
            · rw [← h0, Real.zero_rpow h1ε, mul_zero, mul_zero, mul_zero, zero_mul]
              positivity
            rw [rpow_region_eq h0 (h0.trans_le h2)]
            refine le_of_eq (congrArg _ (congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_))) <;>
              linarith [neg_div p (d : ℝ), neg_div q (d : ℝ)]
          · exact absurd (not_lt.1 h1) h2
  have hm : Measurable fun r : Vec d × Vec d =>
      ENNReal.ofReal (euclideanNorm r.2 ^ (-((d : ℝ) + (1 - β) * p))) *
        ‖f (r.1 + r.2) - f r.1‖ₑ ^ p :=
    (ENNReal.measurable_ofReal.comp ((euclideanNorm_continuous.measurable.comp
      measurable_snd).pow_const _)).mul (((hf.measurable.comp (measurable_fst.add
      measurable_snd)).sub (hf.measurable.comp measurable_fst)).enorm.pow_const p)
  have hdp : (d : ℝ) + (1 - β) * p ≠ 0 := by
    have : 0 < 1 - β := by linarith
    positivity
  have hX := lintegral_shearProfile_rpow hp hH.continuous.measurable
  unfold fractionalSeminorm
  calc (ENNReal.ofReal (1 - (1 - β)) * ∫⁻ x, ∫⁻ y,
        ENNReal.ofReal (|f x - f y| ^ p / euclideanNorm (x - y) ^ ((d : ℝ) + (1 - β) * p))) ^
          (1 / p)
      = (ENNReal.ofReal β * ∫⁻ z, ENNReal.ofReal (euclideanNorm z ^
          (-((d : ℝ) + (1 - β) * p))) * ∫⁻ x, ‖f (x + z) - f x‖ₑ ^ p) ^ (1 / p) := by
        rw [sub_sub_cancel]
        congr 2
        simp_rw [lintegral_gagliardo_inner_eq hp hdp f]
        rw [lintegral_lintegral_swap hm.aemeasurable]
        exact lintegral_congr fun z => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ (ENNReal.ofReal β * (ENNReal.ofReal C ^ p *
          ∫⁻ z, (∫⁻ y, schurKernel p q (1 - β - ε) (β - ε) z y * S y) ^ p)) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (mul_le_mul' le_rfl ?_) (by positivity)
        rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le
          ENNReal.ofReal_ne_top)]
        refine lintegral_mono fun z => ?_
        have hr := zero_le_euclideanNorm z
        calc _ ≤ ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) + (1 - β) * p))) *
              (∫⁻ y, ENNReal.ofReal (B y z) *
                (ENNReal.ofReal (euclideanNorm y ^ (-e)) * S y)) ^ p := mul_le_mul' le_rfl (hz z)
          _ = (∫⁻ y, ENNReal.ofReal (euclideanNorm z ^ (-((d : ℝ) / p + (1 - β)))) *
                (ENNReal.ofReal (B y z) *
                  (ENNReal.ofReal (euclideanNorm y ^ (-e)) * S y))) ^ p := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                ENNReal.mul_rpow_of_nonneg _ _ hp.le, ofReal_rpow_rpow hr _ hp.le]
              congr 3
              field_simp
          _ ≤ (∫⁻ y, ENNReal.ofReal C *
                (schurKernel p q (1 - β - ε) (β - ε) z y * S y)) ^ p :=
              ENNReal.rpow_le_rpow (lintegral_mono fun y => hkey z y) hp.le
          _ = _ := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                ENNReal.mul_rpow_of_nonneg _ _ hp.le]
    _ ≤ (ENNReal.ofReal β * (ENNReal.ofReal C ^ p *
          (ENNReal.ofReal Cs * ∫⁻ r, ‖H r‖ₑ ^ p ∂(volume.prod volume)))) ^ (1 / p) := by
        rw [← hX]
        exact ENNReal.rpow_le_rpow (mul_le_mul' le_rfl (mul_le_mul' le_rfl (hS S hSm)))
          (by positivity)
    _ = _ := by
        rw [show ENNReal.ofReal β * (ENNReal.ofReal C ^ p *
            (ENNReal.ofReal Cs * ∫⁻ r, ‖H r‖ₑ ^ p ∂(volume.prod volume))) =
            ENNReal.ofReal C ^ p * ENNReal.ofReal (β * Cs) *
              ∫⁻ r, ‖H r‖ₑ ^ p ∂(volume.prod volume) by
              rw [ENNReal.ofReal_mul hβ.le]; ring,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← ENNReal.ofReal_mul hC, mul_comm C]

/-- **The low terms**: `|∫ (∂_A Φ(1/2) ∗ u) (∂_B Φ(1/2) ∗ TH)| ≤ c ‖u‖_{L^q} ‖H‖_{L^p}`. -/
theorem exists_enorm_integral_low_le (hd : 0 < d) {p q β : ℝ} (hpq : p.HolderConjugate q)
    (hβ : 0 < β) (hβ1 : β < 1) (A B : List (Fin d)) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u : Vec d → ℝ, MemLp u (ENNReal.ofReal q) volume →
      ∀ H : Vec d × Vec d → ℝ, ContDiff ℝ ∞ H → HasCompactSupport H →
        tsupport H ⊆ offDiagonal d →
        ‖∫ x, kconv (heatKernelDeriv (1 / 2) A) u x *
            kconv (heatKernelDeriv (1 / 2) B) (gagliardoDual β q H) x‖ₑ ≤
          ENNReal.ofReal c * eLpNorm u (ENNReal.ofReal q) volume *
            (∫⁻ r, ‖H r‖ₑ ^ p ∂(volume.prod volume)) ^ (1 / p) := by
  have hp := hpq.pos
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  set θ := (β + 1) / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨c, hc, hT⟩ := exists_lintegral_kconv_gagliardoDual_le hd hpq hβ
    (show β < θ by linarith)
  obtain ⟨CA, hCA, hA⟩ := exists_lintegral_heatKernelDeriv_le A
  obtain ⟨CB, hCB, hB⟩ := exists_lintegral_heatKernelDeriv_translate_le B
  set D := CB * (1 / 2 : ℝ) ^ (-(B.length : ℝ) / 2) * (1 / 2 : ℝ) ^ (-(θ / 2)) with hD
  have hD0 : 0 ≤ D := by positivity
  have hKd : ∀ y : Vec d, ∫⁻ t, ‖heatKernelDeriv (1 / 2) B (t + y) -
      heatKernelDeriv (1 / 2) B t‖ₑ ≤ ENNReal.ofReal (D * min 1 (euclideanNorm y ^ θ)) :=
    fun y => by
    have h0 : 0 ≤ CB * (1 / 2 : ℝ) ^ (-(B.length : ℝ) / 2) := by positivity
    refine le_ofReal_mul_min_lift ((hB _ hs y).trans (ENNReal.ofReal_le_ofReal ?_))
      ((hB _ hs y).trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [hD]
      refine (mul_le_of_le_one_right h0 (min_le_left _ _)).trans
        (le_mul_of_one_le_right h0 (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs
          (by norm_num) (by linarith)))
    · calc _ ≤ CB * (1 / 2 : ℝ) ^ (-(B.length : ℝ) / 2) *
            (‖y‖ ^ θ * (1 / 2 : ℝ) ^ (-(θ / 2))) := mul_le_mul_of_nonneg_left
            (min_one_div_sqrt_le (norm_nonneg y) hs hθ0.le (by linarith)) h0
        _ ≤ CB * (1 / 2 : ℝ) ^ (-(B.length : ℝ) / 2) *
            (euclideanNorm y ^ θ * (1 / 2 : ℝ) ^ (-(θ / 2))) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg y)
              (norm_le_euclideanNorm_lift y) hθ0.le) (by positivity)) h0
        _ = _ := by rw [hD]; ring
  refine ⟨CA * (1 / 2 : ℝ) ^ (-(A.length : ℝ) / 2) * (c * D), by positivity,
    fun u hu H hH hHc hsupp => ?_⟩
  have hKA := memLp_kconv_of_memLp hpq.symm.lt (integrable_heatKernelDeriv hs A)
    (continuous_heatKernelDeriv _ A).measurable hu
  have hg : Continuous (kconv (heatKernelDeriv (1 / 2) B) (gagliardoDual β q H)) :=
    (contDiff_kconv (integrable_heatKernelDeriv hs B).locallyIntegrable
      (contDiff_gagliardoDual β q hH hHc hsupp)
      (hasCompactSupport_gagliardoDual β q hHc)).continuous
  refine (enorm_integral_mul_le_eLpNorm_mul hpq.symm hKA.1.aestronglyMeasurable
    hg.aestronglyMeasurable).trans ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  calc _ ≤ (ENNReal.ofReal (CA * (1 / 2 : ℝ) ^ (-(A.length : ℝ) / 2)) *
        eLpNorm u (ENNReal.ofReal q) volume) * (ENNReal.ofReal (c * D) *
          (∫⁻ r, ‖H r‖ₑ ^ p ∂(volume.prod volume)) ^ (1 / p)) :=
        mul_le_mul' (hKA.2.trans (mul_le_mul' (hA _ hs) le_rfl))
          (hT _ D hD0 (integrable_heatKernelDeriv hs B)
            (continuous_heatKernelDeriv _ B).measurable hKd H hH hHc hsupp)
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ CA * (1 / 2 : ℝ) ^
          (-(A.length : ℝ) / 2))]; ring

end QSH
