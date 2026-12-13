import QuantitativeStochasticHomogenization.AppD.LiftingGagliardoDuality
import QuantitativeStochasticHomogenization.AppD.MarcinkiewiczInterpolation

/-!
# Appendix D, the observation of Proposition D.5, `α ∉ ℕ`: kernel bounds

Part of the filled gap d5l, conjunct F (`α = m + β`, `β ∈ (0, 1)`) of `liftingObservation_statement`
(AKM.txt 30018-30020; FILL ROUTE check lc-chk2 d5l: SOUND), step 4 of the route:
* Minkowski's integral inequality in lower-integral form
  (`lintegral_rpow_lintegral_le`), by Hölder's inequality and truncation to sets of finite
  measure;
* `L¹` bounds for the differences of the heat kernel derivatives `∂_l Φ(s, ·)`:
  `‖δ_z ∂_l Φ(s)‖_{L¹} ≤ C s^{-|l|/2} min(1, |z|/√s)` and
  `‖δ_y δ_z ∂_l Φ(s)‖_{L¹} ≤ C s^{-|l|/2} min(1, |y|/√s) min(1, |z|/√s)`;
* the time integrals: `∫_0^1 s^{-1/2} min(1, a/√s) min(1, b/√s) ds ≤ C a^{1-ε} b^ε` and
  `∫_0^1 s^{-1/2} min(1, b/√s) ds ≤ C min(1, b^θ)` (`θ, ε ∈ (0, 1)`), the power form which
  replaces the logarithms.
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Minkowski's integral inequality**: for `p ≥ 1` and `F ≥ 0` measurable,
`(∫ (∫ F(x, s) dν(s))^p dμ(x))^{1/p} ≤ ∫ (∫ F(x, s)^p dμ(x))^{1/p} dν(s)`. -/
theorem lintegral_rpow_lintegral_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SFinite ν] {p : ℝ} (hp : 1 ≤ p)
    {F : α → β → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x, (∫⁻ s, F x s ∂ν) ^ p ∂μ) ^ (1 / p) ≤ ∫⁻ s, (∫⁻ x, F x s ^ p ∂μ) ^ (1 / p) ∂ν := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp only [ENNReal.rpow_one, div_one]
    exact (lintegral_lintegral_swap hF.aemeasurable).le
  have hp0 : 0 < p := by linarith
  set q : ℝ := p / (p - 1) with hq
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp1
  have hq0 : 0 < q := hpq.symm.pos
  set A := ∫⁻ s, (∫⁻ x, F x s ^ p ∂μ) ^ (1 / p) ∂ν with hA
  set G : α → ℝ≥0∞ := fun x => ∫⁻ s, F x s ∂ν with hG
  have hGm : Measurable G := hF.lintegral_prod_right
  set E : ℕ → Set α := spanningSets μ with hE
  set g : ℕ → α → ℝ≥0∞ := fun n => (E n).indicator fun x => min (G x) n with hg
  have hgm : ∀ n, Measurable (g n) := fun n =>
    (hGm.min measurable_const).indicator (measurableSet_spanningSets μ n)
  have hgG : ∀ n x, g n x ≤ G x := fun n x => by
    simp only [hg]
    by_cases hx : x ∈ E n
    · rw [indicator_of_mem hx]; exact min_le_left _ _
    · rw [indicator_of_notMem hx]; exact zero_le
  -- the truncated bound
  have hkey : ∀ n, ∫⁻ x, g n x ^ p ∂μ ≤ A ^ p := by
    intro n
    set X := ∫⁻ x, g n x ^ p ∂μ with hX
    have hXt : X ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ∫⁻ x, (E n).indicator (fun _ => (n : ℝ≥0∞) ^ p) x ∂μ)
        ?_ (lintegral_mono fun x => ?_)
      · rw [lintegral_indicator (measurableSet_spanningSets μ n), setLIntegral_const]
        exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.natCast_ne_top n))
          (measure_spanningSets_lt_top μ n).ne
      · simp only [hg]
        by_cases hx : x ∈ E n
        · rw [indicator_of_mem hx, indicator_of_mem hx]
          exact ENNReal.rpow_le_rpow (min_le_right _ _) hp0.le
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hp0]
    have hX : X ≤ A * X ^ (1 / q) := by
      calc X ≤ ∫⁻ x, G x * g n x ^ (p - 1) ∂μ := by
            refine lintegral_mono fun x => ?_
            calc g n x ^ p = g n x * g n x ^ (p - 1) := by
                  by_cases h0 : g n x = 0
                  · rw [h0, ENNReal.zero_rpow_of_pos hp0, zero_mul]
                  by_cases ht : g n x = ⊤
                  · rw [ht, ENNReal.top_rpow_of_pos hp0, ENNReal.top_rpow_of_pos (by linarith),
                      ENNReal.top_mul_top]
                  conv_lhs => rw [show p = 1 + (p - 1) by ring]
                  rw [ENNReal.rpow_add _ _ h0 ht, ENNReal.rpow_one]
              _ ≤ G x * g n x ^ (p - 1) := by gcongr; exact hgG n x
        _ = ∫⁻ s, ∫⁻ x, F x s * g n x ^ (p - 1) ∂μ ∂ν := by
            rw [← lintegral_lintegral_swap ((hF.mul ((hgm n).comp measurable_fst |>.pow_const
              _)).aemeasurable)]
            refine lintegral_congr fun x => ?_
            simp only [hG]
            exact (lintegral_mul_const _ (hF.comp (measurable_const.prodMk measurable_id))).symm
        _ ≤ ∫⁻ s, (∫⁻ x, F x s ^ p ∂μ) ^ (1 / p) *
              (∫⁻ x, (g n x ^ (p - 1)) ^ q ∂μ) ^ (1 / q) ∂ν := by
            refine lintegral_mono fun s => ?_
            exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
              (hF.comp (measurable_id.prodMk measurable_const)).aemeasurable
              ((hgm n).pow_const _).aemeasurable
        _ = A * X ^ (1 / q) := by
            rw [lintegral_mul_const _ ?_]
            · congr 2
              refine lintegral_congr fun x => ?_
              rw [← ENNReal.rpow_mul]
              congr 1
              rw [hq]
              field_simp
            · exact (Measurable.lintegral_prod_left (f := fun x s => F x s ^ p)
                (hF.pow_const _)).pow_const _
    by_cases hX0 : X = 0
    · rw [hX0]; exact zero_le
    have h1q : 1 / p + 1 / q = 1 := by
      rw [one_div, one_div]; exact hpq.inv_add_inv_eq_one
    have hsplit : X = X ^ (1 / p) * X ^ (1 / q) := by
      rw [← ENNReal.rpow_add _ _ hX0 hXt, h1q, ENNReal.rpow_one]
    have hXq0 : X ^ (1 / q) ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.2 hX0) hXt).ne'
    have hXqt : X ^ (1 / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hXt
    have h1 : X ^ (1 / p) ≤ A := by
      calc X ^ (1 / p) = X ^ (1 / p) * X ^ (1 / q) / X ^ (1 / q) :=
            (ENNReal.mul_div_cancel_right hXq0 hXqt).symm
        _ ≤ A * X ^ (1 / q) / X ^ (1 / q) := by
            refine ENNReal.div_le_div_right ?_ _
            rw [← hsplit]
            exact hX
        _ = A := ENNReal.mul_div_cancel_right hXq0 hXqt
    calc X = (X ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
      _ ≤ A ^ p := by gcongr
  -- monotone convergence
  have hmono : Monotone fun n => fun x => g n x ^ p := by
    intro n k hnk x
    simp only [hg]
    gcongr
    by_cases hx : x ∈ E n
    · rw [indicator_of_mem hx, indicator_of_mem (monotone_spanningSets μ hnk hx)]
      exact min_le_min_left _ (by exact_mod_cast hnk)
    · rw [indicator_of_notMem hx]; exact zero_le
  have hlim : ∀ x, G x ^ p = ⨆ n, g n x ^ p := by
    intro x
    have hev : ∀ᶠ n in atTop, g n x = min (G x) n := by
      obtain ⟨N, hN⟩ := mem_iUnion.mp ((iUnion_spanningSets μ).symm ▸ mem_univ x :
        x ∈ ⋃ i, spanningSets μ i)
      filter_upwards [eventually_ge_atTop N] with n hn
      simp only [hg]
      rw [indicator_of_mem (monotone_spanningSets μ hn hN)]
    have ht : Tendsto (fun n : ℕ => g n x) atTop (𝓝 (G x)) := by
      refine Tendsto.congr' (EventuallyEq.symm hev) ?_
      have : Tendsto (fun n : ℕ => min (G x) (n : ℝ≥0∞)) atTop (𝓝 (min (G x) ⊤)) :=
        tendsto_const_nhds.min ENNReal.tendsto_nat_nhds_top
      simpa using this
    have ht' : Tendsto (fun n : ℕ => g n x ^ p) atTop (𝓝 (G x ^ p)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp ht
    exact tendsto_nhds_unique ht' (tendsto_atTop_iSup fun n k hnk => hmono hnk x)
  have hint : ∫⁻ x, G x ^ p ∂μ ≤ A ^ p := by
    simp_rw [hlim]
    rw [lintegral_iSup (fun n => (hgm n).pow_const _) hmono]
    exact iSup_le hkey
  calc (∫⁻ x, G x ^ p ∂μ) ^ (1 / p) ≤ (A ^ p) ^ (1 / p) := by gcongr
    _ = A := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- `min(1, x) ≤ x^θ` for `x ≥ 0`, `θ ∈ [0, 1]`. -/
theorem min_one_le_rpow_lift {x θ : ℝ} (hx : 0 ≤ x) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    min 1 x ≤ x ^ θ := by
  rcases le_total x 1 with h | h
  · exact (min_le_right _ _).trans (Real.self_le_rpow_of_le_one hx h hθ1)
  · exact (min_le_left _ _).trans (Real.one_le_rpow h hθ0)

/-- `min(1, b/√s) ≤ b^θ s^{-θ/2}` for `s > 0`. -/
theorem min_one_div_sqrt_le {b s θ : ℝ} (hb : 0 ≤ b) (hs : 0 < s) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    min 1 (b / Real.sqrt s) ≤ b ^ θ * s ^ (-(θ / 2)) := by
  refine (min_one_le_rpow_lift (div_nonneg hb (Real.sqrt_nonneg s)) hθ0 hθ1).trans (le_of_eq ?_)
  rw [Real.div_rpow hb (Real.sqrt_nonneg s), Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le,
    Real.rpow_neg hs.le, div_eq_mul_inv]
  ring_nf

/-- **The time integral with one difference**: for `θ ∈ (0, 1)`,
`∫_0^1 s^{-1/2} min(1, b/√s) ds ≤ 2/(1-θ) · min(1, b^θ)`. -/
theorem lintegral_Ioc_rpow_min_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) {b : ℝ} (hb : 0 ≤ b) :
    ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (-(1 : ℝ) / 2) * min 1 (b / Real.sqrt s)) ≤
      ENNReal.ofReal (2 / (1 - θ) * min 1 (b ^ θ)) := by
  have h1 : ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (-(1 : ℝ) / 2) * min 1 (b / Real.sqrt s))
      ≤ ENNReal.ofReal 2 := by
    calc _ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (-(1 : ℝ) / 2)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ENNReal.ofReal_le_ofReal ?_
          exact mul_le_of_le_one_right (Real.rpow_nonneg hs.1.le _) (min_le_left _ _)
      _ = ENNReal.ofReal 2 := by
          rw [ConvexMorrey.lintegral_rpow_neg_Ioc (by norm_num)]; norm_num
  have h2 : ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (-(1 : ℝ) / 2) * min 1 (b / Real.sqrt s))
      ≤ ENNReal.ofReal (2 / (1 - θ) * b ^ θ) := by
    calc _ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (b ^ θ) *
          ENNReal.ofReal (s ^ (-(1 + θ) / 2)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hb _)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc s ^ (-(1 : ℝ) / 2) * min 1 (b / Real.sqrt s)
              ≤ s ^ (-(1 : ℝ) / 2) * (b ^ θ * s ^ (-(θ / 2))) := by
                gcongr
                exacts [Real.rpow_nonneg hs.1.le _, min_one_div_sqrt_le hb hs.1 hθ0.le hθ1.le]
            _ = b ^ θ * s ^ (-(1 + θ) / 2) := by
                rw [show -(1 + θ) / 2 = -(1 : ℝ) / 2 + -(θ / 2) by ring, Real.rpow_add hs.1]
                ring
      _ = ENNReal.ofReal (2 / (1 - θ) * b ^ θ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ConvexMorrey.lintegral_rpow_neg_Ioc (by linarith), ← ENNReal.ofReal_mul
            (Real.rpow_nonneg hb _), mul_comm]
          congr 1
          field_simp
          ring
  rcases le_total (b ^ θ) 1 with h | h
  · rw [min_eq_right h]; exact h2
  · rw [min_eq_left h, mul_one]
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [le_div_iff₀ (by linarith)]
    nlinarith

/-- **The time integral with two differences**, in power form (this replaces the logarithms):
for `ε ∈ (0, 1)`,
`∫_0^1 s^{-1/2} min(1, a/√s) min(1, b/√s) ds ≤ (2/ε + 2/(1-ε)) a^{1-ε} b^ε`. -/
theorem lintegral_Ioc_rpow_min_mul_min_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal
        (s ^ (-(1 : ℝ) / 2) * min 1 (a / Real.sqrt s) * min 1 (b / Real.sqrt s)) ≤
      ENNReal.ofReal ((2 / ε + 2 / (1 - ε)) * a ^ (1 - ε) * b ^ ε) := by
  rcases hb.eq_or_lt with rfl | hb0
  · simp
  set r : ℝ := b ^ 2 with hr
  have hr0 : 0 < r := by positivity
  set f₁ : ℝ → ℝ≥0∞ := fun s => if s < r then ENNReal.ofReal (s ^ (-1 + ε / 2)) else 0
    with hf₁
  set f₂ : ℝ → ℝ≥0∞ := fun s => if r ≤ s then ENNReal.ofReal (s ^ (-3 / 2 + ε / 2)) else 0
    with hf₂
  have hm₁ : Measurable f₁ :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) (by fun_prop)
      measurable_const
  have hpt : ∀ s ∈ Ioc (0 : ℝ) 1, ENNReal.ofReal
      (s ^ (-(1 : ℝ) / 2) * min 1 (a / Real.sqrt s) * min 1 (b / Real.sqrt s)) ≤
      ENNReal.ofReal (a ^ (1 - ε)) * (f₁ s + ENNReal.ofReal b * f₂ s) := by
    intro s hs
    have hs0 := hs.1
    have hA : s ^ (-(1 : ℝ) / 2) * min 1 (a / Real.sqrt s) ≤ a ^ (1 - ε) * s ^ (-1 + ε / 2) := by
      calc _ ≤ s ^ (-(1 : ℝ) / 2) * (a ^ (1 - ε) * s ^ (-((1 - ε) / 2))) :=
            mul_le_mul_of_nonneg_left (min_one_div_sqrt_le ha hs0 (by linarith) (by linarith))
              (Real.rpow_nonneg hs0.le _)
        _ = a ^ (1 - ε) * s ^ (-1 + ε / 2) := by
            rw [show -1 + ε / 2 = -(1 : ℝ) / 2 + -((1 - ε) / 2) by ring, Real.rpow_add hs0]
            ring
    have hpos : 0 ≤ a ^ (1 - ε) * s ^ (-1 + ε / 2) := by positivity
    simp only [hf₁, hf₂]
    split_ifs with h1 h2 h2
    · exact absurd h2 (not_le.2 h1)
    · rw [mul_zero, add_zero, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ ≤ a ^ (1 - ε) * s ^ (-1 + ε / 2) * min 1 (b / Real.sqrt s) := by
            gcongr
        _ ≤ a ^ (1 - ε) * s ^ (-1 + ε / 2) * 1 := by gcongr; exact min_le_left _ _
        _ = _ := mul_one _
    · rw [zero_add, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc _ ≤ a ^ (1 - ε) * s ^ (-1 + ε / 2) * min 1 (b / Real.sqrt s) := by gcongr
        _ ≤ a ^ (1 - ε) * s ^ (-1 + ε / 2) * (b / Real.sqrt s) := by
            gcongr; exact min_le_right _ _
        _ = a ^ (1 - ε) * (b * s ^ (-3 / 2 + ε / 2)) := by
            rw [Real.sqrt_eq_rpow, show -3 / 2 + ε / 2 = (-1 + ε / 2) - 1 / 2 by ring,
              Real.rpow_sub hs0]
            ring
    · exact absurd (le_of_not_gt h1) h2
  calc _ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (a ^ (1 - ε)) * (f₁ s + ENNReal.ofReal b * f₂ s) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (a ^ (1 - ε)) * (f₁ s + ENNReal.ofReal b * f₂ s) :=
        lintegral_mono_set Ioc_subset_Ioi_self
    _ = ENNReal.ofReal (a ^ (1 - ε)) * ((∫⁻ s in Ioi (0 : ℝ), f₁ s) +
          ENNReal.ofReal b * ∫⁻ s in Ioi (0 : ℝ), f₂ s) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm₁,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal ((2 / ε + 2 / (1 - ε)) * a ^ (1 - ε) * b ^ ε) := by
        have e1 : r ^ (-1 + ε / 2 + 1) = b ^ ε := by
          rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hb]
          congr 1; push_cast; ring
        have e2 : b * r ^ (-3 / 2 + ε / 2 + 1) = b ^ ε := by
          rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hb]
          conv_rhs => rw [show ε = 1 + ((2 : ℕ) : ℝ) * (-3 / 2 + ε / 2 + 1) by push_cast; ring]
          rw [Real.rpow_add hb0, Real.rpow_one]
        have I1 : ∫⁻ s in Ioi (0 : ℝ), f₁ s = ENNReal.ofReal (2 / ε * b ^ ε) := by
          simp only [hf₁]
          rw [lintegral_Ioi_ite_lt_rpow hr0.le (by linarith),
            ← ENNReal.ofReal_mul (inv_nonneg.2 (by linarith)), e1]
          congr 1
          rw [show -1 + ε / 2 + 1 = ε / 2 by ring, inv_div]
        have I2 : ENNReal.ofReal b * ∫⁻ s in Ioi (0 : ℝ), f₂ s =
            ENNReal.ofReal (2 / (1 - ε) * b ^ ε) := by
          simp only [hf₂]
          rw [lintegral_Ioi_ite_le_rpow hr0 (by linarith),
            ← ENNReal.ofReal_mul (inv_nonneg.2 (by linarith)), ← ENNReal.ofReal_mul hb,
            mul_left_comm, e2]
          congr 1
          rw [show -(-3 / 2 + ε / 2 + 1) = (1 - ε) / 2 by ring]
          field_simp
        rw [I1, I2, ← ENNReal.ofReal_add (by positivity)
          (mul_nonneg (div_nonneg zero_le_two (by linarith)) (Real.rpow_nonneg hb _)),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- `‖f(· + z) - f‖_{L¹} ≤ ‖z‖ ∑_i ‖∂_i f‖_{L¹}` for `f ∈ C¹`. -/
theorem lintegral_enorm_translate_sub_le_sum {f : Vec d → ℝ} (hf : ContDiff ℝ 1 f) (z : Vec d) :
    ∫⁻ x, ‖f (x + z) - f x‖ₑ ≤ ‖z‖ₑ * ∑ i, ∫⁻ x, ‖coordinateDerivative i f x‖ₑ := by
  have h := lintegral_enorm_translate_sub_rpow_le le_rfl hf z
  simp only [ENNReal.rpow_one] at h
  refine h.trans ?_
  gcongr ‖z‖ₑ * ?_
  have hc : ∀ i, Measurable (coordinateDerivative i f) := fun i =>
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable
  rw [← lintegral_finsetSum _ fun i _ => (hc i).enorm]
  refine lintegral_mono fun x => ?_
  rw [← ofReal_norm, ENNReal.ofReal_le_iff_le_toReal (ENNReal.sum_ne_top.2 fun _ _ =>
    enorm_ne_top), ENNReal.toReal_sum fun _ _ => enorm_ne_top]
  refine (norm_clm_le_sum_coordinate _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [toReal_enorm, Real.norm_eq_abs]
  rfl

/-- `‖f(· + z) - f‖_{L¹} ≤ 2 ‖f‖_{L¹}`. -/
theorem lintegral_enorm_translate_sub_le_two {f : Vec d → ℝ} (hf : Measurable f) (z : Vec d) :
    ∫⁻ x, ‖f (x + z) - f x‖ₑ ≤ 2 * ∫⁻ x, ‖f x‖ₑ := by
  calc ∫⁻ x, ‖f (x + z) - f x‖ₑ ≤ ∫⁻ x, (‖f (x + z)‖ₑ + ‖f x‖ₑ) :=
        lintegral_mono fun x => enorm_sub_le
    _ = 2 * ∫⁻ x, ‖f x‖ₑ := by
        rw [lintegral_add_right _ hf.enorm,
          lintegral_add_right_eq_self (fun x => ‖f x‖ₑ) z, two_mul]

/-- Two bounds, one of them with a factor `t`, give the bound with `min(1, t)`. -/
theorem le_ofReal_mul_min_lift {F : ℝ≥0∞} {A t : ℝ} (h1 : F ≤ ENNReal.ofReal A)
    (h2 : F ≤ ENNReal.ofReal (A * t)) : F ≤ ENNReal.ofReal (A * min 1 t) := by
  rcases le_total 1 t with h | h
  · rwa [min_eq_left h, mul_one]
  · rwa [min_eq_right h]

/-- `s^{-(n+1)/2} = s^{-n/2} / √s`. -/
theorem rpow_neg_succ_div_two {s : ℝ} (hs : 0 < s) (n : ℕ) :
    s ^ (-((n + 1 : ℕ) : ℝ) / 2) = s ^ (-(n : ℝ) / 2) / Real.sqrt s := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hs]
  congr 1
  push_cast
  ring

/-- `‖∂_l Φ(s, ·)‖_{L¹} ≤ C s^{-|l|/2}`. -/
theorem exists_lintegral_heatKernelDeriv_le (l : List (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s →
      ∫⁻ x, ‖heatKernelDeriv s l x‖ₑ ≤ ENNReal.ofReal (C * s ^ (-(l.length : ℝ) / 2)) := by
  refine ⟨|∏ i, heatDerivConst (countIndex l.get i).val|, abs_nonneg _, fun s hs => ?_⟩
  have h := lintegral_enorm_heatKernelDeriv (d := d) hs l.get
  rw [List.ofFn_get] at h
  rw [h]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _)
    (Real.rpow_nonneg hs.le _))

/-- **One difference of a heat kernel derivative**:
`‖∂_l Φ(s, · + z) - ∂_l Φ(s, ·)‖_{L¹} ≤ C s^{-|l|/2} min(1, ‖z‖/√s)`. -/
theorem exists_lintegral_heatKernelDeriv_translate_le (l : List (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ z : Vec d,
      ∫⁻ x, ‖heatKernelDeriv s l (x + z) - heatKernelDeriv s l x‖ₑ ≤
        ENNReal.ofReal (C * s ^ (-(l.length : ℝ) / 2) * min 1 (‖z‖ / Real.sqrt s)) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_lintegral_heatKernelDeriv_le l
  choose C hC h using fun i : Fin d => exists_lintegral_heatKernelDeriv_le (i :: l)
  refine ⟨2 * C₀ + ∑ i, C i, add_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => hC i), fun s hs z => ?_⟩
  have hsf := contDiff_heatKernelDeriv (d := d) s l
  have hpow := Real.rpow_nonneg hs.le (-(l.length : ℝ) / 2)
  refine le_ofReal_mul_min_lift ?_ ?_
  · refine (lintegral_enorm_translate_sub_le_two hsf.continuous.measurable z).trans ?_
    calc 2 * ∫⁻ x, ‖heatKernelDeriv s l x‖ₑ
        ≤ 2 * ENNReal.ofReal (C₀ * s ^ (-(l.length : ℝ) / 2)) := by gcongr; exact h₀ s hs
      _ ≤ _ := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ (∑ i, C i) * s ^ (-(l.length : ℝ) / 2) :=
            mul_nonneg (Finset.sum_nonneg fun i _ => hC i) hpow
          nlinarith
  · refine (lintegral_enorm_translate_sub_le_sum (hsf.of_le (by norm_cast)) z).trans ?_
    calc ‖z‖ₑ * ∑ i, ∫⁻ x, ‖coordinateDerivative i (heatKernelDeriv s l) x‖ₑ
        ≤ ENNReal.ofReal ‖z‖ * ∑ i, ENNReal.ofReal (C i * s ^ (-(l.length : ℝ) / 2) /
            Real.sqrt s) := by
          rw [ofReal_norm]
          gcongr with i
          have := h i s hs
          rwa [List.length_cons, rpow_neg_succ_div_two hs, ← mul_div_assoc] at this
      _ = ENNReal.ofReal ((∑ i, C i) * s ^ (-(l.length : ℝ) / 2) * (‖z‖ / Real.sqrt s)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hC i; positivity,
            ← ENNReal.ofReal_mul (norm_nonneg _)]
          congr 1
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
          have : 0 ≤ C₀ * s ^ (-(l.length : ℝ) / 2) := mul_nonneg hC₀ hpow
          nlinarith

/-- `∂_i (f(· + y) - f) = (∂_i f)(· + y) - ∂_i f`. -/
theorem coordinateDerivative_translate_sub {f : Vec d → ℝ} (hf : Differentiable ℝ f)
    (y : Vec d) (i : Fin d) (x : Vec d) :
    coordinateDerivative i (fun x => f (x + y) - f x) x =
      coordinateDerivative i f (x + y) - coordinateDerivative i f x := by
  unfold coordinateDerivative
  have h1 : DifferentiableAt ℝ (fun x => f (x + y)) x :=
    (hf.comp (differentiable_id.add_const y)).differentiableAt
  rw [fderiv_fun_sub h1 hf.differentiableAt, fderiv_comp_add_right]
  rfl

/-- **Two differences of a heat kernel derivative**:
`‖δ_z δ_y ∂_l Φ(s)‖_{L¹} ≤ C s^{-|l|/2} min(1, ‖y‖/√s) min(1, ‖z‖/√s)`. -/
theorem exists_lintegral_heatKernelDeriv_translate₂_le (l : List (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ y z : Vec d,
      ∫⁻ x, ‖heatKernelDeriv s l (x + z + y) - heatKernelDeriv s l (x + z) -
          (heatKernelDeriv s l (x + y) - heatKernelDeriv s l x)‖ₑ ≤
        ENNReal.ofReal (C * s ^ (-(l.length : ℝ) / 2) * min 1 (‖y‖ / Real.sqrt s) *
          min 1 (‖z‖ / Real.sqrt s)) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_lintegral_heatKernelDeriv_translate_le l
  choose C hC h using fun i : Fin d => exists_lintegral_heatKernelDeriv_translate_le (i :: l)
  refine ⟨2 * C₀ + ∑ i, C i, add_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => hC i), fun s hs y z => ?_⟩
  have hsf := contDiff_heatKernelDeriv (d := d) s l
  set g : Vec d → ℝ := fun x => heatKernelDeriv s l (x + y) - heatKernelDeriv s l x with hg
  have hgc : ContDiff ℝ 1 g :=
    ((hsf.of_le (by norm_cast)).comp (contDiff_id.add contDiff_const)).sub
      (hsf.of_le (by norm_cast))
  have hpow := Real.rpow_nonneg hs.le (-(l.length : ℝ) / 2)
  have hmy : 0 ≤ min 1 (‖y‖ / Real.sqrt s) := le_min zero_le_one (by positivity)
  show ∫⁻ x, ‖g (x + z) - g x‖ₑ ≤ _
  refine le_ofReal_mul_min_lift ?_ ?_
  · refine (lintegral_enorm_translate_sub_le_two hgc.continuous.measurable z).trans ?_
    calc 2 * ∫⁻ x, ‖g x‖ₑ
        ≤ 2 * ENNReal.ofReal (C₀ * s ^ (-(l.length : ℝ) / 2) * min 1 (‖y‖ / Real.sqrt s)) := by
          gcongr; exact h₀ s hs y
      _ ≤ _ := by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
          refine ENNReal.ofReal_le_ofReal ?_
          have : 0 ≤ (∑ i, C i) * s ^ (-(l.length : ℝ) / 2) * min 1 (‖y‖ / Real.sqrt s) :=
            mul_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => hC i) hpow) hmy
          nlinarith
  · refine (lintegral_enorm_translate_sub_le_sum hgc z).trans ?_
    calc ‖z‖ₑ * ∑ i, ∫⁻ x, ‖coordinateDerivative i g x‖ₑ
        ≤ ENNReal.ofReal ‖z‖ * ∑ i, ENNReal.ofReal (C i * s ^ (-(l.length : ℝ) / 2) /
            Real.sqrt s * min 1 (‖y‖ / Real.sqrt s)) := by
          rw [ofReal_norm]
          gcongr with i
          simp_rw [hg, coordinateDerivative_translate_sub
            (hsf.of_le (by norm_cast) : ContDiff ℝ 1 _).differentiable_one]
          have := h i s hs y
          rwa [List.length_cons, rpow_neg_succ_div_two hs, ← mul_div_assoc] at this
      _ = ENNReal.ofReal ((∑ i, C i) * s ^ (-(l.length : ℝ) / 2) *
            min 1 (‖y‖ / Real.sqrt s) * (‖z‖ / Real.sqrt s)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hC i; positivity,
            ← ENNReal.ofReal_mul (norm_nonneg _)]
          congr 1
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
          have : 0 ≤ C₀ * s ^ (-(l.length : ℝ) / 2) * min 1 (‖y‖ / Real.sqrt s) :=
            mul_nonneg (mul_nonneg hC₀ hpow) hmy
          nlinarith

/-- `s^r s^{-n/2} ≤ s^{-1/2}` on `(0, 1]` when `n/2 ≤ r + 1/2`. -/
theorem rpow_mul_rpow_neg_le {r : ℝ} {n : ℕ} (hn : (n : ℝ) / 2 ≤ r + 1 / 2) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) : s ^ r * s ^ (-(n : ℝ) / 2) ≤ s ^ (-(1 : ℝ) / 2) := by
  rw [← Real.rpow_add hs.1]
  exact Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 (by linarith)

/-- A weighted time integral of an `L¹` bound `C s^{-n/2} m(s)`. -/
theorem lintegral_Ioc_weight_le {r : ℝ} {n : ℕ} (hn : (n : ℝ) / 2 ≤ r + 1 / 2) {C : ℝ}
    (hC : 0 ≤ C) {F : ℝ → ℝ≥0∞} {m : ℝ → ℝ} (hm : ∀ s, 0 ≤ m s)
    (hF : ∀ s, 0 < s → F s ≤ ENNReal.ofReal (C * s ^ (-(n : ℝ) / 2) * m s)) :
    ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ r) * F s ≤
      ENNReal.ofReal C * ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ (-(1 : ℝ) / 2) * m s) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
  calc ENNReal.ofReal (s ^ r) * F s
      ≤ ENNReal.ofReal (s ^ r) * ENNReal.ofReal (C * s ^ (-(n : ℝ) / 2) * m s) := by
        gcongr; exact hF s hs.1
    _ = ENNReal.ofReal (C * ((s ^ r * s ^ (-(n : ℝ) / 2)) * m s)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _)]
        congr 1
        ring
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul hC]
        gcongr
        exacts [hm s, rpow_mul_rpow_neg_le hn hs]

/-- **The kernel `∫_0^1 s^r ∂_l Φ(s) ds` is in `L¹`** for `|l| ≤ 2r + 1`. -/
theorem exists_lintegral_Ioc_heatKernelDeriv_le {r : ℝ} (l : List (Fin d))
    (hl : (l.length : ℝ) / 2 ≤ r + 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ r) *
      ∫⁻ x, ‖heatKernelDeriv s l x‖ₑ ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_heatKernelDeriv_le l
  refine ⟨C * 2, by positivity, ?_⟩
  refine (lintegral_Ioc_weight_le hl hC (m := fun _ => 1) (fun _ => zero_le_one)
    fun s hs => by rw [mul_one]; exact h s hs).trans (le_of_eq ?_)
  simp_rw [mul_one]
  rw [ConvexMorrey.lintegral_rpow_neg_Ioc (by norm_num), ← ENNReal.ofReal_mul hC]
  norm_num

/-- **One difference of the kernel**: for `|l| ≤ 2r + 1` and `θ ∈ (0, 1)`,
`∫_0^1 s^r ‖δ_z ∂_l Φ(s)‖_{L¹} ds ≤ C min(1, |z|^θ)`. -/
theorem exists_lintegral_Ioc_heatKernelDeriv_translate_le {r : ℝ} (l : List (Fin d))
    (hl : (l.length : ℝ) / 2 ≤ r + 1 / 2) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Vec d, ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ r) *
      ∫⁻ x, ‖heatKernelDeriv s l (x + z) - heatKernelDeriv s l x‖ₑ ≤
        ENNReal.ofReal (C * min 1 (euclideanNorm z ^ θ)) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_heatKernelDeriv_translate_le l
  refine ⟨C * (2 / (1 - θ)), mul_nonneg hC (div_nonneg zero_le_two (by linarith)), fun z => ?_⟩
  refine (lintegral_Ioc_weight_le hl hC (m := fun s => min 1 (‖z‖ / Real.sqrt s))
    (fun s => le_min zero_le_one (by positivity)) fun s hs => h s hs z).trans ?_
  refine (mul_le_mul' le_rfl (lintegral_Ioc_rpow_min_le hθ0 hθ1 (norm_nonneg z))).trans ?_
  rw [← ENNReal.ofReal_mul hC]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_min_left _
    (Real.rpow_le_rpow (norm_nonneg z) (norm_le_euclideanNorm_lift z) hθ0.le))
    (div_nonneg zero_le_two (by linarith))) hC

/-- **Two differences of the kernel**: for `|l| ≤ 2r + 1` and `ε ∈ (0, 1)`,
`∫_0^1 s^r ‖δ_z δ_y ∂_l Φ(s)‖_{L¹} ds ≤ C |y|^{1-ε} |z|^ε`. -/
theorem exists_lintegral_Ioc_heatKernelDeriv_translate₂_le {r : ℝ} (l : List (Fin d))
    (hl : (l.length : ℝ) / 2 ≤ r + 1 / 2) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y z : Vec d, ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (s ^ r) *
      ∫⁻ x, ‖heatKernelDeriv s l (x + z + y) - heatKernelDeriv s l (x + z) -
          (heatKernelDeriv s l (x + y) - heatKernelDeriv s l x)‖ₑ ≤
        ENNReal.ofReal (C * euclideanNorm y ^ (1 - ε) * euclideanNorm z ^ ε) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_heatKernelDeriv_translate₂_le l
  have hc : 0 ≤ 2 / ε + 2 / (1 - ε) :=
    add_nonneg (div_nonneg zero_le_two hε0.le) (div_nonneg zero_le_two (by linarith))
  refine ⟨C * (2 / ε + 2 / (1 - ε)), mul_nonneg hC hc, fun y z => ?_⟩
  refine (lintegral_Ioc_weight_le hl hC
    (m := fun s => min 1 (‖y‖ / Real.sqrt s) * min 1 (‖z‖ / Real.sqrt s))
    (fun s => mul_nonneg (le_min zero_le_one (by positivity)) (le_min zero_le_one
      (by positivity))) fun s hs => by rw [← mul_assoc]; exact h s hs y z).trans ?_
  simp_rw [← mul_assoc]
  refine (mul_le_mul' le_rfl (lintegral_Ioc_rpow_min_mul_min_le hε0 hε1 (norm_nonneg y)
    (norm_nonneg z))).trans ?_
  rw [← ENNReal.ofReal_mul hC]
  refine ENNReal.ofReal_le_ofReal ?_
  refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg y) (norm_le_euclideanNorm_lift y)
      (sub_nonneg.2 hε1.le)) hc)
    (Real.rpow_le_rpow (norm_nonneg z) (norm_le_euclideanNorm_lift z) hε0.le)
    (Real.rpow_nonneg (norm_nonneg z) _)
    (mul_nonneg hc (Real.rpow_nonneg (zero_le_euclideanNorm y) _))) hC) (by ring)

end QSH
