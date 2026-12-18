import QuantitativeStochasticHomogenization.AppB.PropositionB13
import QuantitativeStochasticHomogenization.AppC.BallLebesgueDifferentiation

/-!
# Proposition B.13 on `ℝ^d` for `q = ∞` (fractional Morrey embedding)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.13 (p. 469) for `q = ∞`, on `ℝ^d` with the norm
`‖u‖_{L^p} + [u]_{W^{α,p}}` on the right: for `0 < β < α < 1`, `1 < p < ∞` and `β ≤ α − d/p`,
`[u]_{W^{β,∞}(ℝ^d)} ≤ C (‖u‖_{L^p(ℝ^d)} + [u]_{W^{α,p}(ℝ^d)})`.

No printed proof (citation [1, Theorem 7.58]); standard argument, reconstructed (Campanato–Morrey
on balls). Write `s = α − d/p` and `⨍_B` for the average over a Euclidean ball `B`.
* Hölder's inequality on `B × B` and `|w − v| < 2ρ` on `B_ρ(z) × B_ρ(z)` give
  `⨍_B ⨍_B |u(v) − u(w)| ≤ K ρ^s [u]_{W^{α,p}}`.
* At a Lebesgue point `x` (Lebesgue differentiation on Euclidean balls), the chain of the balls
  `B_{2^{-n} ρ}(x)` and the geometric series of `(2^{-s})^n` give
  `⨍_{B_ρ(x)} |u − u(x)| ≤ K' ρ^s [u]_{W^{α,p}}`.
* For Lebesgue points `x ≠ y`, `r = |x − y|`: if `r ≤ 1`, averaging over `B_{2r}(x) ⊆ B_{3r}(y)`
  gives `|u(x) − u(y)| ≤ C r^s [u] ≤ C r^β [u]`; if `r > 1`, averaging over `B_1(x)` and
  `B_1(y)` and Hölder's inequality give `|u(x) − u(y)| ≤ C ([u] + ‖u‖_{L^p}) ≤ C r^β (…)`.
  Almost every pair `(x, y)` is a pair of Lebesgue points, which bounds the essential supremum.
-/

open MeasureTheory Set Filter Topology

open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem volume_ball_morrey (z : Vec d) {ρ : ℝ} (hρ : 0 < ρ) :
    volume (ball z ρ) = ENNReal.ofReal (ρ ^ d) * volume (ball (0 : Vec d) 1) := by
  rw [ball_eq_euclideanBall z hρ, PDE.volume_euclideanBall_eq_unit_mul_of_pos z hρ,
    ← ball_eq_euclideanBall (0 : Vec d) one_pos]

/-- Averages over nested balls: `⨍_{B_ρ(z)} g ≤ (ρ'/ρ)^d ⨍_{B_ρ'(z')} g` if
`B_ρ(z) ⊆ B_ρ'(z')`. -/
private theorem ballAvg_le_of_subset {z z' : Vec d} {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (h : ball z ρ ⊆ ball z' ρ') (g : Vec d → ℝ≥0∞) :
    (volume (ball z ρ))⁻¹ * ∫⁻ w in ball z ρ, g w ≤
      ENNReal.ofReal ((ρ' / ρ) ^ d) * ((volume (ball z' ρ'))⁻¹ * ∫⁻ w in ball z' ρ', g w) := by
  have hωt : volume (ball (0 : Vec d) 1) ≠ ⊤ := volume_ball_ne_top' 0 1
  rw [← mul_assoc]
  refine mul_le_mul' (le_of_eq ?_) (lintegral_mono_set h)
  rw [volume_ball_morrey z hρ, volume_ball_morrey z' hρ',
    ENNReal.mul_inv (Or.inr hωt) (Or.inl ENNReal.ofReal_ne_top),
    ENNReal.mul_inv (Or.inr hωt) (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity), div_pow]
  congr 2
  field_simp

/-- `|a − b| ≤ ⨍_{B_ρ(z)} (|f(v) − a| + |f(v) − b|)`. -/
private theorem enorm_sub_le_ballAvg (a b : ℝ) (f : Vec d → ℝ) (z : Vec d) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ‖a - b‖ₑ ≤ (volume (ball z ρ))⁻¹ * ∫⁻ v in ball z ρ, (‖f v - a‖ₑ + ‖f v - b‖ₑ) := by
  calc ‖a - b‖ₑ = (volume (ball z ρ))⁻¹ * ∫⁻ _ in ball z ρ, ‖a - b‖ₑ := by
        rw [setLIntegral_const, mul_comm, mul_assoc,
          ENNReal.mul_inv_cancel (volume_ball_ne_zero' z hρ) (volume_ball_ne_top' z ρ), mul_one]
    _ ≤ _ := by
        gcongr with v
        rw [show a - b = (f v - b) - (f v - a) by ring, add_comm]
        exact enorm_sub_le

private theorem euclideanNorm_sub_pos_morrey {x y : Vec d} (h : x ≠ y) :
    0 < euclideanNorm (x - y) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (sub_ne_zero.mpr h)
  exact Real.sqrt_pos.mpr
    (Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩)

/-- The exponents of the double average: for `V = ρ^d ω`,
`V⁻¹ V⁻¹ (2ρ)^{e/p} (V V)^{1 − 1/p} = ω^{-2/p} 2^{e/p} ρ^{α − d/p}` with `e = d + αp`. -/
private theorem doubleAvg_exponent {α p ρ ω : ℝ} (hp : 0 < p) (hρ : 0 < ρ) (hω : 0 < ω) :
    (ρ ^ d * ω)⁻¹ * ((ρ ^ d * ω)⁻¹ * ((2 * ρ) ^ ((d + α * p) / p) *
      (ρ ^ d * ω * (ρ ^ d * ω)) ^ (1 - 1 / p))) =
      ω ^ (-2 / p) * 2 ^ ((d + α * p) / p) * ρ ^ (α - d / p) := by
  have hV : 0 < ρ ^ d * ω := by positivity
  rw [Real.mul_rpow hV.le hV.le, Real.mul_rpow (by norm_num) hρ.le, ← Real.rpow_neg_one]
  calc _ = 2 ^ ((d + α * p) / p) * ρ ^ ((d + α * p) / p) * ((ρ ^ d * ω) ^ (-1 : ℝ) *
        (ρ ^ d * ω) ^ (-1 : ℝ) * (ρ ^ d * ω) ^ (1 - 1 / p) * (ρ ^ d * ω) ^ (1 - 1 / p)) := by
        ring
    _ = 2 ^ ((d + α * p) / p) * ρ ^ ((d + α * p) / p) * (ρ ^ d * ω) ^ (-2 / p) := by
        rw [← Real.rpow_add hV, ← Real.rpow_add hV, ← Real.rpow_add hV]
        congr 2
        ring
    _ = ω ^ (-2 / p) * 2 ^ ((d + α * p) / p) * (ρ ^ ((d + α * p) / p) * ρ ^ (d * (-2 / p))) := by
        rw [Real.mul_rpow (by positivity) hω.le, ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
        ring
    _ = _ := by
        rw [← Real.rpow_add hρ]
        congr 2
        field_simp
        ring

/-- **Hölder's inequality on `B × B`**, `B = B_ρ(z)`: `⨍_B ⨍_B |u(v) − u(w)| ≤
K ρ^{α − d/p} [u]_{W^{α,p}(ℝ^d)}`, with `K` chosen before `u`. -/
private theorem exists_ballDoubleAvg_le {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp1 : 1 < p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ u : Vec d → ℝ, Measurable u → ∀ (z : Vec d) {ρ : ℝ}, 0 < ρ →
      (volume (ball z ρ))⁻¹ * ((volume (ball z ρ))⁻¹ *
        ∫⁻ w in ball z ρ, ∫⁻ v in ball z ρ, ‖u v - u w‖ₑ) ≤
        K * ENNReal.ofReal (ρ ^ (α - d / p)) *
          fractionalSeminormOn α (ENNReal.ofReal p) univ u := by
  have hp0 : 0 < p := by linarith
  set ω := (volume (ball (0 : Vec d) 1)).toReal with hω
  have hω0 : 0 < ω :=
    ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' 0 1)
  set a : ℝ≥0∞ := ENNReal.ofReal (1 - α) ^ (1 / p) with ha
  have ha0 : a ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by linarith)) ENNReal.ofReal_ne_top).ne'
  have hat : a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  refine ⟨ENNReal.ofReal (ω ^ (-2 / p) * 2 ^ ((d + α * p) / p)) * a⁻¹,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr ha0),
    fun u hu z ρ hρ => ?_⟩
  set I := ∫⁻ x, ∫⁻ y, ENNReal.ofReal (|u x - u y| ^ p / euclideanNorm (x - y) ^ ((d : ℝ) + α * p))
  have hsemi : fractionalSeminormOn α (ENNReal.ofReal p) univ u = a * I ^ (1 / p) := by
    simp only [fractionalSeminormOn, ENNReal.ofReal_ne_top, ↓reduceIte,
      ENNReal.toReal_ofReal hp0.le, Measure.restrict_univ]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  set μ := volume.restrict (ball z ρ)
  have hg : Measurable (fun q : Vec d × Vec d => u q.2 - u q.1) :=
    (hu.comp measurable_snd).sub (hu.comp measurable_fst)
  have hgm : AEStronglyMeasurable (fun q : Vec d × Vec d => u q.2 - u q.1) (μ.prod μ) :=
    hg.aestronglyMeasurable
  have hH := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.one_le_ofReal.mpr hp1.le) hgm
  rw [eLpNorm_one_eq_lintegral_enorm hgm, lintegral_prod _ hg.enorm.aemeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hgm, ← univ_prod_univ, Measure.prod_prod,
    Measure.restrict_apply_univ] at hH
  simp only [ENNReal.toReal_one, ENNReal.toReal_ofReal hp0.le, div_one] at hH
  have h3 : ∫⁻ q, ‖u q.2 - u q.1‖ₑ ^ p ∂μ.prod μ ≤
      ENNReal.ofReal ((2 * ρ) ^ ((d : ℝ) + α * p)) * I := by
    rw [lintegral_prod _ (hg.enorm.pow_const _).aemeasurable]
    calc _ ≤ ∫⁻ w in ball z ρ, ∫⁻ v in ball z ρ, ENNReal.ofReal ((2 * ρ) ^ ((d : ℝ) + α * p)) *
          ENNReal.ofReal (|u w - u v| ^ p / euclideanNorm (w - v) ^ ((d : ℝ) + α * p)) := by
          refine setLIntegral_mono' (measurableSet_ball z ρ) fun w hw =>
            setLIntegral_mono' (measurableSet_ball z ρ) fun v hv => ?_
          dsimp only
          rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
            abs_sub_comm, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rcases eq_or_ne w v with rfl | hwv
          · simp [Real.zero_rpow hp0.ne']
          have ht := euclideanNorm_sub_pos_morrey hwv
          have h2 : euclideanNorm (w - v) ≤ 2 * ρ := by
            have := euclideanNorm_sub_le_sub_add w v z
            rw [euclideanNorm_sub_comm z v] at this
            have hw' : euclideanNorm (w - z) < ρ := hw
            have hv' : euclideanNorm (v - z) < ρ := hv
            linarith
          rw [mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos ht _), mul_comm]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.le h2 (by positivity))
            (by positivity)
      _ ≤ ∫⁻ w, ∫⁻ v, ENNReal.ofReal ((2 * ρ) ^ ((d : ℝ) + α * p)) *
          ENNReal.ofReal (|u w - u v| ^ p / euclideanNorm (w - v) ^ ((d : ℝ) + α * p)) :=
          (setLIntegral_le_lintegral _ _).trans
            (lintegral_mono fun w => setLIntegral_le_lintegral _ _)
      _ = _ := by simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; rfl
  have h4 : (ENNReal.ofReal ((2 * ρ) ^ ((d : ℝ) + α * p)) * I) ^ (1 / p) =
      ENNReal.ofReal ((2 * ρ) ^ (((d : ℝ) + α * p) / p)) * I ^ (1 / p) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), mul_one_div]
  have hV : volume (ball z ρ) = ENNReal.ofReal (ρ ^ d * ω) := by
    rw [volume_ball_morrey z hρ, ENNReal.ofReal_mul (by positivity), hω,
      ENNReal.ofReal_toReal (volume_ball_ne_top' 0 1)]
  have hq0 : 0 ≤ 1 - 1 / p := by rw [sub_nonneg, div_le_one hp0]; exact hp1.le
  calc _ ≤ (volume (ball z ρ))⁻¹ * ((volume (ball z ρ))⁻¹ *
        (ENNReal.ofReal ((2 * ρ) ^ (((d : ℝ) + α * p) / p)) * I ^ (1 / p) *
          (volume (ball z ρ) * volume (ball z ρ)) ^ (1 - 1 / p))) := by
        gcongr
        exact hH.trans (by rw [← h4]; gcongr)
    _ = ENNReal.ofReal ((ρ ^ d * ω)⁻¹ * ((ρ ^ d * ω)⁻¹ * ((2 * ρ) ^ (((d : ℝ) + α * p) / p) *
          (ρ ^ d * ω * (ρ ^ d * ω)) ^ (1 - 1 / p)))) * I ^ (1 / p) := by
        rw [hV, ← ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0,
          ← ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        ring
    _ = _ := by
        rw [doubleAvg_exponent hp0 hρ hω0, hsemi, ENNReal.ofReal_mul (by positivity),
          show ∀ x y : ℝ≥0∞, x * a⁻¹ * y * (a * I ^ (1 / p)) = x * y * (a⁻¹ * a) * I ^ (1 / p)
            from fun x y => by ring, ENNReal.inv_mul_cancel ha0 hat, mul_one]

/-- The average `⨍_{B_ρ(x)} |u − u(x)|`. -/
private def ballDev (u : Vec d → ℝ) (x : Vec d) (ρ : ℝ) : ℝ≥0∞ :=
  (volume (ball x ρ))⁻¹ * ∫⁻ w in ball x ρ, ‖u w - u x‖ₑ

/-- One step of the chain: `⨍_{B_ρ(x)} |u − u(x)| ≤ ⨍_{B_{ρ/2}(x)} |u − u(x)| +
2^d ⨍_{B_ρ(x)} ⨍_{B_ρ(x)} |u(v) − u(w)|`. -/
private theorem ballDev_le_half {u : Vec d → ℝ} (hu : Measurable u) (x : Vec d) {ρ : ℝ}
    (hρ : 0 < ρ) : ballDev u x ρ ≤ ballDev u x (ρ / 2) + ENNReal.ofReal (2 ^ d) *
      ((volume (ball x ρ))⁻¹ * ((volume (ball x ρ))⁻¹ *
        ∫⁻ w in ball x ρ, ∫⁻ v in ball x ρ, ‖u v - u w‖ₑ)) := by
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have hsub : ball x (ρ / 2) ⊆ ball x ρ := fun v (hv : euclideanNorm (v - x) < ρ / 2) =>
    show euclideanNorm (v - x) < ρ from hv.trans (half_lt_self hρ)
  have h0 := volume_ball_ne_zero' x hρ
  calc ballDev u x ρ ≤ (volume (ball x ρ))⁻¹ * ∫⁻ w in ball x ρ, (ENNReal.ofReal (2 ^ d) *
        ((volume (ball x ρ))⁻¹ * ∫⁻ v in ball x ρ, ‖u v - u w‖ₑ) + ballDev u x (ρ / 2)) := by
        refine mul_le_mul' le_rfl (lintegral_mono fun w => ?_)
        refine (enorm_sub_le_ballAvg (u w) (u x) u x hρ2).trans ?_
        rw [lintegral_add_left (hu.sub_const _).enorm, mul_add]
        have h := ballAvg_le_of_subset hρ2 hρ hsub (fun v => ‖u v - u w‖ₑ)
        rw [show ρ / (ρ / 2) = 2 by field_simp] at h
        exact add_le_add h le_rfl
    _ = _ := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr h0), mul_add,
          show ∀ c : ℝ≥0∞, (volume (ball x ρ))⁻¹ * (c * volume (ball x ρ)) = c from fun c => by
            rw [mul_comm c, ← mul_assoc, ENNReal.inv_mul_cancel h0 (volume_ball_ne_top' x ρ),
              one_mul]]
        ring

/-- **The chain of averages** at a Lebesgue point `x`: `⨍_{B_ρ(x)} |u − u(x)| ≤
K ρ^{α − d/p} [u]_{W^{α,p}(ℝ^d)}`, with `K` chosen before `u`. -/
private theorem exists_ballDev_le {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp1 : 1 < p)
    (hs : 0 < α - d / p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ u : Vec d → ℝ, Measurable u → ∀ x : Vec d,
      Tendsto (ballDev u x) (𝓝[>] 0) (𝓝 0) → ∀ {ρ : ℝ}, 0 < ρ →
        ballDev u x ρ ≤ K * ENNReal.ofReal (ρ ^ (α - d / p)) *
          fractionalSeminormOn α (ENNReal.ofReal p) univ u := by
  obtain ⟨K1, hK1, hA⟩ := exists_ballDoubleAvg_le (d := d) hα0 hα1 hp1
  set q : ℝ≥0∞ := ENNReal.ofReal ((2 : ℝ) ^ (α - d / p))⁻¹ with hq
  have hq1 : q < 1 :=
    ENNReal.ofReal_lt_one.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two hs))
  refine ⟨ENNReal.ofReal (2 ^ d) * K1 * (1 - q)⁻¹, ENNReal.mul_ne_top (ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top hK1) (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hq1).ne'),
    fun u hu x hx ρ hρ => ?_⟩
  set S := fractionalSeminormOn α (ENNReal.ofReal p) univ u
  set T := ENNReal.ofReal (2 ^ d) * K1 * ENNReal.ofReal (ρ ^ (α - d / p)) * S
  have hpow : ∀ n : ℕ, ENNReal.ofReal ((ρ / 2 ^ n) ^ (α - d / p)) =
      ENNReal.ofReal (ρ ^ (α - d / p)) * q ^ n := fun n => by
    rw [hq, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      Real.div_rpow hρ.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_comm (n : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast, inv_pow, div_eq_mul_inv]
  have hn : ∀ n : ℕ, ballDev u x ρ ≤ ballDev u x (ρ / 2 ^ n) +
      T * ∑ k ∈ Finset.range n, q ^ k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := (ballDev_le_half hu x (by positivity : 0 < ρ / 2 ^ n)).trans
        (add_le_add le_rfl (mul_le_mul' le_rfl (hA u hu x (by positivity : 0 < ρ / 2 ^ n))))
      rw [hpow, div_div, ← pow_succ] at h
      calc _ ≤ _ := ih.trans (add_le_add h le_rfl)
        _ = _ := by rw [Finset.sum_range_succ]; ring
  have hlim : Tendsto (fun n : ℕ => ballDev u x (ρ / 2 ^ n)) atTop (𝓝 0) :=
    hx.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two),
      Eventually.of_forall fun n => mem_Ioi.mpr (by positivity)⟩)
  calc ballDev u x ρ ≤ 0 + T * (1 - q)⁻¹ := ge_of_tendsto' (hlim.add tendsto_const_nhds)
        fun n => (hn n).trans (add_le_add le_rfl (mul_le_mul' le_rfl
          ((ENNReal.sum_le_tsum _).trans (ENNReal.tsum_geometric q).le)))
    _ = _ := by ring

/-- Lebesgue points: for locally integrable `u`, `⨍_{B_ρ(x)} |u − u(x)| → 0` at a.e. `x`. -/
private theorem ae_tendsto_ballDev {u : Vec d → ℝ} (hu : LocallyIntegrable u volume) :
    ∀ᵐ x ∂volume, Tendsto (ballDev u x) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [ae_tendsto_ballAverage_abs_sub hu] with x hx
  have h := ENNReal.tendsto_ofReal hx
  rw [ENNReal.ofReal_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall x ρ)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hint : IntegrableOn (fun y => |u y - u x|) (ball x ρ) := IntegrableOn.mono_set
    (((hu.integrableOn_isCompact (isCompact_closedBall x ρ)).sub (integrable_const (u x))).abs)
    (ball_subset_metric_closedBall x ρ)
  rw [setAverage_eq, smul_eq_mul, ENNReal.ofReal_mul (inv_nonneg.mpr measureReal_nonneg),
    ENNReal.ofReal_inv_of_pos (volume_real_ball_pos x hρ), measureReal_def,
    ENNReal.ofReal_toReal (volume_ball_ne_top' x ρ),
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y => abs_nonneg _)]
  simp only [ballDev, Real.enorm_eq_ofReal_abs]

/-- **Proposition B.13 on `ℝ^d` with the norm, `q = ∞`** (fractional Morrey embedding). For
`0 < β < α < 1`, `1 < p < ∞` and `β ≤ α − d/p` there is `C(α, β, p, d)` with
`[u]_{W^{β,∞}(ℝ^d)} ≤ C (‖u‖_{L^p(ℝ^d)} + [u]_{W^{α,p}(ℝ^d)})` for every measurable `u`. -/
def proposition_B_13_whole_space_top_statement : Prop :=
  ∀ {d : ℕ} {α β p : ℝ} (_hβ0 : 0 < β) (_hβα : β < α) (_hα1 : α < 1) (_hp1 : 1 < p)
    (_hβ : β ≤ α - d / p),
    ∃ C : ℝ, 0 < C ∧ ∀ u : Vec d → ℝ, Measurable u →
      fractionalSeminormOn β ⊤ (univ : Set (Vec d)) u ≤
        ENNReal.ofReal C * (eLpNorm u (ENNReal.ofReal p) volume +
          fractionalSeminormOn α (ENNReal.ofReal p) (univ : Set (Vec d)) u)

/-- Proposition B.13 on `ℝ^d`, `q = ∞`. No printed proof (citation [1, Theorem 7.58]); standard
argument, reconstructed (see the module docstring). -/
theorem proposition_B_13_whole_space_top : proposition_B_13_whole_space_top_statement := by
  intro d α β p hβ0 hβα hα1 hp1 hβ
  have hp0 : 0 < p := by linarith
  have hs : 0 < α - d / p := hβ0.trans_le hβ
  obtain ⟨K, hK, hC⟩ := exists_ballDev_le (d := d) (hβ0.trans hβα) hα1 hp1 hs
  set ω := volume (ball (0 : Vec d) 1)
  have hω0 : ω ≠ 0 := volume_ball_ne_zero' 0 one_pos
  set A := K * ENNReal.ofReal (3 ^ (α - d / p)) * (1 + ENNReal.ofReal ((3 / 2) ^ d))
  set M := A + 2 * K + 2 * (ω⁻¹ * ω ^ (1 - 1 / p))
  have hM : M ≠ ⊤ := by
    simp [M, A, hK, hω0, ENNReal.mul_eq_top, volume_ball_ne_top' (0 : Vec d) 1, ω]
  refine ⟨M.toReal + 1, by positivity, fun u hu => ?_⟩
  set N := eLpNorm u (ENNReal.ofReal p) volume
  set S := fractionalSeminormOn α (ENNReal.ofReal p) univ u
  by_cases hN : N = ⊤
  · rw [hN, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  have hL := ae_tendsto_ballDev (MemLp.locallyIntegrable (show MemLp u (ENNReal.ofReal p) volume
    from lt_top_iff_ne_top.mpr hN) (ENNReal.one_le_ofReal.mpr hp1.le))
  have hbig : ∀ x, Tendsto (ballDev u x) (𝓝[>] 0) (𝓝 0) →
      ‖u x‖ₑ ≤ K * S + ω⁻¹ * ω ^ (1 - 1 / p) * N := fun x hx => by
    have hV : volume (ball x 1) = ω := by rw [volume_ball_morrey x one_pos]; simp [ω]
    have h1 := enorm_sub_le_ballAvg (u x) 0 u x one_pos
    rw [lintegral_add_left (hu.sub_const _).enorm, mul_add] at h1
    simp only [sub_zero] at h1
    refine h1.trans (add_le_add (by simpa [ballDev] using hC u hu x hx one_pos) ?_)
    rw [hV, ← eLpNorm_one_eq_lintegral_enorm hu.aestronglyMeasurable, mul_assoc]
    refine mul_le_mul' le_rfl ((eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (ENNReal.one_le_ofReal.mpr hp1.le) hu.aestronglyMeasurable).trans ?_)
    rw [Measure.restrict_apply_univ, hV, mul_comm]
    simp only [ENNReal.toReal_one, ENNReal.toReal_ofReal hp0.le, div_one]
    exact mul_le_mul' le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hpair : ∀ x y, Tendsto (ballDev u x) (𝓝[>] 0) (𝓝 0) →
      Tendsto (ballDev u y) (𝓝[>] 0) (𝓝 0) →
      ENNReal.ofReal (|u x - u y| / euclideanNorm (x - y) ^ β) ≤ M * (N + S) := by
    intro x y hx hy
    rcases eq_or_ne x y with rfl | hxy
    · simp
    have hr := euclideanNorm_sub_pos_morrey hxy
    rw [ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hr _), ← Real.enorm_eq_ofReal_abs]
    apply ENNReal.div_le_of_le_mul
    set r := euclideanNorm (x - y) with hrdef
    rcases le_or_gt r 1 with hr1 | hr1
    · have hsub : ball x (2 * r) ⊆ ball y (3 * r) :=
        fun v (hv : euclideanNorm (v - x) < _) => show euclideanNorm (v - y) < _ by
          linarith [euclideanNorm_sub_le_sub_add v y x]
      have h1 := enorm_sub_le_ballAvg (u x) (u y) u x (by positivity : 0 < 2 * r)
      rw [lintegral_add_left (hu.sub_const _).enorm, mul_add] at h1
      have h2 := ballAvg_le_of_subset (by positivity) (by positivity) hsub (fun v => ‖u v - u y‖ₑ)
      rw [show 3 * r / (2 * r) = 3 / 2 by field_simp] at h2
      have h5 : ∀ c, 0 < c → c ≤ 3 → ENNReal.ofReal ((c * r) ^ (α - d / p)) ≤
          ENNReal.ofReal (3 ^ (α - d / p)) * ENNReal.ofReal (r ^ β) := by
        intro c hc0 hc3
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (mul_pos hc0 hr).le
          (show c * r ≤ 3 * r by nlinarith) hs.le).trans ?_)
        rw [Real.mul_rpow (by norm_num) hr.le]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 hβ)
          (by positivity)
      have hx' := (hC u hu x hx (by positivity : 0 < 2 * r)).trans
        (mul_le_mul' (mul_le_mul' le_rfl (h5 2 (by norm_num) (by norm_num))) le_rfl)
      have hy' := (hC u hu y hy (by positivity : 0 < 3 * r)).trans
        (mul_le_mul' (mul_le_mul' le_rfl (h5 3 (by norm_num) le_rfl)) le_rfl)
      calc _ ≤ ballDev u x (2 * r) + ENNReal.ofReal ((3 / 2) ^ d) * ballDev u y (3 * r) :=
            h1.trans (add_le_add le_rfl h2)
        _ ≤ A * S * ENNReal.ofReal (r ^ β) :=
            (add_le_add hx' (mul_le_mul' le_rfl hy')).trans (le_of_eq (by ring))
        _ ≤ _ := by gcongr; exacts [le_add_right (le_add_right le_rfl), le_add_self]
    · calc _ ≤ (K * S + ω⁻¹ * ω ^ (1 - 1 / p) * N) + (K * S + ω⁻¹ * ω ^ (1 - 1 / p) * N) :=
            enorm_sub_le.trans (add_le_add (hbig x hx) (hbig y hy))
        _ = 2 * K * S + 2 * (ω⁻¹ * ω ^ (1 - 1 / p)) * N := by ring
        _ ≤ M * S + M * N := by
            gcongr
            exacts [le_add_right le_add_self, le_add_self]
        _ ≤ _ := by
            rw [← mul_add, add_comm S]
            exact le_mul_of_one_le_right zero_le
              (ENNReal.one_le_ofReal.mpr (Real.one_le_rpow hr1.le hβ0.le))
  calc fractionalSeminormOn β ⊤ univ u ≤ M * (N + S) := by
        simp only [fractionalSeminormOn, ↓reduceIte, Measure.restrict_univ]
        refine essSup_le_of_ae_le _ ?_
        filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).ae hL,
          (Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).ae hL] with q h1 h2
          using hpair q.1 q.2 h1 h2
    _ ≤ _ := mul_le_mul' ((ENNReal.ofReal_toReal hM).symm.le.trans
        (ENNReal.ofReal_le_ofReal (by linarith))) le_rfl

end QSH
