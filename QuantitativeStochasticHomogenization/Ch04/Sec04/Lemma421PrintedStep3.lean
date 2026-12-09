import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421Printed
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma419
import QuantitativeStochasticHomogenization.AppD.MaximalFunction

/-!
# Lemma 4.21 by the printed route: Step 3

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.4, proof of Lemma 4.21 (pp. 159-160), Step 3, the claim (4.99): the bound (4.94) on
the objective `I[w_j - v_j]` is upgraded to the strong bound `‖w_j - v_j‖_{L̲²(B_S)} ≤ O C S^{1-α}`
by the regularity theory and Lemma 4.20.

As printed:
* Theorem 3.8 (iii) at order `m` gives `ũ_j ∈ A_m` with (4.100),
  `‖w_j - ũ_j‖_{L̲²(B_t)} ≤ C (t/T)^{m+1} ‖w_j - (w_j)_{B_T}‖_{L̲²(B_T)} ≤ C (t/T)^{m+1} T` for
  `t ∈ [S, T]`;
* with Jensen's inequality and the layer-cake formula (4.90), `I[w_j - ũ_j] ≤ C (S/T)^{2m} S²`
  (`objective_le_of_estimate_4_100`);
* the triangle inequality with (4.94) bounds `I[ũ_j - v_j]`, Lemma 4.20 applies to
  `ũ_j - v_j ∈ A_m`, and the triangle inequality with (4.100) gives (4.99).

Conventions, as in Step 1 (`estimate_4_93`): `Φ_{y,σS} ∗ h = heatSmooth ((σS)²) h y`, the objective
`I[f]` is `|B_{S/θ}(z)|⁻¹ ∫_{B_{S/θ}(z)} |Φ_{σS} ∗ (f 1_{B_T(z)})|²`, the squared normalized norms
`‖f‖²_{L̲²(B_t)}` are written `t^{-d} ∫_{B_t} f²` (the factor `|B_1|` is part of the constants),
and the integrals are lower Lebesgue integrals, so that no integrability is assumed where none is
used.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The Gaussian moments -/

/-- The Gaussian moment `∫_0^∞ t^n e^{-t²/4} dt`. -/
def gaussMoment421 (n : ℕ) : ℝ := ∫ t in Ioi (0 : ℝ), t ^ (n : ℝ) * Real.exp (-(1 / 4) * t ^ 2)

theorem gaussMoment421_nonneg (n : ℕ) : 0 ≤ gaussMoment421 n :=
  setIntegral_nonneg measurableSet_Ioi fun t ht =>
    mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le

/-- `∫_1^∞ t^n e^{-t²/4} dt ≤ ∫_0^∞ t^n e^{-t²/4} dt < ∞`. -/
theorem lintegral_Ioi_one_pow_mul_exp_le (n : ℕ) :
    ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ n * Real.exp (-t ^ 2 / 4)) ≤
      ENNReal.ofReal (gaussMoment421 n) := by
  have hint := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num) (s := (n : ℝ))
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  calc ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ n * Real.exp (-t ^ 2 / 4))
      ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ n * Real.exp (-t ^ 2 / 4)) :=
        lintegral_mono_set (Ioi_subset_Ioi zero_le_one)
    _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (n : ℝ) * Real.exp (-(1 / 4) * t ^ 2)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        rw [Real.rpow_natCast]
        congr 3
        ring
    _ = ENNReal.ofReal (gaussMoment421 n) := by
        refine (ofReal_integral_eq_lintegral_ofReal hint ?_).symm
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le

/-! ## The layer-cake chain of Step 3 -/

/-- The algebra of the layer-cake chain: with `ρ = σS` and `a = tσ + θ⁻¹`,
`t^{d+1} e (tρ)^{-d} (aS)^d (K (aS/T)^{m+1} T)² = t e σ^{-d} a^{d+2m+2} K² (S/T)^{2m} S²`. -/
private theorem layerCake_algebra {t σ S T K a e : ℝ} (ht : 0 < t) (hσ : 0 < σ) (hS : 0 < S)
    (hT : 0 < T) (m : ℕ) :
    t ^ (d + 1) * e * (t * (σ * S)) ^ (-(d : ℝ)) *
        ((a * S) ^ d * (K * (a * S / T) ^ (m + 1) * T) ^ 2) =
      t * e * σ⁻¹ ^ d * a ^ (d + 2 * m + 2) * (K ^ 2 * (S / T) ^ (2 * m) * S ^ 2) := by
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  field_simp
  ring

/-- **Step 3 of the proof of Lemma 4.21, the layer-cake chain after (4.100)**: if
`‖f‖²_{L̲²(B_t(z))} ≤ (K (t/T)^{m+1} T)²` for every `t ∈ [S, T]` (this is (4.100) for
`f = w_j - ũ_j`), then `I[f] ≤ C K² (S/T)^{2m} S²`, with `C(d, m, σ, θ)`.

Proof as printed: Jensen's inequality and the layer-cake formula (4.90) bound
`|Φ_{y,σS} ∗ (f 1_{B_T})|²` by `C ∫_1^∞ t^{d+1} e^{-t²/4} ‖f 1_{B_T}‖²_{L̲²(B_{tσS}(y))} dt`; for
`y ∈ B_{S/θ}`, `B_{tσS}(y) ∩ B_T ⊆ B_{(tσ + θ⁻¹)S ∧ T}`, where (4.100) applies (the radius is at
least `S` since `θ ≤ 1`); finally `(tσ + θ⁻¹) ≤ (σ + θ⁻¹) t` for `t ≥ 1` and the Gaussian moments
are finite. -/
theorem objective_le_of_estimate_4_100 {σ θ : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (S T K : ℝ), 0 < S → S ≤ T → ∀ f : Vec d → ℝ,
      AEStronglyMeasurable f volume →
      (∀ t, S ≤ t → t ≤ T → ∫⁻ x in ball z t, ENNReal.ofReal (f x ^ 2) ≤
        ENNReal.ofReal (t ^ d * (K * (t / T) ^ (m + 1) * T) ^ 2)) →
      (volume (ball z (S / θ)))⁻¹ * ∫⁻ y in ball z (S / θ),
          ENNReal.ofReal (heatSmooth ((σ * S) ^ 2) ((ball z T).indicator f) y ^ 2) ≤
        ENNReal.ofReal (C * (K ^ 2 * (S / T) ^ (2 * m) * S ^ 2)) := by
  set κ : ℝ := σ + θ⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  set N : ℕ := d + 2 * m + 2 with hN
  set c₀ : ℝ := 2 * (4 * Real.pi) ^ (-(d : ℝ) / 2) with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  set G : ℝ := gaussMoment421 (N + 1) with hG
  have hG0 : 0 ≤ G := gaussMoment421_nonneg _
  set C' : ℝ := c₀ * (σ⁻¹ ^ d * κ ^ N * G) with hC'
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨C' + 1, by positivity, fun z S T K hS hST f hf h4100 => ?_⟩
  have hT : 0 < T := lt_of_lt_of_le hS hST
  set ρ : ℝ := σ * S with hρ
  have hρ0 : 0 < ρ := mul_pos hσ hS
  set W : ℝ := K ^ 2 * (S / T) ^ (2 * m) * S ^ 2 with hW
  have hW0 : 0 ≤ W := by positivity
  set g : Vec d → ℝ := (ball z T).indicator f with hg
  have hgm : AEStronglyMeasurable g volume := hf.indicator (measurableSet_ball' z T)
  -- the pointwise bound, uniformly in `y ∈ B_{S/θ}`
  have hpt : ∀ y ∈ ball z (S / θ), ENNReal.ofReal (heatSmooth (ρ ^ 2) g y ^ 2) ≤
      ENNReal.ofReal c₀ * (ENNReal.ofReal (σ⁻¹ ^ d * κ ^ N * W) *
        ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (N + 1) * Real.exp (-t ^ 2 / 4))) := by
    intro y hy
    have hy' : euclideanNorm (y - z) < S / θ := hy
    refine (ofReal_heatSmooth_sq_le_lintegral (pow_pos hρ0 2) hgm y).trans ?_
    refine (lintegral_heatKernel_mul_le_layerCake hρ0 y
      ((hgm.aemeasurable.pow_const 2).ennreal_ofReal)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht1
    set a : ℝ := t * σ + θ⁻¹ with ha
    have hθinv : 1 ≤ θ⁻¹ := one_le_inv_iff₀.mpr ⟨hθ, hθ1⟩
    have ha1 : 1 ≤ a := by
      have : 0 ≤ t * σ := by positivity
      linarith
    have ha0 : 0 < a := by linarith
    have haκ : a ≤ κ * t := by
      have : θ⁻¹ ≤ θ⁻¹ * t := le_mul_of_one_le_right (by positivity) ht1.le
      rw [hκ, ha]
      nlinarith
    set τ : ℝ := min (a * S) T with hτ
    have hSτ : S ≤ τ := le_min (le_mul_of_one_le_left hS.le ha1) hST
    have hτT : τ ≤ T := min_le_right _ _
    have hτa : τ ≤ a * S := min_le_left _ _
    have hτ0 : 0 ≤ τ := hS.le.trans hSτ
    -- `B_{tρ}(y) ∩ B_T ⊆ B_τ(z)`
    have hball : ∫⁻ x in ball y (t * ρ), ENNReal.ofReal (g x ^ 2) ≤
        ∫⁻ x in ball z τ, ENNReal.ofReal (f x ^ 2) := by
      rw [← lintegral_indicator (measurableSet_ball' _ _),
        ← lintegral_indicator (measurableSet_ball' _ _)]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ ball y (t * ρ)
      · rw [indicator_of_mem hx]
        by_cases hxT : x ∈ ball z T
        · have hxτ : x ∈ ball z τ := by
            have hx' : euclideanNorm (x - y) < t * ρ := hx
            have hxT' : euclideanNorm (x - z) < T := hxT
            have htri := euclideanNorm_le_add_euclideanNorm_sub (x - z) (x - y)
            rw [show x - z - (x - y) = y - z by abel] at htri
            have hS' : S / θ = θ⁻¹ * S := by rw [div_eq_inv_mul]
            show euclideanNorm (x - z) < τ
            refine lt_min ?_ hxT'
            rw [ha, hρ] at *
            nlinarith
          rw [indicator_of_mem hxτ, hg, indicator_of_mem hxT]
        · rw [hg, indicator_of_notMem hxT]
          simp
      · rw [indicator_of_notMem hx]
        exact zero_le
    have hB := h4100 τ hSτ hτT
    have hmono : τ ^ d * (K * (τ / T) ^ (m + 1) * T) ^ 2 ≤
        (a * S) ^ d * (K * (a * S / T) ^ (m + 1) * T) ^ 2 := by
      have e1 : ∀ x : ℝ, (K * (x / T) ^ (m + 1) * T) ^ 2 = K ^ 2 * ((x / T) ^ (m + 1)) ^ 2 * T ^ 2 :=
        fun x => by ring
      rw [e1, e1]
      gcongr
    have hfac : 0 ≤ t ^ (d + 1) * Real.exp (-t ^ 2 / 4) * (t * ρ) ^ (-(d : ℝ)) := by positivity
    calc ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / 4) * (t * ρ) ^ (-(d : ℝ))) *
          ∫⁻ x in ball y (t * ρ), ENNReal.ofReal (g x ^ 2)
        ≤ ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / 4) * (t * ρ) ^ (-(d : ℝ))) *
            ENNReal.ofReal ((a * S) ^ d * (K * (a * S / T) ^ (m + 1) * T) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (hball.trans (hB.trans (ENNReal.ofReal_le_ofReal hmono))) zero_le
      _ = ENNReal.ofReal (t * Real.exp (-t ^ 2 / 4) * σ⁻¹ ^ d * a ^ N * W) := by
          rw [← ENNReal.ofReal_mul hfac, hρ, layerCake_algebra ht0 hσ hS hT m]
      _ ≤ ENNReal.ofReal (σ⁻¹ ^ d * κ ^ N * W) *
            ENNReal.ofReal (t ^ (N + 1) * Real.exp (-t ^ 2 / 4)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have haN : a ^ N ≤ κ ^ N * t ^ N := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ ha0.le haκ N
          have e2 : t * Real.exp (-t ^ 2 / 4) * σ⁻¹ ^ d * a ^ N * W =
              (t * Real.exp (-t ^ 2 / 4) * σ⁻¹ ^ d * W) * a ^ N := by ring
          have e3 : σ⁻¹ ^ d * κ ^ N * W * (t ^ (N + 1) * Real.exp (-t ^ 2 / 4)) =
              (t * Real.exp (-t ^ 2 / 4) * σ⁻¹ ^ d * W) * (κ ^ N * t ^ N) := by ring
          rw [e2, e3]
          exact mul_le_mul_of_nonneg_left haN (by positivity)
  -- the average over `B_{S/θ}`
  have hvol0 : volume (ball z (S / θ)) ≠ 0 := volume_ball_ne_zero' z (by positivity)
  have hvoltop : volume (ball z (S / θ)) ≠ ⊤ := volume_ball_ne_top' z _
  calc (volume (ball z (S / θ)))⁻¹ * ∫⁻ y in ball z (S / θ),
        ENNReal.ofReal (heatSmooth ((σ * S) ^ 2) ((ball z T).indicator f) y ^ 2)
      ≤ (volume (ball z (S / θ)))⁻¹ * ∫⁻ _ in ball z (S / θ),
          ENNReal.ofReal c₀ * (ENNReal.ofReal (σ⁻¹ ^ d * κ ^ N * W) *
            ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (N + 1) * Real.exp (-t ^ 2 / 4))) :=
        mul_le_mul_of_nonneg_left (setLIntegral_mono' (measurableSet_ball' _ _) hpt) zero_le
    _ = ENNReal.ofReal c₀ * (ENNReal.ofReal (σ⁻¹ ^ d * κ ^ N * W) *
          ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ (N + 1) * Real.exp (-t ^ 2 / 4))) := by
        rw [setLIntegral_const, mul_left_comm, ENNReal.inv_mul_cancel hvol0 hvoltop, mul_one]
    _ ≤ ENNReal.ofReal c₀ * (ENNReal.ofReal (σ⁻¹ ^ d * κ ^ N * W) * ENNReal.ofReal G) := by
        gcongr
        exact lintegral_Ioi_one_pow_mul_exp_le _
    _ = ENNReal.ofReal (C' * W) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc₀0, hC']
        congr 1
        ring
    _ ≤ ENNReal.ofReal ((C' + 1) * W) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hW0)

/-! ## The transfer by Lemma 4.20, (4.99) -/

/-- `∫_{B_r} v² ≤ e r^d ∫ Ψ_r v²`: `Ψ_r ≥ e^{-1} r^{-d}` on `B_r`. -/
private theorem ballMass_le_expMask_s3 {r : ℝ} (hr : 0 < r) (v : Vec d → ℝ) :
    ∫⁻ y in ball 0 r, ENNReal.ofReal (v y ^ 2) ≤
      ENNReal.ofReal (Real.exp 1 * r ^ (d : ℝ)) *
        ∫⁻ y, ENNReal.ofReal (expMask d r y * v y ^ 2) := by
  calc ∫⁻ y in ball 0 r, ENNReal.ofReal (v y ^ 2)
      ≤ ∫⁻ y in ball 0 r, ENNReal.ofReal (Real.exp 1 * r ^ (d : ℝ)) *
          ENNReal.ofReal (expMask d r y * v y ^ 2) := by
        refine setLIntegral_mono' (measurableSet_ball' 0 r) fun y hy => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hy' : euclideanNorm y < r := mem_ball_zero_iff'.mp hy
        have h1 : 1 ≤ Real.exp 1 * r ^ (d : ℝ) * expMask d r y := by
          unfold expMask
          rw [show Real.exp 1 * r ^ (d : ℝ) * (r ^ (-(d : ℝ)) * Real.exp (-euclideanNorm y / r)) =
              Real.exp (1 + -euclideanNorm y / r) * (r ^ (d : ℝ) * r ^ (-(d : ℝ))) by
                rw [Real.exp_add]; ring,
            ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, mul_one]
          refine Real.one_le_exp ?_
          rw [neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_one hr]
          exact hy'.le
        calc v y ^ 2 = 1 * v y ^ 2 := (one_mul _).symm
          _ ≤ Real.exp 1 * r ^ (d : ℝ) * expMask d r y * v y ^ 2 := by gcongr
          _ = _ := by ring
    _ ≤ ∫⁻ y, ENNReal.ofReal (Real.exp 1 * r ^ (d : ℝ)) *
          ENNReal.ofReal (expMask d r y * v y ^ 2) := setLIntegral_le_lintegral _ _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- A function in `L²(B_T)`, extended by zero, is in `L²(Ψ_R)`. -/
private theorem lintegral_expMask_indicator_lt_top {R T : ℝ} (hR : 0 < R) (z : Vec d)
    {h : Vec d → ℝ} (hh : ∫⁻ x in ball z T, ENNReal.ofReal (h x ^ 2) < ⊤) :
    ∫⁻ y, ENNReal.ofReal (expMask d R y * (ball z T).indicator h y ^ 2) < ⊤ := by
  calc ∫⁻ y, ENNReal.ofReal (expMask d R y * (ball z T).indicator h y ^ 2)
      ≤ ∫⁻ y, ENNReal.ofReal (R ^ (-(d : ℝ))) *
          (ball z T).indicator (fun x => ENNReal.ofReal (h x ^ 2)) y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ ball z T
        · rw [indicator_of_mem hy, indicator_of_mem hy, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
          unfold expMask
          refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
          have : 0 ≤ euclideanNorm y / R := div_nonneg (euclideanNorm_nonneg _) hR.le
          rw [neg_div]
          linarith
        · rw [indicator_of_notMem hy, indicator_of_notMem hy]
          simp
    _ = ENNReal.ofReal (R ^ (-(d : ℝ))) * ∫⁻ x in ball z T, ENNReal.ofReal (h x ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_indicator (measurableSet_ball' z T)]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh

private theorem eLpNorm_two_eq_lintegral_s3 (μ : Measure (Vec d)) {h : Vec d → ℝ}
    (hh : AEStronglyMeasurable h μ) :
    eLpNorm h 2 μ = (∫⁻ y, ENNReal.ofReal (h y ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hh,
    ENNReal.toReal_ofNat]
  congr 1
  refine lintegral_congr fun y => ?_
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two,
    Real.rpow_two, sq_abs]

private theorem stronglyMeasurable_heatSmooth_s3 {t : ℝ} {h : Vec d → ℝ}
    (hh : AEStronglyMeasurable h volume) : StronglyMeasurable (heatSmooth t h) := by
  have e : heatSmooth t h = heatSmooth t (hh.mk h) := by
    funext x
    rw [heatSmooth_eq_integral_kernel_sub, heatSmooth_eq_integral_kernel_sub]
    exact integral_congr_ae (hh.ae_eq_mk.mono fun y hy => by simp only [hy])
  rw [e]
  exact stronglyMeasurable_heatSmooth hh.stronglyMeasurable_mk.measurable t

/-- `(ofReal x)^{1/2} = ofReal √x`. -/
private theorem ofReal_rpow_half (x : ℝ) :
    ENNReal.ofReal x ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt x) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num), Real.sqrt_eq_rpow]
  · rw [ENNReal.ofReal_of_nonpos hx.le, Real.sqrt_eq_zero'.mpr hx.le, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos (by norm_num)]

/-- `X ≤ (ofReal y)` from `X^{1/2} ≤ ofReal √y`, `y ≥ 0`. -/
private theorem le_of_rpow_half_le {X : ℝ≥0∞} {y : ℝ} (hy : 0 ≤ y)
    (h : X ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt y)) : X ≤ ENNReal.ofReal y := by
  have h2 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
    Real.sq_sqrt hy] at h2
  exact h2

/-- **Step 3 of the proof of Lemma 4.21, (4.99)**, deterministic form, at the origin (where
Lemma 4.20 is stated). Let `σ, θ ∈ (0, 1]` and `m ∈ ℕ`. There are `C(d, m, σ, θ)` and the
constant `c(d, σ, θ)` of (4.93) such that, for `0 < S ≤ T`, functions `w = w_j`, `ũ = ũ_j`,
`v = v_j` in `L²(B_T)` and numbers `K, B, E, C₂ ≥ 0`:
* (4.100): `‖w - ũ‖²_{L̲²(B_t)} ≤ (K (t/T)^{m+1} T)²` for `t ∈ [S, T]`;
* (4.94): `I[w - v] ≤ B`;
* (4.73) (Lemma 4.20 at `r = S`, for `ũ - v ∈ A_m`):
  `‖ũ - v‖²_{L²(Ψ_S)} ≤ C₂ S^{-d} ∫_{B_{S/θ}} |Φ_{σS} ∗ (ũ - v)|² < ∞`;
* the remainder of (4.93) for `ũ - v`: `∫_{T/S}^∞ t^{d+1} e^{-t²/c} ‖ũ - v‖²_{L̲²(B_{tS})} dt ≤ E`;

then `‖w - v‖²_{L̲²(B_S)} ≤ C (1 + C₂) (B + K² (S/T)^{2m} S² + E)`, written
`∫_{B_S} (w - v)² ≤ C (1 + C₂) S^d (B + K² (S/T)^{2m} S² + E)`.

Proof as printed: by (4.100) and the layer-cake chain, `I[w - ũ] ≤ C K² (S/T)^{2m} S²`
(`objective_le_of_estimate_4_100`); the triangle inequality with (4.94) bounds `I[ũ - v]`;
Lemma 4.20 bounds `‖ũ - v‖_{L²(B_S)}` by the objective of `ũ - v`; the triangle inequality with
(4.100) at `t = S` gives (4.99). FILL: Lemma 4.20 bounds `‖ũ - v‖_{L²(Ψ_S)}` by the average of
`|Φ_{σS} ∗ (ũ - v)|²` without the localization `1_{B_T}` of `I`; the passage between the two is
(4.93) of Step 1 applied to `ũ - v`, whose remainder is the hypothesis `E`. The print writes
`I[ũ_j - v_j]` for both. -/
theorem estimate_4_99_of_steps {σ θ : ℝ} (hσ : 0 < σ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (m : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (S T K B E C₂ : ℝ), 0 < S → S ≤ T → 0 ≤ B → 0 ≤ E →
      0 ≤ C₂ → ∀ w u v : Vec d → ℝ, AEStronglyMeasurable w volume →
      AEStronglyMeasurable u volume → AEStronglyMeasurable v volume →
      ∫⁻ x in ball 0 T, ENNReal.ofReal (w x ^ 2) < ⊤ →
      ∫⁻ x in ball 0 T, ENNReal.ofReal (u x ^ 2) < ⊤ →
      ∫⁻ x in ball 0 T, ENNReal.ofReal (v x ^ 2) < ⊤ →
      -- (4.100)
      (∀ t, S ≤ t → t ≤ T → ∫⁻ x in ball 0 t, ENNReal.ofReal ((w x - u x) ^ 2) ≤
        ENNReal.ofReal (t ^ d * (K * (t / T) ^ (m + 1) * T) ^ 2)) →
      -- (4.94)
      (volume (ball (0 : Vec d) (S / θ)))⁻¹ * ∫⁻ y in ball 0 (S / θ),
          ENNReal.ofReal (heatSmooth ((σ * S) ^ 2)
            ((ball 0 T).indicator fun x => w x - v x) y ^ 2) ≤ ENNReal.ofReal B →
      -- (4.73) at `r = S` for `ũ - v`
      ∫⁻ y, ENNReal.ofReal (expMask d S y * (u y - v y) ^ 2) < ⊤ →
      ∫⁻ y, ENNReal.ofReal (expMask d S y * (u y - v y) ^ 2) ≤
        ENNReal.ofReal (C₂ * S ^ (-(d : ℝ))) * ∫⁻ y in ball 0 (S / θ),
          ENNReal.ofReal (heatSmooth ((σ * S) ^ 2) (fun x => u x - v x) y ^ 2) →
      -- the remainder of (4.93) for `ũ - v`
      ∫⁻ t in Ioi (T / S), ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / c) *
          (t * S) ^ (-(d : ℝ))) * ∫⁻ x in ball 0 (t * S), ENNReal.ofReal ((u x - v x) ^ 2) ≤
        ENNReal.ofReal E →
      ∫⁻ x in ball 0 S, ENNReal.ofReal ((w x - v x) ^ 2) ≤
        ENNReal.ofReal (C * (1 + C₂) * S ^ d * (B + K ^ 2 * (S / T) ^ (2 * m) * S ^ 2 + E)) := by
  obtain ⟨Ca, hCa, hlayer⟩ := objective_le_of_estimate_4_100 (d := d) hσ hθ hθ1 m
  obtain ⟨c, hc, h493⟩ := estimate_4_93 (d := d) hσ hθ
  set ω : ℝ := (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal with hω
  have hω0 : 0 ≤ ω := ENNReal.toReal_nonneg
  set D : ℝ := Real.exp 1 * ω * θ⁻¹ ^ d with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨2 + 6 * D * (1 + Ca + c ^ 2), c, by positivity, hc,
    fun S T K B E C₂ hS hST hB hE hC₂ w u v hw hu hv hwT huT hvT h4100 h494 hfin h473 htail => ?_⟩
  have hT : 0 < T := lt_of_lt_of_le hS hST
  set W : ℝ := K ^ 2 * (S / T) ^ (2 * m) * S ^ 2 with hW
  have hW0 : 0 ≤ W := by positivity
  set ρ : ℝ := σ * S with hρ
  have hρ0 : 0 < ρ := mul_pos hσ hS
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ0 2
  set V : ℝ≥0∞ := volume (ball (0 : Vec d) (S / θ)) with hV
  have hV0 : V ≠ 0 := volume_ball_ne_zero' 0 (by positivity)
  have hVtop : V ≠ ⊤ := volume_ball_ne_top' 0 _
  set μ : Measure (Vec d) := V⁻¹ • volume.restrict (ball (0 : Vec d) (S / θ)) with hμ
  have hN : ∀ h : Vec d → ℝ, AEStronglyMeasurable h volume →
      V⁻¹ * ∫⁻ y in ball 0 (S / θ), ENNReal.ofReal (heatSmooth (ρ ^ 2) h y ^ 2) =
        eLpNorm (heatSmooth (ρ ^ 2) h) 2 μ ^ (2 : ℝ) := by
    intro h hh
    rw [eLpNorm_two_eq_lintegral_s3 μ
      (stronglyMeasurable_heatSmooth_s3 hh).aestronglyMeasurable, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, hμ, lintegral_smul_measure,
      smul_eq_mul]
  have hsqrt : ∀ X : ℝ≥0∞, (X ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = X := fun X => by
    rw [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
  -- the functions
  have hwu : AEStronglyMeasurable (fun x => w x - u x) volume := hw.sub hu
  have hwv : AEStronglyMeasurable (fun x => w x - v x) volume := hw.sub hv
  have huv : AEStronglyMeasurable (fun x => u x - v x) volume := hu.sub hv
  have hTm := measurableSet_ball' (0 : Vec d) T
  have hsqT : ∀ p q : Vec d → ℝ, ∫⁻ x in ball 0 T, ENNReal.ofReal (p x ^ 2) < ⊤ →
      ∫⁻ x in ball 0 T, ENNReal.ofReal (q x ^ 2) < ⊤ →
      ∫⁻ x in ball 0 T, ENNReal.ofReal ((p x - q x) ^ 2) < ⊤ := by
    intro p q hp hq
    calc ∫⁻ x in ball 0 T, ENNReal.ofReal ((p x - q x) ^ 2)
        ≤ ∫⁻ x in ball 0 T, (2 * ENNReal.ofReal (p x ^ 2) + 2 * ENNReal.ofReal (q x ^ 2)) := by
          refine lintegral_mono fun x => ?_
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
              (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (p x + q x)])
      _ = 2 * ∫⁻ x in ball 0 T, ENNReal.ofReal (p x ^ 2) +
            2 * ∫⁻ x in ball 0 T, ENNReal.ofReal (q x ^ 2) := by
          rw [lintegral_add_left' (by fun_prop), lintegral_const_mul' _ _ (by simp),
            lintegral_const_mul' _ _ (by simp)]
      _ < ⊤ := by
          refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) hp,
            ENNReal.mul_lt_top (by simp) hq⟩
  have hfin' : ∀ h : Vec d → ℝ, ∫⁻ x in ball 0 T, ENNReal.ofReal (h x ^ 2) < ⊤ →
      ∫⁻ y, ENNReal.ofReal (expMask d S y * (ball 0 T).indicator h y ^ 2) < ⊤ :=
    fun h hh => lintegral_expMask_indicator_lt_top hS 0 hh
  -- `1_{B_T}(ũ - v) = 1_{B_T}(w - v) - 1_{B_T}(w - u)` and the linearity of the smoothing
  have hlin : heatSmooth (ρ ^ 2) ((ball 0 T).indicator fun x => u x - v x) =
      heatSmooth (ρ ^ 2) ((ball 0 T).indicator fun x => w x - v x) -
        heatSmooth (ρ ^ 2) ((ball 0 T).indicator fun x => w x - u x) := by
    funext y
    have e : ((ball (0 : Vec d) T).indicator fun x => u x - v x) =
        ((ball 0 T).indicator fun x => w x - v x) - (ball 0 T).indicator fun x => w x - u x := by
      rw [← indicator_sub]
      congr 1
      funext x
      ring
    rw [e, Pi.sub_apply]
    exact heatSmooth_sub hρ2 hS (hwv.indicator hTm) (hfin' _ (hsqT w v hwT hvT))
      (hwu.indicator hTm) (hfin' _ (hsqT w u hwT huT)) y
  -- (a) `I[w - ũ] ≤ Ca W`
  have ha : eLpNorm (heatSmooth (ρ ^ 2) ((ball 0 T).indicator fun x => w x - u x)) 2 μ ≤
      ENNReal.ofReal (Real.sqrt (Ca * W)) := by
    have h := hlayer 0 S T K hS hST (fun x => w x - u x) hwu h4100
    rw [hN _ (hwu.indicator hTm)] at h
    have h2 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [hsqrt, ofReal_rpow_half] at h2
  -- (b) `I[w - v] ≤ B`
  have hb : eLpNorm (heatSmooth (ρ ^ 2) ((ball 0 T).indicator fun x => w x - v x)) 2 μ ≤
      ENNReal.ofReal (Real.sqrt B) := by
    have h := h494
    rw [hN _ (hwv.indicator hTm)] at h
    have h2 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [hsqrt, ofReal_rpow_half] at h2
  -- (c) the triangle inequality: `I[ũ - v]^{1/2} ≤ I[w - v]^{1/2} + I[w - ũ]^{1/2}`
  have hcc : eLpNorm (heatSmooth (ρ ^ 2) ((ball 0 T).indicator fun x => u x - v x)) 2 μ ≤
      ENNReal.ofReal (Real.sqrt B) + ENNReal.ofReal (Real.sqrt (Ca * W)) := by
    rw [hlin]
    refine (eLpNorm_sub_le (stronglyMeasurable_heatSmooth_s3
      (hwv.indicator hTm)).aestronglyMeasurable.restrict.smul_measure
      (stronglyMeasurable_heatSmooth_s3 (hwu.indicator hTm)).aestronglyMeasurable.restrict.smul_measure
      (by norm_num)).trans ?_
    exact add_le_add hb ha
  -- (d) (4.93) for `ũ - v`: the average without the localization
  have hconv : ∀ y, Integrable fun x => euclideanHeatKernel ((σ * S) ^ 2) (x - y) * (u x - v x) := by
    intro y
    refine (integrable_euclideanHeatKernel_sub_mul (pow_pos hρ0 2) hS huv hfin y).congr
      (Eventually.of_forall fun x => ?_)
    simp only
    rw [← euclideanHeatKernel_neg, neg_sub]
  have hd' := (h493 0 S T hS hT (fun x => u x - v x) huv hconv).2
  rw [← hN _ huv, ← hN _ (huv.indicator hTm)] at hd'
  have hdd : eLpNorm (heatSmooth (ρ ^ 2) fun x => u x - v x) 2 μ ≤
      ENNReal.ofReal (Real.sqrt B + Real.sqrt (Ca * W) + c * Real.sqrt E) := by
    have h1 : (V⁻¹ * ∫⁻ y in ball 0 (S / θ), ENNReal.ofReal (heatSmooth (ρ ^ 2)
        (fun x => u x - v x) y ^ 2)) ^ (1 / 2 : ℝ) =
        eLpNorm (heatSmooth (ρ ^ 2) fun x => u x - v x) 2 μ := by
      rw [hN _ huv, hsqrt]
    have h2 : (V⁻¹ * ∫⁻ y in ball 0 (S / θ), ENNReal.ofReal (heatSmooth (ρ ^ 2)
        ((ball 0 T).indicator fun x => u x - v x) y ^ 2)) ^ (1 / 2 : ℝ) =
        eLpNorm (heatSmooth (ρ ^ 2) ((ball 0 T).indicator fun x => u x - v x)) 2 μ := by
      rw [hN _ (huv.indicator hTm), hsqrt]
    rw [hN _ huv, hN _ (huv.indicator hTm), hsqrt, hsqrt] at hd'
    refine hd'.trans ?_
    have htail' : (∫⁻ t in Ioi (T / S), ENNReal.ofReal (t ^ (d + 1) * Real.exp (-t ^ 2 / c) *
        (t * S) ^ (-(d : ℝ))) * ∫⁻ x in ball 0 (t * S), ENNReal.ofReal ((u x - v x) ^ 2)) ^
          (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt E) := by
      rw [← ofReal_rpow_half]
      exact ENNReal.rpow_le_rpow htail (by norm_num)
    calc eLpNorm (heatSmooth (ρ ^ 2) ((ball 0 T).indicator fun x => u x - v x)) 2 μ +
          ENNReal.ofReal c * (∫⁻ t in Ioi (T / S), ENNReal.ofReal (t ^ (d + 1) *
            Real.exp (-t ^ 2 / c) * (t * S) ^ (-(d : ℝ))) *
              ∫⁻ x in ball 0 (t * S), ENNReal.ofReal ((u x - v x) ^ 2)) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (Real.sqrt B) + ENNReal.ofReal (Real.sqrt (Ca * W))) +
            ENNReal.ofReal c * ENNReal.ofReal (Real.sqrt E) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_add (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  -- the square: `⨍ |Φ ∗ (ũ - v)|² ≤ 3 (B + Ca W + c² E)`
  have hsq : V⁻¹ * ∫⁻ y in ball 0 (S / θ), ENNReal.ofReal (heatSmooth (ρ ^ 2)
      (fun x => u x - v x) y ^ 2) ≤ ENNReal.ofReal (3 * (B + Ca * W + c ^ 2 * E)) := by
    refine le_of_rpow_half_le (by positivity) ?_
    rw [hN _ huv, hsqrt]
    refine hdd.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hB' := Real.sq_sqrt hB
    have hW' := Real.sq_sqrt (mul_nonneg hCa.le hW0)
    have hE' := Real.sq_sqrt hE
    nlinarith [sq_nonneg (Real.sqrt B - Real.sqrt (Ca * W)),
      sq_nonneg (Real.sqrt B - c * Real.sqrt E), sq_nonneg (Real.sqrt (Ca * W) - c * Real.sqrt E),
      Real.sqrt_nonneg B, Real.sqrt_nonneg (Ca * W), Real.sqrt_nonneg E]
  -- (e) Lemma 4.20: `∫_{B_S} (ũ - v)² ≤ e C₂ ω θ^{-d} S^d ⨍ |Φ ∗ (ũ - v)|²`
  have hV' : V = ENNReal.ofReal ((S / θ) ^ d) * ENNReal.ofReal ω := by
    rw [hV, volume_ball_eq_unit_mul 0 (by positivity), hω, ENNReal.ofReal_toReal]
    exact (PDE.volume_euclideanBall_lt_top _ _).ne
  have he : ∫⁻ x in ball 0 S, ENNReal.ofReal ((u x - v x) ^ 2) ≤
      ENNReal.ofReal (D * C₂ * S ^ d * (3 * (B + Ca * W + c ^ 2 * E))) := by
    calc ∫⁻ x in ball 0 S, ENNReal.ofReal ((u x - v x) ^ 2)
        ≤ ENNReal.ofReal (Real.exp 1 * S ^ (d : ℝ)) *
            ∫⁻ y, ENNReal.ofReal (expMask d S y * (u y - v y) ^ 2) :=
          ballMass_le_expMask_s3 hS fun x => u x - v x
      _ ≤ ENNReal.ofReal (Real.exp 1 * S ^ (d : ℝ)) * (ENNReal.ofReal (C₂ * S ^ (-(d : ℝ))) *
            (V * (V⁻¹ * ∫⁻ y in ball 0 (S / θ),
              ENNReal.ofReal (heatSmooth (ρ ^ 2) (fun x => u x - v x) y ^ 2)))) := by
          rw [← mul_assoc V, ENNReal.mul_inv_cancel hV0 hVtop, one_mul]
          exact mul_le_mul_of_nonneg_left h473 zero_le
      _ ≤ ENNReal.ofReal (Real.exp 1 * S ^ (d : ℝ)) * (ENNReal.ofReal (C₂ * S ^ (-(d : ℝ))) *
            (V * ENNReal.ofReal (3 * (B + Ca * W + c ^ 2 * E)))) := by
          gcongr
      _ = ENNReal.ofReal (D * C₂ * S ^ d * (3 * (B + Ca * W + c ^ 2 * E))) := by
          rw [hV', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hD, div_pow, Real.rpow_neg hS.le, Real.rpow_natCast, inv_pow]
          field_simp
  -- (f) the triangle inequality with (4.100) at `t = S`
  have hf : ∫⁻ x in ball 0 S, ENNReal.ofReal ((w x - u x) ^ 2) ≤ ENNReal.ofReal (S ^ d * W) := by
    refine (h4100 S le_rfl hST).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [hW]
    field_simp
    ring
  calc ∫⁻ x in ball 0 S, ENNReal.ofReal ((w x - v x) ^ 2)
      ≤ ∫⁻ x in ball 0 S, (2 * ENNReal.ofReal ((w x - u x) ^ 2) +
          2 * ENNReal.ofReal ((u x - v x) ^ 2)) := by
        refine lintegral_mono fun x => ?_
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (w x - 2 * u x + v x)])
    _ = 2 * ∫⁻ x in ball 0 S, ENNReal.ofReal ((w x - u x) ^ 2) +
          2 * ∫⁻ x in ball 0 S, ENNReal.ofReal ((u x - v x) ^ 2) := by
        rw [lintegral_add_left' (by fun_prop), lintegral_const_mul' _ _ (by simp),
          lintegral_const_mul' _ _ (by simp)]
    _ ≤ 2 * ENNReal.ofReal (S ^ d * W) +
          2 * ENNReal.ofReal (D * C₂ * S ^ d * (3 * (B + Ca * W + c ^ 2 * E))) := by
        gcongr
    _ ≤ ENNReal.ofReal ((2 + 6 * D * (1 + Ca + c ^ 2)) * (1 + C₂) * S ^ d * (B + W + E)) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hSd : 0 ≤ S ^ d := by positivity
        have hX : 0 ≤ S ^ d * (B + W + E) := by positivity
        have h1 : 2 * (S ^ d * W) ≤ 2 * (1 + C₂) * (S ^ d * (B + W + E)) := by
          nlinarith [mul_nonneg hSd hB, mul_nonneg hSd hE, mul_nonneg hC₂ hX]
        have h2 : B + Ca * W + c ^ 2 * E ≤ (1 + Ca + c ^ 2) * (B + W + E) := by
          nlinarith [mul_nonneg hCa.le hB, mul_nonneg hCa.le hE, mul_nonneg (sq_nonneg c) hB,
            mul_nonneg (sq_nonneg c) hW0]
        have h3 : 2 * (D * C₂ * S ^ d * (3 * (B + Ca * W + c ^ 2 * E))) ≤
            6 * D * (1 + Ca + c ^ 2) * (1 + C₂) * (S ^ d * (B + W + E)) := by
          have hDC : 0 ≤ D * C₂ * S ^ d := by positivity
          have := mul_le_mul_of_nonneg_left h2 hDC
          nlinarith [mul_nonneg (mul_nonneg hD0 hSd) (mul_nonneg (by positivity :
            (0 : ℝ) ≤ 1 + Ca + c ^ 2) (by positivity : (0 : ℝ) ≤ B + W + E))]
        nlinarith [h1, h3]

end QSH
