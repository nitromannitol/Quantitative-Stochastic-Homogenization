import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma97Assembly

/-!
# Lemma 9.7: Step 1 and Step 4

Armstrong–Kuusi–Mourrat, Lemma 9.7, pp. 358–361, the two parts of the proof that do not
involve the cells of Step 2:

* Step 1 ((9.32)): `|E ∫ u(t, y) P̄(s, x - y) dy| ≤ C t^{-1/2} exp(-s)`
  (`exists_abs_integral_expectation_exp_le`), from (9.33) and Exercise 3.24
  (`abs_integral_expectation_mul_homogenizedHeatKernel_le`, `periodizationError_le`).
  For `s ≤ 2` use `|u(t, ·)| ≤ C t^{-1/2}` (9.8). The polynomial bound used in Step 4 is
  `exists_abs_integral_expectation_le`.
* Step 4 ((9.31) and Lemma A.4): if `|Y + V_k| ≤ ε_k → 0`, `|E Y| ≤ c`, `|V_0 - E V_0| ≤ O₂(θ₀)` and
  `|(V_{k+1} - V_k) - E(V_{k+1} - V_k)| ≤ O₂(θ_k)` with `∑ θ_k < ∞`, then
  `|Y| ≤ O₂(c (log 2)^{-1/2} + θ₀ + ∑ θ_k)` (`osBound_of_telescope`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- **Step 4 of Lemma 9.7** ((9.31) with Lemma A.4): the splitting
`Y - E Y = -(Ṽ_0 + ∑_k (Ṽ_{k+1} - Ṽ_k))`, `Ṽ_k = V_k - E V_k`, used as the inequality
`|Y| ≤ |E Y| + |Ṽ_0| + ∑_k |Ṽ_{k+1} - Ṽ_k|` and summed by Lemma A.4.

Filled gap: (9.31) is used in this inequality form (the printed equality needs the limit
`Ṽ_k → -(Y - E Y)`, which is `hYV` with `ε_k → 0`). -/
theorem osBound_of_telescope {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {V D : ℕ → Ω → ℝ} {ε θ : ℕ → ℝ} {c θ₀ : ℝ}
    (hYm : Measurable Y) (hYi : Integrable Y P) (hVi : ∀ k, Integrable (V k) P)
    (hε : Tendsto ε atTop (𝓝 0)) (hYV : ∀ k a, |Y a + V k a| ≤ ε k)
    (hD : ∀ k a, D k a = V (k + 1) a - V k a) (hc : 0 < c) (hEY : |∫ a, Y a ∂P| ≤ c)
    (h0 : OsBound P (fun a => |V 0 a - ∫ a', V 0 a' ∂P|) 2 θ₀)
    (hθ : Summable θ) (hθpos : 0 < ∑' k, θ k)
    (hk : ∀ k, OsBound P (fun a => |D k a - ∫ a', D k a' ∂P|) 2 (θ k)) :
    OsBound P (fun a => |Y a|) 2 (c / Real.log 2 ^ (2 : ℝ)⁻¹ + (θ₀ + ∑' k, θ k)) := by
  have hVt : ∀ a, Tendsto (fun k => V k a) atTop (𝓝 (-Y a)) := fun a => by
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hε)
    rw [Real.norm_eq_abs, sub_neg_eq_add, add_comm]
    exact hYV k a
  have hEVt : Tendsto (fun k => ∫ a, V k a ∂P) atTop (𝓝 (-∫ a, Y a ∂P)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hε)
    rw [sub_neg_eq_add, ← integral_add (hVi k) hYi]
    have h := norm_integral_le_of_norm_le_const (μ := P) (f := fun a => V k a + Y a)
      (Eventually.of_forall fun a => (Real.norm_eq_abs _).trans_le (by
        rw [add_comm]
        exact hYV k a))
    simpa using h
  have hEVd : ∀ k, ∫ a, D k a ∂P = ∫ a, V (k + 1) a ∂P - ∫ a, V k a ∂P := fun k => by
    rw [← integral_sub (hVi (k + 1)) (hVi k)]
    exact integral_congr_ae (Eventually.of_forall fun a => hD k a)
  have hsum := osBound_tsum_of_summable_scale (P := P) (s := 2) (by norm_num)
    (X := fun k a => |D k a - ∫ a', D k a' ∂P|) (fun k a => abs_nonneg _) hθ hθpos hk
  have hptw : ∀ᵐ a ∂P, |Y a| ≤ |∫ a', Y a' ∂P| + (|V 0 a - ∫ a', V 0 a' ∂P| +
      ∑' k, |D k a - ∫ a', D k a' ∂P|) := by
    filter_upwards [hsum.1] with a ha
    set W : ℕ → ℝ := fun k => V k a - ∫ a', V k a' ∂P with hWdef
    have hWt : Tendsto W atTop (𝓝 (-Y a - -∫ a', Y a' ∂P)) := (hVt a).sub hEVt
    have hΔ : ∀ k, W (k + 1) - W k = D k a - ∫ a', D k a' ∂P := fun k => by
      simp only [hWdef]
      rw [hD k a, hEVd k]
      ring
    have hs' : Summable fun k => |W (k + 1) - W k| := by
      simp_rw [hΔ]
      exact ha
    have h1 := abs_le_of_tendsto_telescope hWt hs'
    simp_rw [hΔ] at h1
    have h2 : |-Y a - -∫ a', Y a' ∂P| = |Y a - ∫ a', Y a' ∂P| := by
      rw [show -Y a - -∫ a', Y a' ∂P = -(Y a - ∫ a', Y a' ∂P) by ring, abs_neg]
    rw [h2] at h1
    calc |Y a| = |(∫ a', Y a' ∂P) + (Y a - ∫ a', Y a' ∂P)| := by congr 1; ring
      _ ≤ |∫ a', Y a' ∂P| + |Y a - ∫ a', Y a' ∂P| := abs_add_le _ _
      _ ≤ _ := add_le_add le_rfl h1
  have hc' := osBound_of_le_const (P := P) (X := fun _ => |∫ a, Y a ∂P|) measurable_const
    (by norm_num : (0 : ℝ) < 2) hc (Eventually.of_forall fun _ => hEY)
  exact (osBound_add hc' (osBound_add h0 hsum.2 (by norm_num)) (by norm_num)).of_le_ae
    hYm.abs hptw

/-- The scale of Steps 2 and 3: with `M σ = m`, `r = 2^{k+1} σ` and `Γ = c A`,
`C M r (r^d Γ)^{1/2} = C m 2^{k+1} (2^{(k+1)d})^{1/2} c^{1/2} (σ^d A)^{1/2}`. -/
theorem cellScale_eq {Cc M m σ c A : ℝ} (hM : M * σ = m) (hc : 0 ≤ c) (k : ℕ) :
    Cc * M * (2 ^ (k + 1) * σ) * Real.sqrt ((2 ^ (k + 1) * σ) ^ d * (c * A)) =
      Cc * m * 2 ^ (k + 1) * Real.sqrt (2 ^ ((k + 1) * d)) * Real.sqrt c *
        Real.sqrt (σ ^ d * A) := by
  have e1 : (2 ^ (k + 1) * σ) ^ d * (c * A) = 2 ^ ((k + 1) * d) * c * (σ ^ d * A) := by
    rw [mul_pow, ← pow_mul]
    ring
  rw [e1, Real.sqrt_mul (mul_nonneg (by positivity) hc), Real.sqrt_mul (by positivity), ← hM]
  ring

/-- **Step 1 of Lemma 9.7** ((9.32)): the mean of the pairing with `P̄(s)` has exponential decay
in `s`. Exercise 3.24 supplies the periodization error at scale `√(s/2)` and Lemma 9.2 covers
`s ≤ 2`. The spatial pairing and its expectation are integrable. -/
theorem exists_abs_integral_expectation_exp_le (hreg : semigroupSolution_regular_statement d Λ)
    (hE1 : propositionE1_statement d Λ) (hd : 0 < d) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (CoefficientField d Λ))
      (g : CoefficientField d Λ → Vec d → Vec d)
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG → ∀ t : ℝ, 1 ≤ t → ∀ s : ℝ, 1 ≤ s → ∀ x : Vec d,
        (∀ a, Integrable (fun y => semigroupSolution g DyG a t y *
            homogenizedHeatKernel (homogenizedMatrix P) s (x - y))) ∧
        Integrable (fun a => ∫ y, semigroupSolution g DyG a t y *
            homogenizedHeatKernel (homogenizedMatrix P) s (x - y)) P ∧
        |∫ a, (∫ y, semigroupSolution g DyG a t y *
            homogenizedHeatKernel (homogenizedMatrix P) s (x - y)) ∂P| ≤
          C / Real.sqrt t * Real.exp (-s) := by
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨Cu, hCu, hUb⟩ := exists_abs_semigroupSolution_le hE1 hΛ
  obtain ⟨Kg, hKg, hloc⟩ := exists_lintegral_ball_solutionGradient_le hE1 hΛ hd
  set B := (d : ℝ) * (1 + thetaError 1) ^ d * thetaError 1
  have hθ := thetaError_nonneg (t := 1) one_pos
  have hB : 0 ≤ B := by dsimp [B]; positivity
  set D := (B + 1) * Real.exp (4 * Real.pi ^ 2 + 2)
  have hD0 : 0 < D := by dsimp [D]; positivity
  refine ⟨Cu * D, mul_pos hCu hD0, fun P g G DxG DyG hD t ht s hs x => ?_⟩
  have : IsProbabilityMeasure P := hD.law.1
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  obtain ⟨Du, hDu, hsol, -⟩ := hreg P g G DxG DyG hD
  have hsym : (homogenizedMatrix P).transpose = homogenizedMatrix P :=
    homogenizedMatrix_transpose hD.law hΛ0
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hD.law hΛ0 ξ,
      (homogenizedMatrix_dot_bounds hD.law hΛ0 ξ).2⟩
  let K : Vec d → ℝ := fun y => homogenizedHeatKernel (homogenizedMatrix P) s (x - y)
  have hKi : Integrable K := (integrable_homogenizedHeatKernel hsym hbd hs0).comp_sub_left x
  have hKm : Measurable K := (contDiff_kernelSlice (homogenizedMatrix P) s x).continuous.measurable
  have hu : ∀ a y, |semigroupSolution g DyG a t y| ≤ Cu / Real.sqrt t :=
    fun a y => hUb P g G DxG DyG hD a t ht0 y
  have huKi (a : CoefficientField d Λ) :
      Integrable fun y => semigroupSolution g DyG a t y * K y := by
    have hum := (measurable_semigroupSolution_prod hD t).comp
      (measurable_const.prodMk measurable_id : Measurable fun y : Vec d => (a, y))
    exact hKi.bdd_mul hum.aestronglyMeasurable (Eventually.of_forall fun y =>
      (Real.norm_eq_abs _).trans_le (hu a y))
  obtain ⟨hYi, hYeq⟩ := integral_expectation_mul_of_integrable hD hu hKm hKi
  refine ⟨huKi, hYi, ?_⟩
  change |∫ a, (∫ y, semigroupSolution g DyG a t y * K y) ∂P| ≤ _
  have hCut : 0 ≤ Cu / Real.sqrt t := by positivity
  by_cases hs2 : 2 ≤ s
  · rw [hYeq]
    have hmean := abs_integral_expectation_mul_homogenizedHeatKernel_le hΛ hD hDu hsol
      hCu.le (hUb P g G DxG DyG hD) hKg.le (hloc P g G DxG DyG Du hD hDu hsol)
      hsym hbd ht hs0 x
    have hper := periodizationError_le (d := d) (r := Real.sqrt (s / 2))
      (Real.one_le_sqrt.2 (by linarith))
    rw [Real.sq_sqrt (by linarith : 0 ≤ s / 2)] at hper
    have hπ : 1 ≤ 2 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hexp : Real.exp (-(4 * Real.pi ^ 2 * (s / 2 - 1))) ≤
        Real.exp (4 * Real.pi ^ 2 + 2 + -s) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hπ hs0.le])
    have hscale : B * Real.exp (-(4 * Real.pi ^ 2 * (s / 2 - 1))) ≤ D * Real.exp (-s) := by
      dsimp only [D]
      rw [mul_assoc (B + 1), ← Real.exp_add]
      exact mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by linarith)
    rw [Real.sq_sqrt (by linarith : 0 ≤ s / 2)] at hmean
    exact (hmean.trans (mul_le_mul_of_nonneg_right (hper.trans hscale) hCut)).trans_eq (by ring)
  · obtain ⟨Qf, lam, hQf, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsym hbd
    have hdet0 : 0 ≤ (homogenizedMatrix P).det := by linarith [one_le_det_of_frame hlam hdet]
    have hK0 : ∀ y, 0 ≤ K y := fun y => homogenizedHeatKernel_nonneg hdet0 hs0 _
    have hKabs : ∫ y, |K y| = 1 := by
      rw [integral_congr_ae (Eventually.of_forall fun y => abs_of_nonneg (hK0 y))]
      show ∫ y, homogenizedHeatKernel (homogenizedMatrix P) s (x - y) = 1
      rw [integral_sub_left_eq_self (homogenizedHeatKernel (homogenizedMatrix P) s) volume x]
      exact integral_homogenizedHeatKernel hsym hbd hs0
    have hYb (a : CoefficientField d Λ) :
        |∫ y, semigroupSolution g DyG a t y * K y| ≤ Cu / Real.sqrt t := by
      calc |∫ y, semigroupSolution g DyG a t y * K y|
          ≤ ∫ y, |semigroupSolution g DyG a t y * K y| := abs_integral_le_integral_abs
        _ ≤ ∫ y, Cu / Real.sqrt t * |K y| :=
          integral_mono (huKi a).abs (hKi.abs.const_mul _) fun y => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hu a y) (abs_nonneg _)
        _ = Cu / Real.sqrt t := by rw [integral_const_mul, hKabs, mul_one]
    have hEYb : |∫ a, (∫ y, semigroupSolution g DyG a t y * K y) ∂P| ≤ Cu / Real.sqrt t := by
      simpa using
        (norm_integral_le_of_norm_le_const (μ := P) (f := fun a =>
          ∫ y, semigroupSolution g DyG a t y * K y)
          (Eventually.of_forall fun a => (Real.norm_eq_abs _).trans_le (hYb a)))
    have hscale : 1 ≤ D * Real.exp (-s) := by
      dsimp only [D]
      rw [mul_assoc, ← Real.exp_add]
      exact one_le_mul_of_one_le_of_one_le (by linarith)
        (Real.one_le_exp (by linarith [sq_nonneg Real.pi]))
    calc |∫ a, (∫ y, semigroupSolution g DyG a t y * K y) ∂P| ≤ Cu / Real.sqrt t := hEYb
      _ ≤ D * Real.exp (-s) * (Cu / Real.sqrt t) := le_mul_of_one_le_left hCut hscale
      _ = (Cu * D) / Real.sqrt t * Real.exp (-s) := by ring

/-- The bound of (9.32) at the polynomial rate used in the telescoping estimate. -/
theorem exists_abs_integral_expectation_le (hreg : semigroupSolution_regular_statement d Λ)
    (hE1 : propositionE1_statement d Λ) (hd : 0 < d) (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (CoefficientField d Λ))
      (g : CoefficientField d Λ → Vec d → Vec d)
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG → ∀ t : ℝ, 1 ≤ t → ∀ s : ℝ, t ≤ s → ∀ x : Vec d,
        |∫ a, (∫ y, semigroupSolution g DyG a t y *
            homogenizedHeatKernel (homogenizedMatrix P) s (x - y)) ∂P| ≤
          C * (t ^ ((d : ℝ) / 4) * s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) := by
  obtain ⟨C, hC, h⟩ := exists_abs_integral_expectation_exp_le hreg hE1 hd hΛ
  let β : ℝ := 1 / 2 + (d : ℝ) / 4
  let m : ℕ := d + 2
  have hm : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  refine ⟨C * m.factorial, mul_pos hC hm, fun P g G DxG DyG hD t ht s hts x => ?_⟩
  have hs := ht.trans hts
  have hs0 := zero_lt_one.trans_le hs
  have hβm : β ≤ (m : ℝ) := by dsimp [β, m]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hmajor : s ^ β ≤ m.factorial * Real.exp s := by
    have hpow := Real.pow_div_factorial_le_exp s hs0.le m
    rw [div_le_iff₀ hm] at hpow
    exact (Real.rpow_le_rpow_of_exponent_le hs hβm).trans
      (by rw [Real.rpow_natCast]; simpa only [mul_comm] using hpow)
  have hdec : Real.exp (-s) ≤ m.factorial * s ^ (-β) := by
    rw [Real.rpow_neg hs0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hs0 _)]
    calc Real.exp (-s) * s ^ β ≤ Real.exp (-s) * (m.factorial * Real.exp s) :=
          mul_le_mul_of_nonneg_left hmajor (Real.exp_pos _).le
      _ = m.factorial := by rw [mul_left_comm, ← Real.exp_add]; simp
  have hc : C / Real.sqrt t ≤ C := div_le_self hC.le (Real.one_le_sqrt.2 ht)
  have ht' : 1 ≤ t ^ ((d : ℝ) / 4) := Real.one_le_rpow ht (by positivity)
  rw [show -(1 / 2 : ℝ) - (d : ℝ) / 4 = -β by dsimp [β]; ring]
  exact (h P g G DxG DyG hD t ht s hs x).2.2.trans (calc
    C / Real.sqrt t * Real.exp (-s) ≤ C * (m.factorial * s ^ (-β)) :=
      mul_le_mul hc hdec (Real.exp_pos _).le hC.le
    _ = C * m.factorial * s ^ (-β) := by ring
    _ ≤ C * m.factorial * (t ^ ((d : ℝ) / 4) * s ^ (-β)) :=
      mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (Real.rpow_nonneg hs0.le _) ht') (mul_nonneg hC.le hm.le))

/-- `∫ |G₂ - G₁| ≤ ∫ |F - G₁| + ∫ |F - G₂|`, for the differences of the localized kernels. -/
theorem lintegral_norm_sub_le_add {F G₁ G₂ : Vec d → Vec d}
    (hm : Measurable fun z => F z - G₁ z) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : ∫⁻ z, ENNReal.ofReal (euclideanNorm (F z - G₁ z)) ≤ ENNReal.ofReal a)
    (h2 : ∫⁻ z, ENNReal.ofReal (euclideanNorm (F z - G₂ z)) ≤ ENNReal.ofReal b) :
    ∫⁻ z, ENNReal.ofReal (euclideanNorm (G₂ z - G₁ z)) ≤ ENNReal.ofReal (a + b) := by
  calc ∫⁻ z, ENNReal.ofReal (euclideanNorm (G₂ z - G₁ z))
      ≤ ∫⁻ z, (ENNReal.ofReal (euclideanNorm (F z - G₁ z)) +
          ENNReal.ofReal (euclideanNorm (F z - G₂ z))) :=
        lintegral_mono fun z => by
          rw [← ENNReal.ofReal_add (euclideanNorm_nonneg _) (euclideanNorm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e : G₂ z - G₁ z = (F z - G₁ z) - (F z - G₂ z) := by abel
          rw [e]
          exact euclideanNorm_sub_le' _ _
    _ = (∫⁻ z, ENNReal.ofReal (euclideanNorm (F z - G₁ z))) +
          ∫⁻ z, ENNReal.ofReal (euclideanNorm (F z - G₂ z)) :=
        lintegral_add_left (f := fun z => ENNReal.ofReal (euclideanNorm (F z - G₁ z)))
          (measurable_euclideanNorm.comp hm).ennreal_ofReal _
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal b := add_le_add h1 h2
    _ = ENNReal.ofReal (a + b) := (ENNReal.ofReal_add ha hb).symm

/-- **Lemma 9.7** (pp. 358–361), from the regularity of the solution (`hreg`),
Proposition E.1 (`hE1`, through Lemma 9.2 and (9.9)) and Lemma 9.3 (`h93`): for `t ≥ 1`, `s ≥ t`
and every `x`, `|∫ u(t, y) P̄(s, x - y) dy| ≤ O₂(C t^{d/4} s^{-1/2-d/4})`.

Departure from the printed proof (erratum E-L97-r)
The printed first radius `√t` on p. 358 is smaller than `2` for `1 ≤ t < 4`.
Lemma 9.3 requires `r ≥ 2`. Taking `r_k = 2^{k+1} √t` starts the telescope at `2√t`
and preserves the ratio of successive radii. -/
theorem lemma_9_7_of
    (hreg : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → semigroupSolution_regular_statement d Λ)
    (hE1 : ∀ (d : ℕ) (Λ : ℝ), propositionE1_statement d Λ) (h93 : lemma_9_3_statement) :
    lemma_9_7_statement := by
  intro d hd Λ hΛ
  have hd0 : 0 < d := by omega
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨C93, h93'⟩ := h93 d hd Λ hΛ
  obtain ⟨C₁, hC₁, hG1⟩ := exists_lintegral_greenGradient_le (hE1 d Λ) hΛ
  obtain ⟨Cu, hCu, hUb⟩ := exists_abs_semigroupSolution_le (hE1 d Λ) hΛ
  obtain ⟨Cc, hCc, hcore⟩ := exists_osBound_fluxPairing_sub (d := d) (Λ := Λ)
  obtain ⟨cΓ, hcΓ, htest⟩ := exists_heatKernel_test_bounds (d := d) hΛ
  obtain ⟨cY, hcY, hEY⟩ := exists_abs_integral_expectation_le (hreg d hd Λ hΛ) (hE1 d Λ) hd0 hΛ
  have hC'0 : (0 : ℝ) < max C93 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set K₀ := max C93 1 * (Real.pi * max C93 1) ^ ((d : ℝ) / 2) with hK₀def
  have hK₀ : 0 < K₀ := mul_pos hC'0 (Real.rpow_pos_of_pos (mul_pos Real.pi_pos hC'0) _)
  set cE : ℝ := (d + 2).factorial * max C93 1 ^ (d + 2) * 4 ^ d with hcEdef
  have hcE : 0 < cE := mul_pos (mul_pos (by exact_mod_cast Nat.factorial_pos _)
    (pow_pos hC'0 _)) (by positivity)
  set B₀ : ℝ := Cc * (C₁ + K₀) * 2 ^ (0 + 1) * Real.sqrt (2 ^ ((0 + 1) * d)) * Real.sqrt cΓ
    with hB₀def
  set B₁ : ℝ := Cc * (2 * K₀) * Real.sqrt cΓ * cE with hB₁def
  have hB₁ : 0 < B₁ :=
    mul_pos (mul_pos (mul_pos hCc (by linarith)) (Real.sqrt_pos.2 hcΓ)) hcE
  refine ⟨cY / Real.log 2 ^ (2 : ℝ)⁻¹ + (B₀ + B₁ * (1 - 1 / 4)⁻¹),
    fun P g G DxG DyG hD t ht s hts x => ?_⟩
  have : IsProbabilityMeasure P := hD.law.1
  have ht0 : 0 < t := by linarith
  have hs1 : 1 ≤ s := ht.trans hts
  have hs0 : 0 < s := by linarith
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hsym : (homogenizedMatrix P).transpose = homogenizedMatrix P :=
    homogenizedMatrix_transpose hD.law hΛ0
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hD.law hΛ0 ξ,
      (homogenizedMatrix_dot_bounds hD.law hΛ0 ξ).2⟩
  obtain ⟨Qf, lam, hQf, hlam, hdet, hinv⟩ := exists_inverse_eigenframe hsym hbd
  have hdet0 : 0 ≤ (homogenizedMatrix P).det := by linarith [one_le_det_of_frame hlam hdet]
  -- the test function `K = P̄(s, x - ·)`
  obtain ⟨hH1, hΓ⟩ := htest (homogenizedMatrix P) hsym hbd s hs1 x
  set K : Vec d → ℝ := fun y => homogenizedHeatKernel (homogenizedMatrix P) s (x - y) with hKdef
  have hKi : Integrable K := (integrable_homogenizedHeatKernel hsym hbd hs0).comp_sub_left x
  have hKm : Measurable K := (contDiff_kernelSlice (homogenizedMatrix P) s x).continuous.measurable
  have hK0 : ∀ y, 0 ≤ K y := fun y => homogenizedHeatKernel_nonneg hdet0 hs0 _
  have hKabs : ∫ y, |K y| = 1 := by
    rw [integral_congr_ae (Eventually.of_forall fun y => abs_of_nonneg (hK0 y))]
    show ∫ y, homogenizedHeatKernel (homogenizedMatrix P) s (x - y) = 1
    rw [integral_sub_left_eq_self (homogenizedHeatKernel (homogenizedMatrix P) s) volume x]
    exact integral_homogenizedHeatKernel hsym hbd hs0
  -- the scales `r_k = 2^{k+1} √t` and the localized kernels of Lemma 9.3
  set r : ℕ → ℝ := fun k => 2 ^ (k + 1) * Real.sqrt t with hrdef
  have hr4 : ∀ k, r k ^ 2 = 4 ^ (k + 1) * t := fun k => by
    simp only [hrdef]
    rw [mul_pow, Real.sq_sqrt ht0.le, ← pow_mul, mul_comm (k + 1) 2, pow_mul]
    norm_num
  have hr2 : ∀ k, 2 ≤ r k := fun k => by
    have h1 : (2 : ℝ) ≤ 2 ^ (k + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : 1 ≤ Real.sqrt t := Real.one_le_sqrt.2 ht
    simp only [hrdef]
    nlinarith
  have hr1 : ∀ k, 1 ≤ r k := fun k => by linarith [hr2 k]
  have hrmono : ∀ k, r k ≤ r (k + 1) := fun k => by
    simp only [hrdef]
    have : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (k + 1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_right this hst.le
  have htm : ∀ k, t ∈ Ioc (0 : ℝ) (r k ^ 2) := fun k => ⟨ht0, by
    rw [hr4]
    have : (1 : ℝ) ≤ 4 ^ (k + 1) := one_le_pow₀ (by norm_num)
    nlinarith⟩
  choose Pr DPr hL using fun k => h93' G DxG DyG hD.green hD.sliceGradY hD.sliceGradX
    hD.measurable_green hD.measurable_gradY (r k) (hr2 k)
  have hmG : ∀ a y, Measurable fun z => DyG a t y z := fun a y =>
    hD.measurable_gradY.comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hmP : ∀ k a y, Measurable fun z => DPr k a t y z := fun k a y =>
    ((hL k).measurable_gradient (htm k)).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hma : ∀ a, Measurable fun p : ℝ × Vec d × Vec d => DyG a p.1 p.2.1 p.2.2 := fun a =>
    hD.measurable_gradY.comp (measurable_const.prodMk measurable_id)
  have hG1' : ∀ a y, ∫⁻ z, ENNReal.ofReal (euclideanNorm (DyG a t y z)) ≤
      ENNReal.ofReal (C₁ / Real.sqrt t) := fun a y =>
    hG1 a (G a) (DxG a) (DyG a) (hD.green a) (hma a) (hD.sliceGradY a) t ht0 y
  set M₀ := (C₁ + K₀) / Real.sqrt t with hM₀def
  have hM₀ : 0 < M₀ := div_pos (by linarith) hst
  have hMk : ∀ k a y, ∫⁻ z, ENNReal.ofReal (euclideanNorm (DPr k a t y z)) ≤
      ENNReal.ofReal M₀ := fun k a y =>
    lintegral_gradY_localized_le (hL k) a (htm k) y hC₁.le (hmG a y) (hmP k a y) (hG1' a y)
  -- (9.13)-(9.14): `∫ |∇P - ∇P_{r_k}| ≤ K₀ t^{-1/2} e_k`, `e_k = exp(-4^{k+1}/C')`
  set e : ℕ → ℝ := fun k => Real.exp (-(4 : ℝ) ^ (k + 1) / max C93 1) with hedef
  have he0 : ∀ k, 0 < e k := fun k => Real.exp_pos _
  have hemono : ∀ k, e (k + 1) ≤ e k := fun k => by
    simp only [hedef]
    refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right (neg_le_neg ?_) hC'0.le)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hsubk : ∀ k a y, ∫⁻ z, ENNReal.ofReal (euclideanNorm (DyG a t y z - DPr k a t y z)) ≤
      ENNReal.ofReal (K₀ / Real.sqrt t * e k) := fun k a y => by
    have h := lintegral_gradY_sub_localized_le (hL k) a (htm k) y ((hmG a y).sub (hmP k a y))
    have he : -(r k ^ 2) / (max C93 1 * t) = -(4 : ℝ) ^ (k + 1) / max C93 1 := by
      rw [hr4, neg_div, neg_div, mul_div_mul_right _ _ ht0.ne']
    rw [he] at h
    exact h
  have hKt : 0 ≤ K₀ / Real.sqrt t := div_nonneg hK₀.le hst.le
  set Md : ℕ → ℝ := fun k => 2 * K₀ / Real.sqrt t * e k with hMddef
  have hdiff : ∀ k a y, ∫⁻ z, ENNReal.ofReal
      (euclideanNorm (DPr (k + 1) a t y z - DPr k a t y z)) ≤ ENNReal.ofReal (Md k) := by
    intro k a y
    refine (lintegral_norm_sub_le_add ((hmG a y).sub (hmP k a y))
      (mul_nonneg hKt (he0 k).le) (mul_nonneg hKt (he0 (k + 1)).le) (hsubk k a y)
      (hsubk (k + 1) a y)).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 := mul_le_mul_of_nonneg_left (hemono k) hKt
    have h2 : Md k = 2 * (K₀ / Real.sqrt t * e k) := by
      simp only [hMddef]
      ring
    rw [h2]
    linarith
  -- the random kernels of Steps 2 and 3
  have hRK : ∀ k, IsRandomCellKernel P (r k) M₀ g fun a y z => DPr k a t y z := fun k =>
    isRandomCellKernel_localized hD (hL k) (hr1 k) (htm k) hM₀.le (hMk k)
  set Dd : ℕ → CoefficientField d Λ → Vec d → Vec d → Vec d :=
    fun k a y z => DPr (k + 1) a t y z - DPr k a t y z with hDddef
  have hRD : ∀ k, IsRandomCellKernel P (r (k + 1)) (Md k) g (Dd k) := fun k =>
    (hRK (k + 1)).sub ((hRK k).mono (hrmono k)) (hdiff k)
  -- the pairings `V_k`
  set V : ℕ → CoefficientField d Λ → ℝ := fun k => fluxPairing g (fun a y z => DPr k a t y z) K
    with hVdef
  have hVm : ∀ k, Measurable (V k) := fun k => measurable_fluxPairing (hRK k) hKm
  have hVb : ∀ k a, |V k a| ≤ M₀ := fun k a => by
    have h := abs_fluxPairing_le (g := g) (D := fun a y z => DPr k a t y z) (a := a)
      ((hRK k).cell a) hM₀.le hKi
    rw [hKabs, mul_one] at h
    exact h
  have hVi : ∀ k, Integrable (V k) P := fun k =>
    (integrable_const M₀).mono' (hVm k).aestronglyMeasurable
      (Eventually.of_forall fun a => (Real.norm_eq_abs _).trans_le (hVb k a))
  have hVd : ∀ k a, fluxPairing g (Dd k) K a = V (k + 1) a - V k a := fun k a =>
    fluxPairing_sub_eq a ((hRK (k + 1)).cell a) (((hRK k).mono (hrmono k)).cell a) hM₀.le hM₀.le
      hKi
  -- `Y = ∫ u(t, y) K(y) dy`
  set u := semigroupSolution g DyG with hudef
  set Y : CoefficientField d Λ → ℝ := fun a => ∫ y, u a t y * K y with hYdef
  have hUb' : ∀ a y, |u a t y| ≤ Cu / Real.sqrt t := fun a y => hUb P g G DxG DyG hD a t ht0 y
  have hum : ∀ a, Measurable fun y => u a t y := fun a =>
    (measurable_semigroupSolution_prod hD t).comp (measurable_const.prodMk measurable_id)
  have huK : ∀ a, Integrable fun y => u a t y * K y := fun a =>
    hKi.bdd_mul (hum a).aestronglyMeasurable
      (Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hUb' a y))
  have hYm : Measurable Y :=
    ((measurable_semigroupSolution_prod hD t).mul
      (hKm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hYb : ∀ a, |Y a| ≤ Cu / Real.sqrt t := fun a => by
    calc |Y a| ≤ ∫ y, |u a t y * K y| := abs_integral_le_integral_abs
      _ ≤ ∫ y, Cu / Real.sqrt t * |K y| :=
          integral_mono (huK a).abs (hKi.abs.const_mul _) fun y => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hUb' a y) (abs_nonneg _)
      _ = Cu / Real.sqrt t := by rw [integral_const_mul, hKabs, mul_one]
  have hYi : Integrable Y P :=
    (integrable_const (Cu / Real.sqrt t)).mono' hYm.aestronglyMeasurable
      (Eventually.of_forall fun a => (Real.norm_eq_abs _).trans_le (hYb a))
  -- `|Y + V_k| ≤ K₀ t^{-1/2} e_k`
  have huk : ∀ k a y, |u a t y - semigroupSolution g (DPr k) a t y| ≤ K₀ / Real.sqrt t * e k :=
    fun k a y =>
      (abs_semigroupSolution_sub_le a t y (hD.stationary.1.comp measurable_prodMk_left)
        (hD.bounded a) (hmG a y) (hmP k a y) ((hG1' a y).trans_lt ENNReal.ofReal_lt_top).ne
        ((hMk k a y).trans_lt ENNReal.ofReal_lt_top).ne).trans
        (ENNReal.toReal_le_of_le_ofReal (mul_nonneg hKt (he0 k).le) (hsubk k a y))
  have hukb : ∀ k a y, |semigroupSolution g (DPr k) a t y| ≤ M₀ := fun k a y => by
    unfold semigroupSolution
    rw [abs_neg]
    exact ((hRK k).cell a).abs_integral_dot_le hM₀.le y
  have hukm : ∀ k a, Measurable fun y => semigroupSolution g (DPr k) a t y := fun k a =>
    ((hRK k).cell a).measurable_integral_dot.neg
  have hεk : ∀ k a, |Y a + V k a| ≤ K₀ / Real.sqrt t * e k := fun k a => by
    have hi2 : Integrable fun y => semigroupSolution g (DPr k) a t y * K y :=
      hKi.bdd_mul (hukm k a).aestronglyMeasurable
        (Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hukb k a y))
    have hV : V k a = -∫ y, semigroupSolution g (DPr k) a t y * K y :=
      fluxPairing_localized_eq g (DPr k) t K a
    rw [hV, ← sub_eq_add_neg]
    show |(∫ y, u a t y * K y) - ∫ y, semigroupSolution g (DPr k) a t y * K y| ≤ _
    rw [← integral_sub (huK a) hi2]
    calc |∫ y, (u a t y * K y - semigroupSolution g (DPr k) a t y * K y)|
        ≤ ∫ y, |u a t y * K y - semigroupSolution g (DPr k) a t y * K y| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ y, K₀ / Real.sqrt t * e k * |K y| :=
          integral_mono ((huK a).sub hi2).abs (hKi.abs.const_mul _) fun y => by
            rw [← sub_mul, abs_mul]
            exact mul_le_mul_of_nonneg_right (huk k a y) (abs_nonneg _)
      _ = K₀ / Real.sqrt t * e k := by rw [integral_const_mul, hKabs, mul_one]
  -- `e_k ≤ cE 4^{-k} → 0`
  have hek : ∀ k, e k ≤ cE * (1 / 4) ^ k := fun k => by
    have h := exp_mul_pow_le (d := d) (le_max_right C93 1) k
    have h1 : (1 : ℝ) ≤ 2 ^ (k + 2) * Real.sqrt (2 ^ ((k + 2) * d)) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (Real.one_le_sqrt.2 (one_le_pow₀ (by norm_num)))
    calc e k ≤ e k * (2 ^ (k + 2) * Real.sqrt (2 ^ ((k + 2) * d))) :=
          le_mul_of_one_le_right (he0 k).le h1
      _ ≤ _ := h
  have hgeo : Tendsto (fun k : ℕ => cE * (1 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).const_mul cE
  have hεt : Tendsto (fun k => K₀ / Real.sqrt t * e k) atTop (𝓝 0) := by
    have he' : Tendsto e atTop (𝓝 0) := squeeze_zero (fun k => (he0 k).le) hek hgeo
    simpa using he'.const_mul (K₀ / Real.sqrt t)
  -- Steps 2 and 3: `|Ṽ_0| ≤ O₂(B₀ T)`, `|Ṽ_{k+1} - Ṽ_k| ≤ O₂(B₁ T 4^{-k})`
  set Γ := cΓ * s ^ (-1 - (d : ℝ) / 2) with hΓdef
  have hΓ0 : 0 < Γ := mul_pos hcΓ (Real.rpow_pos_of_pos hs0 _)
  set T := Real.sqrt (Real.sqrt t ^ d * s ^ (-1 - (d : ℝ) / 2)) with hTdef
  have hT0 : 0 < T := Real.sqrt_pos.2 (mul_pos (pow_pos hst _) (Real.rpow_pos_of_pos hs0 _))
  have hO0 : OsBound P (fun a => |V 0 a - ∫ a', V 0 a' ∂P|) 2 (B₀ * T) :=
    (hcore P g (fun a y z => DPr 0 a t y z) (r 0) M₀ K (gradient K) Γ (hRK 0) (hr1 0) hM₀
      hΓ0 hKm hKi hH1 hΓ).mono_scale
      (le_of_eq (cellScale_eq (div_mul_cancel₀ _ hst.ne') hcΓ.le 0))
  have hOk : ∀ k, OsBound P (fun a => |fluxPairing g (Dd k) K a -
      ∫ a', fluxPairing g (Dd k) K a' ∂P|) 2 (B₁ * T * (1 / 4) ^ k) := fun k => by
    have hMd : 0 < Md k := mul_pos (div_pos (by linarith) hst) (he0 k)
    have hMd' : Md k * Real.sqrt t = 2 * K₀ * e k := by
      simp only [hMddef]
      rw [mul_right_comm, div_mul_cancel₀ _ hst.ne']
    refine (hcore P g (Dd k) (r (k + 1)) (Md k) K (gradient K) Γ (hRD k) (hr1 _) hMd hΓ0 hKm hKi
      hH1 hΓ).mono_scale ?_
    rw [show Cc * Md k * r (k + 1) * Real.sqrt (r (k + 1) ^ d * Γ) = _ from
      cellScale_eq hMd' hcΓ.le (k + 1)]
    have hx : e k * (2 ^ (k + 1 + 1) * Real.sqrt (2 ^ ((k + 1 + 1) * d))) ≤ cE * (1 / 4) ^ k :=
      exp_mul_pow_le (le_max_right C93 1) k
    have hnn : 0 ≤ Cc * (2 * K₀) * Real.sqrt cΓ * T :=
      mul_nonneg (mul_nonneg (mul_nonneg hCc.le (by linarith)) (Real.sqrt_nonneg _)) hT0.le
    calc Cc * (2 * K₀ * e k) * 2 ^ (k + 1 + 1) * Real.sqrt (2 ^ ((k + 1 + 1) * d)) *
          Real.sqrt cΓ * Real.sqrt (Real.sqrt t ^ d * s ^ (-1 - (d : ℝ) / 2))
        = Cc * (2 * K₀) * Real.sqrt cΓ * T *
          (e k * (2 ^ (k + 1 + 1) * Real.sqrt (2 ^ ((k + 1 + 1) * d)))) := by
          rw [hTdef]
          ring
      _ ≤ Cc * (2 * K₀) * Real.sqrt cΓ * T * (cE * (1 / 4) ^ k) :=
          mul_le_mul_of_nonneg_left hx hnn
      _ = B₁ * T * (1 / 4) ^ k := by
          rw [hB₁def]
          ring
  -- Step 1 and Step 4
  have hTeq : T = t ^ ((d : ℝ) / 4) * s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) :=
    sqrt_pow_mul_rpow_eq ht0 hs0
  have hEY' : |∫ a, Y a ∂P| ≤ cY * T := by
    rw [hTeq]
    exact hEY P g G DxG DyG hD t ht s hts x
  have hθs : Summable fun k : ℕ => B₁ * T * (1 / 4 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hθsum : ∑' k : ℕ, B₁ * T * (1 / 4 : ℝ) ^ k = B₁ * T * (1 - 1 / 4)⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  have hY := osBound_of_telescope hYm hYi hVi hεt hεk hVd (mul_pos hcY hT0) hEY' hO0 hθs
    (by rw [hθsum]; exact mul_pos (mul_pos hB₁ hT0) (by norm_num)) hOk
  refine (hY.mono_scale (le_of_eq ?_)).aeOsBound_of_ae_eq EventuallyEq.rfl
  rw [hθsum, hTeq]
  ring

end QSH
