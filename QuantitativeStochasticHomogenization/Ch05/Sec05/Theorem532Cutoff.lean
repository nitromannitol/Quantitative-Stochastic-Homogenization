import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Duality
import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532Reduction
import QuantitativeStochasticHomogenization.Ch05.Sec04.NegativeSobolevCorrectorAt
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Interpolation
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianLatticeCellIntegration
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianLatticeCellMajorant
import QuantitativeStochasticHomogenization.Ch06.Sec01.StochasticSeries
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianWeightedEnergy
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatKernelThirdDerivative
import QuantitativeStochasticHomogenization.Ch04.Sec03.PeriodicAverages

/-!
# Theorem 5.32, step 2: the cut-off pairing tends to `0` in probability

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.32, the reduction (5.137) ⇐ (5.138) (AKM 15041-15055). The book writes

`r^{d/2}∫ F·∇(φ_e ∗ Φ_{r^η} - φ_e)(r·) = r^{d/2}∫ (F ∗ Φ_{r^{η-1}} - F)·(∇φ_e)(r·)`

and concludes "by the bound (5.136), and elementary estimates on the convergence of
`F ∗ Φ_{r^{η-1}}` to `F` in `H^γ(ℝ^d)`". This file proves that the right side tends to `0` in
probability (`tendsto_measure_correctorFluctuation_heatSmooth_sub`), for `F ∈ C_c^∞(ℝ^d; ℝ^d)` and
`η < 1`; `F ∗ Φ_{r^{η-1}}` is `heatSmoothVec ((r^{η-1})²) F`, since `Φ_ρ` is the heat kernel at
time `ρ²`.

The field `G_t = F ∗ Φ(t) - F` has Gaussian tails, so it is cut off (fill, ruled 02:34Z, option (b)
of the qa-188 question): `G_t = χG_t + (1 - χ)G_t` with `χ = 1` on `B_{2R} ⊇ supp F`.

* Near part (`tendsto_measure_near`): (5.136), in the form (4.126) on `B_1` at the scale `cr`
  (`negativeSobolevCorrectorAt_holds`, `ε = (cr)^{-1}`), paired with `χG_t(c·)` by the duality of
  `Theorem532Duality` (`abs_integral_dot_le_of_isSpatialTest`), and the convergence
  `‖χG_t(c·)‖_{H^m(B_1)} → 0` (`tendsto_integerSobolevTestNorm_cutoff_heatSmooth_sub`).
* Tail (`tendsto_measure_tail`, fill): `|(1 - χ)G_t| ≤ C t^{-d/2} e^{-1/(8t)} Φ_1`
  (`abs_cutoffTail_le`), and `∫ Φ_r |∇φ_e|² ≤ O_{1+δ}(C)` from (3.87) on the unit lattice cells and
  stationarity (`exists_corrector_grad_gaussian_square_energy`); `r^{d/2} t^{-d/2} e^{-1/(8t)} → 0`
  for `t = r^{2(η-1)}`.
* Glue by Lemma A.1 (`tendsto_measure_lt_abs_of_le_mul_sum`), as in
  `tendsto_limsup_measure_correctorFluctuation_meanPart`.

The left side of the printed identity, with the library form of `∇(φ_e ∗ Φ_{r^η})`, waits for the
steps that fix that form (T32g/T32d).
-/

open MeasureTheory Filter Module
open scoped Topology ENNReal ContDiff

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The componentwise heat smoothing `F ∗ Φ(t)` of a vector field. -/
def heatSmoothVec (t : ℝ) (F : Vec d → Vec d) : Vec d → Vec d :=
  fun x j => heatSmooth t (fun y => F y j) x

/-! ### Lemma A.1 in the form used for the glue -/

/-- (fill) If `|X_r| ≤ b_r Σᵢ (max(Y_{r,i}, 0) + 1)` almost surely with `Y_{r,i} ≤ O_s(θ)` and
`b_r → 0`, `b_r ≥ 0`, then `X_r → 0` in probability; by Lemma A.1. -/
theorem tendsto_measure_lt_abs_of_le_mul_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] {X : ℝ → Ω → ℝ} {Y : ℝ → ι → Ω → ℝ} {b : ℝ → ℝ}
    {s θ : ℝ} (hs : 0 < s) (hθ : 0 < θ) (hY : ∀ᶠ r in atTop, ∀ i, OsBound P (Y r i) s θ)
    (hb : Tendsto b atTop (𝓝 0)) (hb0 : ∀ᶠ r in atTop, 0 ≤ b r)
    (hX : ∀ᶠ r in atTop, ∀ᵐ w ∂P, |X r w| ≤ b r * ∑ i, (max (Y r i w) 0 + 1))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r => P {w | ε < |X r w|}) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hlim : Tendsto (fun M : ℝ => ENNReal.ofReal
      ((Fintype.card ι : ℝ) * (2 * Real.exp (-(M ^ s))))) atTop (𝓝 0) := by
    have h2 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_rpow_atTop hs)).const_mul
      2).const_mul (Fintype.card ι : ℝ)
    rw [mul_zero, mul_zero] at h2
    simpa using ENNReal.tendsto_ofReal h2
  obtain ⟨M, hM, hM1⟩ :=
    ((ENNReal.tendsto_nhds_zero.1 hlim η hη).and (eventually_ge_atTop (1 : ℝ))).exists
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hθM0 : 0 ≤ θ * M := (mul_pos hθ (by linarith)).le
  have hθM : 0 < θ * M + 1 := by linarith
  have hK : 0 < ((Fintype.card ι : ℝ) + 1) * (θ * M + 1) := mul_pos (by linarith) hθM
  have hc : 0 < ε / (((Fintype.card ι : ℝ) + 1) * (θ * M + 1)) := div_pos hε hK
  filter_upwards [hY, hb0, hX, hb.eventually (gt_mem_nhds hc)] with r hYr hbr hXr hbc
  calc P {w | ε < |X r w|} ≤ P (⋃ i, {w | θ * M ≤ Y r i w}) := by
        refine measure_mono_ae ?_
        filter_upwards [hXr] with w hw hlt
        change ε < |X r w| at hlt
        show w ∈ ⋃ i, {w | θ * M ≤ Y r i w}
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        by_contra hcon
        push Not at hcon
        have hsum : ∑ i, (max (Y r i w) 0 + 1) ≤ (Fintype.card ι : ℝ) * (θ * M + 1) := by
          calc ∑ i, (max (Y r i w) 0 + 1) ≤ ∑ _i : ι, (θ * M + 1) :=
                Finset.sum_le_sum fun i _ => by
                  have := max_le (hcon i).le hθM0
                  linarith
            _ = (Fintype.card ι : ℝ) * (θ * M + 1) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have h1 : b r * (((Fintype.card ι : ℝ) + 1) * (θ * M + 1)) < ε := by
          rwa [lt_div_iff₀ hK] at hbc
        have h2 : b r * ((Fintype.card ι : ℝ) * (θ * M + 1)) ≤
            b r * (((Fintype.card ι : ℝ) + 1) * (θ * M + 1)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hbr
        have h3 := mul_le_mul_of_nonneg_left hsum hbr
        linarith
    _ ≤ ∑ i, P {w | θ * M ≤ Y r i w} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : ι, ENNReal.ofReal (2 * Real.exp (-(M ^ s))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact (ofReal_measureReal (measure_ne_top _ _)).symm.trans_le
          (ENNReal.ofReal_le_ofReal ((hYr i).measureReal_ge_le (by linarith)))
    _ = ENNReal.ofReal ((Fintype.card ι : ℝ) * (2 * Real.exp (-(M ^ s)))) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul hn,
          ENNReal.ofReal_natCast]
    _ ≤ η := hM

/-! ### The Gaussian energy of corrector gradients -/

/-- (fill) **`∫ Φ_{y,r} |∇φ_e|² ≤ O_{1+δ}(C)` for `r ≥ 1`**: from (3.87) on the unit lattice cells
(`exists_corrector_grad_lattice_cell_tail`, which uses the stationarity of `∇φ_e`) and the
Gaussian cell weights; the corrector analogue of
`exists_fluxCorrector_gradient_gaussian_square_energy_tail`. -/
theorem exists_corrector_grad_gaussian_square_energy (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (hK : 1 < K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
        ∀ e : Vec d, euclideanNorm e = 1 → ∀ (φ : Corrector P e) (y : Vec d) (r : ℝ), 1 ≤ r →
          (∀ᵐ a ∂P, Integrable (fun x => heatKernel y r x * euclideanSq (φ.grad a x))) ∧
          OsBound P (fun a => ∫ x, heatKernel y r x * euclideanSq (φ.grad a x)) (1 + δ) C := by
  obtain ⟨ε, C, hε, hC, htail⟩ := exists_corrector_grad_lattice_cell_tail d hd K hK
  refine ⟨ε / 2, gaussianLatticeCellSumBound d * C ^ 2, by positivity,
    mul_pos (gaussianLatticeCellSumBound_pos d) (sq_pos_of_pos hC), ?_⟩
  intro P hP e he φ y r hr
  let : IsProbabilityMeasure P := hP.1
  obtain ⟨W, hW0, hW, hcell⟩ := htail P hP
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hwpos (z : LatticeIndex d) : 0 < gaussianLatticeCellWeight y r z := by
    unfold gaussianLatticeCellWeight
    exact mul_pos (gaussianLatticeCellFactor_pos d)
      (heatKernel_pos y (show 0 < 2 * r by positivity) (latticeShift z))
  have hscales : Summable (fun z => gaussianLatticeCellWeight y r z * C ^ 2) :=
    (summable_gaussianLatticeCellWeight y hr0).mul_right (C ^ 2)
  have hscalespos : 0 < ∑' z, gaussianLatticeCellWeight y r z * C ^ 2 :=
    hscales.tsum_pos (fun z => (mul_pos (hwpos z) (sq_pos_of_pos hC)).le) 0
      (mul_pos (hwpos 0) (sq_pos_of_pos hC))
  have hseries := osBound_tsum_of_summable_scale (P := P)
    (X := fun z a => gaussianLatticeCellWeight y r z * W (translate (latticeShift z) a) ^ 2)
    (θ := fun z => gaussianLatticeCellWeight y r z * C ^ 2)
    (s := 1 + ε / 2) (by linarith)
    (fun z a => mul_nonneg (hwpos z).le (sq_nonneg _)) hscales hscalespos
    (fun z => by
      have h := ((hW z).rpow (fun a => hW0 _) (by norm_num : (0 : ℝ) < 2)).const_mul (hwpos z)
      convert h using 1 <;> norm_num [Real.rpow_two]
      ring)
  have hpoint : ∀ᵐ a ∂P,
      Integrable (fun x => heatKernel y r x * euclideanSq (φ.grad a x)) ∧
      (∫ x, heatKernel y r x * euclideanSq (φ.grad a x)) ≤
        ∑' z, gaussianLatticeCellWeight y r z * W (translate (latticeShift z) a) ^ 2 := by
    filter_upwards [hseries.1, hcell e he φ] with a ha hc
    have hgm : Measurable (φ.grad a) :=
      φ.measurable_grad.comp (measurable_const.prodMk measurable_id)
    have hm : Measurable (fun x => euclideanSq (φ.grad a x)) := by
      simpa only [euclideanSq_eq_euclideanNorm_sq, Real.rpow_two, Function.comp_apply] using
        (measurable_euclideanNorm.comp hgm).pow_const (2 : ℝ)
    have hfi (z : LatticeIndex d) :
        IntegrableOn (fun x => euclideanSq (φ.grad a x)) (latticeCell 1 z) ∧
          (∫ x in latticeCell 1 z, euclideanSq (φ.grad a x)) ≤
            W (translate (latticeShift z) a) ^ 2 := by
      refine ⟨(hc z).1, ?_⟩
      have hnonneg : 0 ≤ ∫ x in latticeCell 1 z, euclideanSq (φ.grad a x) :=
        integral_nonneg fun x => euclideanSq_nonneg _
      nlinarith [Real.sq_sqrt hnonneg, hW0 (translate (latticeShift z) a), (hc z).2,
        Real.sqrt_nonneg (∫ x in latticeCell 1 z, euclideanSq (φ.grad a x))]
    exact integrable_heatKernel_mul_and_integral_le_tsum y hr hm
      (fun x => euclideanSq_nonneg _) (fun z => W (translate (latticeShift z) a) ^ 2)
      (fun z => sq_nonneg _) (fun z => (hfi z).1) (fun z => (hfi z).2) ha
  have hmeas : Measurable (fun a => ∫ x, heatKernel y r x * euclideanSq (φ.grad a x)) := by
    have hg : Measurable (fun p : CoefficientField d K × Vec d =>
        euclideanSq (φ.grad p.1 p.2)) := by
      simpa only [euclideanSq_eq_euclideanNorm_sq, Real.rpow_two, Function.comp_apply] using
        (measurable_euclideanNorm.comp φ.measurable_grad).pow_const (2 : ℝ)
    have hm := ((measurable_heatKernel_fixed y r).comp measurable_snd).mul hg
    exact (hm.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Vec d)))).measurable
  refine ⟨hpoint.mono fun a ha => ha.1, ?_⟩
  apply (hseries.2.of_le_ae hmeas (hpoint.mono fun a ha => ha.2)).mono_scale
  calc (∑' z, gaussianLatticeCellWeight y r z * C ^ 2) =
        (∑' z, gaussianLatticeCellWeight y r z) * C ^ 2 := by rw [tsum_mul_right]
    _ ≤ gaussianLatticeCellSumBound d * C ^ 2 :=
      mul_le_mul_of_nonneg_right (tsum_gaussianLatticeCellWeight_le y hr) (sq_nonneg C)

/-! ### Deterministic lemmas: the near part -/

theorem volume_originBall_one_ne_top : volume (originBall d 1) ≠ ⊤ := by
  rw [originBall_eq_ball]
  exact volume_ball_ne_top' 0 1

theorem measureReal_originBall_one_pos : 0 < volume.real (originBall d 1) := by
  rw [measureReal_def, originBall_eq_ball]
  exact ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' 0 1)

/-- For `h` continuous with compact support and `g` locally integrable, `x ↦ h(x) g_j(rx)` is
integrable. -/
theorem integrable_mul_comp_smul_apply {h : Vec d → ℝ} {g : Vec d → Vec d} (hc : Continuous h)
    (hs : HasCompactSupport h) (hg : LocallyIntegrable g volume) {r : ℝ} (hr : r ≠ 0)
    (j : Fin d) : Integrable (fun x => h x * g (r • x) j) := by
  have hi : Integrable (fun y => h (r⁻¹ • y) • g y) :=
    hg.integrable_smul_left_of_hasCompactSupport (hc.comp (continuous_const_smul _))
      (hs.comp_smul (inv_ne_zero hr))
  have hj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).integrable_comp hi
  refine (hj.comp_smul hr).congr (Eventually.of_forall fun x => ?_)
  simp [inv_smul_smul₀ hr]

/-- (fill) **The near pairing by duality**: if every `y ↦ H_j(cy)` is a test function in `B_1`
and `g` is locally integrable, then
`|∫ H(x)·g(rx) dx| ≤ c^d |B_1| Σ_j ‖g_j((rc)·)‖_{H^{-m}(B_1)} ‖H_j(c·)‖_{H^m(B_1)}`. -/
theorem abs_integral_dot_le_of_isSpatialTest {m : ℕ} {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    {H g : Vec d → Vec d} (hH : ∀ j, IsSpatialTest (originBall d 1) (fun y => H (c • y) j))
    (hg : LocallyIntegrable g volume)
    (hN : ∀ j, negativeIntegerSobolevNorm m (originBall d 1) (fun y => g ((r * c) • y) j) ≠ ⊤) :
    |∫ x, dot (H x) (g (r • x))| ≤ c ^ d * volume.real (originBall d 1) *
      ∑ j, (negativeIntegerSobolevNorm m (originBall d 1)
          (fun y => g ((r * c) • y) j)).toReal *
        integerSobolevTestNorm m (originBall d 1) (fun y => H (c • y) j) := by
  set U := originBall d 1 with hUdef
  have hU : volume.real U ≠ 0 := measureReal_originBall_one_pos.ne'
  have hHj : ∀ j, Continuous (fun x => H x j) ∧ HasCompactSupport (fun x => H x j) := by
    intro j
    have e : (fun x => H x j) = fun x => (fun y => H (c • y) j) (c⁻¹ • x) := by
      funext x
      simp [smul_inv_smul₀ hc.ne']
    rw [e]
    exact ⟨(hH j).1.continuous.comp (continuous_const_smul _),
      (hH j).2.1.comp_smul (inv_ne_zero hc.ne')⟩
  have hsplit : ∫ x, dot (H x) (g (r • x)) = ∑ j, ∫ x, H x j * g (r • x) j := by
    unfold dot
    exact integral_finsetSum _ fun j _ =>
      integrable_mul_comp_smul_apply (hHj j).1 (hHj j).2 hg hr.ne' j
  have hterm : ∀ j, ∫ x, H x j * g (r • x) j = c ^ d * (volume.real U *
      ⨍ y in U, g ((r * c) • y) j * H (c • y) j) := by
    intro j
    have h1 := Measure.integral_comp_smul (volume : Measure (Vec d))
      (fun x => H x j * g (r • x) j) c
    rw [finrank_fin_fun, abs_of_pos (inv_pos.mpr (pow_pos hc d)), smul_eq_mul] at h1
    have h2 : ∫ y, H (c • y) j * g (r • c • y) j =
        ∫ y in U, g ((r * c) • y) j * H (c • y) j := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [smul_smul]
        ring
      · intro y hy
        have : (fun y => H (c • y) j) y = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun y => H (c • y) j) (x := y)
            fun h => hy ((hH j).2.2 h)
        simp only at this
        simp [this]
    rw [setAverage_eq, smul_eq_mul, ← mul_assoc (volume.real U), mul_inv_cancel₀ hU, one_mul,
      ← h2, h1,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hc.ne'), one_mul]
  rw [hsplit, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [hterm j, abs_mul, abs_mul, abs_of_pos (pow_pos hc d), abs_of_nonneg measureReal_nonneg,
    ← mul_assoc]
  gcongr
  exact abs_setAverage_mul_le_negativeIntegerSobolevNorm (hH j) (hN j)

/-- `y ↦ χ(cy)(Φ(t) ∗ G - G)(cy)` is a test function in `B_1` when `χ` vanishes outside `B_ρ` and
`ρ < c`. -/
theorem isSpatialTest_cutoff_heatSmooth_sub {χ G : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) {ρ : ℝ} (hχρ : ∀ x, χ x ≠ 0 → euclideanNorm x ≤ ρ)
    (hG : ContDiff ℝ ∞ G) (hcG : HasCompactSupport G) {c t : ℝ} (hc : 0 < c) (hρc : ρ < c)
    (ht : 0 < t) :
    IsSpatialTest (originBall d 1)
      (fun y => χ (c • y) * (heatSmooth t G (c • y) - G (c • y))) := by
  refine ⟨(hχ.comp (contDiff_const_smul c)).mul
    (((contDiff_heatSmooth ht hG hcG).comp (contDiff_const_smul c)).sub
      (hG.comp (contDiff_const_smul c))), (hcχ.comp_smul hc.ne').mul_right, ?_⟩
  have hsub : Function.support (fun y => χ (c • y) * (heatSmooth t G (c • y) - G (c • y))) ⊆
      {y | euclideanNorm y ≤ ρ / c} := by
    intro y hy
    have h2 := hχρ _ (left_ne_zero_of_mul hy)
    rw [euclideanNorm_smul, abs_of_pos hc] at h2
    rw [Set.mem_ofPred_eq, le_div_iff₀ hc]
    linarith
  intro y hy
  have h := closure_minimal hsub (isClosed_le continuous_euclideanNorm continuous_const) hy
  exact lt_of_le_of_lt h ((div_lt_one hc).mpr hρc)

/-! ### Deterministic lemmas: the tail -/

/-- `Φ_r(rx) = r^{-d} Φ_1(x)`. -/
theorem heatKernel_zero_smul_one (x : Vec d) {r : ℝ} (hr : 0 < r) :
    heatKernel 0 r (r • x) = (r ^ d)⁻¹ * heatKernel 0 1 x := by
  simpa using heatKernel_zero_smul x hr one_pos

/-- `∫ Φ_1(x) g(rx) dx = ∫ Φ_r(y) g(y) dy`. -/
theorem integral_heatKernel_one_mul_comp_smul (g : Vec d → ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ x, heatKernel 0 1 x * g (r • x) = ∫ y, heatKernel 0 r y * g y := by
  have h := Measure.integral_comp_smul (volume : Measure (Vec d))
    (fun y => heatKernel 0 r y * g y) r
  simp only [heatKernel_zero_smul_one _ hr, mul_assoc, integral_const_mul, finrank_fin_fun] at h
  rw [abs_of_pos (inv_pos.mpr (pow_pos hr d)), smul_eq_mul] at h
  exact mul_left_cancel₀ (inv_ne_zero (pow_ne_zero d hr.ne')) h

/-- (fill) **The Gaussian tail of `Φ(t) ∗ f` away from the support**: if `f` vanishes outside
`B_R`, `R ≥ 1`, `|x| ≥ 2R` and `0 < t ≤ 1/8`, then
`|Φ(t) ∗ f(x)| ≤ ‖f‖_{L¹} t^{-d/2} e^{-1/(8t)} Φ_1(x)`. -/
theorem abs_heatSmooth_le_of_far {f : Vec d → ℝ} (hf : Integrable f) {R : ℝ} (hR : 1 ≤ R)
    (hfR : ∀ z, f z ≠ 0 → euclideanNorm z ≤ R) {t : ℝ} (ht : 0 < t) (ht8 : t ≤ 1 / 8)
    {x : Vec d} (hx : 2 * R ≤ euclideanNorm x) :
    |heatSmooth t f x| ≤ (∫ z, |f z|) * (t ^ (-(d : ℝ) / 2) * Real.exp (-(1 / (8 * t)))) *
      heatKernel 0 1 x := by
  set q : ℝ := euclideanSq x with hq
  set K : ℝ := (4 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-q / (16 * t)) with hK
  have hpt : ∀ y, |euclideanHeatKernel t y * f (x - y)| ≤ K * |f (x - y)| := by
    intro y
    have hk0 : 0 ≤ euclideanHeatKernel t y := by unfold euclideanHeatKernel; positivity
    rw [abs_mul, abs_of_nonneg hk0]
    by_cases h0 : f (x - y) = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h1 := hfR _ h0
    have h2 : euclideanNorm x ≤ euclideanNorm (x - y) + euclideanNorm y := by
      simpa using euclideanNorm_add_le (x - y) y
    have h3 : euclideanNorm x ≤ 2 * euclideanNorm y := by linarith
    have h5 : euclideanNorm x ^ 2 ≤ 4 * euclideanNorm y ^ 2 := by
      nlinarith [euclideanNorm_nonneg x]
    have h4 : q / (16 * t) ≤ euclideanSq y / (4 * t) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), hq, euclideanSq_eq_euclideanNorm_sq,
        euclideanSq_eq_euclideanNorm_sq]
      nlinarith [h5, ht]
    rw [hK]
    unfold euclideanHeatKernel
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    rw [neg_div, neg_div]
    linarith
  have hint : Integrable (fun y => K * |f (x - y)|) := ((hf.comp_sub_left x).abs).const_mul K
  rw [heatSmooth_apply]
  have hA : 0 ≤ ∫ z, |f z| := integral_nonneg fun _ => abs_nonneg _
  calc |∫ y, euclideanHeatKernel t y * f (x - y)| ≤ ∫ y, K * |f (x - y)| := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le hint
          (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hpt y)
    _ = K * ∫ z, |f z| := by
        rw [integral_const_mul, integral_sub_left_eq_self (fun z => |f z|)]
    _ ≤ _ := by
        rw [mul_comm K, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hA
        have hq4 : 4 ≤ q := by
          rw [hq, euclideanSq_eq_euclideanNorm_sq]
          nlinarith
        have key : 2 + 4 * t * q ≤ q := by
          nlinarith [mul_le_mul_of_nonneg_right ht8 (by linarith : (0 : ℝ) ≤ q)]
        have hsplit : 1 / (8 * t) + q / 4 = (2 + 4 * t * q) / (16 * t) := by
          rw [div_add_div _ _ (by positivity) (by norm_num),
            div_eq_div_iff (by positivity) (by positivity)]
          ring
        have hexp : -q / (16 * t) ≤ -(1 / (8 * t)) + -q / 4 := by
          have : (2 + 4 * t * q) / (16 * t) ≤ q / (16 * t) :=
            div_le_div_of_nonneg_right key (by positivity)
          rw [neg_div, neg_div]
          linarith
        have hk1 : heatKernel 0 1 x = (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-q / 4) := by
          simp [heatKernel, euclideanHeatKernel, hq]
        rw [hk1, hK, Real.mul_rpow (by positivity) ht.le]
        calc (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) * Real.exp (-q / (16 * t))
            ≤ (4 * Real.pi) ^ (-(d : ℝ) / 2) * t ^ (-(d : ℝ) / 2) *
                (Real.exp (-(1 / (8 * t))) * Real.exp (-q / 4)) := by
              rw [← Real.exp_add]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
          _ = _ := by ring

/-- (fill) `|(1 - χ)(Φ(t) ∗ G - G)| ≤ ‖G‖_{L¹} t^{-d/2} e^{-1/(8t)} Φ_1` when `G` vanishes outside
`B_R`, `χ = 1` on `B_{2R}`, `0 ≤ χ ≤ 1` and `0 < t ≤ 1/8`. -/
theorem abs_cutoffTail_le {χ G : Vec d → ℝ} (hG : Integrable G) {R : ℝ} (hR : 1 ≤ R)
    (hGR : ∀ z, G z ≠ 0 → euclideanNorm z ≤ R) (hχ1 : ∀ x, euclideanNorm x < 2 * R → χ x = 1)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχle : ∀ x, χ x ≤ 1) {t : ℝ} (ht : 0 < t) (ht8 : t ≤ 1 / 8)
    (x : Vec d) :
    |(1 - χ x) * (heatSmooth t G x - G x)| ≤
      (∫ z, |G z|) * (t ^ (-(d : ℝ) / 2) * Real.exp (-(1 / (8 * t)))) * heatKernel 0 1 x := by
  by_cases hx : euclideanNorm x < 2 * R
  · rw [hχ1 x hx, sub_self, zero_mul, abs_zero]
    exact mul_nonneg (mul_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity))
      (heatKernel_nonneg _ _ _)
  push Not at hx
  have hGx : G x = 0 := by
    by_contra h
    have := hGR x h
    linarith
  rw [hGx, sub_zero, abs_mul, abs_of_nonneg (by linarith [hχle x])]
  calc (1 - χ x) * |heatSmooth t G x| ≤ 1 * |heatSmooth t G x| :=
        mul_le_mul_of_nonneg_right (by linarith [hχ0 x]) (abs_nonneg _)
    _ ≤ _ := by
        rw [one_mul]
        exact abs_heatSmooth_le_of_far hG hR hGR ht ht8 hx

/-- (fill) **The tail pairing**: if `|H| ≤ B Φ_1` and `g = Σᵢ cᵢ gᵢ` almost everywhere with
`Φ_r |gᵢ|²` integrable, then `x ↦ H(x)·g(rx)` is integrable and
`|∫ H(x)·g(rx) dx| ≤ B Σᵢ |cᵢ| (1 + ∫ Φ_r |gᵢ|²)`. -/
theorem integrable_and_abs_integral_dot_le_heatKernel {ι : Type*} [Fintype ι]
    {H g : Vec d → Vec d} {c : ι → ℝ} {gs : ι → Vec d → Vec d} {B r : ℝ} (hr : 0 < r)
    (hB : 0 ≤ B) (hHc : Continuous H) (hH : ∀ x, euclideanNorm (H x) ≤ B * heatKernel 0 1 x)
    (hgm : Measurable g) (hg : ∀ᵐ y, g y = ∑ i, c i • gs i y)
    (hgs : ∀ i, Integrable (fun y => heatKernel 0 r y * euclideanSq (gs i y))) :
    Integrable (fun x => dot (H x) (g (r • x))) ∧
      |∫ x, dot (H x) (g (r • x))| ≤
        B * ∑ i, |c i| * (1 + ∫ y, heatKernel 0 r y * euclideanSq (gs i y)) := by
  have hgs' : ∀ i, Integrable (fun x => heatKernel 0 1 x * euclideanSq (gs i (r • x))) := by
    intro i
    refine (((hgs i).comp_smul hr.ne').const_mul (r ^ d)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [heatKernel_zero_smul_one x hr]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hr.ne'), one_mul]
  have hgi : ∀ i, Integrable (fun x => |c i| *
      (heatKernel 0 1 x + heatKernel 0 1 x * euclideanSq (gs i (r • x)))) := fun i =>
    ((integrable_heatKernel 0 one_pos).add (hgs' i)).const_mul |c i|
  have hMi : Integrable (fun x => B * ∑ i, |c i| *
      (heatKernel 0 1 x + heatKernel 0 1 x * euclideanSq (gs i (r • x)))) :=
    (integrable_finsetSum _ fun i _ => hgi i).const_mul B
  have hmeas : AEStronglyMeasurable (fun x => dot (H x) (g (r • x))) volume := by
    refine Measurable.aestronglyMeasurable ?_
    unfold dot
    exact Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp hHc.measurable).mul
      ((measurable_pi_apply j).comp (hgm.comp (measurable_const_smul r)))
  have hle : ∀ᵐ x, ‖dot (H x) (g (r • x))‖ ≤ B * ∑ i, |c i| *
      (heatKernel 0 1 x + heatKernel 0 1 x * euclideanSq (gs i (r • x))) := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul volume hr.ne').ae hg] with x hx
    rw [Real.norm_eq_abs, hx]
    have h0 := heatKernel_nonneg (0 : Vec d) 1 x
    calc |dot (H x) (∑ i, c i • gs i (r • x))|
        ≤ euclideanNorm (H x) * euclideanNorm (∑ i, c i • gs i (r • x)) :=
          BaseExponent.abs_dot_le _ _
      _ ≤ (B * heatKernel 0 1 x) * ∑ i, |c i| * (1 + euclideanSq (gs i (r • x))) := by
          refine mul_le_mul (hH x) ?_ (euclideanNorm_nonneg _) (by positivity)
          refine (euclideanNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [euclideanNorm_smul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [euclideanSq_eq_euclideanNorm_sq]
          nlinarith [sq_nonneg (euclideanNorm (gs i (r • x)) - 1)]
      _ = B * ∑ i, |c i| *
            (heatKernel 0 1 x + heatKernel 0 1 x * euclideanSq (gs i (r • x))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨hMi.mono' hmeas hle, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hMi hle).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_finsetSum _ fun i _ => hgi i]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_add (integrable_heatKernel 0 one_pos) (hgs' i),
    integral_heatKernel 0 one_pos,
    integral_heatKernel_one_mul_comp_smul (fun y => euclideanSq (gs i y)) hr]

/-! ### The near part: (4.126) and duality -/

private theorem dot_smul_right_cutoff (v w : Vec d) (c : ℝ) : dot v (c • w) = c * dot v w := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- (fill) **The near part** of the cutoff argument: for `χ` smooth, vanishing outside `B_ρ`, and
`t(r) → 0⁺`, `r^{d/2}∫ χ(x)(F ∗ Φ(t(r)) - F)(x)·∇φ_e(rx) dx → 0` in probability; by (4.126) on
`B_1` at the scale `(ρ + 3)r` (the bound (5.136)) and the duality of the normalized norms. -/
theorem tendsto_measure_near (hd : 2 ≤ d) (hΛ : 1 < Λ) {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (S : HomogenizationData P) (e : Vec d) {F : Vec d → Vec d}
    (hF : ContDiff ℝ ∞ F) (hFs : HasCompactSupport F) {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : HasCompactSupport χ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hχρ : ∀ x, χ x ≠ 0 → euclideanNorm x ≤ ρ)
    {τ : ℝ → ℝ} (hτ : Tendsto τ atTop (𝓝[>] 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r => P {a | ε < |r ^ ((d : ℝ) / 2) * ∫ x,
      dot (χ x • (heatSmoothVec (τ r) F x - F x)) ((S.corrector e).grad a (r • x))|})
      atTop (𝓝 0) := by
  have := hP.1
  set c : ℝ := ρ + 3 with hcdef
  have hc : 0 < c := by linarith
  set U := originBall d 1 with hUdef
  have hFj : ∀ j, ContDiff ℝ ∞ (fun y => F y j) := fun j => contDiff_pi.1 hF j
  have hcFj : ∀ j, HasCompactSupport (fun y => F y j) := fun j =>
    hFs.comp_left (g := fun w : Vec d => w j) rfl
  obtain ⟨C₁, hC₁, h426⟩ := negativeSobolevCorrectorAt_holds d hd Λ 1 hΛ one_pos one_lt_two d
    (by have : (0 : ℝ) < d := by positivity
        linarith)
  obtain ⟨S', hS'⟩ := h426 P hP
  set κ : ℝ := (2 * (euclideanNorm e + 1))⁻¹ with hκdef
  have hen := euclideanNorm_nonneg e
  have hκ : 0 < κ := by positivity
  have he' : euclideanNorm (κ • e) < 1 := by
    rw [euclideanNorm_smul, abs_of_pos hκ, hκdef, inv_mul_lt_iff₀ (by positivity)]
    linarith
  have hA1 : ∀ᵐ a ∂P, ∀ᵐ y ∂(volume : Measure (Vec d)),
      (S.corrector e).grad a y = κ⁻¹ • (S'.corrector (κ • e)).grad a y := by
    filter_upwards [Corrector.ae_grad_eq hd hΛ.le hP (S.corrector e) (S.linearize.corrector e),
      Corrector.ae_grad_eq hd hΛ.le hP (S.linearize.corrector (κ • e)) (S'.corrector (κ • e))]
      with a h1 h2
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy1, ← hy2, HomogenizationData.linearize_grad, HomogenizationData.linearize_grad,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, smul_smul, ← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul]
  have hZex : ∀ r : ℝ, ∃ Z : CoefficientField d Λ → ℝ, 1 ≤ r →
      OsBound P Z 1 (C₁ * (r * c)⁻¹ ^ ((d : ℝ) / 2)) ∧
      ∀ᵐ a ∂P, vectorNegativeIntegerSobolevNorm d U
        (fun x => (S'.corrector (κ • e)).grad a ((r * c) • x)) ≤ ENNReal.ofReal (Z a) := by
    intro r
    by_cases hr : 1 ≤ r
    · have hrc0 : 0 < r * c := mul_pos (by linarith) hc
      have hrc : 0 < (r * c)⁻¹ := inv_pos.mpr hrc0
      have hc3 : 3 ≤ c := by linarith
      have hrc2 : (r * c)⁻¹ < 1 / 2 := by
        rw [inv_lt_comm₀ hrc0 (by norm_num)]
        norm_num
        nlinarith
      obtain ⟨Z, -, hZ, hae⟩ := hS' (κ • e) he' (r * c)⁻¹ hrc hrc2
      refine ⟨Z, fun _ => ⟨hZ, hae.mono fun a ha => ?_⟩⟩
      rw [inv_inv] at ha
      exact le_trans le_self_add ha
    · exact ⟨0, fun h => absurd h hr⟩
  choose Z hZ using hZex
  set ψ : ℝ → Fin d → Vec d → ℝ := fun r j y =>
    χ (c • y) * (heatSmooth (τ r) (fun z => F z j) (c • y) - F (c • y) j) with hψdef
  set b : ℝ → ℝ := fun r => κ⁻¹ * (c ^ d * volume.real U) *
    ∑ j, integerSobolevTestNorm d U (ψ r j) with hbdef
  have hb : Tendsto b atTop (𝓝 0) := by
    have h := (tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun j _ =>
      (tendsto_integerSobolevTestNorm_cutoff_heatSmooth_sub hχ hχs (hFj j) (hcFj j) c d
        volume_originBall_one_ne_top).comp hτ).const_mul (κ⁻¹ * (c ^ d * volume.real U))
    simp only [Finset.sum_const_zero, mul_zero] at h
    exact h
  have hcv : 0 ≤ c ^ d * volume.real U := mul_nonneg (pow_pos hc d).le measureReal_nonneg
  have hb0 : ∀ r, 0 ≤ b r := fun r =>
    mul_nonneg (mul_nonneg (inv_pos.mpr hκ).le hcv)
      (Finset.sum_nonneg fun j _ => integerSobolevTestNorm_nonneg _ _ _)
  have hτpos : ∀ᶠ r in atTop, 0 < τ r := hτ.eventually self_mem_nhdsWithin
  refine tendsto_measure_lt_abs_of_le_mul_sum (ι := Unit)
    (Y := fun r _ a => r ^ ((d : ℝ) / 2) * Z r a) (b := b) (s := 1)
    (θ := C₁ * (c ^ ((d : ℝ) / 2))⁻¹) one_pos
    (mul_pos hC₁ (inv_pos.mpr (Real.rpow_pos_of_pos hc _))) ?_ hb
    (Eventually.of_forall hb0) ?_ hε
  · filter_upwards [eventually_ge_atTop 1] with r hr _
    have hr0 : 0 < r := by linarith
    refine ((hZ r hr).1.const_mul (Real.rpow_pos_of_pos hr0 _)).mono_scale (le_of_eq ?_)
    rw [Real.inv_rpow (mul_pos hr0 hc).le, Real.mul_rpow hr0.le hc.le]
    have h1 : 0 < r ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hr0 _
    have h2 : 0 < c ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hc _
    field_simp
  · filter_upwards [eventually_ge_atTop 1, hτpos] with r hr htr
    have hr0 : 0 < r := by linarith
    filter_upwards [hA1, (hZ r hr).2, (S'.corrector (κ • e)).ae_locallyIntegrable_grad]
      with a ha1 haZ hloc
    set g' := (S'.corrector (κ • e)).grad a
    set H : Vec d → Vec d := fun x => χ x • (heatSmoothVec (τ r) F x - F x) with hHdef
    have hcongr : ∫ x, dot (H x) ((S.corrector e).grad a (r • x)) =
        κ⁻¹ * ∫ x, dot (H x) (g' (r • x)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [(Measure.quasiMeasurePreserving_smul volume hr0.ne').ae ha1] with x hx
      rw [hx, dot_smul_right_cutoff]
    have hH : ∀ j, IsSpatialTest U (fun y => H (c • y) j) := fun j =>
      isSpatialTest_cutoff_heatSmooth_sub hχ hχs hχρ (hFj j) (hcFj j) hc (by linarith) htr
    unfold vectorNegativeIntegerSobolevNorm at haZ
    set N : Fin d → ℝ≥0∞ := fun j =>
      negativeIntegerSobolevNorm d U (fun y => g' ((r * c) • y) j) with hNdef
    have hNtop : ∀ j, N j ≠ ⊤ := fun j =>
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        ((Finset.single_le_sum (fun k _ => zero_le) (Finset.mem_univ j)).trans haZ)
    have hNsum : ∑ j, (N j).toReal ≤ max (Z r a) 0 := by
      rw [← ENNReal.toReal_sum fun j _ => hNtop j, ← ENNReal.toReal_ofReal']
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top haZ
    have hdual := abs_integral_dot_le_of_isSpatialTest (m := d) hc hr0 hH hloc hNtop
    have hNψ : ∑ j, (N j).toReal * integerSobolevTestNorm d U (fun y => H (c • y) j) ≤
        max (Z r a) 0 * ∑ j, integerSobolevTestNorm d U (ψ r j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_
        (integerSobolevTestNorm_nonneg _ _ _)
      exact (Finset.single_le_sum (fun k _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)).trans
        hNsum
    have hrp : 0 < r ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hr0 _
    change |r ^ ((d : ℝ) / 2) * ∫ x, dot (H x) ((S.corrector e).grad a (r • x))| ≤ _
    rw [hcongr, abs_mul, abs_mul, abs_of_pos hrp, abs_of_pos (inv_pos.mpr hκ)]
    calc r ^ ((d : ℝ) / 2) * (κ⁻¹ * |∫ x, dot (H x) (g' (r • x))|)
        ≤ r ^ ((d : ℝ) / 2) * (κ⁻¹ * (c ^ d * volume.real U *
            (max (Z r a) 0 * ∑ j, integerSobolevTestNorm d U (ψ r j)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hdual.trans (mul_le_mul_of_nonneg_left hNψ hcv)) (inv_pos.mpr hκ).le) hrp.le
      _ = b r * (r ^ ((d : ℝ) / 2) * max (Z r a) 0) := by
          simp only [hbdef]
          ring
      _ ≤ b r * (r ^ ((d : ℝ) / 2) * max (Z r a) 0 + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (hb0 r)
      _ = b r * ∑ _i : Unit, (max (r ^ ((d : ℝ) / 2) * Z r a) 0 + 1) := by
          rw [Finset.univ_unique, Finset.sum_singleton, mul_max_of_nonneg _ _ hrp.le, mul_zero]

/-! ### The tail: Gaussian decay and the Gaussian energy -/

/-- (fill) **The tail** of the cutoff argument: if `F` is smooth with compact support in `B_R`,
`χ = 1` on `B_{2R}`, `0 ≤ χ ≤ 1`, `0 < t(r) ≤ 1/8` eventually and
`r^{d/2} t^{-d/2} e^{-1/(8t)} → 0`, then `x ↦ (1 - χ(x))(F ∗ Φ(t) - F)(x)·∇φ_e(rx)` is integrable
and its integral times `r^{d/2}` tends to `0` in probability; by `abs_cutoffTail_le` and the
Gaussian energy `exists_corrector_grad_gaussian_square_energy` of `∇φ_{e_i}`. -/
theorem tendsto_measure_tail (hd : 2 ≤ d) (hΛ : 1 < Λ) {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (S : HomogenizationData P) (e : Vec d) {F : Vec d → Vec d}
    (hF : ContDiff ℝ ∞ F) (hFs : HasCompactSupport F) {R : ℝ} (hR : 1 ≤ R)
    (hFR : ∀ z, F z ≠ 0 → euclideanNorm z ≤ R) {χ : Vec d → ℝ} (hχc : Continuous χ)
    (hχ1 : ∀ x, euclideanNorm x < 2 * R → χ x = 1) (hχ0 : ∀ x, 0 ≤ χ x) (hχle : ∀ x, χ x ≤ 1)
    {τ : ℝ → ℝ} (hτ : ∀ᶠ r in atTop, 0 < τ r ∧ τ r ≤ 1 / 8)
    (hτlim : Tendsto (fun r => r ^ ((d : ℝ) / 2) *
      (τ r ^ (-(d : ℝ) / 2) * Real.exp (-(1 / (8 * τ r))))) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ r in atTop, ∀ᵐ a ∂P, Integrable (fun x => dot ((1 - χ x) •
      (heatSmoothVec (τ r) F x - F x)) ((S.corrector e).grad a (r • x)))) ∧
    Tendsto (fun r => P {a | ε < |r ^ ((d : ℝ) / 2) * ∫ x, dot ((1 - χ x) •
      (heatSmoothVec (τ r) F x - F x)) ((S.corrector e).grad a (r • x))|}) atTop (𝓝 0) := by
  have := hP.1
  have hFj : ∀ j, ContDiff ℝ ∞ (fun y => F y j) := fun j => contDiff_pi.1 hF j
  have hcFj : ∀ j, HasCompactSupport (fun y => F y j) := fun j =>
    hFs.comp_left (g := fun w : Vec d => w j) rfl
  have hiFj : ∀ j, Integrable (fun y => F y j) := fun j =>
    (hFj j).continuous.integrable_of_hasCompactSupport (hcFj j)
  have hFRj : ∀ j z, F z j ≠ 0 → euclideanNorm z ≤ R := fun j z h =>
    hFR z fun h0 => h (by rw [h0]; rfl)
  obtain ⟨δ, C₂, hδ, hC₂, hGE⟩ := exists_corrector_grad_gaussian_square_energy d hd Λ hΛ
  set A : ℝ := ∑ j, ∫ z, |F z j| with hAdef
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => integral_nonneg fun _ => abs_nonneg _
  set D : ℝ → ℝ := fun r => τ r ^ (-(d : ℝ) / 2) * Real.exp (-(1 / (8 * τ r))) with hDdef
  have hA2 : ∀ᵐ a ∂P, ∀ᵐ y ∂(volume : Measure (Vec d)),
      (S.corrector e).grad a y = ∑ i, e i • (S.corrector (unitVector i)).grad a y := by
    filter_upwards [Corrector.ae_grad_eq hd hΛ.le hP (S.corrector e) (S.linearize.corrector e)]
      with a h1
    filter_upwards [h1] with y hy
    rw [hy, HomogenizationData.linearize_grad]
  -- the deterministic tail bound, for every `r ≥ 1` with `0 < t(r) ≤ 1/8`
  have hdet : ∀ r : ℝ, 1 ≤ r → 0 < τ r → τ r ≤ 1 / 8 → ∀ᵐ a ∂P,
      Integrable (fun x => dot ((1 - χ x) • (heatSmoothVec (τ r) F x - F x))
        ((S.corrector e).grad a (r • x))) ∧
      |∫ x, dot ((1 - χ x) • (heatSmoothVec (τ r) F x - F x))
        ((S.corrector e).grad a (r • x))| ≤
        Real.sqrt d * (A * D r) * ∑ i, |e i| * (1 + ∫ y, heatKernel 0 r y *
          euclideanSq ((S.corrector (unitVector i)).grad a y)) := by
    intro r hr ht ht8
    have hr0 : 0 < r := by linarith
    have hint : ∀ᵐ a ∂P, ∀ i, Integrable (fun y => heatKernel 0 r y *
        euclideanSq ((S.corrector (unitVector i)).grad a y)) :=
      ae_all_iff.mpr fun i =>
        (hGE P hP _ (euclideanNorm_unitVector_eq_one i) (S.corrector (unitVector i)) 0 r hr).1
    filter_upwards [hA2, hint] with a ha hi
    have hHc : Continuous (fun x => (1 - χ x) • (heatSmoothVec (τ r) F x - F x)) :=
      (continuous_const.sub hχc).smul (continuous_pi fun j =>
        (contDiff_heatSmooth ht (hFj j) (hcFj j)).continuous.sub (hFj j).continuous)
    have hD : 0 ≤ D r := by
      simp only [hDdef]
      positivity
    refine integrable_and_abs_integral_dot_le_heatKernel hr0
      (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hA hD)) hHc
      (fun x => ?_) ((S.corrector e).measurable_grad.comp (measurable_const.prodMk measurable_id))
      ha hi
    have hj : ∀ j, |((1 - χ x) • (heatSmoothVec (τ r) F x - F x)) j| ≤
        A * D r * heatKernel 0 1 x := by
      intro j
      have h := abs_cutoffTail_le (hiFj j) hR (hFRj j) hχ1 hχ0 hχle ht ht8 x
      refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hD)
        (heatKernel_nonneg _ _ _))
      exact Finset.single_le_sum (f := fun k => ∫ z, |F z k|)
        (fun k _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ j)
    have := euclideanNorm_le_sqrt_mul_of_abs_le hj
    linarith [this, show Real.sqrt d * (A * D r * heatKernel 0 1 x) =
      Real.sqrt d * (A * D r) * heatKernel 0 1 x by ring]
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1, hτ] with r hr ht
    exact (hdet r hr ht.1 ht.2).mono fun a ha => ha.1
  · obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = ∑ i, |e i| + 1 := ⟨_, rfl⟩
    have hE : 0 < E := by
      rw [hEdef]
      positivity
    refine tendsto_measure_lt_abs_of_le_mul_sum (ι := Fin d)
      (Y := fun r i a => ∫ y, heatKernel 0 r y *
        euclideanSq ((S.corrector (unitVector i)).grad a y))
      (b := fun r => r ^ ((d : ℝ) / 2) * (Real.sqrt d * (A * D r) * E)) (s := 1 + δ) (θ := C₂)
      (by linarith) hC₂ ?_ ?_ ?_ ?_ hε
    · filter_upwards [eventually_ge_atTop 1] with r hr i
      exact (hGE P hP _ (euclideanNorm_unitVector_eq_one i) (S.corrector (unitVector i)) 0 r
        hr).2
    · have h := hτlim.const_mul (Real.sqrt d * A * E)
      rw [mul_zero] at h
      refine h.congr fun r => ?_
      simp only [hDdef]
      ring
    · filter_upwards [eventually_ge_atTop 1, hτ] with r hr ht
      have hD : 0 ≤ D r := by
        have := ht.1
        simp only [hDdef]
        positivity
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hA hD)) hE.le)
    · filter_upwards [eventually_ge_atTop 1, hτ] with r hr ht
      have hr0 : 0 < r := by linarith
      have hD : 0 ≤ D r := by
        have := ht.1
        simp only [hDdef]
        positivity
      have hB : 0 ≤ Real.sqrt d * (A * D r) := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hA hD)
      filter_upwards [hdet r hr ht.1 ht.2] with a ha
      have hrp : 0 < r ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hr0 _
      rw [abs_mul, abs_of_pos hrp, mul_assoc (r ^ ((d : ℝ) / 2))]
      refine mul_le_mul_of_nonneg_left (ha.2.trans ?_) hrp.le
      refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hB).trans_eq
        (show Real.sqrt d * (A * D r) * ∑ i, E * (max (∫ y, heatKernel 0 r y *
          euclideanSq ((S.corrector (unitVector i)).grad a y)) 0 + 1) = _ by
            rw [← Finset.mul_sum]; ring)
      have hei : |e i| ≤ E := by
        have := Finset.single_le_sum (f := fun k => |e k|) (fun k _ => abs_nonneg _)
          (Finset.mem_univ i)
        rw [hEdef]
        linarith
      have h1 : (1 : ℝ) + ∫ y, heatKernel 0 r y *
          euclideanSq ((S.corrector (unitVector i)).grad a y) ≤
          max (∫ y, heatKernel 0 r y *
            euclideanSq ((S.corrector (unitVector i)).grad a y)) 0 + 1 := by
        linarith [le_max_left (∫ y, heatKernel 0 r y *
          euclideanSq ((S.corrector (unitVector i)).grad a y)) 0]
      calc |e i| * (1 + ∫ y, heatKernel 0 r y *
            euclideanSq ((S.corrector (unitVector i)).grad a y))
          ≤ |e i| * (max (∫ y, heatKernel 0 r y *
            euclideanSq ((S.corrector (unitVector i)).grad a y)) 0 + 1) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ ≤ E * (max (∫ y, heatKernel 0 r y *
            euclideanSq ((S.corrector (unitVector i)).grad a y)) 0 + 1) :=
            mul_le_mul_of_nonneg_right hei (by positivity)

/-! ### The cutoff argument -/

/-- A radius `R ≥ 1` with `F = 0` outside `B_R`. -/
theorem exists_one_le_radius_of_hasCompactSupport {F : Vec d → Vec d}
    (hF : HasCompactSupport F) : ∃ R : ℝ, 1 ≤ R ∧ ∀ x, F x ≠ 0 → euclideanNorm x ≤ R := by
  obtain ⟨R0, hR0⟩ := (hF.isCompact.image continuous_euclideanNorm).bddAbove
  exact ⟨max R0 1, le_max_right _ _, fun x hx =>
    (hR0 (Set.mem_image_of_mem _ (subset_tsupport _ hx))).trans (le_max_left _ _)⟩

/-- (fill) **The cut-off pairing tends to `0` in probability**, for a general time `t(r) → 0⁺`
with `r^{d/2} t^{-d/2} e^{-1/(8t)} → 0`: `r^{d/2}∫ (F ∗ Φ(t(r)) - F)(x)·∇φ_e(rx) dx → 0`.
The field is split by a cutoff `χ = 1` on `B_{2R}` (`ContDiffBump`), into the near part
(`tendsto_measure_near`) and the tail (`tendsto_measure_tail`). -/
theorem tendsto_measure_correctorFluctuation_heatSmoothVec_sub (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P)
    (e : Vec d) {F : Vec d → Vec d} (hF : ContDiff ℝ ∞ F) (hFs : HasCompactSupport F)
    {τ : ℝ → ℝ} (hτ : Tendsto τ atTop (𝓝[>] 0))
    (hτlim : Tendsto (fun r => r ^ ((d : ℝ) / 2) *
      (τ r ^ (-(d : ℝ) / 2) * Real.exp (-(1 / (8 * τ r))))) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r => P {a | ε < |correctorFluctuation S e r
      (fun x => heatSmoothVec (τ r) F x - F x) a|}) atTop (𝓝 0) := by
  have := hP.1
  obtain ⟨R, hR, hFR⟩ := exists_one_le_radius_of_hasCompactSupport hFs
  let χb : ContDiffBump (0 : Vec d) := ⟨2 * R, 3 * R, by positivity, by linarith⟩
  have hχ1 : ∀ x, euclideanNorm x < 2 * R → χb x = 1 := fun x hx =>
    χb.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (((pi_norm_le_iff_of_nonneg
      (euclideanNorm_nonneg x)).2 fun i => by
        rw [Real.norm_eq_abs]; exact abs_apply_le_euclideanNorm x i).trans hx.le))
  have hχρ : ∀ x, χb x ≠ 0 → euclideanNorm x ≤ Real.sqrt d * (3 * R) := by
    intro x hx
    have hx' : x ∈ Function.support χb := hx
    rw [χb.support_eq, mem_ball_zero_iff] at hx'
    refine euclideanNorm_le_sqrt_mul_of_abs_le fun i => ?_
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans hx'.le
  have hτ0 : ∀ᶠ r in atTop, 0 < τ r ∧ τ r ≤ 1 / 8 :=
    (hτ.eventually self_mem_nhdsWithin).and
      ((tendsto_nhdsWithin_iff.1 hτ).1.eventually (ge_mem_nhds (by norm_num)))
  have hFj : ∀ j, ContDiff ℝ ∞ (fun y => F y j) := fun j => contDiff_pi.1 hF j
  have hcFj : ∀ j, HasCompactSupport (fun y => F y j) := fun j =>
    hFs.comp_left (g := fun w : Vec d => w j) rfl
  obtain ⟨htailI, htail⟩ := tendsto_measure_tail hd hΛ hP S e hF hFs hR hFR
    (χ := χb) χb.continuous hχ1 (fun x => χb.nonneg) (fun x => χb.le_one) hτ0 hτlim
    (half_pos hε)
  have hnear := tendsto_measure_near hd hΛ hP S e hF hFs (χ := χb) χb.contDiff
    χb.hasCompactSupport (by positivity) hχρ hτ (half_pos hε)
  have hsum := hnear.add htail
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [htailI, hτ0, eventually_gt_atTop (0 : ℝ)] with r hI ht hr0
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [hI, (S.corrector e).ae_locallyIntegrable_grad] with a ha hloc hlt
  change ε < |correctorFluctuation S e r _ a| at hlt
  have hGc : Continuous (fun x => heatSmoothVec (τ r) F x - F x) :=
    continuous_pi fun j =>
      (contDiff_heatSmooth ht.1 (hFj j) (hcFj j)).continuous.sub (hFj j).continuous
  have hnI : Integrable (fun x => dot (χb x • (heatSmoothVec (τ r) F x - F x))
      ((S.corrector e).grad a (r • x))) :=
    integrable_dot_comp_smul (χb.continuous.smul hGc) χb.hasCompactSupport.smul_right hloc
      hr0.ne'
  have hsplit : correctorFluctuation S e r (fun x => heatSmoothVec (τ r) F x - F x) a =
      r ^ ((d : ℝ) / 2) * (∫ x, dot (χb x • (heatSmoothVec (τ r) F x - F x))
        ((S.corrector e).grad a (r • x))) +
      r ^ ((d : ℝ) / 2) * ∫ x, dot ((1 - χb x) • (heatSmoothVec (τ r) F x - F x))
        ((S.corrector e).grad a (r • x)) := by
    unfold correctorFluctuation
    rw [← mul_add, ← integral_add hnI ha]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [dot, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit] at hlt
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hcon
  have := abs_add_le (r ^ ((d : ℝ) / 2) * (∫ x, dot (χb x • (heatSmoothVec (τ r) F x - F x))
        ((S.corrector e).grad a (r • x))))
    (r ^ ((d : ℝ) / 2) * ∫ x, dot ((1 - χb x) • (heatSmoothVec (τ r) F x - F x))
        ((S.corrector e).grad a (r • x)))
  linarith [hcon.1, hcon.2]

/-- `t(r) = (r^{η-1})² → 0⁺` and `r^{d/2} t^{-d/2} e^{-1/(8t)} → 0` for `η < 1`. -/
theorem tendsto_sq_rpow_sub_one {η : ℝ} (hη : η < 1) :
    Tendsto (fun r : ℝ => (r ^ (η - 1)) ^ 2) atTop (𝓝[>] 0) ∧
    Tendsto (fun r : ℝ => r ^ ((d : ℝ) / 2) * (((r ^ (η - 1)) ^ 2) ^ (-(d : ℝ) / 2) *
      Real.exp (-(1 / (8 * (r ^ (η - 1)) ^ 2))))) atTop (𝓝 0) := by
  have hα : 0 < 1 - η := by linarith
  have heq : ∀ r : ℝ, 0 < r → (r ^ (η - 1)) ^ 2 = (r ^ (2 * (1 - η)))⁻¹ := by
    intro r hr
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le, ← Real.rpow_neg hr.le]
    congr 1
    push_cast
    ring
  have hu : Tendsto (fun r : ℝ => r ^ (2 * (1 - η))) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  refine ⟨?_, ?_⟩
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, (eventually_gt_atTop 0).mono fun r hr =>
    Set.mem_Ioi.2 (by positivity)⟩
    refine (tendsto_inv_atTop_zero.comp hu).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact (heq r hr).symm
  · set q : ℝ := ((d : ℝ) / 2 + 2 * (1 - η) * ((d : ℝ) / 2)) / (2 * (1 - η)) with hqdef
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q (1 / 8) (by norm_num)).comp hu
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    simp only [Function.comp_apply]
    have hu0 : 0 < r ^ (2 * (1 - η)) := Real.rpow_pos_of_pos hr _
    have h1 : ((r ^ (2 * (1 - η)))⁻¹) ^ (-(d : ℝ) / 2) = r ^ (2 * (1 - η) * ((d : ℝ) / 2)) := by
      rw [Real.inv_rpow hu0.le, ← Real.rpow_neg hu0.le, ← Real.rpow_mul hr.le]
      congr 1
      ring
    have h2 : (r ^ (2 * (1 - η))) ^ q =
        r ^ ((d : ℝ) / 2) * r ^ (2 * (1 - η) * ((d : ℝ) / 2)) := by
      rw [← Real.rpow_mul hr.le, ← Real.rpow_add hr]
      congr 1
      rw [hqdef]
      field_simp
    have h3 : -(1 / (8 * (r ^ (2 * (1 - η)))⁻¹)) = -(1 / 8) * r ^ (2 * (1 - η)) := by
      field_simp
    rw [heq r hr, h1, h3, h2]
    ring

/-- (fill) **The reduction (5.137) ⇐ (5.138), its probabilistic half** (T32f-3): for
`F ∈ C_c^∞(ℝ^d; ℝ^d)` and `η < 1`,
`r^{d/2}∫ (F ∗ Φ_{r^{η-1}} - F)(x)·(∇φ_e)(rx) dx → 0` in probability as `r → ∞`; `Φ_ρ` is the
heat kernel at time `ρ²`, so `F ∗ Φ_{r^{η-1}} = heatSmoothVec ((r^{η-1})²) F`. -/
theorem tendsto_measure_correctorFluctuation_heatSmooth_sub (hd : 2 ≤ d) (hΛ : 1 < Λ)
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (S : HomogenizationData P)
    (e : Vec d) {F : Vec d → Vec d} (hF : ContDiff ℝ ∞ F) (hFs : HasCompactSupport F)
    {η : ℝ} (hη : η < 1) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun r : ℝ => P {a | ε < |correctorFluctuation S e r
      (fun x => heatSmoothVec ((r ^ (η - 1)) ^ 2) F x - F x) a|}) atTop (𝓝 0) :=
  tendsto_measure_correctorFluctuation_heatSmoothVec_sub hd hΛ hP S e hF hFs
    (τ := fun r => (r ^ (η - 1)) ^ 2) (tendsto_sq_rpow_sub_one (d := d) hη).1
    (tendsto_sq_rpow_sub_one (d := d) hη).2 hε
end QSH
