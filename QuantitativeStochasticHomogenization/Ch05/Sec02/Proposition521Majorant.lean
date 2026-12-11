import QuantitativeStochasticHomogenization.Ch05.Sec02.Proposition521Increment

/-!
# Proposition 5.21, Step 1: the majorant `X` on `B̄₈` "by Proposition 5.14"

Armstrong–Kuusi–Mourrat, proof of Proposition 5.21, Step 1 (AKM 13389-13399): the random variable
`X` of (5.54) satisfies, "by Proposition 5.14", `X ≤ O₂(C)`. In (5.54) it bounds `|W(g)|` by
`X ‖g‖_{W^{α,1}}` for the vector tests `g` supported in `B̄₈` (the support of
`χ₄ P_ā (χ Φ(t, · − x))` is in `B₈`).

Proposition 5.14 and Exercise 5.20 are stated in the library for tests supported in the unit ball.
The construction of Proposition 5.14 (`smoothUnitBallSobolevMajorant_of_pos`) gives the same bound
on every ball `{‖y‖ ≤ R}`: the global Haar field is bounded there by the sum of the cell majorants
over `cellBox R` (`globalWhiteNoise_ae`). This file runs that construction with `cellBox R` in place
of `cellBox 1`, then mixes `d` independent copies as in Exercise 5.20
(`smoothUnitBallVectorWhiteNoiseMajorant`).

* `exists_whiteNoise_normBall_majorant`: scalar white noise with an `O₂(C)` majorant on the tests
  supported in `{‖y‖ ≤ R}` of norm `≤ 1`;
* `exists_vecWhiteNoise_normBall_majorant`: the vector white noise of covariance `Q`, majorant
  `O₂(θ)` for every `θ > C|Q|^{1/2}`;
* `exists_vecWhiteNoise_closedBall_eight_majorant`: the hypothesis form of
  `exists_abs_cutoffGradientField_cutoffHeat_sub_le`, `|W(g)| ≤ X ‖g‖_{W^{α,1}}` for every vector
  test `g` supported in the closed Euclidean ball `B̄₈`.

The passage from `‖g‖ ≤ 1` to `X ‖g‖` uses the homogeneity of the test norm
(`smoothSobolevOneNorm_smul`) and its finiteness on tests (`smoothSobolevOneNorm_ne_top`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Distributions Matrix

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## The test norm: homogeneity and finiteness -/

theorem fractionalSeminorm_one_const_mul (β c : ℝ) (v : Vec d → ℝ) :
    fractionalSeminorm β 1 (fun x => c * v x) = ‖c‖ₑ * fractionalSeminorm β 1 v := by
  simp only [fractionalSeminorm, div_one, ENNReal.rpow_one, Real.rpow_one, mul_one]
  have e : ∀ x y : Vec d,
      ENNReal.ofReal (|c * v x - c * v y| / euclideanNorm (x - y) ^ ((d : ℝ) + β)) =
        ‖c‖ₑ * ENNReal.ofReal (|v x - v y| / euclideanNorm (x - y) ^ ((d : ℝ) + β)) := by
    intro x y
    rw [← mul_sub, abs_mul, mul_div_assoc, ENNReal.ofReal_mul (abs_nonneg c),
      Real.enorm_eq_ofReal_abs]
  simp_rw [e]
  rw [show (fun x => ∫⁻ y, ‖c‖ₑ * ENNReal.ofReal (|v x - v y| /
      euclideanNorm (x - y) ^ ((d : ℝ) + β))) = fun x => ‖c‖ₑ * ∫⁻ y, ENNReal.ofReal (|v x - v y| /
      euclideanNorm (x - y) ^ ((d : ℝ) + β)) from funext fun x => lintegral_const_mul' _ _
        enorm_ne_top, lintegral_const_mul' _ _ enorm_ne_top]
  ring

/-- **Homogeneity of the test norm of (5.20)**: `‖c f‖_{W^{α,1}} = |c| ‖f‖_{W^{α,1}}`. -/
theorem smoothSobolevOneNorm_smul (α : ℝ≥0) (c : ℝ) (f : NoiseTest d) :
    smoothSobolevOneNorm α (c • f) = ‖c‖ₑ * smoothSobolevOneNorm α f := by
  have hD : ∀ {m : ℕ} (w : Fin d → Fin (m + 1)),
      multiIndexDerivative w ((c • f : NoiseTest d) : Vec d → ℝ) =
        c • multiIndexDerivative w (f : Vec d → ℝ) := fun w => by
    rw [multiIndexDerivative_eq_foldrLineDeriv, multiIndexDerivative_eq_foldrLineDeriv, map_smul]
    rfl
  simp only [smoothSobolevOneNorm, hD, eLpNorm_const_smul]
  have hF : ∀ {m : ℕ} (w : Fin d → Fin (m + 1)) (β : ℝ),
      fractionalSeminorm β 1 (c • multiIndexDerivative w (f : Vec d → ℝ)) =
        ‖c‖ₑ * fractionalSeminorm β 1 (multiIndexDerivative w (f : Vec d → ℝ)) := fun w β =>
    fractionalSeminorm_one_const_mul β c _
  simp only [hF]
  split_ifs
  · simp only [add_zero, Finset.mul_sum, mul_ite, mul_zero]
  · simp only [mul_add, Finset.mul_sum, mul_ite, mul_zero]

theorem vecSmoothSobolevOneNorm_smul (α : ℝ≥0) (c : ℝ) (f : Fin d → NoiseTest d) :
    vecSmoothSobolevOneNorm α (c • f) = ‖c‖ₑ * vecSmoothSobolevOneNorm α f := by
  simp only [vecSmoothSobolevOneNorm, Pi.smul_apply, smoothSobolevOneNorm_smul, Finset.mul_sum]

/-- **The test norm of (5.20) is finite on tests.** -/
theorem smoothSobolevOneNorm_ne_top (hd : 0 < d) (α : ℝ≥0) (f : NoiseTest d) :
    smoothSobolevOneNorm α f ≠ ⊤ := by
  obtain ⟨R, hR⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Vec d)
  obtain ⟨C, hC0, hC⟩ := exists_smoothSobolevOneNorm_le hd α R
  set s : Set (List (Fin d)) := {l | l.length ≤ ⌊(α : ℝ)⌋₊ + 1}
  have hs : s.Finite := List.finite_length_le _ _
  set B : ℝ := ∑ l ∈ hs.toFinset,
    ‖TestFunction.toBoundedContinuousFunctionCLM ℝ (foldrLineDeriv l f)‖ with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hC f hR B hB0 fun l hl x => ?_)
  have hx : |l.foldr coordinateDerivative (f : Vec d → ℝ) x| ≤
      ‖TestFunction.toBoundedContinuousFunctionCLM ℝ (foldrLineDeriv l f)‖ := by
    have h := BoundedContinuousFunction.norm_coe_le_norm
      (TestFunction.toBoundedContinuousFunctionCLM ℝ (foldrLineDeriv l f)) x
    rw [Real.norm_eq_abs] at h
    convert h using 2
    rw [TestFunction.toBoundedContinuousFunctionCLM_apply,
      TestFunction.coe_toBoundedContinuousFunction,
      coe_foldrLineDeriv]
    rfl
  exact hx.trans (Finset.single_le_sum (f := fun l =>
    ‖TestFunction.toBoundedContinuousFunctionCLM ℝ (foldrLineDeriv l f)‖)
    (fun _ _ => norm_nonneg _) (hs.mem_toFinset.2 hl))

theorem vecSmoothSobolevOneNorm_ne_top (hd : 0 < d) (α : ℝ≥0) (f : Fin d → NoiseTest d) :
    vecSmoothSobolevOneNorm α f ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun i _ => smoothSobolevOneNorm_ne_top hd α (f i)

theorem vecPairing_smul (w : VecNoiseSample d) (c : ℝ) (f : Fin d → NoiseTest d) :
    vecPairing w (c • f) = c * vecPairing w f := by
  simp only [vecPairing, Pi.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum]

/-- **From the normalized bound to the bound `X ‖g‖`.** If a vector sample obeys `|W(g)| ≤ X` for
the tests `g` of a class closed under scalar multiples with `‖g‖_{W^{α,1}} ≤ 1`, then
`|W(g)| ≤ X ‖g‖_{W^{α,1}}` on the class. -/
theorem abs_vecPairing_le_mul_of_le_one (hd : 0 < d) {α : ℝ≥0} {p : (Fin d → NoiseTest d) → Prop}
    (hp : ∀ (c : ℝ) f, p f → p (c • f)) {w : VecNoiseSample d} {X : ℝ}
    (h : ∀ f, p f → vecSmoothSobolevOneNorm α f ≤ 1 → |vecPairing w f| ≤ X)
    {f : Fin d → NoiseTest d}
    (hf : p f) : |vecPairing w f| ≤ X * (vecSmoothSobolevOneNorm α f).toReal := by
  have hfin := vecSmoothSobolevOneNorm_ne_top hd α f
  set n := vecSmoothSobolevOneNorm α f with hn
  have hX0 : 0 ≤ X := (abs_nonneg _).trans (h _ (hp 0 f hf)
    (by rw [vecSmoothSobolevOneNorm_smul]; simp))
  rcases eq_or_ne n 0 with h0 | h0
  · -- `‖f‖ = 0`: every multiple of `f` is admissible, so `W(f) = 0`.
    have hc : ∀ c : ℝ, |c| * |vecPairing w f| ≤ X := fun c => by
      rw [← abs_mul, ← vecPairing_smul]
      refine h _ (hp c f hf) ?_
      rw [vecSmoothSobolevOneNorm_smul, ← hn, h0, mul_zero]
      exact zero_le_one
    have hW : vecPairing w f = 0 := by
      by_contra hne
      have hpos : 0 < |vecPairing w f| := abs_pos.2 hne
      have := hc ((X + 1) / |vecPairing w f|)
      rw [abs_of_pos (div_pos (by linarith) hpos), div_mul_cancel₀ _ hpos.ne'] at this
      linarith
    rw [hW, abs_zero]
    exact mul_nonneg hX0 ENNReal.toReal_nonneg
  · have hpos : 0 < n.toReal := ENNReal.toReal_pos h0 hfin
    have hn1 : ENNReal.ofReal n.toReal⁻¹ * n = 1 := by
      calc ENNReal.ofReal n.toReal⁻¹ * n = ENNReal.ofReal n.toReal⁻¹ * ENNReal.ofReal n.toReal := by
            rw [ENNReal.ofReal_toReal hfin]
        _ = 1 := by
            rw [← ENNReal.ofReal_mul (inv_pos.2 hpos).le, inv_mul_cancel₀ hpos.ne',
              ENNReal.ofReal_one]
    have h1 := h _ (hp n.toReal⁻¹ f hf) (by
      rw [vecSmoothSobolevOneNorm_smul, ← hn, Real.enorm_eq_ofReal_abs,
        abs_of_pos (inv_pos.2 hpos), hn1])
    rw [vecPairing_smul, abs_mul, abs_of_pos (inv_pos.2 hpos), inv_mul_le_iff₀ hpos] at h1
    linarith [h1]

/-! ## The majorant on the ball `{‖y‖ ≤ R}` -/

/-- The radius-`R` form of `ae_forall_unitBall_of_forall_ae`: a bound holding almost surely for
each test supported in `{‖y‖ ≤ R}` of norm `≤ 1` holds on one event for all of them. -/
theorem ae_forall_normBall_of_forall_ae {A : Type*} [MeasurableSpace A] (ν : Measure A)
    {α : ℝ≥0} (R : ℝ) (Y : A → NoiseSample d) (M : A → ℝ)
    (hb : ∀ f : NoiseTest d, (∀ y ∈ tsupport (f : Vec d → ℝ), ‖y‖ ≤ R) →
      smoothSobolevOneNorm α f ≤ 1 → ∀ᵐ a ∂ν, |Y a f| ≤ M a) :
    ∀ᵐ a ∂ν, ∀ f : NoiseTest d, (∀ y ∈ tsupport (f : Vec d → ℝ), ‖y‖ ≤ R) →
      smoothSobolevOneNorm α f ≤ 1 → |Y a f| ≤ M a := by
  classical
  let K : TopologicalSpace.Compacts (Vec d) :=
    ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R⟩
  have hKΩ : (K : Set (Vec d)) ⊆ (⊤ : TopologicalSpace.Opens (Vec d)) := fun _ _ => trivial
  let ι := TestFunction.ofSupportedInCLM ℝ (n := (⊤ : ℕ∞)) (F := ℝ) hKΩ
  let s : Set (ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K) :=
    {g | (∀ y ∈ tsupport (ι g : Vec d → ℝ), ‖y‖ ≤ R) ∧ smoothSobolevOneNorm α (ι g) ≤ 1}
  obtain ⟨D, hDs, hDc, hD⟩ := exists_countable_seq_dense K s
  have h := (ae_ball_iff hDc).2 fun g hg => hb (ι g) (hDs hg).1 (hDs hg).2
  filter_upwards [h] with a ha f hf hfn
  have hsupp : Function.support (f : Vec d → ℝ) ⊆ K := fun x hx => by
    change x ∈ Metric.closedBall (0 : Vec d) R
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hf x (subset_tsupport _ hx)
  let g : ContDiffMapSupportedIn (Vec d) ℝ (⊤ : ℕ∞) K :=
    ContDiffMapSupportedIn.of_support_subset f.contDiff hsupp
  have hg : ι g = f := TestFunction.ext fun x => rfl
  obtain ⟨u, huD, hu⟩ := hD g ⟨by rw [hg]; exact hf, by rw [hg]; exact hfn⟩
  have hlim : Tendsto (fun k => |Y a (ι (u k))|) atTop (𝓝 |Y a (ι g)|) :=
    ((continuous_abs.comp ((Y a).continuous.comp ι.continuous)).tendsto g).comp hu
  rw [← hg]
  exact le_of_tendsto' hlim fun k => ha (u k) (huD k)

/-- **Proposition 5.14 on the ball `{‖y‖ ≤ R}`** (the construction of
`smoothUnitBallSobolevMajorant_of_pos` with `cellBox R`). -/
theorem exists_whiteNoise_normBall_majorant (hd : 0 < d) (α : ℝ) (hα : (d : ℝ) / 2 < α) {R : ℝ}
    (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      ∃ P : Measure (NoiseSample d × ℝ), IsWhiteNoiseLaw (P.map Prod.fst) ∧
        OsBound P Prod.snd 2 C ∧
        ∀ᵐ w ∂P, ∀ f : NoiseTest d, (∀ y ∈ tsupport (f : Vec d → ℝ), ‖y‖ ≤ R) →
          smoothSobolevOneNorm ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩ f ≤ 1 →
            |w.1 f| ≤ w.2 := by
  set α' : ℝ≥0 := ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩
  have hα0 : 0 < α := lt_of_le_of_lt (by positivity) hα
  obtain ⟨W, hW, hWae⟩ := exists_measurable_noiseSample hd
  obtain ⟨C₁, hC₁, h⟩ := globalWhiteNoise_ae hd (α := α') hα
  set μ := gaussSeq (DyadicHaarGlobalIndex d)
  let S : (DyadicHaarGlobalIndex d → ℝ) → ℝ := fun ξ =>
    ∑ z ∈ cellBox R, unitCubeWhiteNoiseMajorant d α (ξ ∘ dyadicHaarShift d z)
  have hS0 : ∀ ξ, 0 ≤ S ξ := fun ξ => Finset.sum_nonneg fun z _ => add_nonneg (abs_nonneg _)
    (tsum_nonneg fun n => unitCubeHeatHaarTimeIntegralMajorant_nonneg d n hα0 _)
  choose θ hθ using fun z : Fin d → ℤ => osBound_unitCubeWhiteNoiseMajorant_comp_shift hd hα z
  have h0 : (0 : Fin d → ℤ) ∈ cellBox R := by
    have hc : (0 : ℤ) ≤ ⌈R⌉ := Int.ceil_nonneg hR
    rw [cellBox, Finset.mem_Icc]
    exact ⟨fun _ => by simpa using hc, fun _ => by simpa using hc⟩
  have hSos : OsBound μ S 2 (∑ z ∈ cellBox R, θ z) :=
    osBound_finset_sum _ ⟨0, h0⟩ one_le_two fun z _ => hθ z
  have hlaw : IsWhiteNoiseLaw (μ.map W) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 inferInstance, fun f r => ?_⟩
    rw [integral_map hW.aemeasurable
      ((by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * r * (t : ℂ))
        ).comp_aestronglyMeasurable (measurable_noiseSample_eval f).aestronglyMeasurable),
      ← integral_cexp_globalWhiteNoise hd f r]
    refine integral_congr_ae ?_
    filter_upwards [hWae] with ξ hξ
    rw [hξ f]
  have hM := hSos.const_mul hC₁
  have hΦ : Measurable fun ξ => (W ξ, C₁ * S ξ) := hW.prodMk hM.1
  refine ⟨_, hM.2.2.1, μ.map fun ξ => (W ξ, C₁ * S ξ), ?_, OsBound.map_of_comp hΦ measurable_snd hM,
    ?_⟩
  · rw [Measure.map_map measurable_fst hΦ]
    exact hlaw
  refine ae_forall_normBall_of_forall_ae _ R Prod.fst Prod.snd fun f hf hfn => ?_
  have hmf : Measurable fun a : NoiseSample d × ℝ => |a.1 f| :=
    ((measurable_noiseSample_eval f).comp measurable_fst).abs
  rw [ae_map_iff hΦ.aemeasurable (measurableSet_le hmf measurable_snd)]
  filter_upwards [hWae, h] with ξ h1 h2
  have hfin : smoothSobolevOneNorm α' f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hfn
  have h1' : (smoothSobolevOneNorm α' f).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hfn
  change |W ξ f| ≤ C₁ * S ξ
  rw [h1 f]
  calc |globalWhiteNoise d ξ f| ≤ C₁ * S ξ * (smoothSobolevOneNorm α' f).toReal :=
        h2.2.2 f hf hfin
    _ ≤ C₁ * S ξ * 1 := mul_le_mul_of_nonneg_left h1' (mul_nonneg hC₁.le (hS0 ξ))
    _ = C₁ * S ξ := mul_one _

/-- **Exercise 5.20 on the ball `{‖y‖ ≤ R}`** (the construction of
`smoothUnitBallVectorWhiteNoiseMajorant` from `exists_whiteNoise_normBall_majorant`). -/
theorem exists_vecWhiteNoise_normBall_majorant (hd : 0 < d) (α : ℝ) (hα : (d : ℝ) / 2 < α)
    {R : ℝ} (hR : 0 ≤ R) : ∃ C : ℝ, 0 < C ∧
    ∀ Q : Mat d, Q.PosSemidef →
      ∃ P : Measure (VecNoiseSample d × ℝ), IsVectorWhiteNoiseLaw Q (P.map Prod.fst) ∧
        (∀ θ : ℝ, C * Real.sqrt (matrixSize Q) < θ → OsBound P Prod.snd 2 θ) ∧
        ∀ᵐ w ∂P, ∀ f : Fin d → NoiseTest d,
          (∀ i, ∀ y ∈ tsupport (f i : Vec d → ℝ), ‖y‖ ≤ R) →
          vecSmoothSobolevOneNorm ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩ f ≤ 1 →
          |vecPairing w.1 f| ≤ w.2 := by
  obtain ⟨C₀, hC₀, P₀, hlaw₀, hos₀, hae₀⟩ := exists_whiteNoise_normBall_majorant hd α hα hR
  set α' : ℝ≥0 := ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩
  have : IsProbabilityMeasure P₀ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 hlaw₀.1
  refine ⟨((d : ℝ) ^ 4 * Real.sqrt d + 1) * C₀, by positivity, fun Q hQ => ?_⟩
  obtain ⟨B, rfl⟩ := exists_eq_mul_conjTranspose hQ
  set μ := Measure.pi fun _ : Fin d => P₀
  set κ : ℝ := ∑ i, ∑ j, |B i j|
  have hκ0 : 0 ≤ κ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  have hBκ : ∀ i j, |B i j| ≤ κ := fun i j =>
    (Finset.single_le_sum (f := fun j => |B i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |B i j|)
        (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i))
  let Φ : (Fin d → NoiseSample d × ℝ) → VecNoiseSample d × ℝ := fun z =>
    (mixNoise B fun j => (z j).1, d * κ * ∑ j, max (z j).2 0)
  have hΦ : Measurable Φ := by
    refine Measurable.prodMk (measurable_pi_iff.2 fun i => measurable_noiseSample_of_eval
      fun g => ?_) ?_
    · simp only [mixNoise_apply]
      exact Finset.measurable_sum _ fun j _ => measurable_const.mul
        ((measurable_noiseSample_eval g).comp (measurable_fst.comp (measurable_pi_apply j)))
    · exact measurable_const.mul (Finset.measurable_sum _ fun j _ =>
        (measurable_snd.comp (measurable_pi_apply j)).max measurable_const)
  have hX0 : ∀ z, 0 ≤ (Φ z).2 := fun z => mul_nonneg (by positivity)
    (Finset.sum_nonneg fun j _ => le_max_right _ _)
  refine ⟨μ.map Φ, ⟨?_, fun f r => ?_⟩, fun θ hθ => ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hΦ]
    exact (Measure.isProbabilityMeasure_map_iff (measurable_fst.comp hΦ).aemeasurable).2
      inferInstance
  · rw [Measure.map_map measurable_fst hΦ, integral_map (measurable_fst.comp hΦ).aemeasurable
      ((by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * r * (t : ℂ))
        ).comp_aestronglyMeasurable (measurable_vecPairing f).aestronglyMeasurable)]
    exact integral_cexp_vecPairing_mixNoise B hlaw₀ f r
  · have hκ : κ ≤ d * d * (Real.sqrt d * Real.sqrt (matrixSize (B * Bᴴ))) := by
      calc κ ≤ ∑ _i : Fin d, ∑ _j : Fin d, Real.sqrt d * Real.sqrt (matrixSize (B * Bᴴ)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              abs_entry_le_of_eq_mul_conjTranspose B i j
        _ = _ := by simp [mul_assoc]
    have hθ0 : 0 < θ := lt_of_le_of_lt (by positivity) hθ
    refine OsBound.map_of_comp hΦ measurable_snd ?_
    change OsBound μ (fun z => d * κ * ∑ j, max (z j).2 0) 2 θ
    rcases (mul_nonneg (Nat.cast_nonneg d) hκ0).eq_or_lt with h0 | hpos
    · simp_rw [← h0, zero_mul]
      exact osBound_zero (P := μ) two_pos hθ0
    · have hsum : OsBound μ (fun z => ∑ j, max (z j).2 0) 2 (∑ _j : Fin d, C₀) :=
        osBound_finset_sum _ ⟨⟨0, hd⟩, Finset.mem_univ _⟩ one_le_two fun j _ =>
          (OsBound.max_zero hos₀).comp_of_measurePreserving
            (measurePreserving_eval (fun _ : Fin d => P₀) j) (X := fun x => max x.2 0)
      refine (hsum.const_mul hpos).mono_scale (le_of_lt (lt_of_le_of_lt ?_ hθ))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hs : 0 ≤ Real.sqrt d * Real.sqrt (matrixSize (B * Bᴴ)) := by positivity
      calc d * κ * (d * C₀) ≤ d * (d * d * (Real.sqrt d * Real.sqrt (matrixSize (B * Bᴴ)))) *
            (d * C₀) := by gcongr
        _ = (d : ℝ) ^ 4 * Real.sqrt d * C₀ * Real.sqrt (matrixSize (B * Bᴴ)) := by ring
        _ ≤ ((d : ℝ) ^ 4 * Real.sqrt d + 1) * C₀ * Real.sqrt (matrixSize (B * Bᴴ)) := by
          gcongr; linarith
  · have hcomp : ∀ i, ∀ᵐ w ∂(μ.map Φ), ∀ g : NoiseTest d,
        (∀ y ∈ tsupport (g : Vec d → ℝ), ‖y‖ ≤ R) →
        smoothSobolevOneNorm α' g ≤ 1 → |w.1 i g| ≤ w.2 / (d : ℝ) := fun i => by
      have hd' : (0 : ℝ) < d := by exact_mod_cast i.pos
      refine ae_forall_normBall_of_forall_ae _ R (fun w : VecNoiseSample d × ℝ => w.1 i)
        (fun w : VecNoiseSample d × ℝ => w.2 / d) fun g hg hgn => ?_
      have hmg : Measurable fun a : VecNoiseSample d × ℝ => |a.1 i g| :=
        ((measurable_noiseSample_eval g).comp ((measurable_pi_apply i).comp measurable_fst)).abs
      refine (ae_map_iff hΦ.aemeasurable (measurableSet_le hmg
        (measurable_snd.div_const (d : ℝ)))).2 ?_
      have hZ : ∀ᵐ z ∂μ, ∀ j, |(z j).1 g| ≤ (z j).2 := ae_all_iff.2 fun j =>
        (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d => P₀) (i := j)).eventually
          (p := fun w : NoiseSample d × ℝ => |w.1 g| ≤ w.2) (hae₀.mono fun w hw => hw g hg hgn)
      filter_upwards [hZ] with z hz
      rw [le_div_iff₀ hd']
      change |mixNoise B (fun j => (z j).1) i g| * d ≤ d * κ * ∑ j, max (z j).2 0
      rw [mixNoise_apply, mul_comm _ (d : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hd'.le
      calc |∑ j, B i j * (z j).1 g| ≤ ∑ j, |B i j| * max (z j).2 0 := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left ((hz j).trans (le_max_left _ _)) (abs_nonneg _)
        _ ≤ ∑ j, κ * max (z j).2 0 := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hBκ i j) (le_max_right _ _)
        _ = κ * ∑ j, max (z j).2 0 := Finset.mul_sum _ _ _ |>.symm
    have hpos : ∀ᵐ w ∂(μ.map Φ), 0 ≤ w.2 := by
      rw [ae_map_iff hΦ.aemeasurable (measurableSet_le measurable_const measurable_snd)]
      exact Eventually.of_forall hX0
    filter_upwards [ae_all_iff.2 hcomp, hpos] with w hw hw0 f hf hfn
    have hfi : ∀ i, smoothSobolevOneNorm α' (f i) ≤ 1 := fun i =>
      (Finset.single_le_sum (f := fun i => smoothSobolevOneNorm α' (f i))
        (fun _ _ => zero_le) (Finset.mem_univ i)).trans hfn
    calc |vecPairing w.1 f| ≤ ∑ i, |w.1 i (f i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, w.2 / d := Finset.sum_le_sum fun i _ => hw i (f i) (hf i) (hfi i)
      _ = w.2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
        field_simp

/-- **The majorant `X` of (5.54) "by Proposition 5.14"** (AKM 13396-13399): a joint law of a
vector white noise `W` of covariance `Q` and `X ≤ O₂(θ)` for every `θ > C|Q|^{1/2}` such that, on
one event, `|W(g)| ≤ X ‖g‖_{W^{α,1}}` for every vector test `g` supported in the closed Euclidean
ball `B̄₈`. This is the hypothesis on `(w, X)` of `exists_abs_cutoffGradientField_cutoffHeat_sub_le`
and `exists_abs_cutoffGradientField_cutoffHeat_le_mesh`. -/
theorem exists_vecWhiteNoise_closedBall_eight_majorant (hd : 0 < d) (α : ℝ)
    (hα : (d : ℝ) / 2 < α) : ∃ C : ℝ, 0 < C ∧
    ∀ Q : Mat d, Q.PosSemidef →
      ∃ P : Measure (VecNoiseSample d × ℝ), IsVectorWhiteNoiseLaw Q (P.map Prod.fst) ∧
        (∀ θ : ℝ, C * Real.sqrt (matrixSize Q) < θ → OsBound P Prod.snd 2 θ) ∧
        ∀ᵐ w ∂P, ∀ f : Fin d → NoiseTest d,
          (∀ i, tsupport (f i : Vec d → ℝ) ⊆ {z | euclideanNorm z ≤ 8}) →
          |vecPairing w.1 f| ≤ w.2 * (vecSmoothSobolevOneNorm
            ⟨α, (by positivity : 0 ≤ (d : ℝ) / 2).trans hα.le⟩ f).toReal := by
  obtain ⟨C, hC, h⟩ := exists_vecWhiteNoise_normBall_majorant hd α hα (R := 8) (by norm_num)
  refine ⟨C, hC, fun Q hQ => ?_⟩
  obtain ⟨P, hlaw, hos, hae⟩ := h Q hQ
  refine ⟨P, hlaw, hos, ?_⟩
  filter_upwards [hae] with w hw f hf
  refine abs_vecPairing_le_mul_of_le_one hd
    (p := fun f => ∀ i, tsupport (f i : Vec d → ℝ) ⊆ {z | euclideanNorm z ≤ 8})
    (fun c f hf i => ?_) (fun f hf hfn => hw f (fun i y hy => ?_) hfn) hf
  · have e : ((c • f) i : Vec d → ℝ) = fun x => (fun _ : Vec d => c) x • (f i : Vec d → ℝ) x := by
      ext x
      simp
    rw [e]
    exact (tsupport_smul_subset_right _ _).trans (hf i)
  · exact (norm_le_euclideanNorm y).trans (hf i hy)

end QSH.WhiteNoise
