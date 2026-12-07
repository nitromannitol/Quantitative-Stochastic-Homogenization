import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseLimitSteps

/-!
# The limit across Haar levels in Proposition 5.14

Step 2 of the proof of Proposition 5.14, after (5.33)–(5.34), on the unit cube. Almost surely,
for every test `f` supported in the unit ball, the pairings `W_N(f)` of the Haar approximations
(`unitCubeHaarPairing`) converge to `W(f) = unitCubeWhiteNoise d ξ f`; the limit is linear in
`f`, and `|W(f)| ≤ C M ‖f‖_{W^{α,1}}` with `C = C(d, α)` and the explicit measurable majorant
`M = unitCubeWhiteNoiseMajorant d α`, which is `O₂(C)`. The steps are in
`WhiteNoiseLimitSteps.lean`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## The limit -/

/-- **The limit across Haar levels** (Proposition 5.14, Step 2, from (5.33)–(5.34) and
Lemma A.4). Let `α > d/2`. There is `C = C(d, α)` such that almost surely, for every test `f`
supported in the unit ball, the Haar pairings `W_N(f)` converge to `W(f)`, and
`|W(f)| ≤ C M ‖f‖_{W^{α,1}}` when the test norm of (5.20) is finite, with `M` the explicit
majorant `unitCubeWhiteNoiseMajorant d α`. -/
theorem tendsto_unitCubeHaarPairing_and_abs_le_ae (hd : 0 < d) {α : ℝ≥0}
    (hα : (d : ℝ) / 2 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ξ ∂gaussSeq (DyadicHaarGlobalIndex d), ∀ f : NoiseTest d,
      tsupport (f : Vec d → ℝ) ⊆ ball 0 1 →
        Tendsto (fun N => unitCubeHaarPairing d N ξ f) atTop (𝓝 (unitCubeWhiteNoise d ξ f)) ∧
        (smoothSobolevOneNorm α f ≠ ⊤ → |unitCubeWhiteNoise d ξ f| ≤
          C * unitCubeWhiteNoiseMajorant d α ξ * (smoothSobolevOneNorm α f).toReal) := by
  have hα0 : 0 < (α : ℝ) := lt_of_le_of_lt (by positivity) hα
  have hdd : (d : ℝ) / 2 < ((d : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_natCast]
    exact half_lt_self (Nat.cast_pos.mpr hd)
  have hd0 : 0 < ((d : ℝ≥0) : ℝ) := lt_of_le_of_lt (by positivity) hdd
  obtain ⟨Cα, hCα, hbα⟩ := abs_integral_unitCubeHaarInitial_mul_le (d := d) hα0
  obtain ⟨Cd, hCd, hbd⟩ := abs_integral_unitCubeHaarInitial_mul_le (d := d) hd0
  obtain ⟨hsα, -⟩ := summable_and_osBound_tsum_unitCubeHeatHaarTimeIntegralMajorant hd hα
  obtain ⟨hsd, -⟩ := summable_and_osBound_tsum_unitCubeHeatHaarTimeIntegralMajorant hd hdd
  have hTα := ae_all_iff.2 fun n => unitCubeHeatHaarTimeIntegral_le_majorant_ae hd n hα0
  have hTd := ae_all_iff.2 fun n => unitCubeHeatHaarTimeIntegral_le_majorant_ae hd n hd0
  refine ⟨max Cα 1, by positivity, ?_⟩
  filter_upwards [hsα, hsd, hTα, hTd] with ξ h1 h2 h3 h4 f hf
  set a : ℝ := ξ (unitCubeHaarBaseIndex d) * (∫ x in dyadicCell 0 (0 : Fin d → ℤ), f x)
  set b : ℕ → ℝ := fun n => ∫ x, unitCubeHaarInitial d n ξ x * f x with hbdef
  set Md : ℕ → ℝ := fun n => unitCubeHeatHaarTimeIntegralMajorant d n (d : ℝ≥0) ξ
  set Mα : ℕ → ℝ := fun n => unitCubeHeatHaarTimeIntegralMajorant d n α ξ
  -- summability, from the bound at the integer order `d`
  have hfd := smoothSobolevOneNorm_natCast_ne_top d f
  have hb : Summable b := Summable.of_norm_bounded ((h2.mul_left Cd).mul_right
    (smoothSobolevOneNorm (d : ℝ≥0) f).toReal) fun n => by
      rw [Real.norm_eq_abs]
      exact abs_integral_unitCubeHaarInitial_mul_le_of_le hCd
        (unitCubeHeatHaarTimeIntegralMajorant_nonneg d n hd0 ξ) (hbd n ξ f hf) (h4 n) hfd
  have htend : Tendsto (fun N => unitCubeHaarPairing d N ξ f) atTop (𝓝 (a + ∑' n, b n)) :=
    hb.hasSum.tendsto_sum_nat.const_add a
  have hW : unitCubeWhiteNoise d ξ f = a + ∑' n, b n := htend.limUnder_eq
  refine ⟨hW ▸ htend, fun hfα => ?_⟩
  -- the bound at the order `α`
  set F : ℝ := (smoothSobolevOneNorm α f).toReal
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hMα : ∀ n, 0 ≤ Mα n := fun n => unitCubeHeatHaarTimeIntegralMajorant_nonneg d n hα0 ξ
  have hbn : ∀ n, |b n| ≤ Cα * Mα n * F := fun n =>
    abs_integral_unitCubeHaarInitial_mul_le_of_le hCα (hMα n) (hbα n ξ f hf) (h3 n) hfα
  have hsb : Summable fun n => Cα * Mα n * F := (h1.mul_left Cα).mul_right F
  have hsum : |∑' n, b n| ≤ Cα * (∑' n, Mα n) * F := by
    have habs : Summable fun n => ‖b n‖ := hb.norm
    calc |∑' n, b n| = ‖∑' n, b n‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n, ‖b n‖ := norm_tsum_le_tsum_norm habs
      _ ≤ ∑' n, Cα * Mα n * F := habs.tsum_le_tsum (fun n => (Real.norm_eq_abs _).trans_le
          (hbn n)) hsb
      _ = Cα * (∑' n, Mα n) * F := by rw [tsum_mul_right, tsum_mul_left]
  have ha : |a| ≤ |ξ (unitCubeHaarBaseIndex d)| * F := by
    have h0 := ofReal_abs_setIntegral_unitCell_le α f
    rw [← ENNReal.ofReal_toReal hfα, ENNReal.ofReal_le_ofReal_iff hF] at h0
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
  have hS : 0 ≤ ∑' n, Mα n := tsum_nonneg hMα
  have hx : 0 ≤ |ξ (unitCubeHaarBaseIndex d)| * F := by positivity
  have e1 : |ξ (unitCubeHaarBaseIndex d)| * F ≤
      max Cα 1 * (|ξ (unitCubeHaarBaseIndex d)| * F) :=
    le_mul_of_one_le_left hx (le_max_right _ _)
  have e2 : Cα * ((∑' n, Mα n) * F) ≤ max Cα 1 * ((∑' n, Mα n) * F) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hS hF)
  rw [hW]
  calc |a + ∑' n, b n| ≤ |a| + |∑' n, b n| := abs_add_le _ _
    _ ≤ |ξ (unitCubeHaarBaseIndex d)| * F + Cα * (∑' n, Mα n) * F := add_le_add ha hsum
    _ ≤ max Cα 1 * (|ξ (unitCubeHaarBaseIndex d)| * F) + max Cα 1 * ((∑' n, Mα n) * F) := by
        rw [mul_assoc Cα]
        exact add_le_add e1 e2
    _ = max Cα 1 * unitCubeWhiteNoiseMajorant d α ξ * F := by
        simp only [unitCubeWhiteNoiseMajorant, Mα]
        ring

/-- **Linearity of the limit**: off the null set of `tendsto_unitCubeHaarPairing_and_abs_le_ae`,
`W(f + g) = W(f) + W(g)` and `W(a f) = a W(f)` for tests supported in the unit ball. -/
theorem unitCubeWhiteNoise_add_smul {ξ : DyadicHaarGlobalIndex d → ℝ} {f g : NoiseTest d}
    (hf : Tendsto (fun N => unitCubeHaarPairing d N ξ f) atTop (𝓝 (unitCubeWhiteNoise d ξ f)))
    (hg : Tendsto (fun N => unitCubeHaarPairing d N ξ g) atTop (𝓝 (unitCubeWhiteNoise d ξ g)))
    (a : ℝ) :
    unitCubeWhiteNoise d ξ (f + g) = unitCubeWhiteNoise d ξ f + unitCubeWhiteNoise d ξ g ∧
      unitCubeWhiteNoise d ξ (a • f) = a * unitCubeWhiteNoise d ξ f := by
  constructor
  · unfold unitCubeWhiteNoise
    simp only [unitCubeHaarPairing_add]
    exact (hf.add hg).limUnder_eq
  · unfold unitCubeWhiteNoise
    simp only [unitCubeHaarPairing_smul]
    exact (hf.const_mul a).limUnder_eq

/-- **Step 2 of Proposition 5.14 on the unit cube.** Let `α > d/2`. There are `C = C(d, α)` and
`θ` such that `C M ≤ O₂(θ)` for the explicit measurable majorant `M = unitCubeWhiteNoiseMajorant`,
and almost surely: for every test `f` supported in the unit ball, `W_N(f) → W(f)`; `W` is linear;
and `|W(f)| ≤ C M` whenever `‖f‖_{W^{α,1}} ≤ 1`, the bound (5.20) on these tests. -/
theorem unitCubeWhiteNoise_limit (hd : 0 < d) {α : ℝ≥0} (hα : (d : ℝ) / 2 < α) :
    ∃ C θ : ℝ, 0 < C ∧
      OsBound (gaussSeq (DyadicHaarGlobalIndex d))
        (fun ξ => C * unitCubeWhiteNoiseMajorant d α ξ) 2 θ ∧
      ∀ᵐ ξ ∂gaussSeq (DyadicHaarGlobalIndex d),
        (∀ f : NoiseTest d, tsupport (f : Vec d → ℝ) ⊆ ball 0 1 →
          Tendsto (fun N => unitCubeHaarPairing d N ξ f) atTop (𝓝 (unitCubeWhiteNoise d ξ f))) ∧
        (∀ f g : NoiseTest d, tsupport (f : Vec d → ℝ) ⊆ ball 0 1 →
          tsupport (g : Vec d → ℝ) ⊆ ball 0 1 → ∀ a : ℝ,
          unitCubeWhiteNoise d ξ (f + g) = unitCubeWhiteNoise d ξ f + unitCubeWhiteNoise d ξ g ∧
            unitCubeWhiteNoise d ξ (a • f) = a * unitCubeWhiteNoise d ξ f) ∧
        ∀ f : NoiseTest d, tsupport (f : Vec d → ℝ) ⊆ ball 0 1 → smoothSobolevOneNorm α f ≤ 1 →
          |unitCubeWhiteNoise d ξ f| ≤ C * unitCubeWhiteNoiseMajorant d α ξ := by
  obtain ⟨C, hC, h⟩ := tendsto_unitCubeHaarPairing_and_abs_le_ae hd hα
  obtain ⟨θ, hθ⟩ := osBound_unitCubeWhiteNoiseMajorant hd hα
  refine ⟨C, C * θ, hC, hθ.const_mul hC, ?_⟩
  filter_upwards [h] with ξ hξ
  refine ⟨fun f hf => (hξ f hf).1, fun f g hf hg a =>
    unitCubeWhiteNoise_add_smul (hξ f hf).1 (hξ g hg).1 a, fun f hf h1 => ?_⟩
  have hfin : smoothSobolevOneNorm α f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
  have hM : 0 ≤ unitCubeWhiteNoiseMajorant d α ξ := add_nonneg (abs_nonneg _)
    (tsum_nonneg fun n => unitCubeHeatHaarTimeIntegralMajorant_nonneg d n
      (lt_of_le_of_lt (by positivity) hα) ξ)
  have h1' : (smoothSobolevOneNorm α f).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
  calc |unitCubeWhiteNoise d ξ f|
      ≤ C * unitCubeWhiteNoiseMajorant d α ξ * (smoothSobolevOneNorm α f).toReal :=
        (hξ f hf).2 hfin
    _ ≤ C * unitCubeWhiteNoiseMajorant d α ξ * 1 :=
        mul_le_mul_of_nonneg_left h1' (by positivity)
    _ = _ := mul_one _

end QSH.WhiteNoise
