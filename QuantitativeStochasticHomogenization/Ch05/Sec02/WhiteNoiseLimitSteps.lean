import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatDualityEndpoint
import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarOs
import QuantitativeStochasticHomogenization.Ch06.Sec01.StochasticSeries

/-!
# The limit across Haar levels in Proposition 5.14: the steps

Step 2 of the proof of Proposition 5.14, after (5.33)–(5.34). The Haar approximation of Step 1,
tested against functions supported near `D₀ = [0,1)^d`, is
`W_N = X^{(0)}_{0,0} χ^{(0)} + ∑_{n<N} u_n(0)`, where `u_n(0) = W_{n+1} - W_n` is the level-`n`
Haar field `unitCubeHaarInitial d n`. Its pairing with a test `f` is `unitCubeHaarPairing d N ξ f`.

* By the endpoint duality bound (`abs_integral_unitCubeHaarInitial_mul_le`) and (5.34) in its
  pathwise form, `|∫ u_n(0) f| ≤ C M_n ‖f‖_{W^{α,1}}` almost surely for all `n` and all tests `f`
  supported in the unit ball, with `M_n = unitCubeHeatHaarTimeIntegralMajorant d n α`.
* By (5.34) the `M_n` are `C (n+1)^{1/2} 2^{-βn/2} + O₂(C 2^{-βn/2})`; by Lemma A.4 for series
  (`osBound_tsum_of_summable_scale`) they are almost surely summable and `∑_n M_n ≤ O₂(C)`.
* Hence, almost surely and for every test `f` supported in the unit ball, `W_N(f)` converges.
  The limit `W(f) = unitCubeWhiteNoise d ξ f` is linear in `f`, measurable in `ξ`, and
  `|W(f)| ≤ C M ‖f‖_{W^{α,1}}` with the explicit measurable majorant
  `M = |X^{(0)}_{0,0}| + ∑_n M_n` (`unitCubeWhiteNoiseMajorant`), which is `O₂(C)`.

This file holds the summability of the majorants, the pairings and their measurability and
linearity, and the bounds on one test; `WhiteNoiseLimit.lean` takes the limit. The convergence
for every test, not only those of finite `W^{α,1}` norm, uses the same bound at the integer order
`d > d/2`, where the norm of a test is finite.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace QSH

/-- The positive part keeps a stochastic bound. -/
private theorem OsBound.max_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {s θ : ℝ} (h : OsBound P X s θ) : OsBound P (fun ω => max (X ω) 0) s θ := by
  obtain ⟨hX, hs, hθ, hint⟩ := h
  exact ⟨hX.max measurable_const, hs, hθ, by simpa only [max_assoc, max_self] using hint⟩

end QSH

namespace QSH.WhiteNoise

variable {d : ℕ}

/-! ## The majorants of (5.34) are summable -/

/-- The majorant of (5.34) is nonnegative. -/
theorem unitCubeHeatHaarTimeIntegralMajorant_nonneg (d n : ℕ) {α : ℝ} (hα : 0 < α)
    (ω : DyadicHaarGlobalIndex d → ℝ) : 0 ≤ unitCubeHeatHaarTimeIntegralMajorant d n α ω := by
  have hc : 0 ≤ 2 / α * ((2 : ℝ) ^ (α / 2) - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (by positivity)))
  have hS : 0 ≤ unitCubeHeatHaarTimeMajorantSum d n α ω :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by unfold heatHaarTimeWeight; positivity)
      (unitCubeHeatHaarMeshMajorant_nonneg d n (heatHaarTime k) ω)
  exact add_nonneg (unitCubeHeatHaarSmallTimeMajorant_nonneg d n hα ω) (mul_nonneg hc hS)

/-- The rates `C (n+1)^{1/2} 2^{-bn}` and `C 2^{-bn}` of (5.34) are summable for `b > 0`. -/
theorem summable_sqrt_mul_two_rpow {C b : ℝ} (hC : 0 ≤ C) (hb : 0 < b) :
    (Summable fun n : ℕ => C * Real.sqrt ((n : ℝ) + 1) * (2 : ℝ) ^ (-b * (n : ℝ))) ∧
      Summable fun n : ℕ => C * (2 : ℝ) ^ (-b * (n : ℝ)) := by
  set r : ℝ := (2 : ℝ) ^ (-b) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hpow : ∀ n : ℕ, (2 : ℝ) ^ (-b * (n : ℝ)) = r ^ n := fun n => by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hg : Summable fun n : ℕ => r ^ n := summable_geometric_of_lt_one hr0 hr1
  have hng : Summable fun n : ℕ => (n : ℝ) ^ 1 * r ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr0])
  simp only [hpow]
  refine ⟨Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((hng.add hg).mul_left C), hg.mul_left C⟩
  have hs : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  rw [pow_one, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith) hC

/-- **Summability of the majorants of (5.34)** (Lemma A.4 for series): almost surely the
majorants `M_n` of (5.34) are summable, and `∑_n M_n ≤ O₂(C)` with `C = C(d, α)`. -/
theorem summable_and_osBound_tsum_unitCubeHeatHaarTimeIntegralMajorant (hd : 0 < d) {α : ℝ}
    (hα : (d : ℝ) / 2 < α) :
    (∀ᵐ ω ∂gaussSeq (DyadicHaarGlobalIndex d),
        Summable fun n => unitCubeHeatHaarTimeIntegralMajorant d n α ω) ∧
      ∃ θ : ℝ, OsBound (gaussSeq (DyadicHaarGlobalIndex d))
        (fun ω => ∑' n, unitCubeHeatHaarTimeIntegralMajorant d n α ω) 2 θ := by
  have hα0 : 0 < α := lt_of_le_of_lt (by positivity) hα
  set P := gaussSeq (DyadicHaarGlobalIndex d) with hP
  set M : ℕ → (DyadicHaarGlobalIndex d → ℝ) → ℝ :=
    fun n ω => unitCubeHeatHaarTimeIntegralMajorant d n α ω with hM
  obtain ⟨C, hC, hos⟩ := osBound_unitCubeHeatHaarTimeIntegralMajorant hd hα
  set b : ℝ := min (α - (d : ℝ) / 2) 1 / 2 with hb
  have hb0 : 0 < b := div_pos (lt_min (sub_pos.mpr hα) one_pos) two_pos
  set c : ℕ → ℝ := fun n => C * Real.sqrt ((n : ℝ) + 1) * (2 : ℝ) ^ (-b * (n : ℝ)) with hc
  set θ : ℕ → ℝ := fun n => C * (2 : ℝ) ^ (-b * (n : ℝ)) with hθ
  obtain ⟨hcs, hθs⟩ := summable_sqrt_mul_two_rpow hC.le hb0
  have hcs1 : Summable fun n => c (n + 1) := (summable_nat_add_iff 1).mpr hcs
  have hθs1 : Summable fun n => θ (n + 1) := (summable_nat_add_iff 1).mpr hθs
  set X : ℕ → (DyadicHaarGlobalIndex d → ℝ) → ℝ :=
    fun n ω => max (M (n + 1) ω - c (n + 1)) 0 with hX
  have hXos : ∀ n, OsBound P (X n) 2 (θ (n + 1)) := fun n => (hos (n + 1) n.succ_pos).max_zero
  have hθpos : 0 < ∑' n, θ (n + 1) :=
    hθs1.tsum_pos (fun n => by positivity) 0 (by positivity)
  obtain ⟨hXs, hXsum⟩ := osBound_tsum_of_summable_scale one_le_two
    (fun n ω => le_max_right _ _) hθs1 hθpos hXos
  -- the level `0`
  obtain ⟨c₀, θ₀, h0⟩ : ∃ c₀ θ₀ : ℝ, OsBound P (fun ω => M 0 ω - c₀) 2 θ₀ := by
    have he : M 0 = unitCubeHeatHaarSmallTimeMajorant d 0 α := funext fun ω => by
      simp [hM, unitCubeHeatHaarTimeIntegralMajorant, unitCubeHeatHaarTimeMajorantSum]
    exact ⟨_, _, by rw [he]; exact osBound_unitCubeHeatHaarSmallTimeMajorant hd hα0 0⟩
  have hsum : ∀ᵐ ω ∂P, Summable (fun n => M n ω) ∧
      ∑' n, M n ω ≤ M 0 ω + ∑' n, c (n + 1) + ∑' n, X n ω := by
    filter_upwards [hXs] with ω hω
    have hle : ∀ n, M (n + 1) ω ≤ c (n + 1) + X n ω := fun n => by
      have := le_max_left (M (n + 1) ω - c (n + 1)) 0
      simp only [hX]
      linarith
    have hs1 : Summable fun n => M (n + 1) ω := Summable.of_nonneg_of_le
      (fun n => unitCubeHeatHaarTimeIntegralMajorant_nonneg d (n + 1) hα0 ω) hle (hcs1.add hω)
    have hs : Summable fun n => M n ω := (summable_nat_add_iff 1).mp hs1
    refine ⟨hs, ?_⟩
    rw [hs.tsum_eq_zero_add, add_assoc, ← hcs1.tsum_add hω]
    exact add_le_add le_rfl (hs1.tsum_le_tsum hle (hcs1.add hω))
  refine ⟨hsum.mono fun ω h => h.1, ?_⟩
  set K : ℝ := c₀ + ∑' n, c (n + 1)
  have hK : OsBound P (fun _ => K) 2 ((|K| + 1) / Real.log 2 ^ (2 : ℝ)⁻¹) :=
    osBound_of_le_const measurable_const two_pos (by positivity)
      (Eventually.of_forall fun _ => (le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))
  have htot := osBound_add (osBound_add h0 hK one_le_two) hXsum one_le_two
  refine ⟨_, htot.of_le_ae (Measurable.tsum fun n =>
    measurable_unitCubeHeatHaarTimeIntegralMajorant d n α) ?_⟩
  filter_upwards [hsum] with ω hω
  have := hω.2
  simp only [K]
  linarith

/-! ## The pairings of the Haar approximations -/

/-- The index of the coefficient `X^{(0)}_{0,0}` of `χ^{(0)} = 1_{D₀}` in Step 1. -/
def unitCubeHaarBaseIndex (d : ℕ) : DyadicHaarGlobalIndex d := Sum.inl 0

/-- The pairing `W_N(f)` of the Haar approximation of Step 2 with a test `f`:
`X^{(0)}_{0,0} ∫_{D₀} f + ∑_{n<N} ∫ u_n(0) f`, with `u_n(0) = W_{n+1} - W_n`. -/
def unitCubeHaarPairing (d N : ℕ) (ξ : DyadicHaarGlobalIndex d → ℝ) (f : NoiseTest d) : ℝ :=
  ξ (unitCubeHaarBaseIndex d) * (∫ x in dyadicCell 0 (0 : Fin d → ℤ), f x) +
    ∑ n ∈ Finset.range N, ∫ x, unitCubeHaarInitial d n ξ x * f x

/-- The limit `W(f) = lim_N W_N(f)` of Step 2 (the junk value of `limUnder` off the event of
convergence). -/
def unitCubeWhiteNoise (d : ℕ) (ξ : DyadicHaarGlobalIndex d → ℝ) (f : NoiseTest d) : ℝ :=
  limUnder atTop fun N => unitCubeHaarPairing d N ξ f

/-- The explicit majorant of Step 2: `|X^{(0)}_{0,0}| + ∑_n M_n`, with `M_n` the majorant of
(5.34) at the level `n`. -/
def unitCubeWhiteNoiseMajorant (d : ℕ) (α : ℝ) (ξ : DyadicHaarGlobalIndex d → ℝ) : ℝ :=
  |ξ (unitCubeHaarBaseIndex d)| + ∑' n, unitCubeHeatHaarTimeIntegralMajorant d n α ξ

/-- The majorant of Step 2 is measurable. -/
theorem measurable_unitCubeWhiteNoiseMajorant (d : ℕ) (α : ℝ) :
    Measurable (unitCubeWhiteNoiseMajorant d α) :=
  (measurable_pi_apply (unitCubeHaarBaseIndex d)).abs.add
    (Measurable.tsum fun n => measurable_unitCubeHeatHaarTimeIntegralMajorant d n α)

/-- **The majorant of Step 2 is `O₂(C)`**, with `C = C(d, α)`. -/
theorem osBound_unitCubeWhiteNoiseMajorant (hd : 0 < d) {α : ℝ} (hα : (d : ℝ) / 2 < α) :
    ∃ θ : ℝ, OsBound (gaussSeq (DyadicHaarGlobalIndex d)) (unitCubeWhiteNoiseMajorant d α) 2 θ := by
  obtain ⟨-, θ, hθ⟩ := summable_and_osBound_tsum_unitCubeHeatHaarTimeIntegralMajorant hd hα
  have h0 := osBound_abs_gaussian_of_variance_le (P := gaussSeq (DyadicHaarGlobalIndex d))
    (measurable_pi_apply (unitCubeHaarBaseIndex d)) (v := 1)
    ⟨(measurable_pi_apply _).aemeasurable, map_dyadicHaarGaussian_coord d _⟩ one_pos
    (by norm_num)
  exact ⟨_, osBound_add h0 hθ one_le_two⟩

/-- The pairing of a level-`n` Haar field with a test, expanded in the Gaussian coordinates. -/
theorem integral_unitCubeHaarInitial_mul (d n : ℕ) (ξ : DyadicHaarGlobalIndex d → ℝ)
    (f : NoiseTest d) :
    ∫ x, unitCubeHaarInitial d n ξ x * f x =
      ∑ z ∈ unitCubeHaarPositions d n, ∑ m : {m : Fin d → Fin 2 // m ≠ 0},
        ξ (unitCubeHaarCoordinate d n (z, m)) * ∫ x, dyadicHaar (n : ℤ) z m.1 x * f x := by
  obtain ⟨B, hB⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  have hi : ∀ (z : Fin d → ℤ) (m : Fin d → Fin 2),
      Integrable fun x => dyadicHaar (n : ℤ) z m x * f x := fun z m => by
    have h := integrable_dyadicHaar_mul_lipschitz (n : ℤ) z m 0 (fun _ => 1)
      (LipschitzWith.const (1 : ℝ) : LipschitzWith 0 (fun _ : Vec d => (1 : ℝ)))
    simp only [mul_one] at h
    exact h.mul_bdd f.continuous.aestronglyMeasurable (Eventually.of_forall hB)
  simp only [unitCubeHaarInitial, Finset.sum_mul]
  rw [integral_finsetSum _ fun z _ => integrable_finsetSum _ fun m _ => by
    simpa only [mul_assoc] using (hi z m.1).const_mul (ξ (unitCubeHaarCoordinate d n (z, m)))]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_finsetSum _ fun m _ => by
    simpa only [mul_assoc] using (hi z m.1).const_mul (ξ (unitCubeHaarCoordinate d n (z, m)))]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [mul_assoc]
  exact integral_const_mul _ _

/-- The Haar pairings are measurable in the Gaussian sample. -/
theorem measurable_unitCubeHaarPairing (d N : ℕ) (f : NoiseTest d) :
    Measurable fun ξ => unitCubeHaarPairing d N ξ f := by
  simp only [unitCubeHaarPairing, integral_unitCubeHaarInitial_mul]
  exact ((measurable_pi_apply (unitCubeHaarBaseIndex d)).mul_const _).add
    (Finset.measurable_sum _ fun n _ => Finset.measurable_sum _ fun z _ =>
      Finset.measurable_sum _ fun m _ =>
        (measurable_pi_apply (unitCubeHaarCoordinate d n (z, m))).mul_const _)

/-- The limit `W(f)` is measurable in the Gaussian sample. -/
theorem measurable_unitCubeWhiteNoise (d : ℕ) (f : NoiseTest d) :
    Measurable fun ξ => unitCubeWhiteNoise d ξ f :=
  (StronglyMeasurable.limUnder fun N =>
    (measurable_unitCubeHaarPairing d N f).stronglyMeasurable).measurable

/-- The Haar pairings are additive in the test. -/
theorem unitCubeHaarPairing_add (d N : ℕ) (ξ : DyadicHaarGlobalIndex d → ℝ)
    (f g : NoiseTest d) :
    unitCubeHaarPairing d N ξ (f + g) =
      unitCubeHaarPairing d N ξ f + unitCubeHaarPairing d N ξ g := by
  have hf := f.continuous.integrable_of_hasCompactSupport (μ := volume) f.hasCompactSupport
  have hg := g.continuous.integrable_of_hasCompactSupport (μ := volume) g.hasCompactSupport
  have hu : ∀ n (h : NoiseTest d), Integrable fun x => unitCubeHaarInitial d n ξ x * h x :=
    fun n h => (integrable_unitCubeHaarInitial d n ξ).mul_bdd h.continuous.aestronglyMeasurable
      (Eventually.of_forall
        (h.continuous.bounded_above_of_compact_support h.hasCompactSupport).choose_spec)
  simp only [unitCubeHaarPairing, FunLike.coe_add, Pi.add_apply, mul_add]
  rw [integral_add hf.integrableOn hg.integrableOn, Finset.sum_congr rfl fun n _ =>
    integral_add (hu n f) (hu n g), Finset.sum_add_distrib]
  ring

/-- The Haar pairings are homogeneous in the test. -/
theorem unitCubeHaarPairing_smul (d N : ℕ) (ξ : DyadicHaarGlobalIndex d → ℝ) (a : ℝ)
    (f : NoiseTest d) :
    unitCubeHaarPairing d N ξ (a • f) = a * unitCubeHaarPairing d N ξ f := by
  simp only [unitCubeHaarPairing, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    mul_left_comm _ a, integral_const_mul, Finset.mul_sum, mul_add]

/-! ## The bounds on a single test -/

/-- `‖f‖_{L¹} ≤ ‖f‖_{W^{α,1}}`: the zero multi-index term of the test norm of (5.20). -/
theorem eLpNorm_one_le_smoothSobolevOneNorm (α : ℝ≥0) (f : NoiseTest d) :
    eLpNorm (f : Vec d → ℝ) 1 volume ≤ smoothSobolevOneNorm α f :=
  eLpNorm_foldr_le_smoothSobolevOneNorm α f [] (Nat.zero_le _)

/-- The level-`0` term: `|∫_{D₀} f| ≤ ‖f‖_{W^{α,1}}`. -/
theorem ofReal_abs_setIntegral_unitCell_le (α : ℝ≥0) (f : NoiseTest d) :
    ENNReal.ofReal |∫ x in dyadicCell 0 (0 : Fin d → ℤ), f x| ≤ smoothSobolevOneNorm α f := by
  rw [← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [← eLpNorm_one_eq_lintegral_enorm]
  · exact eLpNorm_one_le_smoothSobolevOneNorm α f
  · exact f.continuous.aestronglyMeasurable

/-- A derivative of a test function is in `L¹`. -/
theorem eLpNorm_multiIndexDerivative_ne_top {k : ℕ} (w : Fin d → Fin (k + 1)) (f : NoiseTest d) :
    eLpNorm (multiIndexDerivative w (f : Vec d → ℝ)) 1 volume ≠ ⊤ := by
  set l := (List.finRange d).flatMap fun j => List.replicate (w j).val j
  have h : multiIndexDerivative w (f : Vec d → ℝ) = ⇑(foldrLineDeriv l f) := by
    rw [coe_foldrLineDeriv]
    rfl
  rw [h]
  exact ((foldrLineDeriv l f).continuous.memLp_of_hasCompactSupport
    (foldrLineDeriv l f).hasCompactSupport).eLpNorm_ne_top

/-- At a natural order the test norm of (5.20) of a test function is finite. -/
theorem smoothSobolevOneNorm_natCast_ne_top (k : ℕ) (f : NoiseTest d) :
    smoothSobolevOneNorm (k : ℝ≥0) f ≠ ⊤ := by
  have hβ : ((k : ℝ≥0) : ℝ) - (⌊((k : ℝ≥0) : ℝ)⌋₊ : ℝ) = 0 := by simp
  simp only [smoothSobolevOneNorm, hβ, ite_true, add_zero]
  refine ENNReal.sum_ne_top.mpr fun w _ => ?_
  split_ifs
  · exact eLpNorm_multiIndexDerivative_ne_top w f
  · exact ENNReal.zero_ne_top

/-- The endpoint duality bound with a majorant of the time integral, as a real inequality. -/
theorem abs_integral_unitCubeHaarInitial_mul_le_of_le {m : ℝ≥0} {C M : ℝ} (hC : 0 ≤ C)
    (hM : 0 ≤ M) {n : ℕ} {ξ : DyadicHaarGlobalIndex d → ℝ} {f : NoiseTest d}
    (h : ENNReal.ofReal |∫ x, unitCubeHaarInitial d n ξ x * f x| ≤
      ENNReal.ofReal C * unitCubeHeatHaarTimeIntegral d n m ξ * smoothSobolevOneNorm m f)
    (hT : unitCubeHeatHaarTimeIntegral d n m ξ ≤ ENNReal.ofReal M)
    (hf : smoothSobolevOneNorm m f ≠ ⊤) :
    |∫ x, unitCubeHaarInitial d n ξ x * f x| ≤ C * M * (smoothSobolevOneNorm m f).toReal := by
  have h' := h.trans (mul_le_mul' (mul_le_mul' le_rfl hT) le_rfl)
  rw [← ENNReal.ofReal_toReal hf, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h'
  exact h'

end QSH.WhiteNoise
