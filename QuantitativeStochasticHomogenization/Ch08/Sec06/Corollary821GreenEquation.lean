import QuantitativeStochasticHomogenization.Ch08.Sec05.GreenEllipticBridgeTime
import QuantitativeStochasticHomogenization.Ch08.Sec05.CentredCaccioppoli
import QuantitativeStochasticHomogenization.Ch08.Sec06.Statements
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakCongruence

/-!
# Corollary 8.21: the equation of `G(·, y)` away from the pole, from Lemma 8.1 and (8.47)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.6, proof of Corollary 8.21, (8.75) (AKM.txt 21443–21445). The `C^{1,1}` argument behind
(8.75) uses that `G(·, y)` solves `-∇·(a∇G(·, y)) = 0` in `ℝ^d \ {y}` with `∇G(·, y)` the weak
gradient `DG(·, y)` of the statement; the print takes this for granted (the definition (8.50) of
`G` and (E.1)). Filled gap, for `d ≥ 3`, under the hypotheses of `corollary_8_21_statement` only
(`IsParabolicGreenFunction`, the weak gradient of `P(t, ·, y)` at every time, and the
Nash–Aronson bound `IsNashAronsonBounded`).

The bridge of Section 8.5 (`hasWeakGradient_ellipticGreenOf`, `hasWeakDivergence_greenGradOf`,
`greenGradientTimeSq_of_energyBound`) derives the same from the regularity hypothesis
`IsParabolicGreenRegular` and the gradient bound (E.8) (`GreenGradientEnergyBound`), which are not
hypotheses of the corollary. Its proofs use only the first component of `IsParabolicGreenRegular`
(the weak gradient of `P(t, ·, y)`) and (E.8) only through the slice bound of `∇ₓP(t, ·, y)` on
`B_{√t}(z)`; the slice bound also follows from Lemma 8.1 and (8.47) (`green_slice_large`, the
deterministic case of erratum 8.5-c (ii)). The first five results below repeat those proofs with
these two replacements (the x-part of (E.8) from Lemma 8.1 + (8.47)):

* `green_slice_le_of_ae_of_grad`, `green_slice_large_of_grad`: `green_slice_le_of_ae` and
  `green_slice_large` with the weak gradient of `P(t, ·, y)` in place of `IsParabolicGreenRegular`;
* `lintegral_greenDxP_sq_poleAnnulus_le_of_grad`: the slice bound on an annulus around `y`, with
  `green_slice_large_of_grad` at `r = √t` in place of (E.8) (constant `C₁ C₂`);
* `greenGradientTimeSq_of_nashAronson`: `GreenGradientTimeSq DxP y` (`d ≥ 3`) from Lemma 8.1 and
  (8.47), as `greenGradientTimeSq_of_energyBound`;
* `hasWeakGradient_ellipticGreenOf_of_grad`: `∇G(·, y) = ∫_0^∞ ∇ₓP(t, ·, y) dt` weakly on
  `ℝ^d \ {y}`, as `hasWeakGradient_ellipticGreenOf`;
* `nashAronsonUpperBound_of_isNashAronsonBounded`: the corollary's (8.47) at `α = (2Λ)⁻¹`;
* `greenGradient_equation_of_nashAronson`: for every weak gradient `DG(·, y)` of `G(·, y)` on
  `ℝ^d \ {y}`, `DG(·, y) = ∫_0^∞ ∇ₓP(t, ·, y) dt` almost everywhere (uniqueness of weak gradients)
  and `∇·(a DG(·, y)) = 0` weakly on `ℝ^d \ {y}` (`hasWeakDivergence_greenGradOf`).
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

section Grad

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d}

/-- `green_slice_le_of_ae` with the weak gradient of `P(t, ·, y)` at every time in place of
`IsParabolicGreenRegular` (its only use there): a bound for almost every time of `(t, t + δ)` on an
open `U ⊆ B_ρ(x₀)` gives the bound and `L²` at time `t`. -/
theorem green_slice_le_of_ae_of_grad (hP : IsParabolicGreenFunction a P DxP DyP)
    (hR1 : ∀ t, 0 < t → ∀ y, HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y))
    (y x₀ : Vec d) {ρ t δ m : ℝ}
    {U : Set (Vec d)} (hU : IsOpen U) (hUb : U ⊆ ball x₀ ρ) (hU0 : volume U ≠ 0) (ht : 0 < t)
    (hδ : 0 < δ) (hm : 0 ≤ m)
    (hae : ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume U (fun x => DxP τ x y) ≤ m) :
    (∀ i, MemLp (fun x => DxP t x y i) 2 (volume.restrict U)) ∧
      vectorRms volume U (fun x => DxP t x y) ≤ m := by
  have hUt : volume U ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_lt_top x₀ ρ).ne (measure_mono hUb)
  have hcont : ContinuousOn (fun z : Vec d × ℝ => P z.2 z.1 y) (U ×ˢ Icc t (t + δ)) := by
    refine hP.continuousOn.comp (Continuous.continuousOn
      (continuous_snd.prodMk (continuous_fst.prodMk continuous_const))) fun z hz => ?_
    exact ⟨show 0 < z.2 from ht.trans_le hz.2.1, mem_univ _⟩
  refine slice_vectorRms_le_of_ae (v := fun z => P z.2 z.1 y) (Dv := fun z => DxP z.2 z.1 y)
    hU hU0 hUt hδ hm hcont ((hR1 t ht y).mono (subset_univ U)) ?_
  filter_upwards [hae, green_slice_memLp_ae hP y x₀ ρ ht hδ, ae_restrict_mem measurableSet_Ioo]
    with τ h1 h2 h3
  exact ⟨(hR1 τ (ht.trans h3.1) y).mono (subset_univ U),
    fun i => (h2 i).mono_measure (Measure.restrict_mono hUb le_rfl), h1⟩


/-- `green_slice_large` (Lemma 8.1, Lemma 8.2 and (8.47) on a cover of `B_r(x)`, `r ∈ [√t/8, √t]`)
with the weak gradient of `P(t, ·, y)` at every time in place of `IsParabolicGreenRegular`. -/
theorem green_slice_large_of_grad {C₁ C₂ K α α₁ ε : ℝ} (hd : 0 < d) (h81 : CentredLemma81 d Λ C₁)
    (h82 : CentredLemma82 d Λ C₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) (hα : 0 ≤ α)
    (hε : 0 < ε) (hεα : α * (1 + ε) ^ 2 ≤ α₁) (hP : IsParabolicGreenFunction a P DxP DyP)
    (hR1 : ∀ t, 0 < t → ∀ y, HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y))
    (hNA : NashAronsonUpperBound P α₁ K)
    {x y : Vec d} {t r : ℝ} (ht : 0 < t) (hr1 : Real.sqrt t / 8 ≤ r) (hr2 : r ≤ Real.sqrt t) :
    (∀ i, MemLp (fun x' => DxP t x' y i) 2 (volume.restrict (ball x r))) ∧
      vectorRms volume (ball x r) (fun x' => DxP t x' y) ≤
        Real.sqrt ((16 * d + 1) ^ d) * (4 * C₁ * C₂ * (K * envelopeConst d α ε *
          (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) /
          Real.sqrt t) := by
  set M := K * envelopeConst d α ε *
    (t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t))) with hMdef
  have hM : 0 ≤ M := by rw [hMdef]; unfold envelopeConst; positivity
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  set ρ := Real.sqrt t / 8 with hρdef
  have hρ : 0 < ρ := by positivity
  have hr : 0 < r := hρ.trans_le hr1
  set δ := min (ε * t) (ρ ^ 2) with hδdef
  have hδ : 0 < δ := lt_min (mul_pos hε ht) (pow_pos hρ 2)
  set m₁ := C₂ * (C₁ * (2 * ρ)⁻¹ * M) with hm₁
  have hm₁0 : 0 ≤ m₁ := by
    rw [hm₁]
    have := inv_nonneg.2 (show (0 : ℝ) ≤ 2 * ρ by positivity)
    positivity
  have hb : ∀ i : Fin d → Fin (16 * d + 1), ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume (ball (latticeCentre x ρ i) ρ) (fun x' => DxP τ x' y) ≤ m₁ := by
    intro i
    refine green_ball_ae_large h81 h82 hC₁ hC₂ hK hα hε hεα hP hNA ht hδ (min_le_left _ _)
      (min_le_right _ _) ?_
    have := euclideanNorm_latticeCentre_sub_le hd x hρ i
    rw [hρdef] at this
    linarith
  have hsubB : ∀ i : Fin d → Fin (16 * d + 1),
      ball (latticeCentre x ρ i) ρ ⊆ ball x (8 * d * ρ + ρ) := fun i =>
    ball_subset_ball_of_add_le (by linarith [euclideanNorm_latticeCentre_sub_le hd x hρ i])
  have hmem := green_slice_memLp_ae hP y x (8 * d * ρ + ρ) ht hδ
  have hae : ∀ᵐ τ ∂(volume.restrict (Ioo t (t + δ))),
      vectorRms volume (ball x r) (fun x' => DxP τ x' y) ≤
        Real.sqrt (Fintype.card (Fin d → Fin (16 * d + 1))) * m₁ := by
    filter_upwards [ae_all_iff.2 hb, hmem] with τ hτb hτm
    refine vectorRms_le_of_cover (volBallPos_t815 x hr)
      ((ball_subset_ball_t815 (by rw [hρdef]; linarith)).trans
        (ball_subset_iUnion_latticeCentre hd x hρ))
      (fun i => volBallLe_t815 _ _ hρ hr1) (fun i => volBallPos_t815 _ hρ)
      (fun i j => (hτm j).mono_measure (Measure.restrict_mono (hsubB i) le_rfl)) hm₁0 hτb
  have key := green_slice_le_of_ae_of_grad hP hR1 y x (isOpen_ball x r) subset_rfl
    (volume_ball_pos x hr).ne' ht hδ (by positivity) hae
  refine ⟨key.1, key.2.trans (le_of_eq ?_)⟩
  rw [hm₁, hρdef, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  field_simp
  ring


/-- **One time slice on the annulus, from Lemma 8.1 and (8.47)**:
`∫_A |∂_iP(t, ·, y)|² ≤ |A_{√t}| (L t^{-d/2} e^{-αm²/(4t)}/√t)²` with `α = α₁/4` and
`L = greenSliceConst d (C₁ C₂) K α₁`; the proof of `lintegral_greenDxP_sq_poleAnnulus_le` with
`green_slice_large_of_grad` at `r = √t` in place of (E.8). -/
theorem lintegral_greenDxP_sq_poleAnnulus_le_of_grad (hd : 0 < d) {C₁ C₂ K α₁ : ℝ}
    (h81 : CentredLemma81 d Λ C₁)
    (h82 : CentredLemma82 d Λ C₂) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K) (hα₁ : 0 < α₁)
    (hP : IsParabolicGreenFunction a P DxP DyP)
    (hR1 : ∀ t, 0 < t → ∀ y, HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y))
    (hNA : NashAronsonUpperBound P α₁ K) {y : Vec d} {δ M t m : ℝ} (ht : 0 < t)
    (hm : 0 ≤ m)
    (hmA : ∀ z ∈ poleAnnulus y (δ - Real.sqrt t) (M + Real.sqrt t), m ≤ euclideanNorm (z - y))
    (i : Fin d) :
    ∫⁻ w in poleAnnulus y δ M, ‖DxP t w y i‖ₑ ^ 2 ≤
      volume (poleAnnulus y (δ - Real.sqrt t) (M + Real.sqrt t)) *
        ENNReal.ofReal ((greenSliceConst d (C₁ * C₂) K α₁ * (t ^ (-(d : ℝ) / 2) *
          Real.exp (-(α₁ / 4 * m ^ 2) / (4 * t))) / Real.sqrt t) ^ 2) := by
  set L := greenSliceConst d (C₁ * C₂) K α₁ with hLdef
  have hL : 0 ≤ L := greenSliceConst_nonneg (mul_nonneg hC₁ hC₂) hK
  have hr : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  set V := volume (ball (0 : Vec d) (Real.sqrt t)) with hV
  have hV0 : V ≠ 0 := volume_ball_ne_zero' 0 hr
  have hVt : V ≠ ∞ := volume_ball_ne_top' 0 _
  have hVz : ∀ z : Vec d, volume (ball z (Real.sqrt t)) = V := fun z => by
    rw [hV, ← preimage_add_right_ball z, measure_preimage_add_right]
  set Bm := L * (t ^ (-(d : ℝ) / 2) * Real.exp (-(α₁ / 4 * m ^ 2) / (4 * t))) / Real.sqrt t
    with hBm
  have hg : AEMeasurable (fun w => ‖DxP t w y i‖ₑ ^ 2) volume := by
    have h := ((hR1 t ht y) i).2.1.aestronglyMeasurable
    rw [Measure.restrict_univ] at h
    exact h.enorm.pow_const 2
  have hball : ∀ z ∈ poleAnnulus y (δ - Real.sqrt t) (M + Real.sqrt t),
      ∫⁻ w in ball z (Real.sqrt t), ‖DxP t w y i‖ₑ ^ 2 ≤ V * ENNReal.ofReal (Bm ^ 2) := by
    intro z hz
    have hs := green_slice_large_of_grad (x := z) (y := y) (r := Real.sqrt t) hd h81 h82 hC₁ hC₂ hK
      (by positivity : 0 ≤ α₁ / 4) one_pos (by nlinarith) hP hR1 hNA ht (by linarith) le_rfl
    have hzm : euclideanSq (z - y) ≥ m ^ 2 := by
      have h1 := hmA z hz
      have h2 : euclideanNorm (z - y) ^ 2 = euclideanSq (z - y) := Real.sq_sqrt (euclideanSq_nonneg _)
      rw [← h2]
      exact pow_le_pow_left₀ hm h1 2
    have hle : Real.sqrt ((16 * d + 1) ^ d) * (4 * C₁ * C₂ * (K * envelopeConst d (α₁ / 4) 1 *
        (t ^ (-(d : ℝ) / 2) * Real.exp (-(α₁ / 4 * euclideanSq (z - y)) / (4 * t)))) /
          Real.sqrt t) ≤ Bm := by
      have e : Real.sqrt ((16 * d + 1) ^ d) * (4 * C₁ * C₂ * (K * envelopeConst d (α₁ / 4) 1 *
          (t ^ (-(d : ℝ) / 2) * Real.exp (-(α₁ / 4 * euclideanSq (z - y)) / (4 * t)))) /
            Real.sqrt t) = L * (t ^ (-(d : ℝ) / 2) *
              Real.exp (-(α₁ / 4 * euclideanSq (z - y)) / (4 * t))) / Real.sqrt t := by
        rw [hLdef, greenSliceConst]
        ring
      rw [e, hBm]
      gcongr
    have h := lintegral_sq_apply_le_of_vectorRms (volume_ball_ne_top' z _) hs.1 (hs.2.trans hle) i
    refine h.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, hVz, ENNReal.ofReal_toReal hVt]
  calc ∫⁻ w in poleAnnulus y δ M, ‖DxP t w y i‖ₑ ^ 2
      ≤ V⁻¹ * ∫⁻ z in poleAnnulus y (δ - Real.sqrt t) (M + Real.sqrt t),
          ∫⁻ w in ball z (Real.sqrt t), ‖DxP t w y i‖ₑ ^ 2 := lintegral_le_ball_average hg y hr
    _ ≤ V⁻¹ * ∫⁻ z in poleAnnulus y (δ - Real.sqrt t) (M + Real.sqrt t),
          V * ENNReal.ofReal (Bm ^ 2) := by
        exact mul_le_mul_right (setLIntegral_mono' (measurableSet_poleAnnulus _ _ _) hball) _
    _ = _ := by
        rw [setLIntegral_const, ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel hV0 hVt, one_mul,
          mul_comm]


/-- **`GreenGradientTimeSq DxP y` from Lemma 8.1 and (8.47)** (`d ≥ 3`):
`∫_A (∫_0^∞ |∂_iP(t, w, y)| dt)² dw < ∞` on every annulus `A = {δ ≤ |w - y| ≤ M}`, `δ > 0`; the
proof of `greenGradientTimeSq_of_energyBound` with `lintegral_greenDxP_sq_poleAnnulus_le_of_grad`
(Cauchy–Schwarz in time with the weight `t^{1/2} + t^{5/4}`, the slice bound for `t ≤ δ²/4` and
`t > δ²/4`, Tonelli). -/
theorem greenGradientTimeSq_of_nashAronson (hd : 2 < d) (hΛ : 1 ≤ Λ) {K α₁ : ℝ} (hK : 0 ≤ K)
    (hα₁ : 0 < α₁)
    (hP : IsParabolicGreenFunction a P DxP DyP)
    (hR1 : ∀ t, 0 < t → ∀ y, HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y))
    (hNA : NashAronsonUpperBound P α₁ K) (y : Vec d) : GreenGradientTimeSq DxP y := by
  intro δ M hδ i
  have hd0 : 0 < d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C₂, hC₂, h82⟩ := lemma_8_2_at d Λ
  obtain ⟨C₁, hC₁, h81⟩ := lemma_8_1_at (d := d) hΛ hd0
  set L := greenSliceConst d (C₁ * C₂) K α₁ with hLdef
  have hL : 0 ≤ L := greenSliceConst_nonneg (mul_nonneg hC₁.le hC₂.le) hK
  set H : ℝ → ℝ≥0∞ := fun t => ∫⁻ w in poleAnnulus y δ M, ‖DxP t w y i‖ₑ ^ 2 with hH
  set τ := δ ^ 2 / 4 with hτ
  have hτ0 : 0 < τ := by positivity
  set c := α₁ * δ ^ 2 / 32 with hc
  have hc0 : 0 < c := by positivity
  -- small times
  have hsmall : ∀ t ∈ Ioc 0 τ, ENNReal.ofReal (timeWeight t) * H t ≤
      volume (ball y (M + δ / 2 + 1)) * ENNReal.ofReal (L ^ 2) *
        (ENNReal.ofReal (t ^ (-(d : ℝ) - 1 / 2) * Real.exp (-c / t)) +
          ENNReal.ofReal (t ^ (-(d : ℝ) + 1 / 4) * Real.exp (-c / t))) := by
    intro t ht
    have hst : Real.sqrt t ≤ δ / 2 := by
      rw [show δ / 2 = Real.sqrt ((δ / 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (by have := ht.2; rw [hτ] at this; nlinarith)
    have h := lintegral_greenDxP_sq_poleAnnulus_le_of_grad hd0 h81 h82 hC₁.le hC₂.le hK hα₁ hP hR1 hNA
      ht.1
      (y := y) (M := M) (δ := δ) (m := δ / 2) (by positivity) (fun z hz => by linarith [hz.1]) i
    have hvol : volume (poleAnnulus y (δ - Real.sqrt t) (M + Real.sqrt t)) ≤
        volume (ball y (M + δ / 2 + 1)) :=
      measure_mono fun z hz => (show euclideanNorm (z - y) < M + δ / 2 + 1 by linarith [hz.2])
    have hE : Real.exp (-(α₁ / 4 * (δ / 2) ^ 2) / (4 * t)) ^ 2 = Real.exp (-c / t) := by
      rw [← Real.exp_nat_mul]
      congr 1
      rw [hc]
      field_simp
      ring
    calc ENNReal.ofReal (timeWeight t) * H t
        ≤ ENNReal.ofReal (timeWeight t) * (volume (ball y (M + δ / 2 + 1)) *
            ENNReal.ofReal ((L * (t ^ (-(d : ℝ) / 2) *
              Real.exp (-(α₁ / 4 * (δ / 2) ^ 2) / (4 * t))) / Real.sqrt t) ^ 2)) := by
          gcongr
          exact h.trans (by gcongr)
      _ = volume (ball y (M + δ / 2 + 1)) * ENNReal.ofReal (timeWeight t * (L * (t ^ (-(d : ℝ) / 2) *
              Real.exp (-(α₁ / 4 * (δ / 2) ^ 2) / (4 * t))) / Real.sqrt t) ^ 2) := by
          rw [ENNReal.ofReal_mul (timeWeight_pos ht.1).le]
          ring
      _ = volume (ball y (M + δ / 2 + 1)) * ENNReal.ofReal (L ^ 2 *
            (t ^ (-(d : ℝ) - 1 / 2) * Real.exp (-c / t) +
              t ^ (-(d : ℝ) + 1 / 4) * Real.exp (-c / t))) := by
          rw [timeWeight_mul_sq_eq ht.1, hE]
          congr 2
          ring
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul (sq_nonneg L), mul_assoc]
          gcongr
          exact ENNReal.ofReal_add_le
  -- large times
  set κ := 2 * (|M| + 1) / δ + 1 with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hlarge : ∀ t ∈ Ioi τ, ENNReal.ofReal (timeWeight t) * H t ≤
      volume (ball (0 : Vec d) 1) * ENNReal.ofReal (κ ^ d * L ^ 2) *
        (ENNReal.ofReal (t ^ (-(d : ℝ) / 2 - 1 / 2)) +
          ENNReal.ofReal (t ^ (-(d : ℝ) / 2 + 1 / 4))) := by
    intro t ht
    have ht0 : 0 < t := lt_trans hτ0 ht
    have hst : δ / 2 ≤ Real.sqrt t := by
      rw [show δ / 2 = Real.sqrt ((δ / 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
      exact Real.sqrt_le_sqrt (by have := le_of_lt (show τ < t from ht); rw [hτ] at this; nlinarith)
    have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
    have h := lintegral_greenDxP_sq_poleAnnulus_le_of_grad hd0 h81 h82 hC₁.le hC₂.le hK hα₁ hP hR1 hNA
      ht0
      (y := y) (M := M) (δ := δ) (m := 0) le_rfl (fun z _ => Real.sqrt_nonneg _) i
    have hrad : |M| + Real.sqrt t + 1 ≤ κ * Real.sqrt t := by
      have h2 : 1 ≤ 2 * Real.sqrt t / δ := by rw [le_div_iff₀ hδ]; linarith
      have e : κ * Real.sqrt t = (|M| + 1) * (2 * Real.sqrt t / δ) + Real.sqrt t := by
        rw [hκ]
        field_simp
      rw [e]
      nlinarith [abs_nonneg M]
    have hvol : volume (poleAnnulus y (δ - Real.sqrt t) (M + Real.sqrt t)) ≤
        ENNReal.ofReal (κ ^ d * t ^ ((d : ℝ) / 2)) * volume (ball (0 : Vec d) 1) := by
      have hpos : 0 < |M| + Real.sqrt t + 1 := by positivity
      calc volume (poleAnnulus y (δ - Real.sqrt t) (M + Real.sqrt t))
          ≤ volume (ball y (|M| + Real.sqrt t + 1)) :=
            measure_mono fun z hz => (show euclideanNorm (z - y) < |M| + Real.sqrt t + 1 by
              linarith [hz.2, le_abs_self M])
        _ = ENNReal.ofReal ((|M| + Real.sqrt t + 1) ^ d) * volume (ball (0 : Vec d) 1) :=
            volume_ball_eq_ofReal_pow_mul y hpos
        _ ≤ _ := by
            gcongr
            calc (|M| + Real.sqrt t + 1) ^ d ≤ (κ * Real.sqrt t) ^ d :=
                  pow_le_pow_left₀ hpos.le hrad d
              _ = κ ^ d * t ^ ((d : ℝ) / 2) := by
                  rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)),
                    ← Real.rpow_mul ht0.le]
                  congr 2
                  ring
    have h0 : Real.exp (-(α₁ / 4 * (0 : ℝ) ^ 2) / (4 * t)) = 1 := by simp
    rw [h0, mul_one] at h
    have hpow1 : t ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) - 1 / 2) = t ^ (-(d : ℝ) / 2 - 1 / 2) := by
      rw [← Real.rpow_add ht0]
      congr 1
      ring
    have hpow2 : t ^ ((d : ℝ) / 2) * t ^ (-(d : ℝ) + 1 / 4) = t ^ (-(d : ℝ) / 2 + 1 / 4) := by
      rw [← Real.rpow_add ht0]
      congr 1
      ring
    calc ENNReal.ofReal (timeWeight t) * H t
        ≤ ENNReal.ofReal (timeWeight t) * (ENNReal.ofReal (κ ^ d * t ^ ((d : ℝ) / 2)) *
            volume (ball (0 : Vec d) 1) *
            ENNReal.ofReal ((L * t ^ (-(d : ℝ) / 2) / Real.sqrt t) ^ 2)) := by
          gcongr
          exact h.trans (by gcongr)
      _ = volume (ball (0 : Vec d) 1) * ENNReal.ofReal (κ ^ d * t ^ ((d : ℝ) / 2) *
            (timeWeight t * (L * (t ^ (-(d : ℝ) / 2) * 1) / Real.sqrt t) ^ 2)) := by
          rw [mul_one, ENNReal.ofReal_mul (q := timeWeight t *
              (L * t ^ (-(d : ℝ) / 2) / Real.sqrt t) ^ 2)
              (mul_nonneg (pow_nonneg hκ0 d) (Real.rpow_nonneg ht0.le _)),
            ENNReal.ofReal_mul (q := (L * t ^ (-(d : ℝ) / 2) / Real.sqrt t) ^ 2)
              (timeWeight_pos ht0).le]
          ring
      _ = volume (ball (0 : Vec d) 1) * ENNReal.ofReal (κ ^ d * L ^ 2 *
            (t ^ (-(d : ℝ) / 2 - 1 / 2) + t ^ (-(d : ℝ) / 2 + 1 / 4))) := by
          rw [timeWeight_mul_sq_eq ht0, ← hpow1, ← hpow2]
          congr 2
          ring
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
          gcongr
          exact ENNReal.ofReal_add_le
  -- the time integral of `ω H`
  have hfin : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (timeWeight t) * H t ≠ ∞ := by
    rw [← Ioc_union_Ioi_eq_Ioi hτ0.le]
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) (lintegral_union_le _ _ _)
    · refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioc hsmall)
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (volume_ball_ne_top' y _)
        ENNReal.ofReal_ne_top)]
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (volume_ball_ne_top' y _)
        ENNReal.ofReal_ne_top) ?_
      rw [lintegral_add_left (by fun_prop)]
      refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
      · exact ne_top_of_le_ne_top (lintegral_rpow_mul_exp_neg_div_ne_top (by linarith) hc0)
          (lintegral_mono_set Ioc_subset_Ioi_self)
      · exact ne_top_of_le_ne_top (lintegral_rpow_mul_exp_neg_div_ne_top (by linarith) hc0)
          (lintegral_mono_set Ioc_subset_Ioi_self)
    · refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioi hlarge)
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (volume_ball_ne_top' 0 _)
        ENNReal.ofReal_ne_top)]
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (volume_ball_ne_top' 0 _)
        ENNReal.ofReal_ne_top) ?_
      rw [lintegral_add_left (by fun_prop)]
      refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
      · exact (integrableOn_Ioi_rpow_of_lt (by linarith) hτ0).lintegral_lt_top.ne
      · exact (integrableOn_Ioi_rpow_of_lt (by linarith) hτ0).lintegral_lt_top.ne
  -- Cauchy–Schwarz in time and Tonelli
  have hmeas := aestronglyMeasurable_greenDxP_prod hP y (poleAnnulus y δ M) i
  have hsec : ∀ᵐ w ∂(volume.restrict (poleAnnulus y δ M)),
      AEMeasurable (fun t => ‖DxP t w y i‖ₑ) (volume.restrict (Ioi (0 : ℝ))) :=
    hmeas.prodMk_left.mono fun w hw => hw.enorm
  have hω : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      ENNReal.ofReal (timeWeight t) ≠ 0 ∧ ENNReal.ofReal (timeWeight t) ≠ ∞ :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht =>
      ⟨(ENNReal.ofReal_pos.2 (timeWeight_pos ht)).ne', ENNReal.ofReal_ne_top⟩)
  set W := ∫⁻ t in Ioi (0 : ℝ), (ENNReal.ofReal (timeWeight t))⁻¹ with hW
  have hWt : W ≠ ∞ := lintegral_inv_timeWeight_ne_top
  have hswap : AEMeasurable (Function.uncurry fun (w : Vec d) (t : ℝ) =>
      ENNReal.ofReal (timeWeight t) * ‖DxP t w y i‖ₑ ^ 2)
      ((volume.restrict (poleAnnulus y δ M)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (measurable_timeWeight.ennreal_ofReal.comp measurable_snd).aemeasurable.mul
      (hmeas.enorm.pow_const 2)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hWt hfin) ?_
  calc ∫⁻ w in poleAnnulus y δ M, (∫⁻ t in Ioi (0 : ℝ), ‖DxP t w y i‖ₑ) ^ 2
      ≤ ∫⁻ w in poleAnnulus y δ M, W * ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (timeWeight t) * ‖DxP t w y i‖ₑ ^ 2 :=
        lintegral_mono_ae (hsec.mono fun w hw => lintegral_sq_le_weight hw
          measurable_timeWeight.ennreal_ofReal.aemeasurable hω)
    _ = W * ∫⁻ w in poleAnnulus y δ M, ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (timeWeight t) * ‖DxP t w y i‖ₑ ^ 2 := lintegral_const_mul' _ _ hWt
    _ = W * ∫⁻ t in Ioi (0 : ℝ), ∫⁻ w in poleAnnulus y δ M,
          ENNReal.ofReal (timeWeight t) * ‖DxP t w y i‖ₑ ^ 2 := by
        rw [lintegral_lintegral_swap hswap]
    _ = W * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (timeWeight t) * H t := by
        congr 1
        refine lintegral_congr fun t => ?_
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top


/-- **`∇G(·, y) = ∫_0^∞ ∇ₓP(t, ·, y) dt` weakly on `ℝ^d \ {y}`** (`d ≥ 3`), given
`GreenGradientTimeSq DxP y`: the proof of `hasWeakGradient_ellipticGreenOf` with the weak gradient
of `P(t, ·, y)` at every time in place of `IsParabolicGreenRegular`. -/
theorem hasWeakGradient_ellipticGreenOf_of_grad (hd : 2 < d) {α K : ℝ}
    (hP : IsParabolicGreenFunction a P DxP DyP)
    (hR1 : ∀ t, 0 < t → ∀ y, HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y))
    (hNA : NashAronsonUpperBound P α K) (hK : 0 ≤ K) (hα : 0 < α) {y : Vec d}
    (hT : GreenGradientTimeSq DxP y) :
    HasWeakGradient {y}ᶜ (fun x => ellipticGreenOf P x y) (fun x => greenGradOf DxP x y) := by
  intro i
  refine ⟨locallyIntegrableOn_compl_of_poleAnnulus fun δ M hδ =>
      integrableOn_ellipticGreenOf_poleAnnulus hd hP hNA hK hα hδ,
    locallyIntegrableOn_compl_of_poleAnnulus fun δ M hδ =>
      integrableOn_greenGradOf_poleAnnulus hP hT hδ i, fun φ hφ => ?_⟩
  set T := tsupport φ with hTdef
  have hTc : IsCompact T := hφ.2.1
  obtain ⟨δ, M, hδ, hsub⟩ := exists_poleAnnulus_of_isCompact hTc
    (fun h => hφ.2.2 h (mem_singleton y))
  -- the test function and its derivative
  have hφc : Continuous φ := hφ.1.continuous
  have hφ'c : Continuous fun x => coordinateDerivative i φ x := by
    have h1 : Continuous (fderiv ℝ φ) := hφ.1.continuous_fderiv (by simp)
    exact h1.clm_apply continuous_const
  have hφ'0 : ∀ x, x ∉ T → coordinateDerivative i φ x = 0 := by
    intro x hx
    have h0 : fderiv ℝ φ x = 0 := by
      by_contra h
      exact hx (support_fderiv_subset ℝ h)
    show fderiv ℝ φ x (unitVector i) = 0
    rw [h0, zero_apply]
  have hφ0 : ∀ x, x ∉ T → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  obtain ⟨C₁, hC₁⟩ := hTc.exists_bound_of_continuousOn hφ'c.continuousOn
  obtain ⟨C₂, hC₂⟩ := hTc.exists_bound_of_continuousOn hφc.continuousOn
  have hb₁ : ∀ x ∈ T, |coordinateDerivative i φ x| ≤ max C₁ 0 := fun x hx =>
    le_max_of_le_left (by have := hC₁ x hx; rwa [Real.norm_eq_abs] at this)
  have hb₂ : ∀ x ∈ T, |φ x| ≤ max C₂ 0 := fun x hx =>
    le_max_of_le_left (by have := hC₂ x hx; rwa [Real.norm_eq_abs] at this)
  have hprod : (volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ))) =
      (volume : Measure (Vec d × ℝ)).restrict (univ ×ˢ Ioi 0) := by
    have h := prod_restrict_Ioi_eq (d := d) univ
    rwa [Measure.restrict_univ] at h
  have hpos : ∀ᵐ z ∂((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))),
      z.2 ∈ Ioi (0 : ℝ) := by
    rw [hprod]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioi)] with z hz
    exact hz.2
  -- integrability of `P(t, x, y) ∂_iφ(x)` in `(x, t)`
  have hF1 : Integrable (fun z : Vec d × ℝ => P z.2 z.1 y * coordinateDerivative i φ z.1)
      ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hg : Integrable (fun z : Vec d × ℝ =>
        T.indicator (fun _ => max C₁ 0) z.1 * nashEnvelope d α K δ z.2)
        ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
      Integrable.mul_prod ((integrable_indicator_iff hTc.measurableSet).2
        (integrableOn_const hTc.measure_lt_top.ne)) (integrableOn_nashEnvelope hd hα hδ)
    have hmeas : AEStronglyMeasurable
        (fun z : Vec d × ℝ => P z.2 z.1 y * coordinateDerivative i φ z.1)
        ((volume : Measure (Vec d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have h := aestronglyMeasurable_green_prod hP y univ
      rw [Measure.restrict_univ] at h
      exact h.mul (hφ'c.comp continuous_fst).aestronglyMeasurable
    refine hg.mono' hmeas ?_
    filter_upwards [hpos] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hzT : z.1 ∈ T
    · rw [indicator_of_mem hzT, mul_comm (max C₁ 0)]
      exact mul_le_mul (abs_green_le_nashEnvelope hNA hK hα.le hδ.le hz (hsub hzT).1)
        (hb₁ z.1 hzT) (abs_nonneg _) (nashEnvelope_nonneg hK hz)
    · rw [hφ'0 z.1 hzT, abs_zero, mul_zero, indicator_of_notMem hzT, zero_mul]
  have hφA : ∀ x, x ∉ poleAnnulus y δ M → φ x = 0 := fun x hx => hφ0 x fun h => hx (hsub h)
  have hφC : ∀ x, |φ x| ≤ max C₂ 0 := fun x => by
    by_cases hx : x ∈ T
    · exact hb₂ x hx
    · rw [hφ0 x hx, abs_zero]
      exact le_max_right _ _
  -- the weak gradient of every slice
  have hφU : IsSpatialTest univ φ := ⟨hφ.1, hφ.2.1, subset_univ _⟩
  have hslice : ∀ t ∈ Ioi (0 : ℝ), ∫ x, P t x y * coordinateDerivative i φ x =
      -(∫ x, DxP t x y i * φ x) := by
    intro t ht
    have h := ((hR1 t ht y) i).2.2 φ hφU
    simpa only [Measure.restrict_univ] using h
  rw [restrict_compl_singleton_vec (by omega) y]
  simp only [ellipticGreenOf_of_two_lt hd, greenGradOf]
  calc ∫ x, (∫ t in Ioi (0 : ℝ), P t x y) * coordinateDerivative i φ x
      = ∫ x, ∫ t in Ioi (0 : ℝ), P t x y * coordinateDerivative i φ x :=
        integral_congr_ae (ae_of_all _ fun x => (integral_mul_const _ _).symm)
    _ = ∫ t in Ioi (0 : ℝ), ∫ x, P t x y * coordinateDerivative i φ x :=
        integral_integral_swap (f := fun x t => P t x y * coordinateDerivative i φ x) hF1
    _ = ∫ t in Ioi (0 : ℝ), -(∫ x, DxP t x y i * φ x) :=
        setIntegral_congr_fun measurableSet_Ioi hslice
    _ = -(∫ t in Ioi (0 : ℝ), ∫ x, DxP t x y i * φ x) := integral_neg _
    _ = -(∫ x, (∫ t in Ioi (0 : ℝ), DxP t x y i) * φ x) :=
        congrArg Neg.neg
          (integral_greenGradOf_mul hP hT hδ i hφc.aestronglyMeasurable hφC hφA).symm


/-- **The Nash–Aronson bound (8.47) of the corollary at `α = (2Λ)⁻¹`**, in the form
`NashAronsonUpperBound` of Section 8.5, with `0 ≤ CA((2Λ)⁻¹)`. -/
theorem nashAronsonUpperBound_of_isNashAronsonBounded (hΛ : 1 < Λ)
    {CA : ℝ → ℝ} (hNA : IsNashAronsonBounded Λ P CA) :
    NashAronsonUpperBound P (2 * Λ)⁻¹ (CA (2 * Λ)⁻¹) ∧ 0 ≤ CA (2 * Λ)⁻¹ := by
  have hΛ0 : 0 < Λ := by linarith
  have hα : 0 < (2 * Λ)⁻¹ := by positivity
  have hαΛ : (2 * Λ)⁻¹ < Λ⁻¹ := inv_strictAnti₀ hΛ0 (by linarith)
  refine ⟨fun t x y ht => ?_, ?_⟩
  · have h := hNA _ hα hαΛ t ht x y
    unfold gaussianDecay at h
    rwa [← mul_assoc] at h
  · have h := hNA _ hα hαΛ 1 one_pos 0 0
    have hg : 0 < gaussianDecay (d := d) (2 * Λ)⁻¹ 1 (0 - 0) := by
      unfold gaussianDecay
      positivity
    by_contra hneg
    have : CA (2 * Λ)⁻¹ * gaussianDecay (2 * Λ)⁻¹ 1 (0 - 0) < 0 :=
      mul_neg_of_neg_of_pos (lt_of_not_ge hneg) hg
    linarith [abs_nonneg (P 1 0 0)]

/-- **The equation of `G(·, y)` away from the pole** (`d ≥ 3`), under the hypotheses of
`corollary_8_21_statement`: `GreenGradientTimeSq DxP y`; every weak gradient `DG(·, y)` of
`G(·, y) = ellipticGreenOf P (·) y` on `ℝ^d \ {y}` equals `∫_0^∞ ∇ₓP(t, ·, y) dt` almost everywhere
(uniqueness of weak gradients, `hasWeakGradient_ellipticGreenOf_of_grad`); and
`∇·(a DG(·, y)) = 0` weakly on `ℝ^d \ {y}` (`hasWeakDivergence_greenGradOf`, then the a.e.
equality). Filled gap (the print uses the equation of `G(·, y)` without comment). -/
theorem greenGradient_equation_of_nashAronson (hd : 2 < d) (hΛ : 1 < Λ) {CA : ℝ → ℝ}
    (hP : IsParabolicGreenFunction a P DxP DyP)
    (hR1 : ∀ t, 0 < t → ∀ y, HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y))
    (hNA : IsNashAronsonBounded Λ P CA) {y : Vec d} {DG : Vec d → Vec d}
    (hDG : HasWeakGradient {y}ᶜ (fun x => ellipticGreenOf P x y) DG) :
    GreenGradientTimeSq DxP y ∧ (∀ᵐ x, x ≠ y → DG x = greenGradOf DxP x y) ∧
      HasWeakDivergence {y}ᶜ (fun x => (a x).mulVec (DG x)) (fun _ => 0) := by
  obtain ⟨hNA', hK⟩ := nashAronsonUpperBound_of_isNashAronsonBounded hΛ hNA
  have hα : 0 < (2 * Λ)⁻¹ := by
    have : 0 < Λ := by linarith
    positivity
  have hT := greenGradientTimeSq_of_nashAronson hd hΛ.le hK hα hP hR1 hNA' y
  have hU : IsOpen ({y}ᶜ : Set (Vec d)) := isOpen_compl_singleton
  have heq : ∀ᵐ x, x ∈ ({y}ᶜ : Set (Vec d)) → DG x = greenGradOf DxP x y :=
    HasWeakGradient.ae_eq hU hDG (hasWeakGradient_ellipticGreenOf_of_grad hd hP hR1 hNA' hK hα hT)
  refine ⟨hT, heq.mono fun x hx hxy => hx hxy, ?_⟩
  have H := hasWeakDivergence_greenGradOf (a := a) hd hP hNA' hK hα hT
  have hF : ∀ᵐ x ∂(volume.restrict ({y}ᶜ : Set (Vec d))),
      (a x).mulVec (greenGradOf DxP x y) = (a x).mulVec (DG x) := by
    rw [ae_restrict_iff' hU.measurableSet]
    filter_upwards [heq] with x hx hxU
    rw [hx hxU]
  refine ⟨fun i => locallyIntegrableOn_congr_ae hU (H.1 i) ?_, H.2.1, fun ψ hψ => ?_⟩
  · filter_upwards [hF] with x hx
    rw [hx]
  · rw [← H.2.2 ψ hψ]
    refine integral_congr_ae ?_
    filter_upwards [hF] with x hx
    rw [hx]

end Grad

end QSH
