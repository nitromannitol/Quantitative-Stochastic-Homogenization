import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma822
import QuantitativeStochasticHomogenization.Ch08.Sec05.GreenSliceLargeRadius
import QuantitativeStochasticHomogenization.Ch04.Sec03.HeatIdentityDeterministic
import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition112
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientEstimates
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianCorrectorBounds
import QuantitativeStochasticHomogenization.AppB.TheoremB9

/-!
# Lemma 8.22: the gradient bound (8.65) at the time `t - s`, and the lemma

The proof of Lemma 8.22 (AKM 20734-20800) applies the Poincaré inequality on `B_{r√s}(y)` at the
single time `τ = t - s` and then the third inequality of (8.65),
`‖∇P(τ, ·, x)‖_{L̲¹(B_R(y))} ≤ C τ^{-1/2} ⨍_{B_R(y)} τ^{-d/2} exp(-α|w - x|²/(4τ)) dw`,
for `R = r√s ≥ √s ≥ X(y)`. It is proved here with the case split of erratum 8.5-e:

* `2R ≤ √τ`: (8.52) (`GreenGradientDecayAbove`) on the balls `B_{2R}(z)`, `z ∈ B_R(y)`, since
  `X(z) ≤ X(y) + R ≤ 2R`.
* `√τ < 2R`: the slice bound on the balls `B_{√τ/4}(z)`, at every centre, without the scale.
  ROUTE DEVIATION (erratum E-8.65-cite, approved citation erratum): the print justifies the slice
  bound in (8.65) by Lemma E.4 integrated in time and (E.8), which give only cylinder norms; the
  slice is obtained from Lemma 8.2 with (E.8) and the exact-time step M4 (erratum E-8.65-cite).
  Lemma 8.2 is used at the centre `(τ + δ, z)` (`lemma_8_2_at`), (E.8) at time `τ + δ` and radius
  `√τ/2 ≤ √(τ + δ)/2`, and M4 through `green_slice_le_of_ae_of_weakGradient`, the lemma shared with
  the fill 8.5-c (i) of Theorem 8.15.

In both cases the balls of radius `ρ ≤ 2R` centred in `B_R(y)` are averaged over `B_R(y)`
(`volume_ball_mul_lintegral_le`): `|B_ρ| ∫_{B_R(y)} f ≤ 4^d ∫_{B_R(y)} ∫_{B_ρ(z)} f`, which is the
covering of `B_R(y)` by balls of radius `ρ` in integrated form.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Geometry of balls -/

private theorem euclideanNorm_zero_822 : euclideanNorm (0 : Vec d) = 0 := by
  unfold euclideanNorm euclideanSq dot
  simp

private theorem euclideanSq_nonneg_822 (v : Vec d) : 0 ≤ euclideanSq v := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- Inside `B_R(y) ∩ B_ρ(w)`, for `w ∈ B_R(y)` and `ρ ≤ 2R`, lies a ball of radius `ρ/4`. -/
theorem exists_ball_quarter_subset_inter {y w : Vec d} {R ρ : ℝ} (hw : w ∈ ball y R)
    (hρ : 0 < ρ) (hρR : ρ ≤ 2 * R) : ∃ c, ball c (ρ / 4) ⊆ ball y R ∩ ball w ρ := by
  have hw' : euclideanNorm (w - y) < R := hw
  set D := euclideanNorm (y - w) with hD
  have hDw : euclideanNorm (w - y) = D := by rw [hD, euclideanNorm_sub_comm]
  by_cases hDρ : D ≤ 3 * ρ / 4
  · refine ⟨y, subset_inter (ball_subset_ball_of_add_le ?_) (ball_subset_ball_of_add_le ?_)⟩
    · rw [sub_self, euclideanNorm_zero_822]
      linarith
    · linarith
  · push Not at hDρ
    have hD0 : 0 < D := by linarith
    set l := 3 * ρ / (4 * D) with hl
    have hl0 : 0 ≤ l := by positivity
    have hlD : l * D = 3 * ρ / 4 := by rw [hl]; field_simp
    have hl1 : l ≤ 1 := by
      rw [hl, div_le_one (by positivity)]
      linarith
    refine ⟨w + l • (y - w),
      subset_inter (ball_subset_ball_of_add_le ?_) (ball_subset_ball_of_add_le ?_)⟩
    · have e : w + l • (y - w) - y = (1 - l) • (w - y) := by module
      rw [e, euclideanNorm_smul_eq_abs_mul, abs_of_nonneg (by linarith), hDw]
      have h2 : (1 - l) * D = D - l * D := by ring
      linarith
    · have e : w + l • (y - w) - w = l • (y - w) := by abel
      rw [e, euclideanNorm_smul_eq_abs_mul, abs_of_nonneg hl0, ← hD]
      linarith

/-- `|B_ρ| ≤ 4^d |B_R(y) ∩ B_ρ(w)|` for `w ∈ B_R(y)` and `ρ ≤ 2R`. -/
theorem volume_ball_le_pow_mul_inter {y w : Vec d} {R ρ : ℝ} (hw : w ∈ ball y R) (hρ : 0 < ρ)
    (hρR : ρ ≤ 2 * R) :
    volume (ball (0 : Vec d) ρ) ≤ 4 ^ d * volume (ball y R ∩ ball w ρ) := by
  obtain ⟨c, hc⟩ := exists_ball_quarter_subset_inter hw hρ hρR
  have hρ4 : 0 < ρ / 4 := by positivity
  have e : volume (ball (0 : Vec d) ρ) = 4 ^ d * volume (ball c (ρ / 4)) := by
    rw [volume_ball_eq_ofReal_pow_mul _ hρ, volume_ball_eq_ofReal_pow_mul _ hρ4, ← mul_assoc]
    congr 1
    rw [show (4 : ℝ≥0∞) ^ d = ENNReal.ofReal ((4 : ℝ) ^ d) by
        rw [ENNReal.ofReal_pow (by norm_num)]; norm_num,
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    congr 2
    ring
  rw [e]
  gcongr

/-! ## Averaging over the balls centred in `B_R(y)` -/

/-- **Averaging of small balls**, measurable form. -/
theorem volume_ball_mul_lintegral_le_of_measurable {f : Vec d → ℝ≥0∞} (hf : Measurable f)
    (y : Vec d) {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ 2 * R) :
    volume (ball (0 : Vec d) ρ) * ∫⁻ w in ball y R, f w ≤
      4 ^ d * ∫⁻ z in ball y R, ∫⁻ w in ball z ρ, f w := by
  set S : Set (Vec d × Vec d) := {p | euclideanNorm (p.2 - p.1) < ρ} with hS
  have hSm : MeasurableSet S :=
    measurableSet_lt (continuous_euclideanNorm_vec.comp
      (continuous_snd.sub continuous_fst)).measurable measurable_const
  have hinner : ∀ z, ∫⁻ w in ball z ρ, f w = ∫⁻ w, S.indicator (fun p => f p.2) (z, w) := by
    intro z
    rw [← lintegral_indicator (measurableSet_ball z ρ)]
    rfl
  have hswap : ∫⁻ z in ball y R, ∫⁻ w, S.indicator (fun p => f p.2) (z, w) =
      ∫⁻ w, ∫⁻ z in ball y R, S.indicator (fun p => f p.2) (z, w) :=
    lintegral_lintegral_swap ((hf.comp measurable_snd).indicator hSm).aemeasurable
  have hcol : ∀ w, ∫⁻ z in ball y R, S.indicator (fun p => f p.2) (z, w) =
      f w * volume (ball y R ∩ ball w ρ) := by
    intro w
    have e : (fun z => S.indicator (fun p => f p.2) (z, w)) =
        (ball w ρ).indicator (fun _ => f w) := by
      funext z
      by_cases hz : z ∈ ball w ρ
      · have hzS : (z, w) ∈ S := by
          show euclideanNorm (w - z) < ρ
          rw [euclideanNorm_sub_comm]
          exact hz
        rw [indicator_of_mem hzS, indicator_of_mem hz]
      · have hzS : (z, w) ∉ S := by
          intro h
          apply hz
          show euclideanNorm (z - w) < ρ
          rw [euclideanNorm_sub_comm]
          exact h
        rw [indicator_of_notMem hzS, indicator_of_notMem hz]
    rw [e, lintegral_indicator_const (measurableSet_ball w ρ),
      Measure.restrict_apply (measurableSet_ball w ρ), inter_comm]
  have hVt : volume (ball (0 : Vec d) ρ) ≠ ⊤ := ((isBounded_ball _ _).measure_lt_top).ne
  have h4t : (4 : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  rw [lintegral_congr hinner, hswap, lintegral_congr hcol,
    ← lintegral_const_mul' _ _ hVt, ← lintegral_const_mul' _ _ h4t]
  refine le_trans (lintegral_mono_ae ((ae_restrict_iff' (measurableSet_ball y R)).2
    (ae_of_all _ fun w hw => ?_))) (setLIntegral_le_lintegral _ _)
  rw [mul_comm (f w), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (volume_ball_le_pow_mul_inter hw hρ hρR) zero_le

/-- **Averaging of small balls**: `|B_ρ| ∫_{B_R(y)} f ≤ 4^d ∫_{B_R(y)} ∫_{B_ρ(z)} f` for
`0 < ρ ≤ 2R`. -/
theorem volume_ball_mul_lintegral_le {f : Vec d → ℝ≥0∞} (hf : AEMeasurable f volume)
    (y : Vec d) {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ 2 * R) :
    volume (ball (0 : Vec d) ρ) * ∫⁻ w in ball y R, f w ≤
      4 ^ d * ∫⁻ z in ball y R, ∫⁻ w in ball z ρ, f w := by
  have h := volume_ball_mul_lintegral_le_of_measurable hf.measurable_mk y hρ hρR
  have e : ∀ U : Set (Vec d), ∫⁻ w in U, f w = ∫⁻ w in U, hf.mk f w := fun U =>
    lintegral_congr_ae (ae_restrict_of_ae hf.ae_eq_mk)
  rw [e, lintegral_congr fun z => e (ball z ρ)]
  exact h

/-! ## The `L¹` average of a gradient from bounds on small balls -/

/-- The `L¹` mean of `|g|` is at most its `L²` mean, and `|g| ∈ L²`. -/
theorem setAverage_euclideanNorm_le_vectorRms {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hU : volume U ≠ ⊤) {g : Vec d → Vec d}
    (hg : ∀ i, MemLp (fun w => g w i) 2 (volume.restrict U)) :
    MemLp (fun w => euclideanNorm (g w)) 2 (volume.restrict U) ∧
      ⨍ w in U, euclideanNorm (g w) ≤ vectorRms volume U g := by
  have hgm : AEMeasurable g (volume.restrict U) :=
    AEMeasurable.of_eval fun i => (hg i).aestronglyMeasurable.aemeasurable
  have hmem : MemLp (fun w => euclideanNorm (g w)) 2 (volume.restrict U) := by
    have hsum : MemLp (fun w => ∑ i, |g w i|) 2 (volume.restrict U) :=
      memLp_finsetSum _ fun i _ => (hg i).abs
    refine hsum.mono
      (continuous_euclideanNorm_vec.measurable.comp_aemeasurable hgm).aestronglyMeasurable
      (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ euclideanNorm (g w) from Real.sqrt_nonneg _),
      abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    exact euclideanNorm_le_sum_abs _
  refine ⟨hmem, ?_⟩
  have h := abs_setAverage_le_scalarRms hU0 hU hmem
  have e : scalarRms volume U (fun w => euclideanNorm (g w)) = vectorRms volume U g := by
    unfold scalarRms vectorRms euclideanNorm
    congr 2
    funext w
    rw [Real.sq_sqrt (euclideanSq_nonneg_822 _)]
  exact (le_abs_self _).trans (h.trans e.le)

/-- **The `L¹` average over `B_R(y)` from `L²` bounds on the balls `B_ρ(z)`, `z ∈ B_R(y)`**: if
`‖g‖_{L̲²(B_ρ(z))} ≤ K H(z)` for every `z ∈ B_R(y)`, `0 < ρ ≤ 2R`, then
`⨍_{B_R(y)} |g| ≤ 4^d K ⨍_{B_R(y)} H`. -/
theorem setAverage_euclideanNorm_le_of_ball_bound {g : Vec d → Vec d}
    (hloc : ∀ i, LocallyIntegrableOn (fun w => g w i) univ volume) {H : Vec d → ℝ}
    (hHc : Continuous H) (hH0 : ∀ z, 0 ≤ H z) {K : ℝ} (hK : 0 ≤ K) (y : Vec d) {R ρ : ℝ}
    (hρ : 0 < ρ) (hρR : ρ ≤ 2 * R)
    (hb : ∀ z ∈ ball y R, (∀ i, MemLp (fun w => g w i) 2 (volume.restrict (ball z ρ))) ∧
      vectorRms volume (ball z ρ) g ≤ K * H z) :
    (∀ i, IntegrableOn (fun w => g w i) (ball y R)) ∧
      IntegrableOn (fun w => euclideanNorm (g w)) (ball y R) ∧
      ⨍ w in ball y R, euclideanNorm (g w) ≤ 4 ^ d * K * ⨍ w in ball y R, H w := by
  have hcpt : IsCompact (closure (ball y R)) := (isBounded_ball y R).isCompact_closure
  have hint : ∀ i, IntegrableOn (fun w => g w i) (ball y R) := fun i =>
    ((hloc i).integrableOn_compact_subset (subset_univ _) hcpt).mono_set subset_closure
  have hgm : AEMeasurable g volume := AEMeasurable.of_eval fun i =>
    (locallyIntegrableOn_univ.1 (hloc i)).aestronglyMeasurable.aemeasurable
  have hnm : AEMeasurable (fun w => euclideanNorm (g w)) volume :=
    continuous_euclideanNorm_vec.measurable.comp_aemeasurable hgm
  have hnorm : IntegrableOn (fun w => euclideanNorm (g w)) (ball y R) := by
    refine (integrable_finsetSum Finset.univ (f := fun i w => |g w i|)
      fun i _ => (hint i).abs).mono'
      hnm.aestronglyMeasurable.restrict (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ euclideanNorm (g w) from Real.sqrt_nonneg _)]
    exact euclideanNorm_le_sum_abs _
  refine ⟨hint, hnorm, ?_⟩
  have hHint : IntegrableOn H (ball y R) :=
    (hHc.continuousOn.integrableOn_compact hcpt).mono_set subset_closure
  -- the volumes
  have hVt : ∀ z : Vec d, ∀ r : ℝ, volume (ball z r) ≠ ⊤ := fun z r =>
    ((isBounded_ball z r).measure_lt_top).ne
  have hV0 : ∀ z : Vec d, ∀ r : ℝ, 0 < r → volume (ball z r) ≠ 0 := fun z r hr =>
    (volume_ball_pos_of_pos z hr).ne'
  set Vρ := volume.real (ball (0 : Vec d) ρ) with hVρ
  have hVρpos : 0 < Vρ := ENNReal.toReal_pos (hV0 0 ρ hρ) (hVt 0 ρ)
  have hVz : ∀ z : Vec d, volume.real (ball z ρ) = Vρ := fun z => by
    rw [hVρ, measureReal_def, measureReal_def, volume_ball_eq_ofReal_pow_mul z hρ,
      volume_ball_eq_ofReal_pow_mul 0 hρ]
  -- the bound on one small ball, as a lower integral
  have hsmall : ∀ z ∈ ball y R,
      ∫⁻ w in ball z ρ, ENNReal.ofReal (euclideanNorm (g w)) ≤
        ENNReal.ofReal (Vρ * (K * H z)) := by
    intro z hz
    obtain ⟨hmem, hrms⟩ := hb z hz
    obtain ⟨hn2, hav⟩ := setAverage_euclideanNorm_le_vectorRms (hV0 z ρ hρ) (hVt z ρ) hmem
    have : IsFiniteMeasure (volume.restrict (ball z ρ)) :=
      isFiniteMeasure_restrict.2 (hVt z ρ)
    have hn1 : Integrable (fun w => euclideanNorm (g w)) (volume.restrict (ball z ρ)) :=
      hn2.integrable (by norm_num)
    rw [← ofReal_integral_eq_lintegral_ofReal hn1 (ae_of_all _ fun w => Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ∫ w in ball z ρ, euclideanNorm (g w) = Vρ * ⨍ w in ball z ρ, euclideanNorm (g w) := by
      rw [setAverage_eq, smul_eq_mul, hVz, ← mul_assoc, mul_inv_cancel₀ hVρpos.ne', one_mul]
    rw [e]
    exact mul_le_mul_of_nonneg_left (hav.trans hrms) hVρpos.le
  -- averaging
  have havg := volume_ball_mul_lintegral_le (f := fun w => ENNReal.ofReal (euclideanNorm (g w)))
    (ENNReal.measurable_ofReal.comp_aemeasurable hnm) y hρ hρR
  have hrhs : ∫⁻ z in ball y R, ∫⁻ w in ball z ρ, ENNReal.ofReal (euclideanNorm (g w)) ≤
      ENNReal.ofReal (∫ z in ball y R, Vρ * (K * H z)) := by
    have hint2 : IntegrableOn (fun z => Vρ * (K * H z)) (ball y R) :=
      (hHint.const_mul K).const_mul Vρ
    refine (lintegral_mono_ae ((ae_restrict_iff' (measurableSet_ball y R)).2
      (ae_of_all _ hsmall))).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hint2
      (ae_of_all _ fun z => mul_nonneg hVρpos.le (mul_nonneg hK (hH0 z)))]
  have hJ0 : 0 ≤ ∫ w in ball y R, H w :=
    setIntegral_nonneg (measurableSet_ball y R) fun w _ => hH0 w
  have hkey : Vρ * ∫ w in ball y R, euclideanNorm (g w) ≤
      Vρ * (4 ^ d * K * ∫ w in ball y R, H w) := by
    have h1 : ENNReal.ofReal (Vρ * ∫ w in ball y R, euclideanNorm (g w)) ≤
        ENNReal.ofReal ((4 : ℝ) ^ d * (Vρ * (K * ∫ w in ball y R, H w))) := by
      rw [ENNReal.ofReal_mul hVρpos.le,
        ENNReal.ofReal_mul (show (0 : ℝ) ≤ 4 ^ d by positivity),
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
        ← integral_const_mul, ← integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal hnorm (ae_of_all _ fun w => Real.sqrt_nonneg _)]
      have hVe : ENNReal.ofReal Vρ = volume (ball (0 : Vec d) ρ) := by
        rw [hVρ, measureReal_def, ENNReal.ofReal_toReal (hVt 0 ρ)]
      rw [hVe]
      refine havg.trans ?_
      gcongr
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
    linarith
  have hI : ∫ w in ball y R, euclideanNorm (g w) ≤ 4 ^ d * K * ∫ w in ball y R, H w :=
    le_of_mul_le_mul_left hkey hVρpos
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hVR : 0 ≤ (volume.real (ball y R))⁻¹ := inv_nonneg.2 measureReal_nonneg
  calc _ ≤ (volume.real (ball y R))⁻¹ * (4 ^ d * K * ∫ w in ball y R, H w) :=
        mul_le_mul_of_nonneg_left hI hVR
    _ = _ := by ring

/-! ## The slice at radius `√τ/4`, at every centre (erratum E-8.65-cite) -/

/-- **The slice of `∇ₓP(τ, ·, x)` on `B_{√τ/4}(z)`, at every centre `z`, without the scale**:
`‖∇ₓP(τ, ·, x)‖_{L̲²(B_{√τ/4}(z))} ≤ C τ^{-1/2} τ^{-d/2} exp(-α|z - x|²/(4τ))`.

ROUTE DEVIATION (erratum E-8.65-cite, approved): the print justifies the slice bound in (8.65) by
Lemma E.4 integrated in time and (E.8), which give only cylinder norms; the slice is obtained from
Lemma 8.2 with (E.8) and the exact-time step M4 (erratum E-8.65-cite).
Here: Lemma 8.2 at the centre `(τ + δ, z)`, radius `ρ = √τ/4` (`lemma_8_2_at`), for almost every
time of `(τ, τ + δ)`, `δ = θτ ≤ ρ²`; (E.8) at time `τ + δ`, radius `2ρ ≤ √(τ + δ)/2` and exponent
`α' = (α + Λ⁻¹)/2`, with `α(τ + δ) ≤ α'τ`; the time `τ` itself by
`green_slice_le_of_ae_of_weakGradient` (M4 with the weak gradient of the continuous `P(τ, ·, x)`),
the lemma shared with the fill 8.5-c (i). -/
theorem exists_green_slice_quarter_le (d : ℕ) (Λ : ℝ) {α : ℝ} (hα : 0 < α) (hαΛ : α < Λ⁻¹)
    (CE : ℝ → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DP DyP : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a P DP DyP →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d,
        HasWeakGradient univ (fun w => P t w x) (fun w => DP t w x)) →
      (∀ α' : ℝ, 0 < α' → α' < Λ⁻¹ → GreenGradientEnergyBound DP DyP α' (CE α')) →
      ∀ τ : ℝ, 0 < τ → ∀ x z : Vec d,
        (∀ i, MemLp (fun w => DP τ w x i) 2 (volume.restrict (ball z (Real.sqrt τ / 4)))) ∧
        vectorRms volume (ball z (Real.sqrt τ / 4)) (fun w => DP τ w x) ≤
          C * (τ ^ (-(1 : ℝ) / 2) * gaussianDecay α τ (z - x)) := by
  obtain ⟨C₂, hC₂, h82⟩ := lemma_8_2_at d Λ
  set α' : ℝ := (α + Λ⁻¹) / 2 with hα'
  have hα'0 : 0 < α' := by rw [hα']; linarith
  have hα'Λ : α' < Λ⁻¹ := by rw [hα']; linarith
  have hαα' : α < α' := by rw [hα']; linarith
  set K : ℝ := max (CE α') 0 with hKdef
  have hK : 0 ≤ K := le_max_right _ _
  refine ⟨2 * C₂ * K, mul_nonneg (mul_nonneg two_pos.le hC₂.le) hK,
    fun a P DP DyP hP hW hE τ hτ x z => ?_⟩
  set θ : ℝ := min (1 / 16) ((α' - α) / α) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos (by linarith) hα)
  have hθ16 : θ ≤ 1 / 16 := min_le_left _ _
  have hθα : α * θ ≤ α' - α := by
    have : θ ≤ (α' - α) / α := min_le_right _ _
    rwa [le_div_iff₀ hα, mul_comm] at this
  set δ : ℝ := θ * τ with hδ
  have hδ0 : 0 < δ := mul_pos hθ0 hτ
  set t₀ : ℝ := τ + δ with ht₀
  have ht₀0 : 0 < t₀ := by linarith
  have hsτ : 0 < Real.sqrt τ := Real.sqrt_pos.2 hτ
  set ρ : ℝ := Real.sqrt τ / 4 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have h2ρ0 : 0 < 2 * ρ := mul_pos two_pos hρ0
  have hρsq : ρ ^ 2 = τ / 16 := by rw [hρ, div_pow, Real.sq_sqrt hτ.le]; norm_num
  have h2ρsq : (2 * ρ) ^ 2 = τ / 4 := by rw [mul_pow, hρsq]; ring
  have hδρ : δ ≤ ρ ^ 2 := by
    rw [hρsq, hδ]
    nlinarith
  -- `P(·, ·, x)` as a solution on `B_{2ρ}(z) × (t₀ - 4ρ², t₀]`
  have hT₀ : 0 < t₀ - (2 * ρ) ^ 2 := by rw [h2ρsq]; linarith
  have hT : t₀ - (2 * ρ) ^ 2 < t₀ := by rw [h2ρsq]; linarith
  obtain ⟨u, hu1, hu⟩ := exists_green_cylinder hP x z (2 * ρ) hT₀ hT
    (J := Ioc (t₀ - (2 * ρ) ^ 2) t₀) Ioc_subset_Icc_self
  have h8 := h82 a z t₀ ρ hρ0 u hu
  have hcyl : vectorRms volume (backwardCylinder z t₀ (2 * ρ)) u.grad =
      vectorRms volume (backwardCylinder z t₀ (2 * ρ)) (fun q => DP q.2 q.1 x) :=
    vectorRms_congr_on (measurableSet_backwardCylinder z t₀ (2 * ρ)) fun q hq =>
      (hu1 q ⟨hq.1, Ioo_subset_Ioc_self hq.2⟩).2
  -- (E.8) at time `t₀` and radius `2ρ`
  have h2ρ : 2 * ρ ≤ Real.sqrt t₀ / 2 := by
    have : Real.sqrt τ ≤ Real.sqrt t₀ := Real.sqrt_le_sqrt (by linarith)
    rw [hρ]
    linarith
  have hE8 := hE α' hα'0 hα'Λ t₀ z x ht₀0 (2 * ρ) h2ρ0 h2ρ
  have hB0 : 0 ≤ vectorRms volume (backwardCylinder x t₀ (2 * ρ)) (fun q => DyP q.2 z q.1) :=
    Real.sqrt_nonneg _
  -- the Gaussian at `(t₀, α')` against the Gaussian at `(τ, α)`
  have hG : CE α' * t₀ ^ (-(d : ℝ) / 2) * Real.exp (-(α' * euclideanSq (z - x)) / (4 * t₀)) ≤
      K * gaussianDecay α τ (z - x) := by
    unfold gaussianDecay
    have hS := euclideanSq_nonneg_822 (z - x)
    have hd0 : -(d : ℝ) / 2 ≤ 0 := by
      have := (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
      linarith
    have hp : t₀ ^ (-(d : ℝ) / 2) ≤ τ ^ (-(d : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hτ (by linarith) hd0
    have hat : α * t₀ ≤ α' * τ := by
      rw [ht₀, hδ]
      nlinarith [mul_le_mul_of_nonneg_right hθα hτ.le]
    have he : Real.exp (-(α' * euclideanSq (z - x)) / (4 * t₀)) ≤
        Real.exp (-(α * euclideanSq (z - x)) / (4 * τ)) := by
      apply Real.exp_le_exp.2
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hat hS]
    have hpow0 : 0 ≤ t₀ ^ (-(d : ℝ) / 2) := Real.rpow_nonneg ht₀0.le _
    calc CE α' * t₀ ^ (-(d : ℝ) / 2) * Real.exp (-(α' * euclideanSq (z - x)) / (4 * t₀))
        ≤ K * t₀ ^ (-(d : ℝ) / 2) * Real.exp (-(α' * euclideanSq (z - x)) / (4 * t₀)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow0)
            (Real.exp_pos _).le
      _ ≤ K * (τ ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (z - x)) / (4 * τ))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hp he (Real.exp_pos _).le (Real.rpow_nonneg hτ.le _)) hK
  have hgd0 : 0 ≤ gaussianDecay α τ (z - x) := (gaussianDecay_pos hτ _).le
  have hcylb : vectorRms volume (backwardCylinder z t₀ (2 * ρ)) (fun q => DP q.2 q.1 x) ≤
      K * gaussianDecay α τ (z - x) / (2 * ρ) := by
    rw [le_div_iff₀ h2ρ0, mul_comm _ (2 * ρ)]
    exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB0) h2ρ0.le)
      (hE8.trans hG)
  -- the bound for almost every time of `(τ, τ + δ)`
  set m : ℝ := C₂ * (K * gaussianDecay α τ (z - x) / (2 * ρ)) with hm
  have hm0 : 0 ≤ m := mul_nonneg hC₂.le (div_nonneg (mul_nonneg hK hgd0) h2ρ0.le)
  have hae : ∀ᵐ τ' ∂(volume.restrict (Ioo τ (τ + δ))),
      vectorRms volume (ball z ρ) (fun w => DP τ' w x) ≤ m := by
    have hsub : Ioo τ (τ + δ) ⊆ Ioc (t₀ - ρ ^ 2) t₀ := fun τ' h' =>
      ⟨by linarith [h'.1], by linarith [h'.2]⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h8,
      ae_restrict_mem measurableSet_Ioo] with τ' h1 h2
    have e : vectorRms volume (ball z ρ) (fun w => u.grad (w, τ')) =
        vectorRms volume (ball z ρ) (fun w => DP τ' w x) :=
      vectorRms_congr_on (measurableSet_ball z ρ) fun w hw =>
        (hu1 (w, τ') ⟨ball_subset_ball_t815 (by linarith) hw,
          ⟨by rw [h2ρsq]; linarith [h2.1], by linarith [h2.2]⟩⟩).2
    rw [← e]
    refine h1.trans ?_
    rw [hcyl, hm]
    exact mul_le_mul_of_nonneg_left hcylb hC₂.le
  -- the exact time `τ` (M4)
  have hU0 : volume (ball z ρ) ≠ 0 := (volume_ball_pos_of_pos z hρ0).ne'
  obtain ⟨hmem, hle⟩ := green_slice_le_of_ae_of_weakGradient hP x (fun τ' hτ' => hW τ' hτ' x) z
    (isOpen_ball z ρ) subset_rfl hU0 hτ hδ0 hm0 hae
  refine ⟨hmem, hle.trans (le_of_eq ?_)⟩
  have hr : τ ^ (-(1 : ℝ) / 2) = (Real.sqrt τ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hτ.le]
    norm_num
  rw [hm, hr, hρ]
  field_simp
  ring

/-! ## The gradient bound (8.65) at the time `τ` -/

/-- **The third inequality of (8.65) in `L¹`**, with the case split of erratum 8.5-e: for
`0 < ρ₀ ≤ R` and `X(y) ≤ ρ₀`,
`⨍_{B_R(y)} |∇ₓP(τ, w, x)| dw ≤ C65 τ^{-1/2} ⨍_{B_R(y)} τ^{-d/2} exp(-α|w - x|²/(4τ)) dw`.
Case `2R ≤ √τ`: (8.52) on `B_{2R}(z)`, `z ∈ B_R(y)`. Case `√τ < 2R`:
`exists_green_slice_quarter_le` (erratum E-8.65-cite) on `B_{√τ/4}(z)`. Both through the
averaging `setAverage_euclideanNorm_le_of_ball_bound`. -/
theorem exists_gradientBound_865 (d : ℕ) (Λ : ℝ) {α : ℝ} (hα : 0 < α) (hαΛ : α < Λ⁻¹)
    (CG CE : ℝ → ℝ) :
    ∃ C65 : ℝ, 0 ≤ C65 ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DP DyP : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a P DP DyP →
      (∀ t : ℝ, 0 < t → ∀ x : Vec d,
        HasWeakGradient univ (fun w => P t w x) (fun w => DP t w x)) →
      (∀ α' : ℝ, 0 < α' → α' < Λ⁻¹ → GreenGradientEnergyBound DP DyP α' (CE α')) →
      ∀ X : Vec d → ℝ, (∀ z w : Vec d, X z ≤ X w + euclideanNorm (z - w)) →
      GreenGradientDecayAbove Λ DP X CG →
      ∀ (x y : Vec d) (τ ρ₀ R : ℝ), 0 < τ → 0 < ρ₀ → X y ≤ ρ₀ → ρ₀ ≤ R →
        (∀ i : Fin d, IntegrableOn (fun w => DP τ w x i) (ball y R)) ∧
        IntegrableOn (fun w => euclideanNorm (DP τ w x)) (ball y R) ∧
        ⨍ w in ball y R, euclideanNorm (DP τ w x) ≤
          C65 * τ ^ (-(1 : ℝ) / 2) * ⨍ w in ball y R, gaussianDecay α τ (w - x) := by
  obtain ⟨CB, hCB, hB⟩ := exists_green_slice_quarter_le d Λ hα hαΛ CE
  set M : ℝ := max (CG α) CB with hM
  have hM0 : 0 ≤ M := le_trans hCB (le_max_right _ _)
  refine ⟨4 ^ d * M, mul_nonneg (by positivity) hM0,
    fun a P DP DyP hP hW hE X hX hG x y τ ρ₀ R hτ hρ₀ hXy hρ₀R => ?_⟩
  have hp0 : 0 ≤ τ ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hτ.le _
  have hloc : ∀ i, LocallyIntegrableOn (fun w => DP τ w x i) univ volume := fun i =>
    (hW τ hτ x i).2.1
  have hHc : Continuous fun w : Vec d => gaussianDecay α τ (w - x) := by
    unfold gaussianDecay euclideanSq dot
    fun_prop
  have hH0 : ∀ w : Vec d, 0 ≤ gaussianDecay α τ (w - x) := fun w => (gaussianDecay_pos hτ _).le
  have key : ∃ ρ, 0 < ρ ∧ ρ ≤ 2 * R ∧ ∀ z ∈ ball y R,
      (∀ i, MemLp (fun w => DP τ w x i) 2 (volume.restrict (ball z ρ))) ∧
      vectorRms volume (ball z ρ) (fun w => DP τ w x) ≤
        M * τ ^ (-(1 : ℝ) / 2) * gaussianDecay α τ (z - x) := by
    by_cases hc : 2 * R ≤ Real.sqrt τ
    · refine ⟨2 * R, by linarith, le_rfl, fun z hz => ?_⟩
      have hXz : X z ≤ 2 * R := by
        have h1 := hX z y
        have h2 : euclideanNorm (z - y) < R := hz
        linarith
      have hGz := hG α hα hαΛ τ hτ x z (2 * R) hXz hc
      have hmem := hGz.1
      have hrms := hGz.2
      refine ⟨fun i => hmem.mono
        ((continuous_apply i).comp_aestronglyMeasurable hmem.aestronglyMeasurable)
        (ae_of_all _ fun w => norm_le_pi_norm _ i), hrms.trans ?_⟩
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hp0 (hH0 z))
    · push Not at hc
      refine ⟨Real.sqrt τ / 4, by positivity, by linarith, fun z _ => ?_⟩
      obtain ⟨hmem, hrms⟩ := hB a P DP DyP hP hW hE τ hτ x z
      refine ⟨hmem, hrms.trans ?_⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hp0 (hH0 z))
  obtain ⟨ρ, hρ, hρR, hb⟩ := key
  obtain ⟨h1, h2, h3⟩ := setAverage_euclideanNorm_le_of_ball_bound hloc hHc hH0
    (mul_nonneg hM0 hp0) y hρ hρR hb
  refine ⟨h1, h2, h3.trans (le_of_eq ?_)⟩
  ring

/-! ## Lemma 8.22 -/

/-- **Lemma 8.22**, (8.78): for `X(y)² ≤ s` and `t ≥ 3s`,
`|∫ P̄(s, z - y) P(t - s, x, z) dz - P(t, x, y)| ≤ C (s/t)^{1/2} t^{-d/2} exp(-α|x - y|²/(4t))`.
The printed proof (AKM 20734-20800) from (8.65) is
`abs_greenInitialValueApprox_sub_green_le_of_gradientBound`; (8.65) at the time `t - s` on the
balls `B_{r√s}(y)`, `r ≥ 1`, is `exists_gradientBound_865` (erratum 8.5-e for the case split,
erratum E-8.65-cite for the slice). -/
theorem lemma_8_22 : lemma_8_22_statement := by
  intro d Λ hd α hα hαΛ CA CG CE
  obtain ⟨C65, hC65, h65⟩ := exists_gradientBound_865 d Λ hα hαΛ CG CE
  obtain ⟨C, hC, hmain⟩ := abs_greenInitialValueApprox_sub_green_le_of_gradientBound (d := d)
    (Λ := Λ) (by omega) hα hαΛ CA hC65
  refine ⟨C, hC, fun a aBar hsymm hA P DP DyP hP hW _ hNA hE X hX hG x y s t hs hXs hst => ?_⟩
  refine hmain a aBar hsymm hA P DP DyP hP hW hNA x y s t hs hst fun r hr => ?_
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hXy : X y ≤ Real.sqrt s := (le_abs_self _).trans (Real.abs_le_sqrt hXs)
  exact h65 a P DP DyP hP hW hE X hX hG x y (t - s) (Real.sqrt s) (r * Real.sqrt s)
    (by linarith) hsq hXy (le_mul_of_one_le_left hsq.le hr)

end QSH
