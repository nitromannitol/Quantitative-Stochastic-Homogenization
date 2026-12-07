import QuantitativeStochasticHomogenization.Ch04.Sec04.BallCaccioppoli
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace
import QuantitativeStochasticHomogenization.Ch04.Sec01.Proposition43
import QuantitativeStochasticHomogenization.Ch04.Sec03.AveragesFromEnergy
import QuantitativeStochasticHomogenization.Ch04.Sec05.FluctuationPieces
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds
import QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleIdentity

/-!
# The weighted Caccioppoli inequality (Step 2 of Proposition 6.19)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.4, Step 2 in the proof of Proposition 6.19.

For an open set `U`, a coefficient field `b` and `v ∈ H¹(U)` with weak gradient `g` and
`∇·(b g) = 0` weakly in `U`,
`∫_U |g|² dist(·, Uᶜ)² ≤ C ∫_U v²`, with `C = 102400 Λ 9^d` (`weighted_caccioppoli_infDist`).
For `b = a(·/ε)` and the weight `ρ = ε ∨ dist(·, Uᶜ)` of (6.58) this gives
`∫_U |g|² ρ² ≤ C ∫_U v² + ε² ∫_U |g|²` (`weighted_caccioppoli_rescaled`). The distance is that of the
supremum norm of `Vec d`.

The proof follows the book: the Caccioppoli inequality on balls `B_{r/2}(x) ⊆ B_r(x) ⊆ U`
(`caccioppoli_ball`) with `r` proportional to the distance of `x` to `Uᶜ`, and a covering with
bounded overlap. The covering is a continuous one: the Caccioppoli inequality at every center `c`,
with radius a fixed fraction of `dist(c, Uᶜ)`, is integrated in `c` against the weight
`dist(c, Uᶜ)^{-d}`, and the order of integration is exchanged (Tonelli). The overlap bound is
`∫ dist(c, Uᶜ)^{-d} 1[y ∈ B_{dist(c,Uᶜ)/2}(c)] dc ≤ (3/2)^d |B_1|`. The dyadic sum over the
scales `r = 2^{-k} diam U ≥ ε/4` is not needed: the constant depends only on `d` and `Λ`, and not
on `ε` or on `diam U`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Geometry of the distance function -/

private theorem wcac_sub_rev (x y : Vec d) : euclideanNorm (x - y) = euclideanNorm (y - x) := by
  simp only [euclideanNorm, euclideanSq, dot, Pi.sub_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem wcac_infDist_le (s : Set (Vec d)) (x y : Vec d) :
    Metric.infDist y s ≤ Metric.infDist x s + euclideanNorm (y - x) := by
  have h := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := s)
  have hd : dist y x ≤ euclideanNorm (y - x) := by
    rw [dist_eq_norm]
    exact norm_le_euclideanNorm _
  linarith

private theorem wcac_ball_subset (s : Set (Vec d)) {c : Vec d} {r : ℝ}
    (hr : r ≤ Metric.infDist c s) : ball c r ⊆ sᶜ := by
  intro y hy hys
  have h1 : Metric.infDist c s ≤ dist c y := Metric.infDist_le_dist_of_mem hys
  have h2 : dist c y ≤ euclideanNorm (c - y) := by
    rw [dist_eq_norm]
    exact norm_le_euclideanNorm _
  have h3 : euclideanNorm (c - y) = euclideanNorm (y - c) := wcac_sub_rev _ _
  have h4 : euclideanNorm (y - c) < r := hy
  linarith

private theorem wcac_ball_nonpos (c : Vec d) {r : ℝ} (hr : r ≤ 0) : ball c r = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have h4 : euclideanNorm (y - c) < r := hy
  have : 0 ≤ euclideanNorm (y - c) := Real.sqrt_nonneg _
  linarith

/-- The volume of the Euclidean ball `B_r(z)` is `r ^ d` times the volume of the unit ball. -/
private theorem wcac_volume_ball (z : Vec d) {r : ℝ} (hr : 0 < r) :
    volume (ball z r) = ENNReal.ofReal (r ^ d) * volume (ball (0 : Vec d) 1) := by
  rw [ball_eq_euclideanBall z hr, PDE.volume_euclideanBall_eq_unit_mul_of_pos z hr,
    ← ball_eq_euclideanBall (0 : Vec d) one_pos]

/-! ## The covering kernel -/

/-- The weight `c ↦ dist(c, s)^{-d}`. -/
private def wcacW (s : Set (Vec d)) (c : Vec d) : ℝ≥0∞ :=
  ENNReal.ofReal (((Metric.infDist c s) ^ d)⁻¹)

/-- The pairs `(c, y)` with `y ∈ B_{dist(c,s)/t}(c)`. -/
private def wcacS (s : Set (Vec d)) (t : ℝ) : Set (Vec d × Vec d) :=
  {p | p.2 ∈ ball p.1 (Metric.infDist p.1 s / t)}

/-- The kernel `(c, y) ↦ 1[y ∈ B_{dist(c,s)/t}(c)] dist(c,s)^{-d} h(y)`. -/
private def wcacK (s : Set (Vec d)) (t : ℝ) (h : Vec d → ℝ≥0∞) (p : Vec d × Vec d) : ℝ≥0∞ :=
  (wcacS s t).indicator (fun p => wcacW s p.1 * h p.2) p

private theorem wcacK_apply (s : Set (Vec d)) (t : ℝ) (h : Vec d → ℝ≥0∞) (c y : Vec d) :
    wcacK s t h (c, y) =
      (ball c (Metric.infDist c s / t)).indicator (fun y => wcacW s c * h y) y := by
  by_cases hy : y ∈ ball c (Metric.infDist c s / t)
  · rw [Set.indicator_of_mem hy]
    exact Set.indicator_of_mem (show (c, y) ∈ wcacS s t from hy) _
  · rw [Set.indicator_of_notMem hy]
    exact Set.indicator_of_notMem (show (c, y) ∉ wcacS s t from hy) _

private theorem measurableSet_wcacS (s : Set (Vec d)) (t : ℝ) : MeasurableSet (wcacS s t) := by
  have h : Continuous fun p : Vec d × Vec d => euclideanNorm (p.2 - p.1) :=
    continuous_euclideanNorm.comp (continuous_snd.sub continuous_fst)
  have h2 : Continuous fun p : Vec d × Vec d => Metric.infDist p.1 s / t :=
    ((Metric.continuous_infDist_pt s).comp continuous_fst).div_const t
  exact measurableSet_lt h.measurable h2.measurable

private theorem aemeasurable_wcacK (s : Set (Vec d)) (t : ℝ) {μ : Measure (Vec d)}
    [SFinite μ] {h : Vec d → ℝ≥0∞} (hh : AEMeasurable h μ) :
    AEMeasurable (wcacK s t h) (volume.prod μ) := by
  have hW : Measurable (wcacW s) := by
    unfold wcacW
    exact ENNReal.measurable_ofReal.comp
      ((Metric.continuous_infDist_pt s).measurable.pow_const d).inv
  have hh2 : AEMeasurable (fun p : Vec d × Vec d => h p.2) (volume.prod μ) :=
    hh.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  exact ((hW.comp measurable_fst).aemeasurable.mul hh2).indicator (measurableSet_wcacS s t)

/-- For `y` with `dist(y, s) > 0`, the integral of the kernel in `c` is bounded below. -/
private theorem wcac_lower (s : Set (Vec d)) (h : Vec d → ℝ≥0∞) (y : Vec d)
    (hh : Metric.infDist y s = 0 → h y = 0) :
    ENNReal.ofReal ((1 / 6 : ℝ) ^ d) * volume (ball (0 : Vec d) 1) * h y ≤
      ∫⁻ c, wcacK s 4 h (c, y) := by
  by_cases hδ : Metric.infDist y s = 0
  · rw [hh hδ]
    simp
  have hm : 0 < Metric.infDist y s := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hδ)
  set m := Metric.infDist y s with hmdef
  have key : ENNReal.ofReal (((6 / 5 * m) ^ d)⁻¹) * ENNReal.ofReal ((m / 5) ^ d) =
      ENNReal.ofReal ((1 / 6 : ℝ) ^ d) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← inv_pow, ← mul_pow]
    congr 1
    field_simp
  calc ENNReal.ofReal ((1 / 6 : ℝ) ^ d) * volume (ball (0 : Vec d) 1) * h y
      = (ENNReal.ofReal (((6 / 5 * m) ^ d)⁻¹) * h y) *
          (ENNReal.ofReal ((m / 5) ^ d) * volume (ball (0 : Vec d) 1)) := by
        rw [← key]
        ring
    _ = ∫⁻ c in ball y (m / 5), ENNReal.ofReal (((6 / 5 * m) ^ d)⁻¹) * h y := by
        rw [setLIntegral_const, wcac_volume_ball y (by positivity)]
    _ ≤ ∫⁻ c in ball y (m / 5), wcacK s 4 h (c, y) := by
        refine setLIntegral_mono' (measurableSet_ball y _) fun c hc => ?_
        have hc' : euclideanNorm (c - y) < m / 5 := hc
        have h1 := wcac_infDist_le s c y
        have h2 := wcac_infDist_le s y c
        have h3 := wcac_sub_rev c y
        have h5 := wcac_sub_rev y c
        have hy : y ∈ ball c (Metric.infDist c s / 4) := by
          show euclideanNorm (y - c) < Metric.infDist c s / 4
          linarith
        have hδc : 0 < Metric.infDist c s := by linarith
        rw [wcacK_apply, Set.indicator_of_mem hy]
        have hW : ENNReal.ofReal (((6 / 5 * m) ^ d)⁻¹) ≤ wcacW s c := by
          unfold wcacW
          refine ENNReal.ofReal_le_ofReal
            (inv_anti₀ (pow_pos hδc d) (pow_le_pow_left₀ hδc.le ?_ d))
          linarith
        gcongr
    _ ≤ ∫⁻ c, wcacK s 4 h (c, y) := setLIntegral_le_lintegral _ _

/-- The integral of the kernel in `c` is bounded above, by the overlap bound `(3/2)^d |B_1|`. -/
private theorem wcac_upper (s : Set (Vec d)) (h : Vec d → ℝ≥0∞) (y : Vec d) :
    ∫⁻ c, wcacK s 2 h (c, y) ≤
      h y * (volume (ball (0 : Vec d) 1) * ENNReal.ofReal ((3 / 2 : ℝ) ^ d)) := by
  by_cases hδ : Metric.infDist y s = 0
  · have : ∀ c, wcacK s 2 h (c, y) = 0 := fun c => by
      rw [wcacK_apply, Set.indicator_of_notMem]
      intro hy
      have h4 : euclideanNorm (y - c) < Metric.infDist c s / 2 := hy
      have h1 := wcac_infDist_le s y c
      have h3 := wcac_sub_rev c y
      have : 0 ≤ euclideanNorm (c - y) := Real.sqrt_nonneg _
      linarith
    simp [this]
  have hm : 0 < Metric.infDist y s := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hδ)
  set m := Metric.infDist y s with hmdef
  have key : ENNReal.ofReal (((2 / 3 * m) ^ d)⁻¹) * ENNReal.ofReal (m ^ d) =
      ENNReal.ofReal ((3 / 2 : ℝ) ^ d) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← inv_pow, ← mul_pow]
    congr 1
    field_simp
  calc ∫⁻ c, wcacK s 2 h (c, y)
      ≤ ∫⁻ c, (ball y m).indicator
          (fun _ => ENNReal.ofReal (((2 / 3 * m) ^ d)⁻¹) * h y) c := by
        refine lintegral_mono fun c => ?_
        rw [wcacK_apply]
        by_cases hy : y ∈ ball c (Metric.infDist c s / 2)
        · have h4 : euclideanNorm (y - c) < Metric.infDist c s / 2 := hy
          have h1 := wcac_infDist_le s y c
          have h2 := wcac_infDist_le s c y
          have h3 := wcac_sub_rev c y
          have hc : c ∈ ball y m := by
            show euclideanNorm (c - y) < m
            linarith
          have hδc : 2 / 3 * m < Metric.infDist c s := by linarith
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hc]
          have hW : wcacW s c ≤ ENNReal.ofReal (((2 / 3 * m) ^ d)⁻¹) := by
            unfold wcacW
            exact ENNReal.ofReal_le_ofReal
              (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hδc.le d))
          gcongr
        · rw [Set.indicator_of_notMem hy]
          exact zero_le
    _ = ENNReal.ofReal (((2 / 3 * m) ^ d)⁻¹) * h y *
          (ENNReal.ofReal (m ^ d) * volume (ball (0 : Vec d) 1)) := by
        rw [lintegral_indicator_const (measurableSet_ball y m), wcac_volume_ball y hm]
    _ = h y * (volume (ball (0 : Vec d) 1) * ENNReal.ofReal ((3 / 2 : ℝ) ^ d)) := by
        rw [← key]
        ring

/-! ## The Caccioppoli inequality for the lower Lebesgue integral -/

private theorem wcac_lintegral_caccioppoli {Λ : ℝ} (hΛ : 1 ≤ Λ) (b : CoefficientField d Λ)
    {U : Set (Vec d)} {v : Vec d → ℝ} {g : Vec d → Vec d} (hv : H1 U v g)
    (hdiv : HasWeakDivergence U (fun x => (b x).mulVec (g x)) (fun _ => 0))
    {c : Vec d} {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hRU : ball c R ⊆ U) :
    ∫⁻ y in ball c r, ENNReal.ofReal (euclideanSq (g y)) ≤
      ENNReal.ofReal (4 * Λ * (32 / (R - r)) ^ 2) *
        ∫⁻ y in ball c R, ENNReal.ofReal (v y ^ 2) := by
  have hmono : volume.restrict (ball c R) ≤ volume.restrict U :=
    Measure.restrict_mono hRU le_rfl
  have hvR : MemLp v 2 (volume.restrict (ball c R)) := hv.1.mono_measure hmono
  have hgR : MemLp g 2 (volume.restrict (ball c R)) := hv.2.1.mono_measure hmono
  have hw : HasWeakGradient (ball c R) v g := hv.2.2.mono hRU
  have hdivR := hdiv.mono' hRU
  have hcac := caccioppoli_ball hΛ b hr hrR hvR (fun i => hgR.eval i) hw hdivR 0
  have hsub : ball c r ⊆ ball c R := fun y hy => lt_trans (show euclideanNorm (y - c) < r from hy) hrR
  have hi1 : Integrable (fun y => euclideanSq (g y)) (volume.restrict (ball c r)) :=
    (integrable_euclideanSq_of_memLp hgR).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hi2 : Integrable (fun y => v y ^ 2) (volume.restrict (ball c R)) := hvR.integrable_sq
  have hΛ0 : 0 ≤ Λ := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hi1 (Filter.Eventually.of_forall fun y => euclideanSq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hi2 (Filter.Eventually.of_forall fun y => sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by simpa only [sub_zero] using hcac)

private theorem wcac_lintegral_indicator_ball {U : Set (Vec d)} {c : Vec d} {r : ℝ}
    (hrU : ball c r ⊆ U) (f : Vec d → ℝ≥0∞) :
    ∫⁻ y in U, (ball c r).indicator f y = ∫⁻ y in ball c r, f y := by
  rw [lintegral_indicator (measurableSet_ball c r), Measure.restrict_restrict (measurableSet_ball c r),
    Set.inter_eq_left.2 hrU]

/-- The step at one center `c`: the Caccioppoli inequality on `B_{m/4}(c) ⊆ B_{m/2}(c) ⊆ U`,
`m = dist(c, Uᶜ)`. -/
private theorem wcac_per_center {Λ : ℝ} (hΛ : 1 ≤ Λ) (b : CoefficientField d Λ)
    {U : Set (Vec d)} {v : Vec d → ℝ} {g : Vec d → Vec d} (hv : H1 U v g)
    (hdiv : HasWeakDivergence U (fun x => (b x).mulVec (g x)) (fun _ => 0)) (c : Vec d) :
    ∫⁻ y in U, wcacK Uᶜ 4 (fun y => ENNReal.ofReal (euclideanSq (g y)) *
        ENNReal.ofReal (Metric.infDist y Uᶜ ^ 2)) (c, y) ≤
      ENNReal.ofReal (102400 * Λ) *
        ∫⁻ y in U, wcacK Uᶜ 2 (fun y => ENNReal.ofReal (v y ^ 2)) (c, y) := by
  by_cases hm0 : Metric.infDist c Uᶜ = 0
  · have : ∀ y, wcacK Uᶜ 4 (fun y => ENNReal.ofReal (euclideanSq (g y)) *
        ENNReal.ofReal (Metric.infDist y Uᶜ ^ 2)) (c, y) = 0 := fun y => by
      rw [wcacK_apply, hm0, zero_div, wcac_ball_nonpos c le_rfl]
      simp
    simp [this]
  have hm : 0 < Metric.infDist c Uᶜ := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hm0)
  set m := Metric.infDist c Uᶜ with hmdef
  have hΛ0 : 0 ≤ Λ := by linarith
  have hsub2 : ball c (m / 2) ⊆ U := fun y hy => by
    have := wcac_ball_subset Uᶜ (c := c) (r := m / 2) (by linarith) hy
    simpa using this
  have hsub4 : ball c (m / 4) ⊆ ball c (m / 2) := fun y hy =>
    lt_trans (show euclideanNorm (y - c) < m / 4 from hy) (by linarith)
  have hmn : m / 2 - m / 4 = m / 4 := by ring
  have hcac := wcac_lintegral_caccioppoli hΛ b hv hdiv (c := c) (r := m / 4) (R := m / 2)
    (by positivity) (by linarith) hsub2
  rw [hmn] at hcac
  have hconst : ENNReal.ofReal (25 / 16 * m ^ 2) * ENNReal.ofReal (4 * Λ * (32 / (m / 4)) ^ 2) =
      ENNReal.ofReal (102400 * Λ) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  calc ∫⁻ y in U, wcacK Uᶜ 4 (fun y => ENNReal.ofReal (euclideanSq (g y)) *
          ENNReal.ofReal (Metric.infDist y Uᶜ ^ 2)) (c, y)
      ≤ ∫⁻ y in U, (ball c (m / 4)).indicator
          (fun y => (ENNReal.ofReal (25 / 16 * m ^ 2) * wcacW Uᶜ c) *
            ENNReal.ofReal (euclideanSq (g y))) y := by
        refine lintegral_mono fun y => ?_
        rw [wcacK_apply]
        by_cases hy : y ∈ ball c (Metric.infDist c Uᶜ / 4)
        · have h4 : euclideanNorm (y - c) < m / 4 := hy
          have h1 := wcac_infDist_le Uᶜ c y
          have hy' : y ∈ ball c (m / 4) := hy
          have hyδ : Metric.infDist y Uᶜ ^ 2 ≤ 25 / 16 * m ^ 2 := by
            have h5 : Metric.infDist y Uᶜ ≤ 5 / 4 * m := by linarith
            calc Metric.infDist y Uᶜ ^ 2 ≤ (5 / 4 * m) ^ 2 :=
                  pow_le_pow_left₀ Metric.infDist_nonneg h5 2
              _ = 25 / 16 * m ^ 2 := by ring
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
          calc wcacW Uᶜ c * (ENNReal.ofReal (euclideanSq (g y)) *
                ENNReal.ofReal (Metric.infDist y Uᶜ ^ 2))
              ≤ wcacW Uᶜ c * (ENNReal.ofReal (euclideanSq (g y)) *
                ENNReal.ofReal (25 / 16 * m ^ 2)) := by
                gcongr
            _ = ENNReal.ofReal (25 / 16 * m ^ 2) * wcacW Uᶜ c *
                ENNReal.ofReal (euclideanSq (g y)) := by ring
        · have hy' : y ∉ ball c (m / 4) := hy
          rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
    _ = (ENNReal.ofReal (25 / 16 * m ^ 2) * wcacW Uᶜ c) *
          ∫⁻ y in ball c (m / 4), ENNReal.ofReal (euclideanSq (g y)) := by
        rw [wcac_lintegral_indicator_ball (hsub4.trans hsub2)]
        refine lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)
        exact ENNReal.ofReal_ne_top
    _ ≤ (ENNReal.ofReal (25 / 16 * m ^ 2) * wcacW Uᶜ c) *
          (ENNReal.ofReal (4 * Λ * (32 / (m / 4)) ^ 2) *
            ∫⁻ y in ball c (m / 2), ENNReal.ofReal (v y ^ 2)) := by
        gcongr
    _ = (ENNReal.ofReal (25 / 16 * m ^ 2) * ENNReal.ofReal (4 * Λ * (32 / (m / 4)) ^ 2)) *
          (wcacW Uᶜ c * ∫⁻ y in ball c (m / 2), ENNReal.ofReal (v y ^ 2)) := by ring
    _ = ENNReal.ofReal (102400 * Λ) *
          ∫⁻ y in U, wcacK Uᶜ 2 (fun y => ENNReal.ofReal (v y ^ 2)) (c, y) := by
        rw [hconst]
        congr 1
        have e : ∀ y, wcacK Uᶜ 2 (fun y => ENNReal.ofReal (v y ^ 2)) (c, y) =
            (ball c (m / 2)).indicator (fun y => wcacW Uᶜ c * ENNReal.ofReal (v y ^ 2)) y :=
          fun y => wcacK_apply _ _ _ _ _
        simp_rw [e]
        rw [wcac_lintegral_indicator_ball hsub2]
        exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

/-! ## The weighted inequality for the lower integral -/

private theorem wcac_lintegral_main {Λ : ℝ} (hΛ : 1 ≤ Λ) (b : CoefficientField d Λ)
    {U : Set (Vec d)} {v : Vec d → ℝ} {g : Vec d → Vec d} (hv : H1 U v g)
    (hdiv : HasWeakDivergence U (fun x => (b x).mulVec (g x)) (fun _ => 0)) :
    ∫⁻ y in U, ENNReal.ofReal (euclideanSq (g y)) *
        ENNReal.ofReal (Metric.infDist y Uᶜ ^ 2) ≤
      ENNReal.ofReal (102400 * Λ * 9 ^ d) * ∫⁻ y in U, ENNReal.ofReal (v y ^ 2) := by
  have hκ0 : volume (ball (0 : Vec d) 1) ≠ 0 := (volume_ball_pos 0 one_pos).ne'
  have hκt : volume (ball (0 : Vec d) 1) ≠ ⊤ := (volume_ball_lt_top 0 1).ne
  have hmeasG : AEMeasurable (fun y => ENNReal.ofReal (euclideanSq (g y)) *
      ENNReal.ofReal (Metric.infDist y Uᶜ ^ 2)) (volume.restrict U) :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (integrable_euclideanSq_of_memLp hv.2.1).aemeasurable).mul
      (ENNReal.measurable_ofReal.comp
        ((Metric.continuous_infDist_pt Uᶜ).measurable.pow_const 2)).aemeasurable
  have hmeasV : AEMeasurable (fun y => ENNReal.ofReal (v y ^ 2)) (volume.restrict U) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hv.1.integrable_sq.aemeasurable
  set T := ∫⁻ y in U, ENNReal.ofReal (euclideanSq (g y)) *
    ENNReal.ofReal (Metric.infDist y Uᶜ ^ 2) with hT
  set I := ∫⁻ y in U, ENNReal.ofReal (v y ^ 2) with hI
  set κ := volume (ball (0 : Vec d) 1) with hκ
  have hA : ENNReal.ofReal ((1 / 6 : ℝ) ^ d) * κ * T ≤
      ∫⁻ y in U, ∫⁻ c, wcacK Uᶜ 4 (fun y => ENNReal.ofReal (euclideanSq (g y)) *
        ENNReal.ofReal (Metric.infDist y Uᶜ ^ 2)) (c, y) := by
    rw [hT, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hκt)]
    refine lintegral_mono fun y => wcac_lower Uᶜ (fun y => ENNReal.ofReal (euclideanSq (g y)) *
      ENNReal.ofReal (Metric.infDist y Uᶜ ^ 2)) y fun h0 => ?_
    simp [h0]
  have hB : ∫⁻ y in U, ∫⁻ c, wcacK Uᶜ 4 (fun y => ENNReal.ofReal (euclideanSq (g y)) *
        ENNReal.ofReal (Metric.infDist y Uᶜ ^ 2)) (c, y) =
      ∫⁻ c, ∫⁻ y in U, wcacK Uᶜ 4 (fun y => ENNReal.ofReal (euclideanSq (g y)) *
        ENNReal.ofReal (Metric.infDist y Uᶜ ^ 2)) (c, y) :=
    (lintegral_lintegral_swap (f := fun c y => wcacK Uᶜ 4 (fun y => ENNReal.ofReal (euclideanSq (g y)) *
        ENNReal.ofReal (Metric.infDist y Uᶜ ^ 2)) (c, y))
      (aemeasurable_wcacK Uᶜ 4 hmeasG)).symm
  have hC : ∫⁻ c, ∫⁻ y in U, wcacK Uᶜ 4 (fun y => ENNReal.ofReal (euclideanSq (g y)) *
        ENNReal.ofReal (Metric.infDist y Uᶜ ^ 2)) (c, y) ≤
      ENNReal.ofReal (102400 * Λ) *
        ∫⁻ c, ∫⁻ y in U, wcacK Uᶜ 2 (fun y => ENNReal.ofReal (v y ^ 2)) (c, y) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun c => wcac_per_center hΛ b hv hdiv c
  have hD : ∫⁻ c, ∫⁻ y in U, wcacK Uᶜ 2 (fun y => ENNReal.ofReal (v y ^ 2)) (c, y) =
      ∫⁻ y in U, ∫⁻ c, wcacK Uᶜ 2 (fun y => ENNReal.ofReal (v y ^ 2)) (c, y) :=
    lintegral_lintegral_swap (f := fun c y => wcacK Uᶜ 2 (fun y => ENNReal.ofReal (v y ^ 2)) (c, y))
      (aemeasurable_wcacK Uᶜ 2 hmeasV)
  have hE : ∫⁻ y in U, ∫⁻ c, wcacK Uᶜ 2 (fun y => ENNReal.ofReal (v y ^ 2)) (c, y) ≤
      I * (κ * ENNReal.ofReal ((3 / 2 : ℝ) ^ d)) := by
    rw [hI, ← lintegral_mul_const' _ _ (ENNReal.mul_ne_top hκt ENNReal.ofReal_ne_top)]
    exact lintegral_mono fun y => wcac_upper Uᶜ (fun y => ENNReal.ofReal (v y ^ 2)) y
  have h1 : κ * (ENNReal.ofReal ((1 / 6 : ℝ) ^ d) * T) ≤
      κ * (ENNReal.ofReal (102400 * Λ) * ENNReal.ofReal ((3 / 2 : ℝ) ^ d) * I) := by
    calc κ * (ENNReal.ofReal ((1 / 6 : ℝ) ^ d) * T)
        = ENNReal.ofReal ((1 / 6 : ℝ) ^ d) * κ * T := by ring
      _ ≤ ENNReal.ofReal (102400 * Λ) * (I * (κ * ENNReal.ofReal ((3 / 2 : ℝ) ^ d))) := by
          refine hA.trans (hB ▸ (hC.trans ?_))
          rw [hD]
          gcongr
      _ = κ * (ENNReal.ofReal (102400 * Λ) * ENNReal.ofReal ((3 / 2 : ℝ) ^ d) * I) := by ring
  have h2 : ENNReal.ofReal ((1 / 6 : ℝ) ^ d) * T ≤
      ENNReal.ofReal (102400 * Λ) * ENNReal.ofReal ((3 / 2 : ℝ) ^ d) * I := by
    have hk : κ⁻¹ * κ = 1 := ENNReal.inv_mul_cancel hκ0 hκt
    calc ENNReal.ofReal ((1 / 6 : ℝ) ^ d) * T
        = κ⁻¹ * (κ * (ENNReal.ofReal ((1 / 6 : ℝ) ^ d) * T)) := by rw [← mul_assoc, hk, one_mul]
      _ ≤ κ⁻¹ * (κ * (ENNReal.ofReal (102400 * Λ) * ENNReal.ofReal ((3 / 2 : ℝ) ^ d) * I)) := by
          gcongr
      _ = ENNReal.ofReal (102400 * Λ) * ENNReal.ofReal ((3 / 2 : ℝ) ^ d) * I := by
          rw [← mul_assoc, hk, one_mul]
  have h6 : ENNReal.ofReal ((6 : ℝ) ^ d) * ENNReal.ofReal ((1 / 6 : ℝ) ^ d) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    norm_num
  calc T = ENNReal.ofReal ((6 : ℝ) ^ d) * (ENNReal.ofReal ((1 / 6 : ℝ) ^ d) * T) := by
        rw [← mul_assoc, h6, one_mul]
    _ ≤ ENNReal.ofReal ((6 : ℝ) ^ d) *
          (ENNReal.ofReal (102400 * Λ) * ENNReal.ofReal ((3 / 2 : ℝ) ^ d) * I) :=
        by gcongr
    _ = (ENNReal.ofReal ((6 : ℝ) ^ d) * ENNReal.ofReal (102400 * Λ) *
          ENNReal.ofReal ((3 / 2 : ℝ) ^ d)) * I := by ring
    _ = ENNReal.ofReal (102400 * Λ * 9 ^ d) * I := by
        have hΛ0 : 0 ≤ Λ := by linarith
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have : (6 : ℝ) ^ d * (3 / 2) ^ d = 9 ^ d := by
          rw [← mul_pow]
          norm_num
        calc (6 : ℝ) ^ d * (102400 * Λ) * (3 / 2) ^ d
            = 102400 * Λ * ((6 : ℝ) ^ d * (3 / 2) ^ d) := by ring
          _ = 102400 * Λ * 9 ^ d := by rw [this]

/-! ## The weighted Caccioppoli inequality -/

/-- The constant `102400 Λ 9^d` of `weighted_caccioppoli_infDist`. It depends only on `d` and `Λ`. -/
def weightedCaccioppoliConstant (d : ℕ) (Λ : ℝ) : ℝ := 102400 * Λ * 9 ^ d

theorem weightedCaccioppoliConstant_nonneg (d : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    0 ≤ weightedCaccioppoliConstant d Λ := by
  unfold weightedCaccioppoliConstant
  have : 0 ≤ Λ := by linarith
  positivity

/-- **The weighted Caccioppoli inequality** (Step 2 of the proof of Proposition 6.19). If `U` is
open, `v ∈ H¹(U)` has weak gradient `g` and `∇·(b g) = 0` weakly in `U` for a coefficient field `b`
with ellipticity ratio `Λ`, then `|g|² dist(·, Uᶜ)²` is integrable on `U` and
`∫_U |g|² dist(·, Uᶜ)² ≤ C(d, Λ) ∫_U v²`. The distance is that of the supremum norm. Neither the
boundedness of `U` nor the size of `diam U` enters the constant. -/
theorem weighted_caccioppoli_infDist {Λ : ℝ} (hΛ : 1 ≤ Λ) (b : CoefficientField d Λ)
    {U : Set (Vec d)} {v : Vec d → ℝ} {g : Vec d → Vec d} (hv : H1 U v g)
    (hdiv : HasWeakDivergence U (fun x => (b x).mulVec (g x)) (fun _ => 0)) :
    Integrable (fun x => euclideanSq (g x) * Metric.infDist x Uᶜ ^ 2) (volume.restrict U) ∧
      ∫ x in U, euclideanSq (g x) * Metric.infDist x Uᶜ ^ 2 ≤
        weightedCaccioppoliConstant d Λ * ∫ x in U, v x ^ 2 := by
  have hmain := wcac_lintegral_main hΛ b hv hdiv
  have hnn : ∀ x, 0 ≤ euclideanSq (g x) * Metric.infDist x Uᶜ ^ 2 := fun x =>
    mul_nonneg (euclideanSq_nonneg _) (sq_nonneg _)
  have hi2 : Integrable (fun y => v y ^ 2) (volume.restrict U) := hv.1.integrable_sq
  have hI : ∫⁻ y in U, ENNReal.ofReal (v y ^ 2) = ENNReal.ofReal (∫ y in U, v y ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hi2 (Filter.Eventually.of_forall fun y => sq_nonneg _)).symm
  have hT : ∫⁻ y in U, ENNReal.ofReal (euclideanSq (g y)) *
      ENNReal.ofReal (Metric.infDist y Uᶜ ^ 2) =
      ∫⁻ y in U, ENNReal.ofReal (euclideanSq (g y) * Metric.infDist y Uᶜ ^ 2) :=
    lintegral_congr fun y => (ENNReal.ofReal_mul (euclideanSq_nonneg _)).symm
  rw [hT, hI, ← ENNReal.ofReal_mul (by
    have : 0 ≤ Λ := by linarith
    positivity)] at hmain
  have hmeas : AEStronglyMeasurable (fun x => euclideanSq (g x) * Metric.infDist x Uᶜ ^ 2)
      (volume.restrict U) :=
    (integrable_euclideanSq_of_memLp hv.2.1).aestronglyMeasurable.mul
      ((Metric.continuous_infDist_pt Uᶜ).pow 2).aestronglyMeasurable
  have hfin : ∫⁻ y in U, ENNReal.ofReal (euclideanSq (g y) * Metric.infDist y Uᶜ ^ 2) < ⊤ :=
    lt_of_le_of_lt hmain ENNReal.ofReal_lt_top
  have hint : Integrable (fun x => euclideanSq (g x) * Metric.infDist x Uᶜ ^ 2)
      (volume.restrict U) :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)).2 hfin⟩
  refine ⟨hint, ?_⟩
  have hC := weightedCaccioppoliConstant_nonneg d hΛ
  have h1 := ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)
  rw [← h1] at hmain
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (integral_nonneg fun y => sq_nonneg _))).1
    hmain

/-- **The weighted Caccioppoli inequality for `a(·/ε)`** (Step 2 of the proof of Proposition 6.19).
If `U` is open, `v ∈ H¹(U)` has weak gradient `gv` and `∇·(a(·/ε) gv) = 0` weakly in `U`, then, for
the weight `ρ = ε ∨ dist(·, Uᶜ)` of (6.58),
`∫_U |gv|² ρ² ≤ C(d, Λ) ∫_U v² + ε² ∫_U |gv|²`. -/
theorem weighted_caccioppoli_rescaled {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {ε : ℝ}
    (hε : 0 < ε) {U : Set (Vec d)} {v : Vec d → ℝ} {gv : Vec d → Vec d} (hv : H1 U v gv)
    (hdiv : HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gv x)) (fun _ => 0)) :
    ∫ x in U, euclideanSq (gv x) * (max ε (Metric.infDist x Uᶜ)) ^ 2 ≤
      weightedCaccioppoliConstant d Λ * (∫ x in U, v x ^ 2) +
        ε ^ 2 * ∫ x in U, euclideanSq (gv x) := by
  obtain ⟨hint, hle⟩ := weighted_caccioppoli_infDist hΛ (rescaledCoefficientField a hε.ne') hv hdiv
  have hgi : Integrable (fun x => euclideanSq (gv x)) (volume.restrict U) :=
    integrable_euclideanSq_of_memLp hv.2.1
  have hpt : ∀ x, euclideanSq (gv x) * (max ε (Metric.infDist x Uᶜ)) ^ 2 ≤
      euclideanSq (gv x) * Metric.infDist x Uᶜ ^ 2 + ε ^ 2 * euclideanSq (gv x) := fun x => by
    have h1 : (max ε (Metric.infDist x Uᶜ)) ^ 2 ≤ ε ^ 2 + Metric.infDist x Uᶜ ^ 2 := by
      rcases le_total ε (Metric.infDist x Uᶜ) with h | h
      · rw [max_eq_right h]
        nlinarith [sq_nonneg ε]
      · rw [max_eq_left h]
        nlinarith [sq_nonneg (Metric.infDist x Uᶜ)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (euclideanSq_nonneg (gv x))]
  calc ∫ x in U, euclideanSq (gv x) * (max ε (Metric.infDist x Uᶜ)) ^ 2
      ≤ ∫ x in U, (euclideanSq (gv x) * Metric.infDist x Uᶜ ^ 2 + ε ^ 2 * euclideanSq (gv x)) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
          mul_nonneg (euclideanSq_nonneg _) (sq_nonneg _))
          (hint.add (hgi.const_mul _)) (Filter.Eventually.of_forall hpt)
    _ = (∫ x in U, euclideanSq (gv x) * Metric.infDist x Uᶜ ^ 2) +
          ε ^ 2 * ∫ x in U, euclideanSq (gv x) := by
        rw [integral_add hint (hgi.const_mul _), integral_const_mul]
    _ ≤ _ := add_le_add hle le_rfl

end QSH
