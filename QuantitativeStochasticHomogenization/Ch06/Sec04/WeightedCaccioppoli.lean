import QuantitativeStochasticHomogenization.Ch04.Sec04.BallCaccioppoli
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace
import QuantitativeStochasticHomogenization.Ch04.Sec01.Proposition43
import QuantitativeStochasticHomogenization.Ch04.Sec03.AveragesFromEnergy
import QuantitativeStochasticHomogenization.Ch04.Sec05.FluctuationPieces
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds
import QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleIdentity
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma69

/-!
# The weighted Caccioppoli inequality (Step 2 of Proposition 6.19)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.4, Step 2 in the proof of Proposition 6.19 (AKM 17017-17054).

Write `δ(x) = dist(x, Uᶜ)` (the distance of the supremum norm of `Vec d`) and
`U_t = {x ∈ U : δ(x) > t}`. For a coefficient field `b` with ellipticity ratio `Λ` and `v ∈ H¹(U)`
with weak gradient `g` and `∇·(b g) = 0` weakly in `U`, the proof is the printed one.

* One shell (`weighted_caccioppoli_shell`): the Caccioppoli inequality on `B_{r/2}(x) ⊆ B_r(x)` for
  centres `x ∈ U_{2r} \ U_{4r}` (`boundaryShell U (2r) (4r)`), and a covering of `U_{2r} \ U_{4r}`
  by balls `B_{r/2}(x)` with centres in `U_{2r} \ U_{4r}` such that the balls `B_r(x)` overlap at
  most `(4d + 5)^d` times, give `∫_{U_{2r} \ U_{4r}} |g|² δ² ≤ C ∫_{U_r \ U_{5r}} v²`. The covering
  takes one centre in each cube of the lattice of mesh `r / (2(d + 1))` that meets the shell
  (`lintegral_le_tsum_lintegral_cubes`, `tsum_lintegral_restrict_le` of `CubeLattice`).
* The dyadic sum (`weighted_caccioppoli_interior`): summing over `r = 2^{-k} diam U ≥ ε/4`, each
  point lies in at most three of the shells `U_r \ U_{5r}`, so
  `∫_{U_ε} |g|² δ² ≤ C(d, Λ) ∫_U v²` for a bounded open `U`.
* The weight `ρ_U^ε = ε ∨ δ` of (6.58) (`weighted_caccioppoli_rescaled`): `ρ = δ` on `U_ε`, and
  `ρ = ε` on `U \ U_ε`, so `∫_U |g|² ρ² ≤ C ∫_U v² + ε² ∫_U |g|²`; Proposition 6.19 then bounds the
  last integral by (6.52).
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

private theorem wcac_abs_coord_le (v : Vec d) (i : Fin d) : |v i| ≤ euclideanNorm v := by
  have h1 : ‖v i‖ ≤ ‖v‖ := norm_le_pi_norm v i
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (norm_le_euclideanNorm v)

/-- For `x ∈ U` the distance `dist(x, Uᶜ)` is at most `diam U`, for a bounded `U` in dimension
`d ≥ 1`. -/
private theorem wcac_infDist_le_diam (hd : 1 ≤ d) {U : Set (Vec d)} (hUb : Bornology.IsBounded U)
    (x : Vec d) : Metric.infDist x Uᶜ ≤ Metric.diam U := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  by_cases h0 : Metric.infDist x Uᶜ ≤ 0
  · exact h0.trans Metric.diam_nonneg
  push Not at h0
  have hsub : Metric.ball x (Metric.infDist x Uᶜ / 2) ⊆ U := by
    intro y hy
    by_contra hyU
    have h1 := Metric.infDist_le_dist_of_mem (x := x) (show y ∈ Uᶜ from hyU)
    rw [Metric.mem_ball, dist_comm] at hy
    linarith
  have h2 := Metric.diam_mono hsub hUb
  rw [Metric.diam_ball_eq x (by linarith)] at h2
  linarith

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

/-! ## The shells `U_a \ U_b` -/

/-- **The shell** `U_a \ U_b = {x ∈ U : a < dist(x, Uᶜ) ≤ b}`, with `U_t = {x ∈ U : dist(x, Uᶜ) > t}`
as in the proof of Proposition 6.19 (the distance of the supremum norm). -/
def boundaryShell (U : Set (Vec d)) (a b : ℝ) : Set (Vec d) :=
  {x | x ∈ U ∧ a < Metric.infDist x Uᶜ ∧ Metric.infDist x Uᶜ ≤ b}

theorem measurableSet_boundaryShell {U : Set (Vec d)} (hU : MeasurableSet U) (a b : ℝ) :
    MeasurableSet (boundaryShell U a b) := by
  have hc := (Metric.continuous_infDist_pt (Uᶜ : Set (Vec d))).measurable
  have e : boundaryShell U a b =
      U ∩ ({x | a < Metric.infDist x Uᶜ} ∩ {x | Metric.infDist x Uᶜ ≤ b}) := rfl
  rw [e]
  exact hU.inter ((measurableSet_lt measurable_const hc).inter (measurableSet_le hc measurable_const))

private theorem wcac_lintegral_indicator {U A : Set (Vec d)} (hA : MeasurableSet A) (hAU : A ⊆ U)
    (f : Vec d → ℝ≥0∞) :
    ∫⁻ y in U, A.indicator f y = ∫⁻ y in A, f y := by
  rw [lintegral_indicator hA, Measure.restrict_restrict hA, Set.inter_eq_left.2 hAU]

/-! ## One shell: the covering with bounded overlap -/

/-- **One shell** (Step 2 of the proof of Proposition 6.19, AKM 17017-17030). For `r > 0`, the
Caccioppoli inequality `∫_{B_{r/2}(x)} |g|² ≤ C r^{-2} ∫_{B_r(x)} v²` at the centres
`x ∈ U_{2r} \ U_{4r}` and a covering of `U_{2r} \ U_{4r}` by balls `B_{r/2}(x)` with centres in
`U_{2r} \ U_{4r}`, the balls `B_r(x) ⊆ U_r \ U_{5r}` overlapping at most `(4d + 5)^d` times, give
`∫_{U_{2r} \ U_{4r}} |g|² dist(·, Uᶜ)² ≤ 262144 Λ (4d + 5)^d ∫_{U_r \ U_{5r}} v²`. -/
theorem weighted_caccioppoli_shell {Λ : ℝ} (hΛ : 1 ≤ Λ) (b : CoefficientField d Λ)
    {U : Set (Vec d)} (hU : MeasurableSet U) {v : Vec d → ℝ} {g : Vec d → Vec d} (hv : H1 U v g)
    (hdiv : HasWeakDivergence U (fun x => (b x).mulVec (g x)) (fun _ => 0)) {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in boundaryShell U (2 * r) (4 * r),
        ENNReal.ofReal (euclideanSq (g x) * Metric.infDist x Uᶜ ^ 2) ≤
      ENNReal.ofReal (262144 * Λ) * (((4 * d + 5) ^ d : ℕ) : ℝ≥0∞) *
        ∫⁻ x in boundaryShell U r (5 * r), ENNReal.ofReal (v x ^ 2) := by
  set S := boundaryShell U (2 * r) (4 * r) with hSdef
  set V := boundaryShell U r (5 * r) with hVdef
  set s : ℝ := r / (2 * (d + 1)) with hsdef
  have hs0 : 0 < s := by positivity
  have hSm : MeasurableSet S := measurableSet_boundaryShell hU _ _
  -- one centre in each lattice cube of mesh `s` that meets the shell
  have hcent : ∀ n : {n : LatticeIndex d // s • latticeShift n ∈ cubeThickening S s},
      ∃ x ∈ S, x ∈ cube (s • latticeShift n.1) s := fun n => by
    obtain ⟨y, hyS, hy⟩ := n.2
    exact ⟨y, hyS, mem_cube_comm.1 hy⟩
  choose c hcS hcQ using hcent
  -- the covering: each piece of the shell lies in the ball `B_{r/2}` of its centre
  have hpiece : ∀ n, ∫⁻ x in S ∩ cube (s • latticeShift n.1) s,
      ENNReal.ofReal (euclideanSq (g x) * Metric.infDist x Uᶜ ^ 2) ≤
      ENNReal.ofReal (262144 * Λ) * ∫⁻ x in ball (c n) r, ENNReal.ofReal (v x ^ 2) := by
    intro n
    have hδc : 2 * r < Metric.infDist (c n) Uᶜ := (hcS n).2.1
    have hball : ball (c n) r ⊆ U := by
      have h := wcac_ball_subset Uᶜ (c := c n) (r := r) (by linarith)
      rwa [compl_compl] at h
    have hds : (d : ℝ) * s < r / 2 := by
      have e : (d : ℝ) * s = r / 2 * ((d : ℝ) / (d + 1)) := by
        rw [hsdef]
        field_simp
      rw [e]
      exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).2 (lt_add_one _))
    have hsub : S ∩ cube (s • latticeShift n.1) s ⊆ ball (c n) (r / 2) := by
      intro y hy
      show euclideanNorm (y - c n) < r / 2
      refine (euclideanNorm_le_sum_abs_coord _).trans_lt (lt_of_le_of_lt ?_ hds)
      calc ∑ i, |(y - c n) i| ≤ ∑ _i : Fin d, s :=
            Finset.sum_le_sum fun i _ => by
              simpa only [Pi.sub_apply] using (abs_sub_lt_of_mem_cube hy.2 (hcQ n) i).le
        _ = (d : ℝ) * s := by simp
    have hpt : ∀ y ∈ S ∩ cube (s • latticeShift n.1) s,
        ENNReal.ofReal (euclideanSq (g y) * Metric.infDist y Uᶜ ^ 2) ≤
          ENNReal.ofReal (16 * r ^ 2) * ENNReal.ofReal (euclideanSq (g y)) := by
      intro y hy
      have h0 : 0 ≤ Metric.infDist y Uᶜ := Metric.infDist_nonneg
      have h4 : Metric.infDist y Uᶜ ≤ 4 * r := hy.1.2.2
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : Metric.infDist y Uᶜ ^ 2 ≤ 16 * r ^ 2 := by nlinarith
      nlinarith [euclideanSq_nonneg (g y)]
    have hcac := wcac_lintegral_caccioppoli hΛ b hv hdiv (c := c n) (half_pos hr)
      (by linarith) hball
    calc ∫⁻ x in S ∩ cube (s • latticeShift n.1) s,
          ENNReal.ofReal (euclideanSq (g x) * Metric.infDist x Uᶜ ^ 2)
        ≤ ∫⁻ x in S ∩ cube (s • latticeShift n.1) s,
          ENNReal.ofReal (16 * r ^ 2) * ENNReal.ofReal (euclideanSq (g x)) :=
          setLIntegral_mono' (hSm.inter (measurableSet_cube_eq _ _)) hpt
      _ = ENNReal.ofReal (16 * r ^ 2) * ∫⁻ x in S ∩ cube (s • latticeShift n.1) s,
          ENNReal.ofReal (euclideanSq (g x)) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (16 * r ^ 2) * ∫⁻ x in ball (c n) (r / 2),
          ENNReal.ofReal (euclideanSq (g x)) := by gcongr
      _ ≤ ENNReal.ofReal (16 * r ^ 2) * (ENNReal.ofReal (4 * Λ * (32 / (r - r / 2)) ^ 2) *
          ∫⁻ x in ball (c n) r, ENNReal.ofReal (v x ^ 2)) := by gcongr
      _ = ENNReal.ofReal (262144 * Λ) * ∫⁻ x in ball (c n) r, ENNReal.ofReal (v x ^ 2) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [show r - r / 2 = r / 2 by ring]
        field_simp
        ring
  -- the overlap: the balls `B_r(x)` lie in `U_r \ U_{5r}` and in the cubes of side `(4d + 5) s`
  have hκ : (4 * (d : ℝ) + 5) * s / 2 = r + s / 2 := by
    rw [hsdef]
    field_simp
    ring
  have hW : ∀ n : {n : LatticeIndex d | s • latticeShift n ∈ cubeThickening S s},
      ball (c n) r ⊆ cube (s • latticeShift n.1) ((4 * (d : ℝ) + 5) * s) ∩ V := by
    intro n y hy
    have hy' : euclideanNorm (y - c n) < r := hy
    have hyc : euclideanNorm (c n - y) < r := by rw [wcac_sub_rev]; exact hy'
    have hc := hcS n
    have hball : ball (c n) r ⊆ U := by
      have h := wcac_ball_subset Uᶜ (c := c n) (r := r) (by linarith [hc.2.1])
      rwa [compl_compl] at h
    refine ⟨fun i => ?_, hball hy, ?_, ?_⟩
    · have h1 := (wcac_abs_coord_le (y - c n) i).trans_lt hy'
      have h2 := hcQ n i
      simp only [Pi.sub_apply] at h1
      rw [hκ]
      calc |y i - (s • latticeShift n.1) i|
          ≤ |y i - c n i| + |c n i - (s • latticeShift n.1) i| := abs_sub_le _ _ _
        _ < r + s / 2 := add_lt_add h1 h2
    · linarith [wcac_infDist_le Uᶜ y (c n), hc.2.1]
    · linarith [wcac_infDist_le Uᶜ (c n) y, hc.2.2]
  have hover := tsum_lintegral_restrict_le hs0 (4 * (d : ℝ) + 5)
    (S := {n : LatticeIndex d | s • latticeShift n ∈ cubeThickening S s})
    (fun n => ball (c n) r) hW (fun x => ENNReal.ofReal (v x ^ 2))
  have hceil : ⌈(4 * (d : ℝ) + 5)⌉₊ = 4 * d + 5 := by
    rw [show (4 * (d : ℝ) + 5) = ((4 * d + 5 : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
  rw [hceil] at hover
  calc ∫⁻ x in S, ENNReal.ofReal (euclideanSq (g x) * Metric.infDist x Uᶜ ^ 2)
      ≤ ∑' n : {n : LatticeIndex d // s • latticeShift n ∈ cubeThickening S s},
          ∫⁻ x in S ∩ cube (s • latticeShift n.1) s,
            ENNReal.ofReal (euclideanSq (g x) * Metric.infDist x Uᶜ ^ 2) :=
        lintegral_le_tsum_lintegral_cubes hs0 S _
    _ ≤ ∑' n : {n : LatticeIndex d // s • latticeShift n ∈ cubeThickening S s},
          ENNReal.ofReal (262144 * Λ) * ∫⁻ x in ball (c n) r, ENNReal.ofReal (v x ^ 2) :=
        ENNReal.tsum_le_tsum hpiece
    _ = ENNReal.ofReal (262144 * Λ) *
          ∑' n : {n : LatticeIndex d // s • latticeShift n ∈ cubeThickening S s},
            ∫⁻ x in ball (c n) r, ENNReal.ofReal (v x ^ 2) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (262144 * Λ) * ((((4 * d + 5) ^ d : ℕ) : ℝ≥0∞) *
          ∫⁻ x in V, ENNReal.ofReal (v x ^ 2)) := by gcongr; exact hover
    _ = _ := by rw [mul_assoc]

/-! ## The dyadic sum over the shells -/

/-- The constant `786432 Λ (4d + 5)^d` of the weighted Caccioppoli inequality: three times the
constant of one shell (`weighted_caccioppoli_shell`), since every point lies in at most three of
the shells `U_r \ U_{5r}`, `r = 2^{-k} diam U`. It depends only on `d` and `Λ`. -/
def weightedCaccioppoliConstant (d : ℕ) (Λ : ℝ) : ℝ := 786432 * Λ * (4 * d + 5) ^ d

theorem weightedCaccioppoliConstant_nonneg (d : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    0 ≤ weightedCaccioppoliConstant d Λ := by
  unfold weightedCaccioppoliConstant
  have : 0 ≤ Λ := by linarith
  positivity

/-- **The weighted Caccioppoli inequality on `U_ε`** (Step 2 of the proof of Proposition 6.19,
AKM 17030-17040). For a bounded open `U`, `d ≥ 1`, `ε > 0`, `v ∈ H¹(U)` with weak gradient `g` and
`∇·(b g) = 0` weakly in `U`, the sum of `weighted_caccioppoli_shell` over the radii
`r = 2^{-k} diam U ≥ ε/4` gives `∫_{U_ε} |g|² dist(·, Uᶜ)² ≤ C(d, Λ) ∫_U v²`. -/
theorem weighted_caccioppoli_interior {Λ : ℝ} (hΛ : 1 ≤ Λ) (b : CoefficientField d Λ)
    (hd : 1 ≤ d) {U : Set (Vec d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    {v : Vec d → ℝ} {g : Vec d → Vec d} (hv : H1 U v g)
    (hdiv : HasWeakDivergence U (fun x => (b x).mulVec (g x)) (fun _ => 0)) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ x in {x | x ∈ U ∧ ε < Metric.infDist x Uᶜ},
        ENNReal.ofReal (euclideanSq (g x) * Metric.infDist x Uᶜ ^ 2) ≤
      ENNReal.ofReal (weightedCaccioppoliConstant d Λ) * ∫⁻ x in U, ENNReal.ofReal (v x ^ 2) := by
  classical
  have hU : MeasurableSet U := hUo.measurableSet
  set D := Metric.diam U with hDdef
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  set r : ℕ → ℝ := fun k => D / 2 ^ k with hrdef
  have hr0 : ∀ k, 0 ≤ r k := fun k => by positivity
  have hrsucc : ∀ k, r k = 2 * r (k + 1) := fun k => by
    simp only [hrdef, pow_succ]
    field_simp
  -- the radii `r ≥ ε/4`
  set K : Set ℕ := {k | ε / 4 ≤ r k} with hKdef
  -- every `x ∈ U_ε` lies in a shell `U_{2r} \ U_{4r}` with `r = 2^{-k} diam U ≥ ε/4`
  have hcover : {x | x ∈ U ∧ ε < Metric.infDist x Uᶜ} ⊆
      ⋃ k : K, boundaryShell U (2 * r k) (4 * r k) := by
    rintro x ⟨hxU, hεx⟩
    set δ := Metric.infDist x Uᶜ with hδdef
    have hδ0 : 0 < δ := hε.trans hεx
    have hex : ∃ k, 2 * r k < δ := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * D / δ) (by norm_num : (1 : ℝ) < 2)
      refine ⟨k, ?_⟩
      have h2 : (0 : ℝ) < 2 ^ k := by positivity
      rw [div_lt_iff₀ hδ0] at hk
      show 2 * (D / 2 ^ k) < δ
      rw [mul_div_assoc', div_lt_iff₀ h2]
      linarith
    set k := Nat.find hex with hkdef
    have h1 : 2 * r k < δ := Nat.find_spec hex
    have h2 : δ ≤ 4 * r k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · have hδD : δ ≤ D := wcac_infDist_le_diam hd hUb x
        rw [hk0]
        simp only [hrdef, pow_zero, div_one]
        linarith
      · have hmin := Nat.find_min hex (Nat.sub_lt hkpos one_pos)
        push Not at hmin
        have e := hrsucc (k - 1)
        rw [Nat.sub_add_cancel hkpos] at e
        rw [← hkdef] at hmin
        linarith
    have hK : k ∈ K := by
      show ε / 4 ≤ r k
      linarith
    exact Set.mem_iUnion.2 ⟨⟨k, hK⟩, hxU, h1, h2⟩
  -- each point lies in at most three of the shells `U_r \ U_{5r}`
  have hthree : ∀ y : Vec d, ∑' k : ℕ, (boundaryShell U (r k) (5 * r k)).indicator
      (fun x => ENNReal.ofReal (v x ^ 2)) y ≤ 3 * ENNReal.ofReal (v y ^ 2) := by
    intro y
    by_cases hy : ∃ k, y ∈ boundaryShell U (r k) (5 * r k)
    · have hex : ∃ k, r k < Metric.infDist y Uᶜ := by
        obtain ⟨k, hk⟩ := hy
        exact ⟨k, hk.2.1⟩
      set k₀ := Nat.find hex with hk₀def
      have hk₀ : r k₀ < Metric.infDist y Uᶜ := Nat.find_spec hex
      have hsupp : ∀ k ∉ Finset.Icc k₀ (k₀ + 2), (boundaryShell U (r k) (5 * r k)).indicator
          (fun x => ENNReal.ofReal (v x ^ 2)) y = 0 := by
        intro k hk
        refine Set.indicator_of_notMem (fun hyk => hk ?_) _
        have hlo : k₀ ≤ k := Nat.find_min' hex hyk.2.1
        refine Finset.mem_Icc.2 ⟨hlo, ?_⟩
        by_contra hhi
        push Not at hhi
        -- `r k ≤ r k₀ / 8`, against `dist(y, Uᶜ) ≤ 5 r k` and `r k₀ < dist(y, Uᶜ)`
        have h8 : 8 * r k ≤ r k₀ := by
          have hpow : (2 : ℝ) ^ k₀ * 8 ≤ 2 ^ k := by
            calc (2 : ℝ) ^ k₀ * 8 = 2 ^ (k₀ + 3) := by rw [pow_add]; norm_num
              _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
          show 8 * (D / 2 ^ k) ≤ D / 2 ^ k₀
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have h5 := hyk.2.2
        have hpos : 0 < Metric.infDist y Uᶜ := lt_of_le_of_lt (hr0 k) hyk.2.1
        linarith
      rw [tsum_eq_sum hsupp]
      calc ∑ k ∈ Finset.Icc k₀ (k₀ + 2), (boundaryShell U (r k) (5 * r k)).indicator
            (fun x => ENNReal.ofReal (v x ^ 2)) y
          ≤ ∑ _k ∈ Finset.Icc k₀ (k₀ + 2), ENNReal.ofReal (v y ^ 2) :=
            Finset.sum_le_sum fun k _ => Set.indicator_le_self' (fun _ _ => zero_le) y
        _ = 3 * ENNReal.ofReal (v y ^ 2) := by
            rw [Finset.sum_const, Nat.card_Icc, show k₀ + 2 + 1 - k₀ = 3 by omega, nsmul_eq_mul]
            norm_num
    · push Not at hy
      simp [Set.indicator_of_notMem (hy _)]
  have hmeasv : AEMeasurable (fun x => ENNReal.ofReal (v x ^ 2)) (volume.restrict U) :=
    (hv.1.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
  have hoverlap : ∑' k : K, ∫⁻ x in boundaryShell U (r k) (5 * r k), ENNReal.ofReal (v x ^ 2) ≤
      3 * ∫⁻ x in U, ENNReal.ofReal (v x ^ 2) := by
    calc ∑' k : K, ∫⁻ x in boundaryShell U (r k) (5 * r k), ENNReal.ofReal (v x ^ 2)
        ≤ ∑' k : ℕ, ∫⁻ x in boundaryShell U (r k) (5 * r k), ENNReal.ofReal (v x ^ 2) :=
          ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
            (fun k => ∫⁻ x in boundaryShell U (r k) (5 * r k), ENNReal.ofReal (v x ^ 2))
      _ = ∑' k : ℕ, ∫⁻ x in U, (boundaryShell U (r k) (5 * r k)).indicator
            (fun x => ENNReal.ofReal (v x ^ 2)) x := by
          congr 1
          funext k
          exact (wcac_lintegral_indicator (measurableSet_boundaryShell hU _ _)
            (fun x hx => hx.1) _).symm
      _ = ∫⁻ x in U, ∑' k : ℕ, (boundaryShell U (r k) (5 * r k)).indicator
            (fun x => ENNReal.ofReal (v x ^ 2)) x :=
          (lintegral_tsum fun k => hmeasv.indicator (measurableSet_boundaryShell hU _ _)).symm
      _ ≤ ∫⁻ x in U, 3 * ENNReal.ofReal (v x ^ 2) := lintegral_mono hthree
      _ = 3 * ∫⁻ x in U, ENNReal.ofReal (v x ^ 2) := lintegral_const_mul' _ _ (by norm_num)
  have hconst : ENNReal.ofReal (weightedCaccioppoliConstant d Λ) =
      ENNReal.ofReal (262144 * Λ) * (((4 * d + 5) ^ d : ℕ) : ℝ≥0∞) * 3 := by
    have hΛ0 : 0 ≤ 262144 * Λ := by linarith
    rw [show weightedCaccioppoliConstant d Λ = 262144 * Λ * (((4 * d + 5) ^ d : ℕ) : ℝ) * 3 by
      unfold weightedCaccioppoliConstant; push_cast; ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hΛ0, ENNReal.ofReal_natCast]
    norm_num
  calc ∫⁻ x in {x | x ∈ U ∧ ε < Metric.infDist x Uᶜ},
        ENNReal.ofReal (euclideanSq (g x) * Metric.infDist x Uᶜ ^ 2)
      ≤ ∫⁻ x in ⋃ k : K, boundaryShell U (2 * r k) (4 * r k),
          ENNReal.ofReal (euclideanSq (g x) * Metric.infDist x Uᶜ ^ 2) := lintegral_mono_set hcover
    _ ≤ ∑' k : K, ∫⁻ x in boundaryShell U (2 * r k) (4 * r k),
          ENNReal.ofReal (euclideanSq (g x) * Metric.infDist x Uᶜ ^ 2) := lintegral_iUnion_le _ _
    _ ≤ ∑' k : K, ENNReal.ofReal (262144 * Λ) * (((4 * d + 5) ^ d : ℕ) : ℝ≥0∞) *
          ∫⁻ x in boundaryShell U (r k) (5 * r k), ENNReal.ofReal (v x ^ 2) :=
        ENNReal.tsum_le_tsum fun k => by
          have hrk : 0 < r k := lt_of_lt_of_le (by linarith) k.2
          exact weighted_caccioppoli_shell hΛ b hU hv hdiv hrk
    _ = ENNReal.ofReal (262144 * Λ) * (((4 * d + 5) ^ d : ℕ) : ℝ≥0∞) *
          ∑' k : K, ∫⁻ x in boundaryShell U (r k) (5 * r k), ENNReal.ofReal (v x ^ 2) :=
        ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (262144 * Λ) * (((4 * d + 5) ^ d : ℕ) : ℝ≥0∞) *
          (3 * ∫⁻ x in U, ENNReal.ofReal (v x ^ 2)) := by gcongr
    _ = _ := by rw [hconst]; ring

/-! ## The weight `ρ_U^ε = ε ∨ dist(·, Uᶜ)` -/

/-- **The weighted Caccioppoli inequality for `a(·/ε)`** (Step 2 of the proof of Proposition 6.19,
AKM 17017-17053). For a bounded open `U`, `d ≥ 1`, `ε > 0`, `v ∈ H¹(U)` with weak gradient `gv` and
`∇·(a(·/ε) gv) = 0` weakly in `U`, and the weight `ρ = ε ∨ dist(·, Uᶜ)` of (6.58):
`|gv|² ρ²` is integrable on `U` and `∫_U |gv|² ρ² ≤ C(d, Λ) ∫_U v² + ε² ∫_U |gv|²`. As printed, the
integral over `U_ε`, where `ρ = dist(·, Uᶜ)`, is bounded by `weighted_caccioppoli_interior`, and on
`U \ U_ε` the weight is `ρ = ε`. -/
theorem weighted_caccioppoli_rescaled {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) {v : Vec d → ℝ} {gv : Vec d → Vec d} (hv : H1 U v gv)
    (hdiv : HasWeakDivergence U (fun x => (a (ε⁻¹ • x)).mulVec (gv x)) (fun _ => 0)) :
    Integrable (fun x => euclideanSq (gv x) * (max ε (Metric.infDist x Uᶜ)) ^ 2)
        (volume.restrict U) ∧
      ∫ x in U, euclideanSq (gv x) * (max ε (Metric.infDist x Uᶜ)) ^ 2 ≤
        weightedCaccioppoliConstant d Λ * (∫ x in U, v x ^ 2) +
          ε ^ 2 * ∫ x in U, euclideanSq (gv x) := by
  set A : Set (Vec d) := {x | ε < Metric.infDist x Uᶜ} with hAdef
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const (Metric.continuous_infDist_pt (Uᶜ : Set (Vec d))).measurable
  have hU : MeasurableSet U := hUo.measurableSet
  set G : Vec d → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (euclideanSq (gv x) * (max ε (Metric.infDist x Uᶜ)) ^ 2) with hGdef
  -- on `U_ε`: `ρ = dist(·, Uᶜ)`
  have hin : ∫⁻ x in A ∩ U, G x ≤
      ENNReal.ofReal (weightedCaccioppoliConstant d Λ) * ∫⁻ x in U, ENNReal.ofReal (v x ^ 2) := by
    have e : A ∩ U = {x | x ∈ U ∧ ε < Metric.infDist x Uᶜ} := by
      ext x
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    have hpt : ∀ x ∈ A ∩ U, G x =
        ENNReal.ofReal (euclideanSq (gv x) * Metric.infDist x Uᶜ ^ 2) := fun x hx => by
      have h : ε < Metric.infDist x Uᶜ := hx.1
      simp only [hGdef, max_eq_right h.le]
    calc ∫⁻ x in A ∩ U, G x
        ≤ ∫⁻ x in A ∩ U, ENNReal.ofReal (euclideanSq (gv x) * Metric.infDist x Uᶜ ^ 2) :=
          setLIntegral_mono' (hA.inter hU) fun x hx => (hpt x hx).le
      _ ≤ _ := by
          rw [e]
          exact weighted_caccioppoli_interior hΛ (rescaledCoefficientField a hε.ne') hd hUo hUb hv
            hdiv hε
  -- on `U \ U_ε`: `ρ = ε`
  have hout : ∫⁻ x in Aᶜ ∩ U, G x ≤
      ENNReal.ofReal (ε ^ 2) * ∫⁻ x in U, ENNReal.ofReal (euclideanSq (gv x)) := by
    have hpt : ∀ x ∈ Aᶜ ∩ U, G x ≤ ENNReal.ofReal (ε ^ 2) * ENNReal.ofReal (euclideanSq (gv x)) :=
      fun x hx => by
        have hx' : Metric.infDist x Uᶜ ≤ ε := not_lt.1 (show ¬ (ε < Metric.infDist x Uᶜ) from hx.1)
        simp only [hGdef, max_eq_left hx']
        rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
    calc ∫⁻ x in Aᶜ ∩ U, G x
        ≤ ∫⁻ x in Aᶜ ∩ U, ENNReal.ofReal (ε ^ 2) * ENNReal.ofReal (euclideanSq (gv x)) :=
          setLIntegral_mono' (hA.compl.inter hU) hpt
      _ = ENNReal.ofReal (ε ^ 2) * ∫⁻ x in Aᶜ ∩ U, ENNReal.ofReal (euclideanSq (gv x)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr; exact Set.inter_subset_right
  have hsplit : ∫⁻ x in U, G x = (∫⁻ x in A ∩ U, G x) + ∫⁻ x in Aᶜ ∩ U, G x := by
    rw [← lintegral_add_compl (μ := volume.restrict U) G hA, Measure.restrict_restrict hA,
      Measure.restrict_restrict hA.compl]
  have hgi : Integrable (fun x => euclideanSq (gv x)) (volume.restrict U) :=
    integrable_euclideanSq_of_memLp hv.2.1
  have hvi : Integrable (fun y => v y ^ 2) (volume.restrict U) := hv.1.integrable_sq
  have hIv : ∫⁻ y in U, ENNReal.ofReal (v y ^ 2) = ENNReal.ofReal (∫ y in U, v y ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hvi (Filter.Eventually.of_forall fun y => sq_nonneg _)).symm
  have hIg : ∫⁻ y in U, ENNReal.ofReal (euclideanSq (gv y)) =
      ENNReal.ofReal (∫ y in U, euclideanSq (gv y)) :=
    (ofReal_integral_eq_lintegral_ofReal hgi
      (Filter.Eventually.of_forall fun y => euclideanSq_nonneg _)).symm
  have hC := weightedCaccioppoliConstant_nonneg d hΛ
  have hv0 : 0 ≤ ∫ y in U, v y ^ 2 := integral_nonneg fun y => sq_nonneg _
  have hg0 : 0 ≤ ∫ y in U, euclideanSq (gv y) := integral_nonneg fun y => euclideanSq_nonneg _
  have htot : ∫⁻ x in U, G x ≤ ENNReal.ofReal (weightedCaccioppoliConstant d Λ *
      (∫ x in U, v x ^ 2) + ε ^ 2 * ∫ x in U, euclideanSq (gv x)) := by
    rw [hsplit, ENNReal.ofReal_add (mul_nonneg hC hv0) (mul_nonneg (sq_nonneg _) hg0),
      ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (sq_nonneg _), ← hIv, ← hIg]
    exact add_le_add hin hout
  have hnn : ∀ x, 0 ≤ euclideanSq (gv x) * (max ε (Metric.infDist x Uᶜ)) ^ 2 := fun x =>
    mul_nonneg (euclideanSq_nonneg _) (sq_nonneg _)
  have hmeas : AEStronglyMeasurable
      (fun x => euclideanSq (gv x) * (max ε (Metric.infDist x Uᶜ)) ^ 2) (volume.restrict U) :=
    hgi.aestronglyMeasurable.mul
      ((continuous_const.max (Metric.continuous_infDist_pt Uᶜ)).pow 2).aestronglyMeasurable
  have hint : Integrable (fun x => euclideanSq (gv x) * (max ε (Metric.infDist x Uᶜ)) ^ 2)
      (volume.restrict U) :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnn)).2
      (lt_of_le_of_lt htot ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)] at htot
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hC hv0)
    (mul_nonneg (sq_nonneg _) hg0))).1 htot

end QSH
