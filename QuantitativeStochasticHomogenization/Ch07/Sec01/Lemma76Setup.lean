import QuantitativeStochasticHomogenization.Ch07.Sec01.Statements
import QuantitativeStochasticHomogenization.AppC.InteriorCaccioppoli
import QuantitativeStochasticHomogenization.AppC.InteriorMeyers
import QuantitativeStochasticHomogenization.AppC.GehringBallEstimates
import QuantitativeStochasticHomogenization.Ch03.Sec02.Lemma34
import QuantitativeStochasticHomogenization.Ch03.Sec03.ExcessIteration
import QuantitativeStochasticHomogenization.Ch01.Sec05.HarmonicInterior
import QuantitativeStochasticHomogenization.Ch03.Sec01.HalfBallMeyers
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallScaling
import QuantitativeStochasticHomogenization.Ch01.Sec05.ConvexBoundaryDensity
import QuantitativeStochasticHomogenization.Ch01.Sec05.SmoothCutoff
import PDEFoundation.Sobolev.Inequalities.ConvexPoincareL2

/-!
# Lemma 7.6, Steps 1-2: the function `f`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 7.1, Lemma 7.6, Steps 1 and 2.

For a scale function `ρ`, a function `u` with weak gradient `g` on `B_1` and `x ∈ B_{7/8}`, the
function of Step 1 is
`f(x) = max_{r ∈ [ρ(x) ∧ 1/8, 1/8]} r⁻¹ ‖u - (u)_{B_r(x)}‖_{L̲²(B_r(x))} + ‖∇u‖_{L̲²(B_1)}`
(`lemma76F`). The ranges are those of the corrected plan: the radii are at most `1/8`, so that
`B_r(x) ⊆ B_1` for `x ∈ B_{7/8}`; the radii above `1/8` of the print are covered by the additive
term `‖∇u‖_{L̲²(B_1)}` in (7.20) and (7.21). The function does not depend on the ball `B_{1/4}(z)`
on which Lemma 7.2 is applied.

* `lemma76F_aestronglyMeasurable`: `f` is measurable on `B_{7/8}` (the supremum over `r` is a
  supremum over rational radii, by the continuity in `r`);
* `lemma76F_le_poincare`: the Poincaré bound `f(x) ≤ C (ρ(x) ∧ 1/8)^{-d/2} ‖∇u‖_{L̲²(B_1)}`, so `f`
  is bounded on every set where `ρ` is bounded below;
* `coarsenedMaximalFunction_le_lemma76F` (7.20): `M_ρ(1_{B_1}|∇u|²)(x) ≤ C f(x)² + C M_ρ(1_{B_1}|F|²)(x)`;
* `lemma76F_le_mul_lemma76F` (7.21): if `ρ(x) ≥ 4r`, then `sup_{B_r(x)} f ≤ C inf_{B_r(x)} f`, and
  `lemma76F_le_mul_scalarRms` gives `sup_{B_r(x)} f ≤ C ‖f‖_{L̲²(B_r(x))}`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Poincaré on balls, every dimension -/

private theorem pdeBall_eq_ball (y : Vec d) {R : ℝ} (hR : 0 < R) :
    PDE.euclideanBall y R = ball y R := by
  ext x
  exact PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hR

/-- The Poincaré inequality on a ball for every `d` (unnormalized), constant `2^{d+1} R`. -/
theorem ballPoincare_sqrt_integral (y : Vec d) {R : ℝ} (hR : 0 < R) {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hu : MemLp u 2 (volume.restrict (ball y R)))
    (hg : MemLp g 2 (volume.restrict (ball y R))) (h : HasWeakGradient (ball y R) u g) :
    Real.sqrt (∫ x in ball y R, |u x - ⨍ z in ball y R, u z ∂volume| ^ 2 ∂volume) ≤
      (2 ^ d * 2) * R * Real.sqrt (∫ x in ball y R, euclideanSq (g x) ∂volume) := by
  rw [← pdeBall_eq_ball y hR] at hu hg h ⊢
  let v : PDE.H1Function (PDE.euclideanBall y R) :=
    { toFun := u
      grad := g
      memL2 := hu
      gradMemL2 := fun i => hg.continuousLinearMap_comp (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)
      hasWeakGradient := fun i φ hφ hc hs => (h i).2.2 φ ⟨hφ, hc, hs⟩ }
  have hp := PDE.centeredPoincare_sq_on_boundedConvexDomain
    (PDE.isOpenBoundedConvexDomain_euclideanBall y hR)
    (PDE.hasEuclideanDiameterLE_euclideanBall y hR)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR.le)
    ⟨y, PDE.center_mem_euclideanBall y hR⟩ v
  have hs := Real.sqrt_le_sqrt hp
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ d)
      (mul_nonneg (by norm_num) hR.le))] at hs
  simpa only [v, PDE.integralAverage, PDE.vecNormSq, PDE.vecDot, euclideanSq, dot, sq_abs,
    mul_assoc, setAverage_eq, measureReal_def, smul_eq_mul] using hs

/-- The normalized Poincaré inequality on a ball: `‖u - (u)_{B_R(y)}‖_{L̲²} ≤ 2^{d+1} R ‖∇u‖_{L̲²}`. -/
theorem scalarRms_sub_average_le_vectorRms (y : Vec d) {R : ℝ} (hR : 0 < R) {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hu : MemLp u 2 (volume.restrict (ball y R)))
    (hg : MemLp g 2 (volume.restrict (ball y R))) (h : HasWeakGradient (ball y R) u g) :
    scalarRms volume (ball y R) (fun x => u x - ⨍ z in ball y R, u z) ≤
      (2 ^ d * 2) * R * vectorRms volume (ball y R) g := by
  have hp := ballPoincare_sqrt_integral y hR hu hg h
  obtain ⟨m, hm⟩ : ∃ m, m = ⨍ z in ball y R, u z := ⟨_, rfl⟩
  rw [← hm] at hp ⊢
  simp only [sq_abs] at hp
  have hV : 0 ≤ (volume.real (ball y R))⁻¹ := inv_nonneg.2 measureReal_nonneg
  unfold scalarRms vectorRms
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, Real.sqrt_mul hV, Real.sqrt_mul hV]
  calc Real.sqrt (volume.real (ball y R))⁻¹ * Real.sqrt (∫ x in ball y R, (u x - m) ^ 2)
      ≤ Real.sqrt (volume.real (ball y R))⁻¹ * ((2 ^ d * 2) * R *
          Real.sqrt (∫ x in ball y R, euclideanSq (g x))) :=
        mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)
    _ = _ := by ring

theorem volume_real_ball_eq_pow_mul (x : Vec d) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = r ^ d * volume.real (ball (0 : Vec d) 1) := by
  rw [measureReal_def, measureReal_def, volume_ball_eq_zero_center x r]
  have h := volume_ball_mul (0 : Vec d) hr one_pos
  rw [mul_one] at h
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

theorem scalarRms_euclideanNorm_eq_vectorRms (U : Set (Vec d)) (G : Vec d → Vec d) :
    scalarRms volume U (fun x => euclideanNorm (G x)) = vectorRms volume U G := by
  simp [scalarRms, vectorRms, euclideanNorm, Real.sq_sqrt (euclideanSq_nonneg' _)]

/-- The normalized `L²` norm of `∇u` on a ball `B_r(x) ⊆ B_1` is at most `r^{-d/2}` times that on
`B_1`. -/
theorem vectorRms_ball_le_of_subset_unit {x : Vec d} {r : ℝ} (hr : 0 < r) (hsub : ball x r ⊆ ball (0 : Vec d) 1)
    {g : Vec d → Vec d} (hg : MemLp g 2 (volume.restrict (ball (0 : Vec d) 1))) :
    vectorRms volume (ball x r) g ≤ (Real.sqrt (r ^ d))⁻¹ * vectorRms volume (ball 0 1) g := by
  have hcomp : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball (0 : Vec d) 1)) := fun i =>
    hg.continuousLinearMap_comp (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)
  have hmem := memLp_euclideanNorm_of_coord hcomp
  rw [← scalarRms_euclideanNorm_eq_vectorRms, ← scalarRms_euclideanNorm_eq_vectorRms]
  have hkap : volume.real (ball (0 : Vec d) 1) ≤ (r ^ d)⁻¹ * volume.real (ball x r) := by
    rw [volume_real_ball_eq_pow_mul x hr, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have h := scalarRms_le_sqrt_mul_of_subset hsub (volume_ball_ne_zero' x hr)
    (volume_ball_ne_top' _ _) hkap (by positivity) hmem.integrable_sq
  rwa [Real.sqrt_inv] at h

/-! ## The function of Step 1 -/

/-- `r⁻¹ ‖u - (u)_{B_r(x)}‖_{L̲²(B_r(x))}`. -/
def scaledOscillation (u : Vec d → ℝ) (x : Vec d) (r : ℝ) : ℝ :=
  r⁻¹ * scalarRms volume (ball x r) (fun y => u y - ⨍ z in ball x r, u z)

/-- **The function `f` of Step 1 of Lemma 7.6** (corrected ranges):
`f(x) = max_{r ∈ [ρ(x) ∧ 1/8, 1/8]} r⁻¹ ‖u - (u)_{B_r(x)}‖_{L̲²(B_r(x))} + ‖∇u‖_{L̲²(B_1)}`. It is
meaningful for `x ∈ B_{7/8}` (so that `B_r(x) ⊆ B_1`) and `ρ(x) > 0`. -/
def lemma76F (ρ : Vec d → ℝ) (u : Vec d → ℝ) (g : Vec d → Vec d) (x : Vec d) : ℝ :=
  (⨆ r : Set.Icc (min (ρ x) (1 / 8)) (1 / 8), scaledOscillation u x r) +
    vectorRms volume (ball 0 1) g

theorem scaledOscillation_nonneg (u : Vec d → ℝ) (x : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ scaledOscillation u x r :=
  mul_nonneg (inv_nonneg.2 hr) (Real.sqrt_nonneg _)

theorem vectorRms_nonneg (U : Set (Vec d)) (g : Vec d → Vec d) : 0 ≤ vectorRms volume U g :=
  Real.sqrt_nonneg _

theorem ball_subset_ball_one {x : Vec d} {r : ℝ} (hx : euclideanNorm x < 7 / 8) (hr : r ≤ 1 / 8) :
    ball x r ⊆ ball (0 : Vec d) 1 := by
  intro y hy
  have hy' : euclideanNorm (y - x) < r := hy
  show euclideanNorm (y - 0) < 1
  rw [sub_zero]
  calc euclideanNorm y = euclideanNorm ((y - x) + x) := by rw [sub_add_cancel]
    _ ≤ euclideanNorm (y - x) + euclideanNorm x := euclideanNorm_add_le' _ _
    _ < 1 := by linarith

/-- **Poincaré on each ball**: `r⁻¹ ‖u - (u)_{B_r(x)}‖_{L̲²(B_r(x))} ≤ C r^{-d/2} ‖∇u‖_{L̲²(B_1)}`
for `B_r(x) ⊆ B_1`, `C = 2^{d+1}`. -/
theorem scaledOscillation_le_poincare {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hH : H1 (ball (0 : Vec d) 1) u g) {x : Vec d} {r : ℝ} (hr : 0 < r)
    (hsub : ball x r ⊆ ball (0 : Vec d) 1) :
    scaledOscillation u x r ≤
      (2 ^ d * 2) * ((Real.sqrt (r ^ d))⁻¹ * vectorRms volume (ball 0 1) g) := by
  have hmono : volume.restrict (ball x r) ≤ volume.restrict (ball (0 : Vec d) 1) :=
    Measure.restrict_mono hsub le_rfl
  have hP := scalarRms_sub_average_le_vectorRms x hr (hH.1.mono_measure hmono)
    (hH.2.1.mono_measure hmono) (HasWeakGradient.mono hsub hH.2.2)
  unfold scaledOscillation
  calc r⁻¹ * scalarRms volume (ball x r) (fun y => u y - ⨍ z in ball x r, u z)
      ≤ r⁻¹ * ((2 ^ d * 2) * r * vectorRms volume (ball x r) g) :=
        mul_le_mul_of_nonneg_left hP (inv_nonneg.2 hr.le)
    _ = (2 ^ d * 2) * vectorRms volume (ball x r) g := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (vectorRms_ball_le_of_subset_unit hr hsub hH.2.1) (by positivity)

theorem bddAbove_scaledOscillation {ρ : Vec d → ℝ} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hH : H1 (ball (0 : Vec d) 1) u g) {x : Vec d} (hx : euclideanNorm x < 7 / 8)
    (hρ : 0 < ρ x) :
    BddAbove (Set.range fun r : Set.Icc (min (ρ x) (1 / 8)) (1 / 8) => scaledOscillation u x r) := by
  have ha : 0 < min (ρ x) (1 / 8) := lt_min hρ (by norm_num)
  refine ⟨(2 ^ d * 2) * ((Real.sqrt (min (ρ x) (1 / 8) ^ d))⁻¹ * vectorRms volume (ball 0 1) g), ?_⟩
  rintro _ ⟨⟨r, hr1, hr2⟩, rfl⟩
  have hr0 : 0 < r := lt_of_lt_of_le ha hr1
  refine (scaledOscillation_le_poincare hH hr0 (ball_subset_ball_one hx hr2)).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (vectorRms_nonneg _ _))
    (by positivity)
  exact inv_anti₀ (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_le_sqrt (pow_le_pow_left₀ ha.le hr1 d))

theorem scaledOscillation_add_le_lemma76F {ρ : Vec d → ℝ} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hH : H1 (ball (0 : Vec d) 1) u g) {x : Vec d} (hx : euclideanNorm x < 7 / 8)
    (hρ : 0 < ρ x) {r : ℝ} (hr1 : min (ρ x) (1 / 8) ≤ r) (hr2 : r ≤ 1 / 8) :
    scaledOscillation u x r + vectorRms volume (ball 0 1) g ≤ lemma76F ρ u g x :=
  add_le_add_left (le_ciSup (bddAbove_scaledOscillation hH hx hρ) (⟨r, hr1, hr2⟩ :
    Set.Icc (min (ρ x) (1 / 8)) (1 / 8))) _

theorem vectorRms_le_lemma76F {ρ : Vec d → ℝ} {u : Vec d → ℝ} {g : Vec d → Vec d} {x : Vec d}
    (hρ : 0 < ρ x) : vectorRms volume (ball 0 1) g ≤ lemma76F ρ u g x := by
  refine le_add_of_nonneg_left (Real.iSup_nonneg fun r : Set.Icc (min (ρ x) (1 / 8)) (1 / 8) => ?_)
  exact scaledOscillation_nonneg u x (lt_of_lt_of_le (lt_min hρ (by norm_num)) r.2.1).le

theorem lemma76F_le_of_forall {ρ : Vec d → ℝ} {u : Vec d → ℝ} {g : Vec d → Vec d} {x : Vec d}
    {c : ℝ} (h : ∀ r : ℝ, min (ρ x) (1 / 8) ≤ r → r ≤ 1 / 8 → scaledOscillation u x r ≤ c) :
    lemma76F ρ u g x ≤ c + vectorRms volume (ball 0 1) g := by
  have : Nonempty (Set.Icc (min (ρ x) (1 / 8)) (1 / 8)) :=
    ⟨⟨1 / 8, min_le_right _ _, le_rfl⟩⟩
  exact add_le_add_left (ciSup_le fun r : Set.Icc (min (ρ x) (1 / 8)) (1 / 8) => h r.1 r.2.1 r.2.2) _

/-- **The Poincaré bound for `f`**: `f(x) ≤ C (ρ(x) ∧ 1/8)^{-d/2} ‖∇u‖_{L̲²(B_1)} + ‖∇u‖_{L̲²(B_1)}`
for `x ∈ B_{7/8}`. In particular `f` is bounded on every subset of `B_{7/8}` on which `ρ` is bounded
below. -/
theorem lemma76F_le_poincare {ρ : Vec d → ℝ} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hH : H1 (ball (0 : Vec d) 1) u g) {x : Vec d} (hx : euclideanNorm x < 7 / 8)
    (hρ : 0 < ρ x) :
    lemma76F ρ u g x ≤
      (2 ^ d * 2) * ((Real.sqrt (min (ρ x) (1 / 8) ^ d))⁻¹ * vectorRms volume (ball 0 1) g) +
        vectorRms volume (ball 0 1) g := by
  have ha : 0 < min (ρ x) (1 / 8) := lt_min hρ (by norm_num)
  refine lemma76F_le_of_forall fun r hr1 hr2 => ?_
  have hr0 : 0 < r := lt_of_lt_of_le ha hr1
  refine (scaledOscillation_le_poincare hH hr0 (ball_subset_ball_one hx hr2)).trans ?_
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (vectorRms_nonneg _ _))
    (by positivity)
  exact inv_anti₀ (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_le_sqrt (pow_le_pow_left₀ ha.le hr1 d))

/-! ## Measurability of `f` -/

theorem continuous_euclideanNorm_of_vec : Continuous (euclideanNorm : Vec d → ℝ) := by
  unfold euclideanNorm euclideanSq dot
  exact Real.continuous_sqrt.comp (by fun_prop)

theorem continuous_of_lipschitz_two {ρ : Vec d → ℝ}
    (h : ∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) : Continuous ρ := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h1 : Filter.Tendsto (fun y : Vec d => 2 * euclideanNorm (y - x)) (nhds x) (nhds 0) := by
    have := ((continuous_euclideanNorm_of_vec.comp (continuous_id.sub (continuous_const (y := x)))).const_mul
      (2 : ℝ)).tendsto x
    simpa [euclideanNorm, euclideanSq, dot] using this
  have h2 : Filter.Tendsto (fun y : Vec d => ρ y - ρ x) (nhds x) (nhds 0) := by
    refine squeeze_zero_norm (fun y => ?_) h1
    rw [Real.norm_eq_abs]
    exact h y x
  exact tendsto_sub_nhds_zero_iff.1 h2

/-- A Euclidean sphere is a null set. -/
theorem volume_sphere_eq_zero (x : Vec d) {r : ℝ} (hr : 0 < r) :
    volume {y : Vec d | euclideanNorm (y - x) = r} = 0 := by
  set S := {y : Vec d | euclideanNorm (y - x) = r} with hSdef
  have hSm : MeasurableSet S :=
    measurableSet_eq_fun (continuous_euclideanNorm_of_vec.comp
      (continuous_id.sub continuous_const)).measurable measurable_const
  have hSsub : S ⊆ ball x (2 * r) := fun y hy => by
    show euclideanNorm (y - x) < 2 * r
    rw [show euclideanNorm (y - x) = r from hy]
    linarith
  have hSt : volume S ≠ ⊤ := ne_top_of_le_ne_top (volume_ball_ne_top' x (2 * r)) (measure_mono hSsub)
  have hdisj : Disjoint (ball x r) S := Set.disjoint_left.2 fun y hy hyS =>
    (ne_of_lt (show euclideanNorm (y - x) < r from hy)) (show euclideanNorm (y - x) = r from hyS)
  have hbound : ∀ ε : ℝ, 0 < ε →
      volume.real S ≤ r ^ d * volume.real (ball (0 : Vec d) 1) * ((1 + ε) ^ d - 1) := by
    intro ε hε
    have hr' : 0 < r * (1 + ε) := by positivity
    have h1 : volume.real (ball x r) + volume.real S = volume.real (ball x r ∪ S) :=
      (measureReal_union hdisj hSm (volume_ball_ne_top' x r) hSt).symm
    have hsub : ball x r ∪ S ⊆ ball x (r * (1 + ε)) := by
      refine Set.union_subset (fun y hy => ?_) (fun y hy => ?_)
      · show euclideanNorm (y - x) < r * (1 + ε)
        have : euclideanNorm (y - x) < r := hy
        nlinarith
      · show euclideanNorm (y - x) < r * (1 + ε)
        rw [show euclideanNorm (y - x) = r from hy]
        nlinarith
    have h2 : volume.real (ball x r ∪ S) ≤ volume.real (ball x (r * (1 + ε))) :=
      measureReal_mono hsub (volume_ball_ne_top' x _)
    rw [volume_real_ball_eq_pow_mul x hr, volume_real_ball_eq_pow_mul x hr', mul_pow] at *
    nlinarith
  have hlim : Filter.Tendsto (fun ε : ℝ => r ^ d * volume.real (ball (0 : Vec d) 1) *
      ((1 + ε) ^ d - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Continuous fun ε : ℝ => r ^ d * volume.real (ball (0 : Vec d) 1) *
        ((1 + ε) ^ d - 1) := by fun_prop
    have := (hc.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  have h0 : volume.real S ≤ 0 :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hbound ε hε)
  have h00 : volume.real S = 0 := le_antisymm h0 measureReal_nonneg
  exact (measureReal_eq_zero_iff hSt).1 h00

/-- Continuity in the radius of `∫_{B_r(x)} Ψ_r` by dominated convergence (spheres are null). -/
theorem continuousAt_setIntegral_ball {x : Vec d} {r₀ : ℝ} (hr₀ : 0 < r₀) {Ψ : ℝ → Vec d → ℝ}
    {B : Vec d → ℝ} (hmeas : ∀ r, AEStronglyMeasurable (Ψ r) volume)
    (hcont : ∀ y, ContinuousAt (fun r => Ψ r y) r₀)
    (hbound : ∀ᶠ r in nhds r₀, ∀ y, ‖Ψ r y‖ ≤ B y) (hB : IntegrableOn B (ball x (r₀ + 1))) :
    ContinuousAt (fun r => ∫ y in ball x r, Ψ r y) r₀ := by
  have e : (fun r => ∫ y in ball x r, Ψ r y) = fun r => ∫ y, (ball x r).indicator (Ψ r) y :=
    funext fun r => (integral_indicator (measurableSet_ball' x r)).symm
  rw [e]
  refine continuousAt_of_dominated (bound := (ball x (r₀ + 1)).indicator B) ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun r => (hmeas r).indicator (measurableSet_ball' x r)
  · filter_upwards [hbound, Ioo_mem_nhds (by linarith : r₀ - 1 < r₀)
      (by linarith : r₀ < r₀ + 1)] with r hr hr1
    refine Filter.Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ ball x r
    · have hy1 : y ∈ ball x (r₀ + 1) :=
        lt_trans (show euclideanNorm (y - x) < r from hy) hr1.2
      rw [indicator_of_mem hy, indicator_of_mem hy1]
      exact hr y
    · rw [indicator_of_notMem hy, norm_zero]
      by_cases hy1 : y ∈ ball x (r₀ + 1)
      · rw [indicator_of_mem hy1]
        exact (norm_nonneg _).trans (hr y)
      · rw [indicator_of_notMem hy1]
  · exact (integrable_indicator_iff (measurableSet_ball' x _)).2 hB
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (volume_sphere_eq_zero x hr₀)] with y hy
    have hy' : euclideanNorm (y - x) ≠ r₀ := hy
    rcases lt_or_gt_of_ne hy' with hlt | hgt
    · refine (hcont y).congr ?_
      filter_upwards [Ioi_mem_nhds hlt] with r hr
      exact (indicator_of_mem (show y ∈ ball x r from hr) _).symm
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds hgt] with r hr
      have hyn : y ∉ ball x r := fun h =>
        absurd (show euclideanNorm (y - x) < r from h) (not_lt.2 (le_of_lt hr))
      exact (indicator_of_notMem hyn _).symm

/-- Continuity in the radius of the normalized oscillation, for `w ∈ L²(ℝ^d)`. -/
theorem continuousAt_scaledOscillation {w : Vec d → ℝ} (hw : MemLp w 2 volume) (x : Vec d)
    {r₀ : ℝ} (hr₀ : 0 < r₀) : ContinuousAt (scaledOscillation w x) r₀ := by
  have hV1 : 0 < volume.real (ball (0 : Vec d) 1) :=
    ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' _ _)
  have hVc : ContinuousAt (fun r => volume.real (ball x r)) r₀ := by
    have : ContinuousAt (fun r : ℝ => r ^ d * volume.real (ball (0 : Vec d) 1)) r₀ := by
      fun_prop
    exact this.congr (by
      filter_upwards [Ioi_mem_nhds hr₀] with r hr using (volume_real_ball_eq_pow_mul x hr).symm)
  have hVpos : volume.real (ball x r₀) ≠ 0 := by
    rw [volume_real_ball_eq_pow_mul x hr₀]
    positivity
  have : IsFiniteMeasure (volume.restrict (ball x (r₀ + 1))) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' _ _)
  have hwr : MemLp w 2 (volume.restrict (ball x (r₀ + 1))) := hw.restrict _
  have hI1 : ContinuousAt (fun r => ∫ y in ball x r, w y) r₀ :=
    continuousAt_setIntegral_ball hr₀ (Ψ := fun _ y => w y) (B := fun y => ‖w y‖)
      (fun _ => hw.aestronglyMeasurable) (fun y => continuousAt_const) (Filter.Eventually.of_forall fun r y => le_rfl)
      ((hwr.norm.integrable one_le_two))
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ → ℝ, ∀ r, m r =
      (volume.real (ball x r))⁻¹ * ∫ y in ball x r, w y := ⟨fun r => _, fun r => rfl⟩
  have hm : ContinuousAt m r₀ := by
    have : m = fun r => (volume.real (ball x r))⁻¹ * ∫ y in ball x r, w y := funext hmdef
    rw [this]
    exact (hVc.inv₀ hVpos).mul hI1
  have hmb : ∀ᶠ r in nhds r₀, |m r| < |m r₀| + 1 :=
    ContinuousAt.eventually_lt (continuous_abs.continuousAt.comp hm) continuousAt_const
      (by linarith)
  have hI2 : ContinuousAt (fun r => ∫ y in ball x r, (w y - m r) ^ 2) r₀ := by
    refine continuousAt_setIntegral_ball hr₀ (Ψ := fun r y => (w y - m r) ^ 2)
      (B := fun y => (‖w y‖ + (|m r₀| + 1)) ^ 2) (fun r => ?_)
      (fun y => (continuousAt_const.sub hm).pow 2) ?_
      ((hwr.norm.add (memLp_const (|m r₀| + 1))).integrable_sq)
    · exact (continuous_pow 2).comp_aestronglyMeasurable (hw.aestronglyMeasurable.sub aestronglyMeasurable_const)
    · filter_upwards [hmb] with r hr y
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (w y - m r)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have := abs_sub (w y) (m r)
      rw [Real.norm_eq_abs]
      linarith
  have e : scaledOscillation w x = fun r => r⁻¹ *
      Real.sqrt ((volume.real (ball x r))⁻¹ * ∫ y in ball x r, (w y - m r) ^ 2) := by
    funext r
    simp only [scaledOscillation, scalarRms, setAverage_eq, smul_eq_mul, hmdef]
  rw [e]
  exact (continuousAt_inv₀ hr₀.ne').mul
    (Real.continuous_sqrt.continuousAt.comp ((hVc.inv₀ hVpos).mul hI2))

theorem measurable_setIntegral_ball {q : ℝ} {Ψ : Vec d × Vec d → ℝ} (hΨ : Measurable Ψ) :
    Measurable fun x : Vec d => ∫ y in ball x q, Ψ (x, y) := by
  have hS : MeasurableSet {p : Vec d × Vec d | euclideanNorm (p.2 - p.1) < q} :=
    measurableSet_lt (continuous_euclideanNorm_of_vec.comp
      (continuous_snd.sub continuous_fst)).measurable measurable_const
  have e : (fun x : Vec d => ∫ y in ball x q, Ψ (x, y)) = fun x : Vec d =>
      ∫ y, {p : Vec d × Vec d | euclideanNorm (p.2 - p.1) < q}.indicator Ψ (x, y) := by
    funext x
    rw [← integral_indicator (measurableSet_ball' x q)]
    congr 1
  rw [e]
  exact ((hΨ.indicator hS).stronglyMeasurable.integral_prod_right').measurable

theorem measurable_scaledOscillation {w : Vec d → ℝ} (hw : Measurable w) (q : ℝ) :
    Measurable fun x => scaledOscillation w x q := by
  by_cases hq : 0 < q
  · obtain ⟨c, hc⟩ : ∃ c : ℝ, c = q ^ d * volume.real (ball (0 : Vec d) 1) := ⟨_, rfl⟩
    have hV : ∀ x : Vec d, volume.real (ball x q) = c := fun x => by
      rw [hc, volume_real_ball_eq_pow_mul x hq]
    have hM : Measurable fun x : Vec d => ∫ z in ball x q, w z :=
      measurable_setIntegral_ball (Ψ := fun p => w p.2) (hw.comp measurable_snd)
    have hI : Measurable fun x : Vec d =>
        ∫ y in ball x q, (w y - c⁻¹ * ∫ z in ball x q, w z) ^ 2 :=
      measurable_setIntegral_ball (q := q)
        (Ψ := fun p => (w p.2 - c⁻¹ * ∫ z in ball p.1 q, w z) ^ 2)
        (((hw.comp measurable_snd).sub ((hM.comp measurable_fst).const_mul _)).pow_const 2)
    have e : (fun x => scaledOscillation w x q) = fun x => q⁻¹ *
        Real.sqrt (c⁻¹ * ∫ y in ball x q, (w y - c⁻¹ * ∫ z in ball x q, w z) ^ 2) := by
      funext x
      simp only [scaledOscillation, scalarRms, setAverage_eq, smul_eq_mul, hV]
    rw [e]
    exact measurable_const.mul (Real.continuous_sqrt.measurable.comp (hI.const_mul _))
  · have hempty : ∀ x : Vec d, ball x q = ∅ := fun x =>
      Set.eq_empty_of_forall_notMem fun y hy => by
        have h1 : euclideanNorm (y - x) < q := hy
        have h0 : 0 ≤ euclideanNorm (y - x) := Real.sqrt_nonneg _
        linarith [not_lt.1 hq]
    have e : (fun x : Vec d => scaledOscillation w x q) = fun _ => 0 := by
      funext x
      simp [scaledOscillation, scalarRms, hempty x]
    rw [e]
    exact measurable_const

/-- The supremum over `[a, 1/8]` of a function continuous on `(0, ∞)` is the supremum over the
rational radii (clamped to `[a, 1/8]`). -/
theorem iSup_Icc_eq_iSup_rat {f : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (ha8 : a ≤ 1 / 8)
    (hcont : ∀ r, 0 < r → ContinuousAt f r) {B : ℝ} (hB : ∀ r, a ≤ r → r ≤ 1 / 8 → f r ≤ B) :
    (⨆ r : Set.Icc a (1 / 8), f r) =
      ⨆ q : ℚ, (if a ≤ min (q : ℝ) (1 / 8) then f (min (q : ℝ) (1 / 8)) else f (1 / 8)) := by
  have : Nonempty (Set.Icc a (1 / 8)) := ⟨⟨1 / 8, ha8, le_rfl⟩⟩
  have hbI : BddAbove (Set.range fun r : Set.Icc a (1 / 8) => f r) :=
    ⟨B, by rintro _ ⟨⟨r, hr1, hr2⟩, rfl⟩; exact hB r hr1 hr2⟩
  have hbq : BddAbove (Set.range fun q : ℚ =>
      (if a ≤ min (q : ℝ) (1 / 8) then f (min (q : ℝ) (1 / 8)) else f (1 / 8))) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨q, rfl⟩
    show (if a ≤ min (q : ℝ) (1 / 8) then f (min (q : ℝ) (1 / 8)) else f (1 / 8)) ≤ B
    by_cases h : a ≤ min (q : ℝ) (1 / 8)
    · simp only [h, ↓reduceIte]
      exact hB _ h (min_le_right _ _)
    · simp only [h, ↓reduceIte]
      exact hB _ ha8 le_rfl
  apply le_antisymm
  · refine ciSup_le fun ⟨r, hr1, hr2⟩ => ?_
    have hr0 : 0 < r := lt_of_lt_of_le ha hr1
    rcases hr2.eq_or_lt with hr8 | hr8
    · have h2 : (if a ≤ min ((2 : ℚ) : ℝ) (1 / 8) then f (min ((2 : ℚ) : ℝ) (1 / 8))
          else f (1 / 8)) = f r := by
        have : min (((2 : ℚ) : ℝ)) (1 / 8) = 1 / 8 := by
          rw [min_eq_right]; push_cast; norm_num
        simp only [this, ha8, ↓reduceIte, hr8]
      rw [← h2]
      exact le_ciSup hbq (2 : ℚ)
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 (hcont r hr0) ε hε
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (by linarith : r < r + δ) hr8)
      have hq3 : (q : ℝ) < 1 / 8 := lt_of_lt_of_le hq2 (min_le_right _ _)
      have hq4 : (q : ℝ) < r + δ := lt_of_lt_of_le hq2 (min_le_left _ _)
      have hmin : min (q : ℝ) (1 / 8) = q := min_eq_left hq3.le
      have hcond : a ≤ min (q : ℝ) (1 / 8) := by rw [hmin]; linarith
      have hd : dist (q : ℝ) r < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith
      have h1 := hδε hd
      rw [Real.dist_eq, abs_lt] at h1
      have h2 : f q ≤ ⨆ q : ℚ, (if a ≤ min (q : ℝ) (1 / 8) then f (min (q : ℝ) (1 / 8))
          else f (1 / 8)) := by
        have := le_ciSup hbq q
        have hcond' : a ≤ (q : ℝ) := by rw [hmin] at hcond; exact hcond
        simp only [hmin, hcond', ↓reduceIte] at this
        exact this
      linarith [h1.1]
  · refine ciSup_le fun q => ?_
    by_cases h : a ≤ min (q : ℝ) (1 / 8)
    · simp only [h, ↓reduceIte]
      exact le_ciSup hbI (⟨min (q : ℝ) (1 / 8), h, min_le_right _ _⟩ : Set.Icc a (1 / 8))
    · simp only [h, ↓reduceIte]
      exact le_ciSup hbI (⟨1 / 8, ha8, le_rfl⟩ : Set.Icc a (1 / 8))

/-- On a ball contained in `B_1`, the oscillation of `u` is that of any a.e. representative. -/
theorem scaledOscillation_congr_ae {u w : Vec d → ℝ} {x : Vec d} {r : ℝ}
    (h : u =ᵐ[volume.restrict (ball x r)] w) :
    scaledOscillation u x r = scaledOscillation w x r := by
  have hm : ⨍ z in ball x r, u z = ⨍ z in ball x r, w z := average_congr h
  have hq : ⨍ y in ball x r, (u y - ⨍ z in ball x r, u z) ^ 2 =
      ⨍ y in ball x r, (w y - ⨍ z in ball x r, w z) ^ 2 := by
    rw [hm]
    exact average_congr (h.mono fun y hy => by simp only [hy])
  simp only [scaledOscillation, scalarRms]
  rw [hq]

/-- **Measurability of `f`** on `B_{7/8}`, for a positive 2-Lipschitz `ρ`. -/
theorem lemma76F_aestronglyMeasurable {ρ : Vec d → ℝ} (hρpos : ∀ x, 0 < ρ x)
    (hρ : ∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hH : H1 (ball (0 : Vec d) 1) u g) :
    AEStronglyMeasurable (lemma76F ρ u g) (volume.restrict (ball (0 : Vec d) (7 / 8))) := by
  have hρm : Measurable ρ := (continuous_of_lipschitz_two hρ).measurable
  have hu := hH.1
  obtain ⟨w, hwdef⟩ : ∃ w : Vec d → ℝ, w = (ball (0 : Vec d) 1).indicator (hu.aestronglyMeasurable.mk u) := ⟨_, rfl⟩
  have hwm : Measurable w := by
    rw [hwdef]
    exact hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable.indicator (measurableSet_ball' 0 1)
  have hwL : MemLp w 2 volume := by
    rw [hwdef, memLp_indicator_iff_restrict (measurableSet_ball' 0 1)]
    exact hu.ae_eq hu.aestronglyMeasurable.ae_eq_mk
  have hae : ∀ x : Vec d, euclideanNorm x < 7 / 8 → ∀ r : ℝ, r ≤ 1 / 8 →
      u =ᵐ[volume.restrict (ball x r)] w := fun x hx r hr => by
    have hsub := ball_subset_ball_one hx hr
    have h1 : u =ᵐ[volume.restrict (ball x r)] hu.aestronglyMeasurable.mk u :=
      ae_restrict_of_ae_restrict_of_subset hsub hu.aestronglyMeasurable.ae_eq_mk
    have h2 : hu.aestronglyMeasurable.mk u =ᵐ[volume.restrict (ball x r)] w :=
      (ae_restrict_iff' (measurableSet_ball' x r)).2 (Filter.Eventually.of_forall fun y hy => by
        rw [hwdef, indicator_of_mem (hsub hy)])
    exact h1.trans h2
  have heq : ∀ x : Vec d, euclideanNorm x < 7 / 8 →
      lemma76F ρ u g x = lemma76F ρ w g x := by
    intro x hx'
    unfold lemma76F
    congr 1
    exact iSup_congr fun r : Set.Icc (min (ρ x) (1 / 8)) (1 / 8) => scaledOscillation_congr_ae (hae x hx' r r.2.2)
  -- the supremum over rational radii
  let k : ℚ → Vec d → ℝ := fun q x =>
    if min (ρ x) (1 / 8) ≤ min (q : ℝ) (1 / 8) then scaledOscillation w x (min (q : ℝ) (1 / 8))
    else scaledOscillation w x (1 / 8)
  have hk : ∀ q, Measurable (k q) := fun q => by
    refine Measurable.ite (measurableSet_le (hρm.min measurable_const) measurable_const)
      (measurable_scaledOscillation hwm _) (measurable_scaledOscillation hwm _)
  have hG : Measurable fun x => (⨆ q : ℚ, k q x) + vectorRms volume (ball 0 1) g :=
    (Measurable.iSup hk).add measurable_const
  have hs : MeasurableSet (ball (0 : Vec d) (7 / 8)) := measurableSet_ball' 0 _
  have hfG : ∀ x ∈ ball (0 : Vec d) (7 / 8),
      lemma76F ρ u g x = (⨆ q : ℚ, k q x) + vectorRms volume (ball 0 1) g := by
    intro x hx
    have hx' : euclideanNorm x < 7 / 8 := by simpa [ball] using hx
    rw [heq x hx']
    unfold lemma76F
    congr 1
    obtain ⟨B, hB⟩ := bddAbove_scaledOscillation (ρ := ρ) hH hx' (hρpos x)
    exact iSup_Icc_eq_iSup_rat (lt_min (hρpos x) (by norm_num)) (min_le_right _ _)
      (fun r hr => continuousAt_scaledOscillation hwL x hr) (B := B) (fun r hr1 hr2 => by
        rw [← scaledOscillation_congr_ae (hae x hx' r hr2)]
        exact hB ⟨⟨r, hr1, hr2⟩, rfl⟩)
  exact (hG.aemeasurable.congr
    ((ae_restrict_iff' hs).2 (Filter.Eventually.of_forall fun x hx => (hfG x hx).symm))).aestronglyMeasurable

/-! ## (7.20): the pointwise bound for the maximal function -/

theorem indicatorSqNorm_nonneg (U : Set (Vec d)) (G : Vec d → Vec d) (y : Vec d) :
    0 ≤ indicatorSqNorm U G y :=
  indicator_nonneg (fun _ _ => euclideanSq_nonneg' _) y

theorem integrable_indicatorSqNorm {G : Vec d → Vec d}
    (hG : ∀ i, MemLp (fun x => G x i) 2 (volume.restrict (ball (0 : Vec d) 1))) :
    Integrable (indicatorSqNorm (ball (0 : Vec d) 1) G) volume := by
  have h := (memLp_euclideanNorm_of_coord hG).integrable_sq
  have e : (fun y => euclideanNorm (G y) ^ 2) = fun y => euclideanSq (G y) := by
    funext y
    unfold euclideanNorm
    exact Real.sq_sqrt (euclideanSq_nonneg' _)
  rw [e] at h
  exact (integrable_indicator_iff (measurableSet_ball' 0 1)).2 h

theorem inv_volume_mul_lintegral_enorm_eq {B : Set (Vec d)} (hB0 : volume B ≠ 0)
    (hBt : volume B ≠ ⊤) {ψ : Vec d → ℝ} (hψ : ∀ y, 0 ≤ ψ y) (hint : IntegrableOn ψ B) :
    (volume B)⁻¹ * ∫⁻ y in B, ‖ψ y‖ₑ = ENNReal.ofReal (⨍ y in B, ψ y) := by
  have e : ∫⁻ y in B, ‖ψ y‖ₑ = ENNReal.ofReal (∫ y in B, ψ y) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hψ)]
    exact lintegral_congr fun y => Real.enorm_of_nonneg (hψ y)
  rw [e, setAverage_eq, smul_eq_mul, ENNReal.ofReal_mul (inv_nonneg.2 measureReal_nonneg),
    measureReal_def, ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hB0 hBt),
    ENNReal.ofReal_toReal hBt]

theorem setAverage_indicatorSqNorm_eq {x : Vec d} {r : ℝ}
    (hsub : ball x r ⊆ ball (0 : Vec d) 1) (G : Vec d → Vec d) :
    ⨍ y in ball x r, indicatorSqNorm (ball (0 : Vec d) 1) G y =
      vectorRms volume (ball x r) G ^ 2 := by
  unfold vectorRms
  rw [Real.sq_sqrt (by
    rw [setAverage_eq]
    exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun y => euclideanSq_nonneg' _))]
  exact setAverage_congr_fun (measurableSet_ball' x r) (Filter.Eventually.of_forall fun y hy => by
    simp [indicatorSqNorm, indicator_of_mem (hsub hy)])

/-- **(7.20)**: for `x ∈ B_{7/8}`, `M_ρ(1_{B_1}|∇u|²)(x) ≤ C f(x)² + C M_ρ(1_{B_1}|F|²)(x)`; the
constant depends on `d` and `Λ` only. The radii `r ≤ 1/16` are bounded through the Caccioppoli
inequality (7.19) on `B_{2r}(x)` (`2r > ρ(x)` for the `F`-term, and `2r ∈ [ρ(x) ∧ 1/8, 1/8]` for
`f`), the larger radii by the additive term `‖∇u‖_{L̲²(B_1)}` of `f`. -/
theorem coarsenedMaximalFunction_le_lemma76F {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (ρ : Vec d → ℝ) (u : Vec d → ℝ)
      (g F : Vec d → Vec d), IsDivergenceFormSolution a.field (ball (0 : Vec d) 1) u g F →
      ∀ x : Vec d, euclideanNorm x < 7 / 8 → 0 < ρ x →
        coarsenedMaximalFunction ρ (indicatorSqNorm (ball (0 : Vec d) 1) g) x ≤
          ENNReal.ofReal C * (ENNReal.ofReal (lemma76F ρ u g x ^ 2) +
            coarsenedMaximalFunction ρ (indicatorSqNorm (ball (0 : Vec d) 1) F) x) := by
  obtain ⟨Cc, hCc, hcacc⟩ := interiorCaccioppoli (d := d) hΛ
  refine ⟨16 ^ d + 2 * Cc ^ 2, by positivity, ?_⟩
  intro a ρ u g F hsol x hx hρ
  obtain ⟨hH, hF, hdiv⟩ := hsol
  have hgc : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball (0 : Vec d) 1)) := fun i =>
    hH.2.1.continuousLinearMap_comp (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)
  have hV : vectorRms volume (ball 0 1) g ≤ lemma76F ρ u g x := vectorRms_le_lemma76F hρ
  have hV0 : 0 ≤ vectorRms volume (ball (0 : Vec d) 1) g := vectorRms_nonneg _ _
  have hf0 : 0 ≤ lemma76F ρ u g x := hV0.trans hV
  have hMg := integrable_indicatorSqNorm hgc
  unfold coarsenedMaximalFunction
  refine iSup_le fun r => iSup_le fun hr => ?_
  rw [inv_volume_mul_lintegral_enorm_eq (volume_ball_ne_zero' x hr.1)
    (volume_ball_ne_top' x r) (indicatorSqNorm_nonneg _ g) hMg.integrableOn]
  by_cases hr16 : r ≤ 1 / 16
  · -- small radii: Caccioppoli on `B_{2r}(x)`
    have hs2 : 2 * r ≤ 1 / 8 := by linarith
    have hsub2 : ball x (2 * r) ⊆ ball (0 : Vec d) 1 := ball_subset_ball_one hx hs2
    have hsubr : ball x r ⊆ ball (0 : Vec d) 1 := ball_subset_ball_one hx (by linarith)
    have hmono : volume.restrict (ball x (2 * r)) ≤ volume.restrict (ball (0 : Vec d) 1) :=
      Measure.restrict_mono hsub2 le_rfl
    have h2r : 0 < 2 * r := by linarith [hr.1]
    have hFc : ∀ i, MemLp (fun y => F y i) 2 (volume.restrict (ball x (2 * r))) := fun i =>
      (hF i).mono_measure hmono
    have h2 := hcacc x (2 * r) h2r a u g (fun _ => 0) F (hH.1.mono_measure hmono)
      (fun i => (hgc i).mono_measure hmono) (HasWeakGradient.mono hsub2 hH.2.2) (memLp_const 0)
      hFc (by simpa using TwoScale.hasWeakDivergence_mono hsub2 hdiv)
    rw [show 2 * r / 2 = r by ring] at h2
    have hneg := (negativeSobolevOneNorm_two_zero_le (volume_ball_ne_zero' x h2r) hFc).trans
      (le_of_eq (eLpMeanNormOn_two_euclideanNorm_eq (volume_ball_ne_zero' x h2r) hFc))
    have hosc0 : 0 ≤ scaledOscillation u x (2 * r) := scaledOscillation_nonneg u x h2r.le
    have hvF0 : 0 ≤ vectorRms volume (ball x (2 * r)) F := vectorRms_nonneg _ _
    have hoscf : scaledOscillation u x (2 * r) ≤ lemma76F ρ u g x := by
      have := scaledOscillation_add_le_lemma76F hH hx hρ
        ((min_le_left _ _).trans (by linarith [hr.2, hr.1])) hs2
      linarith
    have h3 : ENNReal.ofReal (vectorRms volume (ball x r) g) ≤
        ENNReal.ofReal (Cc * (scaledOscillation u x (2 * r) +
          vectorRms volume (ball x (2 * r)) F)) := by
      rw [ENNReal.ofReal_mul hCc.le, ENNReal.ofReal_add hosc0 hvF0]
      exact h2.trans (mul_le_mul' le_rfl (add_le_add le_rfl hneg))
    have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
    have hMF : ENNReal.ofReal (vectorRms volume (ball x (2 * r)) F ^ 2) ≤
        coarsenedMaximalFunction ρ (indicatorSqNorm (ball (0 : Vec d) 1) F) x := by
      unfold coarsenedMaximalFunction
      refine le_iSup_of_le (2 * r) (le_iSup_of_le ⟨h2r, by linarith [hr.2, hr.1]⟩ ?_)
      refine le_of_eq ?_
      rw [inv_volume_mul_lintegral_enorm_eq (volume_ball_ne_zero' x h2r)
        (volume_ball_ne_top' x _) (indicatorSqNorm_nonneg _ F)
        (integrable_indicatorSqNorm hF).integrableOn, setAverage_indicatorSqNorm_eq hsub2 F]
    rw [setAverage_indicatorSqNorm_eq hsubr g]
    set osc := scaledOscillation u x (2 * r)
    set vF := vectorRms volume (ball x (2 * r)) F
    set vg := vectorRms volume (ball x r) g
    set f := lemma76F ρ u g x
    have h5 : vg ^ 2 ≤ (Cc * (osc + vF)) ^ 2 := pow_le_pow_left₀ (vectorRms_nonneg _ _) h4 2
    have hosc2 : osc ^ 2 ≤ f ^ 2 := pow_le_pow_left₀ hosc0 hoscf 2
    have h6 : (Cc * (osc + vF)) ^ 2 ≤ 2 * Cc ^ 2 * (f ^ 2 + vF ^ 2) := by
      calc (Cc * (osc + vF)) ^ 2 = Cc ^ 2 * (osc + vF) ^ 2 := by ring
        _ ≤ Cc ^ 2 * (2 * (f ^ 2 + vF ^ 2)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (osc - vF)]) (sq_nonneg _)
        _ = _ := by ring
    calc ENNReal.ofReal (vg ^ 2) ≤ ENNReal.ofReal (2 * Cc ^ 2 * (f ^ 2 + vF ^ 2)) :=
          ENNReal.ofReal_le_ofReal (h5.trans h6)
      _ = ENNReal.ofReal (2 * Cc ^ 2) * (ENNReal.ofReal (f ^ 2) + ENNReal.ofReal (vF ^ 2)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      _ ≤ ENNReal.ofReal (16 ^ d + 2 * Cc ^ 2) * (ENNReal.ofReal (f ^ 2) +
            coarsenedMaximalFunction ρ (indicatorSqNorm (ball (0 : Vec d) 1) F) x) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity)))
            (add_le_add le_rfl hMF)
  · -- large radii: the additive term of `f`
    have hr16' : 1 / 16 < r := not_le.1 hr16
    have hV1 : 0 < volume.real (ball (0 : Vec d) 1) :=
      ENNReal.toReal_pos (volume_ball_ne_zero' 0 one_pos) (volume_ball_ne_top' _ _)
    have hVsq : vectorRms volume (ball (0 : Vec d) 1) g ^ 2 =
        ⨍ y in ball (0 : Vec d) 1, euclideanSq (g y) := by
      unfold vectorRms
      refine Real.sq_sqrt ?_
      rw [setAverage_eq]
      exact smul_nonneg (inv_nonneg.2 measureReal_nonneg)
        (integral_nonneg fun y => euclideanSq_nonneg' _)
    have h1 : ∫ y in ball x r, indicatorSqNorm (ball (0 : Vec d) 1) g y ≤
        ∫ y, indicatorSqNorm (ball (0 : Vec d) 1) g y :=
      setIntegral_le_integral hMg (Filter.Eventually.of_forall (indicatorSqNorm_nonneg _ g))
    have h2 : ∫ y, indicatorSqNorm (ball (0 : Vec d) 1) g y =
        volume.real (ball (0 : Vec d) 1) * vectorRms volume (ball (0 : Vec d) 1) g ^ 2 := by
      unfold indicatorSqNorm
      rw [integral_indicator (measurableSet_ball' 0 1), hVsq, setAverage_eq, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hV1.ne', one_mul]
    have hrd : 0 < r ^ d := pow_pos (by linarith) d
    have h16 : (1 : ℝ) ≤ 16 ^ d * r ^ d := by
      rw [← mul_pow]
      exact one_le_pow₀ (by linarith)
    have hreal : ⨍ y in ball x r, indicatorSqNorm (ball (0 : Vec d) 1) g y ≤
        16 ^ d * lemma76F ρ u g x ^ 2 := by
      rw [setAverage_eq, smul_eq_mul, volume_real_ball_eq_pow_mul x (by linarith)]
      calc (r ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ *
            ∫ y in ball x r, indicatorSqNorm (ball (0 : Vec d) 1) g y
          ≤ (r ^ d * volume.real (ball (0 : Vec d) 1))⁻¹ *
            (volume.real (ball (0 : Vec d) 1) * vectorRms volume (ball (0 : Vec d) 1) g ^ 2) :=
            mul_le_mul_of_nonneg_left (h1.trans (le_of_eq h2)) (by positivity)
        _ = (r ^ d)⁻¹ * vectorRms volume (ball (0 : Vec d) 1) g ^ 2 := by field_simp
        _ ≤ 16 ^ d * vectorRms volume (ball (0 : Vec d) 1) g ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            calc (r ^ d)⁻¹ ≤ (r ^ d)⁻¹ * (16 ^ d * r ^ d) := le_mul_of_one_le_right (by positivity) h16
              _ = 16 ^ d := by field_simp
        _ ≤ 16 ^ d * lemma76F ρ u g x ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hV0 hV 2) (by positivity)
    calc ENNReal.ofReal (⨍ y in ball x r, indicatorSqNorm (ball (0 : Vec d) 1) g y)
        ≤ ENNReal.ofReal (16 ^ d * lemma76F ρ u g x ^ 2) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (16 ^ d) * ENNReal.ofReal (lemma76F ρ u g x ^ 2) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal (16 ^ d + 2 * Cc ^ 2) * (ENNReal.ofReal (lemma76F ρ u g x ^ 2) +
            coarsenedMaximalFunction ρ (indicatorSqNorm (ball (0 : Vec d) 1) F) x) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity)))
            le_self_add

/-! ## (7.21): `f` is comparable on balls where `ρ ≥ 4r` -/

theorem euclideanNorm_sub_le_via (x y z : Vec d) :
    euclideanNorm (y - z) ≤ euclideanNorm (y - x) + euclideanNorm (z - x) := by
  calc euclideanNorm (y - z) = euclideanNorm ((y - x) + (x - z)) := by rw [sub_add_sub_cancel]
    _ ≤ euclideanNorm (y - x) + euclideanNorm (x - z) := euclideanNorm_add_le' _ _
    _ = _ := by rw [euclideanNorm_sub_comm x z]

theorem euclideanNorm_lt_of_mem_ball_zero {x : Vec d} {R : ℝ} (h : x ∈ ball (0 : Vec d) R) :
    euclideanNorm x < R := by
  simpa [ball] using h

/-- **(7.21), the comparison**: if `ρ(x) ≥ 4r`, `B_r(x) ⊆ B_{7/8}` and `ρ` is positive and
2-Lipschitz, then `f(y) ≤ C f(z)` for all `y, z ∈ B_r(x)`, with `C = C(d)`. -/
theorem lemma76F_le_mul_lemma76F :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : Vec d → ℝ) (u : Vec d → ℝ) (g : Vec d → Vec d),
      (∀ x, 0 < ρ x) → (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) →
      H1 (ball (0 : Vec d) 1) u g → ∀ (x : Vec d) (r : ℝ), 0 < r → 4 * r ≤ ρ x →
      ball x r ⊆ ball (0 : Vec d) (7 / 8) →
      ∀ y ∈ ball x r, ∀ z ∈ ball x r, lemma76F ρ u g y ≤ C * lemma76F ρ u g z := by
  refine ⟨3 * Real.sqrt (3 ^ d) + (2 ^ d * 2) * (Real.sqrt ((1 / 32 : ℝ) ^ d))⁻¹ + 1,
    by positivity, ?_⟩
  intro ρ u g hρpos hρ hH x r hr h4r hsub y hy z hz
  have hy' : euclideanNorm y < 7 / 8 := euclideanNorm_lt_of_mem_ball_zero (hsub hy)
  have hz' : euclideanNorm z < 7 / 8 := euclideanNorm_lt_of_mem_ball_zero (hsub hz)
  have hyx : euclideanNorm (y - x) < r := hy
  have hzx : euclideanNorm (z - x) < r := hz
  have hV : vectorRms volume (ball 0 1) g ≤ lemma76F ρ u g z := vectorRms_le_lemma76F (hρpos z)
  have hV0 : 0 ≤ vectorRms volume (ball (0 : Vec d) 1) g := vectorRms_nonneg _ _
  have hf0 : 0 ≤ lemma76F ρ u g z := hV0.trans hV
  -- the values of `ρ` on `B_r(x)`
  have hρyx := abs_le.1 (hρ y x)
  have hρzx := abs_le.1 (hρ z x)
  have hρy2 : 2 * r < ρ y := by nlinarith [hρyx.1]
  have hρzy : ρ z < ρ y + 4 * r := by nlinarith [hρyx.1, hρyx.2, hρzx.2]
  set K : ℝ := 2 ^ d * 2 with hK
  set Q : ℝ := (Real.sqrt ((1 / 32 : ℝ) ^ d))⁻¹ with hQ
  have hK0 : 0 ≤ K := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hs3 : 0 ≤ Real.sqrt ((3 : ℝ) ^ d) := Real.sqrt_nonneg _
  have hmain : ∀ t : ℝ, min (ρ y) (1 / 8) ≤ t → t ≤ 1 / 8 →
      scaledOscillation u y t ≤ (3 * Real.sqrt (3 ^ d) + K * Q) * lemma76F ρ u g z := by
    intro t ht1 ht2
    have ha : 0 < min (ρ y) (1 / 8) := lt_min (hρpos y) (by norm_num)
    have ht0 : 0 < t := lt_of_lt_of_le ha ht1
    by_cases hA : t ≤ 1 / 16 ∧ r ≤ 1 / 64
    · -- comparison of the balls `B_t(y) ⊆ B_{t + 4r}(z)`
      have hρyt : ρ y ≤ t := (min_le_iff.1 ht1).resolve_right (by linarith [hA.1])
      have ht2r : 2 * r < t := lt_of_lt_of_le hρy2 hρyt
      set t' := t + 4 * r with ht'
      have ht'8 : t' ≤ 1 / 8 := by linarith [hA.1, hA.2]
      have ht'0 : 0 < t' := by linarith
      have hmin : min (ρ z) (1 / 8) ≤ t' := (min_le_left _ _).trans (by linarith)
      have hosc := scaledOscillation_add_le_lemma76F hH hz' (hρpos z) hmin ht'8
      have hsubB : ball y t ⊆ ball z t' := fun w hw => by
        have hw' : euclideanNorm (w - y) < t := hw
        show euclideanNorm (w - z) < t'
        have h1 : euclideanNorm (w - z) ≤ euclideanNorm (w - y) + euclideanNorm (y - z) := by
          calc euclideanNorm (w - z) = euclideanNorm ((w - y) + (y - z)) := by
                rw [sub_add_sub_cancel]
            _ ≤ _ := euclideanNorm_add_le' _ _
        have h2 := euclideanNorm_sub_le_via x y z
        linarith
      have hz1 : ball z t' ⊆ ball (0 : Vec d) 1 := ball_subset_ball_one hz' ht'8
      have hy1 : ball y t ⊆ ball (0 : Vec d) 1 := ball_subset_ball_one hy' ht2
      have : IsFiniteMeasure (volume.restrict (ball z t')) :=
        isFiniteMeasure_restrict.2 (volume_ball_ne_top' _ _)
      have huz : MemLp u 2 (volume.restrict (ball z t')) :=
        hH.1.mono_measure (Measure.restrict_mono hz1 le_rfl)
      have huy : MemLp u 2 (volume.restrict (ball y t)) :=
        hH.1.mono_measure (Measure.restrict_mono hy1 le_rfl)
      have hκ : volume.real (ball z t') ≤ 3 ^ d * volume.real (ball y t) := by
        rw [volume_real_ball_eq_pow_mul z ht'0, volume_real_ball_eq_pow_mul y ht0, ← mul_assoc, ← mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht'0.le (by linarith) d)
          measureReal_nonneg
      have step1 := scalarRms_sub_setAverage_le_sub_const (volume_ball_ne_top' y t) huy
        (⨍ v in ball z t', u v)
      have step2 := scalarRms_le_sqrt_mul_of_subset hsubB (volume_ball_ne_zero' y ht0)
        (volume_ball_ne_top' z t') hκ (by positivity)
        (g := fun w => u w - ⨍ v in ball z t', u v) (huz.sub (memLp_const _)).integrable_sq
      have hSz : scalarRms volume (ball z t') (fun w => u w - ⨍ v in ball z t', u v) =
          t' * scaledOscillation u z t' := by
        unfold scaledOscillation
        rw [mul_inv_cancel_left₀ ht'0.ne']
      have hoz0 : 0 ≤ scaledOscillation u z t' := scaledOscillation_nonneg u z ht'0.le
      have hozf : scaledOscillation u z t' ≤ lemma76F ρ u g z := by linarith
      have hratio : t' / t ≤ 3 := by
        rw [div_le_iff₀ ht0]
        linarith
      calc scaledOscillation u y t
          = t⁻¹ * scalarRms volume (ball y t) (fun w => u w - ⨍ v in ball y t, u v) := rfl
        _ ≤ t⁻¹ * (Real.sqrt (3 ^ d) * (t' * scaledOscillation u z t')) := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ht0.le)
            rw [← hSz]
            exact step1.trans step2
        _ = Real.sqrt (3 ^ d) * (t' / t) * scaledOscillation u z t' := by
            field_simp
        _ ≤ Real.sqrt (3 ^ d) * 3 * lemma76F ρ u g z := by
            have := mul_le_mul (mul_le_mul_of_nonneg_left hratio hs3) hozf hoz0
              (mul_nonneg hs3 (by norm_num))
            linarith
        _ ≤ (3 * Real.sqrt (3 ^ d) + K * Q) * lemma76F ρ u g z := by
            have : 0 ≤ K * Q * lemma76F ρ u g z := by positivity
            nlinarith
    · -- large `t` (or large `r`): Poincaré
      have ht32 : (1 / 32 : ℝ) ≤ t := by
        by_cases h16 : t ≤ 1 / 16
        · have hr64 : 1 / 64 < r := by
            by_contra hcon
            exact hA ⟨h16, not_lt.1 hcon⟩
          have : (1 / 32 : ℝ) ≤ min (ρ y) (1 / 8) := le_min (by linarith) (by norm_num)
          linarith
        · linarith [not_le.1 h16]
      have hP := scaledOscillation_le_poincare hH ht0 (ball_subset_ball_one hy' ht2)
      have hQt : (Real.sqrt (t ^ d))⁻¹ ≤ Q :=
        inv_anti₀ (Real.sqrt_pos.2 (by positivity))
          (Real.sqrt_le_sqrt (pow_le_pow_left₀ (by norm_num) ht32 d))
      calc scaledOscillation u y t ≤ K * ((Real.sqrt (t ^ d))⁻¹ * vectorRms volume (ball 0 1) g) :=
            hP
        _ ≤ K * (Q * lemma76F ρ u g z) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hQt hV hV0 hQ0) hK0
        _ ≤ (3 * Real.sqrt (3 ^ d) + K * Q) * lemma76F ρ u g z := by
            have : 0 ≤ 3 * Real.sqrt ((3 : ℝ) ^ d) * lemma76F ρ u g z := by positivity
            nlinarith
  have hfy := lemma76F_le_of_forall (ρ := ρ) (u := u) (g := g) (x := y) hmain
  nlinarith

/-- **(7.21), the `L̲²` form**: under the hypotheses of `lemma76F_le_mul_lemma76F`,
`f(y) ≤ C ‖f‖_{L̲²(B_r(x))}` for every `y ∈ B_r(x)`. -/
theorem lemma76F_le_mul_scalarRms :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : Vec d → ℝ) (u : Vec d → ℝ) (g : Vec d → Vec d),
      (∀ x, 0 < ρ x) → (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) →
      H1 (ball (0 : Vec d) 1) u g → ∀ (x : Vec d) (r : ℝ), 0 < r → 4 * r ≤ ρ x →
      ball x r ⊆ ball (0 : Vec d) (7 / 8) →
      ∀ y ∈ ball x r, lemma76F ρ u g y ≤ C * scalarRms volume (ball x r) (lemma76F ρ u g) := by
  obtain ⟨C, hC, hmain⟩ := lemma76F_le_mul_lemma76F (d := d)
  refine ⟨C, hC, fun ρ u g hρpos hρ hH x r hr h4r hsub y hy => ?_⟩
  have hxm : x ∈ ball x r := by
    show euclideanNorm (x - x) < r
    simpa [euclideanNorm, euclideanSq, dot] using hr
  set f := lemma76F ρ u g with hfdef
  have hbd : ∀ z ∈ ball x r, f z ≤ C * f x := fun z hz => hmain ρ u g hρpos hρ hH x r hr h4r hsub z hz x hxm
  have hf0 : ∀ z, 0 ≤ f z := fun z =>
    (vectorRms_nonneg _ _).trans (vectorRms_le_lemma76F (hρpos z))
  have hmeas : AEStronglyMeasurable f (volume.restrict (ball x r)) :=
    (lemma76F_aestronglyMeasurable hρpos hρ hH).mono_measure (Measure.restrict_mono hsub le_rfl)
  have : IsFiniteMeasure (volume.restrict (ball x r)) :=
    isFiniteMeasure_restrict.2 (volume_ball_ne_top' _ _)
  have hint : IntegrableOn (fun z => f z ^ 2) (ball x r) := by
    refine Integrable.mono' (integrable_const ((C * f x) ^ 2)) (hmeas.pow 2) ?_
    refine (ae_restrict_iff' (measurableSet_ball' x r)).2 (Filter.Eventually.of_forall fun z hz => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hf0 z) (hbd z hz) 2
  have hV : 0 < volume.real (ball x r) :=
    ENNReal.toReal_pos (volume_ball_ne_zero' x hr) (volume_ball_ne_top' _ _)
  have hlow : (f y / C) ^ 2 * volume.real (ball x r) ≤ ∫ z in ball x r, f z ^ 2 := by
    have h := setIntegral_mono_on (integrableOn_const (C := (f y / C) ^ 2)
      (volume_ball_ne_top' x r)) hint (measurableSet_ball' x r) (fun z hz => by
        have h1 := hmain ρ u g hρpos hρ hH x r hr h4r hsub y hy z hz
        have h2 : f y / C ≤ f z := by rw [div_le_iff₀ hC]; linarith
        exact pow_le_pow_left₀ (div_nonneg (hf0 y) hC.le) h2 2)
    rwa [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def] at h
  have hsq : f y / C ≤ scalarRms volume (ball x r) f := by
    unfold scalarRms
    rw [setAverage_eq, smul_eq_mul]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← mul_le_mul_iff_of_pos_left hV, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
    simpa [mul_comm] using hlow
  rw [div_le_iff₀ hC] at hsq
  linarith

end QSH
