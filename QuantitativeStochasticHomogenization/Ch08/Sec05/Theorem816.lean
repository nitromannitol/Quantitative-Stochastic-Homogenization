import QuantitativeStochasticHomogenization.Ch08.Sec05.GreenOscillation
import QuantitativeStochasticHomogenization.Ch04.Sec04.BallCaccioppoli
import QuantitativeStochasticHomogenization.Ch04.Sec04.HarmonicPairSpace
import QuantitativeStochasticHomogenization.Ch01.Sec05.HarmonicInterior
import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import QuantitativeStochasticHomogenization.AppB.SobolevSpaces
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanSqNonneg
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallScaling

/-!
# Theorem 8.16, (8.55) and (8.56): the gradient of the elliptic Green function

(8.55) by the printed proof (pp. 327–328) with the replacement of erratum 8.5-d: the
`C^{0,1}` estimate (3.17) (`LipschitzEstimateAbove`) on `B_{¾|x-y|}(x)`, Caccioppoli from
`B_r(x)` to `B_{3r/2}(x)`, and the oscillation (8.59) of `G(·, y)` on
`B_{2|x-y|}(y) \ B_{¼|x-y|}(y)` (`ellipticGreenOf_osc_annulus_le`, task M7). (8.56) is (8.55)
with `x` and `y` exchanged (erratum 8.5-a).
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Normalized norms -/

private theorem abs_setAverage_le_t816 {S : Set (Vec d)} {f : Vec d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z ∈ S, |f z| ≤ M) : |⨍ z in S, f z| ≤ M := by
  rw [setAverage_eq, smul_eq_mul, abs_mul]
  rcases eq_or_ne (volume S) ⊤ with hS | hS
  · simp [measureReal_def, hS, hM]
  rcases eq_or_ne (volume S) 0 with hS0 | hS0
  · simp [measureReal_def, hS0, hM]
  have hpos : 0 < volume.real S := ENNReal.toReal_pos hS0 hS
  have hI : ‖∫ z in S, f z‖ ≤ M * volume.real S :=
    norm_setIntegral_le_of_norm_le_const hS.lt_top fun z hz => by
      rw [Real.norm_eq_abs]; exact h z hz
  rw [abs_inv, abs_of_pos hpos, inv_mul_le_iff₀ hpos]
  rw [Real.norm_eq_abs] at hI
  linarith

private theorem scalarRms_le_of_abs_le_t816 {S : Set (Vec d)} {f : Vec d → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ z ∈ S, |f z| ≤ M) : scalarRms volume S f ≤ M := by
  unfold scalarRms
  rw [Real.sqrt_le_left hM, setAverage_eq, smul_eq_mul]
  rcases eq_or_ne (volume S) ⊤ with hS | hS
  · simp [measureReal_def, hS]; positivity
  rcases eq_or_ne (volume S) 0 with hS0 | hS0
  · simp [measureReal_def, hS0]; positivity
  have hpos : 0 < volume.real S := ENNReal.toReal_pos hS0 hS
  have hI : ‖∫ z in S, f z ^ 2‖ ≤ M ^ 2 * volume.real S :=
    norm_setIntegral_le_of_norm_le_const hS.lt_top fun z hz => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (h z hz) 2
  rw [inv_mul_le_iff₀ hpos]
  linarith [le_abs_self (∫ z in S, f z ^ 2), (Real.norm_eq_abs _).symm.le.trans hI]

/-- **`‖u - (u)_S‖_{L̲²(S)} ≤ 2M` when `|u - c| ≤ M` on `S`** (the oscillation of `u` on `S`
bounds its normalized `L²` oscillation). -/
theorem scalarRms_sub_average_le_of_osc {S : Set (Vec d)}
    (hSt : volume S ≠ ⊤) {u : Vec d → ℝ} (hu : IntegrableOn u S) {c M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z ∈ S, |u z - c| ≤ M) :
    scalarRms volume S (fun z => u z - ⨍ w in S, u w) ≤ 2 * M := by
  rcases eq_or_ne (volume S) 0 with hS0 | hS0
  · unfold scalarRms
    rw [setAverage_eq, measureReal_def, hS0]
    simp only [ENNReal.toReal_zero, inv_zero, zero_smul, Real.sqrt_zero]
    positivity
  have hpos : 0 < volume.real S := ENNReal.toReal_pos hS0 hSt
  have havg : ⨍ w in S, u w - c = (⨍ w in S, u w) - c := by
    have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hSt
    rw [setAverage_eq, setAverage_eq, integral_sub hu (integrable_const c), setIntegral_const,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hpos.ne',
      one_mul]
  have hc : |(⨍ w in S, u w) - c| ≤ M := by
    rw [← havg]
    exact abs_setAverage_le_t816 hM h
  refine scalarRms_le_of_abs_le_t816 (by positivity) fun z hz => ?_
  have h1 := h z hz
  calc |u z - ⨍ w in S, u w| = |(u z - c) - ((⨍ w in S, u w) - c)| := by ring_nf
    _ ≤ |u z - c| + |(⨍ w in S, u w) - c| := abs_sub _ _
    _ ≤ 2 * M := by linarith

private theorem aestronglyMeasurable_euclideanNorm_t816 {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {G : α → Vec d} (hG : ∀ i, AEStronglyMeasurable (fun z => G z i) μ) :
    AEStronglyMeasurable (fun z => euclideanNorm (G z)) μ :=
  Real.continuous_sqrt.comp_aestronglyMeasurable
    (Finset.aestronglyMeasurable_fun_sum (f := fun i z => G z i * G z i) Finset.univ
      fun i _ => (hG i).mul (hG i))

/-- `‖|G|‖_{L̲²(U)}` (the norm `setMeanLpNorm` of the statements) is `vectorRms`. -/
private theorem setMeanLpNorm_eq_ofReal_vectorRms_t816 {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    {G : Vec d → Vec d} (hG : ∀ i, MemLp (fun x => G x i) 2 (volume.restrict U)) :
    setMeanLpNorm volume U 2 (fun x => euclideanNorm (G x)) =
      ENNReal.ofReal (vectorRms volume U G) := by
  unfold setMeanLpNorm
  have hg : MemLp (fun z => euclideanNorm (G z)) 2 (volume.restrict U) := by
    refine (memLp_finsetSum (f := fun i z => |G z i|) Finset.univ fun i _ => (hG i).abs).of_le
      (aestronglyMeasurable_euclideanNorm_t816 fun i => (hG i).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (euclideanNorm_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg _)]
    exact euclideanNorm_le_sum_abs_apply _
  have hint : ∫ z in U, ‖euclideanNorm (G z)‖ ^ (2 : ℝ) = ∫ z in U, euclideanSq (G z) :=
    integral_congr_ae (ae_of_all _ fun z => by
      dsimp only
      rw [Real.norm_of_nonneg (euclideanNorm_nonneg _), Real.rpow_two, euclideanNorm,
        Real.sq_sqrt (euclideanSq_nonneg _)])
  rw [(hg.smul_measure (ENNReal.inv_ne_top.2 hU0)).eLpNorm_eq_integral_rpow_norm two_ne_zero
    ENNReal.ofNat_ne_top, integral_smul_measure, ENNReal.toReal_ofNat, hint, vectorRms,
    setAverage_eq, ENNReal.toReal_inv, ← measureReal_def, Real.sqrt_eq_rpow, one_div]

private theorem volume_real_ball_t816 (z : Vec d) {s : ℝ} (hs : 0 < s) :
    volume.real (ball z s) = s ^ d * (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal := by
  rw [measureReal_def, ball_eq_euclideanBall z hs]
  exact PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos z hs

/-- `∫_U f² = |U| ‖f‖²_{L̲²(U)}`. -/
private theorem setIntegral_sq_eq_t816 {U : Set (Vec d)} (hU : 0 < volume.real U)
    (f : Vec d → ℝ) : ∫ z in U, f z ^ 2 = volume.real U * scalarRms volume U f ^ 2 := by
  unfold scalarRms
  have h0 : 0 ≤ ⨍ z in U, f z ^ 2 := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 hU.le) (setIntegral_nonneg_of_ae (ae_of_all _ fun z => by
      positivity) |>.trans_eq' rfl)
  rw [Real.sq_sqrt h0, setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hU.ne', one_mul]

/-! ## Distances to the pole -/

private theorem dist_pole_bounds {x x' y : Vec d} {R : ℝ}
    (hx' : euclideanNorm (x' - x) < R) :
    euclideanNorm (x - y) - R < euclideanNorm (x' - y) ∧
      euclideanNorm (x' - y) < euclideanNorm (x - y) + R := by
  have h1 := euclideanNorm_add_le (x - x') (x' - y)
  have h2 := euclideanNorm_add_le (x' - x) (x - y)
  rw [show x - x' + (x' - y) = x - y by abel, euclideanNorm_sub_comm x x'] at h1
  rw [show x' - x + (x - y) = x' - y by abel] at h2
  constructor <;> linarith

/-! ## (8.55) -/

section Green

variable {Λ : ℝ} {a : CoefficientField d Λ} {P : ℝ → Vec d → Vec d → ℝ}
  {DxP DyP : ℝ → Vec d → Vec d → Vec d}

/-- Departure from the printed proof (erratum 8.5-d): (3.17) on `B_{¾|x-y|}(x)`, Caccioppoli from `B_r(x)` to
`B_{3r/2}(x)`, and the oscillation of `G(·, y)` on `B_{2|x-y|}(y) \ B_{¼|x-y|}(y)` in place of
the printed `B_{|x-y|}(x)` (which reaches the pole).

**(8.55) for one pole**, with the oscillation bound (8.59) on
`B_{2|x-y|}(y) \ B_{¼|x-y|}(y)` as input: for `X(x) < ½|x - y|` and `r ∈ [X(x), ½|x - y|]`,
`‖∇ₓG(·, y)‖_{L̲²(B_r(x))} ≤ 256 √(4Λ(3/2)^d) CL C₇ 4^{d-2} |x - y|^{1-d}`. -/
theorem green_gradient_le_of_osc (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {CL C₇ : ℝ} (hCL : 0 < CL)
    (hC₇ : 0 < C₇) {DG : Vec d → Vec d → Vec d} {X : Vec d → ℝ} {x y : Vec d}
    (hosc : ∀ x' x'', euclideanNorm (x - y) / 4 ≤ euclideanNorm (x' - y) →
      euclideanNorm (x' - y) ≤ 8 * (euclideanNorm (x - y) / 4) →
      euclideanNorm (x - y) / 4 ≤ euclideanNorm (x'' - y) →
      euclideanNorm (x'' - y) ≤ 8 * (euclideanNorm (x - y) / 4) →
      |ellipticGreenOf P x' y - ellipticGreenOf P x'' y| ≤
        C₇ * (euclideanNorm (x - y) / 4) ^ (2 - (d : ℝ)))
    (hDG : HasWeakGradient {y}ᶜ (fun x => ellipticGreenOf P x y) (fun x => DG x y) ∧
      HasWeakDivergence {y}ᶜ (fun x => (a x).mulVec (DG x y)) (fun _ => 0) ∧
      ∀ (x : Vec d) (R : ℝ), R < euclideanNorm (x - y) →
        ∀ i : Fin d, MemLp (fun x' => DG x' y i) 2 (volume.restrict (ball x R)))
    (hX1 : ∀ x, 1 ≤ X x) (hLip : LipschitzEstimateAbove a X CL)
    (hXD : X x < euclideanNorm (x - y) / 2) {r : ℝ} (hXr : X x ≤ r)
    (hrD : r ≤ euclideanNorm (x - y) / 2) :
    MemLp (fun x' => DG x' y) 2 (volume.restrict (ball x r)) ∧
      setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DG x' y)) ≤
        ENNReal.ofReal (256 * Real.sqrt (4 * Λ * (3 / 2) ^ d) * CL * C₇ *
          (4 : ℝ) ^ ((d : ℝ) - 2) * euclideanNorm (x - y) ^ (1 - (d : ℝ))) := by
  set D := euclideanNorm (x - y) with hDdef
  have hd0 : 0 < d := by omega
  have hr0 : 0 < r := lt_of_lt_of_le one_pos ((hX1 x).trans hXr)
  have hD : 0 < D := by linarith
  set R := 3 * D / 4 with hRdef
  have hR : 0 < R := by positivity
  set u : Vec d → ℝ := fun x' => ellipticGreenOf P x' y with hudef
  set M₀ := C₇ * (D / 4) ^ (2 - (d : ℝ)) with hM₀
  have hM₀0 : 0 ≤ M₀ := by positivity
  -- the ball `B_R(x)` avoids the pole and lies in the annulus
  have hann : ∀ x' ∈ ball x R, D / 4 ≤ euclideanNorm (x' - y) ∧
      euclideanNorm (x' - y) ≤ 8 * (D / 4) := fun x' hx' => by
    obtain ⟨h1, h2⟩ := dist_pole_bounds (y := y) (show euclideanNorm (x' - x) < R from hx')
    constructor <;> linarith
  have hball : ball x R ⊆ {y}ᶜ := fun x' hx' hy => by
    have := (hann x' hx').1
    rw [mem_singleton_iff.1 hy, sub_self] at this
    have h0 : euclideanNorm (0 : Vec d) = 0 := by simp [euclideanNorm, euclideanSq, dot]
    linarith
  have hosc' : ∀ x' ∈ ball x R, |u x' - u x| ≤ M₀ := fun x' hx' =>
    hosc x' x (hann x' hx').1 (hann x' hx').2 (by rw [← hDdef]; linarith)
      (by rw [← hDdef]; linarith)
  -- `G(·, y) ∈ L²(B_R(x))`: bounded and measurable
  have hfin : IsFiniteMeasure (volume.restrict (ball x R)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_lt_top x R).ne
  have hmeas : AEStronglyMeasurable u (volume.restrict (ball x R)) :=
    (((hDG.1 ⟨0, hd0⟩).1).aestronglyMeasurable).mono_measure
      (Measure.restrict_mono hball le_rfl)
  have hu : MemLp u 2 (volume.restrict (ball x R)) := by
    refine MemLp.of_bound hmeas (|u x| + M₀) ?_
    refine (ae_restrict_iff' (measurableSet_ball' x R)).2 (ae_of_all _ fun x' hx' => ?_)
    rw [Real.norm_eq_abs]
    have := hosc' x' hx'
    have := abs_sub_abs_le_abs_sub (u x') (u x)
    linarith
  have hg : ∀ i, MemLp (fun x' => DG x' y i) 2 (volume.restrict (ball x R)) :=
    hDG.2.2 x R (by linarith)
  have hwg : HasWeakGradient (ball x R) u (fun x' => DG x' y) := hDG.1.mono hball
  have hdiv : HasWeakDivergence (ball x R) (fun x' => (a x').mulVec (DG x' y)) (fun _ => 0) :=
    TwoScale.hasWeakDivergence_mono hball hDG.2.1
  -- (3.17) from `3r/2` to `R`
  set ρ := 3 * r / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρR : ρ ≤ R := by linarith
  have hL := (hLip x R (by linarith) u (fun x' => DG x' y) hu hg hwg hdiv ρ hρ
    (by linarith) hρR).1
  have hB : scalarRms volume (ball x R) (fun z => u z - ⨍ w in ball x R, u w) ≤ 2 * M₀ :=
    scalarRms_sub_average_le_of_osc (volume_ball_lt_top x R).ne
      (hu.integrable one_le_two) hM₀0 hosc'
  set A := scalarRms volume (ball x ρ) (fun z => u z - ⨍ w in ball x ρ, u w) with hAdef
  have hA : A ≤ ρ * (CL / R * (2 * M₀)) := by
    have h1 : 1 / ρ * A ≤ CL / R * (2 * M₀) :=
      hL.trans (mul_le_mul_of_nonneg_left hB (by positivity))
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hρ] at h1
    linarith
  -- Caccioppoli from `r` to `ρ = 3r/2`
  have hρsub : ball x ρ ⊆ ball x R := fun w (hw : euclideanNorm (w - x) < ρ) =>
    show euclideanNorm (w - x) < R from lt_of_lt_of_le hw hρR
  have hrsub : ball x r ⊆ ball x ρ := fun w (hw : euclideanNorm (w - x) < r) =>
    show euclideanNorm (w - x) < ρ from lt_of_lt_of_le hw (by linarith)
  have hc := caccioppoli_ball hΛ a hr0 (by linarith : r < ρ) (v := u)
    (g := fun x' => DG x' y) (hu.mono_measure (Measure.restrict_mono hρsub le_rfl))
    (fun i => (hg i).mono_measure (Measure.restrict_mono hρsub le_rfl)) (hwg.mono hρsub)
    (TwoScale.hasWeakDivergence_mono hρsub hdiv) (⨍ w in ball x ρ, u w)
  have hVr : 0 < volume.real (ball x r) := by
    rw [volume_real_ball_t816 x hr0]
    exact mul_pos (pow_pos hr0 d) (PDE.volume_euclideanBall_toReal_pos 0 one_pos)
  have hVρ : 0 < volume.real (ball x ρ) := by
    rw [volume_real_ball_t816 x hρ]
    exact mul_pos (pow_pos hρ d) (PDE.volume_euclideanBall_toReal_pos 0 one_pos)
  have hratio : volume.real (ball x ρ) = (3 / 2) ^ d * volume.real (ball x r) := by
    rw [volume_real_ball_t816 x hρ, volume_real_ball_t816 x hr0, hρdef,
      show 3 * r / 2 = 3 / 2 * r by ring, mul_pow, mul_assoc]
  rw [setIntegral_sq_eq_t816 hVρ, ← hAdef, hratio,
    show 32 / (ρ - r) = 64 / r by rw [hρdef]; field_simp; ring] at hc
  -- the normalized gradient bound
  have hq : 0 ≤ 4 * Λ * (3 / 2) ^ d := by
    have : (0 : ℝ) < Λ := by linarith
    positivity
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hrms : vectorRms volume (ball x r) (fun x' => DG x' y) ≤
      Real.sqrt (4 * Λ * (3 / 2) ^ d) * (64 / r) * A := by
    unfold vectorRms
    rw [Real.sqrt_le_left (by positivity), setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hVr,
      mul_pow, mul_pow, Real.sq_sqrt hq]
    calc ∫ x' in ball x r, euclideanSq (DG x' y)
        ≤ 4 * Λ * (64 / r) ^ 2 * ((3 / 2) ^ d * volume.real (ball x r) * A ^ 2) := hc
      _ = _ := by ring
  have hfinal : Real.sqrt (4 * Λ * (3 / 2) ^ d) * (64 / r) * (ρ * (CL / R * (2 * M₀))) =
      256 * Real.sqrt (4 * Λ * (3 / 2) ^ d) * CL * C₇ * (4 : ℝ) ^ ((d : ℝ) - 2) *
        D ^ (1 - (d : ℝ)) := by
    have e1 : (D / 4) ^ (2 - (d : ℝ)) = D ^ (1 - (d : ℝ)) * D * (4 : ℝ) ^ ((d : ℝ) - 2) := by
      rw [Real.div_rpow hD.le (by norm_num), show (2 : ℝ) - d = (1 - d) + 1 by ring,
        Real.rpow_add hD, Real.rpow_one, show (1 - (d : ℝ)) + 1 = -((d : ℝ) - 2) by ring,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul]
    rw [hM₀, e1, hρdef, hRdef]
    field_simp
    ring
  have hgr : ∀ i, MemLp (fun x' => DG x' y i) 2 (volume.restrict (ball x r)) := fun i =>
    (hg i).mono_measure (Measure.restrict_mono (hrsub.trans hρsub) le_rfl)
  refine ⟨memLp_pi_iff.2 hgr, ?_⟩
  rw [setMeanLpNorm_eq_ofReal_vectorRms_t816
    (fun h => by simp [measureReal_def, h] at hVr) hgr]
  refine ENNReal.ofReal_le_ofReal (hrms.trans ?_)
  rw [← hfinal]
  exact mul_le_mul_of_nonneg_left hA (by positivity)

end Green

/-! ## (8.55) and (8.56) -/

/-- **Theorem 8.16, (8.55) and (8.56)**: the first two conjuncts of `theorem_8_16_statement`
(under the hypotheses they use). (8.55) is `green_gradient_le_of_osc` with the oscillation
bound (8.59) of `G(·, y)` on `B_{2|x-y|}(y) \ B_{¼|x-y|}(y)` (`ellipticGreenOf_osc_annulus_le`
with `r = ¼|x-y|`, `M = 8`); (8.56) is (8.55) at `(y, x)` (erratum 8.5-a). -/
theorem theorem_8_16_first_second (d : ℕ) (Λ α₁ K γ KH CL : ℝ) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hα₁ : 0 < α₁) (hK : 0 < K) (hγ : 0 < γ) (hKH : 0 < KH) (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DG : Vec d → Vec d → Vec d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP → NashAronsonUpperBound P α₁ K →
      NashHolderOscillation P γ KH →
      (∀ y, HasWeakGradient {y}ᶜ (fun x => ellipticGreenOf P x y) (fun x => DG x y) ∧
        HasWeakDivergence {y}ᶜ (fun x => (a x).mulVec (DG x y)) (fun _ => 0) ∧
        ∀ (x : Vec d) (R : ℝ), R < euclideanNorm (x - y) →
          ∀ i : Fin d, MemLp (fun x' => DG x' y i) 2 (volume.restrict (ball x R))) →
      (∀ x, 1 ≤ X x) → LipschitzEstimateAbove a X CL →
      (∀ x y : Vec d, X x < euclideanNorm (x - y) / 2 →
        ∀ r : ℝ, X x ≤ r → r ≤ euclideanNorm (x - y) / 2 →
          MemLp (fun x' => DG x' y) 2 (volume.restrict (ball x r)) ∧
          setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DG x' y)) ≤
            ENNReal.ofReal (C * euclideanNorm (x - y) ^ (1 - (d : ℝ)))) ∧
      (∀ x y : Vec d, X y < euclideanNorm (y - x) / 2 →
        ∀ r : ℝ, X y ≤ r → r ≤ euclideanNorm (y - x) / 2 →
          MemLp (fun y' => DG y' x) 2 (volume.restrict (ball y r)) ∧
          setMeanLpNorm volume (ball y r) 2 (fun y' => euclideanNorm (DG y' x)) ≤
            ENNReal.ofReal (C * euclideanNorm (y - x) ^ (1 - (d : ℝ)))) := by
  obtain ⟨C₇, hC₇, hosc⟩ := ellipticGreenOf_osc_annulus_le (Λ := Λ) (M := 8) hd hα₁ hK.le hγ
    hKH.le (by norm_num)
  have hs : 0 < Real.sqrt (4 * Λ * (3 / 2) ^ d) :=
    Real.sqrt_pos.2 (by have : (0 : ℝ) < Λ := by linarith
                        positivity)
  refine ⟨256 * Real.sqrt (4 * Λ * (3 / 2) ^ d) * CL * C₇ * (4 : ℝ) ^ ((d : ℝ) - 2),
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hs) hCL) hC₇) (by positivity), ?_⟩
  intro a P DxP DyP DG X hP hNA hNH hDG hX1 hLip
  have key : ∀ x y : Vec d, X x < euclideanNorm (x - y) / 2 →
      ∀ r : ℝ, X x ≤ r → r ≤ euclideanNorm (x - y) / 2 →
        MemLp (fun x' => DG x' y) 2 (volume.restrict (ball x r)) ∧
        setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DG x' y)) ≤
          ENNReal.ofReal (256 * Real.sqrt (4 * Λ * (3 / 2) ^ d) * CL * C₇ *
            (4 : ℝ) ^ ((d : ℝ) - 2) * euclideanNorm (x - y) ^ (1 - (d : ℝ))) :=
    fun x y hXD r hXr hrD =>
      green_gradient_le_of_osc hd hΛ hCL hC₇
        (hosc a P DxP DyP hP hNA hNH y (euclideanNorm (x - y) / 4) (by linarith [hX1 x]))
        (hDG y) hX1 hLip hXD hXr hrD
  exact ⟨key, fun x y hXD r hXr hrD => key y x hXD r hXr hrD⟩

end QSH
