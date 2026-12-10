import QuantitativeStochasticHomogenization.Ch08.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317JointRates
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorMeasurability
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleDeviationBound
import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition115
import QuantitativeStochasticHomogenization.AppC.NegativeSobolevMono
import QuantitativeStochasticHomogenization.Ch03.Sec02.Lemma34
import QuantitativeStochasticHomogenization.Ch03.Sec03.ExcessIteration
import QuantitativeStochasticHomogenization.Ch04.Sec01.HomogenizedFluxIdentification
import QuantitativeStochasticHomogenization.Ch04.Sec01.HomogenizedBounds
import QuantitativeStochasticHomogenization.AppB.TheoremB9
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallScaling
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientEstimates
import QuantitativeStochasticHomogenization.Ch01.Sec03.SubadditiveLimit
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Corrector

/-!
# Section 8.2: the stochastic input `E(ε) ≤ C ε^{β(d - s)}`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 8, Section 8.2, p. 309: the quantity `E(ε)` (`cauchyDirichletCorrectorError`) is estimated
using Lemma 3.17. This file proves `section_8_2_stochastic_input_statement`
(`section_8_2_stochastic_input`).

The correctors are those of `homogenizationDataExists`, in the linearized form of
`lemma_3_17_joint_rates`, whose bounds (3.85) hold on every ball `B_r` with `r ≥ X`. For
`ε X ≤ 1` the radius is `r = √d/ε ≥ 1/ε ≥ X`, so that `□_{1/ε} = ε⁻¹ □₀ ⊆ B_r`
(`inv_smul_triadicCube_zero_subset_ball`) with `|B_r| ≤ (2√d)^d |ε⁻¹ □₀|`
(`volume_real_ball_le_inv_smul_triadicCube_zero`). Both terms of `E(ε)` are then rescaled from
`ε⁻¹ □₀` to `□₀`:

* the corrector term: `‖ε φ̃^ε‖_{L̲²(□₀)} = ε ‖φ - (φ)_{ε⁻¹□₀}‖_{L̲²(ε⁻¹□₀)}`, the mean minimizes
  the distance to constants, and the oscillation on `ε⁻¹□₀` is at most `(2√d)^{d/2}` times the
  oscillation on `B_r` (`scalarRms_cubeNormalizedCorrector_le`);
* the flux term: the scaling (0.30) of the `H̲⁻¹` norm, the domain monotonicity and
  `H̲⁻¹ ≤ Ĥ̲⁻¹` (`vectorNegativeSobolevOneNorm_comp_inv_smul_triadicCube_le`).

Since `ε r^{1 - β(d - s)} ≤ √d ε^{β(d - s)}`, this gives `E(ε) ≤ C ε^{β(d - s)}`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The dilated cube `ε⁻¹ □₀` -/

/-- `ε⁻¹ □₀ ⊆ B_{√d/ε}`. -/
theorem inv_smul_triadicCube_zero_subset_ball (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ε⁻¹ • triadicCube d 0 ⊆ ball 0 (Real.sqrt d / ε) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
  have hy' : euclideanNorm (y - 0) < Real.sqrt d * (3 : ℝ) ^ 0 := triadicCube_subset_ball hd 0 hy
  show euclideanNorm (ε⁻¹ • y - 0) < Real.sqrt d / ε
  rw [sub_zero] at hy' ⊢
  rw [pow_zero, mul_one] at hy'
  rw [euclideanNorm_smul_eq_abs_mul, abs_of_pos (inv_pos.2 hε), div_eq_inv_mul]
  exact mul_lt_mul_of_pos_left hy' (inv_pos.2 hε)

/-- `|ε⁻¹ □₀| ≠ 0`. -/
theorem volume_inv_smul_triadicCube_zero_ne_zero {ε : ℝ} (hε : 0 < ε) :
    volume (ε⁻¹ • triadicCube d 0) ≠ 0 := by
  rw [Measure.addHaar_smul, Module.finrank_fin_fun, abs_of_pos (by positivity : 0 < ε⁻¹ ^ d)]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' (volume_triadicCube_ne_zero d 0)

/-- `|B_{√d/ε}| ≤ (2√d)^d |ε⁻¹ □₀|`. -/
theorem volume_real_ball_le_inv_smul_triadicCube_zero (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    volume.real (ball (0 : Vec d) (Real.sqrt d / ε)) ≤
      (2 * Real.sqrt d) ^ d * volume.real (ε⁻¹ • triadicCube d 0) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : 0 < Real.sqrt d / ε := div_pos (Real.sqrt_pos.2 hd0) hε
  have hB : volume.real (ball (0 : Vec d) (Real.sqrt d / ε)) ≤ (2 * (Real.sqrt d / ε)) ^ d :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (volume_ball_le 0 hr)
  rw [TwoScale.measureReal_smul_eq (inv_pos.2 hε), volumeReal_triadicCube, pow_zero, one_pow,
    mul_one]
  refine hB.trans (le_of_eq ?_)
  rw [div_eq_mul_inv, ← mul_assoc, mul_pow]

/-! ## The two terms of `E(ε)` -/

/-- **The corrector term of `E(ε)`**: for `φ ∈ L²(B_{√d/ε})`,
`‖ε φ̃^ε‖_{L̲²(□₀)} ≤ ε (2√d)^{d/2} (⨍_{B_{√d/ε}} |φ - (φ)_{B_{√d/ε}}|²)^{1/2}`, with
`φ̃^ε = φ(·/ε) - ⨍_{□₀} φ(·/ε)` (`cubeNormalizedCorrector`).

Difference of form (lc-chk3, 8 Dec, ra04 F1): `E(ε)` has `‖∇φ_{e_k}(·/ε)‖_{H⁻¹(□₀)}` (19141-19144), "estimate
it using Lemma 3.17" (19474); the approved `E(ε)` (RULING-8-2 item 3) has `‖εφ̃^ε_{e_k}‖_{L̲²(□₀)}`, bounded
here by the first term of (3.85), `‖φ − (φ)_{B_r}‖_{L̲²(B_r)}`, rescaled. -/
theorem scalarRms_cubeNormalizedCorrector_le (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) {φ : Vec d → ℝ}
    (hφ : MemLp φ 2 (volume.restrict (ball 0 (Real.sqrt d / ε)))) :
    scalarRms volume (triadicCube d 0) (fun x => ε * cubeNormalizedCorrector ε φ x) ≤
      ε * Real.sqrt ((2 * Real.sqrt d) ^ d) *
        Real.sqrt (ballOscillation φ (Real.sqrt d / ε)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : 0 < Real.sqrt d / ε := div_pos (Real.sqrt_pos.2 hd0) hε
  obtain ⟨T, hT⟩ : ∃ T : Set (Vec d), T = ε⁻¹ • triadicCube d 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Set (Vec d), B = ball 0 (Real.sqrt d / ε) := ⟨_, rfl⟩
  have hcube : ε • T = triadicCube d 0 := by rw [hT, smul_inv_smul₀ hε.ne']
  have hTB : T ⊆ B := by rw [hT, hB]; exact inv_smul_triadicCube_zero_subset_ball hd hε
  have hBt : volume B ≠ ⊤ := by rw [hB]; exact volume_ball_ne_top_of_pos 0 hr
  have hTt : volume T ≠ ⊤ := ne_top_of_le_ne_top hBt (measure_mono hTB)
  have hT0 : volume T ≠ 0 := by rw [hT]; exact volume_inv_smul_triadicCube_zero_ne_zero hε
  have hκ : volume.real B ≤ (2 * Real.sqrt d) ^ d * volume.real T := by
    rw [hT, hB]; exact volume_real_ball_le_inv_smul_triadicCube_zero hd hε
  rw [← hB] at hφ
  have hmean : ⨍ y in triadicCube d 0, φ (ε⁻¹ • y) = ⨍ y in T, φ y := by
    rw [← hcube, TwoScale.setAverage_smul_eq hε]
    simp only [inv_smul_smul₀ hε.ne']
  have hfun : (fun x => ε * cubeNormalizedCorrector ε φ x) =
      fun x => ε * (fun y => φ y - ⨍ z in T, φ z) (ε⁻¹ • x) := by
    funext x
    simp only [cubeNormalizedCorrector, hmean]
  rw [hfun, ← hcube]
  refine (le_of_eq (TwoScale.scalarRms_rescaled hε T (fun y => φ y - ⨍ z in T, φ z))).trans ?_
  have hφT : MemLp φ 2 (volume.restrict T) := hφ.mono_measure (Measure.restrict_mono hTB le_rfl)
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.2 hBt
  have h1 := scalarRms_sub_setAverage_le_sub_const hTt hφT (⨍ z in B, φ z)
  have h2 := scalarRms_le_sqrt_mul_of_subset hTB hT0 hBt hκ (by positivity)
    (g := fun p => φ p - ⨍ z in B, φ z) (hφ.sub (memLp_const _)).integrable_sq
  have h3 : scalarRms volume B (fun p => φ p - ⨍ z in B, φ z) =
      Real.sqrt (ballOscillation φ (Real.sqrt d / ε)) := by
    rw [hB]; rfl
  calc ε * scalarRms volume T (fun y => φ y - ⨍ z in T, φ z) ≤
        ε * (Real.sqrt ((2 * Real.sqrt d) ^ d) *
          scalarRms volume B (fun p => φ p - ⨍ z in B, φ z)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) hε.le
    _ = _ := by rw [h3]; ring

/-- **The flux term of `E(ε)`**: for a vector field `F`,
`‖F(·/ε)‖_{H̲⁻¹(□₀)} ≤ ε (2√d)^d ‖F‖_{Ĥ̲⁻¹(B_{√d/ε})}` (sums of the norms of the components), by
the scaling (0.30), the domain monotonicity of `H̲⁻¹` and `H̲⁻¹ ≤ Ĥ̲⁻¹`. -/
theorem vectorNegativeSobolevOneNorm_comp_inv_smul_triadicCube_le (hd : 1 ≤ d) {ε : ℝ}
    (hε : 0 < ε) (F : Vec d → Vec d) :
    vectorNegativeSobolevOneNorm 2 (triadicCube d 0) (fun x => F (ε⁻¹ • x)) ≤
      ENNReal.ofReal (ε * (2 * Real.sqrt d) ^ d) *
        vectorHatNegativeSobolevNorm (ball 0 (Real.sqrt d / ε)) F := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : 0 < Real.sqrt d / ε := div_pos (Real.sqrt_pos.2 hd0) hε
  obtain ⟨T, hT⟩ : ∃ T : Set (Vec d), T = ε⁻¹ • triadicCube d 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Set (Vec d), B = ball 0 (Real.sqrt d / ε) := ⟨_, rfl⟩
  have hcube : ε • T = triadicCube d 0 := by rw [hT, smul_inv_smul₀ hε.ne']
  have hTB : T ⊆ B := by rw [hT, hB]; exact inv_smul_triadicCube_zero_subset_ball hd hε
  have hBt : volume B ≠ ⊤ := by rw [hB]; exact volume_ball_ne_top_of_pos 0 hr
  have hTt : volume T ≠ ⊤ := ne_top_of_le_ne_top hBt (measure_mono hTB)
  have hT0 : volume T ≠ 0 := by rw [hT]; exact volume_inv_smul_triadicCube_zero_ne_zero hε
  have hB0 : volume B ≠ 0 := fun h => hT0 (measure_mono_null hTB h)
  have hTm : MeasurableSet T := by
    rw [hT]; exact (isOpen_triadicCube 0).measurableSet.const_smul₀ ε⁻¹
  have hBm : MeasurableSet B := by rw [hB]; exact measurableSet_ball' 0 _
  have hκ : volume.real B ≤ (2 * Real.sqrt d) ^ d * volume.real T := by
    rw [hT, hB]; exact volume_real_ball_le_inv_smul_triadicCube_zero hd hε
  have hTpos : 0 < volume.real T := ENNReal.toReal_pos hT0 hTt
  have hratio : ENNReal.ofReal (volume.real B / volume.real T) ≤
      ENNReal.ofReal ((2 * Real.sqrt d) ^ d) :=
    ENNReal.ofReal_le_ofReal ((div_le_iff₀ hTpos).2 hκ)
  rw [← hB]
  unfold vectorNegativeSobolevOneNorm vectorHatNegativeSobolevNorm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hA := TwoScale.negativeSobolevOneNorm_comp_inv_smul_le (by omega) hT0 hε
    (fun y => F y i)
  rw [hcube] at hA
  have hM := negativeSobolevOneNorm_le_of_subset hTB hTm hBm hT0 hBt 2 (fun y => F y i) 0
  have hH := negativeSobolevOneNorm_two_zero_le_hatNegativeSobolevNorm hB0 hBt (fun y => F y i)
  calc negativeSobolevOneNorm 2 (triadicCube d 0) (fun x => F (ε⁻¹ • x) i) 0 ≤
        ENNReal.ofReal ε * negativeSobolevOneNorm 2 T (fun y => F y i) 0 := hA
    _ ≤ ENNReal.ofReal ε * (ENNReal.ofReal ((2 * Real.sqrt d) ^ d) *
          hatNegativeSobolevNorm B (fun y => F y i)) := by
        gcongr
        exact hM.trans (mul_le_mul' hratio hH)
    _ = ENNReal.ofReal (ε * (2 * Real.sqrt d) ^ d) * hatNegativeSobolevNorm B (fun y => F y i) := by
        rw [ENNReal.ofReal_mul hε.le, mul_assoc]

/-- `ε (√d/ε)^{1 - γ} ≤ √d ε^γ` for `ε > 0`, `d ≥ 1` and `γ ≥ 0`. -/
theorem mul_rpow_sqrt_div_le {ε γ : ℝ} (hd : 1 ≤ d) (hε : 0 < ε) (hγ : 0 ≤ γ) :
    ε * (Real.sqrt d / ε) ^ (1 - γ) ≤ Real.sqrt d * ε ^ γ := by
  have hd1 : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast hd)
  have hpow : Real.sqrt d ^ (1 - γ) ≤ Real.sqrt d :=
    (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)).trans_eq (Real.rpow_one _)
  have h := Real.rpow_sub hε 1 (1 - γ)
  rw [Real.rpow_one, sub_sub_cancel] at h
  have hεγ : ε * (ε ^ (1 - γ))⁻¹ = ε ^ γ := by rw [h, div_eq_mul_inv]
  rw [Real.div_rpow (Real.sqrt_nonneg _) hε.le, div_eq_mul_inv, mul_left_comm, hεγ]
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

/-! ## The regime `ε X > 1` -/

private theorem euclideanSq_nonneg_si (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem sq_apply_le_euclideanSq_si (x : Vec d) (i : Fin d) : x i ^ 2 ≤ euclideanSq x := by
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

private theorem euclideanSq_add_le_si (x y : Vec d) :
    euclideanSq (x + y) ≤ 2 * (euclideanSq x + euclideanSq y) := by
  unfold euclideanSq dot
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (x i - y i)]

private theorem euclideanSq_sub_le_si (x y : Vec d) :
    euclideanSq (x - y) ≤ 2 * (euclideanSq x + euclideanSq y) := by
  unfold euclideanSq dot
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  nlinarith [sq_nonneg (x i + y i)]

private theorem euclideanNorm_sq_si (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x := by
  unfold euclideanNorm
  exact Real.sq_sqrt (euclideanSq_nonneg_si x)

/-- `ε⁻¹ □₀ = □_{1/ε}(0)`, the cube of side `1/ε`. -/
theorem inv_smul_triadicCube_zero_eq_cube {ε : ℝ} (hε : 0 < ε) :
    ε⁻¹ • triadicCube d 0 = cube 0 ε⁻¹ := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hε.ne'), inv_inv]
  simp only [triadicCube, cube, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo, pow_zero,
    Set.mem_ofPred_eq, Pi.zero_apply, sub_zero, Pi.smul_apply, smul_eq_mul]
  refine forall_congr' fun i => ?_
  have key : ε * (ε⁻¹ / 2) = 1 / 2 := by field_simp
  rw [abs_lt, ← key]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : ε * (-(ε⁻¹ / 2)) < ε * x i := by linarith
      exact lt_of_mul_lt_mul_left this hε.le
    · exact lt_of_mul_lt_mul_left (by linarith) hε.le
  · rintro ⟨h1, h2⟩
    have h1' := mul_lt_mul_of_pos_left h1 hε
    have h2' := mul_lt_mul_of_pos_left h2 hε
    constructor <;> linarith

/-- **The Poincaré inequality (1.43) on `ε⁻¹ □₀`**, normalized: for `u ∈ H¹_loc` with weak gradient
`Du`, `‖u - (u)_{ε⁻¹□₀}‖_{L̲²(ε⁻¹□₀)} ≤ √C ε⁻¹ ‖Du‖_{L̲²(ε⁻¹□₀)}` (`setIntegral_sq_sub_setAverage_le`
on the cube `□_{1/ε}(0)`). -/
theorem scalarRms_sub_setAverage_inv_smul_triadicCube_le (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {u : Vec d → ℝ} {Du : Vec d → Vec d} (hu : IsH1Loc u Du) :
    scalarRms volume (ε⁻¹ • triadicCube d 0) (fun y => u y - ⨍ z in ε⁻¹ • triadicCube d 0, u z) ≤
      Real.sqrt (cubePoincareConstant d) * ε⁻¹ *
        scalarRms volume (ε⁻¹ • triadicCube d 0) (fun y => euclideanNorm (Du y)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : 0 < Real.sqrt d / ε := div_pos (Real.sqrt_pos.2 hd0) hε
  have hsub : cube (0 : Vec d) ε⁻¹ ⊆ ball 0 (Real.sqrt d / ε) := by
    rw [← inv_smul_triadicCube_zero_eq_cube hε]
    exact inv_smul_triadicCube_zero_subset_ball hd hε
  rw [inv_smul_triadicCube_zero_eq_cube hε]
  have hH1 : H1 (cube (0 : Vec d) ε⁻¹) u Du :=
    ⟨(hu.1 _ hr).1.mono_measure (Measure.restrict_mono hsub le_rfl),
      (hu.1 _ hr).2.mono_measure (Measure.restrict_mono hsub le_rfl), hu.2.mono_univ⟩
  have hP := setIntegral_sq_sub_setAverage_le 0 (inv_pos.2 hε) hH1
  have hV := measureReal_nonneg (μ := volume) (s := cube (0 : Vec d) ε⁻¹)
  have hCp := cubePoincareConstant_nonneg d
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ⨍ y in cube (0 : Vec d) ε⁻¹, u y := ⟨_, rfl⟩
  rw [← hm] at hP ⊢
  unfold scalarRms
  simp only [euclideanNorm_sq_si]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  rw [show Real.sqrt (cubePoincareConstant d) * ε⁻¹ =
      Real.sqrt (cubePoincareConstant d * ε⁻¹ ^ 2) by
    rw [Real.sqrt_mul hCp, Real.sqrt_sq (inv_pos.2 hε).le], ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  calc _ ≤ (volume.real (cube (0 : Vec d) ε⁻¹))⁻¹ * (cubePoincareConstant d * ε⁻¹ ^ 2 *
        ∫ x in cube 0 ε⁻¹, euclideanSq (Du x)) :=
        mul_le_mul_of_nonneg_left hP (inv_nonneg.2 hV)
    _ = _ := by ring

/-- The corrector term of `E(ε)` on `ε⁻¹ □₀`: `‖ε φ̃^ε‖_{L̲²(□₀)} = ε ‖φ - (φ)_{ε⁻¹□₀}‖_{L̲²(ε⁻¹□₀)}`. -/
theorem scalarRms_cubeNormalizedCorrector_eq {ε : ℝ} (hε : 0 < ε) (φ : Vec d → ℝ) :
    scalarRms volume (triadicCube d 0) (fun x => ε * cubeNormalizedCorrector ε φ x) =
      ε * scalarRms volume (ε⁻¹ • triadicCube d 0)
        (fun y => φ y - ⨍ z in ε⁻¹ • triadicCube d 0, φ z) := by
  obtain ⟨T, hT⟩ : ∃ T : Set (Vec d), T = ε⁻¹ • triadicCube d 0 := ⟨_, rfl⟩
  rw [← hT]
  have hcube : ε • T = triadicCube d 0 := by rw [hT, smul_inv_smul₀ hε.ne']
  have hmean : ⨍ y in triadicCube d 0, φ (ε⁻¹ • y) = ⨍ y in T, φ y := by
    rw [← hcube, TwoScale.setAverage_smul_eq hε]
    simp only [inv_smul_smul₀ hε.ne']
  have hfun : (fun x => ε * cubeNormalizedCorrector ε φ x) =
      fun x => ε * (fun y => φ y - ⨍ z in T, φ z) (ε⁻¹ • x) := by
    funext x
    simp only [cubeNormalizedCorrector, hmean]
  rw [hfun, ← hcube]
  exact TwoScale.scalarRms_rescaled hε T (fun y => φ y - ⨍ z in T, φ z)

/-- The flux term of `E(ε)` by `H̲⁻¹ ≤ L̲²`: for `f ∈ L²(ε⁻¹□₀)`,
`‖f(·/ε)‖_{H̲⁻¹(□₀)} ≤ ε ‖f‖_{H̲⁻¹(ε⁻¹□₀)} ≤ ε |ε⁻¹□₀|^{1/d} ‖f‖_{L̲²(ε⁻¹□₀)} = ‖f‖_{L̲²(ε⁻¹□₀)}`. -/
theorem negativeSobolevOneNorm_comp_inv_smul_le_scalarRms (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict (ε⁻¹ • triadicCube d 0))) :
    negativeSobolevOneNorm 2 (triadicCube d 0) (fun x => f (ε⁻¹ • x)) 0 ≤
      ENNReal.ofReal (scalarRms volume (ε⁻¹ • triadicCube d 0) f) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨T, hT⟩ : ∃ T : Set (Vec d), T = ε⁻¹ • triadicCube d 0 := ⟨_, rfl⟩
  rw [← hT] at hf ⊢
  have hcube : ε • T = triadicCube d 0 := by rw [hT, smul_inv_smul₀ hε.ne']
  have hT0 : volume T ≠ 0 := by rw [hT]; exact volume_inv_smul_triadicCube_zero_ne_zero hε
  have hTreal : (volume T).toReal = ε⁻¹ ^ d := by
    rw [← measureReal_def, hT, TwoScale.measureReal_smul_eq (inv_pos.2 hε), volumeReal_triadicCube,
      pow_zero, one_pow, mul_one]
  have hTt : volume T ≠ ⊤ := by
    intro h
    rw [h, ENNReal.toReal_top] at hTreal
    exact (pow_pos (inv_pos.2 hε) d).ne' hTreal.symm
  have hA := TwoScale.negativeSobolevOneNorm_comp_inv_smul_le (by omega) hT0 hε f
  rw [hcube] at hA
  have hB := negativeSobolevOneNorm_two_le hT0 hTt hf
  rw [eLpMeanNormOn_two_eq_ofReal_scalarRms hT0 hf,
    ENNReal.toReal_ofReal (show 0 ≤ scalarRms volume T f from Real.sqrt_nonneg _)] at hB
  have hvol : (volume T).toReal ^ ((1 : ℝ) / d) = ε⁻¹ := by
    rw [hTreal, ← Real.rpow_natCast, ← Real.rpow_mul (inv_pos.2 hε).le,
      mul_one_div_cancel hd0.ne', Real.rpow_one]
  rw [hvol] at hB
  calc _ ≤ ENNReal.ofReal ε * negativeSobolevOneNorm 2 T f 0 := hA
    _ ≤ ENNReal.ofReal ε * ENNReal.ofReal (ε⁻¹ * scalarRms volume T f) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_mul hε.le, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]

/-- `|ε⁻¹ □₀| = ε^{-d}`. -/
theorem volumeReal_inv_smul_triadicCube_zero {ε : ℝ} (hε : 0 < ε) :
    volume.real (ε⁻¹ • triadicCube d 0) = ε⁻¹ ^ d := by
  rw [TwoScale.measureReal_smul_eq (inv_pos.2 hε), volumeReal_triadicCube, pow_zero, one_pow,
    mul_one]

theorem volume_inv_smul_triadicCube_zero_ne_top (ε : ℝ) :
    volume (ε⁻¹ • triadicCube d 0) ≠ ⊤ := by
  rw [Measure.addHaar_smul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (volume_triadicCube_ne_top d 0)

/-- `|(a(e + g) - aBar e)_i|² ≤ 6 Λ² (1 + |g|²)` for `|e| = 1`. -/
private theorem sq_flux_apply_le {Λ : ℝ} (a : CoefficientField d Λ) {aBar : Mat d}
    (haBar : ∀ v : Vec d, euclideanSq (aBar.mulVec v) ≤ Λ ^ 2 * euclideanSq v)
    (y e g : Vec d) (he : euclideanSq e = 1) (i : Fin d) :
    (((a y).mulVec (e + g) - aBar.mulVec e) i) ^ 2 ≤ 6 * Λ ^ 2 * (1 + euclideanSq g) := by
  have h1 := sq_apply_le_euclideanSq_si ((a y).mulVec (e + g) - aBar.mulVec e) i
  have h2 := euclideanSq_sub_le_si ((a y).mulVec (e + g)) (aBar.mulVec e)
  have h3 := euclideanSq_coefficient_mulVec_le_sq a y (e + g)
  have h4 := euclideanSq_add_le_si e g
  have h5 := haBar e
  rw [he] at h4 h5
  have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg Λ)
  nlinarith [mul_nonneg (sq_nonneg Λ) (euclideanSq_nonneg_si g)]

/-- `‖(a(e + G) - aBar e)_i‖_{L̲²(T)} ≤ 3 Λ (1 + ‖G‖_{L̲²(T)})` for `|e| = 1`. -/
private theorem scalarRms_flux_apply_le {Λ : ℝ} (hΛ : 0 ≤ Λ) (a : CoefficientField d Λ)
    {aBar : Mat d} (haBar : ∀ v : Vec d, euclideanSq (aBar.mulVec v) ≤ Λ ^ 2 * euclideanSq v)
    {T : Set (Vec d)} (hT0 : volume T ≠ 0) (hTt : volume T ≠ ⊤) {e : Vec d}
    (he : euclideanSq e = 1) {G : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict T)) (i : Fin d) :
    MemLp (fun y => ((a y).mulVec (e + G y) - aBar.mulVec e) i) 2 (volume.restrict T) ∧
      scalarRms volume T (fun y => ((a y).mulVec (e + G y) - aBar.mulVec e) i) ≤
        3 * Λ * (1 + scalarRms volume T (fun y => euclideanNorm (G y))) := by
  have : IsFiniteMeasure (volume.restrict T) := isFiniteMeasure_restrict.2 hTt
  have hVT : 0 < volume.real T := ENNReal.toReal_pos hT0 hTt
  have hh : MemLp (fun y => e + G y) 2 (volume.restrict T) := by
    have e1 : (fun y => e + G y) = (fun _ => e) + G := rfl
    rw [e1]
    exact (memLp_const e).add hG
  have hF : MemLp (fun y => ((a y).mulVec (e + G y) - aBar.mulVec e) i) 2
      (volume.restrict T) := by
    have e2 : (fun y => ((a y).mulVec (e + G y) - aBar.mulVec e) i) =
        (fun y => (a y).mulVec (e + G y) i) - fun _ => aBar.mulVec e i := rfl
    rw [e2]
    exact (memLp_coefficient_mulVec_apply a hh i).sub (memLp_const _)
  refine ⟨hF, ?_⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = scalarRms volume T (fun y => euclideanNorm (G y)) :=
    ⟨_, rfl⟩
  rw [← hρdef]
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; exact Real.sqrt_nonneg _
  have hgT : IntegrableOn (fun y => euclideanSq (G y)) T := integrable_euclideanSq_of_memLp hG
  have hint1 : IntegrableOn (fun y => (((a y).mulVec (e + G y) - aBar.mulVec e) i) ^ 2) T :=
    hF.integrable_sq
  have hint2 : IntegrableOn (fun y => 6 * Λ ^ 2 * (1 + euclideanSq (G y))) T :=
    ((integrable_const _).add hgT).const_mul _
  have hρ2 : ρ ^ 2 = ⨍ y in T, euclideanSq (G y) := by
    rw [hρdef]
    unfold scalarRms
    simp only [euclideanNorm_sq_si]
    refine Real.sq_sqrt ?_
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (integral_nonneg fun y => euclideanSq_nonneg_si _)
  have hmean : ⨍ y in T, (((a y).mulVec (e + G y) - aBar.mulVec e) i) ^ 2 ≤
      6 * Λ ^ 2 * (1 + ρ ^ 2) := by
    rw [hρ2, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    calc _ ≤ (volume.real T)⁻¹ * ∫ y in T, 6 * Λ ^ 2 * (1 + euclideanSq (G y)) :=
          mul_le_mul_of_nonneg_left
            (integral_mono hint1 hint2 fun y => sq_flux_apply_le a haBar y e (G y) he i)
            (inv_nonneg.2 measureReal_nonneg)
      _ = _ := by
          rw [integral_const_mul, integral_add (integrable_const _) hgT, setIntegral_const,
            smul_eq_mul, mul_one, mul_left_comm, mul_add, inv_mul_cancel₀ hVT.ne']
  unfold scalarRms
  refine Real.sqrt_le_iff.2 ⟨by positivity, hmean.trans ?_⟩
  nlinarith [sq_nonneg Λ, mul_nonneg (sq_nonneg Λ) hρ0]

/-- **One coordinate of `E(ε)` from the `L²` norm of the gradient on `ε⁻¹□₀`**: for `u ∈ H¹_loc`
with weak gradient `Du`, `|e| = 1` and `‖Du‖_{L̲²(ε⁻¹□₀)} ≤ M`,
`‖ε ũ^ε‖_{L̲²(□₀)} + ‖a(·/ε)(e + Du(·/ε)) - aBar e‖_{H̲⁻¹(□₀)} ≤ (√C_P + 3 d Λ)(1 + M)`: the
corrector term by the Poincaré inequality on `ε⁻¹□₀`
(`scalarRms_sub_setAverage_inv_smul_triadicCube_le`), the flux term by `H̲⁻¹ ≤ L̲²`
(`negativeSobolevOneNorm_comp_inv_smul_le_scalarRms`) and `|a(e + Du) - aBar e| ≤ Λ(2 + |Du|)`. -/
theorem corrector_flux_term_le (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 0 ≤ Λ) (a : CoefficientField d Λ)
    {aBar : Mat d} (haBar : ∀ v : Vec d, euclideanSq (aBar.mulVec v) ≤ Λ ^ 2 * euclideanSq v)
    {u : Vec d → ℝ} {Du : Vec d → Vec d} (hu : IsH1Loc u Du) {e : Vec d}
    (he : euclideanSq e = 1) {ε M : ℝ} (hε : 0 < ε)
    (hM : scalarRms volume (ε⁻¹ • triadicCube d 0) (fun y => euclideanNorm (Du y)) ≤ M) :
    ENNReal.ofReal (scalarRms volume (triadicCube d 0)
        (fun x => ε * cubeNormalizedCorrector ε u x)) +
      vectorNegativeSobolevOneNorm 2 (triadicCube d 0)
        (fun x => (a (ε⁻¹ • x)).mulVec (e + Du (ε⁻¹ • x)) - aBar.mulVec e) ≤
      ENNReal.ofReal ((Real.sqrt (cubePoincareConstant d) + 3 * d * Λ) * (1 + M)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hr : 0 < Real.sqrt d / ε := div_pos (Real.sqrt_pos.2 hd0) hε
  have hT0 := volume_inv_smul_triadicCube_zero_ne_zero (d := d) hε
  have hTt := volume_inv_smul_triadicCube_zero_ne_top (d := d) ε
  have hDuT : MemLp Du 2 (volume.restrict (ε⁻¹ • triadicCube d 0)) :=
    (hu.1 _ hr).2.mono_measure
      (Measure.restrict_mono (inv_smul_triadicCube_zero_subset_ball hd hε) le_rfl)
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ,
      ρ = scalarRms volume (ε⁻¹ • triadicCube d 0) (fun y => euclideanNorm (Du y)) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρdef]; exact Real.sqrt_nonneg _
  rw [← hρdef] at hM
  have hsCp := Real.sqrt_nonneg (cubePoincareConstant d)
  have hdΛ : 0 ≤ 3 * (d : ℝ) * Λ := mul_nonneg (by positivity) hΛ
  have hcorr : scalarRms volume (triadicCube d 0) (fun x => ε * cubeNormalizedCorrector ε u x) ≤
      Real.sqrt (cubePoincareConstant d) * ρ := by
    rw [scalarRms_cubeNormalizedCorrector_eq hε]
    have hP := scalarRms_sub_setAverage_inv_smul_triadicCube_le hd hε hu
    rw [← hρdef] at hP
    calc _ ≤ ε * (Real.sqrt (cubePoincareConstant d) * ε⁻¹ * ρ) :=
          mul_le_mul_of_nonneg_left hP hε.le
      _ = _ := by
          rw [mul_comm (Real.sqrt _) ε⁻¹, mul_assoc ε⁻¹, ← mul_assoc ε, mul_inv_cancel₀ hε.ne',
            one_mul]
  have hflux : vectorNegativeSobolevOneNorm 2 (triadicCube d 0)
      (fun x => (a (ε⁻¹ • x)).mulVec (e + Du (ε⁻¹ • x)) - aBar.mulVec e) ≤
      ENNReal.ofReal (d * (3 * Λ * (1 + ρ))) := by
    unfold vectorNegativeSobolevOneNorm
    calc _ ≤ ∑ _i : Fin d, ENNReal.ofReal (3 * Λ * (1 + ρ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          obtain ⟨hF, hFi⟩ := scalarRms_flux_apply_le hΛ a haBar hT0 hTt he hDuT i
          rw [← hρdef] at hFi
          exact (negativeSobolevOneNorm_comp_inv_smul_le_scalarRms hd hε hF).trans
            (ENNReal.ofReal_le_ofReal hFi)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
  have h3 : 0 ≤ (d : ℝ) * (3 * Λ * (1 + ρ)) :=
    mul_nonneg hd0.le (mul_nonneg (mul_nonneg (by norm_num) hΛ) (by linarith))
  have hfin : Real.sqrt (cubePoincareConstant d) * ρ + d * (3 * Λ * (1 + ρ)) ≤
      (Real.sqrt (cubePoincareConstant d) + 3 * d * Λ) * (1 + M) := by
    have h2 : Real.sqrt (cubePoincareConstant d) * ρ + d * (3 * Λ * (1 + ρ)) ≤
        (Real.sqrt (cubePoincareConstant d) + 3 * d * Λ) * (1 + ρ) := by
      nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) (add_nonneg hsCp hdΛ))
  calc _ ≤ ENNReal.ofReal (Real.sqrt (cubePoincareConstant d) * ρ) +
        ENNReal.ofReal (d * (3 * Λ * (1 + ρ))) :=
        add_le_add (ENNReal.ofReal_le_ofReal hcorr) hflux
    _ = ENNReal.ofReal (Real.sqrt (cubePoincareConstant d) * ρ + d * (3 * Λ * (1 + ρ))) :=
        (ENNReal.ofReal_add (mul_nonneg hsCp hρ0) h3).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfin

/-- **The volume ratio and (3.86)**: if `ε R > 1` and `‖G‖_{L̲²(B_{√d R})} ≤ C₀`, then
`‖G‖_{L̲²(ε⁻¹□₀)} ≤ (2√d)^{d/2} (ε R)^{d/2} C₀`, since `ε⁻¹□₀ ⊆ B_{√d/ε} ⊆ B_{√d R}` and
`|B_{√d R}| ≤ (2√d)^d (ε R)^d |ε⁻¹□₀|`. -/
theorem scalarRms_inv_smul_triadicCube_le_of_ball (hd : 1 ≤ d) {G : Vec d → Vec d}
    {R C₀ ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hεR : 1 < ε * R)
    (hG : MemLp G 2 (volume.restrict (ball 0 (Real.sqrt d * R))))
    (hC : Real.sqrt (⨍ x in ball 0 (Real.sqrt d * R), euclideanSq (G x)) ≤ C₀) :
    scalarRms volume (ε⁻¹ • triadicCube d 0) (fun y => euclideanNorm (G y)) ≤
      Real.sqrt ((2 * Real.sqrt d) ^ d) * (ε * R) ^ ((d : ℝ) / 2) * C₀ := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (2 * Real.sqrt d) ^ d := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  rw [← hK]
  obtain ⟨T, hT⟩ : ∃ T : Set (Vec d), T = ε⁻¹ • triadicCube d 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Set (Vec d), B = ball (0 : Vec d) (Real.sqrt d * R) := ⟨_, rfl⟩
  rw [← hT]
  rw [← hB] at hG hC
  have hrB : 0 < Real.sqrt d * R := by positivity
  have hεinv : ε⁻¹ < R := by
    rw [inv_eq_one_div, div_lt_iff₀ hε]
    linarith [mul_comm ε R]
  have hTB : T ⊆ B := by
    rw [hT, hB]
    refine (inv_smul_triadicCube_zero_subset_ball hd hε).trans fun x hx => ?_
    have hx' : euclideanNorm (x - 0) < Real.sqrt d / ε := hx
    show euclideanNorm (x - 0) < Real.sqrt d * R
    refine lt_of_lt_of_le hx' ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hεinv.le (Real.sqrt_nonneg _)
  have hBt : volume B ≠ ⊤ := by rw [hB]; exact volume_ball_ne_top_of_pos 0 hrB
  have hT0 : volume T ≠ 0 := by rw [hT]; exact volume_inv_smul_triadicCube_zero_ne_zero hε
  have hTreal : volume.real T = ε⁻¹ ^ d := by rw [hT]; exact volumeReal_inv_smul_triadicCube_zero hε
  have hκ : volume.real B ≤ K * (ε * R) ^ d * volume.real T := by
    have hBle : volume.real B ≤ (2 * (Real.sqrt d * R)) ^ d := by
      rw [hB]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) (volume_ball_le 0 hrB)
    refine hBle.trans (le_of_eq ?_)
    have e : (ε * R) ^ d * ε⁻¹ ^ d = R ^ d := by
      rw [← mul_pow]
      congr 1
      field_simp
    rw [hTreal, hK, mul_assoc, e, ← mul_pow, mul_assoc]
  have hs : Real.sqrt (K * (ε * R) ^ d) = Real.sqrt K * (ε * R) ^ ((d : ℝ) / 2) := by
    rw [Real.sqrt_mul hK0, Real.sqrt_eq_rpow ((ε * R) ^ d), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), mul_one_div]
  have hgB : IntegrableOn (fun y => euclideanNorm (G y) ^ 2) B := by
    simp only [euclideanNorm_sq_si]; exact integrable_euclideanSq_of_memLp hG
  have hρB : scalarRms volume B (fun y => euclideanNorm (G y)) ≤ C₀ := by
    unfold scalarRms
    simp only [euclideanNorm_sq_si]
    exact hC
  have h1 := scalarRms_le_sqrt_mul_of_subset hTB hT0 hBt hκ (by positivity) hgB
  rw [hs] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hρB (by positivity))

/-- **`E(ε)` in the regime `ε R > 1`**: if `‖∇φ_{e_k}‖_{L̲²(B_{√d R})} ≤ C₀` for every `k` ((3.86) at
`r = √d R ≥ R`), then `E(ε) ≤ d (√C_P + 3 d Λ)(1 + (2√d)^{d/2} C₀) (ε R)^{d/2}`
(`scalarRms_inv_smul_triadicCube_le_of_ball` and `corrector_flux_term_le` for each `k`). -/
theorem cauchyDirichletCorrectorError_le_of_one_lt_mul (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (a : CoefficientField d Λ) {aBar : Mat d}
    (haBar : ∀ v : Vec d, euclideanSq (aBar.mulVec v) ≤ Λ ^ 2 * euclideanSq v)
    {φ : Vec d → Vec d → ℝ} {Dφ : Vec d → Vec d → Vec d}
    (hφ : ∀ k : Fin d, IsH1Loc (φ (unitVector k)) (Dφ (unitVector k)))
    {R C₀ ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hεR : 1 < ε * R)
    (hgrad : ∀ k : Fin d, Real.sqrt (⨍ x in ball 0 (Real.sqrt d * R),
      euclideanSq (Dφ (unitVector k) x)) ≤ C₀) :
    cauchyDirichletCorrectorError a aBar ε φ Dφ ≤
      ENNReal.ofReal (d * ((Real.sqrt (cubePoincareConstant d) + 3 * d * Λ) *
        (1 + Real.sqrt ((2 * Real.sqrt d) ^ d) * C₀)) * (ε * R) ^ ((d : ℝ) / 2)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hrB : 0 < Real.sqrt d * R := by positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (2 * Real.sqrt d) ^ d := ⟨_, rfl⟩
  rw [← hK]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.sqrt (cubePoincareConstant d) + 3 * d * Λ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]; exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) hΛ)
  rw [← hc]
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (ε * R) ^ ((d : ℝ) / 2) := ⟨_, rfl⟩
  have ht1 : 1 ≤ t := by rw [ht]; exact Real.one_le_rpow hεR.le (by positivity)
  rw [← ht]
  have hterm : ∀ k : Fin d,
      ENNReal.ofReal (scalarRms volume (triadicCube d 0)
          (fun x => ε * cubeNormalizedCorrector ε (φ (unitVector k)) x)) +
        vectorNegativeSobolevOneNorm 2 (triadicCube d 0) (fun x =>
          (a (ε⁻¹ • x)).mulVec (unitVector k + Dφ (unitVector k) (ε⁻¹ • x)) -
            aBar.mulVec (unitVector k)) ≤
        ENNReal.ofReal (c * (1 + Real.sqrt K * C₀) * t) := by
    intro k
    have hC₀ : 0 ≤ C₀ := (Real.sqrt_nonneg _).trans (hgrad k)
    have he1 : euclideanSq (unitVector k : Vec d) = 1 := by
      simp [euclideanSq, dot, unitVector, Pi.single_apply]
    have hM := scalarRms_inv_smul_triadicCube_le_of_ball hd hR hε hεR ((hφ k).1 _ hrB).2
      (hgrad k)
    rw [← hK, ← ht] at hM
    refine (corrector_flux_term_le hd hΛ a haBar (hφ k) he1 hε hM).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [← hc]
    calc _ ≤ c * ((1 + Real.sqrt K * C₀) * t) :=
          mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (Real.sqrt_nonneg K) hC₀]) hc0
      _ = _ := by ring
  unfold cauchyDirichletCorrectorError
  calc _ ≤ ∑ _k : Fin d, ENNReal.ofReal (c * (1 + Real.sqrt K * C₀) * t) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = ENNReal.ofReal (d * (c * (1 + Real.sqrt K * C₀) * t)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
    _ = _ := by ring_nf

/-! ## The stochastic input -/

/-- **The stochastic input of Section 8.2**, `section_8_2_stochastic_input_statement`: from
Lemma 3.17 (`lemma_3_17_joint_rates`) with the correctors of `homogenizationDataExists`, the
bounds (3.85) on `B_r`, `r = √d/ε ≥ X`, rescaled to `□₀`.

Difference of form (lc-chk3, 8 Dec, ra04 F3): "define `X_s` in terms of `E(ε)` and estimate it using Lemma
3.17" (19474), with no statement printed; the library statement `1 ≤ X = O_s(C)` and `E(ε) ≤ Cε^{β(d−s)}` when
`εX ≤ 1` carries it, in the minimal-scale shape of Lemma 3.17. -/
theorem section_8_2_stochastic_input : section_8_2_stochastic_input_statement := by
  intro d Λ hd hΛ
  have hd1 : 1 ≤ d := by omega
  obtain ⟨β, hβ, hrates⟩ := lemma_3_17_joint_rates d hd Λ hΛ
  refine ⟨β, hβ, fun s hs hsd => ?_⟩
  obtain ⟨C₀, Cs, hC₀, hCs, h⟩ := hrates s hs hsd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hsq1 : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast hd1)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (2 * Real.sqrt d) ^ d := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; exact one_le_pow₀ (by linarith)
  have hsK : Real.sqrt K ≤ K := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℝ, A₀ = K * C₀ * Real.sqrt d := ⟨_, rfl⟩
  have hA₀0 : 0 ≤ A₀ := by rw [hA₀]; positivity
  refine ⟨max Cs (d * (2 * A₀)), lt_of_lt_of_le hCs (le_max_left _ _), fun P hP => ?_⟩
  let S : HomogenizationData P := Classical.choice (homogenizationDataExists d hd Λ hΛ P hP)
  obtain ⟨R, -, hRos, hR⟩ := h P hP S
  refine ⟨R, hRos.mono_scale (le_max_left _ _), ?_⟩
  have hwg := ae_all_iff.2 fun k : Fin d =>
    (S.linearize.corrector (unitVector k)).weak_gradient
  have hloc := ae_all_iff.2 fun k : Fin d =>
    (S.linearize.corrector (unitVector k)).locally_square_integrable
  have hharm := ae_all_iff.2 fun k : Fin d =>
    (S.linearize.corrector (unitVector k)).harmonic
  filter_upwards [hR, hwg, hloc, hharm] with a ha hwga hloca hharma
  refine ⟨ha.1, fun e => (S.linearize.corrector e).potential a,
    fun e => (S.linearize.corrector e).grad a,
    fun k => ⟨⟨hloca k, hwga k⟩, hharma k⟩, fun ε hε hεX => ?_⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = β * ((d : ℝ) - s) := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := by rw [hγ]; exact mul_nonneg hβ.le (by linarith)
  have hr : 0 < Real.sqrt d / ε := div_pos (Real.sqrt_pos.2 hd0) hε
  have hRr : R a ≤ Real.sqrt d / ε := by
    have h1 : R a ≤ 1 / ε := by
      rw [le_div_iff₀ hε]; linarith [mul_comm ε (R a)]
    exact h1.trans (div_le_div_of_nonneg_right hsq1 hε.le)
  have hεr := mul_rpow_sqrt_div_le hd1 hε hγ0
  have hA : 0 ≤ A₀ * ε ^ γ := mul_nonneg hA₀0 (by positivity)
  -- the bound of each term
  have hterm : ∀ k : Fin d,
      ENNReal.ofReal (scalarRms volume (triadicCube d 0)
          (fun x => ε * cubeNormalizedCorrector ε
            ((S.linearize.corrector (unitVector k)).potential a) x)) +
        vectorNegativeSobolevOneNorm 2 (triadicCube d 0) (fun x =>
          (a (ε⁻¹ • x)).mulVec (unitVector k +
            (S.linearize.corrector (unitVector k)).grad a (ε⁻¹ • x)) -
            (homogenizedMatrix P).mulVec (unitVector k)) ≤
        ENNReal.ofReal (2 * (A₀ * ε ^ γ)) := by
    intro k
    have hk1 : euclideanNorm (unitVector k : Vec d) = 1 := by
      simp [euclideanNorm, euclideanSq, dot, unitVector, Pi.single_apply]
    obtain ⟨hosc, -, hflux, -, -⟩ := ha.2 _ hRr (unitVector k) hk1
    rw [← hγ] at hosc hflux
    obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = C₀ * (Real.sqrt d / ε) ^ (1 - γ) := ⟨_, rfl⟩
    rw [← hB₀] at hosc hflux
    have hB₀ε : ε * B₀ ≤ C₀ * (Real.sqrt d * ε ^ γ) := by
      rw [hB₀, mul_left_comm]; exact mul_le_mul_of_nonneg_left hεr hC₀.le
    have h1 : scalarRms volume (triadicCube d 0) (fun x => ε * cubeNormalizedCorrector ε
        ((S.linearize.corrector (unitVector k)).potential a) x) ≤ A₀ * ε ^ γ := by
      refine (scalarRms_cubeNormalizedCorrector_le hd1 hε (hloca k _ hr).1).trans ?_
      rw [← hK]
      calc ε * Real.sqrt K * Real.sqrt (ballOscillation
            ((S.linearize.corrector (unitVector k)).potential a) (Real.sqrt d / ε)) ≤
          ε * K * B₀ := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hsK hε.le) hosc
              (Real.sqrt_nonneg _) (by positivity)
        _ = K * (ε * B₀) := by ring
        _ ≤ K * (C₀ * (Real.sqrt d * ε ^ γ)) :=
            mul_le_mul_of_nonneg_left hB₀ε (by linarith)
        _ = A₀ * ε ^ γ := by rw [hA₀]; ring
    have h2 := vectorNegativeSobolevOneNorm_comp_inv_smul_triadicCube_le hd1 hε (fun y =>
      (a y).mulVec (unitVector k + (S.linearize.corrector (unitVector k)).grad a y) -
        (homogenizedMatrix P).mulVec (unitVector k))
    rw [← hK] at h2
    have h3 : ENNReal.ofReal (ε * K) * ENNReal.ofReal B₀ ≤ ENNReal.ofReal (A₀ * ε ^ γ) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ε * K * B₀ = K * (ε * B₀) := by ring
        _ ≤ K * (C₀ * (Real.sqrt d * ε ^ γ)) :=
            mul_le_mul_of_nonneg_left hB₀ε (by linarith)
        _ = A₀ * ε ^ γ := by rw [hA₀]; ring
    calc _ ≤ ENNReal.ofReal (A₀ * ε ^ γ) + ENNReal.ofReal (A₀ * ε ^ γ) :=
          add_le_add (ENNReal.ofReal_le_ofReal h1)
            (h2.trans ((mul_le_mul_right hflux _).trans h3))
      _ = ENNReal.ofReal (2 * (A₀ * ε ^ γ)) := by
          rw [← ENNReal.ofReal_add hA hA, two_mul]
  unfold cauchyDirichletCorrectorError
  calc _ ≤ ∑ _k : Fin d, ENNReal.ofReal (2 * (A₀ * ε ^ γ)) := Finset.sum_le_sum fun k _ => hterm k
    _ = ENNReal.ofReal (d * (2 * (A₀ * ε ^ γ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
    _ ≤ ENNReal.ofReal (max Cs (d * (2 * A₀)) * ε ^ (β * ((d : ℝ) - s))) := by
        rw [← hγ]
        refine ENNReal.ofReal_le_ofReal ?_
        have := le_max_right Cs (d * (2 * A₀))
        calc (d : ℝ) * (2 * (A₀ * ε ^ γ)) = d * (2 * A₀) * ε ^ γ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)

/-- **The stochastic input of Section 8.2 on both regimes**: with the random scale `R` and the
correctors of `section_8_2_stochastic_input`, `E(ε) ≤ C ε^{β(d - s)}` for `ε R ≤ 1` (as there) and
`E(ε) ≤ C (ε R)^{d/2}` for `ε R > 1` (`cauchyDirichletCorrectorError_le_of_one_lt_mul`, from (3.86)
`‖∇φ_e‖_{L̲²(B_r)} ≤ C` at `r = √d R ≥ R`).

Filled gap: the print's E(ε) is bounded on εX_s > 1 by (3.86) and the volume ratio (ruling on E11,
9 Dec); the Poincaré step comes from the form of E(ε) in RULING-8-2 item 3. -/
theorem section_8_2_stochastic_input_two_regimes :
    ∀ (d : ℕ) (Λ : ℝ), 2 ≤ d → 1 < Λ → ∃ β : ℝ, 0 < β ∧
    ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s C ∧ ∀ᵐ a ∂P, 1 ≤ X a ∧
      ∃ (φ : Vec d → Vec d → ℝ) (Dφ : Vec d → Vec d → Vec d), IsCoordinateCorrectorFamily a φ Dφ ∧
        ∀ ε : ℝ, 0 < ε →
          (ε * X a ≤ 1 → cauchyDirichletCorrectorError a (homogenizedMatrix P) ε φ Dφ ≤
            ENNReal.ofReal (C * ε ^ (β * ((d : ℝ) - s)))) ∧
          (1 < ε * X a → cauchyDirichletCorrectorError a (homogenizedMatrix P) ε φ Dφ ≤
            ENNReal.ofReal (C * (ε * X a) ^ ((d : ℝ) / 2))) := by
  intro d Λ hd hΛ
  have hd1 : 1 ≤ d := by omega
  obtain ⟨β, hβ, hrates⟩ := lemma_3_17_joint_rates d hd Λ hΛ
  refine ⟨β, hβ, fun s hs hsd => ?_⟩
  obtain ⟨C₀, Cs, hC₀, hCs, h⟩ := hrates s hs hsd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
  have hsq1 : (1 : ℝ) ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast hd1)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (2 * Real.sqrt d) ^ d := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; exact one_le_pow₀ (by linarith)
  have hsK : Real.sqrt K ≤ K := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℝ, A₀ = K * C₀ * Real.sqrt d := ⟨_, rfl⟩
  have hA₀0 : 0 ≤ A₀ := by rw [hA₀]; positivity
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hCp := cubePoincareConstant_nonneg d
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = d * ((Real.sqrt (cubePoincareConstant d) + 3 * d * Λ) *
      (1 + Real.sqrt K * C₀)) := ⟨_, rfl⟩
  refine ⟨max Cs (max (d * (2 * A₀)) A₁), lt_of_lt_of_le hCs (le_max_left _ _), fun P hP => ?_⟩
  let S : HomogenizationData P := Classical.choice (homogenizationDataExists d hd Λ hΛ P hP)
  obtain ⟨R, -, hRos, hR⟩ := h P hP S
  refine ⟨R, hRos.mono_scale (le_max_left _ _), ?_⟩
  have hwg := ae_all_iff.2 fun k : Fin d =>
    (S.linearize.corrector (unitVector k)).weak_gradient
  have hloc := ae_all_iff.2 fun k : Fin d =>
    (S.linearize.corrector (unitVector k)).locally_square_integrable
  have hharm := ae_all_iff.2 fun k : Fin d =>
    (S.linearize.corrector (unitVector k)).harmonic
  filter_upwards [hR, hwg, hloc, hharm] with a ha hwga hloca hharma
  refine ⟨ha.1, fun e => (S.linearize.corrector e).potential a,
    fun e => (S.linearize.corrector e).grad a,
    fun k => ⟨⟨hloca k, hwga k⟩, hharma k⟩, fun ε hε => ⟨fun hεX => ?_, fun hεX => ?_⟩⟩
  rotate_left
  · -- the regime `ε R > 1`: (3.86) at `r = √d R`, the volume ratio and the Poincaré inequality
    have hRr : R a ≤ Real.sqrt d * R a := le_mul_of_one_le_left (by linarith [ha.1]) hsq1
    have hgrad : ∀ k : Fin d, Real.sqrt (⨍ x in ball 0 (Real.sqrt d * R a),
        euclideanSq ((S.linearize.corrector (unitVector k)).grad a x)) ≤ C₀ := fun k => by
      have hk1 : euclideanNorm (unitVector k : Vec d) = 1 := by
        simp [euclideanNorm, euclideanSq, dot, unitVector, Pi.single_apply]
      exact (ha.2 _ hRr (unitVector k) hk1).2.2.2.2
    refine (cauchyDirichletCorrectorError_le_of_one_lt_mul hd1 hΛ0 a
      (euclideanSq_homogenizedMatrix_mulVec_le hP hΛ0) (fun k => ⟨hloca k, hwga k⟩)
      (by linarith [ha.1]) hε hεX hgrad).trans ?_
    rw [← hK, ← hA₁]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
  -- the regime `ε R ≤ 1`, as in `section_8_2_stochastic_input`
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = β * ((d : ℝ) - s) := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := by rw [hγ]; exact mul_nonneg hβ.le (by linarith)
  have hr : 0 < Real.sqrt d / ε := div_pos (Real.sqrt_pos.2 hd0) hε
  have hRr : R a ≤ Real.sqrt d / ε := by
    have h1 : R a ≤ 1 / ε := by
      rw [le_div_iff₀ hε]; linarith [mul_comm ε (R a)]
    exact h1.trans (div_le_div_of_nonneg_right hsq1 hε.le)
  have hεr := mul_rpow_sqrt_div_le hd1 hε hγ0
  have hA : 0 ≤ A₀ * ε ^ γ := mul_nonneg hA₀0 (by positivity)
  -- the bound of each term
  have hterm : ∀ k : Fin d,
      ENNReal.ofReal (scalarRms volume (triadicCube d 0)
          (fun x => ε * cubeNormalizedCorrector ε
            ((S.linearize.corrector (unitVector k)).potential a) x)) +
        vectorNegativeSobolevOneNorm 2 (triadicCube d 0) (fun x =>
          (a (ε⁻¹ • x)).mulVec (unitVector k +
            (S.linearize.corrector (unitVector k)).grad a (ε⁻¹ • x)) -
            (homogenizedMatrix P).mulVec (unitVector k)) ≤
        ENNReal.ofReal (2 * (A₀ * ε ^ γ)) := by
    intro k
    have hk1 : euclideanNorm (unitVector k : Vec d) = 1 := by
      simp [euclideanNorm, euclideanSq, dot, unitVector, Pi.single_apply]
    obtain ⟨hosc, -, hflux, -, -⟩ := ha.2 _ hRr (unitVector k) hk1
    rw [← hγ] at hosc hflux
    obtain ⟨B₀, hB₀⟩ : ∃ B₀ : ℝ, B₀ = C₀ * (Real.sqrt d / ε) ^ (1 - γ) := ⟨_, rfl⟩
    rw [← hB₀] at hosc hflux
    have hB₀ε : ε * B₀ ≤ C₀ * (Real.sqrt d * ε ^ γ) := by
      rw [hB₀, mul_left_comm]; exact mul_le_mul_of_nonneg_left hεr hC₀.le
    have h1 : scalarRms volume (triadicCube d 0) (fun x => ε * cubeNormalizedCorrector ε
        ((S.linearize.corrector (unitVector k)).potential a) x) ≤ A₀ * ε ^ γ := by
      refine (scalarRms_cubeNormalizedCorrector_le hd1 hε (hloca k _ hr).1).trans ?_
      rw [← hK]
      calc ε * Real.sqrt K * Real.sqrt (ballOscillation
            ((S.linearize.corrector (unitVector k)).potential a) (Real.sqrt d / ε)) ≤
          ε * K * B₀ := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hsK hε.le) hosc
              (Real.sqrt_nonneg _) (by positivity)
        _ = K * (ε * B₀) := by ring
        _ ≤ K * (C₀ * (Real.sqrt d * ε ^ γ)) :=
            mul_le_mul_of_nonneg_left hB₀ε (by linarith)
        _ = A₀ * ε ^ γ := by rw [hA₀]; ring
    have h2 := vectorNegativeSobolevOneNorm_comp_inv_smul_triadicCube_le hd1 hε (fun y =>
      (a y).mulVec (unitVector k + (S.linearize.corrector (unitVector k)).grad a y) -
        (homogenizedMatrix P).mulVec (unitVector k))
    rw [← hK] at h2
    have h3 : ENNReal.ofReal (ε * K) * ENNReal.ofReal B₀ ≤ ENNReal.ofReal (A₀ * ε ^ γ) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ε * K * B₀ = K * (ε * B₀) := by ring
        _ ≤ K * (C₀ * (Real.sqrt d * ε ^ γ)) :=
            mul_le_mul_of_nonneg_left hB₀ε (by linarith)
        _ = A₀ * ε ^ γ := by rw [hA₀]; ring
    calc _ ≤ ENNReal.ofReal (A₀ * ε ^ γ) + ENNReal.ofReal (A₀ * ε ^ γ) :=
          add_le_add (ENNReal.ofReal_le_ofReal h1)
            (h2.trans ((mul_le_mul_right hflux _).trans h3))
      _ = ENNReal.ofReal (2 * (A₀ * ε ^ γ)) := by
          rw [← ENNReal.ofReal_add hA hA, two_mul]
  unfold cauchyDirichletCorrectorError
  calc _ ≤ ∑ _k : Fin d, ENNReal.ofReal (2 * (A₀ * ε ^ γ)) := Finset.sum_le_sum fun k _ => hterm k
    _ = ENNReal.ofReal (d * (2 * (A₀ * ε ^ γ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg d)]
    _ ≤ ENNReal.ofReal (max Cs (max (d * (2 * A₀)) A₁) * ε ^ (β * ((d : ℝ) - s))) := by
        rw [← hγ]
        refine ENNReal.ofReal_le_ofReal ?_
        have : (d : ℝ) * (2 * A₀) ≤ max Cs (max (d * (2 * A₀)) A₁) :=
          (le_max_left _ _).trans (le_max_right _ _)
        calc (d : ℝ) * (2 * (A₀ * ε ^ γ)) = d * (2 * A₀) * ε ^ γ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)


end QSH
