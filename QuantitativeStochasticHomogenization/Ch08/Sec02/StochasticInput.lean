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

end QSH
