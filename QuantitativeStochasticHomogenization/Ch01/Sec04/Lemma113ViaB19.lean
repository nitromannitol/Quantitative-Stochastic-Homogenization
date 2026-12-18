import QuantitativeStochasticHomogenization.AppB.LemmaB19Proof

/-!
# Lemma 1.13 using the printed Neumann estimate (B.16)

The Neumann solution in (1.47) is constructed by the existing coercive
estimate. Lemma B.19 gives (1.48) directly. The remaining coordinate tests
and normalized pairing argument are those of Lemma 1.13.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal

noncomputable section

namespace QSH

open _root_.Homogenization (H1Function H1MeanZeroFunction originCube openCubeSet cubeAverage
  cubeVolume cubeFluctuation normalizedCubeMeasure cubeLpNorm vecDot basisVec)
open BaseExponent

variable {d : ℕ}

private theorem lemma_1_13_first_via_B19 [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (u : Vec d → ℝ) (g : Vec d → Vec d), H1 (triadicCube d m) u g →
      ENNReal.ofReal (scalarRms volume (triadicCube d m)
          (fun x => u x - ⨍ y in triadicCube d m, u y)) ≤
        ENNReal.ofReal C * vectorHatNegativeSobolevNorm (triadicCube d m) g := by
  obtain ⟨CN, hCN, hB19⟩ := lemma_B_19 d
  let C₀ := (2 * √(cubePoincareConstant d) + 1) * CN + 2
  have hC₀0 : 0 < C₀ := add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hCN) (by norm_num)
  refine ⟨C₀, hC₀0.le, fun m u g hu => ?_⟩
  have hK := cubePoincareConstant_nonneg d
  have hsK := Real.sqrt_nonneg (cubePoincareConstant d)
  have hQW : openCubeSet (originCube d (m : ℤ)) = triadicCube d m := openCubeSet_originCube_eq m
  have hW0 : volume (triadicCube d m) ≠ 0 := volume_triadicCube_ne_zero d m
  have hWt : volume (triadicCube d m) ≠ ⊤ := volume_triadicCube_ne_top d m
  have : IsFiniteMeasure (volume.restrict (triadicCube d m)) := isFiniteMeasure_restrict.mpr hWt
  have : IsFiniteMeasure (_root_.Homogenization.volumeMeasureOn
      (openCubeSet (originCube d (m : ℤ)))) := by
    rw [_root_.Homogenization.volumeMeasureOn, hQW]
    exact isFiniteMeasure_restrict.mpr hWt
  have hvol : 0 < volume.real (triadicCube d m) := ENNReal.toReal_pos hW0 hWt
  have h3m : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have hρ0 : 0 ≤ scalarRms volume (triadicCube d m) (fun x => u x - ⨍ y in triadicCube d m, u y) :=
    Real.sqrt_nonneg _
  rcases hρ0.eq_or_lt with hρz | hρpos
  · rw [← hρz, ENNReal.ofReal_zero]
    exact bot_le
  -- the Neumann solution and its Hessian
  have hF : MemLp u 2 (normalizedCubeMeasure (originCube d (m : ℤ))) :=
    hu.toH1Function.memL2_normalizedCubeMeasure
  have hFc : MemLp (cubeFluctuation (originCube d (m : ℤ)) u) 2
      (normalizedCubeMeasure (originCube d (m : ℤ))) := hF.sub (memLp_const _)
  have Wsol : _root_.Homogenization.MeanZeroNeumannPoissonSolution (originCube d (m : ℤ))
      (cubeFluctuation (originCube d (m : ℤ)) u) :=
    _root_.Homogenization.meanZeroNeumannPoissonSolutionOfCoerciveEstimate
      (originCube d (m : ℤ)) (cubeFluctuation (originCube d (m : ℤ)) u) hFc
  have hcav : cubeAverage (originCube d (m : ℤ)) u = ⨍ y in triadicCube d m, u y :=
    cubeAverage_originCube_eq m u
  have hres : volume.restrict (openCubeSet (originCube d (m : ℤ))) =
      volume.restrict (triadicCube d m) := by rw [hQW]
  let f := cubeFluctuation (originCube d (m : ℤ)) u
  have hfe : f = fun x => u x - ⨍ y in triadicCube d m, u y := by
    funext x
    simp only [f, cubeFluctuation, hcav]
  have hf : MemLp f 2 (volume.restrict (triadicCube d m)) := by
    rw [hfe]
    exact hu.1.sub (memLp_const _)
  have hmean : ∫ x in triadicCube d m, f x = 0 := by
    have h := _root_.Homogenization.cubeAverage_cubeFluctuation (originCube d (m : ℤ)) u
    change cubeAverage (originCube d (m : ℤ)) f = 0 at h
    rw [cubeAverage_originCube_eq, setAverage_eq, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hvol.ne')
  let w := Wsol.w.toH1Function
  have hwMem : MemLp w.toFun 2 (volume.restrict (triadicCube d m)) := by
    have h := w.memL2
    rw [_root_.Homogenization.MemL2On, hres] at h
    exact h
  have hwg : MemLp w.grad 2 (volume.restrict (triadicCube d m)) := by
    refine memLp_pi_iff.mpr fun i => ?_
    have h := w.gradMemL2 i
    rw [_root_.Homogenization.MemL2On, hres] at h
    exact h
  have hwgrad : HasWeakGradient (triadicCube d m) w.toFun w.grad := by
    have h : _root_.Homogenization.HasWeakGradientOn (triadicCube d m) w.toFun w.grad := by
      intro j φ hφ hc hs
      have h' := w.hasWeakGradient j φ hφ hc (by rwa [hQW])
      rw [hres] at h'
      exact h'
    exact hasWeakGradient_of_hasWeakGradientOn' h
      (IntegrableOn.locallyIntegrableOn (hwMem.integrable one_le_two))
      (fun j => IntegrableOn.locallyIntegrableOn ((hwg.eval j).integrable one_le_two))
  have hw : IsW1p (triadicCube d m) 2 w.toFun w.grad := ⟨hwMem, hwg, hwgrad⟩
  have hia : ∀ f : Vec d → ℝ, _root_.Homogenization.integralAverage
      (openCubeSet (originCube d (m : ℤ))) f = ⨍ x in triadicCube d m, f x := fun f => by
    rw [_root_.Homogenization.integralAverage, hQW, setAverage_eq, smul_eq_mul, measureReal_def]
  have hweak : ∀ φ Dφ, IsW1p (triadicCube d m) 2 φ Dφ →
      ∫ x in triadicCube d m, dot (w.grad x) (Dφ x) = ∫ x in triadicCube d m, f x * φ x := by
    intro φ Dφ hφ
    have hv : H1 (triadicCube d m) φ Dφ := hφ
    have he := Wsol.equation hv.toH1Function.toMeanZero
    simp only [_root_.Homogenization.H1Function.toMeanZero_toH1Function,
      _root_.Homogenization.H1Function.grad_subAverage,
      _root_.Homogenization.H1Function.subAverage_apply] at he
    rw [hres, hia] at he
    change (∫ x in triadicCube d m, dot (w.grad x) (Dφ x)) =
      ∫ x in triadicCube d m, f x * (φ x - ⨍ y in triadicCube d m, φ y) at he
    rw [he]
    simp_rw [mul_sub]
    have hprod : Integrable (fun x => f x * φ x) (volume.restrict (triadicCube d m)) :=
      hf.integrable_mul hφ.1
    have hconst : Integrable (fun x => f x * (⨍ y in triadicCube d m, φ y))
        (volume.restrict (triadicCube d m)) := (hf.integrable one_le_two).mul_const _
    rw [integral_sub hprod hconst, integral_mul_const, hmean, zero_mul, sub_zero]
  have hB := hB19 (0 : Vec d) ((3 : ℝ) ^ m) h3m
  rw [← triadicCube_eq_cube d m] at hB
  obtain ⟨H, hH, hbound⟩ := hB f hf hmean w.toFun w.grad hw hweak
  have hwi : ∀ i, H1 (triadicCube d m) (fun x => Wsol.w.toH1Function.grad x i) (H i) := hH.2
  have hrow : ∀ i, vectorRms volume (triadicCube d m) (H i) ≤ CN *
      scalarRms volume (triadicCube d m) (fun x => u x - ⨍ y in triadicCube d m, u y) := by
    intro i
    have hr := memLp_two_euclideanNorm (hwi i).2.1
    have hnorm : eLpNorm (fun x => euclideanNorm (H i x)) 2 (volume.restrict (triadicCube d m)) ≤
        ENNReal.ofReal CN * eLpNorm f 2 (volume.restrict (triadicCube d m)) := by
      refine (eLpNorm_mono_real hr.aestronglyMeasurable (fun x => ?_)).trans hbound
      rw [Real.norm_of_nonneg (euclideanNorm_nonneg _), euclideanNorm]
      apply Real.sqrt_le_sqrt
      simpa only [euclideanSq, dot, pow_two] using
        Finset.single_le_sum (f := fun k => ∑ j, H k x j ^ 2)
          (fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hr, eLpNorm_two_eq_ofReal_sqrt_integral_sq hf,
      show (fun x => euclideanNorm (H i x) ^ 2) = (fun x => euclideanSq (H i x)) by
        funext x; rw [sq_euclideanNorm], sqrt_setIntegral_euclideanSq_eq hW0 hWt,
      sqrt_setIntegral_sq_eq hW0 hWt, ← ENNReal.ofReal_mul hCN, hfe] at hnorm
    have hn := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hnorm
    exact (mul_le_mul_iff_of_pos_left (Real.sqrt_pos.mpr hvol)).mp (by
      simpa only [mul_left_comm] using hn)
  -- testing the equation with `u`
  have heq := Wsol.equation hu.toH1Function.toMeanZero
  simp only [_root_.Homogenization.H1Function.toMeanZero_toH1Function,
    _root_.Homogenization.H1Function.grad_subAverage,
    _root_.Homogenization.H1Function.subAverage_apply] at heq
  rw [hres, hia] at heq
  have heq' : ∫ x in triadicCube d m, ∑ i, Wsol.w.toH1Function.grad x i * g x i =
      ∫ x in triadicCube d m, (u x - ⨍ y in triadicCube d m, u y) *
        (u x - ⨍ y in triadicCube d m, u y) := by
    have h1 : ∫ x in triadicCube d m, ∑ i, Wsol.w.toH1Function.grad x i * g x i =
        ∫ x in triadicCube d m, (u x - cubeAverage (originCube d (m : ℤ)) u) *
          (u x - ⨍ y in triadicCube d m, u y) := heq
    rw [h1, hcav]
  -- Coordinate tests bound the averages of the components of ∇w.
  have hai : ∀ i, |⨍ x in triadicCube d m, Wsol.w.toH1Function.grad x i| ≤
      (3 : ℝ) ^ m * scalarRms volume (triadicCube d m)
        (fun x => u x - ⨍ y in triadicCube d m, u y) := by
    intro i
    have hcoord := H1_coord m i
    have heqi := hweak _ _ hcoord
    have hEq : (∫ x in triadicCube d m, Wsol.w.toH1Function.grad x i) =
        ∫ x in triadicCube d m, f x * x i := by
      simpa [w, dot, unitVector, Pi.single_apply] using heqi
    have hAvg : (⨍ x in triadicCube d m, Wsol.w.toH1Function.grad x i) =
        ⨍ x in triadicCube d m, f x * x i := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hEq]
    have hcs := abs_setAverage_mul_le hW0 hWt hf hcoord.1
    rw [eLpMeanNormOn_two_eq_ofReal_scalarRms hW0 hf,
      eLpMeanNormOn_two_eq_ofReal_scalarRms hW0 hcoord.1,
      ENNReal.toReal_ofReal (scalarRms_nonneg _ _), ENNReal.toReal_ofReal (scalarRms_nonneg _ _)] at hcs
    have hCoord : scalarRms volume (triadicCube d m) (fun x => x i) ≤ (3 : ℝ) ^ m := by
      have hI := setIntegral_mono_on hcoord.1.integrable_sq
        (integrableOn_const hWt (C := ((3 : ℝ) ^ m) ^ 2)) (isOpen_triadicCube m).measurableSet
        (fun x hx => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [mem_triadicCube_iff.mp hx i]) 2)
      rw [setIntegral_const, smul_eq_mul] at hI
      rw [scalarRms, setAverage_eq, smul_eq_mul, ← Real.sqrt_sq h3m.le]
      apply Real.sqrt_le_sqrt
      calc _ ≤ (volume.real (triadicCube d m))⁻¹ * (((3 : ℝ) ^ m) ^ 2 *
          volume.real (triadicCube d m)) :=
          mul_le_mul_of_nonneg_left (hI.trans_eq (mul_comm _ _)) (inv_pos.mpr hvol).le
        _ = _ := by field_simp
    rw [hAvg]
    refine hcs.trans ?_
    rw [hfe, mul_comm ((3 : ℝ) ^ m)]
    exact mul_le_mul_of_nonneg_left hCoord (scalarRms_nonneg _ _)
  -- the `H¹` norms of the components of `∇w`
  have hh1 : ∀ i, h1Norm (triadicCube d m) (fun x => Wsol.w.toH1Function.grad x i)
      (H i) ≤
      ((2 * √(cubePoincareConstant d) + 1) *
          CN + 2) *
        scalarRms volume (triadicCube d m) (fun x => u x - ⨍ y in triadicCube d m, u y) := by
    intro i
    have hwc : H1 (cube 0 ((3 : ℝ) ^ m)) (fun x => Wsol.w.toH1Function.grad x i)
        (H i) := by
      rw [← triadicCube_eq_cube d m]
      exact hwi i
    have hP := setIntegral_sq_sub_setAverage_le (0 : Vec d) h3m hwc
    rw [← triadicCube_eq_cube d m] at hP
    have hrms1 : scalarRms volume (triadicCube d m) (fun x => Wsol.w.toH1Function.grad x i -
        ⨍ y in triadicCube d m, Wsol.w.toH1Function.grad y i) ≤
        √(cubePoincareConstant d) * (3 : ℝ) ^ m *
          vectorRms volume (triadicCube d m) (H i) := by
      set a := ⨍ y in triadicCube d m, Wsol.w.toH1Function.grad y i with ha
      have hle : ⨍ x in triadicCube d m, (Wsol.w.toH1Function.grad x i - a) ^ 2 ≤
          cubePoincareConstant d * ((3 : ℝ) ^ m) ^ 2 *
            ⨍ x in triadicCube d m, euclideanSq (H i x) := by
        rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
        calc (volume.real (triadicCube d m))⁻¹ * ∫ x in triadicCube d m,
              (Wsol.w.toH1Function.grad x i - a) ^ 2
            ≤ (volume.real (triadicCube d m))⁻¹ * (cubePoincareConstant d * ((3 : ℝ) ^ m) ^ 2 *
                ∫ x in triadicCube d m, euclideanSq (H i x)) :=
              mul_le_mul_of_nonneg_left hP (inv_pos.mpr hvol).le
          _ = cubePoincareConstant d * ((3 : ℝ) ^ m) ^ 2 * ((volume.real (triadicCube d m))⁻¹ *
                ∫ x in triadicCube d m, euclideanSq (H i x)) := by ring
      rw [scalarRms, vectorRms]
      calc √(⨍ x in triadicCube d m, (Wsol.w.toH1Function.grad x i - a) ^ 2)
          ≤ √(cubePoincareConstant d * ((3 : ℝ) ^ m) ^ 2 *
              ⨍ x in triadicCube d m, euclideanSq (H i x)) := Real.sqrt_le_sqrt hle
        _ = √(cubePoincareConstant d) * (3 : ℝ) ^ m *
              √(⨍ x in triadicCube d m, euclideanSq (H i x)) := by
            rw [Real.sqrt_mul (mul_nonneg hK (sq_nonneg _)), Real.sqrt_mul hK, Real.sqrt_sq h3m.le]
    have hrms2 := scalarRms_le_two_mul hW0 hWt (hwi i).1
      (⨍ y in triadicCube d m, Wsol.w.toH1Function.grad y i)
    have hrowi := hrow i
    have hA : scalarRms volume (triadicCube d m) (fun x => Wsol.w.toH1Function.grad x i) ≤
        (3 : ℝ) ^ m * (2 * √(cubePoincareConstant d) *
          vectorRms volume (triadicCube d m) (H i) +
          2 * scalarRms volume (triadicCube d m) (fun x => u x - ⨍ y in triadicCube d m, u y)) := by
      have := hai i
      nlinarith
    have hA' := (inv_mul_le_iff₀ h3m).mpr hA
    rw [h1Norm, toReal_volume_triadicCube_rpow m]
    have h2 := mul_le_mul_of_nonneg_left hrowi (by positivity : (0 : ℝ) ≤ 2 * √(cubePoincareConstant d))
    nlinarith
  -- the pairing
  have hρ2 : scalarRms volume (triadicCube d m) (fun x => u x - ⨍ y in triadicCube d m, u y) ^ 2 =
      ∑ i, ⨍ x in triadicCube d m, g x i * Wsol.w.toH1Function.grad x i := by
    rw [scalarRms, Real.sq_sqrt (setAverage_nonneg_of_nonneg fun x => sq_nonneg _), setAverage_eq,
      smul_eq_mul]
    have h : ∫ x in triadicCube d m, (u x - ⨍ y in triadicCube d m, u y) ^ 2 =
        ∫ x in triadicCube d m, ∑ i, Wsol.w.toH1Function.grad x i * g x i := by
      rw [heq']
      congr 1
      funext x
      ring
    have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)), Integrable
        (fun x => Wsol.w.toH1Function.grad x i * g x i) (volume.restrict (triadicCube d m)) :=
      fun i _ => (hwi i).1.integrable_mul (hu.2.1.eval i)
    rw [h, integral_finsetSum _ hint, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [setAverage_eq, smul_eq_mul]
    congr 2
    funext x
    ring
  have hpair : ∀ i, ENNReal.ofReal |⨍ x in triadicCube d m, g x i * Wsol.w.toH1Function.grad x i| ≤
      hatNegativeSobolevNorm (triadicCube d m) (fun x => g x i) *
        ENNReal.ofReal (C₀ * scalarRms volume (triadicCube d m)
          (fun x => u x - ⨍ y in triadicCube d m, u y)) := fun i =>
    ofReal_abs_setAverage_mul_le (hwi i) (mul_pos hC₀0 hρpos) (hh1 i)
  have hmain : ENNReal.ofReal (scalarRms volume (triadicCube d m)
      (fun x => u x - ⨍ y in triadicCube d m, u y) ^ 2) ≤
      vectorHatNegativeSobolevNorm (triadicCube d m) g *
        ENNReal.ofReal (C₀ * scalarRms volume (triadicCube d m)
          (fun x => u x - ⨍ y in triadicCube d m, u y)) := by
    rw [hρ2]
    calc ENNReal.ofReal (∑ i, ⨍ x in triadicCube d m, g x i * Wsol.w.toH1Function.grad x i)
        ≤ ENNReal.ofReal (∑ i, |⨍ x in triadicCube d m, g x i * Wsol.w.toH1Function.grad x i|) :=
          ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ => le_abs_self _)
      _ = ∑ i, ENNReal.ofReal |⨍ x in triadicCube d m, g x i * Wsol.w.toH1Function.grad x i| :=
          ENNReal.ofReal_sum_of_nonneg fun i _ => abs_nonneg _
      _ ≤ ∑ i, hatNegativeSobolevNorm (triadicCube d m) (fun x => g x i) *
            ENNReal.ofReal (C₀ * scalarRms volume (triadicCube d m)
              (fun x => u x - ⨍ y in triadicCube d m, u y)) :=
          Finset.sum_le_sum fun i _ => hpair i
      _ = _ := by rw [← Finset.sum_mul]; rfl
  rw [pow_two, ENNReal.ofReal_mul hρ0, ENNReal.ofReal_mul hC₀0.le, ← mul_assoc] at hmain
  rw [mul_comm (ENNReal.ofReal C₀)]
  exact (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr hρpos).ne' ENNReal.ofReal_ne_top).mp
    hmain


/-- Lemma 1.13, (1.44) and (1.45), with (1.48) supplied by Lemma B.19. -/
theorem lemma_1_13_via_B19 [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (u : Vec d → ℝ) (g : Vec d → Vec d),
      (H1 (triadicCube d m) u g →
        ENNReal.ofReal (scalarRms volume (triadicCube d m)
            (fun x => u x - ⨍ y in triadicCube d m, u y)) ≤
          ENNReal.ofReal C * vectorHatNegativeSobolevNorm (triadicCube d m) g) ∧
      (H01 (triadicCube d m) u g →
        ENNReal.ofReal (scalarRms volume (triadicCube d m) u) ≤
          ENNReal.ofReal C * vectorHatNegativeSobolevNorm (triadicCube d m) g) := by
  obtain ⟨C₀, hC₀, hFirst⟩ := lemma_1_13_first_via_B19 (d := d)
  refine ⟨C₀ + 3 / 2, add_nonneg hC₀ (by norm_num), fun m v g => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · exact (hFirst m v g hv).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl)
  · have hW0 : volume (triadicCube d m) ≠ 0 := volume_triadicCube_ne_zero d m
    have hWt : volume (triadicCube d m) ≠ ⊤ := volume_triadicCube_ne_top d m
    have : IsFiniteMeasure (volume.restrict (triadicCube d m)) := isFiniteMeasure_restrict.mpr hWt
    have hvol : 0 < volume.real (triadicCube d m) := ENNReal.toReal_pos hW0 hWt
    have hH1 : H1 (triadicCube d m) v g := ⟨hv.1, hv.2.1, hv.2.2.1⟩
    have h44 := hFirst m v g hH1
    let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    have hint := setIntegral_eq_neg_of_H01_triadicCube m hv i₀
    have havg : |⨍ y in triadicCube d m, v y| = |⨍ x in triadicCube d m, g x i₀ * x i₀| := by
      rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hint, mul_neg, abs_neg]
    have hpair := ofReal_abs_setAverage_mul_le (f := fun x => g x i₀) (H1_coord m i₀)
      (by norm_num : (0 : ℝ) < 3 / 2) (h1Norm_coord_le m i₀)
    rw [← havg] at hpair
    -- `‖v‖ ≤ ‖v - (v)‖ + |(v)|`
    have hrms : scalarRms volume (triadicCube d m) v ≤
        scalarRms volume (triadicCube d m) (fun x => v x - ⨍ y in triadicCube d m, v y) +
          |⨍ y in triadicCube d m, v y| := by
      have hvc : MemLp (fun x => v x - ⨍ y in triadicCube d m, v y) 2
          (volume.restrict (triadicCube d m)) := hv.1.sub (memLp_const _)
      have h := scalarRms_add_le hvc (memLp_const (⨍ y in triadicCube d m, v y))
      have hc : scalarRms volume (triadicCube d m) (fun _ : Vec d => ⨍ y in triadicCube d m, v y) =
          |⨍ y in triadicCube d m, v y| := by
        rw [scalarRms, setAverage_const hW0 hWt, Real.sqrt_sq_eq_abs]
      rw [hc] at h
      simp only [sub_add_cancel] at h
      exact h
    have hsingle : hatNegativeSobolevNorm (triadicCube d m) (fun x => g x i₀) ≤
        vectorHatNegativeSobolevNorm (triadicCube d m) g :=
      Finset.single_le_sum (f := fun j => hatNegativeSobolevNorm (triadicCube d m) (fun x => g x j))
        (fun j _ => bot_le) (Finset.mem_univ i₀)
    calc ENNReal.ofReal (scalarRms volume (triadicCube d m) v)
        ≤ ENNReal.ofReal (scalarRms volume (triadicCube d m)
            (fun x => v x - ⨍ y in triadicCube d m, v y)) +
          ENNReal.ofReal |⨍ y in triadicCube d m, v y| := by
          rw [← ENNReal.ofReal_add (scalarRms_nonneg _ _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal hrms
      _ ≤ ENNReal.ofReal C₀ *
            vectorHatNegativeSobolevNorm (triadicCube d m) g +
          vectorHatNegativeSobolevNorm (triadicCube d m) g * ENNReal.ofReal (3 / 2) :=
          add_le_add h44 (hpair.trans (mul_le_mul' hsingle le_rfl))
      _ = _ := by
          rw [ENNReal.ofReal_add hC₀ (by norm_num)]
          ring

end QSH
