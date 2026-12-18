import QuantitativeStochasticHomogenization.Ch01.Sec04.NecasExtension
import QuantitativeStochasticHomogenization.Ch01.Sec04.Lemma113
import QuantitativeStochasticHomogenization.Ch01.Sec04.Lemma116
import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition112
import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition115
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleDeviationBound
import QuantitativeStochasticHomogenization.Ch02.Sec02.CubeCaccioppoli
import QuantitativeStochasticHomogenization.Ch03.Sec03.FiniteSpanApproximation
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffOpenSet
import QuantitativeStochasticHomogenization.Ch03.Sec04.HatNegativeNormScaling
import QuantitativeStochasticHomogenization.AppC.GlobalCaccioppoli
import QuantitativeStochasticHomogenization.AppC.ReverseHolder

/-!
# The Nečas inequality on `□₀`

`‖u - (u)_{□₀}‖_{L̲²(□₀)} ≤ C ‖∇u‖_{H̲⁻¹(□₀)}` for `u ∈ H¹(□₀)` (Filled gap for (8.19)).

The function `w = u - (u)_{□₀}` is extended to `G ∈ H¹(□₁)` (`necasCubeExtension`) and cut off
by a smooth `χ` equal to one on `□₀`: `χ G ∈ H¹₀(□₁)`, so Lemma 1.13 bounds `‖w‖_{L̲²(□₀)}` by
the `Ĥ⁻¹(□₁)` norms of `∂_i(χ G) = χ ∂_i G + G ∂_i χ`. The first term is bounded by
`‖∂_i G‖_{H̲⁻¹(□₁)}`, hence by `‖∂_i u‖_{H̲⁻¹(□₀)}`; the second, after the dilation of `□₁` onto
`□_{r+1}`, by `3^{-r} ‖w‖_{L̲²(□₀)}` and the integrals of `G ∂_i χ` on the `3^{-r}`-subcubes
(Poincaré's inequality on the unit subcubes of `□_{r+1}`). A compactness argument on these
finitely many integrals concludes.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The `Ĥ⁻¹` norm and the subcubes -/

private theorem hat_add_le {U : Set (Vec d)} (hU : volume U ≠ ⊤) {f₁ f₂ : Vec d → ℝ}
    (h₁ : MemLp f₁ 2 (volume.restrict U)) (h₂ : MemLp f₂ 2 (volume.restrict U)) :
    hatNegativeSobolevNorm U (fun x => f₁ x + f₂ x) ≤
      hatNegativeSobolevNorm U f₁ + hatNegativeSobolevNorm U f₂ := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  unfold hatNegativeSobolevNorm
  refine iSup_le fun v => ?_
  have i1 := h₁.integrable_mul v.2.1.1
  have i2 := h₂.integrable_mul v.2.1.1
  calc ENNReal.ofReal |⨍ x in U, (f₁ x + f₂ x) * v.1.1 x|
      ≤ ENNReal.ofReal (|⨍ x in U, f₁ x * v.1.1 x| + |⨍ x in U, f₂ x * v.1.1 x|) := by
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [add_mul, setAverage_eq, smul_eq_mul]
        rw [integral_add (f := fun x => f₁ x * v.1.1 x) (g := fun x => f₂ x * v.1.1 x) i1 i2,
          mul_add]
        exact abs_add_le _ _
    _ ≤ _ := by
        rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact add_le_add (le_iSup_of_le v le_rfl) (le_iSup_of_le v le_rfl)

private theorem toReal_volume_cube (m : ℕ) :
    (volume (triadicCube d m)).toReal = ((3 : ℝ) ^ m) ^ d := by
  rw [← measureReal_def, volumeReal_triadicCube]

private theorem scalarRms_eq (U : Set (Vec d)) (f : Vec d → ℝ) :
    scalarRms volume U f = √((volume U).toReal⁻¹ * ∫ x in U, f x ^ 2) := by
  rw [scalarRms, setAverage_eq, smul_eq_mul, measureReal_def]

private theorem sqrt_integral_eq {U : Set (Vec d)} (hU : 0 < (volume U).toReal)
    (f : Vec d → ℝ) : √(∫ x in U, f x ^ 2) = √(volume U).toReal * scalarRms volume U f := by
  rw [scalarRms_eq, ← Real.sqrt_mul hU.le, ← mul_assoc, mul_inv_cancel₀ hU.ne', one_mul]

/-- `|∫_Q f| ≤ ‖f‖_{L²(□_m)}` on a unit subcube `Q` of `□_m`. -/
private theorem abs_setIntegral_partitionCube_le (m : ℕ) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (triadicCube d m))) (k : Fin d → Fin (3 ^ m)) :
    |∫ x in partitionCube 0 m k, f x| ≤
      √(volume (triadicCube d m)).toReal * scalarRms volume (triadicCube d m) f := by
  have hQW : partitionCube (d := d) 0 m k ⊆ triadicCube d m := by
    simpa using partitionCube_subset (d := d) 0 m k
  have hQ : volume (partitionCube (d := d) 0 m k) = 1 := by
    rw [← ENNReal.ofReal_toReal (volume_partitionCube_ne_top 0 m k), ← measureReal_def,
      volumeReal_partitionCube]; simp
  have : IsFiniteMeasure (volume.restrict (partitionCube (d := d) 0 m k)) :=
    isFiniteMeasure_restrict.mpr (by rw [hQ]; exact ENNReal.one_ne_top)
  have h1 := abs_setIntegral_mul_le (hf.mono_measure (Measure.restrict_mono hQW le_rfl))
    (memLp_const (1 : ℝ))
  simp only [mul_one, one_pow, setIntegral_const, smul_eq_mul, measureReal_def, hQ,
    ENNReal.toReal_one, Real.sqrt_one] at h1
  refine h1.trans ?_
  rw [← sqrt_integral_eq (by rw [toReal_volume_cube]; positivity)]
  exact Real.sqrt_le_sqrt (setIntegral_mono_set hf.integrable_sq
    (Eventually.of_forall fun x => sq_nonneg _) (ae_of_all _ fun x hx => hQW hx))

/-- **The `Ĥ⁻¹(□_m)` norm and the unit subcubes**:
`‖f‖_{Ĥ⁻¹(□_m)} ≤ √P ‖f‖_{L̲²(□_m)} + 3^m Σ_k |∫_{Q_k} f|`. -/
private theorem hat_le_grid [NeZero d] (m : ℕ) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (triadicCube d m))) :
    hatNegativeSobolevNorm (triadicCube d m) f ≤ ENNReal.ofReal
      (√(cubePoincareConstant d) * scalarRms volume (triadicCube d m) f +
        (3 : ℝ) ^ m * ∑ k : Fin d → Fin (3 ^ m), |∫ x in partitionCube 0 m k, f x|) := by
  set W := triadicCube d m
  set V := (volume W).toReal
  have hVe : V = ((3 : ℝ) ^ m) ^ d := toReal_volume_cube m
  have : IsFiniteMeasure (volume.restrict W) :=
    isFiniteMeasure_restrict.mpr (volume_triadicCube_ne_top d m)
  have hV0 : 0 < V := by rw [hVe]; positivity
  have hV1 : 1 ≤ √V := Real.one_le_sqrt.2 (by
    rw [hVe]; exact one_le_pow₀ (one_le_pow₀ (by norm_num)))
  have hQW : ∀ k, partitionCube (d := d) 0 m k ⊆ W := fun k => by
    simpa using partitionCube_subset (d := d) 0 m k
  refine hatNegativeSobolevNorm_le_ofReal fun v Dv hv hvn => ?_
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have e1 : V ^ ((-1 : ℝ) / d) = ((3 : ℝ) ^ m)⁻¹ := by
    rw [hVe, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (d : ℝ) * ((-1 : ℝ) / d) = -1 by field_simp, Real.rpow_neg_one]
  have r0 := scalarRms_nonneg W v
  have g0 : 0 ≤ vectorRms volume W Dv := Real.sqrt_nonneg _
  unfold h1Norm at hvn
  rw [e1] at hvn
  have hvr : scalarRms volume W v ≤ 3 ^ m := by
    have h : ((3 : ℝ) ^ m)⁻¹ * scalarRms volume W v ≤ 1 := by linarith
    rwa [inv_mul_le_iff₀ (by positivity), mul_one] at h
  have hgr : vectorRms volume W Dv ≤ 1 := by
    have : 0 ≤ ((3 : ℝ) ^ m)⁻¹ * scalarRms volume W v := by positivity
    linarith
  have hfv : IntegrableOn (fun x => f x * v x) W := hf.integrable_mul hv.1
  have hid : ∫ x in W, f x * v x = oscillationPairing 0 m f v +
      ∑ k, (⨍ x in partitionCube 0 m k, v x) * ∫ x in partitionCube 0 m k, f x := by
    have hs := setIntegral_triadicCube_eq_sum 0 m (f := fun x => f x * v x)
      (by rw [Nat.zero_add]; exact hfv)
    rw [Nat.zero_add] at hs
    rw [hs, oscillationPairing, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have iQ : IntegrableOn (fun x => f x * v x) (partitionCube 0 m k) := hfv.mono_set (hQW k)
    have iQf : IntegrableOn f (partitionCube 0 m k) :=
      (show IntegrableOn f W volume from hf.integrable one_le_two).mono_set (hQW k)
    simp only [mul_sub]
    rw [integral_sub iQ (iQf.mul_const _), integral_mul_const]
    ring
  have hvQ : ∀ k, |⨍ x in partitionCube 0 m k, v x| ≤ √V * 3 ^ m := by
    intro k
    have hQ : (volume (partitionCube (d := d) 0 m k)).toReal = 1 := by
      rw [← measureReal_def, volumeReal_partitionCube]; simp
    rw [setAverage_eq, measureReal_def, hQ, inv_one, one_smul]
    exact (abs_setIntegral_partitionCube_le m hv.1 k).trans
      (mul_le_mul_of_nonneg_left hvr (Real.sqrt_nonneg _))
  have hosc : |oscillationPairing 0 m f v| ≤ V * (√(cubePoincareConstant d) *
      scalarRms volume W f) := by
    refine (abs_oscillationPairing_zero_le m hf hv).trans ?_
    have eg : √(cubePoincareConstant d * ∫ x in W, euclideanSq (Dv x)) =
        √(cubePoincareConstant d) * (√V * vectorRms volume W Dv) := by
      rw [vectorRms, setAverage_eq, smul_eq_mul, measureReal_def, ← Real.sqrt_mul hV0.le,
        ← mul_assoc, mul_inv_cancel₀ hV0.ne', one_mul,
        Real.sqrt_mul (cubePoincareConstant_nonneg d)]
    rw [sqrt_integral_eq hV0, eg]
    calc √V * scalarRms volume W f * (√(cubePoincareConstant d) *
          (√V * vectorRms volume W Dv))
        = (√V * √V) * (√(cubePoincareConstant d) * scalarRms volume W f) *
            vectorRms volume W Dv := by ring
      _ ≤ (√V * √V) * (√(cubePoincareConstant d) * scalarRms volume W f) * 1 :=
          mul_le_mul_of_nonneg_left hgr (by have := scalarRms_nonneg W f; positivity)
      _ = _ := by rw [Real.mul_self_sqrt hV0.le, mul_one]
  have hsum : |∑ k, (⨍ x in partitionCube 0 m k, v x) * ∫ x in partitionCube 0 m k, f x| ≤
      √V * 3 ^ m * ∑ k, |∫ x in partitionCube 0 m k, f x| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hvQ k) (abs_nonneg _)
  have hVs : V⁻¹ * √V ≤ 1 := by
    rw [inv_mul_eq_div, Real.sqrt_div_self', one_div]; exact inv_le_one_of_one_le₀ hV1
  have hS : 0 ≤ (3 : ℝ) ^ m * ∑ k : Fin d → Fin (3 ^ m), |∫ x in partitionCube 0 m k, f x| := by
    positivity
  rw [setAverage_eq, smul_eq_mul, measureReal_def, hid, abs_mul, abs_inv, abs_of_pos hV0]
  calc V⁻¹ * |oscillationPairing 0 m f v +
        ∑ k, (⨍ x in partitionCube 0 m k, v x) * ∫ x in partitionCube 0 m k, f x|
      ≤ V⁻¹ * (V * (√(cubePoincareConstant d) * scalarRms volume W f) +
          √V * 3 ^ m * ∑ k, |∫ x in partitionCube 0 m k, f x|) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hosc hsum))
          (inv_nonneg.2 hV0.le)
    _ = √(cubePoincareConstant d) * scalarRms volume W f +
          (V⁻¹ * √V) * ((3 : ℝ) ^ m * ∑ k, |∫ x in partitionCube 0 m k, f x|) := by
        rw [mul_add, ← mul_assoc V⁻¹ V, inv_mul_cancel₀ hV0.ne', one_mul]; ring
    _ ≤ _ := by
        refine add_le_add le_rfl ?_
        calc (V⁻¹ * √V) * _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hVs hS
          _ = _ := one_mul _

private theorem smul_triadicCube (r : ℕ) :
    ((3 : ℝ) ^ r)⁻¹ • triadicCube d (r + 1) = triadicCube d 1 := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (by positivity), inv_inv, mem_triadicCube_iff,
    mem_triadicCube_iff]
  have h3 : (0 : ℝ) < 3 ^ r := by positivity
  refine forall_congr' fun i => ?_
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos h3, pow_succ]
  constructor <;> intro h <;> nlinarith [abs_nonneg (x i)]

private theorem memLp_scaled (r : ℕ) {h : Vec d → ℝ}
    (hh : MemLp h 2 (volume.restrict (triadicCube d 1))) :
    MemLp (fun y => h (((3 : ℝ) ^ r)⁻¹ • y)) 2 (volume.restrict (triadicCube d (r + 1))) := by
  have := MemLp.comp_smul_add_restrict (isOpen_triadicCube 1).measurableSet
    (isOpen_triadicCube (r + 1)).measurableSet (c := ((3 : ℝ) ^ r)⁻¹) (by positivity) 0
    (fun y hy => by
      rw [add_zero, ← smul_triadicCube (d := d) r]; exact smul_mem_smul_set hy) hh
  simpa using this

/-- **The lower-order term on `□₁`**: with `c = 3^{-r}`,
`‖h‖_{Ĥ⁻¹(□₁)} ≤ c √P ‖h‖_{L̲²(□₁)} + 3 Σ_k |∫_{Q_k} h(c ·)|` (`Q_k` the unit subcubes of
`□_{r+1}`). -/
private theorem hat_le_grid_one [NeZero d] (r : ℕ) {h : Vec d → ℝ}
    (hh : MemLp h 2 (volume.restrict (triadicCube d 1))) :
    hatNegativeSobolevNorm (triadicCube d 1) h ≤ ENNReal.ofReal
      (((3 : ℝ) ^ r)⁻¹ * √(cubePoincareConstant d) * scalarRms volume (triadicCube d 1) h +
        3 * ∑ k : Fin d → Fin (3 ^ (r + 1)),
          |∫ x in partitionCube 0 (r + 1) k, h (((3 : ℝ) ^ r)⁻¹ • x)|) := by
  set c : ℝ := ((3 : ℝ) ^ r)⁻¹
  have hc : 0 < c := by positivity
  have key := hatNegativeSobolevNorm_comp_inv_smul_le (Nat.pos_of_ne_zero (NeZero.ne d))
    (isOpen_triadicCube (r + 1)).measurableSet (volume_triadicCube_ne_top d _) hc
    (fun y => h (c • y))
  simp only [smul_inv_smul₀ hc.ne'] at key
  rw [smul_triadicCube] at key
  refine key.trans ?_
  have hg := hat_le_grid (r + 1) (memLp_scaled r hh)
  rw [TwoScale.scalarRms_comp_smul hc, smul_triadicCube] at hg
  refine (mul_le_mul' le_rfl hg).trans_eq ?_
  rw [← ENNReal.ofReal_mul hc.le]
  congr 1
  have : c * (3 : ℝ) ^ (r + 1) = 3 := by simp [c, pow_succ]
  rw [mul_add, ← mul_assoc, ← mul_assoc, this]

/-! ## The cutoff and the first term -/

private theorem exists_cut : ∃ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
    tsupport χ ⊆ triadicCube d 1 ∧ (∀ x ∈ triadicCube d 0, χ x = 1) ∧ (∀ x, |χ x| ≤ 1) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ j x, |coordinateDerivative j χ x| ≤ M := by
  let η := triadicCubeCutoff (d := d) 0
  have hb : ∀ j, ∃ C, ∀ x, ‖coordinateDerivative j η.toFun x‖ ≤ C := fun j =>
    (contDiff_top_coordinateDerivative η.smooth j).continuous.bounded_above_of_compact_support
      (HasCompactSupport.coordinateDerivative η.hasCompactSupport j)
  choose C hC using hb
  refine ⟨η.toFun, η.smooth, η.hasCompactSupport, by simpa using η.tsupport_subset,
    η.eq_one_on_inner, fun x => abs_le.2 ⟨by linarith [η.nonneg x], η.le_one x⟩, ∑ j, |C j|,
    by positivity, fun j x => (hC j x).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) (Finset.mem_univ j)))⟩

private theorem rms_mul_le {U : Set (Vec d)} (hU0 : volume U ≠ 0) (hUt : volume U ≠ ⊤)
    {f h : Vec d → ℝ} {M : ℝ} (hM : 0 ≤ M) (hf : MemLp f 2 (volume.restrict U))
    (hh : MemLp h 2 (volume.restrict U)) (hfh : ∀ x, |f x| ≤ M * |h x|) :
    scalarRms volume U f ≤ M * scalarRms volume U h := by
  have := toReal_eLpMeanNormOn_le_mul hU0 hUt hM hf.aestronglyMeasurable hh hfh
  rwa [eLpMeanNormOn_two_eq_ofReal_scalarRms hU0 hf, eLpMeanNormOn_two_eq_ofReal_scalarRms hU0 hh,
    ENNReal.toReal_ofReal (scalarRms_nonneg _ _), ENNReal.toReal_ofReal (scalarRms_nonneg _ _)]
    at this

/-- **The first term**: `‖χ f‖_{Ĥ⁻¹(□₁)} ≤ (1 + d (1 + 3M)) ‖f‖_{H̲⁻¹(□₁)}`. -/
theorem hatNegativeSobolevNorm_cutoff_mul_three [NeZero d] {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ triadicCube d 1) (hχ1 : ∀ x, |χ x| ≤ 1)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ j x, |coordinateDerivative j χ x| ≤ M) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (triadicCube d 1))) {H : ℝ} (hH0 : 0 ≤ H)
    (hH : negativeSobolevOneNorm 2 (triadicCube d 1) f 0 ≤ ENNReal.ofReal H) :
    hatNegativeSobolevNorm (triadicCube d 1) (fun x => χ x * f x) ≤
      ENNReal.ofReal (H * (1 + d * (1 + 3 * M))) := by
  set U := triadicCube d 1
  have hUt : volume U ≠ ⊤ := volume_triadicCube_ne_top d 1
  have hV : (volume U).toReal = 3 ^ d := by rw [toReal_volume_cube, pow_one]
  have hV0 : 0 < (volume U).toReal := by rw [hV]; positivity
  have hU0 : volume U ≠ 0 := fun h => by rw [h] at hV0; simp at hV0
  refine hatNegativeSobolevNorm_le_ofReal fun v Dv hv hvn => ?_
  have h01 := h01_cutoff_mul_of_isOpen (isOpen_triadicCube 1) hv.1 (fun j => hv.2.1.eval j)
    hv.2.2 hχ hχc hχU
  have hpair := abs_integral_pairing_le_of_h10 hUt hf (F := 0) (fun _ => MemLp.zero) hH0 hH
    h01.toH10Function
  have h0 : ∫ x in U, PDE.vecDot ((0 : Vec d → Vec d) x)
      (h01.toH10Function.toH1Function.grad x) = 0 := by simp [PDE.vecDot]
  rw [h0, sub_zero] at hpair
  have hI : ⨍ x in U, χ x * f x * v x =
      (volume U).toReal⁻¹ * ∫ x in U, f x * h01.toH10Function.toH1Function x := by
    rw [setAverage_eq, smul_eq_mul, measureReal_def]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show χ x * f x * v x = f x * (χ x * v x)
    ring
  -- the bounds of `v` from `h1Norm U v Dv ≤ 1`
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have e1 : (volume U).toReal ^ ((-1 : ℝ) / d) = 3⁻¹ := by
    rw [hV, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (d : ℝ) * ((-1 : ℝ) / d) = -1 by field_simp, Real.rpow_neg_one]
  have r0 := scalarRms_nonneg U v
  have g0 : 0 ≤ vectorRms volume U Dv := Real.sqrt_nonneg _
  unfold h1Norm at hvn
  rw [e1] at hvn
  have hT : h10TestNorm U h01.toH10Function ≤ 1 + d * (1 + 3 * M) := by
    unfold h10TestNorm
    change (volume U).toReal ^ (-(1 : ℝ) / d) *
        (PDE.eLpMeanNormOn U 2 (fun x => χ x * v x)).toReal +
      ∑ j, (PDE.eLpMeanNormOn U 2 (fun x => χ x * Dv x j + v x * coordinateDerivative j χ x)).toReal
        ≤ _
    rw [e1]
    have hmv := eLpMeanNormOn_two_eq_ofReal_scalarRms hU0 hv.1
    have hmD := eLpMeanNormOn_two_euclideanNorm_eq_vectorRms hU0 hv.2.1
    have bχ : ∀ x, |χ x * v x| ≤ 1 * |v x| := fun x => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hχ1 x) (abs_nonneg _)
    have t1 := toReal_eLpMeanNormOn_le_mul hU0 hUt zero_le_one
      (hχ.continuous.aestronglyMeasurable.mul hv.1.aestronglyMeasurable) hv.1 bχ
    rw [hmv, ENNReal.toReal_ofReal r0, one_mul] at t1
    have t2 : ∀ j, (PDE.eLpMeanNormOn U 2
        (fun x => χ x * Dv x j + v x * coordinateDerivative j χ x)).toReal ≤
        vectorRms volume U Dv + M * scalarRms volume U v := by
      intro j
      have hcd := (contDiff_top_coordinateDerivative hχ j).continuous.aestronglyMeasurable
        (μ := volume.restrict U)
      have m1 : MemLp (fun x => χ x * Dv x j) 2 (volume.restrict U) :=
        (hv.2.1.eval j).of_le (hχ.continuous.aestronglyMeasurable.mul
          (hv.2.1.eval j).aestronglyMeasurable) (Eventually.of_forall fun x => by
            simpa [abs_mul] using mul_le_of_le_one_left (abs_nonneg _) (hχ1 x))
      have m2 : MemLp (fun x => v x * coordinateDerivative j χ x) 2 (volume.restrict U) :=
        (hv.1.const_mul M).of_le (hv.1.aestronglyMeasurable.mul hcd)
          (Eventually.of_forall fun x => by
            simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0]
            rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hM j x) (abs_nonneg _))
      refine (toReal_eLpMeanNormOn_add_le hU0 hUt one_le_two m1 m2).trans (add_le_add ?_ ?_)
      · have := toReal_eLpMeanNormOn_le_mul hU0 hUt zero_le_one m1.aestronglyMeasurable
          (memLp_two_euclideanNorm hv.2.1) (fun x => by
            rw [abs_mul, abs_of_nonneg (show 0 ≤ euclideanNorm (Dv x) from Real.sqrt_nonneg _),
            one_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (hχ1 x) |>.trans
              (abs_apply_le_euclideanNorm _ j))
        rwa [hmD, ENNReal.toReal_ofReal g0, one_mul] at this
      · have := toReal_eLpMeanNormOn_le_mul hU0 hUt hM0 m2.aestronglyMeasurable hv.1 (fun x => by
          rw [abs_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left (hM j x) (abs_nonneg _))
        rwa [hmv, ENNReal.toReal_ofReal r0] at this
    have hr3 : scalarRms volume U v ≤ 3 := by linarith
    have hg1 : vectorRms volume U Dv ≤ 1 := by nlinarith
    calc _ ≤ 3⁻¹ * scalarRms volume U v + ∑ _j : Fin d, (vectorRms volume U Dv +
          M * scalarRms volume U v) :=
          add_le_add (mul_le_mul_of_nonneg_left t1 (by norm_num))
            (Finset.sum_le_sum fun j _ => t2 j)
      _ ≤ 1 + d * (1 + 3 * M) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have : vectorRms volume U Dv + M * scalarRms volume U v ≤ 1 + 3 * M := by nlinarith
          nlinarith [Nat.cast_nonneg (α := ℝ) d]
  rw [hI, abs_mul, abs_inv, abs_of_pos hV0]
  calc (volume U).toReal⁻¹ * |∫ x in U, f x * h01.toH10Function.toH1Function x|
      ≤ (volume U).toReal⁻¹ * ((volume U).toReal * (H * h10TestNorm U h01.toH10Function)) :=
        mul_le_mul_of_nonneg_left hpair (by positivity)
    _ = H * h10TestNorm U h01.toH10Function := by
      rw [← mul_assoc, inv_mul_cancel₀ hV0.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hT hH0

/-! ## The inequality up to the integrals on the subcubes -/

private theorem triadicCube_zero_subset_one : triadicCube d 0 ⊆ triadicCube d 1 := fun x hx => by
  rw [mem_triadicCube_iff] at hx ⊢
  intro i; have := hx i; norm_num at this ⊢; linarith

private theorem scalarRms_zero_le {w F : Vec d → ℝ}
    (hF : MemLp F 2 (volume.restrict (triadicCube d 1)))
    (hwF : ∀ x ∈ triadicCube d 0, F x = w x) :
    scalarRms volume (triadicCube d 0) w ≤
      √((3 : ℝ) ^ d) * scalarRms volume (triadicCube d 1) F := by
  have h0 : (volume (triadicCube d 0)).toReal = 1 := by rw [toReal_volume_cube]; simp
  have h1 : (volume (triadicCube d 1)).toReal = 3 ^ d := by rw [toReal_volume_cube, pow_one]
  rw [← h1, ← sqrt_integral_eq (by rw [h1]; positivity), scalarRms_eq, h0, inv_one, one_mul]
  refine Real.sqrt_le_sqrt ?_
  calc ∫ x in triadicCube d 0, w x ^ 2 = ∫ x in triadicCube d 0, F x ^ 2 :=
        setIntegral_congr_fun (isOpen_triadicCube 0).measurableSet fun x hx => by
          simp only [hwF x hx]
    _ ≤ _ := setIntegral_mono_set hF.integrable_sq (Eventually.of_forall fun x => sq_nonneg _)
        (ae_of_all _ fun x hx => triadicCube_zero_subset_one hx)

private theorem scalarRms_ext_le {w : Vec d → ℝ} {g : Vec d → Vec d}
    (hw : H1 (triadicCube d 0) w g) :
    scalarRms volume (triadicCube d 1) (necasCubeExtension w) ≤
      21 ^ d * scalarRms volume (triadicCube d 0) w := by
  have hG := (H1_necasCubeExtension hw).1
  rw [scalarRms_eq_mul_norm_toLp hG, scalarRms_eq_mul_norm_toLp hw.1, Lp.norm_toLp,
    Lp.norm_toLp, volumeReal_triadicCube, volumeReal_triadicCube]
  simp only [pow_zero, one_pow, inv_one, Real.sqrt_one, one_mul, pow_one, Real.sqrt_inv]
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hw.1.eLpNorm_ne_top)
    (eLpNorm_necasCubeExtension_le hw.1)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hb
  have h3 : (√((3 : ℝ) ^ d))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (one_le_pow₀ (by norm_num)))
  calc (√((3 : ℝ) ^ d))⁻¹ * (eLpNorm (necasCubeExtension w) 2
        (volume.restrict (triadicCube d 1))).toReal
      ≤ 1 * (eLpNorm (necasCubeExtension w) 2 (volume.restrict (triadicCube d 1))).toReal :=
        mul_le_mul_of_nonneg_right h3 ENNReal.toReal_nonneg
    _ ≤ _ := by simpa only [one_mul] using hb

/-- The integrals of `G ∂_i χ (3^{-r} ·)` on the unit subcubes of `□_{r+1}`, `G` the extension
of `w`. -/
private def gridIntegral (χ : Vec d → ℝ) (r : ℕ) (w : Vec d → ℝ)
    (p : Fin d × (Fin d → Fin (3 ^ (r + 1)))) : ℝ :=
  ∫ x in partitionCube 0 (r + 1) p.2, necasCubeExtension w (((3 : ℝ) ^ r)⁻¹ • x) *
    coordinateDerivative p.1 χ (((3 : ℝ) ^ r)⁻¹ • x)

private theorem memLp_ext_mul {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {M : ℝ}
    (hM : ∀ j x, |coordinateDerivative j χ x| ≤ M) {w : Vec d → ℝ} {g : Vec d → Vec d}
    (hw : H1 (triadicCube d 0) w g) (j : Fin d) :
    MemLp (fun x => necasCubeExtension w x * coordinateDerivative j χ x) 2
      (volume.restrict (triadicCube d 1)) :=
  ((H1_necasCubeExtension hw).1.const_mul M).of_le
    ((H1_necasCubeExtension hw).1.aestronglyMeasurable.mul
    (contDiff_top_coordinateDerivative hχ j).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((abs_nonneg _).trans (hM j x))]
      rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hM j x) (abs_nonneg _))

private theorem rms_ext_mul_le [NeZero d] {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ j x, |coordinateDerivative j χ x| ≤ M) {w : Vec d → ℝ}
    {g : Vec d → Vec d} (hw : H1 (triadicCube d 0) w g) (j : Fin d) :
    scalarRms volume (triadicCube d 1) (fun x => necasCubeExtension w x *
      coordinateDerivative j χ x) ≤ M * (21 ^ d * scalarRms volume (triadicCube d 0) w) := by
  have hU0 : volume (triadicCube d 1) ≠ 0 := by
    rw [← ENNReal.ofReal_toReal (volume_triadicCube_ne_top d 1), toReal_volume_cube]; simp
  refine (rms_mul_le hU0 (volume_triadicCube_ne_top d 1) hM0 (memLp_ext_mul hχ hM hw j)
    (H1_necasCubeExtension hw).1 fun x => ?_).trans
    (mul_le_mul_of_nonneg_left (scalarRms_ext_le hw) hM0)
  rw [abs_mul, mul_comm M]; exact mul_le_mul_of_nonneg_left (hM j x) (abs_nonneg _)

private theorem abs_gridIntegral_le [NeZero d] {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ j x, |coordinateDerivative j χ x| ≤ M) (r : ℕ)
    {w : Vec d → ℝ} {g : Vec d → Vec d} (hw : H1 (triadicCube d 0) w g) (p) :
    |gridIntegral χ r w p| ≤ √(volume (triadicCube d (r + 1))).toReal *
      (M * (21 ^ d * scalarRms volume (triadicCube d 0) w)) := by
  have h := abs_setIntegral_partitionCube_le (r + 1) (memLp_scaled r (memLp_ext_mul hχ hM hw p.1))
    p.2
  rw [TwoScale.scalarRms_comp_smul (c := ((3 : ℝ) ^ r)⁻¹) (by positivity)
    (triadicCube d (r + 1)) (fun x => necasCubeExtension w x * coordinateDerivative p.1 χ x),
    smul_triadicCube] at h
  exact h.trans (mul_le_mul_of_nonneg_left (rms_ext_mul_le hχ hM0 hM hw p.1) (Real.sqrt_nonneg _))

private theorem gridIntegral_sub {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {M : ℝ}
    (hM : ∀ j x, |coordinateDerivative j χ x| ≤ M) (r : ℕ) {w₁ w₂ : Vec d → ℝ}
    {g₁ g₂ : Vec d → Vec d} (h₁ : H1 (triadicCube d 0) w₁ g₁) (h₂ : H1 (triadicCube d 0) w₂ g₂)
    (p) : gridIntegral χ r (fun x => w₁ x - w₂ x) p =
      gridIntegral χ r w₁ p - gridIntegral χ r w₂ p := by
  have hQ : partitionCube (d := d) 0 (r + 1) p.2 ⊆ triadicCube d (r + 1) := by
    simpa using partitionCube_subset (d := d) 0 (r + 1) p.2
  have : IsFiniteMeasure (volume.restrict (triadicCube d (r + 1))) :=
    isFiniteMeasure_restrict.mpr (volume_triadicCube_ne_top d (r + 1))
  have i : ∀ {w g}, H1 (triadicCube d 0) w g → IntegrableOn (fun x => necasCubeExtension w
      (((3 : ℝ) ^ r)⁻¹ • x) * coordinateDerivative p.1 χ (((3 : ℝ) ^ r)⁻¹ • x))
      (partitionCube 0 (r + 1) p.2) := fun hw =>
    (show IntegrableOn _ (triadicCube d (r + 1)) volume from
      (memLp_scaled r (memLp_ext_mul hχ hM hw p.1)).integrable one_le_two).mono_set hQ
  rw [gridIntegral, gridIntegral, gridIntegral, ← integral_sub (i h₁) (i h₂),
    necasCubeExtension_sub]
  simp only [sub_mul]

/-- **The inequality up to the integrals on the subcubes**:
`‖w‖_{L̲²(□₀)} ≤ K₁ Σ_i ‖∂_i w‖_{H̲⁻¹(□₀)} + K₂ (3^{-r} ‖w‖_{L̲²(□₀)} + Σ_p |I_p(w)|)`. -/
private theorem key [NeZero d] {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ triadicCube d 1)
    (hχ0 : ∀ x ∈ triadicCube d 0, χ x = 1) (hχ1 : ∀ x, |χ x| ≤ 1) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ j x, |coordinateDerivative j χ x| ≤ M) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ ∀ (r : ℕ) (w : Vec d → ℝ) (g : Vec d → Vec d)
      (H : Fin d → ℝ), H1 (triadicCube d 0) w g → (∀ i, 0 ≤ H i) →
      (∀ i, negativeSobolevOneNorm 2 (triadicCube d 0) (fun x => g x i) 0 ≤
        ENNReal.ofReal (H i)) →
      scalarRms volume (triadicCube d 0) w ≤ K₁ * ∑ i, H i +
        K₂ * (((3 : ℝ) ^ r)⁻¹ * scalarRms volume (triadicCube d 0) w +
          ∑ p, |gridIntegral χ r w p|) := by
  obtain ⟨C, hC0, hC⟩ := lemma_1_13 (d := d)
  set KA := 1 + (d : ℝ) * (1 + 3 * M)
  set P := √(cubePoincareConstant d)
  have hKA : 0 ≤ KA := by dsimp [KA]; positivity
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  refine ⟨√((3 : ℝ) ^ d) * C * (KA * (3 * 23 ^ d)),
    √((3 : ℝ) ^ d) * C * (d * (P * (M * 21 ^ d)) + 3), by positivity, by positivity,
    fun r w g H hw hH0 hH => ?_⟩
  set G := necasCubeExtension w
  set DG := necasCubeExtensionGrad g
  have hG := H1_necasCubeExtension hw
  have hF := h01_cutoff_mul_of_isOpen (isOpen_triadicCube 1) hG.1 (fun j => hG.2.1.eval j)
    hG.2.2 hχ hχc hχU
  have hlow := scalarRms_zero_le (w := w) hF.1 fun x hx => by
    simp only [hχ0 x hx, one_mul, necasCubeExtension_eq_of_mem w hx]
  have h113 := (hC 1 _ _).2 hF
  set c : ℝ := ((3 : ℝ) ^ r)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hUt := volume_triadicCube_ne_top d 1
  have hA : ∀ i, hatNegativeSobolevNorm (triadicCube d 1) (fun x => χ x * DG x i) ≤
      ENNReal.ofReal (3 * 23 ^ d * H i * KA) := fun i =>
    hatNegativeSobolevNorm_cutoff_mul_three hχ hχc hχU hχ1 hM0 hM (hG.2.1.eval i) (by have := hH0 i; positivity)
      ((negativeSobolevOneNorm_necasCubeExtensionGrad_le hw i).trans (by
        calc _ ≤ ENNReal.ofReal (3 * 23 ^ d) * ENNReal.ofReal (H i) :=
                mul_le_mul' le_rfl (hH i)
          _ = ENNReal.ofReal (3 * 23 ^ d * H i) := (ENNReal.ofReal_mul (by positivity)).symm))
  have hB : ∀ i, hatNegativeSobolevNorm (triadicCube d 1)
      (fun x => G x * coordinateDerivative i χ x) ≤ ENNReal.ofReal
        (c * P * (M * (21 ^ d * scalarRms volume (triadicCube d 0) w)) +
          3 * ∑ k, |gridIntegral χ r w (i, k)|) := fun i =>
    (hat_le_grid_one r (memLp_ext_mul hχ hM hw i)).trans (ENNReal.ofReal_le_ofReal
      (add_le_add (mul_le_mul_of_nonneg_left (rms_ext_mul_le hχ hM0 hM hw i)
        (show 0 ≤ c * P from mul_nonneg hc (Real.sqrt_nonneg _))) le_rfl))
  have hsum : vectorHatNegativeSobolevNorm (triadicCube d 1)
      (fun x => χ x • DG x + G x • gradient χ x) ≤ ENNReal.ofReal (∑ i,
        (3 * 23 ^ d * H i * KA + (c * P * (M * (21 ^ d * scalarRms volume (triadicCube d 0) w)) +
          3 * ∑ k, |gridIntegral χ r w (i, k)|))) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by
      have := hH0 i; have := scalarRms_nonneg (triadicCube d 0) w; positivity]
    refine Finset.sum_le_sum fun i _ => ?_
    refine (hat_add_le hUt (f₁ := fun x => χ x * DG x i)
      (f₂ := fun x => G x * coordinateDerivative i χ x) ?_ (memLp_ext_mul hχ hM hw i)).trans ?_
    · exact (hG.2.1.eval i).of_le (hχ.continuous.aestronglyMeasurable.mul
        (hG.2.1.eval i).aestronglyMeasurable) (Eventually.of_forall fun x => by
          simpa [abs_mul] using mul_le_of_le_one_left (abs_nonneg _) (hχ1 x))
    rw [ENNReal.ofReal_add (by have := hH0 i; positivity)
      (by have := scalarRms_nonneg (triadicCube d 0) w; positivity)]
    exact add_le_add (hA i) (hB i)
  have h1 := h113.trans (mul_le_mul' le_rfl hsum)
  rw [← ENNReal.ofReal_mul hC0, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0
    (Finset.sum_nonneg fun i _ => by
      have := hH0 i; have := scalarRms_nonneg (triadicCube d 0) w; positivity))] at h1
  have hS : ∑ p : Fin d × (Fin d → Fin (3 ^ (r + 1))), |gridIntegral χ r w p| =
      ∑ i, ∑ k, |gridIntegral χ r w (i, k)| := Fintype.sum_prod_type _
  rw [hS]
  refine hlow.trans ?_
  have e : ∑ i, (3 * 23 ^ d * H i * KA + (c * P * (M * (21 ^ d *
      scalarRms volume (triadicCube d 0) w)) + 3 * ∑ k, |gridIntegral χ r w (i, k)|)) =
      KA * (3 * 23 ^ d) * ∑ i, H i + (d * (P * (M * 21 ^ d)) *
        (c * scalarRms volume (triadicCube d 0) w) +
        3 * ∑ i, ∑ k, |gridIntegral χ r w (i, k)|) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring_nf
    simp only [Finset.sum_mul, Finset.mul_sum]
    ring_nf
  rw [e] at h1
  have hc0 : 0 ≤ c * scalarRms volume (triadicCube d 0) w := by
    have := scalarRms_nonneg (triadicCube d 0) w; positivity
  have hs0 : 0 ≤ ∑ i, ∑ k, |gridIntegral χ r w (i, k)| := by positivity
  have hd0 : (0 : ℝ) ≤ d * (P * (M * 21 ^ d)) := by positivity
  calc √((3 : ℝ) ^ d) * scalarRms volume (triadicCube d 1) (fun x => χ x * G x)
      ≤ √((3 : ℝ) ^ d) * (C * (KA * (3 * 23 ^ d) * ∑ i, H i + (d * (P * (M * 21 ^ d)) *
          (c * scalarRms volume (triadicCube d 0) w) +
          3 * ∑ i, ∑ k, |gridIntegral χ r w (i, k)|))) :=
        mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ ≤ _ := by
        have hsq := Real.sqrt_nonneg ((3 : ℝ) ^ d)
        nlinarith [mul_nonneg (mul_nonneg hsq hC0) hc0, mul_nonneg (mul_nonneg hsq hC0) hs0,
          mul_nonneg (mul_nonneg (mul_nonneg hsq hC0) hd0) hc0,
          mul_nonneg (mul_nonneg (mul_nonneg hsq hC0) hd0) hs0]

/-! ## Compactness -/

private theorem pairing_eq (U : Set (Vec d)) (f ψ : Vec d → ℝ) :
    distributionPairing U f 0 ψ = (volume U).toReal⁻¹ * ∫ x in U, f x * ψ x := by
  simp [distributionPairing, setAverage_eq, measureReal_def, dot]

private theorem negSob_const_mul_le (U : Set (Vec d)) (a : ℝ) (f : Vec d → ℝ) :
    negativeSobolevOneNorm 2 U (fun x => a * f x) 0 ≤
      ENNReal.ofReal |a| * negativeSobolevOneNorm 2 U f 0 := by
  unfold negativeSobolevOneNorm
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun ψ => le_of_eq ?_
  rw [← ENNReal.ofReal_mul (abs_nonneg a), ← abs_mul, pairing_eq, pairing_eq]
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  ring_nf

private theorem negSob_sub_le {U : Set (Vec d)} (hU : volume U ≠ ⊤) {f₁ f₂ : Vec d → ℝ}
    (h₁ : MemLp f₁ 2 (volume.restrict U)) (h₂ : MemLp f₂ 2 (volume.restrict U)) :
    negativeSobolevOneNorm 2 U (fun x => f₁ x - f₂ x) 0 ≤
      negativeSobolevOneNorm 2 U f₁ 0 + negativeSobolevOneNorm 2 U f₂ 0 := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  unfold negativeSobolevOneNorm
  refine iSup_le fun ψ => ?_
  have hψ : MemLp ψ.1 2 (volume.restrict U) :=
    (ψ.2.1.1.continuous.memLp_of_hasCompactSupport ψ.2.1.2.1).restrict _
  have i1 : IntegrableOn (fun x => f₁ x * ψ.1 x) U := h₁.integrable_mul hψ
  have i2 : IntegrableOn (fun x => f₂ x * ψ.1 x) U := h₂.integrable_mul hψ
  calc ENNReal.ofReal |distributionPairing U (fun x => f₁ x - f₂ x) 0 ψ.1|
      ≤ ENNReal.ofReal (|distributionPairing U f₁ 0 ψ.1| + |distributionPairing U f₂ 0 ψ.1|) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : distributionPairing U (fun x => f₁ x - f₂ x) 0 ψ.1 =
            distributionPairing U f₁ 0 ψ.1 - distributionPairing U f₂ 0 ψ.1 := by
          rw [pairing_eq, pairing_eq, pairing_eq]
          simp only [sub_mul]
          rw [integral_sub i1 i2, mul_sub]
        rw [e]
        exact abs_sub _ _
    _ ≤ _ := by
        rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact add_le_add (le_iSup_of_le ψ le_rfl) (le_iSup_of_le ψ le_rfl)

/-- **The Nečas inequality on `□₀`** (filled gap for (8.19), p. 311):
`‖u - (u)_{□₀}‖_{L̲²(□₀)} ≤ C(d) ‖∇u‖_{H̲⁻¹(□₀)}` for every `u ∈ H¹(□₀)`.
The right side sums the normalized dual norms of `H¹₀(□₀)` of the partial derivatives.
Each is finite by `negativeSobolevOneNorm_two_le`. -/
theorem necas_triadicCube_zero [NeZero d] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Vec d → ℝ) (g : Vec d → Vec d), H1 (triadicCube d 0) u g →
      ENNReal.ofReal (scalarRms volume (triadicCube d 0)
          (fun x => u x - ⨍ y in triadicCube d 0, u y)) ≤
        ENNReal.ofReal C * vectorNegativeSobolevOneNorm 2 (triadicCube d 0) g := by
  obtain ⟨χ, hχ, hχc, hχU, hχ0, hχ1, M, hM0, hM⟩ := exists_cut (d := d)
  obtain ⟨K₁, K₂, hK₁, hK₂, hkey⟩ := key hχ hχc hχU hχ0 hχ1 hM0 hM
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (2 * K₂) (by norm_num : (1 : ℝ) < 3)
  have hKr : K₂ * ((3 : ℝ) ^ r)⁻¹ ≤ 1 / 2 := by
    rw [mul_inv_le_iff₀ (by positivity)]; linarith
  set Q := triadicCube d 0
  have hV : (volume Q).toReal = 1 := by rw [toReal_volume_cube]; simp
  have hQt : volume Q ≠ ⊤ := volume_triadicCube_ne_top d 0
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hQt
  have hrmsL : ∀ {f : Vec d → ℝ} (hf : MemLp f 2 (volume.restrict Q)),
      scalarRms volume Q f = ‖hf.toLp f‖ := fun hf => by
    rw [scalarRms_eq_mul_norm_toLp hf, measureReal_def, hV, inv_one, Real.sqrt_one, one_mul]
  by_contra hcon
  push Not at hcon
  choose u g hug hlt using fun n : ℕ => hcon ((n : ℝ) + 1) (by positivity)
  -- the normalized sequence
  set a : ℕ → ℝ := fun n => ⨍ y in Q, u n y
  set ρ : ℕ → ℝ := fun n => scalarRms volume Q (fun x => u n x - a n)
  set N : ℕ → Fin d → ℝ≥0∞ := fun n i => negativeSobolevOneNorm 2 Q (fun x => g n x i) 0
  have hlt' : ∀ n : ℕ, ENNReal.ofReal ((n : ℝ) + 1) * ∑ i, N n i < ENNReal.ofReal (ρ n) := hlt
  have hρ : ∀ n, 0 < ρ n := fun n => ENNReal.ofReal_pos.1 (lt_of_le_of_lt (by positivity) (hlt' n))
  have hNt : ∀ n i, N n i ≠ ⊤ := fun n i =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (negativeSobolevOneNorm_two_le (volume_triadicCube_ne_zero d 0) hQt ((hug n).2.1.eval i))
  have hS : ∀ n : ℕ, ((n : ℝ) + 1) * ∑ i, (N n i).toReal < ρ n := fun n => by
    have := hlt' n
    rw [← ENNReal.ofReal_toReal (a := ∑ i, N n i) (ENNReal.sum_ne_top.2 fun i _ => hNt n i),
      ENNReal.toReal_sum fun i _ => hNt n i, ← ENNReal.ofReal_mul (by positivity)] at this
    exact (ENNReal.ofReal_lt_ofReal_iff (hρ n)).1 this
  set w : ℕ → Vec d → ℝ := fun n x => (ρ n)⁻¹ * (u n x - a n)
  set gw : ℕ → Vec d → Vec d := fun n x => (ρ n)⁻¹ • g n x
  set H : ℕ → Fin d → ℝ := fun n i => (ρ n)⁻¹ * (N n i).toReal
  have hw : ∀ n, H1 Q (w n) (gw n) := fun n => ((hug n).sub_const hQt (a n)).const_mul _
  have hH0 : ∀ n i, 0 ≤ H n i := fun n i =>
    mul_nonneg (inv_nonneg.2 (hρ n).le) ENNReal.toReal_nonneg
  have hNw : ∀ n i,
      negativeSobolevOneNorm 2 Q (fun x => gw n x i) 0 ≤ ENNReal.ofReal (H n i) :=
    fun n i => (negSob_const_mul_le Q (ρ n)⁻¹ (fun x => g n x i)).trans_eq (by
      change _ = ENNReal.ofReal ((ρ n)⁻¹ * (N n i).toReal)
      rw [abs_of_pos (inv_pos.2 (hρ n)), ENNReal.ofReal_mul (inv_nonneg.2 (hρ n).le),
        ENNReal.ofReal_toReal (hNt n i)])
  have hHs : ∀ n, ∑ i, H n i ≤ 1 / ((n : ℝ) + 1) := fun n => by
    have := hS n
    show ∑ i, (ρ n)⁻¹ * (N n i).toReal ≤ _
    rw [← Finset.mul_sum, inv_mul_le_iff₀ (hρ n), mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  have hrms1 : ∀ n, scalarRms volume Q (w n) = 1 := fun n => by
    simp only [w, scalarRms_const_mul, abs_of_pos (inv_pos.2 (hρ n))]
    exact inv_mul_cancel₀ (hρ n).ne'
  have hint0 : ∀ n, ∫ x in Q, w n x = 0 := fun n => by
    have hu := (hug n).1.integrable one_le_two
    simp only [w]
    rw [integral_const_mul, integral_sub hu (integrable_const _), setIntegral_const,
      measureReal_def, hV, one_smul]
    simp [a, setAverage_eq, measureReal_def, hV]
  -- the differences
  have hdiff : ∀ n m, scalarRms volume Q (fun x => w n x - w m x) ≤
      2 * K₁ * (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) +
        2 * K₂ * ∑ p, |gridIntegral χ r (w n) p - gridIntegral χ r (w m) p| := fun n m => by
    have hk := hkey r _ _ (fun i => H n i + H m i) ((hw n).sub (hw m))
      (fun i => add_nonneg (hH0 n i) (hH0 m i)) (fun i =>
        (negSob_sub_le hQt ((hw n).2.1.eval i) ((hw m).2.1.eval i)).trans (by
          rw [ENNReal.ofReal_add (hH0 n i) (hH0 m i)]; exact add_le_add (hNw n i) (hNw m i)))
    simp only [gridIntegral_sub hχ hM r (hw n) (hw m), Finset.sum_add_distrib] at hk
    have := scalarRms_nonneg Q (fun x => w n x - w m x)
    nlinarith [mul_le_mul_of_nonneg_left (hHs n) hK₁, mul_le_mul_of_nonneg_left (hHs m) hK₁,
      mul_le_mul_of_nonneg_right hKr this]
  -- Bolzano–Weierstrass on the finitely many integrals
  set B := √(volume (triadicCube d (r + 1))).toReal * (M * (21 ^ d * 1))
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  set x : ℕ → Fin d × (Fin d → Fin (3 ^ (r + 1))) → ℝ := fun n => gridIntegral χ r (w n)
  have hx : ∀ n, x n ∈ Metric.closedBall 0 B := fun n => mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg hB0).2 fun p => by
      rw [Real.norm_eq_abs]
      have h := abs_gridIntegral_le hχ hM0 hM r (hw n) p
      rw [hrms1 n] at h
      exact h)
  obtain ⟨ℓ, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hx
  have hdT : ∀ n m, dist ((hw (φ n)).1.toLp (w (φ n))) ((hw (φ m)).1.toLp (w (φ m))) ≤
      2 * K₁ * (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) +
      2 * K₂ * (Fintype.card (Fin d × (Fin d → Fin (3 ^ (r + 1)))) *
        dist (x (φ n)) (x (φ m))) := fun n m => by
    rw [dist_eq_norm, ← MemLp.toLp_sub, ← hrmsL]
    refine (hdiff (φ n) (φ m)).trans (add_le_add ?_ ?_)
    · gcongr <;> exact_mod_cast hφ.id_le _
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_le_sum fun p _ => ?_
      rw [dist_eq_norm]
      calc _ = ‖(x (φ n) - x (φ m)) p‖ := by rw [Real.norm_eq_abs]; rfl
        _ ≤ _ := norm_le_pi_norm _ p
  have hcau : CauchySeq fun n => (hw (φ n)).1.toLp (w (φ n)) := by
    set κ : ℝ := Nat.cast (Fintype.card (Fin d × (Fin d → Fin (3 ^ (r + 1)))))
    have hκ : 0 ≤ κ := Nat.cast_nonneg _
    let b : ℕ → ℝ := fun n =>
      2 * K₁ * (1 / ((n : ℝ) + 1)) + (2 * K₂ * κ) * dist (x (φ n)) ℓ
    change Tendsto (fun n => x (φ n)) atTop (𝓝 ℓ) at hlim
    have hdist : Tendsto (fun n : ℕ => dist (x (φ n)) ℓ) atTop (𝓝 (dist ℓ ℓ)) :=
      hlim.dist tendsto_const_nhds
    have hb : Tendsto b atTop (𝓝 0) := by
      simpa only [b, mul_zero, dist_self, add_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * K₁)).add
          (hdist.const_mul (2 * K₂ * κ))
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hb.eventually (gt_mem_nhds (half_pos hε)))
    refine ⟨N₀, fun n hn => (hdT n N₀).trans_lt ?_⟩
    have hd := dist_triangle (x (φ n)) ℓ (x (φ N₀))
    rw [dist_comm ℓ] at hd
    refine lt_of_le_of_lt ?_ (show b n + b N₀ < ε by linarith [hN₀ n hn, hN₀ N₀ le_rfl])
    dsimp [b]
    nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 * K₂ * κ by positivity)]
  -- the limit
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hcau
  have hFm : MemLp F 2 (volume.restrict Q) := Lp.memLp F
  have hconv : Tendsto (fun n => eLpNorm (fun x => w (φ n) x - F x) 2 (volume.restrict Q))
      atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n => (hw (φ n)).1) _ hFm).1
      (by rw [Lp.toLp_coeFn F hFm]; exact hF)
  have hF1 : scalarRms volume Q F = 1 := by
    rw [hrmsL hFm, Lp.toLp_coeFn F hFm]
    have h := hF.norm
    simp only [← hrmsL, hrms1] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hlimI : ∀ {ψ : Vec d → ℝ}, MemLp ψ 2 (volume.restrict Q) →
      Tendsto (fun n => ∫ x in Q, ψ x * w (φ n) x) atTop (𝓝 (∫ x in Q, ψ x * F x)) :=
    fun hψ => PDE.tendsto_setIntegral_mul_of_tendsto_eLpNorm hψ (fun n => (hw (φ n)).1) hFm hconv
  have hFint : ∫ x in Q, F x = 0 := by
    have h := hlimI (memLp_const (1 : ℝ))
    simp only [one_mul, hint0] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hFgrad : ∀ i ψ, IsSpatialTest Q ψ → ∫ x in Q, F x * coordinateDerivative i ψ x = 0 := by
    intro i ψ hψ
    have hdψ := isSpatialTest_coordinateDerivative hψ i
    have h := hlimI ((hdψ.1.continuous.memLp_of_hasCompactSupport hdψ.2.1).restrict Q)
    set T := sobolevOneTestNorm (ENNReal.ofReal ((2 : ℝ) / (2 - 1))) Q ψ
    have h0 : Tendsto (fun n => ∫ x in Q, coordinateDerivative i ψ x * w (φ n) x) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ => T * (1 / ((n : ℝ) + 1))) (fun n => ?_)
        (by simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul T)
      have e : ∫ x in Q, coordinateDerivative i ψ x * w (φ n) x =
          -∫ x in Q, gw (φ n) x i * ψ x := by
        have hid := ((hw (φ n)).2.2 i).2.2 ψ hψ
        beta_reduce at hid
        rw [← hid]; simp only [mul_comm]
      have hp := abs_distributionPairing_le (hH0 (φ n) i) (hNw (φ n) i) hψ
      rw [pairing_eq, hV, inv_one, one_mul] at hp
      rw [e, norm_neg, Real.norm_eq_abs]
      refine hp.trans ((mul_comm (H (φ n) i) T).le.trans
        (mul_le_mul_of_nonneg_left ?_ (sobolevOneTestNorm_nonneg _ _ _)))
      calc H (φ n) i ≤ ∑ j, H (φ n) j :=
            Finset.single_le_sum (fun j _ => hH0 (φ n) j) (Finset.mem_univ i)
        _ ≤ 1 / ((φ n : ℝ) + 1) := hHs _
        _ ≤ 1 / ((n : ℝ) + 1) := by gcongr; exact_mod_cast hφ.id_le n
    calc ∫ x in Q, F x * coordinateDerivative i ψ x
        = ∫ x in Q, coordinateDerivative i ψ x * F x := by simp only [mul_comm]
      _ = 0 := tendsto_nhds_unique h h0
  have hH1 : H1 Q F (fun _ => 0) := ⟨hFm, MemLp.zero, fun i =>
    ⟨IntegrableOn.locallyIntegrableOn (hFm.integrable one_le_two),
      IntegrableOn.locallyIntegrableOn (integrableOn_zero), fun ψ hψ => by
        rw [hFgrad i ψ hψ]; simp⟩⟩
  obtain ⟨C, -, hC⟩ := lemma_1_13 (d := d)
  have h0 : ENNReal.ofReal (scalarRms volume Q (fun x => F x - ⨍ y in Q, F y)) ≤
      ENNReal.ofReal C * vectorHatNegativeSobolevNorm Q (fun _ => 0) := (hC 0 _ _).1 hH1
  have hz : vectorHatNegativeSobolevNorm Q (fun _ => (0 : Vec d)) = 0 :=
    Finset.sum_eq_zero fun i _ => le_antisymm ((hatNegativeSobolevNorm_le_ofReal (B := 0)
      fun v G _ _ => by simp).trans_eq ENNReal.ofReal_zero) (by positivity)
  have hmean : ⨍ y in Q, F y = 0 := by rw [setAverage_eq, hFint, smul_zero]
  simp only [hz, mul_zero, hmean, sub_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h0
  have : scalarRms volume Q (fun x => F x) = 1 := hF1
  linarith

end QSH
