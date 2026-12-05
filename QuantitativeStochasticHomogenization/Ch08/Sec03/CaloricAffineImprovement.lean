import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricAffineConstantEstimate
import QuantitativeStochasticHomogenization.Ch08.Sec03.CylinderOscillation
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectedGramLowerBound

/-!
# The affine improvement step on parabolic cylinders

Subtracting a spatial affine function from a parabolic energy function on `B_ρ × (-ρ², 0]`
preserves weak solutions of `∂ₜ w - ∇·(A ∇ w) = 0` for a constant matrix `A`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### The affine function `c + q · x` -/

theorem continuous_affine_dot (c : ℝ) (q : Vec d) : Continuous (fun x : Vec d => c + dot q x) := by
  unfold dot; fun_prop

theorem contDiff_affine_dot (c : ℝ) (q : Vec d) :
    ContDiff ℝ 1 (fun x : Vec d => c + dot q x) := by
  unfold dot; fun_prop

theorem abs_affine_dot_le (c : ℝ) (q : Vec d) {ρ : ℝ} {x : Vec d} (hx : x ∈ ball (0 : Vec d) ρ) :
    |c + dot q x| ≤ |c| + (∑ i, |q i|) * |ρ| := by
  have hxi : ∀ i, |x i| ≤ |ρ| := by
    intro i
    have h1 : x i ^ 2 ≤ euclideanSq x := by
      unfold euclideanSq dot
      calc x i ^ 2 = x i * x i := by ring
        _ ≤ ∑ j, x j * x j :=
          Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
            (Finset.mem_univ i)
    exact (Real.abs_le_sqrt h1).trans ((mem_ball_zero_iff'.1 hx).le.trans (le_abs_self _))
  calc |c + dot q x| ≤ |c| + |dot q x| := abs_add_le _ _
    _ ≤ |c| + ∑ i, |q i| * |ρ| := by
        gcongr
        unfold dot
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hxi i) (abs_nonneg _)
    _ = |c| + (∑ i, |q i|) * |ρ| := by rw [Finset.sum_mul]

/-! ### Subtracting an affine function from a parabolic energy function -/

theorem volume_ball_prod_Ioc_lt_top (ρ a b : ℝ) :
    volume (ball (0 : Vec d) ρ ×ˢ Ioc a b) < ⊤ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top (volume_ball_ne_top' 0 ρ).lt_top (by simp)

theorem memLp_affine_dot_prod (c : ℝ) (q : Vec d) (ρ a b : ℝ) :
    MemLp (fun p : Vec d × ℝ => c + dot q p.1) 2
      (volume.restrict (ball (0 : Vec d) ρ ×ˢ Ioc a b)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) ρ ×ˢ Ioc a b)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_prod_Ioc_lt_top ρ a b).ne
  refine MemLp.of_bound (C := |c| + (∑ i, |q i|) * |ρ|)
    ((continuous_affine_dot c q).comp continuous_fst).aestronglyMeasurable ?_
  have hm : MeasurableSet (ball (0 : Vec d) ρ ×ˢ Ioc a b) :=
    (measurableSet_ball' 0 ρ).prod measurableSet_Ioc
  filter_upwards [ae_restrict_mem hm] with p hp
  exact (Real.norm_eq_abs _).le.trans (abs_affine_dot_le c q hp.1)

theorem memLp_affine_dot_ball (c : ℝ) (q : Vec d) (ρ : ℝ) :
    MemLp (fun x : Vec d => c + dot q x) 2 (volume.restrict (ball (0 : Vec d) ρ)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) ρ)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 ρ)
  refine MemLp.of_bound (C := |c| + (∑ i, |q i|) * |ρ|)
    (continuous_affine_dot c q).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_ball' (0 : Vec d) ρ)] with x hx
  exact (Real.norm_eq_abs _).le.trans (abs_affine_dot_le c q hx)

theorem hasFDerivAt_affine_dot (c : ℝ) (q : Vec d) (x : Vec d) :
    HasFDerivAt (fun x : Vec d => c + dot q x)
      (∑ i, q i • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)) x := by
  unfold dot
  refine HasFDerivAt.const_add c ?_
  refine HasFDerivAt.fun_sum fun i _ => ?_
  exact (hasFDerivAt_apply i x).const_mul (q i)

theorem fderiv_affine_dot_basisVec (c : ℝ) (q : Vec d) (x : Vec d) (i : Fin d) :
    fderiv ℝ (fun x : Vec d => c + dot q x) x (PDE.basisVec i) = q i := by
  rw [(hasFDerivAt_affine_dot c q x).fderiv]
  simp [PDE.basisVec, Pi.single_apply]

/-- The parabolic energy function `w - (c + q · x)` on `B_ρ × (-ρ², 0]`. -/
def subAffineParH1 {ρ : ℝ} (w : PDE.ParH1Function (ball (0 : Vec d) ρ) (Ioc (-(ρ ^ 2)) 0))
    (c : ℝ) (q : Vec d) :
    PDE.ParH1Function (ball (0 : Vec d) ρ) (Ioc (-(ρ ^ 2)) 0) where
  toFun p := w.toFun p - (c + dot q p.1)
  grad p := w.grad p - q
  memL2 := w.memL2.sub (memLp_affine_dot_prod c q ρ _ _)
  gradMemL2 i := by
    have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) ρ ×ˢ Ioc (-(ρ ^ 2)) 0)) :=
      isFiniteMeasure_restrict.mpr (volume_ball_prod_Ioc_lt_top ρ _ _).ne
    exact (w.gradMemL2 i).sub (memLp_const (q i))
  sliceWeakGradient := by
    have hU := measurableSet_ball' (0 : Vec d) ρ
    have h1 := PDE.Parabolic.Energy.ae_slice_memLp hU w.memL2
    have h3 := ae_all_iff.2 fun i => PDE.Parabolic.Energy.ae_slice_memLp hU (w.gradMemL2 i)
    filter_upwards [h1, h3, w.sliceWeakGradient] with t ht1 ht3 ht4
    have m1 := (memLp_indicator_iff_restrict hU).1 ht1
    have m3 := fun i => (memLp_indicator_iff_restrict hU).1 (ht3 i)
    have hl := PDE.HasWeakGradientOn.of_contDiff (U := ball (0 : Vec d) ρ)
      (contDiff_affine_dot c q)
    have hg : (fun (x : Vec d) (i : Fin d) =>
        fderiv ℝ (fun x : Vec d => c + dot q x) x (PDE.basisVec i)) = fun _ => q :=
      funext fun x => funext fun i => fderiv_affine_dot_basisVec c q x i
    rw [hg] at hl
    exact ht4.sub hl (m1.locallyIntegrable (by norm_num))
      (continuous_affine_dot c q).locallyIntegrable
      (fun i => (m3 i).locallyIntegrable (by norm_num))
      (fun i => continuous_const.locallyIntegrable)
  sliceL2loc t ht K hK hKU :=
    (w.sliceL2loc t ht K hK hKU).sub
      ((memLp_affine_dot_ball c q ρ).mono_measure (Measure.restrict_mono hKU le_rfl))
  weakCont ψ hψ := by
    obtain ⟨hψL2, K, hK, hKU, hψ0⟩ := hψ
    have hψK : MemLp ψ 2 (volume.restrict K) :=
      hψL2.mono_measure (Measure.restrict_mono hKU le_rfl)
    have hconst := continuousOn_const (c := ∫ x in ball (0 : Vec d) ρ, (c + dot q x) * ψ x)
      (s := Ioc (-(ρ ^ 2)) 0)
    refine ((w.weakCont ψ ⟨hψL2, K, hK, hKU, hψ0⟩).sub hconst).congr fun t ht => ?_
    have hwK : IntegrableOn (fun x : Vec d => w.toFun (x, t) * ψ x) K :=
      PDE.integrableOn_mul_of_memL2On (w.sliceL2loc t ht K hK hKU) hψK
    have hw : IntegrableOn (fun x : Vec d => w.toFun (x, t) * ψ x) (ball (0 : Vec d) ρ) :=
      hwK.of_forall_sdiff_eq_zero (measurableSet_ball' (0 : Vec d) ρ) (by
        intro x hx
        simp [hψ0 x hx.2])
    have hl : IntegrableOn (fun x : Vec d => (c + dot q x) * ψ x) (ball (0 : Vec d) ρ) :=
      PDE.integrableOn_mul_of_memL2On (memLp_affine_dot_ball c q ρ) hψL2
    simp only [Pi.sub_apply]
    rw [← integral_sub hw hl]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)

@[simp] theorem subAffineParH1_toFun {ρ : ℝ}
    (w : PDE.ParH1Function (ball (0 : Vec d) ρ) (Ioc (-(ρ ^ 2)) 0)) (c : ℝ) (q : Vec d) :
    (subAffineParH1 w c q).toFun = fun p => w.toFun p - (c + dot q p.1) := rfl

/-! ### The affine part contributes nothing to the weak formulation -/

private theorem integral_mul_fderiv_eq_zero {f φ : Vec d × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (v : Vec d × ℝ)
    (hv : ∀ z, fderiv ℝ f z v = 0) : ∫ z, f z * fderiv ℝ φ z v = 0 := by
  have : (volume : Measure (Vec d × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hφ' : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ'c : HasCompactSupport (fun z => fderiv ℝ φ z v) := hφc.fderiv_apply (𝕜 := ℝ) v
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Vec d × ℝ))) (f := f) (g := φ) (v := v)
    (by simp [hv])
    ((hf.continuous.mul hφ').integrable_of_hasCompactSupport (hφ'c.mul_left))
    ((hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport (hφc.mul_left))
    (fun x _ => (hf.differentiable (by simp)) x) (fun x _ => (hφ.differentiable (by simp)) x)
  simpa [hv] using h

private theorem fderiv_affine_dot_fst_time (c : ℝ) (q : Vec d) (z : Vec d × ℝ) :
    fderiv ℝ (fun z : Vec d × ℝ => c + dot q z.1) z (0, 1) = 0 := by
  have h := (hasFDerivAt_affine_dot c q z.1).comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  rw [show (fun z : Vec d × ℝ => c + dot q z.1) =
    (fun x : Vec d => c + dot q x) ∘ Prod.fst from rfl, h.fderiv]
  simp

/-- Subtracting a spatial affine function preserves weak solutions of the constant-coefficient
parabolic equation. -/
theorem isParabolicWeakSolution_subAffineParH1 {A : Mat d} {ρ : ℝ}
    (w : PDE.ParH1Function (ball (0 : Vec d) ρ) (Ioc (-(ρ ^ 2)) 0)) (c : ℝ) (q : Vec d)
    (hw : PDE.IsParabolicWeakSolution (fun _ => A) (ball (0 : Vec d) ρ) (Ioc (-(ρ ^ 2)) 0) w) :
    PDE.IsParabolicWeakSolution (fun _ => A) (ball (0 : Vec d) ρ) (Ioc (-(ρ ^ 2)) 0)
      (subAffineParH1 w c q) := by
  intro φ
  obtain ⟨hint, hzero⟩ := hw φ
  have hφ : ContDiff ℝ 1 φ.toFun := φ.contDiff
  have hφc : HasCompactSupport φ.toFun := φ.hasCompactSupport
  set E : Vec d × ℝ → ℝ := fun z => (c + dot q z.1) * PDE.parTimeDeriv φ.toFun z -
    ∑ i, PDE.matVecMul A q i * PDE.parSpaceGrad φ.toFun z i with hE
  have hpt : ∀ z, PDE.parWeakIntegrand (fun _ => A) (subAffineParH1 w c q) φ.toFun z =
      PDE.parWeakIntegrand (fun _ => A) w φ.toFun z + E z := by
    intro z
    simp only [PDE.parWeakIntegrand, subAffineParH1, hE, PDE.vecDot, PDE.matVecMul,
      Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    ring
  have hT : Continuous (PDE.parTimeDeriv φ.toFun) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hTc : HasCompactSupport (PDE.parTimeDeriv φ.toFun) := hφc.fderiv_apply (𝕜 := ℝ) (0, 1)
  have hS : ∀ i, Continuous (fun z => PDE.parSpaceGrad φ.toFun z i) := fun i =>
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hSc : ∀ i, HasCompactSupport (fun z => PDE.parSpaceGrad φ.toFun z i) := fun i =>
    hφc.fderiv_apply (𝕜 := ℝ) (PDE.basisVec i, 0)
  have hI1 : Integrable (fun z : Vec d × ℝ => (c + dot q z.1) * PDE.parTimeDeriv φ.toFun z) :=
    (((continuous_affine_dot c q).comp continuous_fst).mul hT).integrable_of_hasCompactSupport
      hTc.mul_left
  have hI2 : ∀ i, Integrable (fun z : Vec d × ℝ =>
      PDE.matVecMul A q i * PDE.parSpaceGrad φ.toFun z i) := fun i =>
    (continuous_const.mul (hS i)).integrable_of_hasCompactSupport (hSc i).mul_left
  have hEint : Integrable E := hI1.sub (integrable_finsetSum _ fun i _ => hI2 i)
  have hEout : ∀ z ∉ ball (0 : Vec d) ρ ×ˢ Ioc (-(ρ ^ 2)) 0, E z = 0 := by
    intro z hz
    have hzt : z ∉ tsupport φ.toFun := fun h =>
      hz ⟨(φ.tsupport_subset h).1, interior_subset (φ.tsupport_subset h).2⟩
    have h0 : fderiv ℝ φ.toFun z = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hzt
    simp [hE, PDE.parTimeDeriv, PDE.parSpaceGrad, h0]
  have hEzero : ∫ z, E z = 0 := by
    have hv1 : ∫ z, (c + dot q z.1) * PDE.parTimeDeriv φ.toFun z = 0 :=
      integral_mul_fderiv_eq_zero (f := fun z : Vec d × ℝ => c + dot q z.1)
        ((contDiff_affine_dot c q).comp contDiff_fst) hφ hφc (0, 1)
        (fderiv_affine_dot_fst_time c q)
    have hv2 : ∀ i, ∫ z, PDE.matVecMul A q i * PDE.parSpaceGrad φ.toFun z i = 0 := by
      intro i
      have h := integral_mul_fderiv_eq_zero (f := fun _ : Vec d × ℝ => (1 : ℝ)) contDiff_const
        hφ hφc (PDE.basisVec i, 0) (fun z => by simp)
      simp only [one_mul] at h
      rw [integral_const_mul]
      simp only [PDE.parSpaceGrad]
      rw [h, mul_zero]
    have hsum : ∫ z, ∑ i, PDE.matVecMul A q i * PDE.parSpaceGrad φ.toFun z i = 0 := by
      rw [integral_finsetSum _ fun i _ => hI2 i]
      exact Finset.sum_eq_zero fun i _ => hv2 i
    rw [show E = fun z => (c + dot q z.1) * PDE.parTimeDeriv φ.toFun z -
      ∑ i, PDE.matVecMul A q i * PDE.parSpaceGrad φ.toFun z i from rfl,
      integral_sub hI1 (integrable_finsetSum _ fun i _ => hI2 i), hv1, hsum, sub_zero]
  have hfun : PDE.parWeakIntegrand (fun _ => A) (subAffineParH1 w c q) φ.toFun =
      fun z => PDE.parWeakIntegrand (fun _ => A) w φ.toFun z + E z := funext hpt
  rw [hfun]
  refine ⟨hint.add hEint.integrableOn, ?_⟩
  rw [integral_add hint hEint.integrableOn, hzero,
    setIntegral_eq_integral_of_forall_compl_eq_zero hEout, hEzero, add_zero]

/-! ### Normalized `L²` norms on a general measure space -/

/-- The normalized `L²(U)` norm through the norm of `L²(U)`, on a general measure space. -/
theorem scalarRms_eq_mul_norm_toLp_of_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set X} {g : X → ℝ} (hg : MemLp g 2 (μ.restrict U)) :
    scalarRms μ U g = Real.sqrt (μ.real U)⁻¹ * ‖hg.toLp g‖ := by
  rw [Lp.norm_toLp, hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _)]
  unfold scalarRms
  rw [setAverage_eq, smul_eq_mul, Real.sqrt_mul (inv_nonneg.2 measureReal_nonneg)]
  congr 1
  rw [Real.sqrt_eq_rpow, ENNReal.toReal_ofNat, one_div]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]

/-- Minkowski's inequality for the normalized `L²` norm, on a general measure space. -/
theorem scalarRms_sub_le_of_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X} {U : Set X}
    {f g : X → ℝ} (hf : MemLp f 2 (μ.restrict U)) (hg : MemLp g 2 (μ.restrict U)) :
    scalarRms μ U (fun x => f x - g x) ≤ scalarRms μ U f + scalarRms μ U g := by
  have hfg : MemLp (fun x => f x - g x) 2 (μ.restrict U) := hf.sub hg
  rw [scalarRms_eq_mul_norm_toLp_of_memLp hfg, scalarRms_eq_mul_norm_toLp_of_memLp hf,
    scalarRms_eq_mul_norm_toLp_of_memLp hg, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have h : hfg.toLp (fun x => f x - g x) = hf.toLp f - hg.toLp g := MemLp.toLp_sub hf hg
  rw [h]
  exact norm_sub_le _ _

/-- Minkowski's inequality for sums, on a general measure space. -/
theorem scalarRms_add_le_of_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X} {U : Set X}
    {f g : X → ℝ} (hf : MemLp f 2 (μ.restrict U)) (hg : MemLp g 2 (μ.restrict U)) :
    scalarRms μ U (fun x => f x + g x) ≤ scalarRms μ U f + scalarRms μ U g := by
  have hfg : MemLp (fun x => f x + g x) 2 (μ.restrict U) := hf.add hg
  rw [scalarRms_eq_mul_norm_toLp_of_memLp hfg, scalarRms_eq_mul_norm_toLp_of_memLp hf,
    scalarRms_eq_mul_norm_toLp_of_memLp hg, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  have h : hfg.toLp (fun x => f x + g x) = hf.toLp f + hg.toLp g := MemLp.toLp_add hf hg
  rw [h]
  exact norm_add_le _ _

/-- An almost everywhere bound on a cylinder bounds the normalized `L²` norm. -/
theorem scalarRms_parabolicCylinder_le_of_ae_abs_le {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    {f : Vec d × ℝ → ℝ} (h : ∀ᵐ p ∂(volume.restrict (parabolicCylinder d t)), |f p| ≤ M) :
    scalarRms volume (parabolicCylinder d t) f ≤ M := by
  have hV : 0 < volume.real (parabolicCylinder d t) := volume_real_parabolicCylinder_pos ht
  have hfin : volume (parabolicCylinder d t) ≠ ⊤ := by
    intro h0; simp [measureReal_def, h0] at hV
  have : IsFiniteMeasure (volume.restrict (parabolicCylinder d t)) :=
    isFiniteMeasure_restrict.mpr hfin
  unfold scalarRms
  rw [← Real.sqrt_sq hM]
  apply Real.sqrt_le_sqrt
  rw [setAverage_eq, smul_eq_mul]
  have hint : ∫ x in parabolicCylinder d t, f x ^ 2 ≤
      ∫ _x in parabolicCylinder d t, M ^ 2 := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (integrable_const _) ?_
    filter_upwards [h] with p hp
    exact (sq_abs (f p)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hp 2)
  rw [setIntegral_const, smul_eq_mul] at hint
  calc (volume.real (parabolicCylinder d t))⁻¹ * ∫ x in parabolicCylinder d t, f x ^ 2
      ≤ (volume.real (parabolicCylinder d t))⁻¹ * (volume.real (parabolicCylinder d t) * M ^ 2) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hV.le)
    _ = M ^ 2 := by field_simp

/-! ### The slope of an affine function from its normalized norm on a cylinder -/

/-- The normalized `L²(Q_t)` norm of `c + q · x` controls `|q| t`. -/
theorem euclideanNorm_le_scalarRms_affine_cylinder {t : ℝ} (ht : 0 < t) (c : ℝ) (q : Vec d) :
    euclideanNorm q ≤
      2 * 2 ^ d / t * scalarRms volume (parabolicCylinder d t) (fun p => c + dot q p.1) := by
  have hB := ball_volume_pos_finite d t ht
  have hVQ : volume.real (parabolicCylinder d t) = volume.real (ball (0 : Vec d) t) * t ^ 2 :=
    volume_real_parabolicCylinder
  have hVB : 0 < volume.real (ball (0 : Vec d) t) := hB
  have hint : ∫ p in parabolicCylinder d t, (c + dot q p.1) ^ 2 =
      (∫ x in ball (0 : Vec d) t, (c + dot q x) ^ 2) * t ^ 2 := by
    have h := setIntegral_prod_mul (μ := (volume : Measure (Vec d))) (ν := (volume : Measure ℝ))
      (fun x : Vec d => (c + dot q x) ^ 2) (fun _ : ℝ => (1 : ℝ)) (ball (0 : Vec d) t)
      (Ioc (-t ^ 2) 0)
    simp only [mul_one, integral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_neg_eq_add,
      zero_add, MeasureTheory.Measure.restrict_apply MeasurableSet.univ, univ_inter] at h
    rw [parabolicCylinder, Measure.volume_eq_prod, h]
    simp [ENNReal.toReal_ofReal (sq_nonneg t)]
  have hge := integral_dot_sub_sq_ge (R := t) (0 : Vec d) ht q (-c)
  have hsq : euclideanSq q = euclideanNorm q ^ 2 := (sq_euclideanNorm q).symm
  have hg : ∫ x in ball (0 : Vec d) t, (dot q (x - 0) - -c) ^ 2 =
      ∫ x in ball (0 : Vec d) t, (c + dot q x) ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by simp only [sub_zero]; ring_nf)
  rw [hg, hsq] at hge
  set n := euclideanNorm q with hn
  set S := ∫ x in ball (0 : Vec d) t, (c + dot q x) ^ 2 with hS
  have h2d : (0 : ℝ) < 2 * 2 ^ d := by positivity
  have hmain : n * t / (2 * 2 ^ d) ≤
      scalarRms volume (parabolicCylinder d t) (fun p => c + dot q p.1) := by
    unfold scalarRms
    refine Real.le_sqrt_of_sq_le ?_
    rw [setAverage_eq, smul_eq_mul, hint, hVQ]
    have e : (volume.real (ball (0 : Vec d) t) * t ^ 2)⁻¹ * (S * t ^ 2) =
        S / volume.real (ball (0 : Vec d) t) := by field_simp
    rw [e, le_div_iff₀ hVB]
    calc (n * t / (2 * 2 ^ d)) ^ 2 * volume.real (ball (0 : Vec d) t)
        = n ^ 2 * t ^ 2 / 4 * ((1 / 4 : ℝ) ^ d * volume.real (ball (0 : Vec d) t)) := by
          rw [div_pow, mul_pow, one_div, inv_pow, mul_pow]
          field_simp
          ring_nf
          rw [show (4 : ℝ) ^ d = (2 ^ d) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
          ring
      _ ≤ S := hge
  calc n = 2 * 2 ^ d / t * (n * t / (2 * 2 ^ d)) := by field_simp
    _ ≤ 2 * 2 ^ d / t *
        scalarRms volume (parabolicCylinder d t) (fun p => c + dot q p.1) :=
      mul_le_mul_of_nonneg_left hmain (by positivity)

theorem exists_dot_eq_clm (L : Vec d →L[ℝ] ℝ) : ∃ q : Vec d, ∀ x : Vec d, L x = dot q x := by
  refine ⟨fun i => L (fun j => if i = j then 1 else 0), fun x => ?_⟩
  have h := LinearMap.pi_apply_eq_sum_univ L.toLinearMap x
  simp only [ContinuousLinearMap.coe_coe, smul_eq_mul] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-! ### Affine approximation with a slope bound -/

/-- **Affine approximation on parabolic cylinders with a slope bound** (the parabolic counterpart
of the harmonic expansion on balls): one affine function `c + q · x` approximates a solution of
`∂ₜ w - ∇·(A ∇ w) = 0` on `Q_t`, `t ≤ θ₀ ρ`, with error `C₁ (t/ρ)²` times the normalized `L²(Q_ρ)`
norm, and its slope is at most `C₁ ρ⁻¹` times that norm. -/
theorem exists_affine_caloric_cylinder_le (d : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C₁ θ₀ : ℝ, 0 ≤ C₁ ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 2 ∧
      ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ ρ : ℝ, 0 < ρ → ∀ w : PDE.ParH1Function (ball (0 : Vec d) ρ) (Ioc (-(ρ ^ 2)) 0),
      PDE.IsParabolicWeakSolution (fun _ => A) (ball (0 : Vec d) ρ) (Ioc (-(ρ ^ 2)) 0) w →
      ∃ (c : ℝ) (q : Vec d),
        (∀ t : ℝ, 0 < t → t ≤ θ₀ * ρ →
          scalarRms volume (parabolicCylinder d t) (fun p => w.toFun p - (c + dot q p.1)) ≤
            C₁ * (t / ρ) ^ 2 * scalarRms volume (parabolicCylinder d ρ) w.toFun) ∧
        euclideanNorm q ≤ C₁ / ρ * scalarRms volume (parabolicCylinder d ρ) w.toFun := by
  obtain ⟨C, θ₀, hC, hθ, hθ2, hmain⟩ := exists_affine_ae_caloric_const_estimate d hΛ
  set K : ℝ := Real.sqrt ((1 / θ₀) ^ (d + 2)) with hK
  have hK0 : 0 ≤ K := Real.sqrt_nonneg _
  refine ⟨C + 2 * 2 ^ d * (K + C * θ₀ ^ 2) / θ₀, θ₀, by positivity, hθ, hθ2, ?_⟩
  intro A hsym hA ρ hρ w hw
  obtain ⟨c, L, hcL⟩ := hmain A hsym hA ρ hρ w hw
  obtain ⟨q, hq⟩ := exists_dot_eq_clm L
  have hR0 : 0 ≤ scalarRms volume (parabolicCylinder d ρ) w.toFun := Real.sqrt_nonneg _
  set R := scalarRms volume (parabolicCylinder d ρ) w.toFun with hR
  have hbound : ∀ t : ℝ, 0 < t → t ≤ θ₀ * ρ →
      scalarRms volume (parabolicCylinder d t) (fun p => w.toFun p - (c + dot q p.1)) ≤
        C * (t / ρ) ^ 2 * R := by
    intro t ht htθ
    refine scalarRms_parabolicCylinder_le_of_ae_abs_le ht (by positivity) ?_
    filter_upwards [hcL t ht htθ] with p hp
    rwa [← hq]
  refine ⟨c, q, fun t ht htθ => ?_, ?_⟩
  · refine (hbound t ht htθ).trans ?_
    have h1 : 0 ≤ (t / ρ) ^ 2 * R := by positivity
    nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * 2 ^ d * (K + C * θ₀ ^ 2) / θ₀) h1]
  · have ht0 : 0 < θ₀ * ρ := mul_pos hθ hρ
    have htρ : θ₀ * ρ ≤ ρ := by nlinarith
    set t := θ₀ * ρ with ht
    have hmemw : MemLp w.toFun 2 (volume.restrict (parabolicCylinder d ρ)) := w.memL2
    have hmemt : MemLp w.toFun 2 (volume.restrict (parabolicCylinder d t)) :=
      hmemw.mono_measure (Measure.restrict_mono (parabolicCylinder_subset ht0.le htρ) le_rfl)
    have hmemg : MemLp (fun p : Vec d × ℝ => c + dot q p.1) 2
        (volume.restrict (parabolicCylinder d t)) := memLp_affine_dot_prod c q t _ _
    have hgw : (fun p : Vec d × ℝ => c + dot q p.1) =
        fun p => w.toFun p - (w.toFun p - (c + dot q p.1)) := funext fun p => by ring
    have h1 : scalarRms volume (parabolicCylinder d t) (fun p => c + dot q p.1) ≤
        scalarRms volume (parabolicCylinder d t) w.toFun +
          scalarRms volume (parabolicCylinder d t) (fun p => w.toFun p - (c + dot q p.1)) := by
      rw [hgw]
      exact scalarRms_sub_le_of_memLp hmemt (hmemt.sub hmemg)
    have h2 := scalarRms_parabolicCylinder_le ht0 htρ hmemw
    have h3 := hbound t ht0 le_rfl
    have e1 : ρ / t = 1 / θ₀ := by rw [ht]; field_simp
    have e2 : t / ρ = θ₀ := by rw [ht]; field_simp
    rw [e1, ← hK, ← hR] at h2
    rw [e2] at h3
    have h4 := euclideanNorm_le_scalarRms_affine_cylinder (d := d) ht0 c q
    have h5 : euclideanNorm q ≤ 2 * 2 ^ d / t * ((K + C * θ₀ ^ 2) * R) := by
      refine h4.trans (mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity))
      nlinarith
    have e3 : 2 * 2 ^ d / t * ((K + C * θ₀ ^ 2) * R) =
        2 * 2 ^ d * (K + C * θ₀ ^ 2) / θ₀ / ρ * R := by
      rw [ht]; field_simp
    refine h5.trans (e3.le.trans ?_)
    have : 0 ≤ C / ρ * R := by positivity
    rw [add_div, add_mul]
    linarith

/-! ### The improvement step -/

/-- **The improvement of flatness on parabolic cylinders** (the parabolic counterpart of the
elliptic improvement step, for a given affine function): if `w` solves the constant-coefficient
equation in `Q_{r/2}`, then for every affine `ℓ = c + q · x` there is an affine `ℓ'` with
`‖u - ℓ'‖_{L̲²(Q_{θr})} ≤ 4 C θ² 2^{(d+2)/2} ‖u - ℓ‖_{L̲²(Q_r)}
+ ((2θ)^{-(d+2)/2} + 4 C θ²) ‖u - w‖_{L̲²(Q_{r/2})}` and
`|∇ℓ' - ∇ℓ| ≤ 2 C r⁻¹ (‖u - w‖_{L̲²(Q_{r/2})} + 2^{(d+2)/2} ‖u - ℓ‖_{L̲²(Q_r)})`. -/
theorem exists_caloric_affine_improvement (d : ℕ) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C₁ θ₀ : ℝ, 0 ≤ C₁ ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 2 ∧
      ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ / 2 →
      ∀ r : ℝ, 0 < r → ∀ u : Vec d × ℝ → ℝ, MemLp u 2 (volume.restrict (parabolicCylinder d r)) →
      ∀ w : PDE.ParH1Function (ball (0 : Vec d) (r / 2)) (Ioc (-((r / 2) ^ 2)) 0),
      PDE.IsParabolicWeakSolution (fun _ => A) (ball (0 : Vec d) (r / 2))
        (Ioc (-((r / 2) ^ 2)) 0) w →
      ∀ (c : ℝ) (q : Vec d),
      ∃ (c' : ℝ) (q' : Vec d),
        scalarRms volume (parabolicCylinder d (θ * r)) (fun p => u p - (c' + dot q' p.1)) ≤
          4 * C₁ * θ ^ 2 * Real.sqrt (2 ^ (d + 2)) *
              scalarRms volume (parabolicCylinder d r) (fun p => u p - (c + dot q p.1)) +
            (Real.sqrt ((1 / (2 * θ)) ^ (d + 2)) + 4 * C₁ * θ ^ 2) *
              scalarRms volume (parabolicCylinder d (r / 2)) (fun p => u p - w.toFun p) ∧
        euclideanNorm (q' - q) ≤ 2 * C₁ / r *
          (scalarRms volume (parabolicCylinder d (r / 2)) (fun p => u p - w.toFun p) +
            Real.sqrt (2 ^ (d + 2)) *
              scalarRms volume (parabolicCylinder d r) (fun p => u p - (c + dot q p.1))) := by
  obtain ⟨C₁, θ₀, hC₁, hθ0, hθ02, hexp⟩ := exists_affine_caloric_cylinder_le d hΛ
  refine ⟨C₁, θ₀, hC₁, hθ0, hθ02, ?_⟩
  intro A hsym hA θ hθ hθθ₀ r hr u hu w hw c q
  have hr2 : 0 < r / 2 := by positivity
  obtain ⟨c₁, q₁, hdec, hq₁⟩ := hexp A hsym hA (r / 2) hr2 (subAffineParH1 w c q)
    (isParabolicWeakSolution_subAffineParH1 w c q hw)
  set η := scalarRms volume (parabolicCylinder d (r / 2)) (fun p => u p - w.toFun p) with hη
  set F := scalarRms volume (parabolicCylinder d r) (fun p => u p - (c + dot q p.1)) with hF
  have ht : 0 < θ * r := mul_pos hθ hr
  have hthθ : θ * r ≤ θ₀ * (r / 2) := by nlinarith
  have hth : θ * r ≤ r / 2 := by nlinarith
  have hsub2 : parabolicCylinder d (r / 2) ⊆ parabolicCylinder d r :=
    parabolicCylinder_subset hr2.le (by linarith)
  have hsubt : parabolicCylinder d (θ * r) ⊆ parabolicCylinder d (r / 2) :=
    parabolicCylinder_subset ht.le hth
  have hu2 : MemLp u 2 (volume.restrict (parabolicCylinder d (r / 2))) :=
    hu.mono_measure (Measure.restrict_mono hsub2 le_rfl)
  have hw2 : MemLp w.toFun 2 (volume.restrict (parabolicCylinder d (r / 2))) := w.memL2
  have huw : MemLp (fun p => u p - w.toFun p) 2 (volume.restrict (parabolicCylinder d (r / 2))) :=
    hu2.sub hw2
  have hl : ∀ (c : ℝ) (q : Vec d) (s : ℝ), MemLp (fun p : Vec d × ℝ => c + dot q p.1) 2
      (volume.restrict (parabolicCylinder d s)) := fun c q s => memLp_affine_dot_prod c q s _ _
  have hul : MemLp (fun p => u p - (c + dot q p.1)) 2
      (volume.restrict (parabolicCylinder d (r / 2))) := hu2.sub (hl c q _)
  have hh2 : MemLp (fun p => (w.toFun p - (c + dot q p.1)) - (c₁ + dot q₁ p.1)) 2
      (volume.restrict (parabolicCylinder d (r / 2))) :=
    (hw2.sub (hl c q _)).sub (hl c₁ q₁ _)
  have hwl : scalarRms volume (parabolicCylinder d (r / 2)) (fun p => w.toFun p - (c + dot q p.1)) ≤
      η + Real.sqrt (2 ^ (d + 2)) * F := by
    have e : (fun p => w.toFun p - (c + dot q p.1)) =
        fun p => (u p - (c + dot q p.1)) - (u p - w.toFun p) := funext fun p => by ring
    rw [e]
    refine (scalarRms_sub_le_of_memLp hul huw).trans ?_
    have hmr : MemLp (fun p => u p - (c + dot q p.1)) 2
        (volume.restrict (parabolicCylinder d r)) := hu.sub (hl c q r)
    have h1 := scalarRms_parabolicCylinder_le hr2 (by linarith : r / 2 ≤ r) hmr
    have e2 : r / (r / 2) = 2 := by field_simp
    rw [e2, ← hF] at h1
    rw [← hη]
    linarith
  refine ⟨c + c₁, q + q₁, ?_, ?_⟩
  · have e : (fun p : Vec d × ℝ => u p - ((c + c₁) + dot (q + q₁) p.1)) =
        fun p => (u p - w.toFun p) + ((w.toFun p - (c + dot q p.1)) - (c₁ + dot q₁ p.1)) := by
      funext p
      simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    rw [e]
    have hA1 := scalarRms_add_le_of_memLp (huw.mono_measure (Measure.restrict_mono hsubt le_rfl))
      (hh2.mono_measure (Measure.restrict_mono hsubt le_rfl))
    have hA2 := scalarRms_parabolicCylinder_le ht hth huw
    have e3 : r / 2 / (θ * r) = 1 / (2 * θ) := by field_simp
    rw [e3, ← hη] at hA2
    have hA3 := hdec (θ * r) ht hthθ
    have e4 : (θ * r / (r / 2)) ^ 2 = 4 * θ ^ 2 := by field_simp; ring
    rw [e4, subAffineParH1_toFun] at hA3
    have hs0 : 0 ≤ Real.sqrt ((1 / (2 * θ)) ^ (d + 2)) := Real.sqrt_nonneg _
    have hη0 : 0 ≤ η := Real.sqrt_nonneg _
    calc scalarRms volume (parabolicCylinder d (θ * r))
          (fun p => (u p - w.toFun p) + ((w.toFun p - (c + dot q p.1)) - (c₁ + dot q₁ p.1)))
        ≤ Real.sqrt ((1 / (2 * θ)) ^ (d + 2)) * η +
            C₁ * (4 * θ ^ 2) * scalarRms volume (parabolicCylinder d (r / 2))
              (fun p => w.toFun p - (c + dot q p.1)) := by linarith
      _ ≤ Real.sqrt ((1 / (2 * θ)) ^ (d + 2)) * η +
            C₁ * (4 * θ ^ 2) * (η + Real.sqrt (2 ^ (d + 2)) * F) := by
          gcongr
      _ = 4 * C₁ * θ ^ 2 * Real.sqrt (2 ^ (d + 2)) * F +
            (Real.sqrt ((1 / (2 * θ)) ^ (d + 2)) + 4 * C₁ * θ ^ 2) * η := by ring
  · rw [add_sub_cancel_left]
    rw [subAffineParH1_toFun] at hq₁
    calc euclideanNorm q₁ ≤ C₁ / (r / 2) *
          scalarRms volume (parabolicCylinder d (r / 2)) (fun p => w.toFun p - (c + dot q p.1)) :=
          hq₁
      _ ≤ C₁ / (r / 2) * (η + Real.sqrt (2 ^ (d + 2)) * F) := by gcongr
      _ = 2 * C₁ / r * (η + Real.sqrt (2 ^ (d + 2)) * F) := by field_simp

end QSH
