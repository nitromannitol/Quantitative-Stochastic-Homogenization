import QuantitativeStochasticHomogenization.Ch08.Sec03.Equation826
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricAffineImprovement
import QuantitativeStochasticHomogenization.Ch08.Sec01.Lemma81
import QuantitativeStochasticHomogenization.Ch08.Sec01.Lemma82

/-!
# Remark 8.8: the deterministic step

Armstrong, Kuusi and Mourrat, *Quantitative Stochastic Homogenization and Large-Scale
Regularity*, Section 8.3, Remark 8.8 and its proof, AKM 19502-19588: from (8.24) at the scales
`r ∈ [X, R]`, the estimate (8.25),
`sup_{t ∈ (−¼r², 0)} ‖∇u(t, ·)‖_{L̲²(B_{r/2})} ⩽ C ‖∇u‖_{L̲²(Q_R)}` for `r ∈ [X, ½R]`.

The printed proof, in its order:

* "we first use Lemmas 8.1 and 8.2 to get
  `sup_t ‖∇u(t, ·)‖_{L̲²(B_{r/2})} ⩽ C ‖∇u‖_{L̲²(Q_r)} ⩽ C r⁻¹ ‖u − (u)_{Q_{2r}}‖_{L̲²(Q_{2r})}`"
  (AKM 19517-19522): `lemma_8_2` at the radius `r/2` for the restriction of `u` to `Q_r`, and
  (8.8) of `lemma_8_1` on `Q_r ⊆ Q_{2r}` for `u − (u)_{Q_{2r}}` restricted to `Q_{2r}`. That the
  restriction to a smaller cylinder and the subtraction of a constant give weak solutions is a
  filled gap (`isParabolicSolution_restrict`, `isParabolicSolution_subAffineParH1_const`);
* "the left-hand side of (8.25) can be estimated by the left-hand side of (8.24) (up to replacing
  `r` by `2r`)" (AKM 19523-19524): the hypothesis (8.24) at the scale `2r ∈ [X, R]`;
* "it suffices by the Poincaré inequality in `B_R` to show that
  `‖u − (u)_{Q_R}‖² ⩽ C R⁻² ∫ ‖u(t, ·) − (u(t, ·))_{B_R}‖² dt + C R² ‖∇u‖²`. By the triangle
  inequality, this reduces simply to the statement (8.26)" (AKM 19525-19536): for almost every
  time, `∫_{B_R} |u(t) − (u)_{Q_R}|² ≤ 2 ∫_{B_R} |u(t) − (u(t))_{B_R}|²
  + 2 |B_R| |(u(t))_{B_R} − (u)_{Q_R}|²`, the first term by the Poincaré inequality on the ball
  (`integral_sq_sub_setAverage_ball_le`), the second, integrated in time, by `equation_8_26`
  (`scalarRms_sub_average_le_of_parabolicSolution`).

Then `remark_8_8_of_estimate : remark_8_8_of_estimate_statement`.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Restriction to a smaller cylinder and subtraction of a constant -/

/-- A weak solution of `∂ₜu = ∇·G` restricts to every sub-cylinder `V × J ⊆ U × I`. -/
theorem isParabolicFluxSolution_restrict {U V : Set (Vec d)} {I J : Set ℝ} (hVU : V ⊆ U)
    (hJI : J ⊆ I) {u : PDE.ParH1Function U I} {G : Vec d × ℝ → Vec d}
    (hu : IsParabolicFluxSolution U I u G) :
    IsParabolicFluxSolution V J (PDE.Parabolic.NashLower.restrictParH1 hVU hJI u) G := by
  intro φ
  let φ' : PDE.ParTestFunction U (interior I) :=
    ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport,
      φ.tsupport_subset.trans (prod_mono hVU (interior_mono hJI))⟩
  obtain ⟨hint, hzero⟩ := hu φ'
  have hsub : V ×ˢ J ⊆ U ×ˢ I := prod_mono hVU hJI
  refine ⟨hint.mono_set hsub, ?_⟩
  have hKm : MeasurableSet (tsupport φ.toFun) := (isClosed_tsupport _).measurableSet
  have hKS : tsupport φ.toFun ⊆ V ×ˢ J :=
    φ.tsupport_subset.trans (prod_mono subset_rfl interior_subset)
  have heq := PDE.Parabolic.NashLower.setIntegral_eq_of_zero_off'
    (μ := (volume : Measure (Vec d × ℝ))) hsub hKm hKS
    (F := fun z => -(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot (G z) (PDE.parSpaceGrad φ.toFun z))
    (fun z hz => by
      have h0 : fderiv ℝ φ.toFun z = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hz
      simp [PDE.parTimeDeriv, PDE.parSpaceGrad, h0, dot])
  exact heq.trans hzero

/-- A weak solution of `∂ₜu − ∇·(a∇u) = 0` restricts to every sub-cylinder. -/
theorem isParabolicSolution_restrict {Λ : ℝ} (a : CoefficientField d Λ) {U V : Set (Vec d)}
    {I J : Set ℝ} (hVU : V ⊆ U) (hJI : J ⊆ I) {u : PDE.ParH1Function U I}
    (hu : IsParabolicSolution a U I u (fun _ => 0)) :
    IsParabolicSolution a V J (PDE.Parabolic.NashLower.restrictParH1 hVU hJI u) (fun _ => 0) :=
  isParabolicFluxSolution_restrict hVU hJI
    (G := fun z => (a z.1).mulVec (u.grad z) + (fun _ => (0 : Vec d)) z) hu

private theorem integral_parTimeDeriv_eq_zero_r88 {φ : Vec d × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) : ∫ z, PDE.parTimeDeriv φ z = 0 := by
  have : (volume : Measure (Vec d × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hφ' : Continuous (fun z => fderiv ℝ φ z ((0 : Vec d), (1 : ℝ))) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ'c : HasCompactSupport (fun z => fderiv ℝ φ z ((0 : Vec d), (1 : ℝ))) :=
    hφc.fderiv_apply (𝕜 := ℝ) _
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Vec d × ℝ))) (f := fun _ => (1 : ℝ)) (g := φ)
    (v := ((0 : Vec d), (1 : ℝ)))
    (by simp)
    ((continuous_const.mul hφ').integrable_of_hasCompactSupport (hφ'c.mul_left))
    ((continuous_const.mul hφ.continuous).integrable_of_hasCompactSupport (hφc.mul_left))
    (fun x _ => differentiableAt_const _) (fun x _ => (hφ.differentiable (by simp)) x)
  simpa [PDE.parTimeDeriv] using h

/-- Subtracting a constant preserves weak solutions of `∂ₜu − ∇·(a∇u) = 0` (the step
"`u − (u)_{Q_{2r}}`" of AKM 19519-19522): the constant is paired with `∫ ∂ₜφ = 0`. -/
theorem isParabolicSolution_subAffineParH1_const {Λ : ℝ} (a : CoefficientField d Λ) {ρ : ℝ}
    (w : PDE.ParH1Function (ball (0 : Vec d) ρ) (Ioc (-(ρ ^ 2)) 0)) (c : ℝ)
    (hw : IsParabolicSolution a (ball 0 ρ) (Ioc (-(ρ ^ 2)) 0) w (fun _ => 0)) :
    IsParabolicSolution a (ball 0 ρ) (Ioc (-(ρ ^ 2)) 0) (subAffineParH1 w c 0) (fun _ => 0) := by
  intro φ
  obtain ⟨hint, hzero⟩ := hw φ
  have hint' : IntegrableOn (fun z => -(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot ((a z.1).mulVec (w.grad z) + 0) (PDE.parSpaceGrad φ.toFun z))
      (ball (0 : Vec d) ρ ×ˢ Ioc (-(ρ ^ 2)) 0) := hint
  have hzero' : ∫ z in ball (0 : Vec d) ρ ×ˢ Ioc (-(ρ ^ 2)) 0,
      (-(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot ((a z.1).mulVec (w.grad z) + 0) (PDE.parSpaceGrad φ.toFun z)) = 0 := hzero
  have hφ : ContDiff ℝ 1 φ.toFun := φ.contDiff
  have hφc : HasCompactSupport φ.toFun := φ.hasCompactSupport
  have hT : Continuous (PDE.parTimeDeriv φ.toFun) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hTc : HasCompactSupport (PDE.parTimeDeriv φ.toFun) := hφc.fderiv_apply (𝕜 := ℝ) (0, 1)
  have hEint : Integrable (fun z => c * PDE.parTimeDeriv φ.toFun z) :=
    (hT.integrable_of_hasCompactSupport hTc).const_mul c
  have hEout : ∀ z ∉ ball (0 : Vec d) ρ ×ˢ Ioc (-(ρ ^ 2)) 0,
      c * PDE.parTimeDeriv φ.toFun z = 0 := by
    intro z hz
    have hzt : z ∉ tsupport φ.toFun := fun h =>
      hz ⟨(φ.tsupport_subset h).1, interior_subset (φ.tsupport_subset h).2⟩
    have h0 : fderiv ℝ φ.toFun z = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hzt
    simp [PDE.parTimeDeriv, h0]
  have hpt : ∀ z, -((subAffineParH1 w c 0).toFun z * PDE.parTimeDeriv φ.toFun z) +
      dot ((a z.1).mulVec ((subAffineParH1 w c 0).grad z) + 0) (PDE.parSpaceGrad φ.toFun z) =
      (-(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot ((a z.1).mulVec (w.grad z) + 0) (PDE.parSpaceGrad φ.toFun z)) +
        c * PDE.parTimeDeriv φ.toFun z := by
    intro z
    have hg : (subAffineParH1 w c 0).grad z = w.grad z := by
      show w.grad z - 0 = w.grad z
      exact sub_zero _
    have ht : (subAffineParH1 w c 0).toFun z = w.toFun z - c := by
      show w.toFun z - (c + dot 0 z.1) = w.toFun z - c
      simp [dot]
    rw [hg, ht]
    ring
  constructor
  · exact (hint'.add hEint.integrableOn).congr (Eventually.of_forall fun z => (hpt z).symm)
  · refine (integral_congr_ae (Eventually.of_forall hpt)).trans ?_
    rw [integral_add hint' hEint.integrableOn, hzero',
      setIntegral_eq_integral_of_forall_compl_eq_zero hEout, integral_const_mul,
      integral_parTimeDeriv_eq_zero_r88 hφ hφc, mul_zero, add_zero]

/-! ## The Poincaré inequality in `B_R` and on `Q_R` -/

/-- **The Poincaré inequality in `B_R`** (AKM 19525): for `v ∈ H¹(B_R)` with gradient `G`,
`∫_{B_R} |v − (v)_{B_R}|² ≤ (2^d · 2R)² ∫_{B_R} |G|²`. -/
theorem integral_sq_sub_setAverage_ball_le {R : ℝ} (hR : 0 < R) {v : Vec d → ℝ}
    {G : Vec d → Vec d} (hv : H1 (ball (0 : Vec d) R) v G) :
    ∫ x in ball (0 : Vec d) R, (v x - ⨍ y in ball (0 : Vec d) R, v y) ^ 2 ≤
      (2 ^ d * (2 * R)) ^ 2 * ∫ x in ball (0 : Vec d) R, euclideanSq (G x) := by
  have hV := PDE.isOpenBoundedConvexDomain_euclideanBall (0 : Vec d) hR
  have hD := PDE.hasEuclideanDiameterLE_euclideanBall (0 : Vec d) hR
  have hne : (PDE.euclideanBall (0 : Vec d) R).Nonempty :=
    ⟨0, PDE.center_mem_euclideanBall 0 hR⟩
  rw [← ball_eq_PDE_euclideanBall (0 : Vec d) hR] at hV hD hne
  have h : ∫ x in ball (0 : Vec d) R, (v x - PDE.integralAverage (ball (0 : Vec d) R) v) ^ 2 ≤
      (2 ^ d * (2 * R)) ^ 2 * ∫ x in ball (0 : Vec d) R, euclideanSq (G x) :=
    PDE.centeredPoincare_sq_on_boundedConvexDomain hV hD (by positivity) hne hv.toPDEH1Function
  have havg : PDE.integralAverage (ball (0 : Vec d) R) v = ⨍ y in ball (0 : Vec d) R, v y := by
    rw [setAverage_eq, smul_eq_mul]
    rfl
  rwa [havg] at h

/-- `|B| (⨍_B w)² ≤ ∫_B w²`, from `∫_B (w − ⨍_B w)² ≥ 0`. -/
private theorem measure_mul_sq_setAverage_le_r88 {B : Set (Vec d)} (hB : volume B ≠ ⊤)
    (hb : 0 < volume.real B) {w : Vec d → ℝ} (hw : MemLp w 2 (volume.restrict B)) :
    volume.real B * (⨍ x in B, w x) ^ 2 ≤ ∫ x in B, w x ^ 2 := by
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hB
  have hw1 : Integrable w (volume.restrict B) := hw.integrable one_le_two
  have hw2 : Integrable (fun x => w x ^ 2) (volume.restrict B) := hw.integrable_sq
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ⨍ x in B, w x := ⟨_, rfl⟩
  rw [← hm]
  have hS : ∫ x in B, w x = volume.real B * m := by
    rw [hm, setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  have hi2 : Integrable (fun x => 2 * m * w x) (volume.restrict B) := hw1.const_mul _
  have hi1 : Integrable (fun x => w x ^ 2 - 2 * m * w x) (volume.restrict B) := hw2.sub hi2
  have h0 : 0 ≤ ∫ x in B, (w x - m) ^ 2 := integral_nonneg fun x => sq_nonneg _
  have e : ∫ x in B, (w x - m) ^ 2 =
      (∫ x in B, w x ^ 2) - 2 * m * (∫ x in B, w x) + volume.real B * m ^ 2 := by
    have hfun : (fun x => (w x - m) ^ 2) = fun x => w x ^ 2 - 2 * m * w x + m ^ 2 := by
      funext x
      ring
    rw [hfun, integral_add hi1 (integrable_const _), integral_sub hw2 hi2, integral_const_mul,
      setIntegral_const, smul_eq_mul]
  rw [e, hS] at h0
  linarith

private theorem poincare_algebra_r88 {b R Q Ei Y W2 s2 K C : ℝ} (hb : 0 < b) (hR : 0 < R)
    (hInt : Q ≤ 2 * K ^ 2 * Ei + 2 * b * Y) (h26 : (R ^ 2)⁻¹ * Y ≤ C * R ^ 2 * W2)
    (hW : W2 = (b * R ^ 2)⁻¹ * Ei) (hs : s2 = (b * R ^ 2)⁻¹ * Q) :
    s2 ≤ 2 * K ^ 2 * W2 + 2 * (C * R ^ 2 * W2) := by
  have hbR : 0 < b * R ^ 2 := by positivity
  rw [hs]
  calc (b * R ^ 2)⁻¹ * Q ≤ (b * R ^ 2)⁻¹ * (2 * K ^ 2 * Ei + 2 * b * Y) :=
        mul_le_mul_of_nonneg_left hInt (inv_nonneg.2 hbR.le)
    _ = 2 * K ^ 2 * ((b * R ^ 2)⁻¹ * Ei) + 2 * (b⁻¹ * b) * ((R ^ 2)⁻¹ * Y) := by
        rw [mul_inv]
        ring
    _ = 2 * K ^ 2 * ((b * R ^ 2)⁻¹ * Ei) + 2 * ((R ^ 2)⁻¹ * Y) := by
        rw [inv_mul_cancel₀ hb.ne', mul_one]
    _ ≤ 2 * K ^ 2 * W2 + 2 * (C * R ^ 2 * W2) := by
        rw [← hW]
        linarith

/-- **The parabolic Poincaré inequality on `Q_R` for weak solutions** (AKM 19525-19536): "it
suffices by the Poincaré inequality in `B_R` to show that
`‖u − (u)_{Q_R}‖²_{L̲²(Q_R)} ⩽ C R⁻² ∫_{−R²}^0 ‖u(t, ·) − (u(t, ·))_{B_R}‖²_{L̲²(B_R)} dt
+ C R² ‖∇u‖²_{L̲²(Q_R)}`. By the triangle inequality, this reduces simply to the statement
(8.26)." Hence `‖u − (u)_{Q_R}‖_{L̲²(Q_R)} ≤ C R ‖∇u‖_{L̲²(Q_R)}` with
`C² = 2 (2^d · 2)² + 2 C₂₆`, `C₂₆` the constant of `equation_8_26`. -/
theorem scalarRms_sub_average_le_of_parabolicSolution (hd : 0 < d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (R : ℝ), 0 < R →
      ∀ u : PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-(R ^ 2)) 0),
        IsParabolicSolution a (ball 0 R) (Ioc (-(R ^ 2)) 0) u (fun _ => 0) →
        scalarRms volume (parabolicCylinder d R)
            (fun z => u.toFun z - ⨍ y in parabolicCylinder d R, u.toFun y) ≤
          C * R * vectorRms volume (parabolicCylinder d R) u.grad := by
  obtain ⟨C26, hC26, h26⟩ := equation_8_26 d Λ hd hΛ
  refine ⟨Real.sqrt (2 * (2 ^ d * 2) ^ 2 + 2 * C26), Real.sqrt_pos.2 (by positivity),
    fun a R hR u hu => ?_⟩
  have h26' := h26 a R hR u hu
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ⨍ y in parabolicCylinder d R, u.toFun y := ⟨_, rfl⟩
  rw [← hm] at h26' ⊢
  have hPC : parabolicCylinder d R = ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) (0 : ℝ) := rfl
  have hBfin : volume (ball (0 : Vec d) R) ≠ ⊤ := volume_ball_ne_top' 0 R
  have hfinB : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R)) :=
    isFiniteMeasure_restrict.mpr hBfin
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) (0 : ℝ))) :=
    isFiniteMeasure_restrict.mpr (volume_ball_prod_Ioc_lt_top R _ _).ne
  have hb : 0 < volume.real (ball (0 : Vec d) R) :=
    ENNReal.toReal_pos (volume_ball_pos 0 hR).ne' hBfin
  have hT : volume.real (Ioc (-(R ^ 2)) (0 : ℝ)) = R ^ 2 := by
    rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by nlinarith [sq_nonneg R])]
    ring
  have hVQ : volume.real (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) (0 : ℝ)) =
      volume.real (ball (0 : Vec d) R) * R ^ 2 := volume_real_parabolicCylinder (d := d) (r := R)
  -- integrability on `Q_R` and Fubini
  have hum : MemLp (fun z => u.toFun z - m) 2
      (volume.restrict (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0)) := u.memL2.sub (memLp_const m)
  have hf : IntegrableOn (fun z => (u.toFun z - m) ^ 2)
      (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0) := hum.integrable_sq
  have hG2 : MemLp (fun z => euclideanNorm (u.grad z)) 2
      (volume.restrict (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0)) :=
    PDE.MeyersRH.memLp_vecEuclideanNorm_of_coord u.gradMemL2
  have hE2 : IntegrableOn (fun z => euclideanSq (u.grad z))
      (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0) :=
    hG2.integrable_sq.congr (Eventually.of_forall fun z => Real.sq_sqrt (euclideanSq_nonneg _))
  have hu1 : IntegrableOn u.toFun (ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0) :=
    u.memL2.integrable (by norm_num)
  obtain ⟨hgint, hgeq⟩ := integral_ball_prod_Ioc_eq hf
  obtain ⟨hEint, hEeq⟩ := integral_ball_prod_Ioc_eq hE2
  obtain ⟨hAint0, -⟩ := integral_ball_prod_Ioc_eq hu1
  have hgint' : IntegrableOn (fun t => ∫ x in ball (0 : Vec d) R, (u.toFun (x, t) - m) ^ 2)
      (Ioc (-(R ^ 2)) 0) := hgint
  have hEint' : IntegrableOn (fun t => ∫ x in ball (0 : Vec d) R, euclideanSq (u.grad (x, t)))
      (Ioc (-(R ^ 2)) 0) := hEint
  have hAint : IntegrableOn (fun t => ⨍ x in ball (0 : Vec d) R, u.toFun (x, t))
      (Ioc (-(R ^ 2)) 0) :=
    (hAint0.const_mul (volume.real (ball (0 : Vec d) R))⁻¹).congr
      (Eventually.of_forall fun t => by simp only [setAverage_eq, smul_eq_mul])
  have hAm : AEStronglyMeasurable
      (fun t => ((⨍ x in ball (0 : Vec d) R, u.toFun (x, t)) - m) ^ 2)
      (volume.restrict (Ioc (-(R ^ 2)) (0 : ℝ))) :=
    (continuous_pow 2).comp_aestronglyMeasurable
      (hAint.aestronglyMeasurable.sub aestronglyMeasurable_const)
  -- almost every slice: the triangle inequality with the Poincaré inequality in `B_R`
  have hpt : ∀ᵐ t ∂(volume.restrict (Ioc (-(R ^ 2)) (0 : ℝ))),
      (∫ x in ball (0 : Vec d) R, (u.toFun (x, t) - m) ^ 2) ≤
          2 * ((2 ^ d * (2 * R)) ^ 2 * ∫ x in ball (0 : Vec d) R, euclideanSq (u.grad (x, t))) +
            2 * (volume.real (ball (0 : Vec d) R) *
              ((⨍ x in ball (0 : Vec d) R, u.toFun (x, t)) - m) ^ 2) ∧
        volume.real (ball (0 : Vec d) R) *
            ((⨍ x in ball (0 : Vec d) R, u.toFun (x, t)) - m) ^ 2 ≤
          ∫ x in ball (0 : Vec d) R, (u.toFun (x, t) - m) ^ 2 := by
    filter_upwards [ae_h1_slice hR u] with t ht
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ⨍ x in ball (0 : Vec d) R, u.toFun (x, t) := ⟨_, rfl⟩
    have hvm : MemLp (fun x => u.toFun (x, t) - m) 2 (volume.restrict (ball (0 : Vec d) R)) :=
      ht.1.sub (memLp_const m)
    have hvA : MemLp (fun x => u.toFun (x, t) - A) 2 (volume.restrict (ball (0 : Vec d) R)) :=
      ht.1.sub (memLp_const A)
    have hP := integral_sq_sub_setAverage_ball_le hR ht
    have hJ := measure_mul_sq_setAverage_le_r88 hBfin hb hvm
    have havg : ⨍ x in ball (0 : Vec d) R, (u.toFun (x, t) - m) =
        (⨍ x in ball (0 : Vec d) R, u.toFun (x, t)) - m := by
      simp only [setAverage_eq, smul_eq_mul]
      rw [integral_sub (ht.1.integrable one_le_two) (integrable_const m), setIntegral_const,
        smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
    rw [havg] at hJ
    rw [← hA] at hP hJ ⊢
    have hi1 : Integrable (fun x => 2 * (u.toFun (x, t) - A) ^ 2)
        (volume.restrict (ball (0 : Vec d) R)) := hvA.integrable_sq.const_mul 2
    have htri : ∫ x in ball (0 : Vec d) R, (u.toFun (x, t) - m) ^ 2 ≤
        ∫ x in ball (0 : Vec d) R, (2 * (u.toFun (x, t) - A) ^ 2 + 2 * (A - m) ^ 2) :=
      integral_mono hvm.integrable_sq (hi1.add (integrable_const _))
        (fun x => by
          show (u.toFun (x, t) - m) ^ 2 ≤ 2 * (u.toFun (x, t) - A) ^ 2 + 2 * (A - m) ^ 2
          nlinarith [sq_nonneg (u.toFun (x, t) - A - (A - m))])
    rw [integral_add hi1 (integrable_const _), integral_const_mul, setIntegral_const,
      smul_eq_mul] at htri
    exact ⟨by linarith, hJ⟩
  -- the time integrals
  have hAint2 : IntegrableOn
      (fun t => ((⨍ x in ball (0 : Vec d) R, u.toFun (x, t)) - m) ^ 2) (Ioc (-(R ^ 2)) 0) := by
    refine Integrable.mono' (hgint'.const_mul (volume.real (ball (0 : Vec d) R))⁻¹) hAm
      (hpt.mono fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h := mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.2 hb.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul] at h
  have hi1 : IntegrableOn (fun t => 2 * (2 ^ d * (2 * R)) ^ 2 *
      ∫ x in ball (0 : Vec d) R, euclideanSq (u.grad (x, t))) (Ioc (-(R ^ 2)) 0) :=
    hEint'.const_mul _
  have hi2 : IntegrableOn (fun t => 2 * volume.real (ball (0 : Vec d) R) *
      ((⨍ x in ball (0 : Vec d) R, u.toFun (x, t)) - m) ^ 2) (Ioc (-(R ^ 2)) 0) :=
    hAint2.const_mul _
  have hInt : ∫ t in Ioc (-(R ^ 2)) (0 : ℝ), ∫ x in ball (0 : Vec d) R, (u.toFun (x, t) - m) ^ 2 ≤
      ∫ t in Ioc (-(R ^ 2)) (0 : ℝ), (2 * (2 ^ d * (2 * R)) ^ 2 *
          (∫ x in ball (0 : Vec d) R, euclideanSq (u.grad (x, t))) +
        2 * volume.real (ball (0 : Vec d) R) *
          ((⨍ x in ball (0 : Vec d) R, u.toFun (x, t)) - m) ^ 2) :=
    integral_mono_ae hgint' (hi1.add hi2) (hpt.mono fun t ht => by
      show (∫ x in ball (0 : Vec d) R, (u.toFun (x, t) - m) ^ 2) ≤
        2 * (2 ^ d * (2 * R)) ^ 2 * (∫ x in ball (0 : Vec d) R, euclideanSq (u.grad (x, t))) +
          2 * volume.real (ball (0 : Vec d) R) *
            ((⨍ x in ball (0 : Vec d) R, u.toFun (x, t)) - m) ^ 2
      linarith [ht.1])
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, ← hgeq, ← hEeq] at hInt
  -- (8.26) and the normalized norms
  rw [setAverage_eq, smul_eq_mul, hT] at h26'
  have hW : vectorRms volume (parabolicCylinder d R) u.grad ^ 2 =
      (volume.real (ball (0 : Vec d) R) * R ^ 2)⁻¹ *
        ∫ z in ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0, euclideanSq (u.grad z) := by
    rw [← hVQ]
    unfold vectorRms
    rw [hPC, setAverage_eq, smul_eq_mul, Real.sq_sqrt]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (integral_nonneg fun z => euclideanSq_nonneg _)
  have hS : scalarRms volume (parabolicCylinder d R) (fun z => u.toFun z - m) ^ 2 =
      (volume.real (ball (0 : Vec d) R) * R ^ 2)⁻¹ *
        ∫ z in ball (0 : Vec d) R ×ˢ Ioc (-(R ^ 2)) 0, (u.toFun z - m) ^ 2 := by
    rw [← hVQ]
    unfold scalarRms
    rw [hPC, setAverage_eq, smul_eq_mul, Real.sq_sqrt]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun z => sq_nonneg _)
  have hsq := poincare_algebra_r88 hb hR hInt h26' hW hS
  have hW0 : 0 ≤ vectorRms volume (parabolicCylinder d R) u.grad := Real.sqrt_nonneg _
  have hs0 : 0 ≤ scalarRms volume (parabolicCylinder d R) (fun z => u.toFun z - m) :=
    Real.sqrt_nonneg _
  refine (pow_le_pow_iff_left₀ hs0
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hR.le) hW0) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  refine hsq.trans (le_of_eq ?_)
  ring

/-! ## The deterministic step of Remark 8.8 -/

/-- **The deterministic step of Remark 8.8**, (8.25) from (8.24), AKM 19517-19536, with
`C = C₂ C₁ · 2 C₀ C_P`: `C₂` the constant of `lemma_8_2`, `C₁` that of `lemma_8_1`, `C₀` that of
(8.24) and `C_P` that of the parabolic Poincaré inequality on `Q_R`
(`scalarRms_sub_average_le_of_parabolicSolution`). For almost every `t ∈ (−r²/4, 0)`,
`‖∇u(t)‖_{L̲²(B_{r/2})} ≤ C₂ ‖∇u‖_{L̲²(Q_r)}` (Lemma 8.2 at `r/2`),
`‖∇u‖_{L̲²(Q_r)} ≤ C₁ r⁻¹ ‖u − (u)_{Q_{2r}}‖_{L̲²(Q_{2r})}` (Lemma 8.1 for `u − (u)_{Q_{2r}}`),
`(2r)⁻¹ ‖u − (u)_{Q_{2r}}‖_{L̲²(Q_{2r})} ≤ C₀ R⁻¹ ‖u − (u)_{Q_R}‖_{L̲²(Q_R)}` ((8.24) at `2r`) and
`‖u − (u)_{Q_R}‖_{L̲²(Q_R)} ≤ C_P R ‖∇u‖_{L̲²(Q_R)}`. -/
theorem remark_8_8_of_estimate : remark_8_8_of_estimate_statement := by
  intro d Λ hd hΛ C₀ hC₀
  obtain ⟨C₁, hC₁, h81⟩ := lemma_8_1 (d := d) hΛ hd
  obtain ⟨C₂, hC₂, h82⟩ := lemma_8_2 d Λ
  obtain ⟨CP, hCP, hpoin⟩ := scalarRms_sub_average_le_of_parabolicSolution (d := d) hd hΛ
  refine ⟨C₂ * (C₁ * (2 * (C₀ * CP))), by positivity, ?_⟩
  intro a X R hX hXR u hu h824 r hXr hrR
  have hr : 0 < r := by linarith
  have hR : 0 < R := by linarith
  -- Lemma 8.2 at the radius `r / 2`, for the restriction of `u` to `Q_r`
  have hrad2 : 2 * (r / 2) ≤ R := by linarith
  have hsub2 : ball (0 : Vec d) (2 * (r / 2)) ⊆ ball 0 R := fun _ hy => lt_of_lt_of_le hy hrad2
  have hI2 : Ioc (-(2 * (r / 2)) ^ 2) (0 : ℝ) ⊆ Ioc (-(R ^ 2)) 0 :=
    Ioc_subset_Ioc_left (by
      have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 2 * (r / 2))
        (by linarith : 2 * (r / 2) ≤ R) 2
      linarith)
  have h2 : ∀ᵐ t ∂(volume.restrict (Ioc (-(r / 2) ^ 2) (0 : ℝ))),
      vectorRms volume (ball (0 : Vec d) (r / 2)) (fun x => u.grad (x, t)) ≤
        C₂ * vectorRms volume (parabolicCylinder d (2 * (r / 2))) u.grad :=
    h82 a (r / 2) (by linarith) (PDE.Parabolic.NashLower.restrictParH1 hsub2 hI2 u)
      (isParabolicSolution_restrict a hsub2 hI2 hu)
  have e2 : 2 * (r / 2) = r := by ring
  rw [e2] at h2
  -- Lemma 8.1 on `Q_r ⊆ Q_{2r}`, for `u − (u)_{Q_{2r}}`
  have hrad1 : 2 * r ≤ R := by linarith
  have hsub1 : ball (0 : Vec d) (2 * r) ⊆ ball 0 R := fun _ hy => lt_of_lt_of_le hy hrad1
  have hI1 : Ioc (-(2 * r) ^ 2) (0 : ℝ) ⊆ Ioc (-(R ^ 2)) 0 :=
    Ioc_subset_Ioc_left (by
      have := pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 2 * r) (by linarith : 2 * r ≤ R) 2
      linarith)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ⨍ y in parabolicCylinder d (2 * r), u.toFun y := ⟨_, rfl⟩
  obtain ⟨v, hvg, hvf, hvs⟩ : ∃ v : PDE.ParH1Function (ball (0 : Vec d) (2 * r))
      (Ioc (-(2 * r) ^ 2) 0), v.grad = u.grad ∧ v.toFun = (fun z => u.toFun z - c) ∧
        IsParabolicSolution a (ball 0 (2 * r)) (Ioc (-(2 * r) ^ 2) 0) v (fun _ => 0) := by
    refine ⟨subAffineParH1 (PDE.Parabolic.NashLower.restrictParH1 hsub1 hI1 u) c 0, ?_, ?_,
      isParabolicSolution_subAffineParH1_const a _ c
        (isParabolicSolution_restrict a hsub1 hI1 hu)⟩
    · funext z
      show u.grad z - 0 = u.grad z
      exact sub_zero _
    · funext z
      show u.toFun z - (c + dot 0 z.1) = u.toFun z - c
      simp [dot]
  have hF0 : timeNegativeSobolevNorm (Ioc (-(2 * r) ^ 2) (0 : ℝ)) (ball (0 : Vec d) (2 * r))
      (fun _ => 0) = 0 := by
    simp [timeNegativeSobolevNorm, negativeSobolevOneNorm_zero_zero]
  have h1 := (h81 a r hr v (fun _ => 0)
    (fun i => (MemLp.zero' : MemLp (fun _ : Vec d × ℝ => (0 : ℝ)) 2 _)) hvs).1
  rw [hF0, mul_zero, add_zero, hvg, hvf] at h1
  have h1' : vectorRms volume (parabolicCylinder d r) u.grad ≤
      C₁ * r⁻¹ * scalarRms volume (parabolicCylinder d (2 * r)) (fun z => u.toFun z - c) :=
    (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg hC₁.le (inv_nonneg.2 hr.le)) (Real.sqrt_nonneg _))).1 h1
  -- (8.24) at the scale `2r`
  have h3 := h824 (2 * r) (by linarith) (by linarith)
  rw [← hc] at h3
  -- the parabolic Poincaré inequality on `Q_R`
  have h4 := hpoin a R hR u hu
  have hIsub : Ioo (-(r ^ 2) / 4) (0 : ℝ) ⊆ Ioc (-(r / 2) ^ 2) 0 := fun t ht =>
    ⟨by rw [show -(r / 2) ^ 2 = -(r ^ 2) / 4 by ring]; exact ht.1, ht.2.le⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hIsub h2] with t ht
  calc vectorRms volume (ball (0 : Vec d) (r / 2)) (fun x => u.grad (x, t))
      ≤ C₂ * vectorRms volume (parabolicCylinder d r) u.grad := ht
    _ ≤ C₂ * (C₁ * r⁻¹ *
          scalarRms volume (parabolicCylinder d (2 * r)) (fun z => u.toFun z - c)) :=
        mul_le_mul_of_nonneg_left h1' hC₂.le
    _ = C₂ * (C₁ * (2 * (1 / (2 * r) *
          scalarRms volume (parabolicCylinder d (2 * r)) (fun z => u.toFun z - c)))) := by
        ring
    _ ≤ C₂ * (C₁ * (2 * (C₀ / R * scalarRms volume (parabolicCylinder d R)
          (fun z => u.toFun z - ⨍ y in parabolicCylinder d R, u.toFun y)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left h3 zero_le_two) hC₁.le) hC₂.le
    _ ≤ C₂ * (C₁ * (2 * (C₀ / R *
          (CP * R * vectorRms volume (parabolicCylinder d R) u.grad)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity))
            zero_le_two) hC₁.le) hC₂.le
    _ = C₂ * (C₁ * (2 * (C₀ * CP * vectorRms volume (parabolicCylinder d R) u.grad *
          (R / R)))) := by
        ring
    _ = C₂ * (C₁ * (2 * (C₀ * CP))) * vectorRms volume (parabolicCylinder d R) u.grad := by
        rw [div_self hR.ne']
        ring

end QSH
