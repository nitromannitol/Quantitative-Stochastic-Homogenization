import QuantitativeStochasticHomogenization.Ch08.Sec01.TimeMollification
import QuantitativeStochasticHomogenization.AppC.IterationLemma
import EllipticRegularity.Parabolic.SliceEstimate.Step2Main
import EllipticRegularity.Parabolic.NashLower.Restrict
import EllipticRegularity.Parabolic.Rescale.Affine

/-!
# Lemma 8.2 when the time derivative is in `H¹_par`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.1, Lemma 8.2. For a solution `u ∈ H¹_par(Q_r)` of `∂ₜu - ∇·(a∇u) = 0` in `Q_r`, with a
time-independent coefficient field `a`, whose weak time derivative `v` is itself in `H¹_par(Q_r)`
and
solves the same equation, `‖∇u(t, ·)‖_{L̲²(B_{3r/4})} ≤ C ‖∇u‖_{L̲²(Q_r)}` for almost every
`t ∈ (-(3r/4)², 0]`, with `C(d, Λ)` independent of `v` (`lemma_8_2_of_weakTimeDerivative`).

The proof is the printed proof of Lemma 8.2 (AKM 18954-19038), on the unit cylinder after the
parabolic rescaling `ũ(y, s) = u(r y, r² s)`, `ṽ(y, s) = r² v(r y, r² s)`:

* (8.11) for `∂ₜu` on translated cylinders: Lemma 8.1 after an affine rescaling
  (`caccioppoli_sliceCyl`);
* (8.12), the time integration of `d/dt ∫_{B_ρ} |∇u|² = 2 ∫_{B_ρ} ∇u · ∇∂ₜu` and Young's inequality
  (`slice_energy_time_bound`);
* the test of the equation of `u` with `η ∂ₜu`, `η = ζ²` for a cutoff `ζ` of `B_s` in `B_{2s}`, and
  Cauchy-Schwarz (`dt_test_bound`); then (8.11) for `∂ₜu` on `Q_{4s}` and Young's inequality
  (`dt_local_bound`);
* the covering of `Q_{4σ'r}` by translated cylinders `Q_s(t_j, z_j)`, `s = (σ - σ') r / 2`, with
  overlap
  `N(d)` (`exists_cylinder_cover`), `ε = 1/(2N(d))` and Lemma C.6 (`covering_step`,
  `iteration_bound_lemma_C_6`);
  combined with (8.11) and (8.12) (`slice_local_bound`);
* the covering of `B_{3/4} × (-9/16, 0]` for (8.10) (`slice_estimate_unit`).

The volume-normalized norms make every power of `r` cancel in the rescaling.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Bridges between the repository notions and the library notions -/

theorem euclideanSq_eq_vecNormSq (x : Vec d) : euclideanSq x = PDE.vecNormSq x := rfl

/-- A weak solution in the sense of `IsParabolicSolution` with zero right-hand side is a weak
solution of the elliptic regularity library, for the time-independent coefficient `a z.1`. -/
theorem isParabolicWeakSolution_of_isParabolicSolution {Λ : ℝ} (a : CoefficientField d Λ)
    {U : Set (Vec d)} {I : Set ℝ} {u : PDE.ParH1Function U I}
    (hu : IsParabolicSolution a U I u (fun _ => 0)) :
    PDE.IsParabolicWeakSolution (fun z : Vec d × ℝ => a z.1) U I u := by
  intro φ
  obtain ⟨hint, hzero⟩ := hu φ
  have hfun : PDE.parWeakIntegrand (fun z : Vec d × ℝ => a z.1) u φ.toFun =
      fun z => -(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot ((a z.1).mulVec (u.grad z) + (fun _ => (0 : Vec d)) z)
          (PDE.parSpaceGrad φ.toFun z) := by
    funext z
    simp only [PDE.parWeakIntegrand, add_zero]
    rfl
  rw [hfun]
  exact ⟨hint, hzero⟩

/-- A coefficient field is a time-independent parabolic coefficient field of the library, with
ellipticity constants `1` and `max Λ 1`. -/
theorem isParabolicCoeff_coefficientField {Λ : ℝ} (a : CoefficientField d Λ) (U : Set (Vec d))
    (I : Set ℝ) :
    PDE.IsParabolicCoeff 1 (max Λ 1) (fun z : Vec d × ℝ => a z.1) U I where
  measurable i j := by
    have h1 : AEMeasurable (fun x : Vec d => a x i j) volume :=
      (a.locally_integrable i j).aestronglyMeasurable.aemeasurable
    have h2 : AEMeasurable (fun z : Vec d × ℝ => a z.1 i j) volume := by
      rw [Measure.volume_eq_prod]
      exact h1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact h2.mono_measure Measure.restrict_le_self
  elliptic := Eventually.of_forall fun z =>
    coefficientField_isEllipticMatrix a (le_max_right _ _) (le_max_left _ _) z.1

theorem vecDot_matVecMul_coefficientField_le {Λ : ℝ} (a : CoefficientField d Λ) (x ξ : Vec d) :
    PDE.vecDot ξ (PDE.matVecMul (a x) ξ) ≤ max Λ 1 * PDE.vecNormSq ξ :=
  (a.elliptic x ξ).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (PDE.vecNormSq_nonneg ξ))

/-! ## A constant multiple of an energy function -/

/-- The constant multiple `k u` of an energy function, with gradient `k ∇u`. -/
def scaleParH1 {U : Set (Vec d)} {I : Set ℝ} (k : ℝ) (u : PDE.ParH1Function U I) :
    PDE.ParH1Function U I where
  toFun := fun z => k * u.toFun z
  grad := fun z => k • u.grad z
  memL2 := u.memL2.const_mul k
  gradMemL2 i := (u.gradMemL2 i).const_mul k
  sliceWeakGradient := by
    filter_upwards [u.sliceWeakGradient] with t ht i
    exact PDE.Parabolic.Rescale.hasWeakPartialDerivOn_const_mul (ht i) k
  sliceL2loc t ht K hK hKU := (u.sliceL2loc t ht K hK hKU).const_mul k
  weakCont ψ hψ := by
    have h := (u.weakCont ψ hψ).const_smul k
    refine h.congr fun t _ => ?_
    show (∫ x in U, k * u.toFun (x, t) * ψ x) = k * ∫ x in U, u.toFun (x, t) * ψ x
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_assoc _ _ _)

/-! ## The parabolic rescaling of the slice estimate -/

section Rescaling

open PDE.Parabolic.Rescale

theorem Ioc_zero_sub_subset (r : ℝ) : Ioc (0 - r ^ 2) 0 ⊆ Ioc (-r ^ 2) 0 := by
  rw [zero_sub]

theorem integral_comp_cylMap_unitCylinder {r : ℝ} (hr : 0 < r) (g : Vec d × ℝ → ℝ) :
    ∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, g (cylMap 0 r 0 z) =
      (r ^ (d + 2))⁻¹ * ∫ w in PDE.euclideanBall (0 : Vec d) r ×ˢ Ioc (-r ^ 2) 0, g w := by
  have h := integral_comp_of_map_eq_smul (cylMap_measurableEmbedding (0 : Vec d) hr 0)
    (map_restrict_unitCylinder (0 : Vec d) hr 0) g
  rw [zero_sub] at h
  rw [h, smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]

theorem integral_comp_spaceMap_ball {r : ℝ} (hr : 0 < r) (ρ : ℝ) (g : Vec d → ℝ) :
    ∫ y in PDE.euclideanBall (0 : Vec d) ρ, g (spaceMap 0 r y) =
      (r ^ d)⁻¹ * ∫ x in PDE.euclideanBall (0 : Vec d) (r * ρ), g x := by
  have h := integral_comp_of_map_eq_smul (spaceMap_measurableEmbedding (0 : Vec d) hr)
    (map_restrict_spaceMap (0 : Vec d) hr (PDE.euclideanBall (0 : Vec d) ρ)) g
  rw [spaceMap_image_euclideanBall (0 : Vec d) 0 hr ρ] at h
  have h0 : spaceMap (0 : Vec d) r 0 = 0 := by simp [spaceMap_apply]
  rw [h0] at h
  rw [h, smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]

theorem vecNormSq_smul (k : ℝ) (x : Vec d) : PDE.vecNormSq (k • x) = k ^ 2 * PDE.vecNormSq x := by
  unfold PDE.vecNormSq
  rw [vecDot_smul_smul']
  ring

theorem integral_slice_rescale {r : ℝ} (hr : 0 < r) {I' : Set ℝ} (hI' : Ioc (0 - r ^ 2) 0 ⊆ I')
    (u : PDE.ParH1Function (PDE.euclideanBall (0 : Vec d) r) I') (s : ℝ) :
    ∫ y in PDE.euclideanBall (0 : Vec d) (3 / 4),
        PDE.vecNormSq ((rescaleParH1 0 hr 0 hI' u).grad (y, s)) =
      r ^ 2 * ((r ^ d)⁻¹ * ∫ x in PDE.euclideanBall (0 : Vec d) (r * (3 / 4)),
        PDE.vecNormSq (u.grad (x, timeMap 0 r s))) := by
  have h := integral_comp_spaceMap_ball hr (3 / 4)
    (fun x => PDE.vecNormSq (u.grad (x, timeMap 0 r s)))
  simp only [rescaleParH1, vecNormSq_smul]
  rw [integral_const_mul]
  exact congrArg _ h

theorem integral_cylinder_rescale {r : ℝ} (hr : 0 < r) {I' : Set ℝ} (hI' : Ioc (0 - r ^ 2) 0 ⊆ I')
    (u : PDE.ParH1Function (PDE.euclideanBall (0 : Vec d) r) I') :
    ∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        PDE.vecNormSq ((rescaleParH1 0 hr 0 hI' u).grad z) =
      r ^ 2 * ((r ^ (d + 2))⁻¹ * ∫ w in PDE.euclideanBall (0 : Vec d) r ×ˢ Ioc (-r ^ 2) 0,
        PDE.vecNormSq (u.grad w)) := by
  have h := integral_comp_cylMap_unitCylinder (d := d) hr (fun w => PDE.vecNormSq (u.grad w))
  simp only [rescaleParH1, vecNormSq_smul]
  rw [integral_const_mul]
  exact congrArg _ h

/-- The scaled time derivative `r² v ∘ Φ` is the weak time derivative of `u ∘ Φ` on the unit
cylinder. -/
theorem isWeakTimeDerivative_rescale {r : ℝ} (hr : 0 < r)
    {u v : PDE.ParH1Function (PDE.euclideanBall (0 : Vec d) r) (Ioc (-r ^ 2) 0)}
    (hv : IsWeakTimeDerivative (PDE.euclideanBall (0 : Vec d) r) (Ioc (-r ^ 2) 0) u v) :
    IsWeakTimeDerivative (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0)
      (rescaleParH1 0 hr 0 (Ioc_zero_sub_subset r) u)
      (rescaleParH1 0 hr 0 (Ioc_zero_sub_subset r) (scaleParH1 (r ^ 2) v)) := by
  intro ψ
  have hI := Ioc_zero_sub_subset r
  have hcomp : (pullbackTest (0 : Vec d) hr 0 hI ψ).toFun ∘ cylMap (0 : Vec d) r 0 = ψ.toFun :=
    pullbackTest_comp_cylMap 0 hr 0 hI ψ
  have h := hv (pullbackTest (0 : Vec d) hr 0 hI ψ)
  have e1 : ∀ z, (rescaleParH1 0 hr 0 hI (scaleParH1 (r ^ 2) v)).toFun z * ψ.toFun z =
      r ^ 2 * (v.toFun (cylMap 0 r 0 z) *
        (pullbackTest (0 : Vec d) hr 0 hI ψ).toFun (cylMap 0 r 0 z)) := by
    intro z
    rw [← hcomp]
    simp only [rescaleParH1, scaleParH1, Function.comp_apply]
    ring
  have e2 : ∀ z, (rescaleParH1 0 hr 0 hI u).toFun z * PDE.parTimeDeriv ψ.toFun z =
      r ^ 2 * (u.toFun (cylMap 0 r 0 z) *
        PDE.parTimeDeriv (pullbackTest (0 : Vec d) hr 0 hI ψ).toFun (cylMap 0 r 0 z)) := by
    intro z
    rw [← hcomp, parTimeDeriv_comp_cylMap 0 r 0 (pullbackTest (0 : Vec d) hr 0 hI ψ).contDiff z]
    simp only [rescaleParH1]
    ring
  simp_rw [e1, e2]
  rw [integral_const_mul, integral_const_mul,
    integral_comp_cylMap_unitCylinder hr (fun w => v.toFun w *
      (pullbackTest (0 : Vec d) hr 0 hI ψ).toFun w),
    integral_comp_cylMap_unitCylinder hr (fun w => u.toFun w *
      PDE.parTimeDeriv (pullbackTest (0 : Vec d) hr 0 hI ψ).toFun w)]
  rw [h]
  ring

theorem slice_norm_algebra {r K ω Gt I : ℝ} (hr : 0 < r) (hω : 0 < ω) (d : ℕ)
    (hs : r ^ 2 * ((r ^ d)⁻¹ * Gt) ≤ K * (r ^ 2 * ((r ^ (d + 2))⁻¹ * I))) :
    ((3 * r / 4) ^ d * ω)⁻¹ * Gt ≤ K * (4 / 3) ^ d * ((r ^ d * ω * r ^ 2)⁻¹ * I) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hpos : 0 < (3 * r / 4) ^ d * ω := by positivity
  have hX : (r ^ d)⁻¹ * Gt ≤ K * ((r ^ (d + 2))⁻¹ * I) :=
    le_of_mul_le_mul_left (a := r ^ 2) (hs.trans_eq (by ring)) (pow_pos hr 2)
  have h : Gt ≤ K * (r ^ 2)⁻¹ * I :=
    calc Gt = r ^ d * ((r ^ d)⁻¹ * Gt) := by field_simp
      _ ≤ r ^ d * (K * ((r ^ (d + 2))⁻¹ * I)) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
      _ = K * (r ^ 2)⁻¹ * I := by
        rw [pow_add]
        field_simp
  have h1 : (3 * r / 4) ^ d = (3 / 4) ^ d * r ^ d := by
    rw [← mul_pow]; ring_nf
  have h2 : (4 / 3 : ℝ) ^ d = ((3 / 4 : ℝ) ^ d)⁻¹ := by
    rw [← inv_pow]; norm_num
  calc ((3 * r / 4) ^ d * ω)⁻¹ * Gt ≤ ((3 * r / 4) ^ d * ω)⁻¹ * (K * (r ^ 2)⁻¹ * I) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 hpos.le)
    _ = K * (4 / 3) ^ d * ((r ^ d * ω * r ^ 2)⁻¹ * I) := by
        rw [h1, h2]
        field_simp

end Rescaling



open PDE.Parabolic.Rescale

/-! ## Translated cylinders -/

/-- The cylinder `Q_ρ(t₀, x₀) = B_ρ(x₀) × (t₀ - ρ², t₀]`. -/
def sliceCyl (x₀ : Vec d) (t₀ ρ : ℝ) : Set (Vec d × ℝ) :=
  PDE.euclideanBall x₀ ρ ×ˢ Ioc (t₀ - ρ ^ 2) t₀

theorem measurableSet_sliceCyl (x₀ : Vec d) (t₀ ρ : ℝ) : MeasurableSet (sliceCyl x₀ t₀ ρ) :=
  (PDE.isOpen_euclideanBall x₀ ρ).measurableSet.prod measurableSet_Ioc

theorem parabolicCylinder_eq_sliceCyl {r : ℝ} (hr : 0 < r) :
    parabolicCylinder d r = sliceCyl 0 0 r := by
  rw [parabolicCylinder, sliceCyl, ball_eq_euclideanBall 0 hr, zero_sub]

theorem timeMap_image_Ioc_sub (T₀ : ℝ) {r : ℝ} (hr : 0 < r) (ρ : ℝ) :
    timeMap T₀ r '' Ioc (0 - ρ ^ 2) 0 = Ioc (T₀ - (r * ρ) ^ 2) T₀ := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have e : (r * ρ) ^ 2 = r ^ 2 * ρ ^ 2 := by ring
  ext t
  constructor
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    rw [timeMap_apply, e]
    constructor
    · have := mul_lt_mul_of_pos_left h1 hr2
      linarith
    · have := mul_nonpos_of_nonneg_of_nonpos hr2.le h2
      linarith
  · rintro ⟨h1, h2⟩
    rw [e] at h1
    refine ⟨(t - T₀) / r ^ 2, ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ hr2]; linarith
    · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hr2.le
    · rw [timeMap_apply]; field_simp; ring

theorem cylMap_image_sliceCyl (c : Vec d) {r : ℝ} (hr : 0 < r) (T₀ ρ : ℝ) :
    cylMap c r T₀ '' sliceCyl 0 0 ρ = sliceCyl c T₀ (r * ρ) := by
  rw [sliceCyl, cylMap_image_prod, spaceMap_image_euclideanBall c 0 hr ρ,
    timeMap_image_Ioc_sub T₀ hr ρ, sliceCyl]
  simp [spaceMap_apply]

theorem integral_sliceCyl_comp_cylMap (c : Vec d) {r : ℝ} (hr : 0 < r) (T₀ ρ : ℝ)
    (g : Vec d × ℝ → ℝ) :
    ∫ z in sliceCyl 0 0 ρ, g (cylMap c r T₀ z) =
      (r ^ (d + 2))⁻¹ * ∫ w in sliceCyl c T₀ (r * ρ), g w := by
  rw [integral_comp_of_map_eq_smul (cylMap_measurableEmbedding c hr T₀)
    (map_restrict_cylMap c hr T₀ _) g, cylMap_image_sliceCyl c hr T₀ ρ, smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity)]

theorem volume_real_sliceCyl (x₀ : Vec d) (t₀ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    volume.real (sliceCyl x₀ t₀ ρ) =
      ρ ^ d * (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal * ρ ^ 2 := by
  rw [sliceCyl, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
    Real.volume_Ioc, sub_sub_cancel, ENNReal.toReal_ofReal (sq_nonneg ρ)]
  rw [← PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos x₀ hρ]

/-! ## Coefficient fields under affine maps, and the bridge back to `IsParabolicSolution` -/

/-- The coefficient field `y ↦ a(c + r y)`, with the ellipticity bound `Λ ≤ Λ'`. -/
def coefficientFieldAffine {Λ Λ' : ℝ} (hΛ : Λ ≤ Λ') (a : CoefficientField d Λ) (c : Vec d)
    {r : ℝ} (hr : 0 < r) : CoefficientField d Λ' where
  field y := a (spaceMap c r y)
  locally_integrable i j := by
    have hf := a.locally_integrable i j
    rw [locallyIntegrable_iff] at hf ⊢
    intro K hK
    exact integrable_comp_of_map_eq_smul (spaceMap_measurableEmbedding c hr)
      ENNReal.ofReal_ne_top (map_restrict_spaceMap c hr K)
      (hf _ (hK.image (continuous_spaceMap c r)))
  symmetric y := a.symmetric _
  elliptic y ξ := ⟨(a.elliptic _ ξ).1, (a.elliptic _ ξ).2.trans
    (mul_le_mul_of_nonneg_right hΛ (by
      unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _))⟩

/-- A weak solution of the elliptic regularity library for the coefficient `A z = b z.1` is a weak
solution in the sense of `IsParabolicSolution` with zero right-hand side. -/
theorem isParabolicSolution_of_isParabolicWeakSolution {Λ : ℝ} (b : CoefficientField d Λ)
    {U : Set (Vec d)} {I : Set ℝ} {u : PDE.ParH1Function U I} (A : Vec d × ℝ → PDE.Mat d)
    (hA : ∀ z, A z = b z.1) (hu : PDE.IsParabolicWeakSolution A U I u) :
    IsParabolicSolution b U I u (fun _ => 0) := by
  intro φ
  obtain ⟨hint, hzero⟩ := hu φ
  have hfun : PDE.parWeakIntegrand A u φ.toFun =
      fun z => -(u.toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot ((b z.1).mulVec (u.grad z) + (fun _ => (0 : Vec d)) z)
          (PDE.parSpaceGrad φ.toFun z) := by
    funext z
    simp only [PDE.parWeakIntegrand, add_zero, hA]
    rfl
  rw [hfun] at hint hzero
  exact ⟨hint, hzero⟩

theorem timeNegativeSobolevNorm_fun_zero (I : Set ℝ) (U : Set (Vec d)) :
    timeNegativeSobolevNorm I U (fun _ => 0) = 0 := by
  unfold timeNegativeSobolevNorm
  have h0 : negativeSobolevOneNorm 2 U (fun _ => 0) (fun _ => (0 : Vec d)) = 0 := by
    simp [negativeSobolevOneNorm, distributionPairing, dot]
  simp [h0, ENNReal.zero_rpow_of_pos]

private theorem cacc_algebra {X Y k ω s C ρ : ℝ} (hk : 0 < k) (hω : 0 < ω) (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hρ : 0 < ρ) (hY : 0 ≤ Y) (hC : 0 < C)
    (h : (s * ω * (1 / 2) ^ 2)⁻¹ * ((2 * ρ) ^ 2 * (k * X)) ≤
      (C * (1 / 2)⁻¹) ^ 2 * ((1 * ω * 1 ^ 2)⁻¹ * (k * Y))) :
    X ≤ C ^ 2 * (ρ ^ 2)⁻¹ * Y := by
  have h1 : (s * ω * (1 / 2) ^ 2)⁻¹ * ((2 * ρ) ^ 2 * (k * X)) =
      (16 * ρ ^ 2 * k / (s * ω)) * X := by
    field_simp
    ring
  have h2 : (C * (1 / 2)⁻¹) ^ 2 * ((1 * ω * 1 ^ 2)⁻¹ * (k * Y)) = (4 * C ^ 2 * k / ω) * Y := by
    field_simp
    ring
  rw [h1, h2] at h
  have hpos : 0 < 16 * ρ ^ 2 * k / (s * ω) := by positivity
  have hX : X ≤ (4 * C ^ 2 * k / ω) * Y / (16 * ρ ^ 2 * k / (s * ω)) := by
    rw [le_div_iff₀ hpos]
    linarith
  have hY' : 0 ≤ C ^ 2 * (ρ ^ 2)⁻¹ * Y := by positivity
  calc X ≤ (4 * C ^ 2 * k / ω) * Y / (16 * ρ ^ 2 * k / (s * ω)) := hX
    _ = C ^ 2 * (ρ ^ 2)⁻¹ * Y * (s / 4) := by
        field_simp
        ring
    _ ≤ C ^ 2 * (ρ ^ 2)⁻¹ * Y * 1 := by
        gcongr
        linarith
    _ = C ^ 2 * (ρ ^ 2)⁻¹ * Y := mul_one _

/-- **(8.11) on a translated cylinder.** Lemma 8.1 ((8.8) with `u* = 0`), applied to a weak
solution `v` on `Q_{2ρ}(t₀, x₀)` after the parabolic rescaling of `Q_{2ρ}(t₀, x₀)` to the unit
cylinder: `∫_{Q_ρ(t₀, x₀)} |∇v|² ≤ C ρ⁻² ∫_{Q_{2ρ}(t₀, x₀)} v²`. -/
theorem caccioppoli_sliceCyl {Λ : ℝ} (hd : 0 < d) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (a : CoefficientField d Λ) {U : Set (Vec d)} {I : Set ℝ},
      ∀ v : PDE.ParH1Function U I,
      PDE.IsParabolicWeakSolution (fun z : Vec d × ℝ => a z.1) U I v →
      ∀ (x₀ : Vec d) (t₀ ρ : ℝ), 0 < ρ →
        PDE.euclideanBall x₀ (2 * ρ) ⊆ U → Ioc (t₀ - (2 * ρ) ^ 2) t₀ ⊆ I →
        ∫ z in sliceCyl x₀ t₀ ρ, PDE.vecNormSq (v.grad z) ≤
          C₁ * (ρ ^ 2)⁻¹ * ∫ z in sliceCyl x₀ t₀ (2 * ρ), v.toFun z ^ 2 := by
  obtain ⟨C, hC, hL⟩ := lemma_8_1 (d := d) (Λ := max Λ 1) (le_max_right _ _) hd
  refine ⟨C ^ 2, by positivity, ?_⟩
  intro a U I v hv x₀ t₀ ρ hρ hB hJ
  have h2ρ : 0 < 2 * ρ := by linarith
  set w := PDE.Parabolic.NashLower.restrictParH1 hB hJ v with hwdef
  have hw : PDE.IsParabolicWeakSolution (fun z : Vec d × ℝ => a z.1) (PDE.euclideanBall x₀ (2 * ρ))
      (Ioc (t₀ - (2 * ρ) ^ 2) t₀) w :=
    PDE.Parabolic.NashLower.isParabolicWeakSolution_restrict hB hJ hv
  set vt := rescaleParH1 x₀ h2ρ t₀ (subset_refl (Ioc (t₀ - (2 * ρ) ^ 2) t₀)) w with hvtdef
  have hvt := isParabolicWeakSolution_rescale (fun z : Vec d × ℝ => a z.1) x₀ h2ρ t₀
    measurableSet_Ioc (subset_refl _) w hw
  set b : CoefficientField d (max Λ 1) := coefficientFieldAffine (le_max_left Λ 1) a x₀ h2ρ
  have hsol : IsParabolicSolution b (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) vt
      (fun _ => 0) :=
    isParabolicSolution_of_isParabolicWeakSolution b _ (fun z => rfl) hvt
  have hL' := hL b (1 / 2) (by norm_num)
  have e1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  rw [e1, one_pow, ball_eq_euclideanBall 0 one_pos] at hL'
  have hmain := (hL' vt (fun _ => 0) (fun _ => MemLp.zero') hsol).1
  rw [timeNegativeSobolevNorm_fun_zero, mul_zero, add_zero] at hmain
  have hRHS : 0 ≤ C * (1 / 2)⁻¹ *
      scalarRms volume (parabolicCylinder d 1) vt.toFun := by
    unfold scalarRms; positivity
  have hreal := (ENNReal.ofReal_le_ofReal_iff hRHS).1 hmain
  -- volumes and integrals
  obtain ⟨ω, hωdef⟩ : ∃ ω, ω = (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal := ⟨_, rfl⟩
  have hω : 0 < ω := hωdef ▸ PDE.volume_euclideanBall_toReal_pos 0 one_pos
  have hPh := volume_real_sliceCyl (0 : Vec d) 0 (ρ := 1 / 2) (by norm_num)
  have hP1 := volume_real_sliceCyl (0 : Vec d) 0 (ρ := 1) one_pos
  rw [← hωdef] at hPh hP1
  have hG : ∫ z in sliceCyl 0 0 (1 / 2), euclideanSq (vt.grad z) =
      (2 * ρ) ^ 2 * (((2 * ρ) ^ (d + 2))⁻¹ *
        ∫ z in sliceCyl x₀ t₀ ρ, PDE.vecNormSq (v.grad z)) := by
    have := integral_sliceCyl_comp_cylMap x₀ h2ρ t₀ (1 / 2) (fun w => PDE.vecNormSq (v.grad w))
    rw [show 2 * ρ * (1 / 2) = ρ by ring] at this
    rw [← this, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hvtdef, hwdef, rescaleParH1, PDE.Parabolic.NashLower.restrictParH1_grad,
      euclideanSq_eq_vecNormSq, vecNormSq_smul]
  have hF : ∫ z in sliceCyl 0 0 1, vt.toFun z ^ 2 =
      ((2 * ρ) ^ (d + 2))⁻¹ * ∫ z in sliceCyl x₀ t₀ (2 * ρ), v.toFun z ^ 2 := by
    have := integral_sliceCyl_comp_cylMap x₀ h2ρ t₀ 1 (fun w => v.toFun w ^ 2)
    rw [mul_one] at this
    rw [← this]
    rfl
  have hrms : vectorRms volume (parabolicCylinder d (1 / 2)) vt.grad =
      Real.sqrt ((volume.real (sliceCyl (0 : Vec d) 0 (1 / 2)))⁻¹ *
        ∫ z in sliceCyl 0 0 (1 / 2), euclideanSq (vt.grad z)) := by
    rw [parabolicCylinder_eq_sliceCyl (by norm_num)]
    unfold vectorRms
    rw [setAverage_eq, smul_eq_mul]
  have hsrms : scalarRms volume (parabolicCylinder d 1) vt.toFun =
      Real.sqrt ((volume.real (sliceCyl (0 : Vec d) 0 1))⁻¹ *
        ∫ z in sliceCyl 0 0 1, vt.toFun z ^ 2) := by
    rw [parabolicCylinder_eq_sliceCyl one_pos]
    unfold scalarRms
    rw [setAverage_eq, smul_eq_mul]
  rw [hrms, hsrms, hG, hF, hPh, hP1] at hreal
  have hY : 0 ≤ ∫ z in sliceCyl x₀ t₀ (2 * ρ), v.toFun z ^ 2 :=
    integral_nonneg fun z => sq_nonneg _
  have hX : 0 ≤ ∫ z in sliceCyl x₀ t₀ ρ, PDE.vecNormSq (v.grad z) :=
    integral_nonneg fun z => PDE.vecNormSq_nonneg _
  have hk : 0 < ((2 * ρ) ^ (d + 2))⁻¹ := by positivity
  have hA : 0 ≤ ((1 / 2) ^ d * ω * (1 / 2) ^ 2)⁻¹ *
      ((2 * ρ) ^ 2 * (((2 * ρ) ^ (d + 2))⁻¹ *
        ∫ z in sliceCyl x₀ t₀ ρ, PDE.vecNormSq (v.grad z))) := by
    positivity
  have hB' : 0 ≤ (1 ^ d * ω * 1 ^ 2)⁻¹ *
      (((2 * ρ) ^ (d + 2))⁻¹ * ∫ z in sliceCyl x₀ t₀ (2 * ρ), v.toFun z ^ 2) := by
    positivity
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hreal 2
  rw [Real.sq_sqrt hA, mul_pow (C * (1 / 2)⁻¹), Real.sq_sqrt hB'] at hsq
  rw [one_pow] at hsq
  exact cacc_algebra (s := (1 / 2) ^ d) hk hω (by positivity)
    (pow_le_one₀ (by norm_num) (by norm_num)) hρ hY hC
    (by simpa only [one_pow] using hsq)



theorem integrable_vecNormSq_of_memLp {μ : Measure (Vec d × ℝ)} {F : Vec d × ℝ → Vec d}
    (hF : ∀ i, MemLp (fun z => F z i) 2 μ) : Integrable (fun z => PDE.vecNormSq (F z)) μ := by
  unfold PDE.vecNormSq PDE.vecDot
  exact integrable_finsetSum _ fun i _ => (hF i).integrable_mul (hF i)

/-! ## The time derivative of `∫_B |∇u(t)|²` -/

private theorem restrict_prod_eq_slice (B : Set (Vec d)) (I : Set ℝ) :
    (volume.restrict B).prod (volume.restrict I) =
      (volume : Measure (Vec d × ℝ)).restrict (B ×ˢ I) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

private theorem ae_ae_of_ae_restrict_prod {B : Set (Vec d)} {I : Set ℝ} {P : Vec d × ℝ → Prop}
    (h : ∀ᵐ z ∂(volume : Measure (Vec d × ℝ)).restrict (B ×ˢ I), P z) :
    ∀ᵐ t ∂(volume.restrict I), ∀ᵐ x ∂(volume.restrict B), P (x, t) := by
  rw [← restrict_prod_eq_slice] at h
  have h' := (Measure.measurePreserving_swap (μ := volume.restrict I)
    (ν := volume.restrict B)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod h'

/-- The fundamental theorem of calculus for `|g|²` along a `C¹` curve:
`|g(t)|² - |g(s)|² = ∫_s^t 2 g · g'`. -/
theorem vecNormSq_sub_eq_integral {g h : ℝ → Vec d} {s t : ℝ} (hst : s ≤ t)
    (hder : ∀ τ ∈ Icc s t, ∀ i, HasDerivAt (fun σ => g σ i) (h τ i) τ ∧
      ContinuousAt (fun σ => h σ i) τ) :
    PDE.vecNormSq (g t) - PDE.vecNormSq (g s) =
      ∫ σ in Ioc s t, 2 * PDE.vecDot (g σ) (h σ) := by
  have hd : ∀ τ ∈ uIcc s t, HasDerivAt (fun σ => PDE.vecNormSq (g σ))
      (2 * PDE.vecDot (g τ) (h τ)) τ := by
    intro τ hτ
    rw [uIcc_of_le hst] at hτ
    unfold PDE.vecNormSq PDE.vecDot
    have := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hder τ hτ i).1.mul (hder τ hτ i).1)
    convert this using 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hc : ContinuousOn (fun τ => 2 * PDE.vecDot (g τ) (h τ)) (uIcc s t) := by
    intro τ hτ
    rw [uIcc_of_le hst] at hτ
    refine ContinuousAt.continuousWithinAt ?_
    unfold PDE.vecDot
    exact continuousAt_const.mul (tendsto_finsetSum _ fun i _ =>
      ((hder τ hτ i).1.continuousAt).mul (hder τ hτ i).2)
  rw [← intervalIntegral.integral_of_le hst]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable).symm

/-- **(8.12) before Caccioppoli.** If `G = ∇u` and `H = ∇∂ₜu` almost everywhere, with
`τ ↦ G(x, τ)` differentiable with continuous derivative `H(x, τ)` for almost every `x`, then for
almost every `t ∈ (t₀ - ρ², t₀]`,
`∫_{B_ρ(x₀)} |∇u(t)|² ≤ 2 ρ⁻² ∫_{Q_ρ} |∇u|² + ρ² ∫_{Q_ρ} |∇∂ₜu|²`: the book's time integration
`d/dt ∫_{B_ρ} |∇u|² = 2 ∫_{B_ρ} ∇u · ∇∂ₜu`, integrated from a time `s ∈ (t₀ - ρ², t₀]` and
averaged in `s`, then Young's inequality. -/
theorem slice_energy_time_bound
    (u v : PDE.ParH1Function (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0))
    (G H : Vec d × ℝ → Vec d)
    (hG : ∀ᵐ z ∂(volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)),
      G z = u.grad z)
    (hH : ∀ᵐ z ∂(volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)),
      H z = v.grad z)
    (hder : ∀ᵐ x ∂(volume.restrict (PDE.euclideanBall (0 : Vec d) 1)), ∀ τ ∈ Ioo (-1 : ℝ) 0,
      ∀ i, HasDerivAt (fun σ => G (x, σ) i) (H (x, τ) i) τ ∧
        ContinuousAt (fun σ => H (x, σ) i) τ)
    (x₀ : Vec d) {t₀ ρ : ℝ} (hρ : 0 < ρ)
    (hB : PDE.euclideanBall x₀ ρ ⊆ PDE.euclideanBall (0 : Vec d) 1)
    (hp : -1 < t₀ - ρ ^ 2) (ht₀ : t₀ ≤ 0) :
    ∀ᵐ t ∂(volume.restrict (Ioc (t₀ - ρ ^ 2) t₀)),
      ∫ x in PDE.euclideanBall x₀ ρ, PDE.vecNormSq (u.grad (x, t)) ≤
        2 * (ρ ^ 2)⁻¹ * (∫ z in sliceCyl x₀ t₀ ρ, PDE.vecNormSq (u.grad z)) +
          ρ ^ 2 * ∫ z in sliceCyl x₀ t₀ ρ, PDE.vecNormSq (v.grad z) := by
  set B := PDE.euclideanBall x₀ ρ with hBdef
  set J := Ioc (t₀ - ρ ^ 2) t₀ with hJdef
  have hQdef : sliceCyl x₀ t₀ ρ = B ×ˢ J := rfl
  rw [hQdef]
  have hJI : J ⊆ Ioc (-1 : ℝ) 0 := Ioc_subset_Ioc hp.le ht₀
  have hQ : B ×ˢ J ⊆ PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0 := prod_mono hB hJI
  have hμQ : volume.restrict (B ×ˢ J) ≤
      volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) :=
    Measure.restrict_mono hQ le_rfl
  have hGQ := ae_restrict_of_ae_restrict_of_subset hQ hG
  have hHQ := ae_restrict_of_ae_restrict_of_subset hQ hH
  have hGi : ∀ i, MemLp (fun z => G z i) 2 (volume.restrict (B ×ˢ J)) := fun i =>
    ((u.gradMemL2 i).mono_measure hμQ).ae_eq (hGQ.mono fun z hz => by simp only [hz])
  have hHi : ∀ i, MemLp (fun z => H z i) 2 (volume.restrict (B ×ˢ J)) := fun i =>
    ((v.gradMemL2 i).mono_measure hμQ).ae_eq (hHQ.mono fun z hz => by simp only [hz])
  have hGsq := integrable_vecNormSq_of_memLp hGi
  have hHsq := integrable_vecNormSq_of_memLp hHi
  have hP : Integrable (fun z => PDE.vecDot (G z) (H z)) (volume.restrict (B ×ˢ J)) := by
    unfold PDE.vecDot
    exact integrable_finsetSum _ fun i _ => (hGi i).integrable_mul (hHi i)
  have hGu : ∫ z in B ×ˢ J, PDE.vecNormSq (G z) = ∫ z in B ×ˢ J, PDE.vecNormSq (u.grad z) :=
    integral_congr_ae (hGQ.mono fun z hz => by simp only [hz])
  have hHv : ∫ z in B ×ˢ J, PDE.vecNormSq (H z) = ∫ z in B ×ˢ J, PDE.vecNormSq (v.grad z) :=
    integral_congr_ae (hHQ.mono fun z hz => by simp only [hz])
  -- Young's inequality
  have hY : 2 * ∫ z in B ×ˢ J, |PDE.vecDot (G z) (H z)| ≤
      (ρ ^ 2)⁻¹ * (∫ z in B ×ˢ J, PDE.vecNormSq (G z)) +
        ρ ^ 2 * ∫ z in B ×ˢ J, PDE.vecNormSq (H z) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hGsq.const_mul _) (hHsq.const_mul _)]
    refine integral_mono (hP.abs.const_mul _) ((hGsq.const_mul _).add (hHsq.const_mul _))
      fun z => ?_
    have hcs := PDE.sq_vecDot_le_vecNormSq_mul_vecNormSq (G z) (H z)
    have ha := PDE.vecNormSq_nonneg (G z)
    have hb := PDE.vecNormSq_nonneg (H z)
    have habs : |PDE.vecDot (G z) (H z)| ≤
        Real.sqrt (PDE.vecNormSq (G z)) * Real.sqrt (PDE.vecNormSq (H z)) := by
      rw [← Real.sqrt_mul ha, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hcs
    have hsa := Real.sq_sqrt ha
    have hsb := Real.sq_sqrt hb
    have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
    have key : 2 * (Real.sqrt (PDE.vecNormSq (G z)) * Real.sqrt (PDE.vecNormSq (H z))) ≤
        (ρ ^ 2)⁻¹ * PDE.vecNormSq (G z) + ρ ^ 2 * PDE.vecNormSq (H z) := by
      have h0 : 0 ≤ (ρ ^ 2)⁻¹ * (Real.sqrt (PDE.vecNormSq (G z)) -
          ρ ^ 2 * Real.sqrt (PDE.vecNormSq (H z))) ^ 2 := by positivity
      have e : (ρ ^ 2)⁻¹ * (Real.sqrt (PDE.vecNormSq (G z)) -
          ρ ^ 2 * Real.sqrt (PDE.vecNormSq (H z))) ^ 2 =
          (ρ ^ 2)⁻¹ * Real.sqrt (PDE.vecNormSq (G z)) ^ 2 +
            ρ ^ 2 * Real.sqrt (PDE.vecNormSq (H z)) ^ 2 -
            2 * (Real.sqrt (PDE.vecNormSq (G z)) * Real.sqrt (PDE.vecNormSq (H z))) := by
        field_simp
        ring
      rw [e, hsa, hsb] at h0
      linarith
    simp only
    linarith
  -- good times
  have hslice : ∀ᵐ t ∂(volume.restrict J),
      Integrable (fun x => PDE.vecNormSq (G (x, t))) (volume.restrict B) ∧
        ∫ x in B, PDE.vecNormSq (G (x, t)) = ∫ x in B, PDE.vecNormSq (u.grad (x, t)) ∧
        t ∈ J ∧ t ≠ t₀ := by
    have h1 : ∀ᵐ t ∂(volume.restrict J),
        Integrable (fun x => PDE.vecNormSq (G (x, t))) (volume.restrict B) := by
      have h := hGsq
      rw [← restrict_prod_eq_slice] at h
      exact h.prod_left_ae
    have h2 := ae_ae_of_ae_restrict_prod hGQ
    have h3 : ∀ᵐ t ∂(volume.restrict J), t ≠ t₀ := by
      refine ae_restrict_of_ae ?_
      rw [ae_iff]
      simp
    filter_upwards [h1, h2, h3, ae_restrict_mem measurableSet_Ioc] with t ht1 ht2 ht3 ht4
    exact ⟨ht1, integral_congr_ae (ht2.mono fun x hx => by simp only [hx]), ht4, ht3⟩
  have hderB := ae_restrict_of_ae_restrict_of_subset hB hder
  set f : ℝ → ℝ := fun t => ∫ x in B, PDE.vecNormSq (G (x, t)) with hfdef
  -- the increments of `f`
  have hinc : ∀ s t, s ∈ J → t ∈ J → s < t → t ≠ t₀ →
      Integrable (fun x => PDE.vecNormSq (G (x, s))) (volume.restrict B) →
      Integrable (fun x => PDE.vecNormSq (G (x, t))) (volume.restrict B) →
      f t - f s = 2 * ∫ z in B ×ˢ Ioc s t, PDE.vecDot (G z) (H z) := by
    intro s t hs ht hst htt hIs hIt
    have ht0 : t < 0 := lt_of_lt_of_le (lt_of_le_of_ne ht.2 htt) ht₀
    have hsub : B ×ˢ Ioc s t ⊆ B ×ˢ J := prod_mono subset_rfl (Ioc_subset_Ioc hs.1.le ht.2)
    have hPst : Integrable (fun z => 2 * PDE.vecDot (G z) (H z))
        ((volume.restrict B).prod (volume.restrict (Ioc s t))) := by
      rw [restrict_prod_eq_slice]
      exact (hP.mono_measure (Measure.restrict_mono hsub le_rfl)).const_mul 2
    have hFub := integral_prod (fun z => 2 * PDE.vecDot (G z) (H z)) hPst
    rw [restrict_prod_eq_slice] at hFub
    rw [← integral_const_mul, hFub]
    calc f t - f s = ∫ x in B, (PDE.vecNormSq (G (x, t)) - PDE.vecNormSq (G (x, s))) :=
          (integral_sub hIt hIs).symm
      _ = ∫ x in B, ∫ σ in Ioc s t, 2 * PDE.vecDot (G (x, σ)) (H (x, σ)) := by
          refine integral_congr_ae ?_
          filter_upwards [hderB] with x hx
          refine vecNormSq_sub_eq_integral hst.le fun τ hτ i => hx τ ⟨?_, ?_⟩ i
          · linarith [hs.1, hτ.1]
          · exact lt_of_le_of_lt hτ.2 ht0
  have hPabs : ∀ s t, s ∈ J → t ∈ J →
      |∫ z in B ×ˢ Ioc s t, PDE.vecDot (G z) (H z)| ≤ ∫ z in B ×ˢ J, |PDE.vecDot (G z) (H z)| := by
    intro s t hs ht
    have hsub : B ×ˢ Ioc s t ⊆ B ×ˢ J := prod_mono subset_rfl (Ioc_subset_Ioc hs.1.le ht.2)
    exact abs_integral_le_integral_abs.trans (setIntegral_mono_set hP.abs
      (Eventually.of_forall fun z => abs_nonneg _) (Eventually.of_forall hsub))
  have hstep : ∀ s t, s ∈ J → t ∈ J → s ≠ t₀ → t ≠ t₀ →
      Integrable (fun x => PDE.vecNormSq (G (x, s))) (volume.restrict B) →
      Integrable (fun x => PDE.vecNormSq (G (x, t))) (volume.restrict B) →
      f t ≤ f s + 2 * ∫ z in B ×ˢ J, |PDE.vecDot (G z) (H z)| := by
    intro s t hs ht hss htt hIs hIt
    have h0 : 0 ≤ ∫ z in B ×ˢ J, |PDE.vecDot (G z) (H z)| :=
      integral_nonneg fun z => abs_nonneg _
    rcases lt_trichotomy s t with h | rfl | h
    · have e := hinc s t hs ht h htt hIs hIt
      have hb := hPabs s t hs ht
      have := le_abs_self (∫ z in B ×ˢ Ioc s t, PDE.vecDot (G z) (H z))
      linarith
    · linarith
    · have e := hinc t s ht hs h hss hIt hIs
      have hb := hPabs t s ht hs
      have := neg_abs_le (∫ z in B ×ˢ Ioc t s, PDE.vecDot (G z) (H z))
      linarith
  -- integrate in `s`
  have hfJ : Integrable f (volume.restrict J) := by
    have h := hGsq
    rw [← restrict_prod_eq_slice] at h
    exact h.integral_prod_right
  have hfQ : ∫ s in J, f s = ∫ z in B ×ˢ J, PDE.vecNormSq (G z) := by
    have h := hGsq
    rw [← restrict_prod_eq_slice] at h
    have := integral_prod_symm (fun z => PDE.vecNormSq (G z)) h
    rw [restrict_prod_eq_slice] at this
    exact this.symm
  have hvolJ : volume.real J = ρ ^ 2 := by
    rw [hJdef, measureReal_def, Real.volume_Ioc, sub_sub_cancel,
      ENNReal.toReal_ofReal (sq_nonneg ρ)]
  have hρ2 : 0 < ρ ^ 2 := pow_pos hρ 2
  filter_upwards [hslice] with t ⟨htI, htu, htJ, htt⟩
  set A := 2 * ∫ z in B ×ˢ J, |PDE.vecDot (G z) (H z)| with hA
  have hae : ∀ᵐ s ∂(volume.restrict J), f t ≤ f s + A := by
    filter_upwards [hslice] with s ⟨hsI, _, hsJ, hss⟩
    exact hstep s t hsJ htJ hss htt hsI htI
  have hint := integral_mono_ae (integrable_const (f t)) (hfJ.add (integrable_const A)) hae
  simp only [Pi.add_apply] at hint
  rw [setIntegral_const, integral_add hfJ (integrable_const A), setIntegral_const, hfQ,
    smul_eq_mul, smul_eq_mul, hvolJ] at hint
  rw [← htu]
  show f t ≤ _
  have hf : f t ≤ (ρ ^ 2)⁻¹ * (∫ z in B ×ˢ J, PDE.vecNormSq (G z)) + A := by
    have : ρ ^ 2 * f t ≤ ρ ^ 2 * ((ρ ^ 2)⁻¹ * (∫ z in B ×ˢ J, PDE.vecNormSq (G z)) + A) := by
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hρ2.ne', one_mul]
      linarith
    exact le_of_mul_le_mul_left this hρ2
  rw [hGu] at hf hY
  rw [hHv] at hY
  linarith



/-! ## Testing the equation with `η ∂ₜu` -/

/-- The time profiles `θₙ(t) = ψ((n + 1)(t - p)) ψ((n + 1)(t₀ - t) + 1)`, with `ψ` the smooth
transition from `0` to `1` on `[0, 1]`: `θₙ = 0` on `(-∞, p]`, and `θₙ → 1_{(p, t₀]}`. -/
def timeProfile (p t₀ : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * (t - p)) *
    Real.smoothTransition (((n : ℝ) + 1) * (t₀ - t) + 1)

theorem timeProfile_contDiff (p t₀ : ℝ) (n : ℕ) : ContDiff ℝ 1 (timeProfile p t₀ n) := by
  unfold timeProfile
  exact ((Real.smoothTransition.contDiff (n := 1)).comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    ((Real.smoothTransition.contDiff (n := 1)).comp
      ((contDiff_const.mul (contDiff_const.sub contDiff_id)).add contDiff_const))

theorem timeProfile_eq_zero {p t₀ : ℝ} (n : ℕ) {t : ℝ} (ht : t ≤ p) : timeProfile p t₀ n t = 0 := by
  unfold timeProfile
  rw [Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)), zero_mul]

theorem abs_timeProfile_le (p t₀ : ℝ) (n : ℕ) (t : ℝ) : |timeProfile p t₀ n t| ≤ 1 := by
  unfold timeProfile
  rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  calc Real.smoothTransition _ * Real.smoothTransition _ ≤ 1 * 1 :=
        mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem tendsto_timeProfile_sq (p t₀ t : ℝ) :
    Tendsto (fun n : ℕ => timeProfile p t₀ n t ^ 2) atTop
      (𝓝 ((Ioc p t₀).indicator (fun _ => (1 : ℝ)) t)) := by
  by_cases hp : t ≤ p
  · rw [indicator_of_notMem (fun h => (not_lt.2 hp) h.1)]
    simp only [timeProfile_eq_zero _ hp, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    exact tendsto_const_nhds
  push Not at hp
  by_cases ht : t ≤ t₀
  · rw [indicator_of_mem (show t ∈ Ioc p t₀ from ⟨hp, ht⟩)]
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (t - p))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : 1 ≤ ((n : ℝ) + 1) * (t - p) := by
      have htp : 0 < t - p := by linarith
      rw [div_lt_iff₀ htp] at hN
      nlinarith
    have h2 : 1 ≤ ((n : ℝ) + 1) * (t₀ - t) + 1 := by
      have : 0 ≤ ((n : ℝ) + 1) * (t₀ - t) := mul_nonneg (by positivity) (by linarith)
      linarith
    unfold timeProfile
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]
    norm_num
  · push Not at ht
    rw [indicator_of_notMem (fun h => (not_lt.2 h.2) ht)]
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (t - t₀))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h2 : ((n : ℝ) + 1) * (t₀ - t) + 1 ≤ 0 := by
      have htp : 0 < t - t₀ := by linarith
      rw [div_lt_iff₀ htp] at hN
      nlinarith
    unfold timeProfile
    rw [Real.smoothTransition.zero_of_nonpos h2]
    norm_num

/-- The space-time cutoff `φₙ(x, t) = θₙ(t) ζ(x)`. -/
def testCutoff (ζ : Vec d → ℝ) (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    (hζU : tsupport ζ ⊆ PDE.euclideanBall (0 : Vec d) 1) {p : ℝ} (hp : -1 < p) (t₀ : ℝ) (n : ℕ) :
    PDE.ParCutoff (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) where
  toFun := fun w => timeProfile p t₀ n w.2 * ζ w.1
  contDiff := PDE.Parabolic.WeakSlice.contDiff_prod (timeProfile_contDiff p t₀ n) hζ
  compact_support := by
    refine ⟨tsupport ζ ×ˢ Icc p 0, hζc.isCompact.prod isCompact_Icc,
      prod_mono hζU (Icc_subset_Ioc hp le_rfl), ?_⟩
    rintro ⟨x, t⟩ ⟨_, htI⟩ hn
    by_cases hx : x ∈ tsupport ζ
    · have ht : t < p := by
        by_contra h
        exact hn ⟨hx, not_lt.mp h, htI.2⟩
      simp only
      rw [timeProfile_eq_zero n ht.le, zero_mul]
    · simp only
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- The integrand of the equation tested with `ζ² ∂ₜu` (`v = ∂ₜu`). -/
def dtTestIntegrand {Λ : ℝ} (a : CoefficientField d Λ) (ζ : Vec d → ℝ)
    (u v : PDE.ParH1Function (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0))
    (z : Vec d × ℝ) : ℝ :=
  ζ z.1 ^ 2 * v.toFun z ^ 2 + ∑ i, PDE.matVecMul (a z.1) (u.grad z) i *
    (ζ z.1 ^ 2 * v.grad z i + 2 * ζ z.1 * v.toFun z * PDE.spaceGradC1 ζ z.1 i)

theorem memLp_two_bdd_mul {μ : Measure (Vec d × ℝ)} {f g : Vec d × ℝ → ℝ} (hg : MemLp g 2 μ)
    (hf : Continuous f) {M : ℝ} (hM : ∀ z, |f z| ≤ M) : MemLp (fun z => f z * g z) 2 μ :=
  (hg.const_mul M).of_le (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hM z).trans (le_abs_self M)) (abs_nonneg _))

theorem dtTestIntegrand_integrable {Λ : ℝ} (a : CoefficientField d Λ) {ζ : Vec d → ℝ}
    (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    (u v : PDE.ParH1Function (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0)) :
    Integrable (dtTestIntegrand a ζ u v)
      (volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) := by
  have ha := isParabolicCoeff_coefficientField a (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0)
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖ζ x‖ ≤ M := hζ.continuous.bounded_above_of_compact_support hζc
  obtain ⟨W, -, hW⟩ := PDE.Parabolic.WeakSlice.spaceGradC1_bound hζ hζc
  have hζ1 : Continuous fun z : Vec d × ℝ => ζ z.1 := hζ.continuous.comp continuous_fst
  have hζ2 : Continuous fun z : Vec d × ℝ => ζ z.1 ^ 2 := hζ1.pow 2
  have hM2 : ∀ z : Vec d × ℝ, |ζ z.1 ^ 2| ≤ M ^ 2 := fun z => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hM z.1) 2
  have hdz : ∀ i, Continuous fun z : Vec d × ℝ => 2 * ζ z.1 * PDE.spaceGradC1 ζ z.1 i := fun i =>
    (continuous_const.mul hζ1).mul
      ((PDE.Parabolic.WeakSlice.spaceGradC1_continuous hζ i).comp continuous_fst)
  have hdzM : ∀ i (z : Vec d × ℝ), |2 * ζ z.1 * PDE.spaceGradC1 ζ z.1 i| ≤ 2 * M * W := by
    intro i z
    rw [abs_mul, abs_mul, abs_two]
    have h1 : |ζ z.1| ≤ M := by simpa [Real.norm_eq_abs] using hM z.1
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) (hW i z.1) (abs_nonneg _)
      (by have := (abs_nonneg (ζ z.1)).trans h1; positivity)
  unfold dtTestIntegrand
  refine Integrable.add ?_ (integrable_finsetSum _ fun i _ => ?_)
  · have h := (memLp_two_bdd_mul v.memL2 hζ2 hM2).integrable_mul v.memL2
    refine h.congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.mul_apply]
    ring
  · have hF := PDE.Parabolic.Energy.flux_memLp ha u i
    have hG : MemLp (fun z => ζ z.1 ^ 2 * v.grad z i + 2 * ζ z.1 * v.toFun z *
        PDE.spaceGradC1 ζ z.1 i) 2
        (volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) := by
      refine (memLp_two_bdd_mul (v.gradMemL2 i) hζ2 hM2).add ?_
      exact (memLp_two_bdd_mul v.memL2 (hdz i) (hdzM i)).ae_eq
        (Eventually.of_forall fun z => by simp only; ring)
    exact hF.integrable_mul hG

/-- The equation for `u` tested with `ζ(x)² 1_{(p, t₀]}(t) ∂ₜu`: the limit of the identity of
`step2_key` for the cutoffs `θₙ(t) ζ(x)`, by dominated convergence. -/
theorem integral_dtTestIntegrand_eq_zero {Λ : ℝ} (a : CoefficientField d Λ)
    (u v : PDE.ParH1Function (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0))
    (hu : PDE.IsParabolicWeakSolution (fun z : Vec d × ℝ => a z.1)
      (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) u)
    (hv : IsWeakTimeDerivative (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) u v)
    {ζ : Vec d → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ)
    (hζU : tsupport ζ ⊆ PDE.euclideanBall (0 : Vec d) 1) {p t₀ : ℝ} (hp : -1 < p)
    (ht₀ : t₀ ≤ 0) :
    ∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc p t₀, dtTestIntegrand a ζ u v z = 0 := by
  have ha := isParabolicCoeff_coefficientField a (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0)
  set μ := volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) with hμ
  have hn : ∀ n : ℕ, ∫ z, timeProfile p t₀ n z.2 ^ 2 * dtTestIntegrand a ζ u v z ∂μ = 0 := by
    intro n
    have h := PDE.Parabolic.Slice.step2_key (a₀ := fun x => a x) ha u v hu hv
      (testCutoff ζ hζ hζc hζU hp t₀ n)
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [testCutoff]
    rw [PDE.Parabolic.WeakSlice.parSpaceGrad_prod (timeProfile_contDiff p t₀ n) hζ z]
    simp only [dtTestIntegrand, Pi.smul_apply, smul_eq_mul]
    rw [mul_add, Finset.mul_sum]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ => by ring)
  have hint := dtTestIntegrand_integrable a hζ hζc u v
  have hlim : Tendsto (fun n : ℕ => ∫ z, timeProfile p t₀ n z.2 ^ 2 * dtTestIntegrand a ζ u v z ∂μ)
      atTop (𝓝 (∫ z, (Ioc p t₀).indicator (fun _ => (1 : ℝ)) z.2 *
        dtTestIntegrand a ζ u v z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => |dtTestIntegrand a ζ u v z|)
      (fun n => ?_) hint.abs (fun n => Eventually.of_forall fun z => ?_)
      (Eventually.of_forall fun z => ?_)
    · exact (((timeProfile_contDiff p t₀ n).continuous.comp continuous_snd).pow
        2).aestronglyMeasurable.mul hint.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (pow_le_one₀ (abs_nonneg _) (abs_timeProfile_le p t₀ n z.2))
    · exact (tendsto_timeProfile_sq p t₀ z.2).mul tendsto_const_nhds
  have heq : ∀ z : Vec d × ℝ, (Ioc p t₀).indicator (fun _ => (1 : ℝ)) z.2 *
      dtTestIntegrand a ζ u v z =
      ((univ : Set (Vec d)) ×ˢ Ioc p t₀).indicator (dtTestIntegrand a ζ u v) z := by
    intro z
    by_cases h : z.2 ∈ Ioc p t₀
    · rw [indicator_of_mem h, indicator_of_mem (show z ∈ (univ : Set (Vec d)) ×ˢ Ioc p t₀ from
        ⟨mem_univ _, h⟩), one_mul]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun hz => h hz.2), zero_mul]
  have hset : ((univ : Set (Vec d)) ×ˢ Ioc p t₀) ∩
      (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) =
      PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc p t₀ := by
    ext ⟨x, t⟩
    simp only [mem_inter_iff, mem_prod, mem_univ, true_and, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hx, -⟩
      exact ⟨hx, h1, h2⟩
    · rintro ⟨hx, h1, h2⟩
      exact ⟨⟨h1, h2⟩, hx, by linarith, by linarith⟩
  have h0 := tendsto_nhds_unique hlim (by simp only [hn]; exact tendsto_const_nhds)
  simp_rw [heq] at h0
  rw [integral_indicator (MeasurableSet.univ.prod measurableSet_Ioc), hμ,
    Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_Ioc), hset] at h0
  exact h0

/-- Cauchy–Schwarz for nonnegative `L²` functions. -/
theorem integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[μ] g) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hf0 hg0
    (by rwa [ENNReal.ofReal_ofNat]) (by rwa [ENNReal.ofReal_ofNat])
  simp only [Real.rpow_two] at h
  rwa [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h

theorem memLp_sqrt_vecNormSq {μ : Measure (Vec d × ℝ)} {F : Vec d × ℝ → Vec d}
    (hF : ∀ i, MemLp (fun z => F z i) 2 μ) :
    MemLp (fun z => Real.sqrt (PDE.vecNormSq (F z))) 2 μ := by
  have hint : Integrable (fun z => PDE.vecNormSq (F z)) μ := by
    unfold PDE.vecNormSq PDE.vecDot
    exact integrable_finsetSum _ fun i _ => (hF i).integrable_mul (hF i)
  rw [memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hint.aestronglyMeasurable)]
  exact hint.congr (Eventually.of_forall fun z => (Real.sq_sqrt (PDE.vecNormSq_nonneg _)).symm)

theorem integrable_cutoff_sq_mul_sq {ζ : Vec d → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (hζc : HasCompactSupport ζ)
    (v : PDE.ParH1Function (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0)) :
    Integrable (fun z => ζ z.1 ^ 2 * v.toFun z ^ 2)
      (volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖ζ x‖ ≤ M := hζ.continuous.bounded_above_of_compact_support hζc
  have hζ2 : Continuous fun z : Vec d × ℝ => ζ z.1 ^ 2 := (hζ.continuous.comp continuous_fst).pow 2
  have hM2 : ∀ z : Vec d × ℝ, |ζ z.1 ^ 2| ≤ M ^ 2 := fun z => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hM z.1) 2
  exact ((memLp_two_bdd_mul v.memL2 hζ2 hM2).integrable_mul v.memL2).congr
    (Eventually.of_forall fun z => by simp only [Pi.mul_apply]; ring)

theorem vecNormSq_matVecMul_coefficientField_le {Λ : ℝ} (a : CoefficientField d Λ) (x ξ : Vec d) :
    PDE.vecNormSq (PDE.matVecMul (a x) ξ) ≤ max Λ 1 ^ 2 * PDE.vecNormSq ξ := by
  have hA := coefficientField_isEllipticMatrix a (le_max_right Λ 1) (le_max_left Λ 1) x
  calc PDE.vecNormSq (PDE.matVecMul (a x) ξ) ≤ max Λ 1 * PDE.vecDot ξ (PDE.matVecMul (a x) ξ) :=
        PDE.vecNormSq_matVecMul_le_mul_vecDot_of_isEllipticMatrix hA ξ
    _ ≤ max Λ 1 * (max Λ 1 * PDE.vecNormSq ξ) :=
        mul_le_mul_of_nonneg_left (vecDot_matVecMul_coefficientField_le a x ξ)
          (le_trans zero_le_one (le_max_right _ _))
    _ = max Λ 1 ^ 2 * PDE.vecNormSq ξ := by ring

/-- **The test with `η ∂ₜu`, then Cauchy–Schwarz.** For a cutoff `η = ζ²`, `ζ = 1` on `B_s(x₀)`,
supported in `B_{2s}(x₀)`, `|∇ζ| ≤ 32/s`: `∫_{Q_s} |∂ₜu|² ≤ ∫ η |∂ₜu|² = -∫ ∇(η ∂ₜu) · a∇u
≤ ‖a∇u‖_{L²(Q_{2s})} ‖∇(η ∂ₜu)‖_{L²(Q_{2s})}`, with `|∇(η ∂ₜu)|² ≤ 2|∇∂ₜu|² + 8 (32/s)² |∂ₜu|²`. -/
theorem dt_test_bound {Λ : ℝ} (a : CoefficientField d Λ)
    (u v : PDE.ParH1Function (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0))
    (hu : PDE.IsParabolicWeakSolution (fun z : Vec d × ℝ => a z.1)
      (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) u)
    (hv : IsWeakTimeDerivative (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) u v)
    (x₀ : Vec d) {t₀ s : ℝ} (hs : 0 < s)
    (hB : PDE.euclideanBall x₀ (2 * s) ⊆ PDE.euclideanBall (0 : Vec d) 1) (ht₀ : t₀ ≤ 0)
    (hp : -1 < t₀ - (2 * s) ^ 2) :
    ∫ z in sliceCyl x₀ t₀ s, v.toFun z ^ 2 ≤
      Real.sqrt (max Λ 1 ^ 2 * ∫ z in sliceCyl x₀ t₀ (2 * s), PDE.vecNormSq (u.grad z)) *
        Real.sqrt (2 * (∫ z in sliceCyl x₀ t₀ (2 * s), PDE.vecNormSq (v.grad z)) +
          8 * (32 / s) ^ 2 * ∫ z in sliceCyl x₀ t₀ (2 * s), v.toFun z ^ 2) := by
  have ha := isParabolicCoeff_coefficientField a (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0)
  set c := PDE.quantitativeBallCutoff x₀ (r := s) (R := 2 * s) hs.le (by linarith) with hc
  set ζ := c.toFun with hζdef
  have hζ : ContDiff ℝ 1 ζ := c.smooth.of_le (by exact_mod_cast le_top)
  have hζc : HasCompactSupport ζ := c.hasCompactSupport
  have hζB : tsupport ζ ⊆ PDE.euclideanBall x₀ (2 * s) := c.tsupport_subset
  have hζU := hζB.trans hB
  have hK : ∀ x, PDE.vecNormSq (PDE.spaceGradC1 ζ x) ≤ (32 / s) ^ 2 := by
    intro x
    have h1 := c.gradient_bound x
    have e : (32 : ℝ) / (2 * s - s) = 32 / s := by ring_nf
    replace h1 := h1.trans (le_of_eq e)
    have h2 : 0 ≤ PDE.vecNormSq (PDE.spaceGradC1 ζ x) := PDE.vecNormSq_nonneg _
    calc PDE.vecNormSq (PDE.spaceGradC1 ζ x) =
          Real.sqrt (PDE.vecNormSq (PDE.spaceGradC1 ζ x)) ^ 2 := (Real.sq_sqrt h2).symm
      _ ≤ (32 / s) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hζ01 : ∀ x, ζ x ^ 2 ≤ 1 := fun x => by
    have := c.le_one x
    have := c.nonneg x
    nlinarith
  set p := t₀ - (2 * s) ^ 2 with hpdef
  set S := PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc p t₀ with hS
  have hSsub : S ⊆ PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0 :=
    prod_mono subset_rfl (Ioc_subset_Ioc hp.le ht₀)
  have hmS : MeasurableSet S :=
    (PDE.isOpen_euclideanBall _ _).measurableSet.prod measurableSet_Ioc
  have hC2 : sliceCyl x₀ t₀ (2 * s) ⊆ S := prod_mono hB subset_rfl
  have hmC2 : MeasurableSet (sliceCyl x₀ t₀ (2 * s)) :=
    (PDE.isOpen_euclideanBall _ _).measurableSet.prod measurableSet_Ioc
  have hμC2 : volume.restrict (sliceCyl x₀ t₀ (2 * s)) ≤
      volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) :=
    Measure.restrict_mono (hC2.trans hSsub) le_rfl
  have h0 := integral_dtTestIntegrand_eq_zero a u v hu hv hζ hζc hζU hp ht₀
  have hD := IntegrableOn.mono_set (dtTestIntegrand_integrable a hζ hζc u v) hSsub
  have hP1 := IntegrableOn.mono_set (integrable_cutoff_sq_mul_sq hζ hζc v) hSsub
  set Mf : Vec d × ℝ → Vec d := fun z => PDE.matVecMul (a z.1) (u.grad z) with hMf
  set Wf : Vec d × ℝ → Vec d := fun z i => ζ z.1 ^ 2 * v.grad z i +
    2 * ζ z.1 * v.toFun z * PDE.spaceGradC1 ζ z.1 i with hWf
  have hDsplit : ∀ z, dtTestIntegrand a ζ u v z =
      ζ z.1 ^ 2 * v.toFun z ^ 2 + PDE.vecDot (Mf z) (Wf z) := fun z => rfl
  have hP2 : IntegrableOn (fun z => PDE.vecDot (Mf z) (Wf z)) S :=
    (hD.sub hP1).congr (Eventually.of_forall fun z => by
      simp only [Pi.sub_apply, hDsplit]; ring)
  have hid : ∫ z in S, ζ z.1 ^ 2 * v.toFun z ^ 2 = -∫ z in S, PDE.vecDot (Mf z) (Wf z) := by
    have : ∫ z in S, dtTestIntegrand a ζ u v z = (∫ z in S, ζ z.1 ^ 2 * v.toFun z ^ 2) +
        ∫ z in S, PDE.vecDot (Mf z) (Wf z) := by
      simp_rw [hDsplit]
      exact integral_add hP1 hP2
    linarith
  -- the components are in `L²`
  have hMi : ∀ i, MemLp (fun z => Mf z i) 2
      (volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) :=
    fun i => PDE.Parabolic.Energy.flux_memLp ha u i
  obtain ⟨Wb, -, hWb⟩ := PDE.Parabolic.WeakSlice.spaceGradC1_bound hζ hζc
  have hWi : ∀ i, MemLp (fun z => Wf z i) 2
      (volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) := by
    intro i
    have hζ1 : Continuous fun z : Vec d × ℝ => ζ z.1 := hζ.continuous.comp continuous_fst
    refine (memLp_two_bdd_mul (v.gradMemL2 i) (hζ1.pow 2) (M := 1) fun z => ?_).add ?_
    · rw [abs_of_nonneg (sq_nonneg _)]; exact hζ01 z.1
    · refine (memLp_two_bdd_mul v.memL2
        (((continuous_const : Continuous fun _ : Vec d × ℝ => (2 : ℝ)).mul hζ1).mul
        ((PDE.Parabolic.WeakSlice.spaceGradC1_continuous hζ i).comp continuous_fst))
        (M := 2 * 1 * Wb) fun z => ?_).ae_eq (Eventually.of_forall fun z => by
          simp only [Pi.mul_apply, Function.comp_apply]; ring)
      simp only [Pi.mul_apply, Function.comp_apply]
      rw [abs_mul, abs_mul, abs_two]
      have h1 : |ζ z.1| ≤ 1 := by
        rw [abs_of_nonneg (c.nonneg _)]; exact c.le_one _
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 zero_le_two) (hWb i z.1) (abs_nonneg _)
        (by positivity)
  have hMs := memLp_sqrt_vecNormSq (fun i => (hMi i).mono_measure hμC2)
  have hWs := memLp_sqrt_vecNormSq (fun i => (hWi i).mono_measure hμC2)
  -- `∇(η ∂ₜu)` vanishes outside `B_{2s}(x₀)`
  have hW0 : ∀ z ∈ S \ sliceCyl x₀ t₀ (2 * s),
      Real.sqrt (PDE.vecNormSq (Mf z)) * Real.sqrt (PDE.vecNormSq (Wf z)) = 0 := by
    rintro ⟨x, t⟩ ⟨⟨-, ht⟩, hn⟩
    have hx : x ∉ tsupport ζ := fun h => hn ⟨hζB h, ht⟩
    have hz1 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hz2 := PDE.Parabolic.WeakSlice.spaceGradC1_eq_zero_of_notMem hx
    have : Wf (x, t) = 0 := by
      funext i
      simp only [hWf, hz1, hz2, Pi.zero_apply]
      ring
    rw [this]
    simp [PDE.vecNormSq, PDE.vecDot]
  have hlow : ∫ z in sliceCyl x₀ t₀ s, v.toFun z ^ 2 ≤ ∫ z in S, ζ z.1 ^ 2 * v.toFun z ^ 2 := by
    have hC1S : sliceCyl x₀ t₀ s ⊆ S := by
      refine prod_mono ((PDE.euclideanBall_mono hs.le (by linarith)).trans hB)
        (Ioc_subset_Ioc_left ?_)
      nlinarith
    have hmC1 : MeasurableSet (sliceCyl x₀ t₀ s) :=
      (PDE.isOpen_euclideanBall _ _).measurableSet.prod measurableSet_Ioc
    calc ∫ z in sliceCyl x₀ t₀ s, v.toFun z ^ 2
        = ∫ z in sliceCyl x₀ t₀ s, ζ z.1 ^ 2 * v.toFun z ^ 2 := by
          refine setIntegral_congr_fun hmC1 fun z hz => ?_
          have h1 : ζ z.1 = 1 := c.eq_one_on_inner z.1 hz.1
          simp only [h1]
          ring
      _ ≤ ∫ z in S, ζ z.1 ^ 2 * v.toFun z ^ 2 :=
          setIntegral_mono_set hP1 (Eventually.of_forall fun z => by positivity)
            (Eventually.of_forall hC1S)
  have hup : -∫ z in S, PDE.vecDot (Mf z) (Wf z) ≤
      ∫ z in sliceCyl x₀ t₀ (2 * s),
        Real.sqrt (PDE.vecNormSq (Mf z)) * Real.sqrt (PDE.vecNormSq (Wf z)) := by
    have hprod : IntegrableOn (fun z => Real.sqrt (PDE.vecNormSq (Mf z)) *
        Real.sqrt (PDE.vecNormSq (Wf z))) S := by
      have h1 := memLp_sqrt_vecNormSq (fun i => (hMi i).mono_measure
        (Measure.restrict_mono hSsub le_rfl))
      have h2 := memLp_sqrt_vecNormSq (fun i => (hWi i).mono_measure
        (Measure.restrict_mono hSsub le_rfl))
      exact h1.integrable_mul h2
    calc -∫ z in S, PDE.vecDot (Mf z) (Wf z) ≤ |∫ z in S, PDE.vecDot (Mf z) (Wf z)| :=
          neg_le_abs _
      _ ≤ ∫ z in S, |PDE.vecDot (Mf z) (Wf z)| := abs_integral_le_integral_abs
      _ ≤ ∫ z in S, Real.sqrt (PDE.vecNormSq (Mf z)) * Real.sqrt (PDE.vecNormSq (Wf z)) := by
          refine integral_mono hP2.abs hprod fun z => ?_
          rw [← Real.sqrt_mul (PDE.vecNormSq_nonneg _), ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (PDE.sq_vecDot_le_vecNormSq_mul_vecNormSq _ _)
      _ = ∫ z in sliceCyl x₀ t₀ (2 * s),
            Real.sqrt (PDE.vecNormSq (Mf z)) * Real.sqrt (PDE.vecNormSq (Wf z)) :=
          setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmS hC2 hW0
  have hcs := integral_mul_le_sqrt_mul_sqrt (μ := volume.restrict (sliceCyl x₀ t₀ (2 * s)))
    (Eventually.of_forall fun z => Real.sqrt_nonneg _)
    (Eventually.of_forall fun z => Real.sqrt_nonneg _) hMs hWs
  have hgu := integrable_vecNormSq_of_memLp (fun i => (u.gradMemL2 i).mono_measure hμC2)
  have hgv := integrable_vecNormSq_of_memLp (fun i => (v.gradMemL2 i).mono_measure hμC2)
  have hv2 := (v.memL2.mono_measure hμC2).integrable_sq
  have hM2 : ∫ z in sliceCyl x₀ t₀ (2 * s), Real.sqrt (PDE.vecNormSq (Mf z)) ^ 2 ≤
      max Λ 1 ^ 2 * ∫ z in sliceCyl x₀ t₀ (2 * s), PDE.vecNormSq (u.grad z) := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
      (hgu.const_mul _) (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [Real.sq_sqrt (PDE.vecNormSq_nonneg _)]
    exact vecNormSq_matVecMul_coefficientField_le a z.1 (u.grad z)
  have hWpt : ∀ z, PDE.vecNormSq (Wf z) ≤
      2 * PDE.vecNormSq (v.grad z) + 8 * (32 / s) ^ 2 * v.toFun z ^ 2 := by
    intro z
    have hζ2 := hζ01 z.1
    have hζ0 : 0 ≤ ζ z.1 ^ 2 := sq_nonneg _
    have hKz := hK z.1
    simp only [PDE.vecNormSq, PDE.vecDot, hWf] at hKz ⊢
    calc ∑ i, (ζ z.1 ^ 2 * v.grad z i + 2 * ζ z.1 * v.toFun z * PDE.spaceGradC1 ζ z.1 i) *
          (ζ z.1 ^ 2 * v.grad z i + 2 * ζ z.1 * v.toFun z * PDE.spaceGradC1 ζ z.1 i)
        ≤ ∑ i, (2 * (v.grad z i * v.grad z i) + 8 * v.toFun z ^ 2 *
            (PDE.spaceGradC1 ζ z.1 i * PDE.spaceGradC1 ζ z.1 i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          nlinarith [sq_nonneg (ζ z.1 ^ 2 * v.grad z i -
              2 * ζ z.1 * v.toFun z * PDE.spaceGradC1 ζ z.1 i),
            mul_nonneg (sq_nonneg (v.grad z i))
              (mul_nonneg (sub_nonneg.2 hζ2) (by positivity : (0 : ℝ) ≤ 1 + ζ z.1 ^ 2)),
            mul_nonneg (sq_nonneg (v.toFun z * PDE.spaceGradC1 ζ z.1 i)) (sub_nonneg.2 hζ2)]
      _ = 2 * ∑ i, v.grad z i * v.grad z i + 8 * v.toFun z ^ 2 *
            ∑ i, PDE.spaceGradC1 ζ z.1 i * PDE.spaceGradC1 ζ z.1 i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * ∑ i, v.grad z i * v.grad z i + 8 * (32 / s) ^ 2 * v.toFun z ^ 2 := by
          nlinarith [sq_nonneg (v.toFun z)]
  have hW2 : ∫ z in sliceCyl x₀ t₀ (2 * s), Real.sqrt (PDE.vecNormSq (Wf z)) ^ 2 ≤
      2 * (∫ z in sliceCyl x₀ t₀ (2 * s), PDE.vecNormSq (v.grad z)) +
        8 * (32 / s) ^ 2 * ∫ z in sliceCyl x₀ t₀ (2 * s), v.toFun z ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hgv.const_mul _)
      (hv2.const_mul _)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
      ((hgv.const_mul _).add (hv2.const_mul _)) (Eventually.of_forall fun z => ?_)
    dsimp only
    rw [Real.sq_sqrt (PDE.vecNormSq_nonneg _)]
    exact hWpt z
  calc ∫ z in sliceCyl x₀ t₀ s, v.toFun z ^ 2 ≤ ∫ z in S, ζ z.1 ^ 2 * v.toFun z ^ 2 := hlow
    _ = -∫ z in S, PDE.vecDot (Mf z) (Wf z) := hid
    _ ≤ ∫ z in sliceCyl x₀ t₀ (2 * s),
          Real.sqrt (PDE.vecNormSq (Mf z)) * Real.sqrt (PDE.vecNormSq (Wf z)) := hup
    _ ≤ Real.sqrt (∫ z in sliceCyl x₀ t₀ (2 * s), Real.sqrt (PDE.vecNormSq (Mf z)) ^ 2) *
          Real.sqrt (∫ z in sliceCyl x₀ t₀ (2 * s), Real.sqrt (PDE.vecNormSq (Wf z)) ^ 2) := hcs
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt hM2) (Real.sqrt_le_sqrt hW2) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)



/-! ## Counting lattice points -/

theorem card_filter_int_le {h lo hi : ℝ} (hh : 0 < h) (hlo : lo ≤ hi) (S : Finset ℤ) :
    ((S.filter fun k : ℤ => lo ≤ (k : ℝ) * h ∧ (k : ℝ) * h ≤ hi).card : ℝ) ≤ (hi - lo) / h + 1 := by
  set a := ⌈lo / h⌉ with hadef
  set b := ⌊hi / h⌋ with hbdef
  have hsub : S.filter (fun k : ℤ => lo ≤ (k : ℝ) * h ∧ (k : ℝ) * h ≤ hi) ⊆ Finset.Icc a b := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_Icc, hadef, hbdef, Int.ceil_le, Int.le_floor, div_le_iff₀ hh, le_div_iff₀ hh]
    exact ⟨hk.2.1, hk.2.2⟩
  have hab : a ≤ b + 1 := by
    have h1 : (a : ℝ) < lo / h + 1 := Int.ceil_lt_add_one _
    have h2 : hi / h < (b : ℝ) + 1 := Int.lt_floor_add_one _
    have h3 : lo / h ≤ hi / h := div_le_div_of_nonneg_right hlo hh.le
    have h4 : (a : ℝ) < (b : ℝ) + 2 := by linarith
    have h5 : a < b + 2 := by exact_mod_cast h4
    omega
  have hc : ((S.filter fun k : ℤ => lo ≤ (k : ℝ) * h ∧ (k : ℝ) * h ≤ hi).card : ℝ) ≤
      ((Finset.Icc a b).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hc2 : ((Finset.Icc a b).card : ℝ) = (b : ℝ) + 1 - a := by
    have := congrArg (fun n : ℤ => (n : ℝ)) (Int.card_Icc_of_le a b hab)
    push_cast at this
    exact this
  have hb : (b : ℝ) ≤ hi / h := Int.floor_le _
  have ha : lo / h ≤ (a : ℝ) := Int.le_ceil _
  rw [sub_div]
  linarith

theorem sq_apply_le_vecNormSq' (x : Vec d) (i : Fin d) : x i ^ 2 ≤ PDE.vecNormSq x := by
  unfold PDE.vecNormSq PDE.vecDot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-! ## Covering a cylinder by translated cylinders with bounded overlap -/

/-- The number `N(d) = (8d + 1)^d · 17` bounding the overlap of the covering. -/
def coverOverlap (d : ℕ) : ℝ := (8 * d + 1) ^ d * 17

theorem coverOverlap_pos (d : ℕ) : 0 < coverOverlap d := by
  unfold coverOverlap; positivity

/-- The lattice point `x₀ + h k`. -/
def latticePoint (x₀ : Vec d) (h : ℝ) (k : Fin d → ℤ) : Vec d := x₀ + h • fun i => (k i : ℝ)

theorem latticePoint_apply (x₀ : Vec d) (h : ℝ) (k : Fin d → ℤ) (i : Fin d) :
    latticePoint x₀ h k i = x₀ i + h * k i := rfl

/-- **The covering of `Q_{4σ'r}` by cylinders `Q_s(t_j, z_j)`**, `s = (σ - σ') r / 2`, centered on a
lattice: every point of `Q_{4σ'r}` lies in one of them, each `Q_{4s}(t_j, z_j)` lies in `Q_{4σr}`,
and every point lies in at most `N(d)` of the cylinders `Q_{4s}(t_j, z_j)`. -/
theorem exists_cylinder_cover (hd : 0 < d) (x₀ : Vec d) (t₀ : ℝ) {r σ' σ : ℝ} (hr : 0 < r)
    (h1 : 1 / 2 ≤ σ') (h2 : σ' < σ) (h3 : σ ≤ 1) :
    ∃ (F : Finset ((Fin d → ℤ) × ℤ)) (y : (Fin d → ℤ) × ℤ → Vec d) (τ : (Fin d → ℤ) × ℤ → ℝ),
      (∀ z ∈ sliceCyl x₀ t₀ (4 * σ' * r), ∃ p ∈ F, z ∈ sliceCyl (y p) (τ p) ((σ - σ') * r / 2)) ∧
      (∀ p ∈ F, sliceCyl (y p) (τ p) (4 * ((σ - σ') * r / 2)) ⊆ sliceCyl x₀ t₀ (4 * σ * r)) ∧
      (∀ z, ∑ p ∈ F, (sliceCyl (y p) (τ p) (4 * ((σ - σ') * r / 2))).indicator 1 z ≤
        coverOverlap d) := by
  classical
  set s := (σ - σ') * r / 2 with hsdef
  have hs : 0 < s := by rw [hsdef]; nlinarith
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdR1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set h := s / d with hhdef
  have hh : 0 < h := div_pos hs hdR
  set M : ℤ := ⌈4 * r / h⌉₊ + 1 with hMdef
  set Jn : ℤ := ⌈16 * r ^ 2 / s ^ 2⌉₊ + 1 with hJdef
  set y : (Fin d → ℤ) × ℤ → Vec d := fun p => latticePoint x₀ h p.1 with hydef
  set τ : (Fin d → ℤ) × ℤ → ℝ := fun p => t₀ - p.2 * s ^ 2 with hτdef
  set P : (Fin d → ℤ) × ℤ → Prop := fun p =>
    PDE.euclideanBall (y p) (4 * s) ⊆ PDE.euclideanBall x₀ (4 * σ * r) ∧
      t₀ - (4 * σ * r) ^ 2 ≤ τ p - (4 * s) ^ 2 ∧ 0 ≤ p.2 with hPdef
  set F := ((Fintype.piFinset fun _ : Fin d => Finset.Icc (-M) M) ×ˢ Finset.Icc (0 : ℤ) Jn).filter P
    with hFdef
  refine ⟨F, y, τ, ?_, ?_, ?_⟩
  · -- the covering
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have hx' : PDE.vecNormSq (x - x₀) < (4 * σ' * r) ^ 2 := hx
    set k : Fin d → ℤ := fun i => ⌊(x i - x₀ i) / h⌋ with hkdef
    set j : ℤ := ⌊(t₀ - t) / s ^ 2⌋ with hjdef
    have hs2 : 0 < s ^ 2 := pow_pos hs 2
    have hk1 : ∀ i, (k i : ℝ) * h ≤ x i - x₀ i := fun i => by
      have := Int.floor_le ((x i - x₀ i) / h)
      rwa [le_div_iff₀ hh] at this
    have hk2 : ∀ i, x i - x₀ i < (k i : ℝ) * h + h := fun i => by
      have := Int.lt_floor_add_one ((x i - x₀ i) / h)
      rw [div_lt_iff₀ hh] at this
      linarith
    have hj1 : (j : ℝ) * s ^ 2 ≤ t₀ - t := by
      have := Int.floor_le ((t₀ - t) / s ^ 2)
      rwa [le_div_iff₀ hs2] at this
    have hj2 : t₀ - t < (j : ℝ) * s ^ 2 + s ^ 2 := by
      have := Int.lt_floor_add_one ((t₀ - t) / s ^ 2)
      rw [div_lt_iff₀ hs2] at this
      linarith
    have hj0 : 0 ≤ j := Int.floor_nonneg.2 (div_nonneg (by linarith [ht.2]) hs2.le)
    have hcoord : ∀ i, |x i - x₀ i| < 4 * r := fun i => by
      have h1' := sq_apply_le_vecNormSq' (x - x₀) i
      have h2' : (4 * σ' * r) ^ 2 ≤ (4 * r) ^ 2 := by
        have : 4 * σ' * r ≤ 4 * r := by
          nlinarith [mul_le_mul_of_nonneg_right (show σ' ≤ 1 by linarith) hr.le]
        exact pow_le_pow_left₀ (by nlinarith) this 2
      have h3' : (x i - x₀ i) ^ 2 < (4 * r) ^ 2 := by
        simp only [Pi.sub_apply] at h1'
        linarith
      exact abs_lt_of_sq_lt_sq h3' (by linarith)
    -- the space center
    have hxy : PDE.vecNormSq (x - y (k, j)) < s ^ 2 := by
      have hterm : ∀ i, (x - y (k, j)) i * (x - y (k, j)) i < h ^ 2 := fun i => by
        have e : (x - y (k, j)) i = x i - x₀ i - k i * h := by
          simp only [hydef, Pi.sub_apply, latticePoint_apply]; ring
        rw [e]
        have a1 := hk1 i
        have a2 := hk2 i
        nlinarith
      have hne : (Finset.univ : Finset (Fin d)).Nonempty := Finset.univ_nonempty_iff.2 ⟨⟨0, hd⟩⟩
      calc PDE.vecNormSq (x - y (k, j)) = ∑ i, (x - y (k, j)) i * (x - y (k, j)) i := rfl
        _ < ∑ _i : Fin d, h ^ 2 := Finset.sum_lt_sum_of_nonempty hne fun i _ => hterm i
        _ = d * h ^ 2 := by simp
        _ ≤ s ^ 2 := by
          have e : (d : ℝ) * h ^ 2 = s ^ 2 / d := by
            rw [hhdef, div_pow, mul_div_assoc', sq (d : ℝ), mul_div_mul_left _ _ hdR.ne']
          rw [e]
          exact div_le_self (sq_nonneg s) hdR1
    refine ⟨(k, j), ?_, ⟨hxy, ?_, ?_⟩⟩
    · rw [hFdef, Finset.mem_filter]
      refine ⟨Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => ?_, ?_⟩, ?_, ?_, hj0⟩
      · rw [Finset.mem_Icc]
        have hc := abs_lt.1 (hcoord i)
        have hM : 4 * r / h + 1 ≤ (M : ℝ) := by
          rw [hMdef]; push_cast
          linarith [Nat.le_ceil (4 * r / h)]
        constructor
        · have : -(M : ℝ) < k i := by
            have := hk2 i
            have e1 : (x i - x₀ i) / h < (k i : ℝ) + 1 := by rw [div_lt_iff₀ hh]; linarith
            have e2 : -(4 * r) / h < (x i - x₀ i) / h := div_lt_div_of_pos_right hc.1 hh
            have e3 : -(4 * r) / h = -(4 * r / h) := by ring
            linarith
          exact_mod_cast this.le
        · have : (k i : ℝ) ≤ M := by
            have e1 : (k i : ℝ) ≤ (x i - x₀ i) / h := by rw [le_div_iff₀ hh]; exact hk1 i
            have e2 : (x i - x₀ i) / h < 4 * r / h := div_lt_div_of_pos_right hc.2 hh
            linarith
          exact_mod_cast this
      · rw [Finset.mem_Icc]
        refine ⟨hj0, ?_⟩
        have hJ : 16 * r ^ 2 / s ^ 2 + 1 ≤ (Jn : ℝ) := by
          rw [hJdef]; push_cast
          linarith [Nat.le_ceil (16 * r ^ 2 / s ^ 2)]
        have : (j : ℝ) ≤ Jn := by
          have e1 : (j : ℝ) ≤ (t₀ - t) / s ^ 2 := by rw [le_div_iff₀ hs2]; exact hj1
          have e2 : (t₀ - t) / s ^ 2 ≤ 16 * r ^ 2 / s ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ hs2.le
            have := ht.1
            have : (4 * σ' * r) ^ 2 ≤ 16 * r ^ 2 := by
              have : 4 * σ' * r ≤ 4 * r := by
                nlinarith [mul_le_mul_of_nonneg_right (show σ' ≤ 1 by linarith) hr.le]
              have h0 : 0 ≤ 4 * σ' * r := by nlinarith
              calc (4 * σ' * r) ^ 2 ≤ (4 * r) ^ 2 := pow_le_pow_left₀ h0 this 2
                _ = 16 * r ^ 2 := by ring
            linarith
          linarith
        exact_mod_cast this
      · -- the ball condition
        intro w hw
        rw [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (by linarith : (0 : ℝ) < 4 * s)] at hw
        rw [PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (by nlinarith : (0 : ℝ) < 4 * σ * r)]
        have hxk : PDE.vecEuclideanNorm (y (k, j) - x) < s := by
          rw [← PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hs]
          show PDE.vecNormSq (y (k, j) - x) < s ^ 2
          rw [← neg_sub, PDE.vecNormSq_neg]
          exact hxy
        have hxx : PDE.vecEuclideanNorm (x - x₀) < 4 * σ' * r := by
          rw [← PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt (by nlinarith)]
          exact hx
        have e : w - x₀ = (w - y (k, j)) + ((y (k, j) - x) + (x - x₀)) := by abel
        rw [e]
        calc PDE.vecEuclideanNorm ((w - y (k, j)) + ((y (k, j) - x) + (x - x₀)))
            ≤ PDE.vecEuclideanNorm (w - y (k, j)) +
              (PDE.vecEuclideanNorm (y (k, j) - x) + PDE.vecEuclideanNorm (x - x₀)) :=
            (PDE.vecEuclideanNorm_add_le _ _).trans
              (add_le_add le_rfl (PDE.vecEuclideanNorm_add_le _ _))
          _ < 4 * s + (s + 4 * σ' * r) := by linarith
          _ ≤ 4 * σ * r := by rw [hsdef]; nlinarith
      · -- the time condition
        show t₀ - (4 * σ * r) ^ 2 ≤ t₀ - (j : ℝ) * s ^ 2 - (4 * s) ^ 2
        have := ht.1
        have hσ : (4 * σ' * r) ^ 2 + (4 * s) ^ 2 ≤ (4 * σ * r) ^ 2 := by
          rw [hsdef]; nlinarith
        linarith
    · show t₀ - (j : ℝ) * s ^ 2 - s ^ 2 < t
      linarith
    · show t ≤ t₀ - (j : ℝ) * s ^ 2
      linarith
  · -- each `Q_{4s}` lies in `Q_{4σr}`
    intro p hp
    rw [hFdef, Finset.mem_filter] at hp
    obtain ⟨-, hball, htime, hp0⟩ := hp
    refine prod_mono hball (Ioc_subset_Ioc htime ?_)
    show t₀ - (p.2 : ℝ) * s ^ 2 ≤ t₀
    have : (0 : ℝ) ≤ p.2 := by exact_mod_cast hp0
    nlinarith
  · -- the overlap
    rintro ⟨x, t⟩
    have hsplit : ∀ p : (Fin d → ℤ) × ℤ,
        (sliceCyl (y p) (τ p) (4 * s)).indicator (1 : Vec d × ℝ → ℝ) (x, t) =
          (if x ∈ PDE.euclideanBall (y p) (4 * s) then (1 : ℝ) else 0) *
            (if t ∈ Ioc (τ p - (4 * s) ^ 2) (τ p) then (1 : ℝ) else 0) := by
      intro p
      by_cases hx : x ∈ PDE.euclideanBall (y p) (4 * s) <;>
        by_cases ht : t ∈ Ioc (τ p - (4 * s) ^ 2) (τ p) <;>
        simp [sliceCyl, indicator, hx, ht]
    have hspace : ∀ k : Fin d → ℤ,
        (if x ∈ PDE.euclideanBall (y (k, 0)) (4 * s) then (1 : ℝ) else 0) ≤
        ∏ i, (if x i - x₀ i - 4 * s ≤ (k i : ℝ) * h ∧ (k i : ℝ) * h ≤ x i - x₀ i + 4 * s
          then (1 : ℝ) else 0) := by
      intro k
      by_cases hx : x ∈ PDE.euclideanBall (y (k, 0)) (4 * s)
      · rw [ite_eq_left hx]
        refine le_of_eq (Finset.prod_eq_one fun i _ => ?_).symm
        rw [ite_eq_left]
        have hx' : PDE.vecNormSq (x - y (k, 0)) < (4 * s) ^ 2 := hx
        have h1' := sq_apply_le_vecNormSq' (x - y (k, 0)) i
        have e : (x - y (k, 0)) i = x i - x₀ i - k i * h := by
          simp only [hydef, Pi.sub_apply, latticePoint_apply]; ring
        rw [e] at h1'
        have := abs_lt_of_sq_lt_sq (h1'.trans_lt hx') (by positivity)
        rw [abs_lt] at this
        constructor <;> linarith
      · rw [ite_eq_right hx]
        exact Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num
    have hyk : ∀ p : (Fin d → ℤ) × ℤ, y p = y (p.1, 0) := fun p => rfl
    calc ∑ p ∈ F, (sliceCyl (y p) (τ p) (4 * s)).indicator 1 (x, t)
        ≤ ∑ p ∈ (Fintype.piFinset fun _ : Fin d => Finset.Icc (-M) M) ×ˢ Finset.Icc (0 : ℤ) Jn,
            (sliceCyl (y p) (τ p) (4 * s)).indicator 1 (x, t) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun p _ _ => indicator_nonneg (fun _ _ => zero_le_one) _
      _ = ∑ k ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (-M) M, ∑ j ∈ Finset.Icc (0 : ℤ) Jn,
            (if x ∈ PDE.euclideanBall (y (k, 0)) (4 * s) then (1 : ℝ) else 0) *
              (if t ∈ Ioc (τ (k, j) - (4 * s) ^ 2) (τ (k, j)) then (1 : ℝ) else 0) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hsplit]
      _ = (∑ k ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (-M) M,
            (if x ∈ PDE.euclideanBall (y (k, 0)) (4 * s) then (1 : ℝ) else 0)) *
          ∑ j ∈ Finset.Icc (0 : ℤ) Jn,
            (if t ∈ Ioc (t₀ - (j : ℝ) * s ^ 2 - (4 * s) ^ 2) (t₀ - (j : ℝ) * s ^ 2) then (1 : ℝ)
              else 0) := by
          rw [Finset.sum_mul_sum]
      _ ≤ (8 * d + 1) ^ d * 17 := by
          refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num)
            (by positivity)
          · calc (∑ k ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (-M) M,
                  (if x ∈ PDE.euclideanBall (y (k, 0)) (4 * s) then (1 : ℝ) else 0))
                ≤ ∑ k ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (-M) M,
                    ∏ i, (if x i - x₀ i - 4 * s ≤ (k i : ℝ) * h ∧
                      (k i : ℝ) * h ≤ x i - x₀ i + 4 * s then (1 : ℝ) else 0) :=
                  Finset.sum_le_sum fun k _ => hspace k
              _ = ∏ i, ∑ m ∈ Finset.Icc (-M) M, (if x i - x₀ i - 4 * s ≤ (m : ℝ) * h ∧
                    (m : ℝ) * h ≤ x i - x₀ i + 4 * s then (1 : ℝ) else 0) :=
                  (Finset.prod_univ_sum (t := fun _ : Fin d => Finset.Icc (-M) M)
                    (f := fun i m => if x i - x₀ i - 4 * s ≤ (m : ℝ) * h ∧
                      (m : ℝ) * h ≤ x i - x₀ i + 4 * s then (1 : ℝ) else 0)).symm
              _ ≤ ∏ _i : Fin d, (8 * (d : ℝ) + 1) := by
                  refine Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun m _ => by
                    split_ifs <;> norm_num) fun i _ => ?_
                  rw [Finset.sum_boole]
                  refine (card_filter_int_le hh (by linarith) _).trans (le_of_eq ?_)
                  rw [hhdef]
                  field_simp
                  ring
              _ = (8 * d + 1) ^ d := by simp
          · have hs2 : 0 < s ^ 2 := pow_pos hs 2
            calc (∑ j ∈ Finset.Icc (0 : ℤ) Jn,
                  (if t ∈ Ioc (t₀ - (j : ℝ) * s ^ 2 - (4 * s) ^ 2) (t₀ - (j : ℝ) * s ^ 2) then
                    (1 : ℝ) else 0))
                ≤ ∑ j ∈ Finset.Icc (0 : ℤ) Jn, (if t₀ - t - (4 * s) ^ 2 ≤ (j : ℝ) * s ^ 2 ∧
                    (j : ℝ) * s ^ 2 ≤ t₀ - t then (1 : ℝ) else 0) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  by_cases hj : t ∈ Ioc (t₀ - (j : ℝ) * s ^ 2 - (4 * s) ^ 2) (t₀ - (j : ℝ) * s ^ 2)
                  · rw [ite_eq_left hj, ite_eq_left ⟨by linarith [hj.1], by linarith [hj.2]⟩]
                  · rw [ite_eq_right hj]; split_ifs <;> norm_num
              _ ≤ 17 := by
                  rw [Finset.sum_boole]
                  refine (card_filter_int_le hs2 (by nlinarith) _).trans (le_of_eq ?_)
                  field_simp
                  ring



/-! ## Integrals over coverings -/

theorem setIntegral_le_sum_of_cover {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : Finset ι) {T S : Set α} (C : ι → Set α) {f : α → ℝ} (hf0 : ∀ z, 0 ≤ f z)
    (hfT : IntegrableOn f T μ) (hS : MeasurableSet S) (hST : S ⊆ T)
    (hC : ∀ p ∈ F, MeasurableSet (C p)) (hCT : ∀ p ∈ F, C p ⊆ T)
    (hcov : ∀ z ∈ S, ∃ p ∈ F, z ∈ C p) :
    ∫ z in S, f z ∂μ ≤ ∑ p ∈ F, ∫ z in C p, f z ∂μ := by
  have hint : ∀ p ∈ F, Integrable ((C p).indicator f) μ := fun p hp =>
    (integrable_indicator_iff (hC p hp)).2 (hfT.mono_set (hCT p hp))
  have hsum : ∑ p ∈ F, ∫ z in C p, f z ∂μ = ∫ z, ∑ p ∈ F, (C p).indicator f z ∂μ := by
    rw [integral_finsetSum _ hint]
    exact Finset.sum_congr rfl fun p hp => (integral_indicator (hC p hp)).symm
  rw [hsum, ← integral_indicator hS]
  refine integral_mono ((integrable_indicator_iff hS).2 (hfT.mono_set hST))
    (integrable_finsetSum _ hint) fun z => ?_
  by_cases hz : z ∈ S
  · obtain ⟨p, hp, hzp⟩ := hcov z hz
    rw [indicator_of_mem hz]
    calc f z = (C p).indicator f z := (indicator_of_mem hzp f).symm
      _ ≤ ∑ q ∈ F, (C q).indicator f z :=
          Finset.single_le_sum (f := fun q => (C q).indicator f z)
            (fun q _ => indicator_nonneg (fun z _ => hf0 z) z) hp
  · rw [indicator_of_notMem hz]
    exact Finset.sum_nonneg fun q _ => indicator_nonneg (fun z _ => hf0 z) z

theorem sum_setIntegral_le_of_overlap {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (F : Finset ι) {T : Set α} (hT : MeasurableSet T) (C : ι → Set α) {f : α → ℝ}
    (hf0 : ∀ z, 0 ≤ f z) (hfT : IntegrableOn f T μ) (hC : ∀ p ∈ F, MeasurableSet (C p))
    (hCT : ∀ p ∈ F, C p ⊆ T) {N : ℝ} (hN : ∀ z, ∑ p ∈ F, (C p).indicator 1 z ≤ N) :
    ∑ p ∈ F, ∫ z in C p, f z ∂μ ≤ N * ∫ z in T, f z ∂μ := by
  have hint : ∀ p ∈ F, Integrable ((C p).indicator f) μ := fun p hp =>
    (integrable_indicator_iff (hC p hp)).2 (hfT.mono_set (hCT p hp))
  have hsum : ∑ p ∈ F, ∫ z in C p, f z ∂μ = ∫ z, ∑ p ∈ F, (C p).indicator f z ∂μ := by
    rw [integral_finsetSum _ hint]
    exact Finset.sum_congr rfl fun p hp => (integral_indicator (hC p hp)).symm
  rw [hsum, ← integral_indicator hT, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ hint)
    (((integrable_indicator_iff hT).2 hfT).const_mul N) fun z => ?_
  have e : ∑ p ∈ F, (C p).indicator f z = (∑ p ∈ F, (C p).indicator 1 z) * T.indicator f z := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hz : z ∈ C p
    · rw [indicator_of_mem hz, indicator_of_mem hz, indicator_of_mem (hCT p hp hz),
        Pi.one_apply, one_mul]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_mul]
  rw [e]
  exact mul_le_mul_of_nonneg_right (hN z) (indicator_nonneg (fun z _ => hf0 z) z)

theorem sliceCyl_mono (y : Vec d) (τ : ℝ) {ρ₁ ρ₂ : ℝ} (h0 : 0 ≤ ρ₁) (h : ρ₁ ≤ ρ₂) :
    sliceCyl y τ ρ₁ ⊆ sliceCyl y τ ρ₂ :=
  prod_mono (PDE.euclideanBall_mono h0 h)
    (Ioc_subset_Ioc_left (by nlinarith))

/-- **The covering step.** If on every cylinder `Q_{4s}(t, z) ⊆ Q_{4r}`,
`∫_{Q_s} f ≤ ε ∫_{Q_{4s}} f + C s⁻² ∫_{Q_{2s}} g` (the previous estimate, with `f = |∂ₜu|²`,
`g = |∇u|²`), then for `1/2 ≤ σ' < σ ≤ 1`, by the covering of `Q_{4σ'r}` by the cylinders
`Q_s(t_j, z_j)`, `s = (σ - σ') r / 2`, whose cylinders `Q_{4s}(t_j, z_j)` lie in `Q_{4σr}` and
overlap
at most `N(d)` times:
`∫_{Q_{4σ'r}} f ≤ ε N ∫_{Q_{4σr}} f + 4 C N (σ - σ')⁻² r⁻² ∫_{Q_{4r}} g`. -/
theorem covering_step (hd : 0 < d) {f g : Vec d × ℝ → ℝ} (hf0 : ∀ z, 0 ≤ f z)
    (hg0 : ∀ z, 0 ≤ g z) (x₀ : Vec d) (t₀ : ℝ) {r : ℝ} (hr : 0 < r)
    (hfi : IntegrableOn f (sliceCyl x₀ t₀ (4 * r)))
    (hgi : IntegrableOn g (sliceCyl x₀ t₀ (4 * r))) {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hloc : ∀ (y : Vec d) (τ s : ℝ), 0 < s → sliceCyl y τ (4 * s) ⊆ sliceCyl x₀ t₀ (4 * r) →
      ∫ z in sliceCyl y τ s, f z ≤
        ε * (∫ z in sliceCyl y τ (4 * s), f z) + C * (s ^ 2)⁻¹ * ∫ z in sliceCyl y τ (2 * s), g z)
    {σ' σ : ℝ} (h1 : 1 / 2 ≤ σ') (h2 : σ' < σ) (h3 : σ ≤ 1) :
    ∫ z in sliceCyl x₀ t₀ (4 * σ' * r), f z ≤
      ε * coverOverlap d * (∫ z in sliceCyl x₀ t₀ (4 * σ * r), f z) +
        4 * C * coverOverlap d * ((σ - σ') ^ 2)⁻¹ * (r ^ 2)⁻¹ *
          ∫ z in sliceCyl x₀ t₀ (4 * r), g z := by
  obtain ⟨F, y, τ, hcov, hsub, hover⟩ := exists_cylinder_cover hd x₀ t₀ hr h1 h2 h3
  set s := (σ - σ') * r / 2 with hsdef
  have hs : 0 < s := by rw [hsdef]; nlinarith
  set T := sliceCyl x₀ t₀ (4 * σ * r) with hTdef
  have hT4 : T ⊆ sliceCyl x₀ t₀ (4 * r) := sliceCyl_mono x₀ t₀ (by nlinarith) (by nlinarith)
  have hmT := measurableSet_sliceCyl x₀ t₀ (4 * σ * r)
  have hfT := hfi.mono_set hT4
  have hgT := hgi.mono_set hT4
  have hS : sliceCyl x₀ t₀ (4 * σ' * r) ⊆ T := sliceCyl_mono x₀ t₀ (by nlinarith) (by nlinarith)
  have hsub1 : ∀ p ∈ F, sliceCyl (y p) (τ p) s ⊆ T := fun p hp =>
    (sliceCyl_mono _ _ hs.le (by linarith)).trans (hsub p hp)
  have hsub2 : ∀ p ∈ F, sliceCyl (y p) (τ p) (2 * s) ⊆ T := fun p hp =>
    (sliceCyl_mono _ _ (by linarith) (by linarith)).trans (hsub p hp)
  have hover2 : ∀ z, ∑ p ∈ F, (sliceCyl (y p) (τ p) (2 * s)).indicator 1 z ≤ coverOverlap d := by
    intro z
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (hover z)
    exact indicator_le_indicator_of_subset (sliceCyl_mono _ _ (by linarith) (by linarith))
      (fun _ => zero_le_one) z
  have step1 := setIntegral_le_sum_of_cover (μ := volume) F (fun p => sliceCyl (y p) (τ p) s)
    hf0 hfT (measurableSet_sliceCyl _ _ _) hS (fun p _ => measurableSet_sliceCyl _ _ _)
    hsub1 hcov
  have step2 : ∑ p ∈ F, ∫ z in sliceCyl (y p) (τ p) s, f z ≤
      ε * ∑ p ∈ F, (∫ z in sliceCyl (y p) (τ p) (4 * s), f z) +
        C * (s ^ 2)⁻¹ * ∑ p ∈ F, ∫ z in sliceCyl (y p) (τ p) (2 * s), g z := by
    calc ∑ p ∈ F, ∫ z in sliceCyl (y p) (τ p) s, f z
        ≤ ∑ p ∈ F, (ε * (∫ z in sliceCyl (y p) (τ p) (4 * s), f z) +
            C * (s ^ 2)⁻¹ * ∫ z in sliceCyl (y p) (τ p) (2 * s), g z) :=
          Finset.sum_le_sum fun p hp => hloc (y p) (τ p) s hs ((hsub p hp).trans hT4)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  have step3 := sum_setIntegral_le_of_overlap (μ := volume) F hmT
    (fun p => sliceCyl (y p) (τ p) (4 * s)) hf0 hfT (fun p _ => measurableSet_sliceCyl _ _ _)
    hsub hover
  have step4 := sum_setIntegral_le_of_overlap (μ := volume) F hmT
    (fun p => sliceCyl (y p) (τ p) (2 * s)) hg0 hgT (fun p _ => measurableSet_sliceCyl _ _ _)
    hsub2 hover2
  have hgTT : ∫ z in T, g z ≤ ∫ z in sliceCyl x₀ t₀ (4 * r), g z :=
    setIntegral_mono_set hgi (Eventually.of_forall fun z => hg0 z) (Eventually.of_forall hT4)
  have hs2 : (s ^ 2)⁻¹ = 4 * ((σ - σ') ^ 2)⁻¹ * (r ^ 2)⁻¹ := by
    rw [hsdef]
    have : σ - σ' ≠ 0 := by linarith
    field_simp
    ring
  have hN := coverOverlap_pos d
  have hgT0 : 0 ≤ ∫ z in T, g z := setIntegral_nonneg hmT fun z _ => hg0 z
  calc ∫ z in sliceCyl x₀ t₀ (4 * σ' * r), f z
      ≤ ∑ p ∈ F, ∫ z in sliceCyl (y p) (τ p) s, f z := step1
    _ ≤ ε * ∑ p ∈ F, (∫ z in sliceCyl (y p) (τ p) (4 * s), f z) +
          C * (s ^ 2)⁻¹ * ∑ p ∈ F, ∫ z in sliceCyl (y p) (τ p) (2 * s), g z := step2
    _ ≤ ε * (coverOverlap d * ∫ z in T, f z) +
          C * (s ^ 2)⁻¹ * (coverOverlap d * ∫ z in T, g z) :=
        add_le_add (mul_le_mul_of_nonneg_left step3 hε)
          (mul_le_mul_of_nonneg_left step4 (by positivity))
    _ ≤ ε * (coverOverlap d * ∫ z in T, f z) +
          C * (s ^ 2)⁻¹ * (coverOverlap d * ∫ z in sliceCyl x₀ t₀ (4 * r), g z) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hgTT hN.le) (by positivity))
    _ = _ := by
        rw [hs2]
        ring

/-- **Lemma C.6 applied to `ρ(σ) = ∫_{Q_{4σr}} f`**, with `ξ = 2`. -/
theorem iteration_bound_lemma_C_6 :
    ∃ C₆ : ℝ, ∀ (A : ℝ → ℝ) (K : ℝ), 0 ≤ K → (∀ σ ∈ Ico (1 / 2 : ℝ) 1, 0 ≤ A σ) →
      (∀ σ ∈ Ico (1 / 2 : ℝ) 1, A σ ≤ A 1) →
      (∀ σ' σ, 1 / 2 ≤ σ' → σ' < σ → σ < 1 → A σ' ≤ 1 / 2 * A σ + K * ((σ - σ') ^ 2)⁻¹) →
      A (1 / 2) ≤ C₆ * K := by
  obtain ⟨C, hC⟩ := lemma_C_6 2
  refine ⟨C, fun A K hK hA0 hA1 hstep => hC K hK A hA0 ?_ ?_⟩
  · refine ⟨A 1, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have h1 : (1 - t) ^ (2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by linarith [ht.2]) (by linarith [ht.1]) (by norm_num)
    have h2 : 0 ≤ (1 - t) ^ (2 : ℝ) := Real.rpow_nonneg (by linarith [ht.2]) _
    calc (1 - t) ^ (2 : ℝ) * A t ≤ 1 * A 1 :=
          mul_le_mul h1 (hA1 t ht) (hA0 t ht) zero_le_one
      _ = A 1 := one_mul _
  · intro s t hs hst ht
    have h := hstep s t hs hst ht
    have e : (t - s) ^ (-(2 : ℝ)) = ((t - s) ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by linarith), Real.rpow_two]
    rw [e]
    linarith



/-! ## The unit cylinder and sub-cylinders -/

theorem sliceCyl_zero_one :
    sliceCyl (0 : Vec d) 0 1 = PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0 := by
  rw [sliceCyl]; norm_num

/-- A cylinder `Q_ρ(τ, y)` contained in the unit cylinder has its ball in `B_1`, `τ ≤ 0` and
`-1 ≤ τ - ρ²`. -/
theorem sliceCyl_subset_unit {y : Vec d} {τ ρ : ℝ} (hρ : 0 < ρ)
    (h : sliceCyl y τ ρ ⊆ sliceCyl (0 : Vec d) 0 1) :
    PDE.euclideanBall y ρ ⊆ PDE.euclideanBall (0 : Vec d) 1 ∧ -1 ≤ τ - ρ ^ 2 ∧ τ ≤ 0 := by
  rw [sliceCyl_zero_one, sliceCyl] at h
  have hne : (PDE.euclideanBall y ρ ×ˢ Ioc (τ - ρ ^ 2) τ).Nonempty :=
    ⟨(y, τ), by simp [PDE.euclideanBall, pow_pos hρ 2]⟩
  obtain ⟨hB, hI⟩ := (prod_subset_prod_iff' hne).1 h
  have hlt : τ - ρ ^ 2 < τ := by nlinarith
  obtain ⟨h1, h2⟩ := (Ioc_subset_Ioc_iff hlt).1 hI
  exact ⟨hB, h2, h1⟩

theorem integrableOn_sq_of_unit
    (v : PDE.ParH1Function (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0)) {S : Set (Vec d × ℝ)}
    (hS : S ⊆ sliceCyl (0 : Vec d) 0 1) : IntegrableOn (fun z => v.toFun z ^ 2) S := by
  rw [sliceCyl_zero_one] at hS
  have h : IntegrableOn (fun z => v.toFun z ^ 2)
      (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) := by
    exact v.memL2.integrable_sq
  exact h.mono_set hS

theorem integrableOn_vecNormSq_of_unit
    (u : PDE.ParH1Function (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0))
    {S : Set (Vec d × ℝ)} (hS : S ⊆ sliceCyl (0 : Vec d) 0 1) :
    IntegrableOn (fun z => PDE.vecNormSq (u.grad z)) S := by
  rw [sliceCyl_zero_one] at hS
  have h : IntegrableOn (fun z => PDE.vecNormSq (u.grad z))
      (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) := by
    unfold PDE.vecNormSq PDE.vecDot
    exact integrable_finsetSum _ fun i _ => (u.gradMemL2 i).integrable_mul (u.gradMemL2 i)
  exact h.mono_set hS

theorem setIntegral_sq_mono
    (v : PDE.ParH1Function (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0))
    {S T : Set (Vec d × ℝ)} (hST : S ⊆ T) (hT : T ⊆ sliceCyl (0 : Vec d) 0 1) :
    ∫ z in S, v.toFun z ^ 2 ≤ ∫ z in T, v.toFun z ^ 2 :=
  setIntegral_mono_set (integrableOn_sq_of_unit v hT)
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hST)

theorem setIntegral_vecNormSq_mono
    (u : PDE.ParH1Function (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0))
    {S T : Set (Vec d × ℝ)} (hST : S ⊆ T) (hT : T ⊆ sliceCyl (0 : Vec d) 0 1) :
    ∫ z in S, PDE.vecNormSq (u.grad z) ≤ ∫ z in T, PDE.vecNormSq (u.grad z) :=
  setIntegral_mono_set (integrableOn_vecNormSq_of_unit u hT)
    (Eventually.of_forall fun _ => PDE.vecNormSq_nonneg _) (Eventually.of_forall hST)

/-! ## Step 4: the test with `η ∂ₜu`, (8.11) on `Q_{4s}`, and Young's inequality -/

theorem sqrt_mul_sqrt_le_young {a K s Y ε : ℝ} (ha : 0 ≤ a) (hK : 0 < K) (hs : 0 < s)
    (hY : 0 ≤ Y) (hε : 0 < ε) :
    Real.sqrt a * Real.sqrt (K * (s ^ 2)⁻¹ * Y) ≤ ε * Y + K / (4 * ε) * (s ^ 2)⁻¹ * a := by
  set p := Real.sqrt a with hp
  set q := Real.sqrt (K * (s ^ 2)⁻¹ * Y) with hq
  have hp2 : p ^ 2 = a := Real.sq_sqrt ha
  have hq2 : q ^ 2 = K * (s ^ 2)⁻¹ * Y := Real.sq_sqrt (by positivity)
  set δ := 2 * ε * s ^ 2 / K with hδ
  have hδ0 : 0 < δ := by positivity
  have key : p * q ≤ δ / 2 * q ^ 2 + 1 / (2 * δ) * p ^ 2 := by
    have h := sq_nonneg (δ * q - p)
    have : 2 * δ * (p * q) ≤ δ ^ 2 * q ^ 2 + p ^ 2 := by nlinarith
    have e : δ / 2 * q ^ 2 + 1 / (2 * δ) * p ^ 2 = (δ ^ 2 * q ^ 2 + p ^ 2) / (2 * δ) := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  calc p * q ≤ δ / 2 * q ^ 2 + 1 / (2 * δ) * p ^ 2 := key
    _ = ε * Y + K / (4 * ε) * (s ^ 2)⁻¹ * a := by
        rw [hp2, hq2, hδ]
        field_simp
        ring

/-- **Step 4 of the proof of Lemma 8.2.** Testing the equation of `u` with `η ∂ₜu`, then
Cauchy-Schwarz, (8.11) for `∂ₜu` on `Q_{4s}` and Young's inequality: for every `ε > 0` and every
cylinder `Q_{4s}(τ, y)` in the unit cylinder,
`∫_{Q_s} |∂ₜu|² ≤ ε ∫_{Q_{4s}} |∂ₜu|² + C₃ ε⁻¹ s⁻² ∫_{Q_{2s}} |∇u|²`. -/
theorem dt_local_bound {Λ : ℝ} (hd : 0 < d) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ (a : CoefficientField d Λ)
      (u v : PDE.ParH1Function (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0)),
      PDE.IsParabolicWeakSolution (fun z : Vec d × ℝ => a z.1)
        (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) u →
      IsWeakTimeDerivative (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) u v →
      PDE.IsParabolicWeakSolution (fun z : Vec d × ℝ => a z.1)
        (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) v →
      ∀ ε : ℝ, 0 < ε → ∀ (y : Vec d) (τ s : ℝ), 0 < s →
        sliceCyl y τ (4 * s) ⊆ sliceCyl (0 : Vec d) 0 1 →
        ∫ z in sliceCyl y τ s, v.toFun z ^ 2 ≤
          ε * (∫ z in sliceCyl y τ (4 * s), v.toFun z ^ 2) +
            C₃ / ε * (s ^ 2)⁻¹ * ∫ z in sliceCyl y τ (2 * s), PDE.vecNormSq (u.grad z) := by
  obtain ⟨C₁, hC₁, hcacc⟩ := caccioppoli_sliceCyl (Λ := Λ) hd
  set K := C₁ / 2 + 8192 with hKdef
  have hK : 0 < K := by positivity
  refine ⟨max Λ 1 ^ 2 * K / 4, by positivity, ?_⟩
  intro a u v hu hv hvs ε hε y τ s hs hsub
  obtain ⟨hB4, hp4, hτ⟩ := sliceCyl_subset_unit (by positivity) hsub
  have hB2 : PDE.euclideanBall y (2 * s) ⊆ PDE.euclideanBall (0 : Vec d) 1 :=
    (PDE.euclideanBall_mono (by positivity) (by linarith)).trans hB4
  have hs2 : 0 < s ^ 2 := pow_pos hs 2
  have hp2 : -1 < τ - (2 * s) ^ 2 := by nlinarith
  have hdt := dt_test_bound a u v hu hv y hs hB2 hτ hp2
  have e4 : 2 * (2 * s) = 4 * s := by ring
  have hc := hcacc a v hvs y τ (2 * s) (by positivity) (by rw [e4]; exact hB4)
    (by
      rw [e4]
      refine (Ioc_subset_Ioc hp4 hτ).trans (le_of_eq ?_)
      norm_num)
  rw [e4] at hc
  have h2s4s : sliceCyl y τ (2 * s) ⊆ sliceCyl y τ (4 * s) :=
    sliceCyl_mono y τ (by positivity) (by linarith)
  have hY2 := setIntegral_sq_mono v h2s4s hsub
  set X := ∫ z in sliceCyl y τ (2 * s), PDE.vecNormSq (u.grad z) with hXdef
  set Y := ∫ z in sliceCyl y τ (4 * s), v.toFun z ^ 2 with hYdef
  have hX : 0 ≤ X := integral_nonneg fun z => PDE.vecNormSq_nonneg _
  have hY0 : 0 ≤ ∫ z in sliceCyl y τ (2 * s), v.toFun z ^ 2 := integral_nonneg fun z => sq_nonneg _
  have hY : 0 ≤ Y := integral_nonneg fun z => sq_nonneg _
  have hinner : 2 * (∫ z in sliceCyl y τ (2 * s), PDE.vecNormSq (v.grad z)) +
      8 * (32 / s) ^ 2 * ∫ z in sliceCyl y τ (2 * s), v.toFun z ^ 2 ≤ K * (s ^ 2)⁻¹ * Y := by
    have e1 : ((2 * s) ^ 2)⁻¹ = (s ^ 2)⁻¹ / 4 := by
      rw [mul_pow, mul_inv]; norm_num; ring
    have e2 : 8 * (32 / s) ^ 2 = 8192 * (s ^ 2)⁻¹ := by
      rw [div_pow]; ring
    rw [e1] at hc
    rw [e2, hKdef]
    have hsi : 0 < (s ^ 2)⁻¹ := inv_pos.2 hs2
    nlinarith
  calc ∫ z in sliceCyl y τ s, v.toFun z ^ 2
      ≤ Real.sqrt (max Λ 1 ^ 2 * X) * Real.sqrt (K * (s ^ 2)⁻¹ * Y) :=
        hdt.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinner) (Real.sqrt_nonneg _))
    _ ≤ ε * Y + K / (4 * ε) * (s ^ 2)⁻¹ * (max Λ 1 ^ 2 * X) :=
        sqrt_mul_sqrt_le_young (by positivity) hK hs hY hε
    _ = ε * Y + max Λ 1 ^ 2 * K / 4 / ε * (s ^ 2)⁻¹ * X := by
        field_simp

/-! ## Steps 5 and 6: covering, Lemma C.6, and (8.11) -/

/-- **Steps 5 and 6 of the proof of Lemma 8.2.** By the covering of `Q_{4σ'r}` by translated
cylinders with overlap `N(d)`, `ε = 1/(2N(d))` and Lemma C.6:
`∫_{Q_{2r}} |∂ₜu|² ≤ C r⁻² ∫_{Q_{4r}} |∇u|²`; then (8.11) for `∂ₜu` and (8.12) give, for almost
every
time `t` of `Q_r(τ, y)`, `∫_{B_r(y)} |∇u(t)|² ≤ C r⁻² ∫_{Q_{4r}(τ, y)} |∇u|²`. -/
theorem slice_local_bound {Λ : ℝ} (hd : 0 < d) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ (a : CoefficientField d Λ)
      (u v : PDE.ParH1Function (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0))
      (G H : Vec d × ℝ → Vec d),
      PDE.IsParabolicWeakSolution (fun z : Vec d × ℝ => a z.1)
        (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) u →
      IsWeakTimeDerivative (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) u v →
      PDE.IsParabolicWeakSolution (fun z : Vec d × ℝ => a z.1)
        (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) v →
      (∀ᵐ z ∂(volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)),
        G z = u.grad z) →
      (∀ᵐ z ∂(volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)),
        H z = v.grad z) →
      (∀ᵐ x ∂(volume.restrict (PDE.euclideanBall (0 : Vec d) 1)), ∀ τ ∈ Ioo (-1 : ℝ) 0,
        ∀ i, HasDerivAt (fun σ => G (x, σ) i) (H (x, τ) i) τ ∧
          ContinuousAt (fun σ => H (x, σ) i) τ) →
      ∀ (y : Vec d) (τ r : ℝ), 0 < r → sliceCyl y τ (4 * r) ⊆ sliceCyl (0 : Vec d) 0 1 →
        ∀ᵐ t ∂(volume.restrict (Ioc (τ - r ^ 2) τ)),
          ∫ x in PDE.euclideanBall y r, PDE.vecNormSq (u.grad (x, t)) ≤
            K₁ * (r ^ 2)⁻¹ * ∫ z in sliceCyl y τ (4 * r), PDE.vecNormSq (u.grad z) := by
  obtain ⟨C₁, hC₁, hcacc⟩ := caccioppoli_sliceCyl (Λ := Λ) hd
  obtain ⟨C₃, hC₃, hdt⟩ := dt_local_bound (Λ := Λ) hd
  obtain ⟨C₆, hC₆⟩ := iteration_bound_lemma_C_6
  set N := coverOverlap d with hNdef
  have hN : 0 < N := coverOverlap_pos d
  set K₂ := 4 * (C₃ / (1 / (2 * N))) * N with hK₂def
  have hK₂ : 0 < K₂ := by positivity
  refine ⟨2 + C₁ * (|C₆| * K₂), by positivity, ?_⟩
  intro a u v G H hu hv hvs hG hH hder y τ r hr hsub
  obtain ⟨hB4, hp4, hτ⟩ := sliceCyl_subset_unit (by positivity) hsub
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set g := fun z => PDE.vecNormSq (u.grad z) with hgdef
  set I₄ := ∫ z in sliceCyl y τ (4 * r), g z with hI₄def
  have hI₄ : 0 ≤ I₄ := integral_nonneg fun z => PDE.vecNormSq_nonneg _
  -- steps 5 and 6: `∫_{Q_{2r}} |∂ₜu|² ≤ C₆ K₂ r⁻² ∫_{Q_{4r}} |∇u|²`
  set A : ℝ → ℝ := fun σ => ∫ z in sliceCyl y τ (4 * σ * r), v.toFun z ^ 2 with hAdef
  have hcov : ∀ σ' σ, 1 / 2 ≤ σ' → σ' < σ → σ ≤ 1 →
      A σ' ≤ 1 / 2 * A σ + K₂ * (r ^ 2)⁻¹ * I₄ * ((σ - σ') ^ 2)⁻¹ := by
    intro σ' σ h1 h2 h3
    have hstep := covering_step hd (f := fun z => v.toFun z ^ 2) (g := g)
      (fun z => sq_nonneg _) (fun z => PDE.vecNormSq_nonneg _) y τ hr
      (integrableOn_sq_of_unit v hsub) (integrableOn_vecNormSq_of_unit u hsub)
      (ε := 1 / (2 * N)) (C := C₃ / (1 / (2 * N))) (by positivity) (by positivity)
      (fun y' τ' s hs hsub' => hdt a u v hu hv hvs (1 / (2 * N)) (by positivity) y' τ' s hs
        (hsub'.trans hsub)) h1 h2 h3
    have e : 1 / (2 * N) * N = 1 / 2 := by field_simp
    simp only [hAdef]
    rw [e] at hstep
    calc ∫ z in sliceCyl y τ (4 * σ' * r), v.toFun z ^ 2
        ≤ _ := hstep
      _ = 1 / 2 * (∫ z in sliceCyl y τ (4 * σ * r), v.toFun z ^ 2) +
          K₂ * (r ^ 2)⁻¹ * I₄ * ((σ - σ') ^ 2)⁻¹ := by
          rw [hK₂def]; ring
  have hA2 : A (1 / 2) ≤ C₆ * (K₂ * (r ^ 2)⁻¹ * I₄) := by
    refine hC₆ A _ (by positivity) (fun σ _ => integral_nonneg fun z => sq_nonneg _) ?_ ?_
    · intro σ hσ
      refine setIntegral_sq_mono v (sliceCyl_mono y τ ?_ ?_) (by simpa using hsub)
      · have := hσ.1; nlinarith
      · have := hσ.2; nlinarith
    · intro σ' σ h1 h2 h3
      exact hcov σ' σ h1 h2 h3.le
  have e2 : 4 * (1 / 2 : ℝ) * r = 2 * r := by ring
  have hA2' : ∫ z in sliceCyl y τ (2 * r), v.toFun z ^ 2 ≤ |C₆| * K₂ * (r ^ 2)⁻¹ * I₄ := by
    have h := hA2
    simp only [hAdef, e2] at h
    refine h.trans ?_
    have : C₆ ≤ |C₆| := le_abs_self _
    have : 0 ≤ K₂ * (r ^ 2)⁻¹ * I₄ := by positivity
    nlinarith
  -- (8.11) for `∂ₜu` on `Q_r`
  have hc := hcacc a v hvs y τ r hr
    ((PDE.euclideanBall_mono (by positivity) (by linarith)).trans hB4)
    ((Ioc_subset_Ioc (show (-1 : ℝ) ≤ τ - (2 * r) ^ 2 by nlinarith) hτ).trans
      (le_of_eq (by norm_num)))
  -- (8.12)
  have hB1 : PDE.euclideanBall y r ⊆ PDE.euclideanBall (0 : Vec d) 1 :=
    (PDE.euclideanBall_mono hr.le (by linarith)).trans hB4
  have hslice := slice_energy_time_bound u v G H hG hH hder y hr hB1 (by nlinarith) hτ
  have hQr4 : sliceCyl y τ r ⊆ sliceCyl y τ (4 * r) := sliceCyl_mono y τ hr.le (by linarith)
  have hIr := setIntegral_vecNormSq_mono u hQr4 hsub
  filter_upwards [hslice] with t ht
  refine ht.trans ?_
  have hV : 0 ≤ ∫ z in sliceCyl y τ r, PDE.vecNormSq (v.grad z) :=
    integral_nonneg fun z => PDE.vecNormSq_nonneg _
  have hri : 0 < (r ^ 2)⁻¹ := inv_pos.2 hr2
  calc 2 * (r ^ 2)⁻¹ * (∫ z in sliceCyl y τ r, PDE.vecNormSq (u.grad z)) +
        r ^ 2 * ∫ z in sliceCyl y τ r, PDE.vecNormSq (v.grad z)
      ≤ 2 * (r ^ 2)⁻¹ * I₄ + r ^ 2 * (C₁ * (r ^ 2)⁻¹ * (|C₆| * K₂ * (r ^ 2)⁻¹ * I₄)) := by
        gcongr
        exact hc.trans (mul_le_mul_of_nonneg_left hA2' (by positivity))
    _ = (2 + C₁ * (|C₆| * K₂)) * (r ^ 2)⁻¹ * I₄ := by
        field_simp

/-! ## Step 7: the covering for (8.10) -/

/-- Almost every time slice of `|∇u|²` is integrable on `B_1`. -/
theorem ae_integrableOn_slice
    (u : PDE.ParH1Function (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0)) :
    ∀ᵐ t ∂(volume.restrict (Ioc (-1 : ℝ) 0)),
      IntegrableOn (fun x => PDE.vecNormSq (u.grad (x, t))) (PDE.euclideanBall (0 : Vec d) 1) := by
  have h : Integrable (fun z => PDE.vecNormSq (u.grad z))
      ((volume.restrict (PDE.euclideanBall (0 : Vec d) 1)).prod
        (volume.restrict (Ioc (-1 : ℝ) 0))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have := integrableOn_vecNormSq_of_unit u (subset_refl _)
    rwa [sliceCyl_zero_one] at this
  exact h.prod_left_ae

/-- **The slice estimate on the unit cylinder, by the book's proof of Lemma 8.2.** -/
theorem slice_estimate_unit {Λ : ℝ} :
    ∃ K : ℝ, 0 < K ∧ ∀ (a : CoefficientField d Λ)
      (u v : PDE.ParH1Function (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0))
      (G H : Vec d × ℝ → Vec d),
      PDE.IsParabolicWeakSolution (fun z : Vec d × ℝ => a z.1)
        (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) u →
      IsWeakTimeDerivative (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) u v →
      PDE.IsParabolicWeakSolution (fun z : Vec d × ℝ => a z.1)
        (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) v →
      (∀ᵐ z ∂(volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)),
        G z = u.grad z) →
      (∀ᵐ z ∂(volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)),
        H z = v.grad z) →
      (∀ᵐ x ∂(volume.restrict (PDE.euclideanBall (0 : Vec d) 1)), ∀ τ ∈ Ioo (-1 : ℝ) 0,
        ∀ i, HasDerivAt (fun σ => G (x, σ) i) (H (x, τ) i) τ ∧
          ContinuousAt (fun σ => H (x, σ) i) τ) →
      ∀ᵐ s ∂(volume.restrict (Ioc (-(9 / 16)) (0 : ℝ))),
        ∫ y in PDE.euclideanBall (0 : Vec d) (3 / 4), PDE.vecNormSq (u.grad (y, s)) ≤
          K * ∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
            PDE.vecNormSq (u.grad z) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    refine ⟨1, one_pos, fun a u v G H _ _ _ _ _ _ => Eventually.of_forall fun s => ?_⟩
    simp [PDE.vecNormSq, PDE.vecDot]
  obtain ⟨K₁, hK₁, hloc⟩ := slice_local_bound (Λ := Λ) hd
  obtain ⟨F, yc, τc, hcov, hsub, -⟩ := exists_cylinder_cover hd (0 : Vec d) 0 (r := 3 / 8)
    (σ' := 1 / 2) (σ := 2 / 3) (by norm_num) le_rfl (by norm_num) (by norm_num)
  have e1 : 4 * (1 / 2 : ℝ) * (3 / 8) = 3 / 4 := by norm_num
  have e2 : (2 / 3 - 1 / 2 : ℝ) * (3 / 8) / 2 = 1 / 32 := by norm_num
  have e3 : 4 * (2 / 3 : ℝ) * (3 / 8) = 1 := by norm_num
  rw [e1, e2] at hcov
  rw [e2, e3] at hsub
  set s₀ : ℝ := 1 / 32 with hs₀
  have hs₀p : 0 < s₀ := by norm_num
  refine ⟨F.card * K₁ * (s₀ ^ 2)⁻¹ + 1, by positivity, ?_⟩
  intro a u v G H hu hv hvs hG hH hder
  set I := ∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, PDE.vecNormSq (u.grad z)
    with hIdef
  have hI : 0 ≤ I := integral_nonneg fun z => PDE.vecNormSq_nonneg _
  have hJ : ∀ p ∈ F, ∀ᵐ t ∂(volume.restrict (Ioc (-(9 / 16)) (0 : ℝ))),
      t ∈ Ioc (τc p - s₀ ^ 2) (τc p) →
        ∫ x in PDE.euclideanBall (yc p) s₀, PDE.vecNormSq (u.grad (x, t)) ≤
          K₁ * (s₀ ^ 2)⁻¹ * I := by
    intro p hp
    have h := hloc a u v G H hu hv hvs hG hH hder (yc p) (τc p) s₀ hs₀p (hsub p hp)
    have hmono := setIntegral_vecNormSq_mono u (hsub p hp) (subset_refl _)
    rw [sliceCyl_zero_one] at hmono
    rw [ae_restrict_iff' measurableSet_Ioc] at h
    refine ae_restrict_of_ae ?_
    filter_upwards [h] with t ht htJ
    exact (ht htJ).trans (mul_le_mul_of_nonneg_left hmono (by positivity))
  have hJall := (eventually_all_finset F).2 hJ
  have hint := ae_restrict_of_ae_restrict_of_subset
    (Ioc_subset_Ioc_left (by norm_num : (-1 : ℝ) ≤ -(9 / 16))) (ae_integrableOn_slice u)
  filter_upwards [hJall, hint, ae_restrict_mem measurableSet_Ioc] with t ht hti htm
  set F' := F.filter fun p => t ∈ Ioc (τc p - s₀ ^ 2) (τc p) with hF'def
  have hballs : ∀ p ∈ F, PDE.euclideanBall (yc p) s₀ ⊆ PDE.euclideanBall (0 : Vec d) 1 :=
    fun p hp => (PDE.euclideanBall_mono hs₀p.le (by norm_num)).trans
      (sliceCyl_subset_unit (by norm_num) (hsub p hp)).1
  have hcover := setIntegral_le_sum_of_cover (μ := volume) F'
    (fun p => PDE.euclideanBall (yc p) s₀) (fun x => PDE.vecNormSq_nonneg (u.grad (x, t))) hti
    (PDE.isOpen_euclideanBall _ _).measurableSet
      (PDE.euclideanBall_mono (r := 3 / 4) (R := 1) (by norm_num) (by norm_num))
    (fun p _ => (PDE.isOpen_euclideanBall _ _).measurableSet)
    (fun p hp => hballs p (Finset.mem_filter.1 hp).1)
    (by
      intro x hx
      have hxt : (x, t) ∈ sliceCyl (0 : Vec d) 0 (3 / 4) := ⟨hx, by
        refine ⟨?_, htm.2⟩
        have := htm.1
        norm_num at this ⊢
        linarith⟩
      obtain ⟨p, hp, hxp⟩ := hcov (x, t) hxt
      exact ⟨p, Finset.mem_filter.2 ⟨hp, hxp.2⟩, hxp.1⟩)
  calc ∫ y in PDE.euclideanBall (0 : Vec d) (3 / 4), PDE.vecNormSq (u.grad (y, t))
      ≤ ∑ p ∈ F', ∫ x in PDE.euclideanBall (yc p) s₀, PDE.vecNormSq (u.grad (x, t)) := hcover
    _ ≤ ∑ _p ∈ F', K₁ * (s₀ ^ 2)⁻¹ * I := Finset.sum_le_sum fun p hp =>
        ht p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
    _ = F'.card * (K₁ * (s₀ ^ 2)⁻¹ * I) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ F.card * (K₁ * (s₀ ^ 2)⁻¹ * I) := by
        gcongr
        exact Finset.filter_subset _ _
    _ ≤ (F.card * K₁ * (s₀ ^ 2)⁻¹ + 1) * I := by nlinarith

/-! ## The rescaling to the unit cylinder -/

section RescaledCore

open PDE.Parabolic.Rescale

/-- **Lemma 8.2 when `∂ₜu ∈ H¹_par`.** There is `C(d, Λ)` such that for every `r > 0`, every
solution `u ∈ H¹_par(Q_r)` of `∂ₜu - ∇·(a∇u) = 0` in `Q_r` whose weak time derivative `v` is in
`H¹_par(Q_r)` and solves the same equation, and whose gradient has a representative `G` which is
differentiable in time with derivative a representative `H` of `∇v`, continuous in time,
`‖∇u(t, ·)‖_{L̲²(B_{3r/4})} ≤ C ‖∇u‖_{L̲²(Q_r)}` for almost every `t ∈ (-(3r/4)², 0]`. The constant
does not depend on `v`, `G`, `H`. -/
theorem lemma_8_2_of_weakTimeDerivative {Λ : ℝ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (r : ℝ), 0 < r →
      ∀ u v : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc (-r ^ 2) 0),
        IsParabolicSolution a (ball 0 r) (Ioc (-r ^ 2) 0) u (fun _ => 0) →
        IsWeakTimeDerivative (ball (0 : Vec d) r) (Ioc (-r ^ 2) 0) u v →
        IsParabolicSolution a (ball 0 r) (Ioc (-r ^ 2) 0) v (fun _ => 0) →
        ∀ G H : Vec d × ℝ → Vec d,
        (∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) r ×ˢ Ioc (-r ^ 2) 0)), G z = u.grad z) →
        (∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) r ×ˢ Ioc (-r ^ 2) 0)), H z = v.grad z) →
        (∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) r)), ∀ τ ∈ Ioo (-r ^ 2) 0, ∀ i,
          HasDerivAt (fun σ => G (x, σ) i) (H (x, τ) i) τ ∧
            ContinuousAt (fun σ => H (x, σ) i) τ) →
          ∀ᵐ t ∂(volume.restrict (Ioc (-(3 * r / 4) ^ 2) (0 : ℝ))),
            vectorRms volume (ball (0 : Vec d) (3 * r / 4)) (fun x => u.grad (x, t)) ≤
              C * vectorRms volume (parabolicCylinder d r) u.grad := by
  obtain ⟨K, hK, hcore⟩ := slice_estimate_unit (d := d) (Λ := Λ)
  refine ⟨Real.sqrt (K * (4 / 3) ^ d), Real.sqrt_pos.2 (by positivity), ?_⟩
  intro a r hr
  rw [ball_eq_euclideanBall 0 hr]
  intro u v hu hv hvs G H hG hH hder
  have hI := Ioc_zero_sub_subset r
  have hu' := isParabolicWeakSolution_of_isParabolicSolution a hu
  have hres := PDE.Parabolic.Rescale.isParabolicWeakSolution_rescale
    (fun z : Vec d × ℝ => a z.1) 0 hr 0 measurableSet_Ioc hI u hu'
  have hvs' : PDE.IsParabolicWeakSolution (fun z : Vec d × ℝ => a z.1)
      (PDE.euclideanBall (0 : Vec d) r) (Ioc (-r ^ 2) 0) (scaleParH1 (r ^ 2) v) :=
    PDE.Parabolic.NashLower.isParabolicWeakSolution_smul (r ^ 2)
      (isParabolicWeakSolution_of_isParabolicSolution a hvs)
  have hvres := PDE.Parabolic.Rescale.isParabolicWeakSolution_rescale
    (fun z : Vec d × ℝ => a z.1) 0 hr 0 measurableSet_Ioc hI _ hvs'
  -- the chain data of the rescaled functions
  have hmapC := map_restrict_unitCylinder (0 : Vec d) hr 0
  rw [zero_sub] at hmapC
  have hG' : ∀ᵐ z ∂(volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)),
      r • G (cylMap 0 r 0 z) = (rescaleParH1 0 hr 0 hI u).grad z := by
    filter_upwards [ae_comp_of_map_eq_smul (cylMap_measurableEmbedding 0 hr 0) hmapC hG]
      with z hz
    simp only [rescaleParH1, hz]
  have hH' : ∀ᵐ z ∂(volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)),
      r • ((r ^ 2) • H (cylMap 0 r 0 z)) =
        (rescaleParH1 0 hr 0 hI (scaleParH1 (r ^ 2) v)).grad z := by
    filter_upwards [ae_comp_of_map_eq_smul (cylMap_measurableEmbedding 0 hr 0) hmapC hH]
      with z hz
    simp only [rescaleParH1, scaleParH1, hz]
  have hmapS : (volume.restrict (PDE.euclideanBall (0 : Vec d) 1)).map (spaceMap 0 r) =
      ENNReal.ofReal ((r ^ d)⁻¹) • volume.restrict (PDE.euclideanBall (0 : Vec d) r) := by
    rw [map_restrict_spaceMap 0 hr, spaceMap_image_euclideanBall 0 0 hr 1]
    simp [spaceMap_apply]
  have hder' : ∀ᵐ y ∂(volume.restrict (PDE.euclideanBall (0 : Vec d) 1)),
      ∀ τ ∈ Ioo (-1 : ℝ) 0, ∀ i,
        HasDerivAt (fun σ => (r • G (cylMap 0 r 0 (y, σ))) i)
            ((r • ((r ^ 2) • H (cylMap 0 r 0 (y, τ)))) i) τ ∧
          ContinuousAt (fun σ => (r • ((r ^ 2) • H (cylMap 0 r 0 (y, σ)))) i) τ := by
    filter_upwards [ae_comp_of_map_eq_smul (spaceMap_measurableEmbedding 0 hr) hmapS hder]
      with y hy τ hτ i
    have hr2 : 0 < r ^ 2 := pow_pos hr 2
    have hτ' : timeMap 0 r τ ∈ Ioo (-r ^ 2) 0 := by
      rw [timeMap_apply]
      constructor <;> nlinarith [hτ.1, hτ.2]
    obtain ⟨h1, h2⟩ := hy _ hτ' i
    have ht : HasDerivAt (timeMap 0 r) (r ^ 2) τ := by
      have h := ((hasDerivAt_id τ).const_mul (r ^ 2)).const_add 0
      rw [mul_one] at h
      exact h
    refine ⟨?_, ?_⟩
    · have h := (h1.comp τ ht).const_mul r
      convert h using 1
      all_goals first
        | (funext σ; rfl)
        | (show r * (r ^ 2 * H (spaceMap 0 r y, timeMap 0 r τ) i) =
            r * (H (spaceMap 0 r y, timeMap 0 r τ) i * r ^ 2)
           ring)
    · have h := ((ContinuousAt.comp (x := τ) h2 ht.continuousAt).const_mul (r ^ 2)).const_mul r
      exact h
  have hs := hcore (coefficientFieldAffine (le_refl Λ) a 0 hr) _ _ _ _ hres
    (isWeakTimeDerivative_rescale hr hv) hvres hG' hH' hder'
  -- volumes
  obtain ⟨ω, hωdef⟩ : ∃ ω, ω = (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal := ⟨_, rfl⟩
  have hω : 0 < ω := hωdef ▸ PDE.volume_euclideanBall_toReal_pos 0 one_pos
  have h34 : 0 < 3 * r / 4 := by positivity
  have hV34 : volume.real (ball (0 : Vec d) (3 * r / 4)) = (3 * r / 4) ^ d * ω := by
    rw [measureReal_def, ball_eq_euclideanBall 0 h34, hωdef]
    exact PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos 0 h34
  have hVr : volume.real (ball (0 : Vec d) r) = r ^ d * ω := by
    rw [measureReal_def, ball_eq_euclideanBall 0 hr, hωdef]
    exact PDE.volume_euclideanBall_toReal_eq_unit_mul_of_pos 0 hr
  have hQ : volume.real (parabolicCylinder d r) = r ^ d * ω * r ^ 2 := by
    rw [volume_real_parabolicCylinder, hVr]
  have hQset : parabolicCylinder d r = PDE.euclideanBall (0 : Vec d) r ×ˢ Ioc (-r ^ 2) 0 := by
    rw [parabolicCylinder, ball_eq_euclideanBall 0 hr]
  -- the time change
  have himg : timeMap 0 r '' Ioc (-(9 / 16)) (0 : ℝ) = Ioc (-(3 * r / 4) ^ 2) 0 := by
    have e : timeMap 0 r = fun x => r ^ 2 * x := by
      funext x
      simp [timeMap_apply]
    rw [e, Set.image_mul_left_Ioc (pow_pos hr 2), mul_zero]
    congr 1
    ring
  have hmapT : (volume.restrict (Ioc (-(9 / 16)) (0 : ℝ))).map (timeMap 0 r) =
      ENNReal.ofReal ((r ^ 2)⁻¹) • volume.restrict (Ioc (-(3 * r / 4) ^ 2) (0 : ℝ)) := by
    rw [map_restrict_timeMap 0 hr, himg]
  have hc : ENNReal.ofReal ((r ^ 2)⁻¹) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  refine (Measure.ae_ennreal_smul_measure_iff hc).1 ?_
  rw [← hmapT, (timeMap_measurableEmbedding 0 hr).ae_map_iff]
  filter_upwards [hs] with s hs
  rw [integral_slice_rescale hr hI u s, integral_cylinder_rescale hr hI u] at hs
  have e34 : r * (3 / 4) = 3 * r / 4 := by ring
  rw [e34] at hs
  have halg := slice_norm_algebra hr hω d hs
  unfold vectorRms
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, hV34, hQ,
    ball_eq_euclideanBall 0 h34, hQset, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt halg

end RescaledCore

end QSH
