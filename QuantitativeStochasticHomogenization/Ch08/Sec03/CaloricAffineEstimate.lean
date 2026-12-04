import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitWeakAffineEstimate
import QuantitativeStochasticHomogenization.Ch08.Sec03.CylinderOscillation
import EllipticRegularity.Parabolic.Rescale.Affine

/-!
# Affine approximation of caloric functions on parabolic cylinders

Parabolic rescaling `ũ (y, σ) = w (r y, r² σ)` transfers the unit-cylinder affine estimate to
`Q_r`: one affine function approximates a weak identity-coefficient caloric function on `Q_s`,
`s ≤ r / 2`, with error `C (s / r)²` times the normalized `L²(Q_r)` norm (the case `k = 1` of
(8.33)).
-/

open MeasureTheory Set

noncomputable section

namespace QSH

private theorem pdeBall_eq_caloricAffine {d : ℕ} (y : Vec d) {R : ℝ} (hR : 0 < R) :
    PDE.euclideanBall y R = ball y R := by
  ext x
  exact PDE.mem_euclideanBall_iff_vecEuclideanNorm_lt hR

/-- Transport of a parabolic energy function along an equality of spatial domains. -/
private def castParH1AlongSetEq {d : ℕ} {U V : Set (Vec d)} {I : Set ℝ} (h : U = V)
    (w : PDE.ParH1Function U I) : PDE.ParH1Function V I := h ▸ w

private theorem castParH1AlongSetEq_toFun {d : ℕ} {U V : Set (Vec d)} {I : Set ℝ} (h : U = V)
    (w : PDE.ParH1Function U I) : (castParH1AlongSetEq h w).toFun = w.toFun := by
  subst h; rfl

private theorem castParH1AlongSetEq_isWeakSolution {d : ℕ} {U V : Set (Vec d)} {I : Set ℝ}
    (a : PDE.ParCoeffField d) (h : U = V) (w : PDE.ParH1Function U I)
    (hw : PDE.IsParabolicWeakSolution a U I w) :
    PDE.IsParabolicWeakSolution a V I (castParH1AlongSetEq h w) := by
  subst h; exact hw

/-- Jensen's inequality `|⨍_U f| ≤ ‖f‖_{L̲²(U)}` on a general measure space. -/
private theorem abs_setAverage_le_scalarRms_general {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {U : Set X} (hU0 : μ U ≠ 0) (hU : μ U ≠ ⊤) {f : X → ℝ}
    (hf : MemLp f 2 (μ.restrict U)) :
    |⨍ x in U, f x ∂μ| ≤ scalarRms μ U f := by
  have : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hμ : (μ.restrict U).real univ ≠ 0 := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_ne_zero.mpr ⟨hU0, hU⟩
  unfold scalarRms
  apply Real.abs_le_sqrt
  have h0 : 0 ≤ ⨍ x in U, (f x - ⨍ y in U, f y ∂μ) ^ 2 ∂μ :=
    average_nonneg fun x => sq_nonneg _
  rw [average_sq_sub_const _ hμ hf] at h0
  nlinarith

/-- The mean of `|w|` on `Q_r` is at most the normalized `L²` norm. -/
private theorem setIntegral_abs_le_volume_mul_scalarRms {d : ℕ} {r : ℝ} (hr : 0 < r)
    {f : Vec d × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (parabolicCylinder d r))) :
    ∫ z in parabolicCylinder d r, |f z| ≤
      volume.real (parabolicCylinder d r) * scalarRms volume (parabolicCylinder d r) f := by
  have hp := volume_real_parabolicCylinder_pos (d := d) hr
  have h0 : volume (parabolicCylinder d r) ≠ 0 := by
    intro h; simp [measureReal_def, h] at hp
  have ht : volume (parabolicCylinder d r) ≠ ⊤ := by
    intro h; simp [measureReal_def, h] at hp
  have hj := abs_setAverage_le_scalarRms_general (f := fun z => |f z|) h0 ht hf.abs
  have hs : scalarRms volume (parabolicCylinder d r) (fun z => |f z|) =
      scalarRms volume (parabolicCylinder d r) f := by
    simp only [scalarRms, sq_abs]
  rw [hs] at hj
  have hav : ∫ z in parabolicCylinder d r, |f z| =
      volume.real (parabolicCylinder d r) * ⨍ z in parabolicCylinder d r, |f z| := by
    rw [setAverage_eq, smul_eq_mul]; field_simp
  rw [hav]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hj) hp.le

/-- The time image of `(-(s²), 0]` under `σ ↦ r² σ`. -/
private theorem timeMap_image_Ioc_zero_caloricAffine {r : ℝ} (hr : 0 < r) (s : ℝ) :
    PDE.Parabolic.Rescale.timeMap 0 r '' Ioc (-(s ^ 2)) 0 = Ioc (-((r * s) ^ 2)) 0 := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  ext t
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    rw [PDE.Parabolic.Rescale.timeMap_apply]
    constructor
    · have := mul_lt_mul_of_pos_left h1 hr2
      rw [mul_pow]
      linarith only [this]
    · have := mul_nonpos_of_nonneg_of_nonpos hr2.le h2
      linarith only [this]
  · rintro ⟨h1, h2⟩
    refine ⟨t / r ^ 2, ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ hr2, mul_pow] at *
      linarith only [h1]
    · exact div_nonpos_of_nonpos_of_nonneg h2 hr2.le
    · rw [PDE.Parabolic.Rescale.timeMap_apply]; field_simp; ring

/-- The parabolic rescaling maps `Q_s` onto `Q_{r s}`. -/
private theorem cylMap_image_parabolicCylinder {d : ℕ} {r : ℝ} (hr : 0 < r) {s : ℝ}
    (hs : 0 < s) :
    PDE.Parabolic.Rescale.cylMap (0 : Vec d) r 0 '' parabolicCylinder d s =
      parabolicCylinder d (r * s) := by
  have hrs : 0 < r * s := mul_pos hr hs
  unfold parabolicCylinder
  rw [PDE.Parabolic.Rescale.cylMap_image_prod, timeMap_image_Ioc_zero_caloricAffine hr,
    ← pdeBall_eq_caloricAffine 0 hs, ← pdeBall_eq_caloricAffine 0 hrs,
    PDE.Parabolic.Rescale.spaceMap_image_euclideanBall 0 0 hr s]
  simp [PDE.Parabolic.Rescale.spaceMap_apply]

/-- (8.33) with `k = 1` for the identity coefficient: one affine function approximates a weak
caloric function on `Q_r` at every inner scale `s ≤ r/2`, with error `C (s/r)²` times the
normalized `L²(Q_r)` norm. -/
theorem exists_affine_ae_caloric_identity_estimate (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ), 0 < r →
      ∀ (w : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc (-(r ^ 2)) 0)),
      PDE.IsParabolicWeakSolution (fun _ => (1 : PDE.Mat d)) (ball (0 : Vec d) r)
        (Ioc (-(r ^ 2)) 0) w →
      ∃ (c : ℝ) (L : Vec d →L[ℝ] ℝ), ∀ (s : ℝ), 0 < s → s ≤ r / 2 →
        ∀ᵐ p ∂(volume.restrict (parabolicCylinder d s)),
          |w.toFun p - (c + L p.1)| ≤
            C * (s / r) ^ 2 * scalarRms volume (parabolicCylinder d r) w.toFun := by
  obtain ⟨C, hC, hunit⟩ := exists_affine_ae_caloric_unit_estimate d
  have hV1 := volume_real_parabolicCylinder_pos (d := d) (r := 1) one_pos
  refine ⟨C * volume.real (parabolicCylinder d 1), mul_pos hC hV1, ?_⟩
  intro r hr w hw
  have hF := PDE.Parabolic.Rescale.cylMap_measurableEmbedding (0 : Vec d) hr 0
  have hI' : Ioc ((0 : ℝ) - r ^ 2) 0 ⊆ Ioc (-(r ^ 2)) 0 := by
    rw [zero_sub]
  -- the rescaled function on the unit cylinder
  set w' : PDE.ParH1Function (PDE.euclideanBall (0 : Vec d) r) (Ioc (-(r ^ 2)) 0) :=
    castParH1AlongSetEq (pdeBall_eq_caloricAffine 0 hr).symm w with hw'def
  have hw' : PDE.IsParabolicWeakSolution (fun _ => (1 : PDE.Mat d))
      (PDE.euclideanBall (0 : Vec d) r) (Ioc (-(r ^ 2)) 0) w' :=
    castParH1AlongSetEq_isWeakSolution _ _ w hw
  have hu1 := PDE.Parabolic.Rescale.isParabolicWeakSolution_rescale
    (fun _ => (1 : PDE.Mat d)) (0 : Vec d) hr 0 measurableSet_Ioc hI' w' hw'
  set u1 := PDE.Parabolic.Rescale.rescaleParH1 (0 : Vec d) hr 0 hI' w' with hu1def
  set u2 : PDE.ParH1Function (ball (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) :=
    castParH1AlongSetEq (pdeBall_eq_caloricAffine 0 one_pos) u1 with hu2def
  have hu2 : PDE.IsParabolicWeakSolution (fun _ => (1 : PDE.Mat d)) (ball (0 : Vec d) 1)
      (Ioc (-1 : ℝ) 0) u2 :=
    castParH1AlongSetEq_isWeakSolution _ _ u1 hu1
  have hu2fun : ∀ z, u2.toFun z =
      w.toFun (PDE.Parabolic.Rescale.cylMap (0 : Vec d) r 0 z) := by
    intro z
    rw [hu2def, castParH1AlongSetEq_toFun]
    show w'.toFun _ = _
    rw [hw'def, castParH1AlongSetEq_toFun]
  obtain ⟨c, L, hcL⟩ := hunit u2 hu2
  -- the integral on the unit cylinder
  have hw2 : MemLp w.toFun 2 (volume.restrict (parabolicCylinder d r)) := w.memL2
  have hQ : PDE.euclideanBall (0 : Vec d) r ×ˢ Ioc ((0 : ℝ) - r ^ 2) 0 =
      parabolicCylinder d r := by
    unfold parabolicCylinder
    rw [pdeBall_eq_caloricAffine 0 hr, zero_sub]
  have hint : ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |u2.toFun z| ≤
      volume.real (parabolicCylinder d 1) *
        scalarRms volume (parabolicCylinder d r) w.toFun := by
    have e1 : ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0 =
        PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0 := by
      rw [pdeBall_eq_caloricAffine 0 one_pos]
    have e2 : ∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |u2.toFun z| =
        ∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
          |w.toFun (PDE.Parabolic.Rescale.cylMap (0 : Vec d) r 0 z)| := by
      rw [e1]
      simp only [hu2fun]
    rw [e2]
    have := PDE.Parabolic.Rescale.integral_comp_of_map_eq_smul hF
      (PDE.Parabolic.Rescale.map_restrict_unitCylinder (0 : Vec d) hr 0)
      (fun y => |w.toFun y|)
    rw [this, hQ, ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg hr.le _)), smul_eq_mul]
    have hbound := setIntegral_abs_le_volume_mul_scalarRms hr hw2
    have hvol : volume.real (parabolicCylinder d r) =
        r ^ (d + 2) * volume.real (parabolicCylinder d 1) := by
      have := volume_real_parabolicCylinder_mul (d := d) (L := r) (r := 1) hr
      rwa [mul_one] at this
    rw [hvol] at hbound
    have hrp : 0 < r ^ (d + 2) := pow_pos hr _
    calc (r ^ (d + 2))⁻¹ * ∫ z in parabolicCylinder d r, |w.toFun z|
        ≤ (r ^ (d + 2))⁻¹ * (r ^ (d + 2) * volume.real (parabolicCylinder d 1) *
            scalarRms volume (parabolicCylinder d r) w.toFun) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.2 hrp.le)
      _ = _ := by field_simp
  refine ⟨c, (r⁻¹ : ℝ) • L, ?_⟩
  intro s' hs' hs'r
  obtain ⟨s, rfl⟩ : ∃ s, s' = r * s := ⟨s' / r, by field_simp⟩
  have hs : 0 < s := pos_of_mul_pos_right hs' hr.le
  have hs1 : s ≤ 1 / 2 := by
    have : r * s ≤ r * (1 / 2) := by linarith
    exact le_of_mul_le_mul_left this hr
  have hae := hcL s hs hs1
  have hdiv : r * s / r = s := by field_simp
  rw [hdiv]
  have hRnn : 0 ≤ scalarRms volume (parabolicCylinder d r) w.toFun := Real.sqrt_nonneg _
  have hbd : C * (∫ z in ball (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, |u2.toFun z|) * s ^ 2 ≤
      C * volume.real (parabolicCylinder d 1) * s ^ 2 *
        scalarRms volume (parabolicCylinder d r) w.toFun := by
    have h1 := mul_le_mul_of_nonneg_left hint hC.le
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg s)
    calc _ ≤ C * (volume.real (parabolicCylinder d 1) *
          scalarRms volume (parabolicCylinder d r) w.toFun) * s ^ 2 := h2
      _ = _ := by ring
  have h1 : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) s ×ˢ Ioc (-(s ^ 2)) 0)),
      |w.toFun (PDE.Parabolic.Rescale.cylMap (0 : Vec d) r 0 x) -
          (c + ((r⁻¹ : ℝ) • L) (PDE.Parabolic.Rescale.cylMap (0 : Vec d) r 0 x).1)| ≤
        C * volume.real (parabolicCylinder d 1) * s ^ 2 *
          scalarRms volume (parabolicCylinder d r) w.toFun := by
    filter_upwards [hae] with x hx
    refine le_trans (le_of_eq ?_) (hx.trans hbd)
    rw [← hu2fun]
    congr 3
    simp [PDE.Parabolic.Rescale.cylMap_apply, smul_apply, hr.ne']
  have h2 := (hF.ae_map_iff (μ := volume.restrict (ball (0 : Vec d) s ×ˢ Ioc (-(s ^ 2)) 0))
    (p := fun y => |w.toFun y - (c + ((r⁻¹ : ℝ) • L) y.1)| ≤
      C * volume.real (parabolicCylinder d 1) * s ^ 2 *
        scalarRms volume (parabolicCylinder d r) w.toFun)).mpr h1
  rw [PDE.Parabolic.Rescale.map_restrict_cylMap (0 : Vec d) hr 0,
    Measure.ae_ennreal_smul_measure_iff
      (PDE.Parabolic.Rescale.ofReal_inv_pow_ne_zero hr _)] at h2
  have himg := cylMap_image_parabolicCylinder (d := d) hr hs
  unfold parabolicCylinder at himg
  rw [himg] at h2
  exact h2

end QSH
