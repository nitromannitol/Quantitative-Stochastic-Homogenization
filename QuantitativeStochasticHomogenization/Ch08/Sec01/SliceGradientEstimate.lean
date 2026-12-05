import QuantitativeStochasticHomogenization.Ch08.Sec01.TimeMollification
import EllipticRegularity.Parabolic.SliceEstimate.Result
import EllipticRegularity.Parabolic.Rescale.Affine

/-!
# Lemma 8.2 when the time derivative is in `H¹_par`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.1, Lemma 8.2. For a solution `u ∈ H¹_par(Q_r)` of `∂ₜu - ∇·(a∇u) = 0` in `Q_r`, with a
time-independent coefficient field `a`, whose weak time derivative `v` is itself in `H¹_par(Q_r)`,
`‖∇u(t, ·)‖_{L̲²(B_{3r/4})} ≤ C ‖∇u‖_{L̲²(Q_r)}` for almost every `t ∈ (-(3r/4)², 0]`, with `C(d, Λ)`
independent of `v` (`lemma_8_2_of_weakTimeDerivative`).

The proof applies the parabolic slice estimate of the elliptic regularity library
(`PDE.Parabolic.slice_estimate`) on the unit cylinder, for the rescaled functions
`ũ(y, s) = u(r y, r² s)` and `ṽ(y, s) = r² v(r y, r² s)`, with a cutoff equal to one on
`B_{3/4} × [-9/16, 0]`, and undoes the scaling: the volume-normalized norms make every power of `r`
cancel.

* `unitSliceCutoff`: the cutoff of the unit cylinder;
* `slice_estimate_unit_cutoff`: the unit-cylinder estimate for the energy density `|∇u|²`;
* `isParabolicWeakSolution_of_isParabolicSolution`, `isParabolicCoeff_coefficientField`: bridges from
  the repository notions to the library notions;
* `scaleParH1`: a constant multiple of an energy function;
* `isWeakTimeDerivative_rescale`: the rescaled time derivative is the weak time derivative of the
  rescaled function.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The time profile of the cutoff of the unit cylinder: `0` for `t ≤ -7/8`, `1` for `t ≥ -9/16`. -/
def sliceTimeCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition ((t + 7 / 8) / (5 / 16))

theorem sliceTimeCutoff_contDiff : ContDiff ℝ 1 sliceTimeCutoff :=
  (Real.smoothTransition.contDiff (n := 1)).comp
    ((contDiff_id.add contDiff_const).div_const _)

theorem sliceTimeCutoff_eq_zero {t : ℝ} (ht : t ≤ -7 / 8) : sliceTimeCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num))

theorem sliceTimeCutoff_eq_one {t : ℝ} (ht : -9 / 16 ≤ t) : sliceTimeCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)

/-- The spatial profile of the cutoff of the unit cylinder: `1` on `B_{3/4}`, supported in `B_{7/8}`. -/
def sliceSpaceCutoff :
    PDE.QuantitativeSmoothCutoff (PDE.euclideanBall (0 : Vec d) (3 / 4))
      (PDE.euclideanBall (0 : Vec d) (7 / 8)) (32 / (7 / 8 - 3 / 4)) :=
  PDE.quantitativeBallCutoff (0 : Vec d) (by norm_num) (by norm_num)

/-- The cutoff of the unit cylinder, `φ(x, t) = θ(t) ζ(x)`: it is `1` on `B_{3/4} × [-9/16, 0]` and
vanishes on the unit cylinder outside `B_{7/8} × [-7/8, 0]`. -/
def unitSliceCutoff : PDE.ParCutoff (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) where
  toFun := fun w => sliceTimeCutoff w.2 * (sliceSpaceCutoff (d := d)).toFun w.1
  contDiff := PDE.Parabolic.WeakSlice.contDiff_prod sliceTimeCutoff_contDiff
    ((sliceSpaceCutoff (d := d)).smooth.of_le (by exact_mod_cast le_top))
  compact_support := by
    refine ⟨tsupport (sliceSpaceCutoff (d := d)).toFun ×ˢ Icc (-7 / 8) 0,
      (sliceSpaceCutoff (d := d)).hasCompactSupport.isCompact.prod isCompact_Icc,
      prod_mono ((sliceSpaceCutoff (d := d)).tsupport_subset.trans
        (PDE.euclideanBall_mono (by norm_num) (by norm_num)))
        fun t ht => ⟨by linarith [ht.1], ht.2⟩, ?_⟩
    rintro ⟨x, t⟩ ⟨_, htI⟩ hn
    by_cases hx : x ∈ tsupport (sliceSpaceCutoff (d := d)).toFun
    · have ht : t < -7 / 8 := by
        by_contra h
        exact hn ⟨hx, not_lt.mp h, htI.2⟩
      simp only
      rw [sliceTimeCutoff_eq_zero ht.le, zero_mul]
    · simp only
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

theorem unitSliceCutoff_apply (z : Vec d × ℝ) :
    (unitSliceCutoff (d := d)).toFun z =
      sliceTimeCutoff z.2 * (sliceSpaceCutoff (d := d)).toFun z.1 := rfl

theorem abs_unitSliceCutoff_le (z : Vec d × ℝ) : |(unitSliceCutoff (d := d)).toFun z| ≤ 1 := by
  have h0 : 0 ≤ sliceTimeCutoff z.2 := Real.smoothTransition.nonneg _
  have h1 : sliceTimeCutoff z.2 ≤ 1 := Real.smoothTransition.le_one _
  rw [unitSliceCutoff_apply, abs_mul, abs_of_nonneg h0,
    abs_of_nonneg ((sliceSpaceCutoff (d := d)).nonneg z.1)]
  exact (mul_le_of_le_one_left ((sliceSpaceCutoff (d := d)).nonneg z.1) h1).trans
    ((sliceSpaceCutoff (d := d)).le_one z.1)

theorem unitSliceCutoff_eq_one {x : Vec d} (hx : x ∈ PDE.euclideanBall (0 : Vec d) (3 / 4))
    {t : ℝ} (ht : -9 / 16 ≤ t) : (unitSliceCutoff (d := d)).toFun (x, t) = 1 := by
  rw [unitSliceCutoff_apply, sliceTimeCutoff_eq_one ht, one_mul]
  exact (sliceSpaceCutoff (d := d)).eq_one_on_inner x hx

/-- The two essential suprema of the derivatives of the cutoff in the slice estimate are finite. -/
theorem essSup_unitSliceCutoff_lt_top :
    eLpNormEssSup (fun z => PDE.parTimeDeriv (unitSliceCutoff (d := d)).toFun z)
        (volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) < ⊤ ∧
      eLpNormEssSup (fun z => Real.sqrt (PDE.vecNormSq
          (PDE.parSpaceGrad (unitSliceCutoff (d := d)).toFun z)))
        (volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) < ⊤ := by
  obtain ⟨C, hC0, hC⟩ := PDE.ParabCaccioppoli.exists_bound
    (PDE.isOpen_euclideanBall (0 : Vec d) 1) (unitSliceCutoff (d := d))
  refine ⟨PDE.Parabolic.essSup_lt_top_of_bound (C := C) fun z hz =>
    PDE.ParabCaccioppoli.abs_parTimeDeriv_le _ z C (hC z hz).2,
    PDE.Parabolic.essSup_lt_top_of_bound (C := Real.sqrt (d * C ^ 2)) fun z hz => ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (PDE.ParabCaccioppoli.vecNormSq_parSpaceGrad_le _ z C (hC z hz).2)

/-- The constant of the parabolic slice estimate for the cutoff `unitSliceCutoff`. -/
def unitSliceConst (d : ℕ) (Λ : ℝ) : ℝ≥0∞ :=
  7 * ENNReal.ofReal (Λ / 1) *
    (4 * eLpNormEssSup (fun z => PDE.parTimeDeriv (unitSliceCutoff (d := d)).toFun z)
        (volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) +
      16 * ENNReal.ofReal Λ *
        eLpNormEssSup (fun z => Real.sqrt (PDE.vecNormSq
            (PDE.parSpaceGrad (unitSliceCutoff (d := d)).toFun z)))
          (volume.restrict (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0)) ^ 2)

theorem unitSliceConst_ne_top (Λ : ℝ) : unitSliceConst d Λ ≠ ⊤ := by
  obtain ⟨h1, h2⟩ := essSup_unitSliceCutoff_lt_top (d := d)
  unfold unitSliceConst
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
    (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) h1.ne, ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) (ENNReal.pow_ne_top h2.ne)⟩)

private theorem ofReal_integral_le_lintegral_ofReal_of_ae_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : 0 ≤ᵐ[μ] f) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  by_cases hi : Integrable f μ
  · exact (ofReal_integral_eq_lintegral_ofReal hi hf).le
  · rw [integral_undef hi]
    simp

/-- **The slice estimate on the unit cylinder.** There is a constant `K` such that for every
time-independent coefficient `a₀` which is `(1, Λ)`-elliptic on the unit cylinder and satisfies the
pointwise upper bound `ξ · a₀ ξ ≤ Λ |ξ|²`, every weak solution `u` of `∂ₜu - ∇·(a₀∇u) = 0` on the
unit cylinder whose weak time derivative `v` is in `H¹_par`, and almost every `s ∈ (-9/16, 0]`,
`∫_{B_{3/4}} |∇u(y, s)|² dy ≤ K ∫_{Q_1} |∇u|²`. -/
theorem slice_estimate_unit_cutoff (Λ : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a₀ : Vec d → PDE.Mat d,
      PDE.IsParabolicCoeff 1 Λ (fun z : Vec d × ℝ => a₀ z.1)
        (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) →
      (∀ x ξ : Vec d, PDE.vecDot ξ (PDE.matVecMul (a₀ x) ξ) ≤ Λ * PDE.vecNormSq ξ) →
      ∀ u v : PDE.ParH1Function (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0),
      PDE.IsParabolicWeakSolution (fun z : Vec d × ℝ => a₀ z.1) (PDE.euclideanBall (0 : Vec d) 1)
        (Ioc (-1 : ℝ) 0) u →
      IsWeakTimeDerivative (PDE.euclideanBall (0 : Vec d) 1) (Ioc (-1 : ℝ) 0) u v →
        ∀ᵐ s ∂(volume.restrict (Ioc (-(9 / 16)) (0 : ℝ))),
          ∫ y in PDE.euclideanBall (0 : Vec d) (3 / 4), PDE.vecNormSq (u.grad (y, s)) ≤
            K * ∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
              PDE.vecNormSq (u.grad z) := by
  refine ⟨max ((unitSliceConst d Λ).toReal * Λ) 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro a₀ ha hup u v hu hv
  obtain ⟨-, hΛ1⟩ := PDE.Parabolic.Slice.lam_facts ha
  have hΛ0 : 0 ≤ Λ := by linarith
  obtain ⟨-, hae⟩ := PDE.Parabolic.slice_estimate d 1 Λ a₀ ha u hu v hv unitSliceCutoff
    (fun z _ => abs_unitSliceCutoff_le z)
  have hB34 : PDE.euclideanBall (0 : Vec d) (3 / 4) ⊆ PDE.euclideanBall (0 : Vec d) 1 :=
    PDE.euclideanBall_mono (by norm_num) (by norm_num)
  have hB34m : MeasurableSet (PDE.euclideanBall (0 : Vec d) (3 / 4)) :=
    (PDE.isOpen_euclideanBall _ _).measurableSet
  have hsub : Ioc (-(9 / 16)) (0 : ℝ) ⊆ Ioc (-1 : ℝ) 0 := Ioc_subset_Ioc_left (by norm_num)
  have hgint : IntegrableOn (fun z => PDE.vecNormSq (u.grad z))
      (PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) := by
    unfold PDE.vecNormSq PDE.vecDot
    exact integrable_finsetSum _ fun i _ => (u.gradMemL2 i).integrable_mul (u.gradMemL2 i)
  have hup' : ∀ (x : Vec d) (g : Vec d),
      PDE.vecDot g (PDE.matVecMul (PDE.symmPart (a₀ x)) g) ≤ Λ * PDE.vecNormSq g := by
    intro x g
    rw [PDE.vecDot_symmPart_matVecMul]
    exact hup x g
  have hMtop := unitSliceConst_ne_top (d := d) Λ
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae,
    ae_restrict_mem (measurableSet_Ioc (a := -(9 / 16)) (b := (0 : ℝ)))] with s hs hsm
  have hI0 : 0 ≤ ∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
      PDE.vecNormSq (u.grad z) := integral_nonneg fun z => PDE.vecNormSq_nonneg _
  -- lower bound of the left-hand side
  have hL : ∫⁻ x in PDE.euclideanBall (0 : Vec d) (3 / 4),
        ENNReal.ofReal (PDE.vecNormSq (u.grad (x, s))) ≤
      ∫⁻ x in PDE.euclideanBall (0 : Vec d) 1,
        ENNReal.ofReal ((unitSliceCutoff (d := d)).toFun (x, s) ^ 4 *
          PDE.vecDot (u.grad (x, s)) (PDE.matVecMul (PDE.symmPart (a₀ x)) (u.grad (x, s)))) := by
    refine le_trans (lintegral_mono_ae ?_) (lintegral_mono_set hB34)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hB34
      (PDE.Parabolic.Slice.ae_elliptic_space ha), ae_restrict_mem hB34m] with x hx hxm
    refine ENNReal.ofReal_le_ofReal ?_
    rw [unitSliceCutoff_eq_one hxm (by linarith [hsm.1])]
    have := PDE.Parabolic.Slice.lam_mul_vecNormSq_le_qf hx (u.grad (x, s))
    simpa [PDE.Parabolic.Slice.qf] using this
  -- upper bound of the right-hand side
  have hR : ∫⁻ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0 ∩
        {z | (unitSliceCutoff (d := d)).toFun z ≠ 0},
        ENNReal.ofReal (PDE.vecDot (u.grad z)
          (PDE.matVecMul (PDE.symmPart (a₀ z.1)) (u.grad z))) ≤
      ENNReal.ofReal Λ * ENNReal.ofReal (∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
        PDE.vecNormSq (u.grad z)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hgint
      (Eventually.of_forall fun z => PDE.vecNormSq_nonneg _), ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    refine le_trans (lintegral_mono_set inter_subset_left) (lintegral_mono fun z => ?_)
    rw [← ENNReal.ofReal_mul hΛ0]
    exact ENNReal.ofReal_le_ofReal (hup' z.1 (u.grad z))
  have hS : ENNReal.ofReal (∫ y in PDE.euclideanBall (0 : Vec d) (3 / 4),
        PDE.vecNormSq (u.grad (y, s))) ≤
      ENNReal.ofReal ((unitSliceConst d Λ).toReal * Λ *
        ∫ z in PDE.euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0, PDE.vecNormSq (u.grad z)) := by
    refine (ofReal_integral_le_lintegral_ofReal_of_ae_nonneg
      (Eventually.of_forall fun y => PDE.vecNormSq_nonneg _)).trans (hL.trans (hs.trans ?_))
    show unitSliceConst d Λ * _ ≤ _
    refine (mul_le_mul_of_nonneg_left hR zero_le).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg hΛ0),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hMtop, mul_assoc]
  have hS' := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg hΛ0) hI0)).1 hS
  exact hS'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hI0)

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
        dot ((a z.1).mulVec (u.grad z) + (fun _ => (0 : Vec d)) z) (PDE.parSpaceGrad φ.toFun z) := by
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

/-- **Lemma 8.2 when `∂ₜu ∈ H¹_par`.** There is `C(d, Λ)` such that for every `r > 0`, every
solution `u ∈ H¹_par(Q_r)` of `∂ₜu - ∇·(a∇u) = 0` in `Q_r` whose weak time derivative `v` is in
`H¹_par(Q_r)`, `‖∇u(t, ·)‖_{L̲²(B_{3r/4})} ≤ C ‖∇u‖_{L̲²(Q_r)}` for almost every
`t ∈ (-(3r/4)², 0]`. The constant does not depend on `v`. -/
theorem lemma_8_2_of_weakTimeDerivative {Λ : ℝ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (r : ℝ), 0 < r →
      ∀ u v : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc (-r ^ 2) 0),
        IsParabolicSolution a (ball 0 r) (Ioc (-r ^ 2) 0) u (fun _ => 0) →
        IsWeakTimeDerivative (ball (0 : Vec d) r) (Ioc (-r ^ 2) 0) u v →
          ∀ᵐ t ∂(volume.restrict (Ioc (-(3 * r / 4) ^ 2) (0 : ℝ))),
            vectorRms volume (ball (0 : Vec d) (3 * r / 4)) (fun x => u.grad (x, t)) ≤
              C * vectorRms volume (parabolicCylinder d r) u.grad := by
  obtain ⟨K, hK, hcore⟩ := slice_estimate_unit_cutoff (d := d) (max Λ 1)
  refine ⟨Real.sqrt (K * (4 / 3) ^ d), Real.sqrt_pos.2 (by positivity), ?_⟩
  intro a r hr
  rw [ball_eq_euclideanBall 0 hr]
  intro u v hu hv
  have hI := Ioc_zero_sub_subset r
  have hu' := isParabolicWeakSolution_of_isParabolicSolution a hu
  have hres := PDE.Parabolic.Rescale.isParabolicWeakSolution_rescale
    (fun z : Vec d × ℝ => a z.1) 0 hr 0 measurableSet_Ioc hI u hu'
  have hcoef := PDE.Parabolic.Rescale.isParabolicCoeff_rescale (fun z : Vec d × ℝ => a z.1) 0 hr 0
    hI (isParabolicCoeff_coefficientField a _ _)
  have hs := hcore (fun y => a (0 + r • y)) hcoef
    (fun x ξ => vecDot_matVecMul_coefficientField_le a _ ξ) _ _ hres
    (isWeakTimeDerivative_rescale hr hv)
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

end Rescaling

end QSH
