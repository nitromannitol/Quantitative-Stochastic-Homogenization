import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331MeyersDomainDensity
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallScaling
import QuantitativeStochasticHomogenization.Ch11.Sec05.Rescaling
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleIdentity
import QuantitativeStochasticHomogenization.AppC.GlobalMeyers

/-!
# Lemma 3.31: Theorem C.7 on `B_t ∩ U`, uniform in `t`

Filled gap (L331-unif), Armstrong–Kuusi–Mourrat Section 3.5, Lemma 3.31 (pp. 111–112), piece
`g4` of the boundary Meyers estimate (`BoundaryMeyersStatement`, ROUTE A).

`theorem_C_7_of_boundaryDensity_uniform` fixes the radius `R` and the volume `v` before the domain.
It is applied on `D'_t = t⁻¹(B_t ∩ U) ⊆ B_1`, which has boundary density `(1/64)^d` up to the
scale `2` and volume `≥ |B_{1/8}|` (`exists_hasBoundaryDensity_ball_inter`), to the rescaled data
`t⁻¹u(t·)`, `t⁻¹w(t·)`, `g(t·)`, `G(t·)`, `t f(t·)`, `F(t·)` and coefficients `a(t·)`. The
normalized `L^s` norms are invariant (`eLpMeanNormOn_comp_smul`), and so is the normalized
`W^{-1,s}` norm of `f + ∇·F` (`negativeSobolevOneNorm_preimage_smul_le`: a test `ψ` on `D'_t`
corresponds to the test `tψ(·/t)` on `B_t ∩ U`, with the same normalized `W^{1,s'}` norm). So
(C.15) holds on `B_t ∩ U` with `δ(d, Λ)` and `C(d, Λ)`, for every `t ≤ T(U)`
(`theorem_C_7_ball_inter_uniform`).
-/

open MeasureTheory Set Filter
open scoped ENNReal Pointwise

noncomputable section

namespace QSH

variable {d : ℕ}

namespace Lemma331MeyersDomain

/-- `t • {y | t y ∈ S} = S`. -/
theorem smul_preimage_smul {t : ℝ} (ht : 0 < t) (S : Set (Vec d)) :
    t • {y : Vec d | t • y ∈ S} = S := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  change t • t⁻¹ • x ∈ S ↔ _
  rw [smul_inv_smul₀ ht.ne']

/-- `|{y | t y ∈ S}| = t^{-d} |S|`. -/
theorem measureReal_preimage_smul {t : ℝ} (ht : 0 < t) (S : Set (Vec d)) :
    volume.real {y : Vec d | t • y ∈ S} = (t ^ d)⁻¹ * volume.real S := by
  have h := Measure.addHaar_preimage_smul (volume : Measure (Vec d)) ht.ne' S
  rw [Module.finrank_fin_fun, abs_inv, abs_of_pos (pow_pos ht d)] at h
  change (volume ((fun y : Vec d => t • y) ⁻¹' S)).toReal = _
  rw [h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- `t y ∈ B_{tr}(tz)` iff `y ∈ B_r(z)`. -/
theorem smul_mem_ball_iff {t : ℝ} (ht : 0 < t) {y z : Vec d} {r : ℝ} :
    t • y ∈ ball (t • z) (t * r) ↔ y ∈ ball z r := by
  change euclideanNorm (t • y - t • z) < t * r ↔ euclideanNorm (y - z) < r
  rw [← smul_sub, euclideanNorm_smul, abs_of_pos ht]
  exact ⟨fun h => lt_of_mul_lt_mul_left h ht.le, fun h => mul_lt_mul_of_pos_left h ht⟩

/-- **Boundary density under dilation**: if `S` has boundary density `c` up to `t R`, then
`{y | t y ∈ S}` has boundary density `c` up to `R`. -/
theorem hasBoundaryDensity_preimage_smul {S : Set (Vec d)} {c R t : ℝ} (ht : 0 < t)
    (h : HasBoundaryDensity S c (t * R)) : HasBoundaryDensity {y : Vec d | t • y ∈ S} c R := by
  intro z hz r hr hrR
  have hz' : t • z ∈ frontier S := by
    have := (Homeomorph.smulOfNeZero t ht.ne').preimage_frontier S
    have hz2 : z ∈ frontier ((Homeomorph.smulOfNeZero t ht.ne') ⁻¹' S) := hz
    rw [← this] at hz2
    exact hz2
  obtain ⟨h1, h2⟩ := h (t • z) hz' (t * r) (by positivity) (mul_le_mul_of_nonneg_left hrR ht.le)
  have e1 : ball z r = {y : Vec d | t • y ∈ ball (t • z) (t * r)} := by
    ext y; exact (smul_mem_ball_iff ht).symm
  have e2 : ball z r ∩ {y : Vec d | t • y ∈ S} =
      {y : Vec d | t • y ∈ ball (t • z) (t * r) ∩ S} := by
    ext y; exact and_congr_left' (smul_mem_ball_iff ht).symm
  have e3 : ball z r \ {y : Vec d | t • y ∈ S} =
      {y : Vec d | t • y ∈ ball (t • z) (t * r) \ S} := by
    ext y; exact and_congr_left' (smul_mem_ball_iff ht).symm
  have hti : 0 < (t ^ d)⁻¹ := by positivity
  rw [e2, e3, e1, measureReal_preimage_smul ht, measureReal_preimage_smul ht,
    measureReal_preimage_smul ht]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 hti.le]
  · nlinarith [mul_le_mul_of_nonneg_left h2 hti.le]

/-- `⨍_S h(t ·) = ⨍_{tS} h`. -/
theorem setAverage_comp_smul {t : ℝ} (ht : 0 < t) (S : Set (Vec d)) (h : Vec d → ℝ) :
    ⨍ y in S, h (t • y) = ⨍ x in t • S, h x := by
  have hv : volume.real (t • S) = t ^ d * volume.real S := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_smul, Module.finrank_fin_fun,
      ENNReal.toReal_mul, abs_of_pos (pow_pos ht d), ENNReal.toReal_ofReal (by positivity)]
  rw [setAverage_eq, setAverage_eq, Measure.setIntegral_comp_smul_of_pos (μ := volume) h S ht,
    Module.finrank_fin_fun, hv, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_inv]
  ring

/-- **The normalized `W^{-1,q}` norm under dilation**: for `t > 0`,
`‖t f(t·) + ∇·F(t·)‖_{W̲^{-1,q}({y | ty ∈ D})} ≤ ‖f + ∇·F‖_{W̲^{-1,q}(D)}`. A test `ψ` on the
dilated domain gives the test `tψ(·/t)` on `D` with the same normalized `W^{1,q'}` norm and the
same normalized pairing. -/
theorem negativeSobolevOneNorm_preimage_smul_le (hd : 0 < d) {t : ℝ} (ht : 0 < t) (q : ℝ)
    (D : Set (Vec d)) (f : Vec d → ℝ) (F : Vec d → Vec d) :
    negativeSobolevOneNorm q {y : Vec d | t • y ∈ D} (fun y => t * f (t • y)) (fun y => F (t • y))
      ≤ negativeSobolevOneNorm q D f F := by
  set D' := {y : Vec d | t • y ∈ D} with hD'
  have hDD : t • D' = D := smul_preimage_smul ht D
  have hD'D : t⁻¹ • D = D' := by rw [← hDD, inv_smul_smul₀ ht.ne']
  have hti : 0 < t⁻¹ := inv_pos.2 ht
  refine iSup_le fun ⟨ψ, hψ, hψ1⟩ => ?_
  set φ : Vec d → ℝ := fun z => t⁻¹⁻¹ * ψ (t⁻¹ • z) with hφdef
  have hψd : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hφ : IsSpatialTest D φ := IsSpatialTest.comp_smul_inv hti (by rw [hD'D]; exact hψ)
  have hgrad : ∀ x, gradient φ x = gradient ψ (t⁻¹ • x) := gradient_inv_mul_comp_smul hti hψd
  -- the normalized `W^{1,q'}` norms agree
  have hnorm : sobolevOneTestNorm (ENNReal.ofReal (q / (q - 1))) D φ =
      sobolevOneTestNorm (ENNReal.ofReal (q / (q - 1))) D' ψ := by
    unfold sobolevOneTestNorm
    have hder : ∀ i, PDE.eLpMeanNormOn D (ENNReal.ofReal (q / (q - 1)))
        (coordinateDerivative i φ) = PDE.eLpMeanNormOn D' (ENNReal.ofReal (q / (q - 1)))
        (coordinateDerivative i ψ) := fun i => by
      have e : coordinateDerivative i φ = fun x => coordinateDerivative i ψ (t⁻¹ • x) :=
        funext fun x => congrFun (hgrad x) i
      rw [e, eLpMeanNormOn_comp_smul hti, hD'D]
      exact ((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
    have hval : PDE.eLpMeanNormOn D (ENNReal.ofReal (q / (q - 1))) φ =
        ENNReal.ofReal t * PDE.eLpMeanNormOn D' (ENNReal.ofReal (q / (q - 1))) ψ := by
      change eLpNorm (t⁻¹⁻¹ • fun z => ψ (t⁻¹ • z)) _ _ = _
      rw [eLpNorm_const_smul, inv_inv, Real.enorm_eq_ofReal ht.le]
      congr 1
      rw [← hD'D]
      exact eLpMeanNormOn_comp_smul hti D _ hψ.1.continuous.aestronglyMeasurable
    have hvol : (volume D).toReal = t ^ d * (volume D').toReal := by
      rw [← hDD, Measure.addHaar_smul, Module.finrank_fin_fun, ENNReal.toReal_mul,
        abs_of_pos (pow_pos ht d), ENNReal.toReal_ofReal (by positivity)]
    have hpow : (volume D).toReal ^ (-(1 : ℝ) / d) =
        t⁻¹ * (volume D').toReal ^ (-(1 : ℝ) / d) := by
      have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      rw [hvol, Real.mul_rpow (by positivity) ENNReal.toReal_nonneg, ← Real.rpow_natCast,
        ← Real.rpow_mul ht.le, show (d : ℝ) * (-(1 : ℝ) / d) = -1 by field_simp,
        Real.rpow_neg_one]
    simp only [hder, hval, hpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.le]
    congr 1
    rw [mul_mul_mul_comm, inv_mul_cancel₀ ht.ne', one_mul]
  -- the pairings agree
  have hpair : distributionPairing D' (fun y => t * f (t • y)) (fun y => F (t • y)) ψ =
      distributionPairing D f F φ := by
    unfold distributionPairing
    rw [← hDD, ← setAverage_comp_smul ht D']
    congr 1
    funext y
    rw [hgrad, inv_smul_smul₀ ht.ne']
    simp only [hφdef, inv_smul_smul₀ ht.ne', inv_inv]
    ring
  refine le_iSup_of_le (⟨φ, hφ, hnorm.trans_le hψ1⟩ : {ψ : Vec d → ℝ // IsSpatialTest D ψ ∧
    sobolevOneTestNorm (ENNReal.ofReal (q / (q - 1))) D ψ ≤ 1}) ?_
  rw [hpair]

/-- **Weak divergence under dilation**: `∇·X = h` weakly in `S` gives
`∇·X(t·) = t h(t·)` weakly in `{y | t y ∈ S}`. -/
theorem hasWeakDivergence_preimage_smul {S : Set (Vec d)} {X : Vec d → Vec d} {h : Vec d → ℝ}
    {t : ℝ} (ht : 0 < t) (H : HasWeakDivergence S X h) :
    HasWeakDivergence {y : Vec d | t • y ∈ S} (fun y => X (t • y)) (fun y => t * h (t • y)) := by
  refine ⟨fun i => LocallyIntegrableOn.comp_smul_preimage ht (H.1 i),
    (LocallyIntegrableOn.comp_smul_preimage ht H.2.1).smul t, fun φ hφl => ?_⟩
  obtain ⟨hφ, hcs, hsupp⟩ := hφl
  have ht0 : t ≠ 0 := ht.ne'
  have hmap : ∀ x ∈ {y : Vec d | t • y ∈ S}, t • x + 0 ∈ S := fun x hx => by simpa using hx
  set ψ : Vec d → ℝ := fun x' => φ (t⁻¹ • (x' - 0)) with hψdef
  have hψ : IsSpatialTest S ψ := isSpatialTest_comp_affineInv ht0 0 hmap hφ hcs hsupp
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hψgrad : ∀ x', gradient ψ x' = t⁻¹ • gradient φ (t⁻¹ • (x' - 0)) := fun x' => by
    funext i
    simp only [gradient, Pi.smul_apply, smul_eq_mul]
    exact fderiv_comp_affineInv_apply hdiff t 0 x' _
  have hgrad : ∀ y, gradient φ y = t • gradient ψ (t • y) := fun y => by
    rw [hψgrad, sub_zero, inv_smul_smul₀ ht0, smul_smul, mul_inv_cancel₀ ht0, one_smul]
  have hψφ : ∀ y, ψ (t • y) = φ y := fun y => by simp [hψdef, inv_smul_smul₀ ht0]
  have hmain := H.2.2 ψ hψ
  have hz1 : ∀ x, x ∉ tsupport ψ → dot (X x) (gradient ψ x) = 0 := fun x hx => by
    unfold dot gradient
    exact Finset.sum_eq_zero fun k _ => by
      rw [coordinateDerivative_eq_zero_of_notMem_tsupport hx k, mul_zero]
  have hz2 : ∀ x, x ∉ tsupport ψ → h x * ψ x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  rw [setIntegral_eq_integral_of_tsupport hψ.2.2 hz1,
    setIntegral_eq_integral_of_tsupport hψ.2.2 hz2] at hmain
  have hz3 : ∀ x, x ∉ tsupport φ → dot (X (t • x)) (gradient φ x) = 0 := fun x hx => by
    unfold dot gradient
    exact Finset.sum_eq_zero fun k _ => by
      rw [coordinateDerivative_eq_zero_of_notMem_tsupport hx k, mul_zero]
  have hz4 : ∀ x, x ∉ tsupport φ → t * h (t • x) * φ x = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  show ∫ x in {y : Vec d | t • y ∈ S}, dot (X (t • x)) (gradient φ x) =
    -∫ x in {y : Vec d | t • y ∈ S}, t * h (t • x) * φ x
  rw [setIntegral_eq_integral_of_tsupport hsupp hz3, setIntegral_eq_integral_of_tsupport hsupp hz4]
  have e1 : ∫ x, dot (X (t • x)) (gradient φ x) =
      |t ^ d|⁻¹ * (t * ∫ x, dot (X x) (gradient ψ x)) := by
    rw [← integral_const_mul, ← integral_comp_smul_add _ t 0]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [add_zero, hgrad, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∫ x, t * h (t • x) * φ x = |t ^ d|⁻¹ * (t * ∫ x, h x * ψ x) := by
    rw [← integral_const_mul, ← integral_comp_smul_add _ t 0]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [add_zero, hψφ]
    ring
  rw [e1, e2, hmain]
  ring

end Lemma331MeyersDomain

open Lemma331MeyersDomain

/-- Filled gap (L331-unif): **Theorem C.7 on `B_t ∩ U` from the boundary density** (the
scaling step of `theorem_C_7_ball_inter_uniform`). For `d ≥ 2` there are `δ(d, Λ) > 0` and
`C(d, Λ)` such that for every open `U` and `T` with: `B_t ∩ U` has boundary density `(1/64)^d`
up to the scale `2t` and `|B_{t/8}| ≤ |B_t ∩ U|` for `t ∈ (0, T]`, (C.15) holds on
`D = B_t ∩ U` with these `δ, C` for `t ∈ (0, T]`. -/
theorem theorem_C_7_ball_inter_of_density (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Set (Vec d)} {T : ℝ}, IsOpen U →
      (∀ t : ℝ, 0 < t → t ≤ T →
        HasBoundaryDensity (ball 0 t ∩ U) ((1 / 64 : ℝ) ^ d) (2 * t) ∧
        volume.real (ball (0 : Vec d) (t / 8)) ≤ volume.real (ball 0 t ∩ U)) →
      ∀ t : ℝ, 0 < t → t ≤ T →
      ∀ p : ℝ, 2 < p → ∀ (a : CoefficientField d Λ)
        (u w : Vec d → ℝ) (g G : Vec d → Vec d) (f : Vec d → ℝ) (F : Vec d → Vec d),
        IsW1p (ball 0 t ∩ U) (ENNReal.ofReal p) w G →
        H01 (ball 0 t ∩ U) (fun x => u x - w x) (fun x => g x - G x) →
        MemLp f 2 (volume.restrict (ball 0 t ∩ U)) →
        (∀ i, MemLp (fun x => F x i) 2 (volume.restrict (ball 0 t ∩ U))) →
        negativeSobolevOneNorm p (ball 0 t ∩ U) f F ≠ ⊤ →
        HasWeakDivergence (ball 0 t ∩ U) (fun x => (a x).mulVec (g x) + F x) (fun x => -f x) →
        PDE.eLpMeanNormOn (ball 0 t ∩ U) (ENNReal.ofReal (min (2 + δ) p))
            (fun x => euclideanNorm (g x)) ≤
          ENNReal.ofReal C * (PDE.eLpMeanNormOn (ball 0 t ∩ U) (ENNReal.ofReal (min (2 + δ) p))
              (fun x => euclideanNorm (G x)) +
            negativeSobolevOneNorm (min (2 + δ) p) (ball 0 t ∩ U) f F) := by
  have hd0 : 0 < d := by omega
  obtain ⟨δ, hδ, h7⟩ := theorem_C_7_of_boundaryDensity_uniform (d := d) hd hΛ
    (c := (1 / 64 : ℝ) ^ d) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hv : 0 < volume.real (ball (0 : Vec d) (1 / 8)) := by
    refine ENNReal.toReal_pos ((isOpen_ball 0 _).measure_ne_zero volume ⟨0, ?_⟩)
      (volume_ball_ne_top' 0 _)
    change euclideanNorm ((0 : Vec d) - 0) < 1 / 8
    simp [euclideanNorm, euclideanSq, dot]
  obtain ⟨C, hC, hC7⟩ := h7 (R := 1) one_pos hv
  refine ⟨δ, hδ, C, hC, fun {U T} hUo hden t ht htT p hp a u w g G f F hw hu hf hF hfin hdiv =>
    ?_⟩
  obtain ⟨hD, hvol⟩ := hden t ht htT
  set D := ball (0 : Vec d) t ∩ U with hDdef
  set D' := {y : Vec d | t • y ∈ D} with hD'def
  have hDD : t • D' = D := smul_preimage_smul ht D
  have hDo : IsOpen D := (isOpen_ball 0 t).inter hUo
  have hD'o : IsOpen D' := hDo.preimage (continuous_const_smul t)
  have hD'1 : D' ⊆ ball 0 1 := fun y hy => by
    have h1 : t • y ∈ ball (t • (0 : Vec d)) (t * 1) := by
      rw [smul_zero, mul_one]; exact hy.1
    exact (smul_mem_ball_iff ht).1 h1
  have hD'v : volume.real (ball (0 : Vec d) (1 / 8)) ≤ volume.real D' := by
    rw [hD'def, measureReal_preimage_smul ht, volume_real_ball_eq_unit 0 (by norm_num)]
    rw [volume_real_ball_eq_unit 0 (by positivity)] at hvol
    have hti : 0 < (t ^ d)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_left hvol hti.le
    calc (1 / 8 : ℝ) ^ d * (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal
        = (t ^ d)⁻¹ * ((t / 8) ^ d * (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal) := by
          rw [div_pow, div_pow, one_pow]; field_simp
      _ ≤ _ := this
  have hD'den : HasBoundaryDensity D' ((1 / 64 : ℝ) ^ d) (2 * 1) :=
    hasBoundaryDensity_preimage_smul ht (by rwa [show t * (2 * 1) = 2 * t by ring])
  -- the rescaled data
  have hDfin : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr (ne_top_of_le_ne_top (volume_ball_ne_top' 0 t)
      (measure_mono inter_subset_left))
  have hp2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal hp.le
  set ã := rescaledCoefficientField a (inv_ne_zero ht.ne') with hãdef
  have hw' : IsW1p D' (ENNReal.ofReal p) (fun y => t⁻¹ * w (t • y)) (fun y => G (t • y)) :=
    ⟨(MemLp.comp_smul_preimage ht hw.1).const_mul _, MemLp.comp_smul_preimage ht hw.2.1,
      (H1.comp_smul_left ht ⟨hw.1.mono_exponent hp2, hw.2.1.mono_exponent hp2, hw.2.2⟩).2.2⟩
  have hu' : H01 D' (fun y => t⁻¹ * u (t • y) - t⁻¹ * w (t • y))
      (fun y => g (t • y) - G (t • y)) := by
    have e : (fun y => t⁻¹ * u (t • y) - t⁻¹ * w (t • y)) =
        fun y => t⁻¹ * (u (t • y) - w (t • y)) := funext fun y => by ring
    rw [e]
    exact H01.comp_smul_left ht hu
  have hdiv' := hasWeakDivergence_preimage_smul ht hdiv
  have hdiv'' : HasWeakDivergence D'
      (fun y => (ã y).mulVec (g (t • y)) + F (t • y)) (fun y => -(t * f (t • y))) := by
    have e1 : (fun y => (ã y).mulVec (g (t • y)) + F (t • y)) =
        fun y => (a (t • y)).mulVec (g (t • y)) + F (t • y) := funext fun y => by
      rw [hãdef, rescaledCoefficientField_apply, inv_inv]
    have e2 : (fun y => -(t * f (t • y))) = fun y => t * -f (t • y) := funext fun y => by ring
    rw [e1, e2]
    exact hdiv'
  have hfin' : negativeSobolevOneNorm p D' (fun y => t * f (t • y)) (fun y => F (t • y)) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (negativeSobolevOneNorm_preimage_smul_le hd0 ht p D f F)
  have key := hC7 D' hD'o hD'1 hD'v hD'den p hp ã (fun y => t⁻¹ * u (t • y))
    (fun y => t⁻¹ * w (t • y)) (fun y => g (t • y)) (fun y => G (t • y))
    (fun y => t * f (t • y)) (fun y => F (t • y)) hw' hu'
    ((MemLp.comp_smul_preimage ht hf).const_mul t) (fun i => MemLp.comp_smul_preimage ht (hF i))
    hfin' hdiv''
  -- back to `D`
  have hgm : AEStronglyMeasurable g (volume.restrict D) := by
    have h := hu.2.1.aestronglyMeasurable.add hw.2.1.aestronglyMeasurable
    have e : (fun x => g x - G x) + G = g := by funext x; simp
    exact e ▸ h
  have hn : ∀ {X : Vec d → Vec d}, AEStronglyMeasurable X (volume.restrict D) →
      PDE.eLpMeanNormOn D' (ENNReal.ofReal (min (2 + δ) p))
        (fun y => euclideanNorm (X (t • y))) =
      PDE.eLpMeanNormOn D (ENNReal.ofReal (min (2 + δ) p)) (fun x => euclideanNorm (X x)) :=
    fun {X} hX => by
      rw [← hDD]
      refine eLpMeanNormOn_comp_smul ht D' _ (f := fun x => euclideanNorm (X x)) ?_
      rw [hDD]
      have hc : Continuous fun x : Vec d => euclideanNorm x := by
        unfold euclideanNorm euclideanSq dot
        fun_prop
      exact (hc.comp_aestronglyMeasurable hX).smul_measure _
  beta_reduce at key
  rw [hn hgm, hn hw.2.1.aestronglyMeasurable] at key
  refine key.trans ?_
  gcongr
  exact negativeSobolevOneNorm_preimage_smul_le hd0 ht _ D f F

/-- Filled gap (L331-unif): **Theorem C.7 on `B_t ∩ U`, uniform in `t`** (ROUTE A of the
boundary Meyers estimate). For `d ≥ 2` there are `δ(d, Λ) > 0` and `C(d, Λ)` such that for every
`C^{1,γ}` domain `U` with `0 ∈ ∂U` there is `T > 0` with: for `t ∈ (0, T]` and `D = B_t ∩ U`,
(C.15) holds on `D` with these `δ, C`:
`‖g‖_{L̲^s(D)} ≤ C (‖G‖_{L̲^s(D)} + ‖f + ∇·F‖_{W̲^{-1,s}(D)})`, `s = min(2 + δ, p)`, whenever
`w ∈ W^{1,p}(D)` with gradient `G`, `u - w ∈ H¹₀(D)` with gradient `g - G`, and
`-∇·(a g + F) = f`. -/
theorem theorem_C_7_ball_inter_uniform (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ {γ : NNReal} {U : Set (Vec d)},
      IsCkAlphaDomain 1 γ U → (0 : Vec d) ∈ frontier U →
      ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, 0 < t → t ≤ T →
      ∀ p : ℝ, 2 < p → ∀ (a : CoefficientField d Λ)
        (u w : Vec d → ℝ) (g G : Vec d → Vec d) (f : Vec d → ℝ) (F : Vec d → Vec d),
        IsW1p (ball 0 t ∩ U) (ENNReal.ofReal p) w G →
        H01 (ball 0 t ∩ U) (fun x => u x - w x) (fun x => g x - G x) →
        MemLp f 2 (volume.restrict (ball 0 t ∩ U)) →
        (∀ i, MemLp (fun x => F x i) 2 (volume.restrict (ball 0 t ∩ U))) →
        negativeSobolevOneNorm p (ball 0 t ∩ U) f F ≠ ⊤ →
        HasWeakDivergence (ball 0 t ∩ U) (fun x => (a x).mulVec (g x) + F x) (fun x => -f x) →
        PDE.eLpMeanNormOn (ball 0 t ∩ U) (ENNReal.ofReal (min (2 + δ) p))
            (fun x => euclideanNorm (g x)) ≤
          ENNReal.ofReal C * (PDE.eLpMeanNormOn (ball 0 t ∩ U) (ENNReal.ofReal (min (2 + δ) p))
              (fun x => euclideanNorm (G x)) +
            negativeSobolevOneNorm (min (2 + δ) p) (ball 0 t ∩ U) f F) := by
  obtain ⟨δ, hδ, C, hC, h⟩ := theorem_C_7_ball_inter_of_density (d := d) hd hΛ
  refine ⟨δ, hδ, C, hC, fun {γ U} hU h0 => ?_⟩
  obtain ⟨T, hT, hden⟩ := exists_hasBoundaryDensity_ball_inter hU h0
  exact ⟨T, hT, h hU.1 hden⟩

end QSH
