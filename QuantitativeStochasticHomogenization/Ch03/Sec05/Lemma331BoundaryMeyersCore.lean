import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331BoundaryMeyersBounds
import QuantitativeStochasticHomogenization.AppB.TheoremB9
import QuantitativeStochasticHomogenization.AppB.TheoremB10

/-!
# Lemma 3.31: the cut-off Meyers estimate at one scale

Filled gap (L331-unif), Armstrong–Kuusi–Mourrat Section 3.5, Lemma 3.31 (AKM 7650-7688). At a
fixed scale `t`, on `D₁ = B_{15t/16} ∩ U` with `e = u - g̃`, `E = G - ∇g̃`, `|∇g̃| ≤ M`, and the
cut-off solution `v = φ e` with gradient `φ E + e ∇φ`: Theorem C.7 for `v` (hypothesis `h7`),
the `W̲^{-1,p}` bound of an `L²` source (hypothesis `hS`), the `L̲^p` bound of `e ∇φ` (hypothesis
`hg3`) and the Caccioppoli inequality for `e` (`caccioppoli_step`) give `local_estimate`:
`‖∇v‖_{L̲^p(D₁)} ≤ C₇ (C_s Λ 4096 (Z + M) + Λ M + Λ C_g 8192 (4096 Y + Z))`
where `‖e‖_{L̲²(D₁)} ≤ t Y` and `Z = C_cac (64 Y + Λ M)` bounds `‖E‖_{L̲²(W)}`.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix NNReal ENNReal

noncomputable section

namespace QSH

namespace Lemma331BoundaryMeyers

variable {d : ℕ}

/-- The constant of `caccioppoli_step` for the volume ratio `κ`. -/
def cacConst (d : ℕ) (Λ κ : ℝ) : ℝ :=
  Real.sqrt (κ * (2 * (256 * caccioppoliTestConstant d + 2 * caccioppoliTestConstant d ^ 2 +
    16384 * Λ)))

/-- Filled gap (L331-unif): **the cut-off Meyers estimate at one scale** (the displays of the
printed proof of Lemma 3.31 for `v = φ (u - g̃)`, AKM 7679-7687). -/
theorem local_estimate (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (A : CoefficientField d Λ) {p : ℝ}
    (hp : 2 < p) {t : ℝ} (ht : 0 < t) {D₁ W : Set (Vec d)} (hD₁o : IsOpen D₁)
    (hD₁t : D₁ ⊆ ball 0 t) (hWm : MeasurableSet W) (hWD : W ⊆ D₁) (hW0 : volume W ≠ 0)
    {κ : ℝ} (hκ : volume.real D₁ / volume.real W ≤ κ)
    {e : Vec d → ℝ} {G Gt : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict D₁))
    (he : MemLp e 2 (volume.restrict D₁)) (hwe : HasWeakGradient D₁ e (fun x => G x - Gt x))
    {M : ℝ} (hM : 0 ≤ M) (hGtm : AEStronglyMeasurable Gt (volume.restrict D₁))
    (hGtb : ∀ x ∈ D₁, euclideanNorm (Gt x) ≤ M)
    (hdiv : HasWeakDivergence D₁ (fun x => (A x).mulVec (G x)) (fun _ => 0))
    {φ φ₃ : Vec d → ℝ} (hφs : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hφg : ∀ x, euclideanNorm (gradient φ x) ≤ 4096 / t)
    (hφW : ∀ x ∈ D₁ \ W, gradient φ x = 0)
    (hφ₃s : ContDiff ℝ (⊤ : ℕ∞) φ₃) (hφ₃0 : ∀ x, 0 ≤ φ₃ x) (hφ₃1 : ∀ x, φ₃ x ≤ 1)
    (hφ₃W : ∀ x ∈ W, φ₃ x = 1) (hφ₃g : ∀ x, euclideanNorm (gradient φ₃ x) ≤ 4096 / t)
    (hv₃ : H01 D₁ (fun x => φ₃ x * φ₃ x * e x)
      (fun x => (φ₃ x * φ₃ x) • (G x - Gt x) + e x • gradient (fun y => φ₃ y * φ₃ y) x))
    {Ye : ℝ≥0∞} (hYe : Ye ≠ ⊤) (heY : PDE.eLpMeanNormOn D₁ 2 e ≤ ENNReal.ofReal t * Ye)
    {Cs : ℝ} (hCs : 0 ≤ Cs) (hS : ∀ f : Vec d → ℝ, AEStronglyMeasurable f (volume.restrict D₁) →
      negativeSobolevOneNorm p D₁ f 0 ≤ ENNReal.ofReal (Cs * t) * PDE.eLpMeanNormOn D₁ 2 f)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg3 : PDE.eLpMeanNormOn D₁ (ENNReal.ofReal p) (fun x => euclideanNorm (e x • gradient φ x)) ≤
      ENNReal.ofReal (Cg * (4096 / t)) * volume D₁ ^ (1 / (d : ℝ)) *
        (ENNReal.ofReal (4096 / t) * PDE.eLpMeanNormOn D₁ 2 e +
          PDE.eLpMeanNormOn W 2 (fun x => euclideanNorm (G x - Gt x))))
    {C₇ : ℝ} (h7 : ∀ (f : Vec d → ℝ) (F : Vec d → Vec d), MemLp f 2 (volume.restrict D₁) →
      (∀ i, MemLp (fun x => F x i) 2 (volume.restrict D₁)) →
      negativeSobolevOneNorm p D₁ f F ≠ ⊤ →
      HasWeakDivergence D₁
        (fun x => (A x).mulVec (φ x • (G x - Gt x) + e x • gradient φ x) + F x) (fun x => -f x) →
      PDE.eLpMeanNormOn D₁ (ENNReal.ofReal p)
          (fun x => euclideanNorm (φ x • (G x - Gt x) + e x • gradient φ x)) ≤
        ENNReal.ofReal C₇ * negativeSobolevOneNorm p D₁ f F) :
    PDE.eLpMeanNormOn D₁ (ENNReal.ofReal p)
        (fun x => euclideanNorm (φ x • (G x - Gt x) + e x • gradient φ x)) ≤
      ENNReal.ofReal C₇ * (ENNReal.ofReal (Cs * Λ * 4096) *
          (ENNReal.ofReal (cacConst d Λ κ) * (ENNReal.ofReal 64 * Ye + ENNReal.ofReal (Λ * M)) +
            ENNReal.ofReal M) +
        (ENNReal.ofReal (Λ * M) + ENNReal.ofReal Λ * (ENNReal.ofReal (Cg * 8192) *
          (ENNReal.ofReal 4096 * Ye + ENNReal.ofReal (cacConst d Λ κ) *
            (ENNReal.ofReal 64 * Ye + ENNReal.ofReal (Λ * M)))))) := by
  have hd0 : 0 < d := by omega
  have ht0 : t ≠ 0 := ht.ne'
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hD₁m : MeasurableSet D₁ := hD₁o.measurableSet
  have hD₁0 : volume D₁ ≠ 0 := fun h => hW0 (measure_mono_null hWD h)
  have hD₁t' : volume D₁ ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_ball_ne_top' 0 t) (measure_mono hD₁t)
  have hWt : volume W ≠ ⊤ := ne_top_of_le_ne_top hD₁t' (measure_mono hWD)
  have : IsFiniteMeasure (volume.restrict D₁) := isFiniteMeasure_restrict.mpr hD₁t'
  set Zt := ENNReal.ofReal (cacConst d Λ κ) * (ENNReal.ofReal 64 * Ye + ENNReal.ofReal (Λ * M))
    with hZt
  have hZt_ne : Zt ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYe, ENNReal.ofReal_ne_top⟩)
  have hGm := hG.aestronglyMeasurable
  have hem := he.aestronglyMeasurable
  have hφgm : AEStronglyMeasurable (gradient φ) (volume.restrict D₁) :=
    (continuous_gradient_of_contDiff (hφs.of_le (by simp))).aestronglyMeasurable
  have hAm : ∀ i j, AEStronglyMeasurable (fun x => A x i j) (volume.restrict D₁) :=
    fun i j => (A.locally_integrable i j).aestronglyMeasurable.restrict
  have hGtL2 : MemLp Gt 2 (volume.restrict D₁) :=
    MemLp.of_bound hGtm M ((ae_restrict_iff' hD₁m).2 (Eventually.of_forall fun x hx =>
      (GraphCylinderGeometry.norm_le_euclideanNorm'' (Gt x)).trans (hGtb x hx)))
  have hEm : MemLp (fun x => G x - Gt x) 2 (volume.restrict D₁) := hG.sub hGtL2
  -- the Caccioppoli step: `‖E‖_{L̲²(W)} ≤ Z`
  have hdivE : HasWeakDivergence D₁ (fun x => (A x).mulVec ((G x - Gt x) + Gt x))
      (fun _ => 0) := by
    simp only [sub_add_cancel]
    exact hdiv
  have hφ₃g' : ∀ x, euclideanNorm (gradient φ₃ x) ≤ 64 / (t / 64) := fun x => by
    rw [div_div_eq_mul_div, show (64 : ℝ) * 64 = 4096 by norm_num]
    exact hφ₃g x
  have hcac := caccioppoli_step (by omega) hΛ A hD₁m hD₁t' hWm hWD hW0 hκ he hEm hwe hGtm hGtb
    hdivE (r := t / 64) (by positivity) hφ₃s hφ₃0 hφ₃1 hφ₃W hφ₃g' hv₃
  have hEW : PDE.eLpMeanNormOn W 2 (fun x => euclideanNorm (G x - Gt x)) ≤ Zt := by
    refine hcac.trans (mul_le_mul' le_rfl (add_le_add ?_ le_rfl))
    calc ENNReal.ofReal (t / 64)⁻¹ * PDE.eLpMeanNormOn D₁ 2 e
        ≤ ENNReal.ofReal (t / 64)⁻¹ * (ENNReal.ofReal t * Ye) := mul_le_mul' le_rfl heY
      _ = ENNReal.ofReal 64 * Ye := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          show (t / 64)⁻¹ * t = 64 by field_simp]
  -- `‖G‖_{L̲²(W)} ≤ Z + M`
  have hGW : PDE.eLpMeanNormOn W 2 (fun x => euclideanNorm (G x)) ≤ Zt + ENNReal.ofReal M := by
    calc PDE.eLpMeanNormOn W 2 (fun x => euclideanNorm (G x))
        ≤ PDE.eLpMeanNormOn W 2 (fun x => euclideanNorm (G x - Gt x) + M) := by
          refine eLpMeanNormOn_le_of_le hWm 2 (continuous_euclideanNorm'.comp_aestronglyMeasurable
            (hGm.mono_measure (Measure.restrict_mono hWD le_rfl))) fun x hx => ?_
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg _),
            abs_of_nonneg (add_nonneg (euclideanNorm_nonneg _) hM)]
          calc euclideanNorm (G x) = euclideanNorm ((G x - Gt x) + Gt x) := by
                rw [sub_add_cancel]
            _ ≤ euclideanNorm (G x - Gt x) + euclideanNorm (Gt x) := euclideanNorm_add_le _ _
            _ ≤ euclideanNorm (G x - Gt x) + M := add_le_add le_rfl (hGtb x (hWD hx))
      _ ≤ Zt + ENNReal.ofReal M :=
          (eLpMeanNormOn_add_const_le hWm hW0 hWt one_le_two hM _).trans
            (add_le_add hEW le_rfl)
  -- the source `f = -∇φ · A G`
  have hAGm : AEStronglyMeasurable (fun x => (A x).mulVec (G x)) (volume.restrict D₁) :=
    aestronglyMeasurable_mulVec_of_entries hAm hGm
  have hfm : AEStronglyMeasurable (fun x => -dot ((A x).mulVec (G x)) (gradient φ x))
      (volume.restrict D₁) := (aestronglyMeasurable_dot_of hAGm hφgm).neg
  have hfL2 : MemLp (fun x => -dot ((A x).mulVec (G x)) (gradient φ x)) 2
      (volume.restrict D₁) := by
    refine ((memLp_euclideanNorm_of_coord (fun i => hG.eval i)).const_mul
      (Λ * (4096 / t))).of_le hfm (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg
      (mul_nonneg (mul_nonneg hΛ0 (by positivity)) (euclideanNorm_nonneg _))]
    refine (abs_dot_le_euclideanNorm_mul_euclideanNorm _ _).trans ?_
    calc euclideanNorm ((A x).mulVec (G x)) * euclideanNorm (gradient φ x)
        ≤ (Λ * euclideanNorm (G x)) * (4096 / t) :=
          mul_le_mul (euclideanNorm_coefficient_mulVec_le A hΛ0 x (G x)) (hφg x)
            (euclideanNorm_nonneg _) (mul_nonneg hΛ0 (euclideanNorm_nonneg _))
      _ = Λ * (4096 / t) * euclideanNorm (G x) := by ring
  have hnf : negativeSobolevOneNorm p D₁ (fun x => -dot ((A x).mulVec (G x)) (gradient φ x)) 0 ≤
      ENNReal.ofReal (Cs * Λ * 4096) * (Zt + ENNReal.ofReal M) := by
    have h2 := eLpMeanNormOn_dot_gradient_le hΛ0 A hD₁m hWm hWD hfm
      (by positivity : (0 : ℝ) ≤ 4096 / t) hφg hφW
    calc _ ≤ ENNReal.ofReal (Cs * t) *
          (ENNReal.ofReal (Λ * (4096 / t)) * (Zt + ENNReal.ofReal M)) :=
          (hS _ hfm).trans (mul_le_mul' le_rfl (h2.trans (mul_le_mul' le_rfl hGW)))
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          show Cs * t * (Λ * (4096 / t)) = Cs * Λ * 4096 by field_simp]
  -- the source `F = φ A ∇g̃ - e A ∇φ`
  have hFm : AEStronglyMeasurable (fun x => φ x • (A x).mulVec (Gt x) -
      e x • (A x).mulVec (gradient φ x)) (volume.restrict D₁) :=
    (hφs.continuous.aestronglyMeasurable.smul (aestronglyMeasurable_mulVec_of_entries hAm hGtm)).sub
      (hem.smul (aestronglyMeasurable_mulVec_of_entries hAm hφgm))
  have hFb : ∀ x ∈ D₁, euclideanNorm (φ x • (A x).mulVec (Gt x) -
      e x • (A x).mulVec (gradient φ x)) ≤ Λ * M + Λ * (4096 / t) * ‖e x‖ := fun x hx => by
    rw [sub_eq_add_neg]
    refine (euclideanNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [euclideanNorm_smul_abs, abs_of_nonneg (hφ0 x)]
      calc φ x * euclideanNorm ((A x).mulVec (Gt x)) ≤ 1 * (Λ * M) :=
            mul_le_mul (hφ1 x) ((euclideanNorm_coefficient_mulVec_le A hΛ0 x (Gt x)).trans
              (mul_le_mul_of_nonneg_left (hGtb x hx) hΛ0)) (euclideanNorm_nonneg _) zero_le_one
        _ = Λ * M := one_mul _
    · rw [← neg_one_smul ℝ (e x • _), euclideanNorm_smul_abs, abs_neg, abs_one, one_mul,
        euclideanNorm_smul_abs, Real.norm_eq_abs]
      calc |e x| * euclideanNorm ((A x).mulVec (gradient φ x)) ≤ |e x| * (Λ * (4096 / t)) :=
            mul_le_mul_of_nonneg_left ((euclideanNorm_coefficient_mulVec_le A hΛ0 x _).trans
              (mul_le_mul_of_nonneg_left (hφg x) hΛ0)) (abs_nonneg _)
        _ = Λ * (4096 / t) * |e x| := by ring
  have hFL2 : MemLp (fun x => φ x • (A x).mulVec (Gt x) - e x • (A x).mulVec (gradient φ x)) 2
      (volume.restrict D₁) := by
    refine ((memLp_const (Λ * M)).add (he.norm.const_mul (Λ * (4096 / t)))).of_le hFm
      ((ae_restrict_iff' hD₁m).2 (Eventually.of_forall fun x hx => ?_))
    refine (GraphCylinderGeometry.norm_le_euclideanNorm'' _).trans ((hFb x hx).trans ?_)
    simp only [Pi.add_apply]
    exact (le_abs_self _).trans (Real.norm_eq_abs _).ge
  have hEP : PDE.eLpMeanNormOn D₁ (ENNReal.ofReal p)
      (fun x => euclideanNorm (e x • gradient φ x)) ≤
      ENNReal.ofReal (Cg * 8192) * (ENNReal.ofReal 4096 * Ye + Zt) := by
    have hvol : volume D₁ ^ (1 / (d : ℝ)) ≤ ENNReal.ofReal (2 * t) :=
      (ENNReal.rpow_le_rpow (measure_mono hD₁t) (by positivity)).trans
        (volume_ball_rpow_le hd0 0 ht)
    refine hg3.trans ?_
    calc ENNReal.ofReal (Cg * (4096 / t)) * volume D₁ ^ (1 / (d : ℝ)) *
          (ENNReal.ofReal (4096 / t) * PDE.eLpMeanNormOn D₁ 2 e +
            PDE.eLpMeanNormOn W 2 (fun x => euclideanNorm (G x - Gt x)))
        ≤ ENNReal.ofReal (Cg * (4096 / t)) * ENNReal.ofReal (2 * t) *
          (ENNReal.ofReal (4096 / t) * (ENNReal.ofReal t * Ye) + Zt) :=
          mul_le_mul' (mul_le_mul' le_rfl hvol) (add_le_add (mul_le_mul' le_rfl heY) hEW)
      _ = ENNReal.ofReal (Cg * 8192) * (ENNReal.ofReal 4096 * Ye + Zt) := by
        rw [← ENNReal.ofReal_mul (by positivity),
          show Cg * (4096 / t) * (2 * t) = Cg * 8192 by field_simp; ring,
          ← mul_assoc (ENNReal.ofReal (4096 / t)), ← ENNReal.ofReal_mul (by positivity),
          show 4096 / t * t = 4096 by field_simp]
  have hnF : negativeSobolevOneNorm p D₁ (fun _ => 0)
      (fun x => φ x • (A x).mulVec (Gt x) - e x • (A x).mulVec (gradient φ x)) ≤
      ENNReal.ofReal (Λ * M) + ENNReal.ofReal Λ *
        (ENNReal.ofReal (Cg * 8192) * (ENNReal.ofReal 4096 * Ye + Zt)) :=
    (negativeSobolevOneNorm_zero_le' hD₁0 hD₁t' (by linarith) hFm).trans
      ((eLpMeanNormOn_source_le hΛ0 A hD₁m hD₁0 hD₁t' (by linarith) hFm hM hφ0 hφ1
        (fun x hx _ => hGtb x hx)).trans (add_le_add le_rfl (mul_le_mul' le_rfl hEP)))
  -- the sum and Theorem C.7
  have hadd := negativeSobolevOneNorm_add_le (s := p) (U := D₁)
    (f := fun x => -dot ((A x).mulVec (G x)) (gradient φ x)) (F := fun _ => 0)
    (G := fun x => φ x • (A x).mulVec (Gt x) - e x • (A x).mulVec (gradient φ x))
    (hfL2.integrable one_le_two) (fun _ => by simp)
    (fun i => (hFL2.eval i).integrable one_le_two)
  simp only [zero_add] at hadd
  have hsum := hadd.trans (add_le_add hnf hnF)
  have hfin : ENNReal.ofReal (Cs * Λ * 4096) * (Zt + ENNReal.ofReal M) +
      (ENNReal.ofReal (Λ * M) + ENNReal.ofReal Λ *
        (ENNReal.ofReal (Cg * 8192) * (ENNReal.ofReal 4096 * Ye + Zt))) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨hZt_ne, ENNReal.ofReal_ne_top⟩), ENNReal.add_ne_top.2
      ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
        ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
          ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hYe, hZt_ne⟩))⟩⟩
  exact (h7 _ _ hfL2 (fun i => hFL2.eval i) (ne_top_of_le_ne_top hfin hsum)
    (hasWeakDivergence_cutoff (Gt := Gt) (e := e) hdiv hφs hφc)).trans
    (mul_le_mul' le_rfl hsum)

end Lemma331BoundaryMeyers

end QSH
