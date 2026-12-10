import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331BoundaryMeyersSteps
import QuantitativeStochasticHomogenization.Ch10.Sec01.Proposition103
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma68b
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import QuantitativeStochasticHomogenization.AppC.ReverseHolder
import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition115
import QuantitativeStochasticHomogenization.Ch04.Sec03.AveragesFromEnergy

/-!
# Lemma 3.31: the three bounds of the boundary Meyers estimate

Filled gap (L331-unif), Armstrong–Kuusi–Mourrat Section 3.5, Lemma 3.31 (AKM 7650-7688). With
`e = u - g̃`, `E = G - ∇g̃` on `D = B_t ∩ U` and the cut-off solution `v = φ e`
(`hasWeakDivergence_cutoff`), the right side of Theorem C.7 for `v` is bounded by:
* `caccioppoli_step`: the Caccioppoli inequality (`caccioppoli_of_cutoff`) for `e`, which solves
  `∇·(A E + A ∇g̃) = 0`: `‖E‖_{L̲²(W)} ≤ C (r⁻¹ ‖e‖_{L̲²(V)} + Λ sup |∇g̃|)`;
* `eLpMeanNormOn_dot_gradient_le`: `‖∇φ · A G‖_{L̲²(D)} ≤ Λ M₁ ‖G‖_{L̲²(W)}` if `∇φ = 0` off `W`;
* `eLpMeanNormOn_source_le`: `‖φ A ∇g̃ - e A ∇φ‖_{L̲^p(D)} ≤ Λ sup |∇g̃| + Λ ‖e ∇φ‖_{L̲^p(D)}`.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix NNReal ENNReal

noncomputable section

namespace QSH

namespace Lemma331BoundaryMeyers

variable {d : ℕ}

/-- A pointwise bound on `D` between two functions bounds the normalized norms. -/
theorem eLpMeanNormOn_le_of_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {D : Set (Vec d)} (hDm : MeasurableSet D) (p : ℝ≥0∞) {f : Vec d → E} {g : Vec d → F}
    (hf : AEStronglyMeasurable f (volume.restrict D)) (h : ∀ x ∈ D, ‖f x‖ ≤ ‖g x‖) :
    PDE.eLpMeanNormOn D p f ≤ PDE.eLpMeanNormOn D p g :=
  PDE.eLpMeanNormOn_mono_ae (aestronglyMeasurable_normalized hf)
    (Measure.ae_smul_measure (ae_restrict_of_forall_mem hDm h) _)

/-- `‖c h‖ = c ‖h‖` for `c ≥ 0`. -/
theorem eLpMeanNormOn_const_mul {D : Set (Vec d)} (p : ℝ≥0∞) {c : ℝ} (hc : 0 ≤ c)
    (h : Vec d → ℝ) :
    PDE.eLpMeanNormOn D p (fun x => c * h x) = ENNReal.ofReal c * PDE.eLpMeanNormOn D p h := by
  unfold PDE.eLpMeanNormOn
  rw [show (fun x => c * h x) = c • h from rfl, eLpNorm_const_smul, Real.enorm_eq_ofReal hc]

/-- `‖h + c‖ ≤ ‖h‖ + c` in `L̲^p(D)`, `p ≥ 1`, `c ≥ 0`. -/
theorem eLpMeanNormOn_add_const_le {D : Set (Vec d)} (hDm : MeasurableSet D)
    (hD0 : volume D ≠ 0) (hDt : volume D ≠ ⊤) {p : ℝ≥0∞} (hp : 1 ≤ p) {c : ℝ} (hc : 0 ≤ c)
    (h : Vec d → ℝ) :
    PDE.eLpMeanNormOn D p (fun x => h x + c) ≤ PDE.eLpMeanNormOn D p h + ENNReal.ofReal c := by
  unfold PDE.eLpMeanNormOn
  refine (eLpNorm_add_le (f := h) (g := fun _ => c) hp).trans (add_le_add le_rfl ?_)
  exact eLpMeanNormOn_le_of_forall hDm hD0 hDt p (aestronglyMeasurable_const (b := c))
    fun x _ => by rw [Real.enorm_eq_ofReal hc]

/-- Filled gap (L331-unif): **the Caccioppoli step** of the boundary Meyers estimate. If
`e ∈ H¹(V)` with gradient `E` solves `∇·(A(E + G̃)) = 0` with `|G̃| ≤ M` on `V`, `φ` is a cut-off
equal to `1` on `W ⊆ V` with `|∇φ| ≤ 64/r` and `φ² e ∈ H¹₀(V)`, then
`‖E‖_{L̲²(W)} ≤ C(d, Λ, κ) (r⁻¹ ‖e‖_{L̲²(V)} + Λ M)` with `κ ≥ |V|/|W|`
(`caccioppoli_of_cutoff` with `u = e`, `c = 0`, `f = 0` and `F = A G̃`). -/
theorem caccioppoli_step (hd : 1 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) (A : CoefficientField d Λ)
    {V W : Set (Vec d)} (hVm : MeasurableSet V) (hVt : volume V ≠ ⊤) (hWm : MeasurableSet W)
    (hWV : W ⊆ V) (hW0 : volume W ≠ 0) {κ : ℝ} (hκ : volume.real V / volume.real W ≤ κ)
    {e : Vec d → ℝ} {E Gt : Vec d → Vec d} (he : MemLp e 2 (volume.restrict V))
    (hE : MemLp E 2 (volume.restrict V)) (hw : HasWeakGradient V e E)
    {M : ℝ} (hGtm : AEStronglyMeasurable Gt (volume.restrict V))
    (hGt : ∀ x ∈ V, euclideanNorm (Gt x) ≤ M)
    (hdiv : HasWeakDivergence V (fun x => (A x).mulVec (E x + Gt x)) (fun _ => 0))
    {r : ℝ} (hr : 0 < r) {φ : Vec d → ℝ} (hφs : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ0 : ∀ x, 0 ≤ φ x)
    (hφ1 : ∀ x, φ x ≤ 1) (hφW : ∀ x ∈ W, φ x = 1)
    (hφg : ∀ x, euclideanNorm (gradient φ x) ≤ 64 / r)
    (hv : H01 V (fun x => (φ x * φ x) * e x)
      (fun x => (φ x * φ x) • E x + e x • gradient (fun y => φ y * φ y) x)) :
    PDE.eLpMeanNormOn W 2 (fun x => euclideanNorm (E x)) ≤
      ENNReal.ofReal (Real.sqrt (κ * (2 * (256 * caccioppoliTestConstant d +
        2 * caccioppoliTestConstant d ^ 2 + 16384 * Λ)))) *
        (ENNReal.ofReal r⁻¹ * PDE.eLpMeanNormOn V 2 e + ENNReal.ofReal (Λ * M)) := by
  have hV0 : volume V ≠ 0 := fun h => hW0 (measure_mono_null hWV h)
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.mpr hVt
  have hGti : ∀ i, MemLp (fun x => Gt x i) 2 (volume.restrict V) := fun i =>
    MemLp.of_bound ((continuous_apply i).comp_aestronglyMeasurable hGtm) M
      ((ae_restrict_iff' hVm).2 (Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs]
        exact (abs_apply_le_euclideanNorm'' (Gt x) i).trans (hGt x hx)))
  have hdiv' : HasWeakDivergence V (fun x => (A x).mulVec (E x) + (A x).mulVec (Gt x))
      (fun x => -(fun _ : Vec d => (0 : ℝ)) x) := by
    have e1 : (fun x => (A x).mulVec (E x) + (A x).mulVec (Gt x)) =
        fun x => (A x).mulVec (E x + Gt x) := funext fun x => (Matrix.mulVec_add _ _ _).symm
    have e2 : (fun x => -(fun _ : Vec d => (0 : ℝ)) x) = fun _ => 0 :=
      funext fun _ => neg_zero
    rw [e1, e2]
    exact hdiv
  have hφK : ∀ x, PDE.vecEuclideanNorm (PDE.classicalGradient φ x) ≤ 64 / r := fun x => by
    have := hφg x
    rwa [euclideanNorm_eq_vecEuclideanNorm, ← classicalGradient_eq_gradient] at this
  have hgrad : ∀ x, hv.toH10Function.toH1Function.grad x = φ x • (φ x • E x + (e x - 0) •
      PDE.classicalGradient φ x) + (φ x * (e x - 0)) • PDE.classicalGradient φ x := fun x => by
    rw [H01.toH10Function_grad, gradient_mul_self (hφs.differentiable (by simp)) x,
      classicalGradient_eq_gradient]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_zero]
    ring
  have hc := caccioppoli_of_cutoff hd hΛ A hVm hVt hWm hWV hW0 (u := e) (g := E)
    (f := fun _ => 0) (F := fun x => (A x).mulVec (Gt x)) he (fun i => hE.eval i) hw
    (memLp_const 0) (memLp_coefficient_mulVec_apply_of_coord hΛ0 A hGti) hdiv' hr hφs hφ0 hφ1
    hφW hφK 0 hv.toH10Function hgrad
  rw [← eLpMeanNormOn_two_euclideanNorm_eq_vectorRms hW0
    (hE.mono_measure (Measure.restrict_mono hWV le_rfl))] at hc
  refine hc.trans (mul_le_mul' ?_ (add_le_add ?_ ?_))
  · refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hκ ?_))
    have := caccioppoliTestConstant_nonneg d
    positivity
  · simp only [sub_zero]
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hr.le), eLpMeanNormOn_two_eq_ofReal_scalarRms hV0 he]
  · have hFm : AEStronglyMeasurable (fun x => (A x).mulVec (Gt x)) (volume.restrict V) :=
      aestronglyMeasurable_mulVec_of_entries
        (fun i j => (A.locally_integrable i j).aestronglyMeasurable.restrict) hGtm
    refine (negativeSobolevOneNorm_zero_le' hV0 hVt (by norm_num) hFm).trans ?_
    refine eLpMeanNormOn_le_of_forall hVm hV0 hVt _
      (continuous_euclideanNorm'.comp_aestronglyMeasurable hFm) fun x hx => ?_
    rw [Real.enorm_eq_ofReal (euclideanNorm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((euclideanNorm_coefficient_mulVec_le A hΛ0 x (Gt x)).trans
      (mul_le_mul_of_nonneg_left (hGt x hx) hΛ0))

/-- Filled gap (L331-unif): **the `L̲²` bound of the source `∇φ · A G`**: if `∇φ = 0` on `D \ W`
and `|∇φ| ≤ M₁`, then `‖∇φ · A G‖_{L̲²(D)} ≤ Λ M₁ ‖G‖_{L̲²(W)}`. -/
theorem eLpMeanNormOn_dot_gradient_le {Λ : ℝ} (hΛ : 0 ≤ Λ) (A : CoefficientField d Λ)
    {D W : Set (Vec d)} (hDm : MeasurableSet D) (hW : MeasurableSet W) (hWD : W ⊆ D)
    {G : Vec d → Vec d} {φ : Vec d → ℝ}
    (hfm : AEStronglyMeasurable (fun x => -dot ((A x).mulVec (G x)) (gradient φ x))
      (volume.restrict D))
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hφM : ∀ x, euclideanNorm (gradient φ x) ≤ M₁)
    (hφW : ∀ x ∈ D \ W, gradient φ x = 0) :
    PDE.eLpMeanNormOn D 2 (fun x => -dot ((A x).mulVec (G x)) (gradient φ x)) ≤
      ENNReal.ofReal (Λ * M₁) * PDE.eLpMeanNormOn W 2 (fun x => euclideanNorm (G x)) := by
  have h1 : PDE.eLpMeanNormOn D 2 (fun x => -dot ((A x).mulVec (G x)) (gradient φ x)) ≤
      PDE.eLpMeanNormOn D 2 (fun x => (Λ * M₁) * W.indicator (fun y => euclideanNorm (G y)) x) := by
    refine eLpMeanNormOn_le_of_le hDm 2 hfm fun x hx => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
    by_cases hxW : x ∈ W
    · rw [indicator_of_mem hxW, abs_of_nonneg (show 0 ≤ Λ * M₁ * euclideanNorm (G x) from
        mul_nonneg (mul_nonneg hΛ hM₁) (euclideanNorm_nonneg _))]
      refine (abs_dot_le_euclideanNorm_mul_euclideanNorm _ _).trans ?_
      calc euclideanNorm ((A x).mulVec (G x)) * euclideanNorm (gradient φ x)
          ≤ (Λ * euclideanNorm (G x)) * M₁ :=
            mul_le_mul (euclideanNorm_coefficient_mulVec_le A hΛ x (G x)) (hφM x)
              (euclideanNorm_nonneg _) (mul_nonneg hΛ (euclideanNorm_nonneg _))
        _ = Λ * M₁ * euclideanNorm (G x) := by ring
    · rw [hφW x ⟨hx, hxW⟩]
      simp only [dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero, abs_zero]
      exact abs_nonneg _
  refine h1.trans ?_
  rw [eLpMeanNormOn_const_mul 2 (mul_nonneg hΛ hM₁)]
  gcongr
  exact Lemma331MeyersSource.eLpMeanNormOn_indicator_le hW hWD _

/-- Filled gap (L331-unif): **the `L̲^p` bound of the source `φ A ∇g̃ - e A ∇φ`**: with
`0 ≤ φ ≤ 1` and `|G̃| ≤ M` where `φ ≠ 0`,
`‖φ A G̃ - e A ∇φ‖_{L̲^p(D)} ≤ Λ M + Λ ‖e ∇φ‖_{L̲^p(D)}`. -/
theorem eLpMeanNormOn_source_le {Λ : ℝ} (hΛ : 0 ≤ Λ) (A : CoefficientField d Λ)
    {D : Set (Vec d)} (hDm : MeasurableSet D) (hD0 : volume D ≠ 0) (hDt : volume D ≠ ⊤)
    {p : ℝ} (hp : 1 ≤ p) {φ e : Vec d → ℝ} {Gt : Vec d → Vec d}
    (hFm : AEStronglyMeasurable (fun x => φ x • (A x).mulVec (Gt x) -
      e x • (A x).mulVec (gradient φ x)) (volume.restrict D))
    {M : ℝ} (hM : 0 ≤ M) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1)
    (hGt : ∀ x ∈ D, φ x ≠ 0 → euclideanNorm (Gt x) ≤ M) :
    PDE.eLpMeanNormOn D (ENNReal.ofReal p) (fun x => euclideanNorm (φ x • (A x).mulVec (Gt x) -
        e x • (A x).mulVec (gradient φ x))) ≤
      ENNReal.ofReal (Λ * M) + ENNReal.ofReal Λ *
        PDE.eLpMeanNormOn D (ENNReal.ofReal p) (fun x => euclideanNorm (e x • gradient φ x)) := by
  have hp1 : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have h1 : PDE.eLpMeanNormOn D (ENNReal.ofReal p) (fun x => euclideanNorm
      (φ x • (A x).mulVec (Gt x) - e x • (A x).mulVec (gradient φ x))) ≤
      PDE.eLpMeanNormOn D (ENNReal.ofReal p)
        (fun x => Λ * M + Λ * euclideanNorm (e x • gradient φ x)) := by
    refine eLpMeanNormOn_le_of_le hDm _ (continuous_euclideanNorm'.comp_aestronglyMeasurable hFm)
      fun x hx => ?_
    have hn : 0 ≤ Λ * euclideanNorm (e x • gradient φ x) :=
      mul_nonneg hΛ (euclideanNorm_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg _),
      abs_of_nonneg (add_nonneg (mul_nonneg hΛ hM) hn), sub_eq_add_neg]
    refine (euclideanNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [euclideanNorm_smul_abs, abs_of_nonneg (hφ0 x)]
      by_cases h0 : φ x = 0
      · rw [h0, zero_mul]; exact mul_nonneg hΛ hM
      calc φ x * euclideanNorm ((A x).mulVec (Gt x)) ≤ 1 * (Λ * M) :=
            mul_le_mul (hφ1 x) ((euclideanNorm_coefficient_mulVec_le A hΛ x (Gt x)).trans
              (mul_le_mul_of_nonneg_left (hGt x hx h0) hΛ)) (euclideanNorm_nonneg _) zero_le_one
        _ = Λ * M := one_mul _
    · rw [← Matrix.mulVec_smul, ← neg_one_smul ℝ ((A x).mulVec _), euclideanNorm_smul_abs,
        abs_neg, abs_one, one_mul]
      exact euclideanNorm_coefficient_mulVec_le A hΛ x _
  refine h1.trans ?_
  unfold PDE.eLpMeanNormOn
  refine (eLpNorm_add_le (f := fun _ => Λ * M)
    (g := fun x => Λ * euclideanNorm (e x • gradient φ x)) hp1).trans (add_le_add ?_ ?_)
  · have := eLpMeanNormOn_le_of_forall hDm hD0 hDt (ENNReal.ofReal p)
      (aestronglyMeasurable_const (b := Λ * M)) (M := ENNReal.ofReal (Λ * M))
      fun x _ => by rw [Real.enorm_eq_ofReal (mul_nonneg hΛ hM)]
    exact this
  · have := eLpMeanNormOn_const_mul (D := D) (ENNReal.ofReal p) hΛ
      (fun x => euclideanNorm (e x • gradient φ x))
    exact this.le

end Lemma331BoundaryMeyers

end QSH
