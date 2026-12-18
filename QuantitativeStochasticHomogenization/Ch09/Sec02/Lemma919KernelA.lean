import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Growth
import QuantitativeStochasticHomogenization.Ch08.Sec06.Lemma824HeatAverage
import QuantitativeStochasticHomogenization.Ch04.Sec04.CorrectorHeatCalculus

/-!
# Lemma 9.19, setup (fifth part): the coefficient `A` of `K` in the two-scale class

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, pp. 381–382: the identity (9.84) is applied
to `K` (9.59) and to `K̃` (9.83). The coefficient `A = Q − ∑_k (φ_{e_k} ∗ Φ(t′, ·))(y) ∂_{x_k}Q` of
`K` (`kernelCoeffA`) is, like `B_k` (`Lemma919Kernel.lean`, `Lemma919Growth.lean`), a combination
`∑_l c_l(t) H_l(t, z − y)` of the Gaussian class, with the coefficients `1`, `−m_j(t, y)`,
`−h_k(t)` and `h_k(t) m_j(t, y)`, `h_k(t) = (φ_{e_k} ∗ Φ(t, ·))(y)` (`correctorHeatAverage`).

Contents:
* `aCoeff`, `aFun`, `kernelCoeffA_eq_combFun`: `A` as a combination over
  `Option (Fin d) ⊕ (Fin d × Option (Fin d))`;
* for time coefficients `h_k` differentiable at positive times with a derivative `h′_k` continuous
  there: the fields of the two-scale class for `A` on `[t₀, t₁]`, `t₀ > 0`
  (`kernelCoeffA_regularity`, `hasDerivAt_kernelCoeffA`, `measurable_kernelCoeffA_clamp`,
  `kernelCoeffA_absCont`, `kernelCoeffA_growth`);
* `hasDerivAt_correctorHeatAverage`: these hypotheses hold for the heat averages of a potential
  with the heat calculus of Section 4.4 (`HeatCalculusData`, almost surely true for the correctors,
  `Corrector.ae_heatCalculusData`), with `h′_k = ∫ φ_{e_k}(x) ∂ₜΦ(t, x − y) dx`
  (`heatAverageTimeDeriv`, Lemma 8.24's file);
* `kernel_isTwoScaleCoefficients`: the coefficients of `K` at clamped times are in the class
  `IsTwoScaleCoefficients t₀ t₁` of `duhamelTwoScale_statement`, and `combo_isTwoScaleCoefficients`: so are those of `K̃`
  (`isTwoScaleCoefficients_combo` with the coefficients of `K̄`, `terminalCoeff_hyps`).

Library facts; no statement of the book is proved here.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-! ## `A` as a combination -/

/-- The time coefficients of `A = Q − ∑_k h_k ∂_{x_k}Q`. -/
def aCoeff (G : ℝ → Vec d → Vec d → ℝ) (h : Fin d → ℝ → ℝ) (y : Vec d) :
    Option (Fin d) ⊕ (Fin d × Option (Fin d)) → ℝ → ℝ
  | Sum.inl l => qCoeff G y l
  | Sum.inr kl => fun t => -(h kl.1 t * qCoeff G y kl.2 t)

/-- The space-time functions of `A = Q − ∑_k h_k ∂_{x_k}Q`. -/
def aFun (A : Mat d) : Option (Fin d) ⊕ (Fin d × Option (Fin d)) → ℝ × Vec d → ℝ
  | Sum.inl l => qFun A l
  | Sum.inr kl => sliceD kl.1 (qFun A kl.2)

/-- The time derivatives of the coefficients of `A`, from derivatives `h′_k` of `h_k`. -/
def aCoeffTime (G : ℝ → Vec d → Vec d → ℝ) (h h' : Fin d → ℝ → ℝ) (y : Vec d) :
    Option (Fin d) ⊕ (Fin d × Option (Fin d)) → ℝ → ℝ
  | Sum.inl l => qCoeffTime G y l
  | Sum.inr kl => fun t => -(h' kl.1 t * qCoeff G y kl.2 t + h kl.1 t * qCoeffTime G y kl.2 t)

theorem contDiffOn_aFun (A : Mat d) (l : Option (Fin d) ⊕ (Fin d × Option (Fin d))) :
    ContDiffOn ℝ (⊤ : ℕ∞) (aFun A l) (Ioi (0 : ℝ) ×ˢ univ) := by
  rcases l with l | kl
  · exact contDiffOn_qFun A l
  · exact contDiffOn_sliceD (contDiffOn_qFun A kl.2) kl.1

/-- The heat averages `h_k(t) = (φ_{e_k} ∗ Φ(t, ·))(y)` of `kernelCoeffA`. -/
def heatAvg (φ : Fin d → Vec d → ℝ) (y : Vec d) (k : Fin d) (t : ℝ) : ℝ :=
  correctorHeatAverage (φ k) t y

theorem kernelCoeffA_eq_combFun (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ)
    (φ : Fin d → Vec d → ℝ) (y : Vec d) {t : ℝ} (ht : 0 < t) (z : Vec d) :
    kernelCoeffA A G φ y t z = combFun (aCoeff G (heatAvg φ y) y) (aFun A) y t z := by
  rw [kernelCoeffA, firstMomentHeatKernel_eq_combFun]
  simp_rw [kernelCoeffB_eq_combFun A G y _ ht z]
  simp only [combFun, Fintype.sum_sum_type, Fintype.sum_prod_type, aCoeff, aFun, heatAvg,
    Finset.mul_sum, neg_mul, Finset.sum_neg_distrib, mul_assoc]
  ring

/-! ## The fields of the class for `A`, given the regularity of `h_k` -/

section Coeff

variable {G : ℝ → Vec d → Vec d → ℝ} {y : Vec d} {h h' : Fin d → ℝ → ℝ}

theorem continuousOn_aCoeff
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    (hh : ∀ k t, 0 < t → HasDerivAt (h k) (h' k t) t)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (l : Option (Fin d) ⊕ (Fin d × Option (Fin d))) :
    ContinuousOn (aCoeff G h y l) (Icc t₀ t₁) := by
  rcases l with l | kl
  · exact continuousOn_qCoeff hm ht₀ l
  · have hc : ContinuousOn (h kl.1) (Icc t₀ t₁) := fun t ht =>
      (hh kl.1 t (lt_of_lt_of_le ht₀ ht.1)).continuousAt.continuousWithinAt
    exact (hc.mul (continuousOn_qCoeff hm ht₀ kl.2)).neg

theorem hasDerivAt_aCoeff
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    (hh : ∀ k t, 0 < t → HasDerivAt (h k) (h' k t) t) {t : ℝ} (ht : 0 < t)
    (l : Option (Fin d) ⊕ (Fin d × Option (Fin d))) :
    HasDerivAt (aCoeff G h y l) (aCoeffTime G h h' y l t) t := by
  rcases l with l | kl
  · exact hasDerivAt_qCoeff hm ht l
  · exact ((hh kl.1 t ht).mul (hasDerivAt_qCoeff hm ht kl.2)).neg

/-- **The time derivative `A′`** (a combination). -/
def kernelCoeffATime (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (h h' : Fin d → ℝ → ℝ)
    (y : Vec d) (t : ℝ) (z : Vec d) : ℝ :=
  combFun (Sum.elim (aCoeffTime G h h' y) (aCoeff G h y))
    (Sum.elim (aFun A) fun l => sliceT (aFun A l)) y t z

theorem contDiffOn_kernelCoeffATime_fun (A : Mat d) :
    ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (Sum.elim (aFun A) (fun l => sliceT (aFun A l)) l)
      (Ioi (0 : ℝ) ×ˢ univ)
  | Sum.inl l => contDiffOn_aFun A l
  | Sum.inr l => contDiffOn_sliceT (contDiffOn_aFun A l)

variable (φ : Fin d → Vec d → ℝ)

/-- **`A` (9.59): the regularity fields of the two-scale class** on `[t₀, t₁]`, `t₀ > 0`. -/
theorem kernelCoeffA_regularity (A : Mat d)
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    {h' : Fin d → ℝ → ℝ} (hh : ∀ k t, 0 < t → HasDerivAt (heatAvg φ y k) (h' k t) t)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) :
    (∀ t ∈ Icc t₀ t₁, ContDiff ℝ 1 (kernelCoeffA A G φ y t)) ∧
      ContinuousOn (fun p : ℝ × Vec d => kernelCoeffA A G φ y p.1 p.2) (Icc t₀ t₁ ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × Vec d => gradient (kernelCoeffA A G φ y p.1) p.2)
        (Icc t₀ t₁ ×ˢ univ) := by
  have heq : ∀ t, 0 < t →
      kernelCoeffA A G φ y t = combFun (aCoeff G (heatAvg φ y) y) (aFun A) y t :=
    fun t ht => funext (kernelCoeffA_eq_combFun A G φ y ht)
  have hc := continuousOn_aCoeff (t₁ := t₁) hm hh ht₀
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · rw [heq t (lt_of_lt_of_le ht₀ ht.1)]
    exact (contDiff_combFun (contDiffOn_aFun A) (lt_of_lt_of_le ht₀ ht.1) y).of_le
      (by exact_mod_cast le_top)
  · exact (continuousOn_combFun (contDiffOn_aFun A) ht₀ hc y).congr fun p hp =>
      kernelCoeffA_eq_combFun A G φ y (lt_of_lt_of_le ht₀ hp.1.1) p.2
  · refine (continuousOn_gradient_combFun (contDiffOn_aFun A) ht₀ hc y).congr fun p hp => ?_
    dsimp only
    rw [heq p.1 (lt_of_lt_of_le ht₀ hp.1.1)]

/-- **`A` is differentiable in time at positive times**, with derivative `A′`. -/
theorem hasDerivAt_kernelCoeffA (A : Mat d)
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    {h' : Fin d → ℝ → ℝ} (hh : ∀ k t, 0 < t → HasDerivAt (heatAvg φ y k) (h' k t) t)
    {t : ℝ} (ht : 0 < t) (z : Vec d) :
    HasDerivAt (fun r => kernelCoeffA A G φ y r z)
      (kernelCoeffATime A G (heatAvg φ y) h' y t z) t := by
  refine (hasDerivAt_combFun_time (contDiffOn_aFun A) ht
    (fun l => hasDerivAt_aCoeff hm hh ht l) y z).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with r hr
  exact kernelCoeffA_eq_combFun A G φ y hr z

theorem measurable_aCoeff_clamp
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    (hh : ∀ k t, 0 < t → HasDerivAt (h k) (h' k t) t)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (h01 : t₀ ≤ t₁) (l : Option (Fin d) ⊕ (Fin d × Option (Fin d))) :
    Measurable fun t => aCoeff G h y l (clampTime t₀ t₁ t) :=
  ((continuousOn_aCoeff hm hh ht₀ l).comp_continuous (continuous_clampTime t₀ t₁)
    (clampTime_mem h01)).measurable

theorem measurable_aCoeffTime_clamp
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    (hh : ∀ k t, 0 < t → HasDerivAt (h k) (h' k t) t)
    (hh' : ∀ k t, 0 < t → ContinuousAt (h' k) t)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (h01 : t₀ ≤ t₁) (l : Option (Fin d) ⊕ (Fin d × Option (Fin d))) :
    Measurable fun t => aCoeffTime G h h' y l (clampTime t₀ t₁ t) := by
  rcases l with l | kl
  · exact measurable_qCoeffTime_clamp G y t₀ t₁ l
  · have hcl : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc t₀ t₁) →
        Measurable fun t => f (clampTime t₀ t₁ t) := fun hf =>
      (hf.comp_continuous (continuous_clampTime t₀ t₁) (clampTime_mem h01)).measurable
    have h1 : ContinuousOn (h' kl.1) (Icc t₀ t₁) := fun t ht =>
      (hh' kl.1 t (lt_of_lt_of_le ht₀ ht.1)).continuousWithinAt
    have h2 : ContinuousOn (h kl.1) (Icc t₀ t₁) := fun t ht =>
      (hh kl.1 t (lt_of_lt_of_le ht₀ ht.1)).continuousAt.continuousWithinAt
    exact (((hcl h1).mul (measurable_qCoeff_clamp hm ht₀ h01 kl.2)).add
      ((hcl h2).mul (measurable_qCoeffTime_clamp G y t₀ t₁ kl.2))).neg

/-- **`A` and `A′` at clamped times are jointly measurable.** -/
theorem measurable_kernelCoeffA_clamp (A : Mat d)
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    {h' : Fin d → ℝ → ℝ} (hh : ∀ k t, 0 < t → HasDerivAt (heatAvg φ y k) (h' k t) t)
    (hh' : ∀ k t, 0 < t → ContinuousAt (h' k) t)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (h01 : t₀ ≤ t₁) :
    Measurable (fun p : ℝ × Vec d => kernelCoeffA A G φ y (clampTime t₀ t₁ p.1) p.2) ∧
      Measurable (fun p : ℝ × Vec d =>
        kernelCoeffATime A G (heatAvg φ y) h' y (clampTime t₀ t₁ p.1) p.2) := by
  refine ⟨?_, ?_⟩
  · have hc := measurable_combFun_clamp (contDiffOn_aFun A) ht₀ h01
      (measurable_aCoeff_clamp hm hh ht₀ h01) y
    convert hc using 1
    funext p
    exact kernelCoeffA_eq_combFun A G φ y (lt_of_lt_of_le ht₀ (clampTime_mem h01 p.1).1) p.2
  · refine measurable_combFun_clamp (contDiffOn_kernelCoeffATime_fun A) ht₀ h01 ?_ y
    rintro (l | l)
    · exact measurable_aCoeffTime_clamp hm hh hh' ht₀ h01 l
    · exact measurable_aCoeff_clamp hm hh ht₀ h01 l

theorem intervalIntegrable_aCoeffTime
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    (hh : ∀ k t, 0 < t → HasDerivAt (h k) (h' k t) t)
    (hh' : ∀ k t, 0 < t → ContinuousAt (h' k) t)
    {t₀ t' M : ℝ} (ht₀ : 0 < t₀) (h0 : t₀ ≤ t')
    (hmb : ∀ r ∈ Icc t₀ t', euclideanNorm (deriv (fun τ => greenFirstMoment G τ y) r) ≤ M)
    (l : Option (Fin d) ⊕ (Fin d × Option (Fin d))) :
    IntervalIntegrable (aCoeffTime G h h' y l) volume t₀ t' := by
  rcases l with l | kl
  · exact intervalIntegrable_qCoeffTime h0 hmb l
  · have h1 : ContinuousOn (h' kl.1) (Icc t₀ t') := fun t ht =>
      (hh' kl.1 t (lt_of_lt_of_le ht₀ ht.1)).continuousWithinAt
    have h2 : ContinuousOn (h kl.1) (uIcc t₀ t') := by
      rw [uIcc_of_le h0]
      exact fun t ht => (hh kl.1 t (lt_of_lt_of_le ht₀ ht.1)).continuousAt.continuousWithinAt
    have i1 : IntervalIntegrable (fun t => h' kl.1 t * qCoeff G y kl.2 t) volume t₀ t' :=
      (h1.mul (continuousOn_qCoeff hm ht₀ kl.2)).intervalIntegrable_of_Icc h0
    have i2 : IntervalIntegrable (fun t => h kl.1 t * qCoeffTime G y kl.2 t) volume t₀ t' :=
      (intervalIntegrable_qCoeffTime h0 hmb kl.2).continuousOn_mul h2
    exact (i1.add i2).neg

/-- **`A` is absolutely continuous in time on `[t₀, t₁]`**, `t₀ > 0`, with density `A′`. -/
theorem kernelCoeffA_absCont (A : Mat d)
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    {h' : Fin d → ℝ → ℝ} (hh : ∀ k t, 0 < t → HasDerivAt (heatAvg φ y k) (h' k t) t)
    (hh' : ∀ k t, 0 < t → ContinuousAt (h' k) t)
    {t₀ t₁ M : ℝ} (ht₀ : 0 < t₀)
    (hmb : ∀ r ∈ Icc t₀ t₁, euclideanNorm (deriv (fun τ => greenFirstMoment G τ y) r) ≤ M)
    (z : Vec d) {t' : ℝ} (ht' : t' ∈ Icc t₀ t₁) :
    kernelCoeffA A G φ y t' z =
      kernelCoeffA A G φ y t₀ z + ∫ r in t₀..t', kernelCoeffATime A G (heatAvg φ y) h' y r z := by
  have hint : IntervalIntegrable (fun r => kernelCoeffATime A G (heatAvg φ y) h' y r z)
      volume t₀ t' := by
    refine intervalIntegrable_combFun (contDiffOn_kernelCoeffATime_fun A) ht₀ ht'.1 ?_ y z
    rintro (l | l)
    · exact intervalIntegrable_aCoeffTime hm hh hh' ht₀ ht'.1
        (fun r hr => hmb r ⟨hr.1, hr.2.trans ht'.2⟩) l
    · exact (continuousOn_aCoeff hm hh ht₀ l).intervalIntegrable_of_Icc ht'.1
  have hd : ∀ r ∈ uIcc t₀ t', HasDerivAt (fun r => kernelCoeffA A G φ y r z)
      (kernelCoeffATime A G (heatAvg φ y) h' y r z) r := by
    intro r hr
    rw [uIcc_of_le ht'.1] at hr
    exact hasDerivAt_kernelCoeffA φ A hm hh (lt_of_lt_of_le ht₀ hr.1) z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

theorem bound_aCoeff
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    (hh : ∀ k t, 0 < t → HasDerivAt (h k) (h' k t) t)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (l : Option (Fin d) ⊕ (Fin d × Option (Fin d))) :
    ∃ C, ∀ t ∈ Icc t₀ t₁, |aCoeff G h y l t| ≤ C := by
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuousOn_aCoeff (t₁ := t₁) hm hh ht₀ l)
  exact ⟨C, fun t ht => by simpa [Real.norm_eq_abs] using hC t ht⟩

theorem bound_aCoeffTime
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    (hh : ∀ k t, 0 < t → HasDerivAt (h k) (h' k t) t)
    (hh' : ∀ k t, 0 < t → ContinuousAt (h' k) t)
    {t₀ t₁ M : ℝ} (ht₀ : 0 < t₀)
    (hmb : ∀ r ∈ Icc t₀ t₁, euclideanNorm (deriv (fun τ => greenFirstMoment G τ y) r) ≤ M)
    (l : Option (Fin d) ⊕ (Fin d × Option (Fin d))) :
    ∃ C, ∀ t ∈ Icc t₀ t₁, |aCoeffTime G h h' y l t| ≤ C := by
  rcases l with l | kl
  · exact bound_qCoeffTime hmb l
  · have cb : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc t₀ t₁) → ∃ C, ∀ t ∈ Icc t₀ t₁, |f t| ≤ C :=
      fun hf => by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
        exact ⟨C, fun t ht => by simpa [Real.norm_eq_abs] using hC t ht⟩
    obtain ⟨C₁, h1⟩ := cb (f := h' kl.1) fun t ht =>
      (hh' kl.1 t (lt_of_lt_of_le ht₀ ht.1)).continuousWithinAt
    obtain ⟨C₂, h2⟩ := cb (f := h kl.1) fun t ht =>
      (hh kl.1 t (lt_of_lt_of_le ht₀ ht.1)).continuousAt.continuousWithinAt
    obtain ⟨C₃, h3⟩ := bound_qCoeff hm ht₀ (t₁ := t₁) kl.2
    obtain ⟨C₄, h4⟩ := bound_qCoeffTime hmb kl.2
    refine ⟨C₁ * C₃ + C₂ * C₄, fun t ht => ?_⟩
    simp only [aCoeffTime, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add
      (mul_le_mul (h1 t ht) (h3 t ht) (abs_nonneg _) ((abs_nonneg _).trans (h1 t ht)))
      (mul_le_mul (h2 t ht) (h4 t ht) (abs_nonneg _) ((abs_nonneg _).trans (h2 t ht)))

theorem gaussClass_aFun {A : Mat d} (hsymm : A.transpose = A)
    (l : Option (Fin d) ⊕ (Fin d × Option (Fin d))) : GaussClass A (aFun A l) := by
  rcases l with l | kl
  · exact gaussClass_qFun hsymm l
  · exact (gaussClass_qFun hsymm kl.2).sliceD hsymm kl.1

/-- **`A` (9.59): the growth field of the two-scale class** on `[t₀, t₁]`, `t₀ > 0`:
`|A| + |∇A| + |A′| ≤ M(1 + |z|)^N`. -/
theorem kernelCoeffA_growth {A : Mat d} (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ)
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    {h' : Fin d → ℝ → ℝ} (hh : ∀ k t, 0 < t → HasDerivAt (heatAvg φ y k) (h' k t) t)
    (hh' : ∀ k t, 0 < t → ContinuousAt (h' k) t)
    {t₀ t₁ M : ℝ} (ht₀ : 0 < t₀)
    (hmb : ∀ r ∈ Icc t₀ t₁, euclideanNorm (deriv (fun τ => greenFirstMoment G τ y) r) ≤ M) :
    PolyBound t₀ t₁ fun t z => |kernelCoeffA A G φ y t z| +
      euclideanNorm (gradient (kernelCoeffA A G φ y t) z) +
        |kernelCoeffATime A G (heatAvg φ y) h' y t z| := by
  have hG := gaussClass_aFun hsymm (A := A)
  have h₁ := polyBound_combFun (bound_aCoeff hm hh ht₀ (t₁ := t₁))
    (fun l => (hG l).growth hsymm hA hΛ ht₀) y
  have h₂ : ∀ i : Fin d, PolyBound t₀ t₁ fun t z =>
      |combFun (aCoeff G (heatAvg φ y) y) (fun l => sliceD i (aFun A l)) y t z| := fun i =>
    polyBound_combFun (bound_aCoeff hm hh ht₀ (t₁ := t₁))
      (fun l => ((hG l).sliceD hsymm i).growth hsymm hA hΛ ht₀) y
  have h₃ := polyBound_combFun
    (c := Sum.elim (aCoeffTime G (heatAvg φ y) h' y) (aCoeff G (heatAvg φ y) y))
    (H := Sum.elim (aFun A) fun l => sliceT (aFun A l)) (t₀ := t₀) (t₁ := t₁)
    (by
      rintro (l | l)
      exacts [bound_aCoeffTime hm hh hh' ht₀ hmb l, bound_aCoeff hm hh ht₀ l])
    (by
      rintro (l | l)
      · exact (hG l).growth hsymm hA hΛ ht₀
      · exact (hG l).sliceT.growth hsymm hA hΛ ht₀) y
  refine ((h₁.add (PolyBound.sum h₂)).add h₃).mono fun t ht z => ?_
  have htpos : 0 < t := lt_of_lt_of_le ht₀ ht.1
  have e : kernelCoeffA A G φ y t = combFun (aCoeff G (heatAvg φ y) y) (aFun A) y t :=
    funext (kernelCoeffA_eq_combFun A G φ y htpos)
  have hgrad := euclideanNorm_le_sum_abs_apply
    (gradient (combFun (aCoeff G (heatAvg φ y) y) (aFun A) y t) z)
  have hsum : ∑ j, |gradient (combFun (aCoeff G (heatAvg φ y) y) (aFun A) y t) z j| =
      ∑ i, |combFun (aCoeff G (heatAvg φ y) y) (fun l => sliceD i (aFun A l)) y t z| :=
    Finset.sum_congr rfl fun j _ =>
      congrArg abs (coordinateDerivative_combFun (contDiffOn_aFun A) htpos y z j)
  rw [e]
  unfold kernelCoeffATime
  linarith

end Coeff

/-! ## The heat averages of a potential with the heat calculus -/

/-- **The heat averages `h(t) = (φ ∗ Φ(t, ·))(y)` are differentiable at positive times**, with the
continuous derivative `∫ φ(x) ∂ₜΦ(t, x − y) dx`, for a potential with the heat calculus of Section
4.4 (`HeatCalculusData`; almost surely true for the correctors, `Corrector.ae_heatCalculusData`). -/
theorem hasDerivAt_correctorHeatAverage {f : Vec d → ℝ} {g : Vec d → Vec d}
    (H : HeatCalculusData f g) (y : Vec d) :
    (∀ t, 0 < t → HasDerivAt (fun s => correctorHeatAverage f s y)
      (heatAverageTimeDeriv f t y) t) ∧
      ∀ t, 0 < t → ContinuousAt (fun s => heatAverageTimeDeriv f s y) t := by
  have hK : ∀ s : ℝ, 0 < s → HasHeatAverage f s y := by
    intro s hs
    have hi := integrable_euclideanHeatKernel_sub_mul (t := s) hs one_pos H.aestronglyMeasurable
      (H.lintegral_expMask_lt_top 1 one_pos) y
    refine hi.congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [mul_comm, ← euclideanHeatKernel_neg, neg_sub]
  refine ⟨fun t ht => ?_, fun t ht => continuousAt_heatAverageTimeDeriv hK ht⟩
  refine (hasDerivAt_heatKernelConvolution_of_hasHeatAverage hK ht).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  simp only [heatKernelConvolution, hs.ne', ite_false, correctorHeatAverage]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [← euclideanHeatKernel_neg, neg_sub]

/-! ## The coefficients of `K` and `K̃` in the two-scale class -/

section Assembly

variable {A : Mat d} {G : ℝ → Vec d → Vec d → ℝ} {φ : Fin d → Vec d → ℝ} {y : Vec d}
  {h' : Fin d → ℝ → ℝ}

/-- **The coefficients of `K` (9.59) are in the two-scale class on `[t₀, t₁]`**, `t₀ > 0`
(`IsTwoScaleCoefficients` of `duhamelTwoScale_statement`), at times clamped to `[t₀, t₁]` (the class asks for joint
measurability on all of `ℝ × ℝ^d`): from the differentiability of `t ↦ m(t, y)` and the bound
(9.63) on `∂ₜm` (Lemma 9.14), and the regularity of the heat averages `h_k`. -/
theorem kernel_isTwoScaleCoefficients (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ)
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    (hh : ∀ k t, 0 < t → HasDerivAt (heatAvg φ y k) (h' k t) t)
    (hh' : ∀ k t, 0 < t → ContinuousAt (h' k) t)
    {t₀ t₁ M : ℝ} (ht₀ : 0 < t₀) (h01 : t₀ ≤ t₁)
    (hmb : ∀ r ∈ Icc t₀ t₁, euclideanNorm (deriv (fun τ => greenFirstMoment G τ y) r) ≤ M) :
    IsTwoScaleCoefficients t₀ t₁
      (fun t z => kernelCoeffA A G φ y (clampTime t₀ t₁ t) z)
      (fun t z => kernelCoeffATime A G (heatAvg φ y) h' y (clampTime t₀ t₁ t) z)
      (fun k t z => kernelCoeffB A G y k (clampTime t₀ t₁ t) z)
      (fun k t z => kernelCoeffBTime A G y k (clampTime t₀ t₁ t) z) := by
  have rA := kernelCoeffA_regularity (t₁ := t₁) φ A hm hh ht₀
  have rB := fun k => kernelCoeffB_regularity (t₁ := t₁) A hm ht₀ k
  have mA := measurable_kernelCoeffA_clamp φ A hm hh hh' ht₀ h01
  have mB := fun k => measurable_kernelCoeffB_clamp A hm ht₀ h01 k
  have hc : ∀ t ∈ Icc t₀ t₁, clampTime t₀ t₁ t = t := fun t ht => clampTime_of_mem ht
  refine ⟨fun t ht => ?_, ?_, ⟨mA.2, fun k => (mB k).2⟩, fun z t' ht' => ?_, ?_⟩
  · simp only [hc t ht]
    exact ⟨rA.1 t ht, fun k => (rB k).1 t ht⟩
  · refine ⟨rA.2.1.congr fun p hp => ?_, rA.2.2.congr fun p hp => ?_,
      fun k => ⟨(rB k).2.1.congr fun p hp => ?_, (rB k).2.2.congr fun p hp => ?_⟩⟩ <;>
    simp only [hc p.1 hp.1]
  · have hi : ∀ {F : ℝ → ℝ}, (∫ r in t₀..t', F (clampTime t₀ t₁ r)) = ∫ r in t₀..t', F r :=
      fun {F} => intervalIntegral.integral_congr fun r hr => by
        rw [uIcc_of_le ht'.1] at hr
        simp only [hc r ⟨hr.1, hr.2.trans ht'.2⟩]
    simp only [hc t' ht', hc t₀ ⟨le_rfl, h01⟩]
    refine ⟨?_, fun k => ?_⟩
    · rw [hi (F := fun r => kernelCoeffATime A G (heatAvg φ y) h' y r z)]
      exact kernelCoeffA_absCont φ A hm hh hh' ht₀ hmb z ht'
    · rw [hi (F := fun r => kernelCoeffBTime A G y k r z)]
      exact kernelCoeffB_absCont A hm ht₀ hmb k z ht'
  · obtain ⟨M', N, hMN⟩ := (kernelCoeffA_growth φ hsymm hA hΛ hm hh hh' ht₀ hmb).add
      (PolyBound.sum fun k => kernelCoeffB_growth hsymm hA hΛ hm ht₀ hmb k)
    refine ⟨M', N, fun t ht z => ?_⟩
    simp only [hc t ht]
    have hle := hMN t ht z
    have hnn : ∀ k, 0 ≤ |kernelCoeffB A G y k t z| +
        euclideanNorm (gradient (kernelCoeffB A G y k t) z) + |kernelCoeffBTime A G y k t z| :=
      fun k => by positivity [euclidNorm_nonneg (gradient (kernelCoeffB A G y k t) z)]
    have hsum0 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hnn k
    have hA0 : 0 ≤ |kernelCoeffA A G φ y t z| +
        euclideanNorm (gradient (kernelCoeffA A G φ y t) z) +
          |kernelCoeffATime A G (heatAvg φ y) h' y t z| := by
      positivity [euclidNorm_nonneg (gradient (kernelCoeffA A G φ y t) z)]
    refine ⟨by linarith, fun k => ?_⟩
    have hk := Finset.single_le_sum (f := fun k => |kernelCoeffB A G y k t z| +
        euclideanNorm (gradient (kernelCoeffB A G y k t) z) + |kernelCoeffBTime A G y k t z|)
      (fun k _ => hnn k) (Finset.mem_univ k)
    linarith

/-- **The coefficients of `K̃ = τK + (1 − τ)K̄` (9.83) are in the two-scale class on
`[t₀, t₁]`**, `t₀ > 0`, with `τ` the printed cut-off of (9.83) (for every `s`; `s ∈ [1, 2)` is
proved without it, erratum L919-tau) and `K̄` the expansion at the terminal time `T`
(`terminalExpansion`). -/
theorem combo_isTwoScaleCoefficients (hsymm : A.transpose = A) {Λ : ℝ}
    (hA : HomogenizedMatrixBounds A Λ) (hΛ : 0 < Λ)
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    (hh : ∀ k t, 0 < t → HasDerivAt (heatAvg φ y k) (h' k t) t)
    (hh' : ∀ k t, 0 < t → ContinuousAt (h' k) t)
    {t₀ t₁ M : ℝ} (ht₀ : 0 < t₀) (h01 : t₀ ≤ t₁)
    (hmb : ∀ r ∈ Icc t₀ t₁, euclideanNorm (deriv (fun τ => greenFirstMoment G τ y) r) ≤ M)
    (t s T : ℝ) (x : Vec d) :
    IsTwoScaleCoefficients t₀ t₁
      (combo (cutoff t s) (fun t z => kernelCoeffA A G φ y (clampTime t₀ t₁ t) z)
        (terminalCoeffA A G φ T x y))
      (comboTime (cutoff t s) (cutoffDeriv t s)
        (fun t z => kernelCoeffA A G φ y (clampTime t₀ t₁ t) z)
        (fun t z => kernelCoeffATime A G (heatAvg φ y) h' y (clampTime t₀ t₁ t) z)
        (terminalCoeffA A G φ T x y))
      (fun k => combo (cutoff t s) (fun t z => kernelCoeffB A G y k (clampTime t₀ t₁ t) z)
        (terminalCoeffB A G T x y k))
      (fun k => comboTime (cutoff t s) (cutoffDeriv t s)
        (fun t z => kernelCoeffB A G y k (clampTime t₀ t₁ t) z)
        (fun t z => kernelCoeffBTime A G y k (clampTime t₀ t₁ t) z)
        (terminalCoeffB A G T x y k)) := by
  have hc : ∀ r ∈ Ioo t₀ t₁, clampTime t₀ t₁ r = r := fun r hr =>
    clampTime_of_mem (Ioo_subset_Icc_self hr)
  obtain ⟨ha₀, hb₀, hg₀⟩ := terminalCoeff_hyps A G φ T x y
  refine isTwoScaleCoefficients_combo (continuous_cutoff t s) (hasDerivWithinAt_cutoff t s)
    (measurable_cutoffDeriv t s) (cutoff_mem_Icc t s) (abs_cutoffDeriv_le t s)
    (kernel_isTwoScaleCoefficients hsymm hA hΛ hm hh hh' ht₀ h01 hmb) ?_ ?_
    (measurable_kernelCoeffA_clamp φ A hm hh hh' ht₀ h01).1
    (fun k => (measurable_kernelCoeffB_clamp A hm ht₀ h01 k).1) ha₀ hb₀ hg₀
  · intro z r hr
    rw [hc r hr]
    refine (hasDerivAt_kernelCoeffA φ A hm hh (lt_of_lt_of_le ht₀ hr.1.le) z).congr_of_eventuallyEq
      ?_
    filter_upwards [clampTime_eventuallyEq hr] with r' hr'
    rw [hr', id]
  · intro k z r hr
    rw [hc r hr]
    refine (hasDerivAt_kernelCoeffB A hm k (lt_of_lt_of_le ht₀ hr.1.le) z).congr_of_eventuallyEq
      ?_
    filter_upwards [clampTime_eventuallyEq hr] with r' hr'
    rw [hr', id]

end Assembly

end Lemma919

end QSH
