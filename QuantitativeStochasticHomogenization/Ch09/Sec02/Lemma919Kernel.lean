import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919Coeff

/-!
# Lemma 9.19, setup (third part): smoothness of `P̄` in space-time, for `K` in the two-scale class

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, pp. 381–382: the identity (9.84) is
applied to `K` (9.59) and to `K̃`; this needs the coefficients `A = Q − ∑_k (φ_{e_k} ∗ Φ(t′, ·))(y) ∂_{x_k}Q`,
`B_k = ∂_{x_k}Q` of `K` (`kernelCoeffA`, `kernelCoeffB`) in the class `IsTwoScaleCoefficients` of
`duhamelTwoScale_statement`, which uses the space-time regularity of `Q` (9.57), hence of `P̄`.

Contents (first part of this file):
* `contDiffAt_homogenizedHeatKernel_joint`: `(t, x) ↦ P̄(t, x)` is `C^∞` at positive times;
* `coordinateDerivative_slice`, `deriv_slice`: a partial derivative of a differentiable function of
  `(t, x)` is its derivative applied to `(0, e_i)`, resp. `(1, 0)`;
* `contDiffOn_coordinateDerivative_slice`, `contDiffOn_deriv_slice`: hence partial derivatives of a
  `C^∞` function on an open set are `C^∞` there (jointly continuous, as the class asks).

Second part (step 3 of the setup, for `B_k`):
* `combFun c H y t z = ∑_l c_l(t) H_l(t, z − y)`, with `H_l` `C^∞` on `(0, ∞) × ℝ^d`: it is `C^∞`
  in `z` (`contDiff_combFun`), its spatial derivatives are combinations
  (`coordinateDerivative_combFun`, `gradient_combFun`), it and its gradient are jointly continuous
  on `[t₀, t₁] × ℝ^d`, `t₀ > 0`, for continuous `c_l` (`continuousOn_combFun`,
  `continuousOn_gradient_combFun`), and its time derivative is a combination
  (`hasDerivAt_combFun_time`);
* `Q = P̄ − ∑_j m_j ∂_jP̄` (9.57) and `B_k = ∂_{x_k}Q` are combinations
  (`firstMomentHeatKernel_eq_combFun`, `kernelCoeffB_eq_combFun`);
* `kernelCoeffB_regularity`: the fields `contDiff` and `continuousOn` of the two-scale class for
  `B_k`, from the differentiability of `t ↦ m(t, y)` (the first conjunct of Lemma 9.14);
* `kernelCoeffBTime`, `hasDerivAt_kernelCoeffB`: the time derivative `B′_k` at positive times;
* `clampTime` (the time clamped to `[t₀, t₁]`) and `measurable_kernelCoeffB_clamp`: `B_k` and `B′_k`
  at clamped times are jointly measurable on `ℝ × ℝ^d` (the class and `isTwoScaleCoefficients_combo`
  ask for global measurability; `P̄` itself is not continuous across `t = 0`);
* `intervalIntegrable_combFun`, `deriv_greenFirstMoment_le` (the bound (9.63) on `∂ₜm` on `[t₀, t₁]`) and
  `kernelCoeffB_absCont`: `B_k(t′) = B_k(t₀) + ∫_{t₀}^{t′} B′_k`, the field `absCont` of the class.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

/-- **`P̄` is smooth in `(t, x)` at positive times.** -/
theorem contDiffAt_homogenizedHeatKernel_joint (A : Mat d) (p : ℝ × Vec d) (hp : 0 < p.1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × Vec d => homogenizedHeatKernel A w.1 w.2) p := by
  have hbase : 4 * Real.pi * p.1 ≠ 0 := by positivity
  have hden : 4 * p.1 ≠ 0 := by positivity
  have hs : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × Vec d => dot w.2 (A⁻¹.mulVec w.2)) p := by
    simp only [dot, Matrix.mulVec, dotProduct]
    fun_prop
  have hpow : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : ℝ × Vec d => (4 * Real.pi * w.1) ^ (-(d : ℝ) / 2)) p :=
    (show ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ × Vec d => 4 * Real.pi * w.1) p by
      fun_prop).rpow_const_of_ne hbase
  have hexp : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun w : ℝ × Vec d => Real.exp (-(dot w.2 (A⁻¹.mulVec w.2)) / (4 * w.1))) p :=
    (hs.neg.div (by fun_prop) hden).exp
  unfold homogenizedHeatKernel
  exact (hpow.mul contDiffAt_const).mul hexp

/-- `P̄` is `C^∞` on `(0, ∞) × ℝ^d`. -/
theorem contDiffOn_homogenizedHeatKernel_joint (A : Mat d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun w : ℝ × Vec d => homogenizedHeatKernel A w.1 w.2)
      (Ioi (0 : ℝ) ×ˢ univ) := fun p hp =>
  (contDiffAt_homogenizedHeatKernel_joint A p hp.1).contDiffWithinAt

/-- A spatial partial derivative is the space-time derivative applied to `(0, e_i)`. -/
theorem coordinateDerivative_slice {F : ℝ × Vec d → ℝ} {p : ℝ × Vec d}
    (hF : DifferentiableAt ℝ F p) (i : Fin d) :
    coordinateDerivative i (fun x' => F (p.1, x')) p.2 = fderiv ℝ F p (0, unitVector i) := by
  have h : HasFDerivAt (fun x' : Vec d => F (p.1, x'))
      ((fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ (Vec d))) p.2 :=
    hF.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  simp only [coordinateDerivative, h.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply]

/-- The time derivative is the space-time derivative applied to `(1, 0)`. -/
theorem deriv_slice {F : ℝ × Vec d → ℝ} {p : ℝ × Vec d} (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun τ => F (τ, p.2)) (fderiv ℝ F p (1, 0)) p.1 := by
  have h : HasFDerivAt (fun τ : ℝ => F (τ, p.2))
      ((fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ ℝ (Vec d))) p.1 :=
    hF.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2)
  simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using h.hasDerivAt

/-- **Spatial partial derivatives of a `C^∞` function on an open set are `C^∞` there.** -/
theorem contDiffOn_coordinateDerivative_slice {F : ℝ × Vec d → ℝ} {U : Set (ℝ × Vec d)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) (i : Fin d) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Vec d => coordinateDerivative i (fun x' => F (p.1, x')) p.2) U := by
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ F p) U :=
    hF.fderiv_of_isOpen hU (by simp)
  refine (hd.clm_apply (contDiffOn_const (c := ((0 : ℝ), unitVector i)))).congr fun p hp => ?_
  exact coordinateDerivative_slice
    ((hF.differentiableOn (by simp) p hp).differentiableAt (hU.mem_nhds hp)) i

/-- **The time derivative of a `C^∞` function on an open set is `C^∞` there.** -/
theorem contDiffOn_deriv_slice {F : ℝ × Vec d → ℝ} {U : Set (ℝ × Vec d)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec d => deriv (fun τ => F (τ, p.2)) p.1) U := by
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun p => fderiv ℝ F p) U :=
    hF.fderiv_of_isOpen hU (by simp)
  refine (hd.clm_apply (contDiffOn_const (c := ((1 : ℝ), (0 : Vec d))))).congr fun p hp => ?_
  exact (deriv_slice
    ((hF.differentiableOn (by simp) p hp).differentiableAt (hU.mem_nhds hp))).deriv

/-! ## Space-time combinations `∑_l c_l(t) H_l(t, z − y)` -/

/-- The spatial partial derivative `∂_{x_i}F(t, x)` of a function of `(t, x)`. -/
def sliceD (i : Fin d) (F : ℝ × Vec d → ℝ) (p : ℝ × Vec d) : ℝ :=
  coordinateDerivative i (fun x' => F (p.1, x')) p.2

/-- The time derivative `∂ₜF(t, x)` of a function of `(t, x)`. -/
def sliceT (F : ℝ × Vec d → ℝ) (p : ℝ × Vec d) : ℝ :=
  deriv (fun τ => F (τ, p.2)) p.1

theorem isOpen_posTime : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (Vec d))) :=
  isOpen_Ioi.prod isOpen_univ

theorem contDiffOn_sliceD {F : ℝ × Vec d → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioi (0 : ℝ) ×ˢ univ)) (i : Fin d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (sliceD i F) (Ioi (0 : ℝ) ×ˢ univ) :=
  contDiffOn_coordinateDerivative_slice isOpen_posTime hF i

theorem contDiffOn_sliceT {F : ℝ × Vec d → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioi (0 : ℝ) ×ˢ univ)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (sliceT F) (Ioi (0 : ℝ) ×ˢ univ) :=
  contDiffOn_deriv_slice isOpen_posTime hF

/-- **A combination `∑_l c_l(t) H_l(t, z − y)`** of space-time functions `H_l` with time
coefficients `c_l`. -/
def combFun {ι : Type*} [Fintype ι] (c : ι → ℝ → ℝ) (H : ι → ℝ × Vec d → ℝ) (y : Vec d)
    (t : ℝ) (z : Vec d) : ℝ :=
  ∑ l, c l t * H l (t, z - y)

variable {ι : Type*} [Fintype ι]

theorem contDiff_slice_sub {F : ℝ × Vec d → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioi (0 : ℝ) ×ˢ univ)) {t : ℝ} (ht : 0 < t) (y : Vec d) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => F (t, z - y)) :=
  hF.comp_contDiff (contDiff_const.prodMk (contDiff_id.sub contDiff_const))
    (fun _ => ⟨ht, mem_univ _⟩)

theorem hasFDerivAt_slice_sub {F : ℝ × Vec d → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioi (0 : ℝ) ×ˢ univ)) {t : ℝ} (ht : 0 < t) (y z : Vec d) :
    HasFDerivAt (fun z' => F (t, z' - y)) (fderiv ℝ (fun x' => F (t, x')) (z - y)) z := by
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun x' => F (t, x')) := by
    simpa using contDiff_slice_sub hF ht 0
  have h := ((hφ.differentiable (by simp)) (z - y)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).sub_const y)
  simp only [ContinuousLinearMap.comp_id] at h
  exact h

theorem contDiff_combFun {c : ι → ℝ → ℝ} {H : ι → ℝ × Vec d → ℝ}
    (hH : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (H l) (Ioi (0 : ℝ) ×ˢ univ)) {t : ℝ} (ht : 0 < t)
    (y : Vec d) : ContDiff ℝ (⊤ : ℕ∞) (combFun c H y t) := by
  show ContDiff ℝ _ (fun z => ∑ l, c l t * H l (t, z - y))
  exact ContDiff.sum fun l _ => contDiff_const.mul (contDiff_slice_sub (hH l) ht y)

/-- **The spatial derivative of a combination** is the combination of the spatial derivatives. -/
theorem coordinateDerivative_combFun {c : ι → ℝ → ℝ} {H : ι → ℝ × Vec d → ℝ}
    (hH : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (H l) (Ioi (0 : ℝ) ×ˢ univ)) {t : ℝ} (ht : 0 < t)
    (y z : Vec d) (k : Fin d) :
    coordinateDerivative k (combFun c H y t) z = combFun c (fun l => sliceD k (H l)) y t z := by
  have h0 := HasFDerivAt.sum (u := Finset.univ) fun l _ =>
      (hasFDerivAt_slice_sub (hH l) ht y z).const_mul (c l t)
  have h : HasFDerivAt (combFun c H y t)
      (∑ l, c l t • fderiv ℝ (fun x' => H l (t, x')) (z - y)) z := by
    convert h0 using 1
    funext z'
    simp only [combFun, Finset.sum_apply]
  rw [coordinateDerivative, h.fderiv]
  simp only [combFun, sliceD, coordinateDerivative, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul]

theorem gradient_combFun {c : ι → ℝ → ℝ} {H : ι → ℝ × Vec d → ℝ}
    (hH : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (H l) (Ioi (0 : ℝ) ×ˢ univ)) {t : ℝ} (ht : 0 < t)
    (y z : Vec d) :
    gradient (combFun c H y t) z = fun i => combFun c (fun l => sliceD i (H l)) y t z :=
  funext fun i => coordinateDerivative_combFun hH ht y z i

/-- **A combination is jointly continuous** on `[t₀, t₁] × ℝ^d`, `t₀ > 0`, if its coefficients are
continuous on `[t₀, t₁]`. -/
theorem continuousOn_combFun {c : ι → ℝ → ℝ} {H : ι → ℝ × Vec d → ℝ}
    (hH : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (H l) (Ioi (0 : ℝ) ×ˢ univ)) {t₀ t₁ : ℝ} (ht₀ : 0 < t₀)
    (hc : ∀ l, ContinuousOn (c l) (Icc t₀ t₁)) (y : Vec d) :
    ContinuousOn (fun p : ℝ × Vec d => combFun c H y p.1 p.2) (Icc t₀ t₁ ×ˢ univ) := by
  show ContinuousOn (fun p : ℝ × Vec d => ∑ l, c l p.1 * H l (p.1, p.2 - y)) _
  refine continuousOn_finsetSum _ fun l _ => ?_
  refine ((hc l).comp continuousOn_fst fun p hp => hp.1).mul ?_
  refine (hH l).continuousOn.comp
    (by fun_prop : Continuous fun p : ℝ × Vec d => (p.1, p.2 - y)).continuousOn ?_
  intro p hp
  exact ⟨lt_of_lt_of_le ht₀ hp.1.1, mem_univ _⟩

theorem continuousOn_gradient_combFun {c : ι → ℝ → ℝ} {H : ι → ℝ × Vec d → ℝ}
    (hH : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (H l) (Ioi (0 : ℝ) ×ˢ univ)) {t₀ t₁ : ℝ} (ht₀ : 0 < t₀)
    (hc : ∀ l, ContinuousOn (c l) (Icc t₀ t₁)) (y : Vec d) :
    ContinuousOn (fun p : ℝ × Vec d => gradient (combFun c H y p.1) p.2) (Icc t₀ t₁ ×ˢ univ) := by
  refine continuousOn_pi.2 fun i => ?_
  refine (continuousOn_combFun (fun l => contDiffOn_sliceD (hH l) i) ht₀ hc y).congr
    fun p hp => ?_
  exact coordinateDerivative_combFun hH (lt_of_lt_of_le ht₀ hp.1.1) y p.2 i

/-- **The time derivative of a combination**, by the product rule. -/
theorem hasDerivAt_combFun_time {c c' : ι → ℝ → ℝ} {H : ι → ℝ × Vec d → ℝ}
    (hH : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (H l) (Ioi (0 : ℝ) ×ˢ univ)) {t : ℝ} (ht : 0 < t)
    (hc : ∀ l, HasDerivAt (c l) (c' l t) t) (y z : Vec d) :
    HasDerivAt (fun τ => combFun c H y τ z)
      (combFun (Sum.elim c' c) (Sum.elim H fun l => sliceT (H l)) y t z) t := by
  have hmem : ((t, z - y) : ℝ × Vec d) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set (Vec d)) := ⟨ht, mem_univ _⟩
  have hl : ∀ l, HasDerivAt (fun τ => H l (τ, z - y)) (sliceT (H l) (t, z - y)) t := by
    intro l
    have hd : DifferentiableAt ℝ (H l) (t, z - y) :=
      ((hH l).differentiableOn (by simp) _ hmem).differentiableAt (isOpen_posTime.mem_nhds hmem)
    exact (deriv_slice hd).differentiableAt.hasDerivAt
  have h0 := HasDerivAt.sum (u := Finset.univ) fun l _ => (hc l).mul (hl l)
  convert h0 using 1
  · funext τ
    simp only [combFun, Finset.sum_apply, Pi.mul_apply]
  simp only [combFun, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]

/-! ## `Q` (9.57) and `B_k = ∂_{x_k}Q` as combinations -/

/-- `P̄` as a function of `(t, x)`. -/
def kernelST (A : Mat d) (p : ℝ × Vec d) : ℝ := homogenizedHeatKernel A p.1 p.2

/-- The time coefficients of `Q = P̄ − ∑_j m_j ∂_jP̄`. -/
def qCoeff (G : ℝ → Vec d → Vec d → ℝ) (y : Vec d) : Option (Fin d) → ℝ → ℝ
  | none => fun _ => 1
  | some j => fun t => -greenFirstMoment G t y j

/-- The space-time functions of `Q = P̄ − ∑_j m_j ∂_jP̄`. -/
def qFun (A : Mat d) : Option (Fin d) → ℝ × Vec d → ℝ
  | none => kernelST A
  | some j => sliceD j (kernelST A)

theorem contDiffOn_qFun (A : Mat d) (l : Option (Fin d)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (qFun A l) (Ioi (0 : ℝ) ×ˢ univ) := by
  cases l with
  | none => exact contDiffOn_homogenizedHeatKernel_joint A
  | some j => exact contDiffOn_sliceD (contDiffOn_homogenizedHeatKernel_joint A) j

theorem firstMomentHeatKernel_eq_combFun (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (t : ℝ)
    (x y : Vec d) : firstMomentHeatKernel A G t x y = combFun (qCoeff G y) (qFun A) y t x := by
  simp only [combFun, Fintype.sum_option, qCoeff, qFun, firstMomentHeatKernel, dot, gradient,
    sliceD, kernelST, one_mul, neg_mul, Finset.sum_neg_distrib]
  ring

theorem kernelCoeffB_eq_combFun (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (y : Vec d)
    (k : Fin d) {t : ℝ} (ht : 0 < t) (z : Vec d) :
    kernelCoeffB A G y k t z = combFun (qCoeff G y) (fun l => sliceD k (qFun A l)) y t z := by
  have h : (fun x' => firstMomentHeatKernel A G t x' y) = combFun (qCoeff G y) (qFun A) y t :=
    funext fun x' => firstMomentHeatKernel_eq_combFun A G t x' y
  rw [kernelCoeffB, h]
  exact coordinateDerivative_combFun (contDiffOn_qFun A) ht y z k

/-- The coefficients `-m_j(t, y)` of `Q` are continuous at positive times, given the
differentiability of `t ↦ m(t, y)` (the first conjunct of Lemma 9.14). -/
theorem continuousOn_qCoeff {G : ℝ → Vec d → Vec d → ℝ} {y : Vec d}
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (l : Option (Fin d)) :
    ContinuousOn (qCoeff G y l) (Icc t₀ t₁) := by
  cases l with
  | none => exact continuousOn_const
  | some j =>
    intro t ht
    exact ((continuous_apply j).continuousAt.comp
      (hm t (lt_of_lt_of_le ht₀ ht.1)).continuousAt).neg.continuousWithinAt

/-- **`B_k = ∂_{x_k}Q` (9.59): the regularity fields of the two-scale class** on `[t₀, t₁]`,
`t₀ > 0`: `C¹` in space, and `B_k`, `∇B_k` jointly continuous. -/
theorem kernelCoeffB_regularity (A : Mat d) {G : ℝ → Vec d → Vec d → ℝ} {y : Vec d}
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (k : Fin d) :
    (∀ t ∈ Icc t₀ t₁, ContDiff ℝ 1 (kernelCoeffB A G y k t)) ∧
      ContinuousOn (fun p : ℝ × Vec d => kernelCoeffB A G y k p.1 p.2) (Icc t₀ t₁ ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × Vec d => gradient (kernelCoeffB A G y k p.1) p.2)
        (Icc t₀ t₁ ×ˢ univ) := by
  have hH : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (sliceD k (qFun A l)) (Ioi (0 : ℝ) ×ˢ univ) :=
    fun l => contDiffOn_sliceD (contDiffOn_qFun A l) k
  have heq : ∀ t, 0 < t →
      kernelCoeffB A G y k t = combFun (qCoeff G y) (fun l => sliceD k (qFun A l)) y t :=
    fun t ht => funext (kernelCoeffB_eq_combFun A G y k ht)
  have hc := continuousOn_qCoeff (t₁ := t₁) hm ht₀
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · rw [heq t (lt_of_lt_of_le ht₀ ht.1)]
    exact (contDiff_combFun hH (lt_of_lt_of_le ht₀ ht.1) y).of_le (by exact_mod_cast le_top)
  · exact (continuousOn_combFun hH ht₀ hc y).congr fun p hp =>
      kernelCoeffB_eq_combFun A G y k (lt_of_lt_of_le ht₀ hp.1.1) p.2
  · refine (continuousOn_gradient_combFun hH ht₀ hc y).congr fun p hp => ?_
    dsimp only
    rw [heq p.1 (lt_of_lt_of_le ht₀ hp.1.1)]

/-! ## The time derivative `B′_k` -/

/-- The time derivatives `-∂ₜm_j(t, y)` of the coefficients of `Q`. -/
def qCoeffTime (G : ℝ → Vec d → Vec d → ℝ) (y : Vec d) : Option (Fin d) → ℝ → ℝ
  | none => fun _ => 0
  | some j => fun t => -deriv (fun τ => greenFirstMoment G τ y) t j

theorem hasDerivAt_qCoeff {G : ℝ → Vec d → Vec d → ℝ} {y : Vec d}
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    {t : ℝ} (ht : 0 < t) (l : Option (Fin d)) :
    HasDerivAt (qCoeff G y l) (qCoeffTime G y l t) t := by
  cases l with
  | none => exact hasDerivAt_const t (1 : ℝ)
  | some j => exact (hasDerivAt_pi.1 (hm t ht).hasDerivAt j).neg

/-- **The time derivative `B′_k = ∂ₜ∂_{x_k}Q`** (a combination). -/
def kernelCoeffBTime (A : Mat d) (G : ℝ → Vec d → Vec d → ℝ) (y : Vec d) (k : Fin d)
    (t : ℝ) (z : Vec d) : ℝ :=
  combFun (Sum.elim (qCoeffTime G y) (qCoeff G y))
    (Sum.elim (fun l => sliceD k (qFun A l)) fun l => sliceT (sliceD k (qFun A l))) y t z

/-- **`B_k` is differentiable in time at positive times**, with derivative `B′_k`. -/
theorem hasDerivAt_kernelCoeffB (A : Mat d) {G : ℝ → Vec d → Vec d → ℝ} {y : Vec d}
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    (k : Fin d) {t : ℝ} (ht : 0 < t) (z : Vec d) :
    HasDerivAt (fun r => kernelCoeffB A G y k r z) (kernelCoeffBTime A G y k t z) t := by
  have hH : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (sliceD k (qFun A l)) (Ioi (0 : ℝ) ×ˢ univ) :=
    fun l => contDiffOn_sliceD (contDiffOn_qFun A l) k
  refine (hasDerivAt_combFun_time hH ht (fun l => hasDerivAt_qCoeff hm ht l) y
    z).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with r hr
  exact kernelCoeffB_eq_combFun A G y k hr z

/-! ## Clamped times, for the joint measurability on all of `ℝ × ℝ^d` -/

/-- The time `t` clamped to `[t₀, t₁]`. -/
def clampTime (t₀ t₁ t : ℝ) : ℝ := max t₀ (min t t₁)

theorem continuous_clampTime (t₀ t₁ : ℝ) : Continuous (clampTime t₀ t₁) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem clampTime_mem {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) (t : ℝ) : clampTime t₀ t₁ t ∈ Icc t₀ t₁ :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

theorem clampTime_of_mem {t₀ t₁ t : ℝ} (ht : t ∈ Icc t₀ t₁) : clampTime t₀ t₁ t = t := by
  rw [clampTime, min_eq_left ht.2, max_eq_right ht.1]

theorem clampTime_eventuallyEq {t₀ t₁ t : ℝ} (ht : t ∈ Ioo t₀ t₁) :
    clampTime t₀ t₁ =ᶠ[𝓝 t] id := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
  exact clampTime_of_mem (Ioo_subset_Icc_self hr)

/-- **A combination at clamped times is jointly measurable** on `ℝ × ℝ^d`. -/
theorem measurable_combFun_clamp {c : ι → ℝ → ℝ} {H : ι → ℝ × Vec d → ℝ}
    (hH : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (H l) (Ioi (0 : ℝ) ×ˢ univ)) {t₀ t₁ : ℝ} (ht₀ : 0 < t₀)
    (h01 : t₀ ≤ t₁) (hc : ∀ l, Measurable fun t => c l (clampTime t₀ t₁ t)) (y : Vec d) :
    Measurable (fun p : ℝ × Vec d => combFun c H y (clampTime t₀ t₁ p.1) p.2) := by
  show Measurable fun p : ℝ × Vec d =>
    ∑ l, c l (clampTime t₀ t₁ p.1) * H l (clampTime t₀ t₁ p.1, p.2 - y)
  refine Finset.measurable_sum _ fun l _ => ((hc l).comp measurable_fst).mul ?_
  have hcont : Continuous fun p : ℝ × Vec d => H l (clampTime t₀ t₁ p.1, p.2 - y) :=
    (hH l).continuousOn.comp_continuous
      (((continuous_clampTime t₀ t₁).comp continuous_fst).prodMk
        (continuous_snd.sub continuous_const))
      fun p => ⟨lt_of_lt_of_le ht₀ (clampTime_mem h01 p.1).1, mem_univ _⟩
  exact hcont.measurable

theorem measurable_qCoeff_clamp {G : ℝ → Vec d → Vec d → ℝ} {y : Vec d}
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (h01 : t₀ ≤ t₁) (l : Option (Fin d)) :
    Measurable fun t => qCoeff G y l (clampTime t₀ t₁ t) :=
  ((continuousOn_qCoeff hm ht₀ l).comp_continuous (continuous_clampTime t₀ t₁)
    (clampTime_mem h01)).measurable

theorem measurable_qCoeffTime_clamp (G : ℝ → Vec d → Vec d → ℝ) (y : Vec d) (t₀ t₁ : ℝ)
    (l : Option (Fin d)) : Measurable fun t => qCoeffTime G y l (clampTime t₀ t₁ t) := by
  cases l with
  | none => exact measurable_const
  | some j =>
    have h1 : Measurable (deriv fun τ => greenFirstMoment G τ y) := measurable_deriv _
    exact ((measurable_pi_iff.1 h1 j).comp (continuous_clampTime t₀ t₁).measurable).neg

theorem contDiffOn_kernelCoeffBTime_fun (A : Mat d) (k : Fin d) :
    ∀ l, ContDiffOn ℝ (⊤ : ℕ∞)
      (Sum.elim (fun l => sliceD k (qFun A l)) (fun l => sliceT (sliceD k (qFun A l))) l)
      (Ioi (0 : ℝ) ×ˢ univ)
  | Sum.inl l => contDiffOn_sliceD (contDiffOn_qFun A l) k
  | Sum.inr l => contDiffOn_sliceT (contDiffOn_sliceD (contDiffOn_qFun A l) k)

/-- **`B_k` and `B′_k` at clamped times are jointly measurable.** -/
theorem measurable_kernelCoeffB_clamp (A : Mat d) {G : ℝ → Vec d → Vec d → ℝ} {y : Vec d}
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    {t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (h01 : t₀ ≤ t₁) (k : Fin d) :
    Measurable (fun p : ℝ × Vec d => kernelCoeffB A G y k (clampTime t₀ t₁ p.1) p.2) ∧
      Measurable (fun p : ℝ × Vec d => kernelCoeffBTime A G y k (clampTime t₀ t₁ p.1) p.2) := by
  refine ⟨?_, ?_⟩
  · have h := measurable_combFun_clamp (fun l => contDiffOn_sliceD (contDiffOn_qFun A l) k) ht₀
      h01 (measurable_qCoeff_clamp hm ht₀ h01) y
    convert h using 1
    funext p
    exact kernelCoeffB_eq_combFun A G y k (lt_of_lt_of_le ht₀ (clampTime_mem h01 p.1).1) p.2
  · refine measurable_combFun_clamp (contDiffOn_kernelCoeffBTime_fun A k) ht₀ h01 ?_ y
    rintro (l | l)
    · exact measurable_qCoeffTime_clamp G y t₀ t₁ l
    · exact measurable_qCoeff_clamp hm ht₀ h01 l

/-! ## The time integral of `B′_k` -/

/-- **A combination is interval integrable in time** on `[t₀, t′]`, `t₀ > 0`, if its coefficients
are. -/
theorem intervalIntegrable_combFun {c : ι → ℝ → ℝ} {H : ι → ℝ × Vec d → ℝ}
    (hH : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (H l) (Ioi (0 : ℝ) ×ˢ univ)) {t₀ t' : ℝ} (ht₀ : 0 < t₀)
    (h : t₀ ≤ t') (hc : ∀ l, IntervalIntegrable (c l) volume t₀ t') (y z : Vec d) :
    IntervalIntegrable (fun r => combFun c H y r z) volume t₀ t' := by
  have hH' : ∀ l, ContinuousOn (fun r => H l (r, z - y)) (uIcc t₀ t') := fun l =>
    (hH l).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn fun r hr => by
      rw [uIcc_of_le h] at hr
      exact ⟨lt_of_lt_of_le ht₀ hr.1, mem_univ _⟩
  have hs := IntervalIntegrable.sum Finset.univ (f := fun l r => c l r * H l (r, z - y))
    fun l _ => (hc l).mul_continuousOn (hH' l)
  convert hs using 1
  funext r
  simp only [combFun, Finset.sum_apply]

/-- The time derivatives of the coefficients of `Q` are interval integrable on `[t₀, t′]`, given a
bound on `∂ₜm` there (from (9.63)). -/
theorem intervalIntegrable_qCoeffTime {G : ℝ → Vec d → Vec d → ℝ} {y : Vec d} {t₀ t' M : ℝ}
    (h : t₀ ≤ t')
    (hmb : ∀ r ∈ Icc t₀ t', euclideanNorm (deriv (fun τ => greenFirstMoment G τ y) r) ≤ M)
    (l : Option (Fin d)) : IntervalIntegrable (qCoeffTime G y l) volume t₀ t' := by
  cases l with
  | none => exact intervalIntegrable_const
  | some j =>
    have h1 : Measurable (deriv fun τ => greenFirstMoment G τ y) := measurable_deriv _
    have hmeas : Measurable (qCoeffTime G y (some j)) := (measurable_pi_iff.1 h1 j).neg
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h]
    refine Measure.integrableOn_of_bounded (M := M) measure_Icc_lt_top.ne
      hmeas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Icc fun r hr => ?_
    rw [Real.norm_eq_abs]
    exact (abs_neg _).le.trans ((abs_apply_le_euclideanNorm _ j).trans (hmb r hr))

/-- The bound `t |∂ₜm(t, y)| ≤ C t^{1/2}` of (9.63) gives `|∂ₜm| ≤ |C| t₁^{1/2} / t₀` on `[t₀, t₁]`. -/
theorem deriv_greenFirstMoment_le {G : ℝ → Vec d → Vec d → ℝ} {y : Vec d} {C t₀ t₁ : ℝ}
    (ht₀ : 0 < t₀)
    (h914 : ∀ t, 0 < t →
      t * euclideanNorm (deriv (fun τ => greenFirstMoment G τ y) t) ≤ C * t ^ (1 / 2 : ℝ)) :
    ∀ r ∈ Icc t₀ t₁, euclideanNorm (deriv (fun τ => greenFirstMoment G τ y) r) ≤
      |C| * t₁ ^ (1 / 2 : ℝ) / t₀ := by
  intro r hr
  have hr0 : 0 < r := lt_of_lt_of_le ht₀ hr.1
  have hN := euclidNorm_nonneg (deriv (fun τ => greenFirstMoment G τ y) r)
  have h1 : C * r ^ (1 / 2 : ℝ) ≤ |C| * t₁ ^ (1 / 2 : ℝ) :=
    mul_le_mul (le_abs_self C) (Real.rpow_le_rpow hr0.le hr.2 (by norm_num))
      (Real.rpow_nonneg hr0.le _) (abs_nonneg C)
  have h2 := le_trans (mul_le_mul_of_nonneg_right hr.1 hN) ((h914 r hr0).trans h1)
  rw [le_div_iff₀ ht₀]
  linarith

/-- **`B_k` is absolutely continuous in time on `[t₀, t₁]`**, `t₀ > 0`, with density `B′_k`
(the field `absCont` of the two-scale class). -/
theorem kernelCoeffB_absCont (A : Mat d) {G : ℝ → Vec d → Vec d → ℝ} {y : Vec d}
    (hm : ∀ t, 0 < t → DifferentiableAt ℝ (fun τ => greenFirstMoment G τ y) t)
    {t₀ t₁ M : ℝ} (ht₀ : 0 < t₀)
    (hmb : ∀ r ∈ Icc t₀ t₁, euclideanNorm (deriv (fun τ => greenFirstMoment G τ y) r) ≤ M)
    (k : Fin d) (z : Vec d) {t' : ℝ} (ht' : t' ∈ Icc t₀ t₁) :
    kernelCoeffB A G y k t' z =
      kernelCoeffB A G y k t₀ z + ∫ r in t₀..t', kernelCoeffBTime A G y k r z := by
  have hint : IntervalIntegrable (fun r => kernelCoeffBTime A G y k r z) volume t₀ t' := by
    refine intervalIntegrable_combFun (contDiffOn_kernelCoeffBTime_fun A k) ht₀ ht'.1 ?_ y z
    rintro (l | l)
    · exact intervalIntegrable_qCoeffTime ht'.1
        (fun r hr => hmb r ⟨hr.1, hr.2.trans ht'.2⟩) l
    · exact (continuousOn_qCoeff hm ht₀ l).intervalIntegrable_of_Icc ht'.1
  have hd : ∀ r ∈ uIcc t₀ t',
      HasDerivAt (fun r => kernelCoeffB A G y k r z) (kernelCoeffBTime A G y k r z) r := by
    intro r hr
    rw [uIcc_of_le ht'.1] at hr
    exact hasDerivAt_kernelCoeffB A hm k (lt_of_lt_of_le ht₀ hr.1) z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

end Lemma919

end QSH
