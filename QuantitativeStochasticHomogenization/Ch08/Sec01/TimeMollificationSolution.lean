import QuantitativeStochasticHomogenization.Ch08.Sec01.TimeMollification

/-!
# The time mollification of a solution is a solution

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.1, Lemma 8.2 (time mollification step).

Let `u` be a weak solution of `∂ₜu = ∇·(a∇u)` in `B_r × (α, β]`, where the coefficient field `a`
does not depend on time, and let `κ ∈ C¹` be a kernel supported in `[0, ε]`. If `w` is an energy
function on `B_{r'} × (α + ε, β]` that agrees with the backward convolution `κ ⋆ₜ u` and whose
gradient is `κ ⋆ₜ ∇u`, then `w` is a weak solution in `B_{r'} × (α + ε, β]`
(`QSH.timeMollify_isParabolicSolution`).

Proof. Fix a test function `φ` supported in `B_{r'} × (α + ε, β)`. For `s ∈ [0, ε]` the shifted
function `φ_s(x, τ) = φ(x, τ + s)` is a test function of `B_r × (α, β)`, and since `a` does not
depend on time, the weak formulation for `u` and `φ_s` is the identity
`∫ κ(s) [∫ (-u ∂ₜφ_s + a∇u·∇φ_s)] ds = 0`. By Fubini and the change of variables `τ = t - s`,
this is the weak formulation for `κ ⋆ₜ u` and `φ`. The integrability needed for Fubini comes from
`u, ∇u ∈ L²` on the cylinder (hence in `L¹`), the boundedness of the derivatives of `φ`, the
boundedness of the entries of `a`, and the boundedness of `κ`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### Fubini in the kernel variable -/

/-- The shear `(s, (x, t)) ↦ (s, (x, t - s))` preserves the product of Lebesgue measures. -/
private theorem measurePreserving_kernelShear :
    MeasurePreserving (fun p : ℝ × (Vec d × ℝ) => (p.1, (p.2.1, p.2.2 - p.1)))
      ((volume : Measure ℝ).prod (volume : Measure (Vec d × ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Vec d × ℝ))) := by
  refine MeasurePreserving.skew_product (μa := (volume : Measure ℝ)) (μb := (volume : Measure ℝ))
    (μc := (volume : Measure (Vec d × ℝ))) (μd := (volume : Measure (Vec d × ℝ)))
    (f := id) (g := fun s (z : Vec d × ℝ) => (z.1, z.2 - s)) (MeasurePreserving.id _) ?_ ?_
  · exact (measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).sub measurable_fst)
  · refine Filter.Eventually.of_forall fun s => ?_
    have h := ((MeasurePreserving.id (volume : Measure (Vec d))).prod
      (measurePreserving_sub_right (volume : Measure ℝ) s)).map_eq
    exact h

/-- Integrability of the kernel-weighted translates of an integrable function. -/
private theorem integrable_kernel_shift {F : Vec d × ℝ → ℝ} (hF : Integrable F volume)
    {κ : ℝ → ℝ} (hκ : Integrable κ volume) :
    Integrable (fun p : ℝ × (Vec d × ℝ) => κ p.1 * F (p.2.1, p.2.2 - p.1))
      ((volume : Measure ℝ).prod (volume : Measure (Vec d × ℝ))) := by
  have h := measurePreserving_kernelShear.integrable_comp_of_integrable
    (g := fun p : ℝ × (Vec d × ℝ) => κ p.1 * F p.2) (hκ.mul_prod hF)
  exact h

/-- The integrand, in the variables `(s, z)`, of the weak formulation against the translates of the
solution: the zero-order term `-(F₀ ⋆ T)` and the flux terms `Σ_{i,j} (F_j ⋆ ·) m_{ij}`. -/
private def mollPair (κ : ℝ → ℝ) (F0 : Vec d × ℝ → ℝ) (Fj : Fin d → Vec d × ℝ → ℝ)
    (T : Vec d × ℝ → ℝ) (m : Fin d → Fin d → Vec d × ℝ → ℝ) (s : ℝ) (z : Vec d × ℝ) : ℝ :=
  -(κ s * F0 (z.1, z.2 - s) * T z) + ∑ i, ∑ j, κ s * Fj j (z.1, z.2 - s) * m i j z

private theorem mollPair_facts {κ : ℝ → ℝ} (hκ : Integrable κ volume)
    {F0 : Vec d × ℝ → ℝ} (hF0 : Integrable F0 volume)
    {Fj : Fin d → Vec d × ℝ → ℝ} (hFj : ∀ j, Integrable (Fj j) volume)
    {T : Vec d × ℝ → ℝ} (hT : AEStronglyMeasurable T volume) {CT : ℝ}
    (hTb : ∀ z, ‖T z‖ ≤ CT)
    {m : Fin d → Fin d → Vec d × ℝ → ℝ} (hm : ∀ i j, AEStronglyMeasurable (m i j) volume)
    {Cm : Fin d → Fin d → ℝ} (hmb : ∀ i j z, ‖m i j z‖ ≤ Cm i j) :
    Integrable (Function.uncurry (mollPair κ F0 Fj T m))
        ((volume : Measure ℝ).prod (volume : Measure (Vec d × ℝ))) ∧
      (∀ᵐ z ∂(volume : Measure (Vec d × ℝ)), ∫ s, mollPair κ F0 Fj T m s z =
        -(timeMollify κ F0 z * T z) + ∑ i, ∑ j, timeMollify κ (Fj j) z * m i j z) ∧
      Integrable (fun z => ∫ s, mollPair κ F0 Fj T m s z) volume ∧
      ∫ s, ∫ z, mollPair κ F0 Fj T m s z = ∫ z, ∫ s, mollPair κ F0 Fj T m s z := by
  have hk0 := integrable_kernel_shift hF0 hκ
  have hTm : AEStronglyMeasurable (fun p : ℝ × (Vec d × ℝ) => T p.2)
      ((volume : Measure ℝ).prod (volume : Measure (Vec d × ℝ))) :=
    hT.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Vec d × ℝ))))
  have h0 := hk0.mul_bdd hTm (Filter.Eventually.of_forall fun p => hTb p.2)
  have hj : ∀ i j, Integrable (fun p : ℝ × (Vec d × ℝ) =>
      κ p.1 * Fj j (p.2.1, p.2.2 - p.1) * m i j p.2)
      ((volume : Measure ℝ).prod (volume : Measure (Vec d × ℝ))) := fun i j =>
    (integrable_kernel_shift (hFj j) hκ).mul_bdd
      ((hm i j).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Vec d × ℝ)))))
      (Filter.Eventually.of_forall fun p => hmb i j p.2)
  have hsum := h0.neg.add
    (integrable_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hj i j)
  have hH : Integrable (Function.uncurry (mollPair κ F0 Fj T m))
      ((volume : Measure ℝ).prod (volume : Measure (Vec d × ℝ))) := hsum
  have hS0 : ∀ᵐ z ∂(volume : Measure (Vec d × ℝ)),
      Integrable (fun s => κ s * F0 (z.1, z.2 - s)) := hk0.prod_left_ae
  have hSj : ∀ᵐ z ∂(volume : Measure (Vec d × ℝ)),
      ∀ j, Integrable (fun s => κ s * Fj j (z.1, z.2 - s)) :=
    ae_all_iff.2 fun j => (integrable_kernel_shift (hFj j) hκ).prod_left_ae
  refine ⟨hH, ?_, hH.integral_prod_right, integral_integral_swap (f := mollPair κ F0 Fj T m) hH⟩
  filter_upwards [hS0, hSj] with z hz0 hzj
  have h1 : Integrable (fun s => -(κ s * F0 (z.1, z.2 - s) * T z)) := (hz0.mul_const (T z)).neg
  have hij : ∀ i j, Integrable (fun s => κ s * Fj j (z.1, z.2 - s) * m i j z) := fun i j =>
    (hzj j).mul_const (m i j z)
  have hi : ∀ i, Integrable (fun s => ∑ j, κ s * Fj j (z.1, z.2 - s) * m i j z) := fun i =>
    integrable_finsetSum Finset.univ fun j _ => hij i j
  have h2 : Integrable (fun s => ∑ i, ∑ j, κ s * Fj j (z.1, z.2 - s) * m i j z) :=
    integrable_finsetSum Finset.univ fun i _ => hi i
  have e1 : ∫ s, -(κ s * F0 (z.1, z.2 - s) * T z) = -(timeMollify κ F0 z * T z) := by
    rw [integral_neg, integral_mul_const]
    try rfl
  have e2 : ∫ s, ∑ i, ∑ j, κ s * Fj j (z.1, z.2 - s) * m i j z =
      ∑ i, ∑ j, timeMollify κ (Fj j) z * m i j z := by
    rw [integral_finsetSum Finset.univ fun i _ => hi i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum Finset.univ fun j _ => hij i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const]
    try rfl
  calc ∫ s, mollPair κ F0 Fj T m s z
      = ∫ s, (-(κ s * F0 (z.1, z.2 - s) * T z) +
          ∑ i, ∑ j, κ s * Fj j (z.1, z.2 - s) * m i j z) := rfl
    _ = (∫ s, -(κ s * F0 (z.1, z.2 - s) * T z)) +
          ∫ s, ∑ i, ∑ j, κ s * Fj j (z.1, z.2 - s) * m i j z := integral_add h1 h2
    _ = -(timeMollify κ F0 z * T z) + ∑ i, ∑ j, timeMollify κ (Fj j) z * m i j z := by
      rw [e1, e2]

/-! ### Elementary facts -/

private theorem dot_mulVec_add_zero (A : Mat d) (v p : Vec d) :
    dot (A.mulVec v + 0) p = ∑ i, ∑ j, v j * (A i j * p i) := by
  simp only [add_zero, dot, Matrix.mulVec, dotProduct, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem mollPair_alg (k f0 T : ℝ) (fj : Fin d → ℝ) (M : Fin d → Fin d → ℝ) :
    -(k * f0 * T) + ∑ i, ∑ j, k * fj j * M i j = k * (-(f0 * T) + ∑ i, ∑ j, fj j * M i j) := by
  have h : ∑ i, ∑ j, k * fj j * M i j = k * ∑ i, ∑ j, fj j * M i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  ring

private theorem abs_entry_le_max {Λ : ℝ} (a : CoefficientField d Λ) (x : Vec d) (i j : Fin d) :
    |a x i j| ≤ max Λ 1 :=
  PDE.Parabolic.WeakSlice.matrix_abs_entry_le
    (coefficientField_isEllipticMatrix a (L := max Λ 1) (le_max_right _ _) (le_max_left _ _) x) i j

/-- A `C¹` function vanishes together with its time derivative and spatial gradient outside a set
containing its topological support. -/
private theorem derivs_eq_zero_of_notMem (φ : Vec d × ℝ → ℝ) {S : Set (Vec d × ℝ)}
    (hS : tsupport φ ⊆ S) {z : Vec d × ℝ} (hz : z ∉ S) :
    PDE.parTimeDeriv φ z = 0 ∧ ∀ i, PDE.parSpaceGrad φ z i = 0 := by
  have h1 : z ∉ tsupport φ := fun h => hz (hS h)
  have h2 : fderiv ℝ φ z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => h1 (tsupport_fderiv_subset ℝ h))
  exact ⟨by simp [PDE.parTimeDeriv, h2], fun i => by simp [PDE.parSpaceGrad, h2]⟩

private theorem norm_le_euclideanNorm_sol (x : Vec d) : ‖x‖ ≤ euclideanNorm x := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  unfold euclideanSq dot
  apply Real.abs_le_sqrt
  calc x i ^ 2 = x i * x i := sq _
    _ ≤ ∑ j, x j * x j :=
      Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)

private theorem measurableSet_ball_sol (R : ℝ) : MeasurableSet (ball (0 : Vec d) R) := by
  have hU : IsOpen (ball (0 : Vec d) R) := by
    unfold ball euclideanNorm euclideanSq dot
    exact isOpen_lt (by fun_prop) continuous_const
  exact hU.measurableSet

private theorem volume_ball_lt_top_sol (R : ℝ) : volume (ball (0 : Vec d) R) < ⊤ := by
  refine lt_of_le_of_lt (measure_mono fun x hx => ?_)
    (measure_closedBall_lt_top (x := (0 : Vec d)) (r := R))
  have hx' : euclideanNorm (x - 0) < R := hx
  rw [sub_zero] at hx'
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_euclideanNorm_sol x).trans hx'.le

/-- On `B_{r'} × (α + ε, β]`, the backward convolution does not see the extension by zero of a
function outside `B_r × (α, β]`. -/
private theorem timeMollify_indicator_eq_sol {r r' α β ε : ℝ} {κ : ℝ → ℝ} (hr'r : r' ≤ r)
    (hκs : tsupport κ ⊆ Icc 0 ε) (h : Vec d × ℝ → ℝ)
    {z : Vec d × ℝ} (hz : z ∈ ball (0 : Vec d) r' ×ˢ Ioc (α + ε) β) :
    timeMollify κ ((ball (0 : Vec d) r ×ˢ Ioc α β).indicator h) z = timeMollify κ h z := by
  unfold timeMollify
  congr 1
  funext s
  by_cases hs : s ∈ Icc 0 ε
  · have hmem : (z.1, z.2 - s) ∈ ball (0 : Vec d) r ×ˢ Ioc α β :=
      ⟨lt_of_lt_of_le hz.1 hr'r, show α < z.2 - s by linarith [hz.2.1, hs.2],
        show z.2 - s ≤ β by linarith [hz.2.2, hs.1]⟩
    rw [Set.indicator_of_mem hmem]
  · have h0 : κ s = 0 := image_eq_zero_of_notMem_tsupport fun h => hs (hκs h)
    simp [h0]

/-! ### Shifted test functions -/

/-- The time shift `φ_s(y) = φ(y + (0, s))` of a test function of `B_{r'} × (α + ε, β)` is a test
function of `B_r × (α, β)`, for `s ∈ [0, ε]`. -/
private def timeShiftTest {r r' α β ε : ℝ} (hr'r : r' ≤ r)
    (φ : PDE.ParTestFunction (ball (0 : Vec d) r') (interior (Ioc (α + ε) β))) {s : ℝ}
    (hs : s ∈ Icc 0 ε) :
    PDE.ParTestFunction (ball (0 : Vec d) r) (interior (Ioc α β)) where
  toFun := fun y => φ.toFun (y + ((0 : Vec d), s))
  contDiff := φ.contDiff.comp (contDiff_id.add (contDiff_const (c := ((0 : Vec d), s))))
  hasCompactSupport := φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight ((0 : Vec d), s))
  tsupport_subset := by
    intro y hy
    have h1 : tsupport (fun y : Vec d × ℝ => φ.toFun (y + ((0 : Vec d), s))) ⊆
        (fun y : Vec d × ℝ => y + ((0 : Vec d), s)) ⁻¹' tsupport φ.toFun := by
      refine closure_minimal (fun y hy => ?_)
        ((isClosed_tsupport _).preimage (continuous_id.add continuous_const))
      exact subset_tsupport φ.toFun
        (show y + ((0 : Vec d), s) ∈ Function.support φ.toFun from hy)
    have hmem : y + ((0 : Vec d), s) ∈ tsupport φ.toFun := h1 hy
    obtain ⟨hx, ht⟩ := φ.tsupport_subset hmem
    rw [interior_Ioc] at ht
    have e : (y + ((0 : Vec d), s)).1 = y.1 := by simp
    rw [e] at hx
    obtain ⟨ht1, ht2⟩ := ht
    have ht1' : α + ε < y.2 + s := ht1
    have ht2' : y.2 + s < β := ht2
    refine ⟨lt_of_lt_of_le hx hr'r, ?_⟩
    rw [interior_Ioc]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

private theorem parTimeDeriv_shift (φ : Vec d × ℝ → ℝ) (c y : Vec d × ℝ) :
    PDE.parTimeDeriv (fun x => φ (x + c)) y = PDE.parTimeDeriv φ (y + c) := by
  unfold PDE.parTimeDeriv
  rw [fderiv_comp_add_right]

private theorem parSpaceGrad_shift (φ : Vec d × ℝ → ℝ) (c y : Vec d × ℝ) :
    PDE.parSpaceGrad (fun x => φ (x + c)) y = PDE.parSpaceGrad φ (y + c) := by
  funext i
  unfold PDE.parSpaceGrad
  rw [fderiv_comp_add_right]

/-! ### The weak formulation integrand -/

/-- The integrand `-u ∂ₜφ + (a∇u + 0)·∇φ` of the weak formulation of `IsParabolicSolution`. -/
private def solutionIntegrand {Λ : ℝ} (a : CoefficientField d Λ) {U : Set (Vec d)} {I : Set ℝ}
    (u : PDE.ParH1Function U I) (ψ : Vec d × ℝ → ℝ) (z : Vec d × ℝ) : ℝ :=
  -(u.toFun z * PDE.parTimeDeriv ψ z) +
    dot ((a z.1).mulVec (u.grad z) + 0) (PDE.parSpaceGrad ψ z)

/-- The `mollPair` of a solution `u` (extended by zero outside the cylinder `Q`) and a test
function `φ`. -/
private def solutionMollPair {Λ : ℝ} (a : CoefficientField d Λ) (κ : ℝ → ℝ)
    (Q : Set (Vec d × ℝ)) (u : Vec d × ℝ → ℝ) (ug : Vec d × ℝ → Vec d) (φ : Vec d × ℝ → ℝ) :
    ℝ → Vec d × ℝ → ℝ :=
  mollPair κ (Q.indicator u) (fun j => Q.indicator fun z => ug z j) (PDE.parTimeDeriv φ)
    (fun i j z => a z.1 i j * PDE.parSpaceGrad φ z i)

/-- For every `s`, the integral over space-time of the `s`-slice of `mollPair` vanishes: for
`s ∈ [0, ε]` this is the weak formulation of `u` against the shifted test function. -/
private theorem integral_solutionMollPair_eq_zero {Λ : ℝ} (a : CoefficientField d Λ)
    (r r' α β ε : ℝ) (κ : ℝ → ℝ) (hr'r : r' ≤ r) (hκs : tsupport κ ⊆ Icc 0 ε)
    (u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc α β))
    (hu : IsParabolicSolution a (ball 0 r) (Ioc α β) u (fun _ => 0))
    (φ : PDE.ParTestFunction (ball (0 : Vec d) r') (interior (Ioc (α + ε) β))) (s : ℝ) :
    ∫ z, solutionMollPair a κ (ball (0 : Vec d) r ×ˢ Ioc α β) u.toFun u.grad φ.toFun s z = 0 := by
  by_cases hs : s ∈ Icc 0 ε
  swap
  · have h0 : κ s = 0 := image_eq_zero_of_notMem_tsupport fun h => hs (hκs h)
    simp [solutionMollPair, mollPair, h0]
  have hQm : MeasurableSet (ball (0 : Vec d) r ×ˢ Ioc α β) :=
    (measurableSet_ball_sol r).prod measurableSet_Ioc
  have hψ : ∫ y in ball (0 : Vec d) r ×ˢ Ioc α β,
      solutionIntegrand a u (timeShiftTest hr'r φ hs).toFun y = 0 :=
    (hu (timeShiftTest hr'r φ hs)).2
  have hψt : ∀ y, PDE.parTimeDeriv (timeShiftTest hr'r φ hs).toFun y =
      PDE.parTimeDeriv φ.toFun (y + ((0 : Vec d), s)) := fun y =>
    parTimeDeriv_shift φ.toFun _ y
  have hψg : ∀ y, PDE.parSpaceGrad (timeShiftTest hr'r φ hs).toFun y =
      PDE.parSpaceGrad φ.toFun (y + ((0 : Vec d), s)) := fun y =>
    parSpaceGrad_shift φ.toFun _ y
  have key : ∀ y : Vec d × ℝ,
      solutionMollPair a κ (ball (0 : Vec d) r ×ˢ Ioc α β) u.toFun u.grad φ.toFun s
        (y + ((0 : Vec d), s)) =
      κ s * (ball (0 : Vec d) r ×ˢ Ioc α β).indicator
        (solutionIntegrand a u (timeShiftTest hr'r φ hs).toFun) y := by
    intro y
    have h2 : (y + ((0 : Vec d), s)).1 = y.1 := by simp
    have h3 : (y + ((0 : Vec d), s)).2 - s = y.2 := by simp
    unfold solutionMollPair mollPair
    simp only [h2, h3, Prod.mk.eta]
    by_cases hy : y ∈ ball (0 : Vec d) r ×ˢ Ioc α β
    · simp only [Set.indicator_of_mem hy]
      unfold solutionIntegrand
      rw [hψg y, hψt y, dot_mulVec_add_zero]
      exact mollPair_alg (κ s) (u.toFun y) _ (fun j => u.grad y j)
        (fun i j => a y.1 i j * PDE.parSpaceGrad φ.toFun (y + ((0 : Vec d), s)) i)
    · simp [Set.indicator_of_notMem hy]
  have hinv : (volume : Measure (Vec d × ℝ)).IsAddRightInvariant :=
    inferInstanceAs ((volume : Measure (Vec d)).prod (volume : Measure ℝ)).IsAddRightInvariant
  calc ∫ z, solutionMollPair a κ (ball (0 : Vec d) r ×ˢ Ioc α β) u.toFun u.grad φ.toFun s z
      = ∫ y, solutionMollPair a κ (ball (0 : Vec d) r ×ˢ Ioc α β) u.toFun u.grad φ.toFun s
          (y + ((0 : Vec d), s)) :=
        (integral_add_right_eq_self (fun z => solutionMollPair a κ
          (ball (0 : Vec d) r ×ˢ Ioc α β) u.toFun u.grad φ.toFun s z) ((0 : Vec d), s)).symm
    _ = ∫ y, κ s * (ball (0 : Vec d) r ×ˢ Ioc α β).indicator
          (solutionIntegrand a u (timeShiftTest hr'r φ hs).toFun) y :=
        integral_congr_ae (Filter.Eventually.of_forall key)
    _ = κ s * ∫ y, (ball (0 : Vec d) r ×ˢ Ioc α β).indicator
          (solutionIntegrand a u (timeShiftTest hr'r φ hs).toFun) y :=
        integral_const_mul _ _
    _ = κ s * ∫ y in ball (0 : Vec d) r ×ˢ Ioc α β,
          solutionIntegrand a u (timeShiftTest hr'r φ hs).toFun y := by
        rw [integral_indicator hQm]
    _ = 0 := by rw [hψ, mul_zero]

/-! ### The main result -/

/-- **The time mollification of a solution is a solution.** Let `u` be a weak solution of
`∂ₜu = ∇·(a∇u)` in `B_r × (α, β]`, where the coefficient field does not depend on time, and let
`κ ∈ C¹` be a kernel supported in `[0, ε]`. If `w` is an energy function on
`B_{r'} × (α + ε, β]` which agrees with `κ ⋆ₜ u` and has gradient `κ ⋆ₜ ∇u`, then `w` is a weak
solution there. -/
theorem timeMollify_isParabolicSolution {Λ : ℝ} (a : CoefficientField d Λ) (r r' α β ε : ℝ)
    (κ : ℝ → ℝ) (hr'r : r' ≤ r) (hκ : ContDiff ℝ 1 κ)
    (hκs : tsupport κ ⊆ Icc 0 ε)
    (u : PDE.ParH1Function (ball (0 : Vec d) r) (Ioc α β))
    (w : PDE.ParH1Function (ball (0 : Vec d) r') (Ioc (α + ε) β))
    (hw : ∀ z ∈ ball (0 : Vec d) r' ×ˢ Ioc (α + ε) β, w.toFun z = timeMollify κ u.toFun z)
    (hwg : ∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) r' ×ˢ Ioc (α + ε) β)),
      w.grad z = timeMollifyVec κ u.grad z)
    (hu : IsParabolicSolution a (ball 0 r) (Ioc α β) u (fun _ => 0)) :
    IsParabolicSolution a (ball 0 r') (Ioc (α + ε) β) w (fun _ => 0) := by
  unfold IsParabolicSolution IsParabolicFluxSolution
  intro φ
  show IntegrableOn (solutionIntegrand a w φ.toFun) (ball (0 : Vec d) r' ×ˢ Ioc (α + ε) β) ∧
    ∫ z in ball (0 : Vec d) r' ×ˢ Ioc (α + ε) β, solutionIntegrand a w φ.toFun z = 0
  have hκc : Continuous κ := hκ.continuous
  have hκcs : HasCompactSupport κ :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport κ) hκs
  have hκi : Integrable κ volume := hκc.integrable_of_hasCompactSupport hκcs
  have hQm : MeasurableSet (ball (0 : Vec d) r ×ˢ Ioc α β) :=
    (measurableSet_ball_sol r).prod measurableSet_Ioc
  have hSm : MeasurableSet (ball (0 : Vec d) r' ×ˢ Ioc (α + ε) β) :=
    (measurableSet_ball_sol r').prod measurableSet_Ioc
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r ×ˢ Ioc α β)) :=
    ⟨by
      rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top (volume_ball_lt_top_sol r) (by simp)⟩
  have hF0 : Integrable ((ball (0 : Vec d) r ×ˢ Ioc α β).indicator u.toFun) volume :=
    (integrable_indicator_iff hQm).2 (u.memL2.integrable one_le_two)
  have hFj : ∀ j, Integrable ((ball (0 : Vec d) r ×ˢ Ioc α β).indicator fun z => u.grad z j)
      volume := fun j =>
    (integrable_indicator_iff hQm).2 ((u.gradMemL2 j).integrable one_le_two)
  -- the test function and its derivatives
  have hφS : tsupport φ.toFun ⊆ ball (0 : Vec d) r' ×ˢ Ioc (α + ε) β :=
    φ.tsupport_subset.trans (prod_mono subset_rfl interior_Ioc.subset) |>.trans
      (prod_mono subset_rfl Ioo_subset_Ioc_self)
  have hTc : Continuous (PDE.parTimeDeriv φ.toFun) :=
    (φ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hTcs : HasCompactSupport (PDE.parTimeDeriv φ.toFun) :=
    HasCompactSupport.intro φ.hasCompactSupport fun z hzn =>
      (derivs_eq_zero_of_notMem φ.toFun subset_rfl hzn).1
  obtain ⟨CT, hCT⟩ := hTc.bounded_above_of_compact_support hTcs
  have hPc : ∀ i, Continuous fun z => PDE.parSpaceGrad φ.toFun z i := fun i => by
    unfold PDE.parSpaceGrad
    exact (φ.contDiff.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hPcs : ∀ i, HasCompactSupport fun z => PDE.parSpaceGrad φ.toFun z i := fun i =>
    HasCompactSupport.intro φ.hasCompactSupport fun z hzn =>
      (derivs_eq_zero_of_notMem φ.toFun subset_rfl hzn).2 i
  choose CP hCP using fun i => (hPc i).bounded_above_of_compact_support (hPcs i)
  have hmeas : ∀ i j, AEStronglyMeasurable
      (fun z : Vec d × ℝ => a z.1 i j * PDE.parSpaceGrad φ.toFun z i) volume := by
    intro i j
    have h1 : AEStronglyMeasurable (fun x : Vec d => a x i j) volume :=
      (a.locally_integrable i j).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun z : Vec d × ℝ => a z.1 i j) volume :=
      h1.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_fst
        (μ := (volume : Measure (Vec d))) (ν := (volume : Measure ℝ)))
    exact h2.mul (hPc i).aestronglyMeasurable
  have hmb : ∀ i j (z : Vec d × ℝ),
      ‖a z.1 i j * PDE.parSpaceGrad φ.toFun z i‖ ≤ max Λ 1 * CP i := by
    intro i j z
    rw [norm_mul, Real.norm_eq_abs (a z.1 i j)]
    exact mul_le_mul (abs_entry_le_max a z.1 i j) (hCP i z) (norm_nonneg _)
      (zero_le_one.trans (le_max_right _ _))
  obtain ⟨-, hc, hint, hswap⟩ := mollPair_facts (κ := κ) hκi
    (F0 := (ball (0 : Vec d) r ×ˢ Ioc α β).indicator u.toFun) hF0
    (Fj := fun j => (ball (0 : Vec d) r ×ˢ Ioc α β).indicator fun z => u.grad z j) hFj
    (T := PDE.parTimeDeriv φ.toFun) hTc.aestronglyMeasurable hCT
    (m := fun i j z => a z.1 i j * PDE.parSpaceGrad φ.toFun z i) hmeas
    (Cm := fun i j => max Λ 1 * CP i) hmb
  -- almost everywhere identification on the cylinder
  have hae : ∀ᵐ z ∂(volume.restrict (ball (0 : Vec d) r' ×ˢ Ioc (α + ε) β)),
      solutionIntegrand a w φ.toFun z =
        ∫ s, solutionMollPair a κ (ball (0 : Vec d) r ×ˢ Ioc α β) u.toFun u.grad φ.toFun s z := by
    filter_upwards [ae_restrict_of_ae (s := ball (0 : Vec d) r' ×ˢ Ioc (α + ε) β) hc, hwg,
      ae_restrict_mem hSm] with z hcz hwgz hz
    have hind : ∀ h : Vec d × ℝ → ℝ,
        timeMollify κ ((ball (0 : Vec d) r ×ˢ Ioc α β).indicator h) z = timeMollify κ h z :=
      fun h => timeMollify_indicator_eq_sol hr'r hκs h hz
    have hgrad : ∀ j, w.grad z j = timeMollify κ (fun x => u.grad x j) z := fun j => by
      rw [hwgz]
      rfl
    unfold solutionMollPair
    rw [hcz]
    unfold solutionIntegrand
    rw [dot_mulVec_add_zero, hw z hz]
    simp only [hind, hgrad]
  refine ⟨hint.integrableOn.congr_fun_ae (hae.mono fun z hz => hz.symm), ?_⟩
  have hoff : ∀ z, z ∉ ball (0 : Vec d) r' ×ˢ Ioc (α + ε) β →
      ∫ s, solutionMollPair a κ (ball (0 : Vec d) r ×ˢ Ioc α β) u.toFun u.grad φ.toFun s z =
        0 := by
    intro z hz
    obtain ⟨hT0, hP0⟩ := derivs_eq_zero_of_notMem φ.toFun hφS hz
    simp [solutionMollPair, mollPair, hT0, hP0]
  calc ∫ z in ball (0 : Vec d) r' ×ˢ Ioc (α + ε) β, solutionIntegrand a w φ.toFun z
      = ∫ z in ball (0 : Vec d) r' ×ˢ Ioc (α + ε) β,
          ∫ s, solutionMollPair a κ (ball (0 : Vec d) r ×ˢ Ioc α β) u.toFun u.grad φ.toFun s z :=
        integral_congr_ae hae
    _ = ∫ z, ∫ s, solutionMollPair a κ (ball (0 : Vec d) r ×ˢ Ioc α β) u.toFun u.grad φ.toFun s z :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hoff
    _ = ∫ s, ∫ z, solutionMollPair a κ (ball (0 : Vec d) r ×ˢ Ioc α β) u.toFun u.grad φ.toFun s z :=
        hswap.symm
    _ = 0 := by
        simp [integral_solutionMollPair_eq_zero a r r' α β ε κ hr'r hκs u hu φ]

end QSH
