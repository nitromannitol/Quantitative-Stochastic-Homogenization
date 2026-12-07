import QuantitativeStochasticHomogenization.Ch05.Sec02.GradientGFF
import QuantitativeStochasticHomogenization.Ch03.Sec03.EllipsoidSmoothTransfer
import QuantitativeStochasticHomogenization.AppD.DerivativeCommutation
import QuantitativeStochasticHomogenization.AppD.HeatSemigroupDerivatives
import PDEFoundation.Analysis.Newtonian.NewtonMatPotentialSmoothProof
import PDEFoundation.Analysis.Newtonian.NewtonMatRepresentationProof
import PDEFoundation.Analysis.Newtonian.NewtonMatPotentialLinearProof
import PDEFoundation.Analysis.Newtonian.Potential.Decay


/-!
# Constant-coefficient Green kernel: preliminary steps

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 5.1, (5.11) and (5.45)–(5.47); used in Proposition 5.21 ((5.50)–(5.57)) and
Theorem 5.32 ((5.138)–(5.140)).

`ā` is a symmetric matrix with (5.46) `|ξ|² ≤ ξ·āξ`. The Newtonian library also asks for an
upper bound `ā ≤ ΛI`; a fixed matrix always has one (`matrixUpperBound ā`), so no extra
hypothesis appears in the statements.

* `kernelPotential K f x = ∑ᵢ ∫ fᵢ(y) Kᵢ(x - y)` for kernels `K` smooth off `0` and homogeneous
  of degree `α` (`IsHomogeneousKernel`): differentiation under the integral away from the
  support, the bound `C|x|^α‖f‖₁`, and the dipole bound `C R|x|^{α-1}‖f‖₁` when `∫ f = 0`.
* `constantCoefficientPotential ā f`, the potential `u` of (5.11), built from
  `PDE.newtonPotentialMat`: smoothness, `∂ₖu = u_{∂ₖf}`, and the equation
  `∑ⱼ ∂ⱼ(ā∇u)ⱼ = ∑ⱼ ∂ⱼfⱼ` (`div_mulVec_gradient_constantCoefficientPotential`).
* `greenGradientKernel ā`, homogeneous of degree `1 - d`, represents `u` off the support.
* the cutoffs `χ_ρ = scaledCutoff ρ`, equal to `1` on `‖x‖ ≤ ρ` and `0` on `‖x‖ ≥ 2ρ`, with
  `|∇χ_ρ| ≲ ρ⁻¹`, `|∇²χ_ρ| ≲ ρ⁻²`.

All statements about the potential assume `0 < d`.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

section Kernel

theorem continuous_euclideanNorm_on_vec : Continuous (euclideanNorm : Vec d → ℝ) :=
  PDE.continuous_vecEuclideanNorm

theorem norm_le_euclideanNorm_vec (v : Vec d) : ‖v‖ ≤ euclideanNorm v := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

theorem euclideanNorm_le_succ_mul_norm (v : Vec d) : euclideanNorm v ≤ (d + 1) * ‖v‖ := by
  have hv : 0 ≤ ‖v‖ := norm_nonneg v
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (d + 1) * ‖v‖)]
  refine Real.sqrt_le_sqrt ?_
  unfold euclideanSq dot
  have h1 : ∀ i, v i * v i ≤ ‖v‖ ^ 2 := fun i => by
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Real.norm_eq_abs (v i)) ▸ norm_le_pi_norm v i) 2
  calc ∑ i, v i * v i ≤ ∑ _i : Fin d, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => h1 i
    _ = d * ‖v‖ ^ 2 := by simp
    _ ≤ ((d + 1) * ‖v‖) ^ 2 := by nlinarith [sq_nonneg ‖v‖]

theorem euclideanNorm_sub_ge (x y : Vec d) :
    euclideanNorm x - euclideanNorm y ≤ euclideanNorm (x - y) := by
  have h := PDE.vecEuclideanNorm_add_le (x - y) y
  rw [sub_add_cancel] at h
  change euclideanNorm x ≤ euclideanNorm (x - y) + euclideanNorm y at h
  linarith

theorem euclideanNorm_smul' (t : ℝ) (v : Vec d) : euclideanNorm (t • v) = |t| * euclideanNorm v :=
  PDE.vecEuclideanNorm_smul t v

theorem euclideanNorm_pos' {v : Vec d} (hv : v ≠ 0) : 0 < euclideanNorm v :=
  PDE.vecEuclideanNorm_pos_iff.mpr hv

/-- **A homogeneous function is bounded by a power of `|z|`**: if `K` is continuous away from the
origin and `K(tz) = t^α K(z)`, then `|K(z)| ≤ C |z|^α`, with `C` the maximum of `|K|` on the unit
sphere. -/
theorem exists_abs_le_rpow_of_homogeneous {K : Vec d → ℝ} {α : ℝ}
    (hK : ContinuousOn K {0}ᶜ)
    (hhom : ∀ z : Vec d, z ≠ 0 → ∀ t : ℝ, 0 < t → K (t • z) = t ^ α * K z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Vec d, z ≠ 0 → |K z| ≤ C * euclideanNorm z ^ α := by
  set S : Set (Vec d) := {w | euclideanNorm w = 1}
  have hS : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq continuous_euclideanNorm_on_vec continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := 1)).subset fun w hw => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_euclideanNorm_vec w).trans (le_of_eq hw)
  have hS0 : S ⊆ {0}ᶜ := fun w hw h0 => by
    simp only [Set.mem_singleton_iff] at h0
    have : euclideanNorm w = 1 := hw
    rw [h0] at this
    simp [euclideanNorm, euclideanSq, dot] at this
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (hK.mono hS0)
  refine ⟨max C 0, le_max_right _ _, fun z hz => ?_⟩
  set t := euclideanNorm z
  have ht : 0 < t := euclideanNorm_pos' hz
  have hw : t⁻¹ • z ∈ S := by
    change euclideanNorm (t⁻¹ • z) = 1
    rw [euclideanNorm_smul', abs_of_pos (inv_pos.2 ht), inv_mul_cancel₀ ht.ne']
  have hw0 : t⁻¹ • z ≠ 0 := hS0 hw
  have hz' : z = t • (t⁻¹ • z) := by rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  rw [hz', hhom _ hw0 t ht, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht α), mul_comm]
  have := hC _ hw
  rw [Real.norm_eq_abs] at this
  exact mul_le_mul_of_nonneg_right (this.trans (le_max_left _ _))
    (Real.rpow_pos_of_pos ht α).le

theorem euclideanNorm_zero_vec : euclideanNorm (0 : Vec d) = 0 := by
  simp [euclideanNorm, euclideanSq, dot]

theorem contDiffOn_coordinateDerivative_off {K : Vec d → ℝ}
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) K {0}ᶜ) (k : Fin d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivative k K) {0}ᶜ :=
  (hK.fderiv_of_isOpen isOpen_compl_singleton (by simp)).clm_apply contDiffOn_const

theorem differentiableAt_of_contDiffOn_off {K : Vec d → ℝ}
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) K {0}ᶜ) {z : Vec d} (hz : z ≠ 0) : DifferentiableAt ℝ K z :=
  (hK.differentiableOn (by simp)).differentiableAt (isOpen_compl_singleton.mem_nhds hz)

/-- The coordinate derivatives of a function homogeneous of degree `α` are homogeneous of
degree `α - 1`. -/
theorem coordinateDerivative_homogeneous {K : Vec d → ℝ} {α : ℝ}
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) K {0}ᶜ)
    (hhom : ∀ z : Vec d, z ≠ 0 → ∀ t : ℝ, 0 < t → K (t • z) = t ^ α * K z) (k : Fin d) :
    ∀ z : Vec d, z ≠ 0 → ∀ t : ℝ, 0 < t →
      coordinateDerivative k K (t • z) = t ^ (α - 1) * coordinateDerivative k K z := by
  intro z hz t ht
  have htz : t • z ≠ 0 := smul_ne_zero ht.ne' hz
  have h1 : HasFDerivAt (fun x => K (t • x))
      ((fderiv ℝ K (t • z)).comp (t • ContinuousLinearMap.id ℝ (Vec d))) z :=
    (differentiableAt_of_contDiffOn_off hK htz).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul t)
  have h2 : HasFDerivAt (fun x => t ^ α * K x) (t ^ α • fderiv ℝ K z) z :=
    (differentiableAt_of_contDiffOn_off hK hz).hasFDerivAt.const_mul _
  have heq : (fun x => K (t • x)) =ᶠ[𝓝 z] fun x => t ^ α * K x := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with x hx using hhom x hx t ht
  have h3 := (h1.congr_of_eventuallyEq heq.symm).unique h2
  have h4 := congrArg (fun L : Vec d →L[ℝ] ℝ => L (unitVector k)) h3
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at h4
  unfold coordinateDerivative
  rw [Real.rpow_sub_one ht.ne', div_mul_eq_mul_div, eq_div_iff ht.ne', ← h4]
  ring

/-- The operator norm of `DK(z)` for `K` homogeneous of degree `α` is `O(|z|^{α - 1})`. -/
theorem exists_norm_fderiv_le_of_homogeneous {K : Vec d → ℝ} {α : ℝ}
    (hK : ContDiffOn ℝ (⊤ : ℕ∞) K {0}ᶜ)
    (hhom : ∀ z : Vec d, z ≠ 0 → ∀ t : ℝ, 0 < t → K (t • z) = t ^ α * K z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Vec d, z ≠ 0 → ‖fderiv ℝ K z‖ ≤ C * euclideanNorm z ^ (α - 1) := by
  have hk : ∀ k : Fin d, ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Vec d, z ≠ 0 →
      |coordinateDerivative k K z| ≤ C * euclideanNorm z ^ (α - 1) := fun k =>
    exists_abs_le_rpow_of_homogeneous (contDiffOn_coordinateDerivative_off hK k).continuousOn
      (coordinateDerivative_homogeneous hK hhom k)
  choose C hC0 hC using hk
  refine ⟨∑ k, C k, Finset.sum_nonneg fun k _ => hC0 k, fun z hz => ?_⟩
  refine (norm_clm_le_sum_coordinate _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => hC k z hz

/-- `y ↦ g(y) K(x - y)` is continuous when `K` is continuous away from the origin and `x` is
outside the support of `g`. -/
theorem continuous_smul_kernel_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Vec d → E} (hK : ContinuousOn K {0}ᶜ) {g : Vec d → ℝ} (hg : Continuous g) {x : Vec d}
    (hx : x ∉ tsupport g) : Continuous fun y => g y • K (x - y) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y = x
  · subst hy
    have h0 : (fun z => g z • K (y - z)) =ᶠ[𝓝 y] fun _ => (0 : E) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with z hz
      simp [hz]
    exact continuousAt_const.congr h0.symm
  · have hxy : x - y ∈ ({0}ᶜ : Set (Vec d)) := sub_ne_zero.2 (Ne.symm hy)
    exact hg.continuousAt.smul ((hK.continuousAt (isOpen_compl_singleton.mem_nhds hxy)).comp
      (continuousAt_const.sub continuousAt_id))

theorem tsupport_subset_of_forall {g : Vec d → ℝ} {R : ℝ}
    (hgR : ∀ y, g y ≠ 0 → euclideanNorm y ≤ R) : tsupport g ⊆ {y | euclideanNorm y ≤ R} :=
  closure_minimal (fun y hy => hgR y hy)
    (isClosed_le continuous_euclideanNorm_on_vec continuous_const)

theorem notMem_tsupport_of_lt {g : Vec d → ℝ} {R : ℝ}
    (hgR : ∀ y, g y ≠ 0 → euclideanNorm y ≤ R) {x : Vec d} (hx : R < euclideanNorm x) :
    x ∉ tsupport g := fun h => by
  have := tsupport_subset_of_forall hgR h
  simp only [Set.mem_ofPred_eq] at this
  linarith

/-- **Differentiation under the integral sign** away from the support: for `K` smooth away from
the origin with `‖DK(z)‖ ≤ C |z|^β`, `β ≤ 0`, and `g` continuous with compact support in the
closed ball of radius `R`, `x ↦ ∫ g(y) K(x - y) dy` is differentiable at every `|x₀| > R`, with
derivative `∫ g(y) DK(x₀ - y) dy`. -/
theorem hasFDerivAt_integral_kernel {K : Vec d → ℝ} (hK : ContDiffOn ℝ (⊤ : ℕ∞) K {0}ᶜ)
    {C β : ℝ} (hC : 0 ≤ C) (hβ : β ≤ 0)
    (hKd : ∀ z : Vec d, z ≠ 0 → ‖fderiv ℝ K z‖ ≤ C * euclideanNorm z ^ β)
    {g : Vec d → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) {R : ℝ}
    (hgR : ∀ y, g y ≠ 0 → euclideanNorm y ≤ R) {x₀ : Vec d} (hx₀ : R < euclideanNorm x₀) :
    HasFDerivAt (fun x => ∫ y, g y * K (x - y)) (∫ y, g y • fderiv ℝ K (x₀ - y)) x₀ := by
  set δ := euclideanNorm x₀ - R with hδ
  have hδ0 : 0 < δ := by linarith
  set ε := δ / (2 * (d + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hnear : ∀ x ∈ Metric.ball x₀ ε, euclideanNorm (x₀ - x) ≤ δ / 2 := by
    intro x hx
    have hsymm : euclideanNorm (x₀ - x) = euclideanNorm (x - x₀) := by
      rw [← neg_sub, show euclideanNorm (-(x - x₀)) = euclideanNorm (x - x₀) by
        rw [← neg_one_smul ℝ, euclideanNorm_smul']; simp]
    rw [hsymm]
    refine (euclideanNorm_le_succ_mul_norm _).trans ?_
    have : ‖x - x₀‖ < ε := by rwa [← dist_eq_norm]
    have hd1 : (0 : ℝ) < d + 1 := by positivity
    calc ((d : ℝ) + 1) * ‖x - x₀‖ ≤ (d + 1) * ε := by nlinarith
      _ = δ / 2 := by rw [hε]; field_simp
  -- points of the ball stay at distance `δ / 2` from the support
  have hfar : ∀ x ∈ Metric.ball x₀ ε, ∀ y, g y ≠ 0 → δ / 2 ≤ euclideanNorm (x - y) := by
    intro x hx y hy
    have h2 := euclideanNorm_sub_ge (x₀ - y) (x₀ - x)
    have h3 := euclideanNorm_sub_ge x₀ y
    rw [show x₀ - y - (x₀ - x) = x - y by abel] at h2
    linarith [hgR y hy, hnear x hx]
  have hout : ∀ x ∈ Metric.ball x₀ ε, R < euclideanNorm x := by
    intro x hx
    have h2 := euclideanNorm_sub_ge x₀ (x₀ - x)
    rw [sub_sub_cancel] at h2
    linarith [hnear x hx]
  have hKc : ContinuousOn K {0}ᶜ := hK.continuousOn
  have hK'c : ContinuousOn (fderiv ℝ K) {0}ᶜ :=
    hK.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  have hball : Metric.ball x₀ ε ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ hε0
  have hcont : ∀ x, R < euclideanNorm x → Continuous fun y => g y * K (x - y) := fun x hx =>
    continuous_smul_kernel_sub hKc hg (notMem_tsupport_of_lt hgR hx)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := volume)
    (F := fun x y => g y * K (x - y)) (F' := fun x y => g y • fderiv ℝ K (x - y))
    (bound := fun y => |g y| *
    (C * (δ / 2) ^ β)) hball ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hball] with x hx
    exact (hcont x (hout x hx)).aestronglyMeasurable
  · exact (hcont x₀ (by linarith)).integrable_of_hasCompactSupport (hgc.mul_right)
  · exact (continuous_smul_kernel_sub hK'c hg
      (notMem_tsupport_of_lt hgR (by linarith))).aestronglyMeasurable
  · refine Eventually.of_forall fun y x hx => ?_
    by_cases hy : g y = 0
    · simp only [hy, zero_smul, norm_zero, abs_zero, zero_mul, le_refl]
    · rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hfy := hfar x hx y hy
      have hne : x - y ≠ 0 := fun h => by
        rw [h, euclideanNorm_zero_vec] at hfy
        linarith
      refine (hKd _ hne).trans (mul_le_mul_of_nonneg_left ?_ hC)
      exact Real.rpow_le_rpow_of_nonpos (by linarith) hfy hβ
  · exact (hg.abs.integrable_of_hasCompactSupport hgc.abs).mul_const _
  · refine Eventually.of_forall fun y x hx => ?_
    by_cases hy : g y = 0
    · simp only [hy, zero_mul, zero_smul]
      exact hasFDerivAt_const 0 x
    · have hfy := hfar x hx y hy
      have hne : x - y ≠ 0 := fun h => by
        rw [h, euclideanNorm_zero_vec] at hfy
        linarith
      have := ((differentiableAt_of_contDiffOn_off hK hne).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const y)).const_mul (g y)
      simpa using this

/-- `K` is smooth away from the origin and homogeneous of degree `α` there. -/
def IsHomogeneousKernel (K : Vec d → ℝ) (α : ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) K {0}ᶜ ∧ ∀ z : Vec d, z ≠ 0 → ∀ t : ℝ, 0 < t → K (t • z) = t ^ α * K z

theorem IsHomogeneousKernel.coordinateDerivative {K : Vec d → ℝ} {α : ℝ}
    (hK : IsHomogeneousKernel K α) (k : Fin d) :
    IsHomogeneousKernel (coordinateDerivative k K) (α - 1) :=
  ⟨contDiffOn_coordinateDerivative_off hK.1 k, coordinateDerivative_homogeneous hK.1 hK.2 k⟩

/-- The potential `x ↦ ∑ᵢ ∫ fᵢ(y) Kᵢ(x - y) dy` of a field `f` with a vector kernel `K`. -/
def kernelPotential (K : Fin d → Vec d → ℝ) (f : Vec d → Vec d) (x : Vec d) : ℝ :=
  ∑ i, ∫ y, f y i * K i (x - y)

theorem continuous_apply_of_continuous {f : Vec d → Vec d} (hf : Continuous f) (i : Fin d) :
    Continuous fun y => f y i := (continuous_apply i).comp hf

theorem hasCompactSupport_apply_of {f : Vec d → Vec d} (hfc : HasCompactSupport f) (i : Fin d) :
    HasCompactSupport fun y => f y i :=
  hfc.comp_left (g := fun v : Vec d => v i) rfl

theorem apply_ne_zero_support {f : Vec d → Vec d} {R : ℝ}
    (hfR : ∀ y, f y ≠ 0 → euclideanNorm y ≤ R) (i : Fin d) :
    ∀ y, f y i ≠ 0 → euclideanNorm y ≤ R := fun y hy =>
  hfR y fun h => hy (by rw [h]; rfl)

theorem abs_apply_le_euclideanNorm_vec (v : Vec d) (i : Fin d) : |v i| ≤ euclideanNorm v :=
  ((Real.norm_eq_abs (v i)) ▸ norm_le_pi_norm v i).trans (norm_le_euclideanNorm_vec v)

/-- **Derivatives of a kernel potential** away from the support: `∂ₖ (∑ᵢ ∫ fᵢ Kᵢ(· - y)) =
∑ᵢ ∫ fᵢ (∂ₖKᵢ)(· - y)` at every `|x| > R`, for homogeneous kernels of degree `α ≤ 1`. -/
theorem coordinateDerivative_kernelPotential {K : Fin d → Vec d → ℝ} {α : ℝ}
    (hK : ∀ i, IsHomogeneousKernel (K i) α) (hα : α ≤ 1) {f : Vec d → Vec d}
    (hf : Continuous f) (hfc : HasCompactSupport f) {R : ℝ}
    (hfR : ∀ y, f y ≠ 0 → euclideanNorm y ≤ R) {x : Vec d} (hx : R < euclideanNorm x)
    (k : Fin d) :
    coordinateDerivative k (kernelPotential K f) x =
      kernelPotential (fun i => coordinateDerivative k (K i)) f x := by
  have hD : ∀ i, HasFDerivAt (fun x => ∫ y, f y i * K i (x - y))
      (∫ y, f y i • fderiv ℝ (K i) (x - y)) x := fun i => by
    obtain ⟨C, hC0, hC⟩ := exists_norm_fderiv_le_of_homogeneous (hK i).1 (hK i).2
    exact hasFDerivAt_integral_kernel (hK i).1 hC0 (by linarith) hC
      (continuous_apply_of_continuous hf i) (hasCompactSupport_apply_of hfc i)
      (apply_ne_zero_support hfR i) hx
  have hint : ∀ i, Integrable fun y => f y i • fderiv ℝ (K i) (x - y) := fun i =>
    (continuous_smul_kernel_sub ((hK i).1.continuousOn_fderiv_of_isOpen isOpen_compl_singleton
      (by simp)) (continuous_apply_of_continuous hf i)
      (notMem_tsupport_of_lt (apply_ne_zero_support hfR i) hx)).integrable_of_hasCompactSupport
      (hasCompactSupport_apply_of hfc i).smul_right
  have hsum : HasFDerivAt (kernelPotential K f)
      (∑ i, ∫ y, f y i • fderiv ℝ (K i) (x - y)) x := by
    unfold kernelPotential
    exact HasFDerivAt.fun_sum fun i _ => hD i
  unfold coordinateDerivative
  rw [hsum.fderiv]
  unfold kernelPotential
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.integral_apply (hint i)]
  rfl

/-- **Decay of a kernel potential**: for `|Kᵢ(z)| ≤ C |z|^β`, `β ≤ 0`, and `f` supported in the
closed ball of radius `R > 0`, `|∑ᵢ ∫ fᵢ(y) Kᵢ(x - y) dy| ≤ d C (|x|/2)^β ‖f‖₁` for `|x| ≥ 2R`. -/
theorem abs_kernelPotential_le {K : Fin d → Vec d → ℝ} {C β : ℝ} (hC : 0 ≤ C) (hβ : β ≤ 0)
    (hKb : ∀ i, ∀ z : Vec d, z ≠ 0 → |K i z| ≤ C * euclideanNorm z ^ β)
    {f : Vec d → Vec d} (hf : Continuous f) (hfc : HasCompactSupport f) {R : ℝ} (hR : 0 < R)
    (hfR : ∀ y, f y ≠ 0 → euclideanNorm y ≤ R) {x : Vec d} (hx : 2 * R ≤ euclideanNorm x) :
    |kernelPotential K f x| ≤
      d * (C * (euclideanNorm x / 2) ^ β * ∫ y, euclideanNorm (f y)) := by
  have hfI : Integrable fun y => euclideanNorm (f y) :=
    (continuous_euclideanNorm_on_vec.comp hf).integrable_of_hasCompactSupport
      (hfc.comp_left (g := euclideanNorm) (by simp [euclideanNorm, euclideanSq, dot]))
  have hx2 : 0 < euclideanNorm x / 2 := by linarith
  have hterm : ∀ i, |∫ y, f y i * K i (x - y)| ≤
      C * (euclideanNorm x / 2) ^ β * ∫ y, euclideanNorm (f y) := fun i => by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hfI.const_mul _) (Eventually.of_forall fun y => ?_)
    by_cases hy : f y i = 0
    · simp only [hy, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hx2.le _)) (PDE.vecEuclideanNorm_nonneg _)
    · have hyR := apply_ne_zero_support hfR i y hy
      have hxy : euclideanNorm x / 2 ≤ euclideanNorm (x - y) := by
        linarith [euclideanNorm_sub_ge x y]
      have hne : x - y ≠ 0 := fun h => by
        rw [h, euclideanNorm_zero_vec] at hxy
        linarith
      rw [Real.norm_eq_abs, abs_mul, mul_comm (C * _)]
      refine mul_le_mul (abs_apply_le_euclideanNorm_vec _ _) ((hKb i _ hne).trans ?_)
        (abs_nonneg _) (PDE.vecEuclideanNorm_nonneg _)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx2 hxy hβ) hC
  unfold kernelPotential
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  simp

/-- **Dipole decay of a kernel potential**: if moreover `∫ fᵢ = 0` for every `i` and
`‖DKᵢ(z)‖ ≤ C |z|^{β-1}`, then `|∑ᵢ ∫ fᵢ(y) Kᵢ(x - y) dy| ≤ d C (|x|/2)^{β-1} R ‖f‖₁` for
`|x| ≥ 2R`: subtract `Kᵢ(x) ∫ fᵢ = 0` and use the mean value inequality on `[x - y, x]`. -/
theorem abs_kernelPotential_le_of_integral_eq_zero {K : Fin d → Vec d → ℝ} {C β : ℝ}
    (hC : 0 ≤ C) (hβ : β ≤ 1) (hKs : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (K i) {0}ᶜ)
    (hKd : ∀ i, ∀ z : Vec d, z ≠ 0 → ‖fderiv ℝ (K i) z‖ ≤ C * euclideanNorm z ^ (β - 1))
    {f : Vec d → Vec d} (hf : Continuous f) (hfc : HasCompactSupport f) {R : ℝ} (hR : 0 < R)
    (hfR : ∀ y, f y ≠ 0 → euclideanNorm y ≤ R) (hmean : ∀ i, ∫ y, f y i = 0) {x : Vec d}
    (hx : 2 * R ≤ euclideanNorm x) :
    |kernelPotential K f x| ≤
      d * (C * (euclideanNorm x / 2) ^ (β - 1) * R * ∫ y, euclideanNorm (f y)) := by
  have hfI : Integrable fun y => euclideanNorm (f y) :=
    (continuous_euclideanNorm_on_vec.comp hf).integrable_of_hasCompactSupport
      (hfc.comp_left (g := euclideanNorm) (by simp [euclideanNorm, euclideanSq, dot]))
  have hx2 : 0 < euclideanNorm x / 2 := by linarith
  have hβ1 : β - 1 ≤ 0 := by linarith
  have hxR : R < euclideanNorm x := by linarith
  have hterm : ∀ i, |∫ y, f y i * K i (x - y)| ≤
      C * (euclideanNorm x / 2) ^ (β - 1) * R * ∫ y, euclideanNorm (f y) := fun i => by
    have hfi := continuous_apply_of_continuous hf i
    have hfic := hasCompactSupport_apply_of hfc i
    have hI1 : Integrable fun y => f y i * K i (x - y) :=
      (continuous_smul_kernel_sub (hKs i).continuousOn hfi
        (notMem_tsupport_of_lt (apply_ne_zero_support hfR i) hxR)).integrable_of_hasCompactSupport
        hfic.mul_right
    have hI2 : Integrable fun y => f y i * K i x :=
      (hfi.integrable_of_hasCompactSupport hfic).mul_const _
    have hsub : ∫ y, f y i * K i (x - y) = ∫ y, f y i * (K i (x - y) - K i x) := by
      rw [show (fun y => f y i * (K i (x - y) - K i x)) =
          fun y => f y i * K i (x - y) - f y i * K i x from funext fun y => by ring,
        integral_sub hI1 hI2, integral_mul_const, hmean i, zero_mul, sub_zero]
    rw [hsub, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hfI.const_mul _) (Eventually.of_forall fun y => ?_)
    by_cases hy : f y i = 0
    · simp only [hy, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hx2.le _)) hR.le)
        (PDE.vecEuclideanNorm_nonneg _)
    · have hyR := apply_ne_zero_support hfR i y hy
      -- the segment `[x, x - y]` stays at distance `|x|/2` from the origin
      have hseg : ∀ w ∈ segment ℝ x (x - y), euclideanNorm x / 2 ≤ euclideanNorm w := by
        intro w hw
        rw [segment_eq_image'] at hw
        obtain ⟨θ, hθ, rfl⟩ := hw
        have h1 := euclideanNorm_sub_ge x (θ • y)
        rw [euclideanNorm_smul', abs_of_nonneg hθ.1] at h1
        have h2 : θ * euclideanNorm y ≤ R :=
          (mul_le_of_le_one_left (PDE.vecEuclideanNorm_nonneg y) hθ.2).trans hyR
        show euclideanNorm x / 2 ≤ euclideanNorm (x + θ • (x - y - x))
        rw [show x + θ • (x - y - x) = x - θ • y by
          rw [sub_sub_cancel_left, smul_neg, ← sub_eq_add_neg]]
        linarith
      have hne : ∀ w ∈ segment ℝ x (x - y), w ≠ 0 := fun w hw h => by
        have := hseg w hw
        rw [h, euclideanNorm_zero_vec] at this
        linarith
      have hmv := (convex_segment x (x - y)).norm_image_sub_le_of_norm_fderiv_le
        (f := K i) (fun w hw => differentiableAt_of_contDiffOn_off (hKs i) (hne w hw))
        (fun w hw => (hKd i w (hne w hw)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hx2 (hseg w hw) hβ1) hC))
        (left_mem_segment ℝ x (x - y)) (right_mem_segment ℝ x (x - y))
      rw [show x - y - x = -y by abel, norm_neg] at hmv
      have hyn : ‖y‖ ≤ R := (norm_le_euclideanNorm_vec y).trans hyR
      rw [norm_mul, Real.norm_eq_abs, mul_comm (C * _ * R)]
      refine mul_le_mul (abs_apply_le_euclideanNorm_vec _ _) (hmv.trans ?_) (norm_nonneg _)
        (PDE.vecEuclideanNorm_nonneg _)
      exact mul_le_mul_of_nonneg_left hyn (mul_nonneg hC (Real.rpow_nonneg hx2.le _))
  unfold kernelPotential
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  simp

end Kernel

/-- An upper ellipticity constant `1 + ∑ᵢⱼ |āᵢⱼ|` of a matrix. -/
def matrixUpperBound (a : Mat d) : ℝ := 1 + ∑ i, ∑ j, |a i j|

theorem one_le_matrixUpperBound (a : Mat d) : 1 ≤ matrixUpperBound a := by
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (a i j)
  unfold matrixUpperBound
  linarith

theorem sq_apply_le_euclideanSq_vec (ξ : Vec d) (i : Fin d) : ξ i ^ 2 ≤ euclideanSq ξ := by
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => ξ j * ξ j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- The two-sided ellipticity of `ā` in the form used by the Newtonian potential library. -/
theorem pde_ellipticity {a : Mat d} (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))
    (ξ : Vec d) :
    (matrixUpperBound a)⁻¹ * PDE.vecNormSq ξ ≤ PDE.vecDot ξ (PDE.matVecMul a ξ) ∧
      PDE.vecDot ξ (PDE.matVecMul a ξ) ≤ matrixUpperBound a * PDE.vecNormSq ξ := by
  have hsq : PDE.vecNormSq ξ = euclideanSq ξ := rfl
  have hdot : PDE.vecDot ξ (PDE.matVecMul a ξ) = dot ξ (a.mulVec ξ) := rfl
  have hΛ := one_le_matrixUpperBound a
  have h0 : 0 ≤ euclideanSq ξ := by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (ξ i)
  rw [hsq, hdot]
  refine ⟨le_trans ?_ (ha ξ), ?_⟩
  · calc (matrixUpperBound a)⁻¹ * euclideanSq ξ ≤ 1 * euclideanSq ξ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hΛ) h0
      _ = euclideanSq ξ := one_mul _
  · have hij : ∀ i j, ξ i * (a i j * ξ j) ≤ |a i j| * euclideanSq ξ := fun i j => by
      have h1 : |ξ i * ξ j| ≤ euclideanSq ξ := by
        rw [abs_mul]
        nlinarith [sq_apply_le_euclideanSq_vec ξ i, sq_apply_le_euclideanSq_vec ξ j,
          abs_nonneg (ξ i),
          abs_nonneg (ξ j), sq_abs (ξ i), sq_abs (ξ j)]
      calc ξ i * (a i j * ξ j) = a i j * (ξ i * ξ j) := by ring
        _ ≤ |a i j * (ξ i * ξ j)| := le_abs_self _
        _ = |a i j| * |ξ i * ξ j| := abs_mul _ _
        _ ≤ |a i j| * euclideanSq ξ := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    calc dot ξ (a.mulVec ξ) = ∑ i, ∑ j, ξ i * (a i j * ξ j) := by
          unfold dot Matrix.mulVec dotProduct
          simp only [Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, |a i j| * euclideanSq ξ :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hij i j
      _ = (∑ i, ∑ j, |a i j|) * euclideanSq ξ := by simp only [Finset.sum_mul]
      _ ≤ matrixUpperBound a * euclideanSq ξ := by
          unfold matrixUpperBound
          nlinarith

/-- The potential `u(x) = ∫ ∇Γ_ā(x - y) · f(y) dy` of the field `f`, where `Γ_ā` is the
fundamental solution of `-∇·ā∇`: `∇Γ_ā(z) = ā⁻¹z / (d |B₁| √(det ā) (z·ā⁻¹z)^{d/2})`. For
`f ∈ C_c^∞`, it solves `∇·ā∇u = ∇·f` (`div_mulVec_gradient_constantCoefficientPotential`), so that
`∇u = P_ā f` in (5.11) and (5.47). -/
def constantCoefficientPotential (a : Mat d) (f : Vec d → Vec d) : Vec d → ℝ :=
  PDE.newtonPotentialMat a f

/-- The field of coordinate derivatives `∂ₖ f`. -/
def coordDerivField (k : Fin d) (f : Vec d → Vec d) : Vec d → Vec d :=
  fun y i => coordinateDerivative k (fun z => f z i) y

section Potential

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))
include hd hsym ha

omit hd hsym ha in
theorem contDiff_coordDerivField {f : Vec d → Vec d} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : Fin d) :
    ContDiff ℝ (⊤ : ℕ∞) (coordDerivField k f) :=
  contDiff_pi.2 fun i => contDiff_coordinateDerivative (contDiff_pi.1 hf i) k

omit hd hsym ha in
theorem tsupport_apply_subset_tsupport (f : Vec d → Vec d) (i : Fin d) :
    tsupport (fun z => f z i) ⊆ tsupport f :=
  closure_mono fun z hz h => hz (by simp only [h]; rfl)

omit hd hsym ha in
theorem hasCompactSupport_coordDerivField {f : Vec d → Vec d} (hfc : HasCompactSupport f)
    (k : Fin d) : HasCompactSupport (coordDerivField k f) := by
  refine HasCompactSupport.intro hfc.isCompact fun y hy => ?_
  funext i
  exact coordinateDerivative_eq_zero_of_notMem_tsupport
    (fun h => hy (tsupport_apply_subset_tsupport f i h)) k

/-- The potential of a smooth compactly supported field is smooth. -/
theorem contDiff_constantCoefficientPotential {f : Vec d → Vec d}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) :
    ContDiff ℝ (⊤ : ℕ∞) (constantCoefficientPotential a f) :=
  (PDE.NewtonMatPotentialSmoothProof.result d hd _ (by linarith [one_le_matrixUpperBound a]) a
    hsym (pde_ellipticity ha) f hf hfc).1

/-- `∂ₖ u_f = u_{∂ₖ f}`. -/
theorem coordinateDerivative_constantCoefficientPotential {f : Vec d → Vec d}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (k : Fin d) :
    coordinateDerivative k (constantCoefficientPotential a f) =
      constantCoefficientPotential a (coordDerivField k f) :=
  funext fun x => (PDE.NewtonMatPotentialSmoothProof.result d hd _
    (by linarith [one_le_matrixUpperBound a]) a hsym (pde_ellipticity ha) f hf hfc).2 k x

/-- Representation: a smooth compactly supported `w` with `∇·ā∇w = ∇·F` is the potential of
`F`. -/
theorem eq_constantCoefficientPotential {w : Vec d → ℝ} {F : Vec d → Vec d}
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hwc : HasCompactSupport w)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F)
    (hdiv : ∀ x, ∑ j, coordinateDerivative j (fun y => (a.mulVec (gradient w y)) j) x =
      ∑ j, coordinateDerivative j (fun y => F y j) x) :
    w = constantCoefficientPotential a F :=
  PDE.NewtonMatRepresentationProof.result d hd _ (by linarith [one_le_matrixUpperBound a]) a
    hsym (pde_ellipticity ha) w F hw hwc hF hFc hdiv

theorem constantCoefficientPotential_add {F G : Vec d → Vec d}
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hFc : HasCompactSupport F)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hGc : HasCompactSupport G) :
    constantCoefficientPotential a (F + G) =
      constantCoefficientPotential a F + constantCoefficientPotential a G := by
  have h := PDE.NewtonMatPotentialLinearProof.result d hd _
    (by linarith [one_le_matrixUpperBound a]) a hsym (pde_ellipticity ha) Finset.univ
    (fun _ => (1 : ℝ)) ![F, G] (fun i _ => by fin_cases i <;> simp [hF.continuous, hG.continuous])
    (fun i _ => by fin_cases i <;> simp [hFc, hGc])
  simpa [Fin.sum_univ_two, constantCoefficientPotential] using h

theorem constantCoefficientPotential_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {F : ι → Vec d → Vec d} (hF : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (F i))
    (hFc : ∀ i, HasCompactSupport (F i)) :
    constantCoefficientPotential a (∑ i ∈ s, c i • F i) =
      ∑ i ∈ s, c i • constantCoefficientPotential a (F i) :=
  PDE.NewtonMatPotentialLinearProof.result d hd _ (by linarith [one_le_matrixUpperBound a]) a
    hsym (pde_ellipticity ha) s c F (fun i _ => (hF i).continuous) (fun i _ => hFc i)

omit hd hsym ha in
theorem coordinateDerivative_mulVec_gradient {w : Vec d → ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (j : Fin d) (x : Vec d) :
    coordinateDerivative j (fun y => (a.mulVec (gradient w y)) j) x =
      ∑ k, a j k * coordinateDerivative j (coordinateDerivative k w) x := by
  have h := coordinateDerivative_sum_const_mul Finset.univ (a j)
    (G := fun k => coordinateDerivative k w)
    (fun k => (contDiff_coordinateDerivative hw k).differentiable (by simp)) j x
  simpa [Matrix.mulVec, dotProduct, gradient] using h

/-- **The equation `∇·ā∇u = ∇·f`**, classically, for the potential of `f ∈ C_c^∞`. The second
derivatives `∂ⱼ∂ₖu = u_{∂ⱼ∂ₖf}` give `∇·ā∇u = u_{Lf}` with `Lf = ∑ āⱼₖ ∂ⱼ∂ₖ f`; the field
`H = Lf - ā∇(∇·f)` is divergence free, so `u_H = 0` by the representation formula applied to
`w = 0`, while `u_{ā∇(∇·f)} = ∇·f` by the representation formula applied to `w = ∇·f`. -/
theorem div_mulVec_gradient_constantCoefficientPotential {f : Vec d → Vec d}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f) (x : Vec d) :
    ∑ j, coordinateDerivative j
        (fun y => (a.mulVec (gradient (constantCoefficientPotential a f) y)) j) x =
      ∑ j, coordinateDerivative j (fun y => f y j) x := by
  set u := constantCoefficientPotential a f
  have hfi : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun z => f z i) := fun i => contDiff_pi.1 hf i
  -- `∂ⱼ∂ₖ u = u_{∂ⱼ∂ₖ f}`
  have hDD : ∀ j k, coordinateDerivative j (coordinateDerivative k u) =
      constantCoefficientPotential a (coordDerivField j (coordDerivField k f)) := fun j k => by
    rw [coordinateDerivative_constantCoefficientPotential hd hsym ha hf hfc k,
      coordinateDerivative_constantCoefficientPotential hd hsym ha
        (contDiff_coordDerivField hf k) (hasCompactSupport_coordDerivField hfc k) j]
  -- the divergence `g = ∇·f` and the fields `Lf`, `ā∇g`, `H`
  set g : Vec d → ℝ := fun y => ∑ j, coordinateDerivative j (fun z => f z j) y with hg_def
  have hg : ContDiff ℝ (⊤ : ℕ∞) g :=
    ContDiff.sum fun j _ => contDiff_coordinateDerivative (hfi j) j
  have hgc : HasCompactSupport g := by
    refine HasCompactSupport.intro hfc.isCompact fun y hy => ?_
    exact Finset.sum_eq_zero fun j _ => coordinateDerivative_eq_zero_of_notMem_tsupport
      (fun h => hy (tsupport_apply_subset_tsupport f j h)) j
  let P : Fin d × Fin d → Vec d → Vec d := fun p => coordDerivField p.1 (coordDerivField p.2 f)
  have hP : ∀ p, ContDiff ℝ (⊤ : ℕ∞) (P p) := fun p =>
    contDiff_coordDerivField (contDiff_coordDerivField hf p.2) p.1
  have hPc : ∀ p, HasCompactSupport (P p) := fun p =>
    hasCompactSupport_coordDerivField (hasCompactSupport_coordDerivField hfc p.2) p.1
  let Lf : Vec d → Vec d := ∑ p : Fin d × Fin d, a p.1 p.2 • P p
  let Ag : Vec d → Vec d := fun y => a.mulVec (gradient g y)
  have hAg : ContDiff ℝ (⊤ : ℕ∞) Ag := by
    refine contDiff_pi.2 fun i => ?_
    simp only [Ag, Matrix.mulVec, dotProduct, gradient]
    exact ContDiff.sum fun k _ => contDiff_const.mul (contDiff_coordinateDerivative hg k)
  have hAgc : HasCompactSupport Ag := by
    refine HasCompactSupport.intro hgc.isCompact fun y hy => ?_
    funext i
    simp only [Ag, Matrix.mulVec, dotProduct, gradient, Pi.zero_apply]
    exact Finset.sum_eq_zero fun k _ => by
      rw [coordinateDerivative_eq_zero_of_notMem_tsupport hy k, mul_zero]
  have hLf : ContDiff ℝ (⊤ : ℕ∞) Lf := by
    have e : Lf = fun x => ∑ p : Fin d × Fin d, a p.1 p.2 • P p x := by
      funext x
      simp [Lf, Finset.sum_apply]
    rw [e]
    exact ContDiff.sum fun p _ => (hP p).const_smul (a p.1 p.2)
  have hLfc : HasCompactSupport Lf := by
    simp only [Lf]
    exact HasCompactSupport.finset_sum fun p _ => (hPc p).smul_left
  -- step 1: `∇·ā∇u = u_{Lf}`
  have h1 : ∑ j, coordinateDerivative j (fun y => (a.mulVec (gradient u y)) j) x =
      constantCoefficientPotential a Lf x := by
    rw [constantCoefficientPotential_sum hd hsym ha Finset.univ _ hP hPc]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coordinateDerivative_mulVec_gradient
      (contDiff_constantCoefficientPotential hd hsym ha hf hfc) j x]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hDD]
  -- step 2: `u_{ā∇g} = g`
  have h2 : g = constantCoefficientPotential a Ag :=
    eq_constantCoefficientPotential hd hsym ha hg hgc hAg hAgc fun _ => rfl
  -- step 3: `u_{Lf - ā∇g} = 0`
  have hDDD : ∀ (i j k : Fin d) (h : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) h →
      coordinateDerivative i (coordinateDerivative j (coordinateDerivative k h)) =
        coordinateDerivative j (coordinateDerivative k (coordinateDerivative i h)) :=
    fun i j k h hh => by
      rw [coordinateDerivative_comm (contDiff_coordinateDerivative hh k) i j,
        coordinateDerivative_comm hh i k]
  have hdivH : ∀ y, ∑ j, coordinateDerivative j (fun z => (Lf - Ag) z j) y = 0 := by
    intro y
    have hdiff : ∀ {h : Vec d → ℝ}, ContDiff ℝ (⊤ : ℕ∞) h → Differentiable ℝ h :=
      fun hh => hh.differentiable (by simp)
    have eL : ∀ j, coordinateDerivative j (fun z => Lf z j) y =
        ∑ p : Fin d × Fin d, a p.1 p.2 * coordinateDerivative p.1
          (coordinateDerivative p.2 (coordinateDerivative j (fun z => f z j))) y := by
      intro j
      have e : (fun z => Lf z j) = fun z => ∑ p : Fin d × Fin d, a p.1 p.2 *
          coordinateDerivative p.1 (coordinateDerivative p.2 (fun z => f z j)) z := by
        funext z
        simp [Lf, P, coordDerivField, Finset.sum_apply]
      rw [e, coordinateDerivative_sum_const_mul _ _ (fun p => hdiff
        (contDiff_coordinateDerivative (contDiff_coordinateDerivative (hfi j) _) _)) j y]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hDDD j p.1 p.2 _ (hfi j)]
    have hDg : ∀ k, coordinateDerivative k g = fun z =>
        ∑ i, coordinateDerivative k (coordinateDerivative i (fun w => f w i)) z := fun k => by
      funext z
      have := coordinateDerivative_sum_const_mul Finset.univ (fun _ => (1 : ℝ))
        (G := fun i => coordinateDerivative i (fun w => f w i))
        (fun i => hdiff (contDiff_coordinateDerivative (hfi i) i)) k z
      simpa [g] using this
    have eA : ∀ j, coordinateDerivative j (fun z => Ag z j) y =
        ∑ k, a j k * ∑ i, coordinateDerivative j
          (coordinateDerivative k (coordinateDerivative i (fun w => f w i))) y := by
      intro j
      rw [show (fun z => Ag z j) = fun z => (a.mulVec (gradient g z)) j from rfl,
        coordinateDerivative_mulVec_gradient hg j y]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hDg k]
      congr 1
      have := coordinateDerivative_sum_const_mul Finset.univ (fun _ => (1 : ℝ))
        (G := fun i => coordinateDerivative k (coordinateDerivative i (fun w => f w i)))
        (fun i => hdiff (contDiff_coordinateDerivative
          (contDiff_coordinateDerivative (hfi i) i) k)) j y
      simpa using this
    have esub : ∀ j, coordinateDerivative j (fun z => (Lf - Ag) z j) y =
        coordinateDerivative j (fun z => Lf z j) y -
          coordinateDerivative j (fun z => Ag z j) y := by
      intro j
      have hL : DifferentiableAt ℝ (fun z => Lf z j) y := hdiff (contDiff_pi.1 hLf j) y
      have hA : DifferentiableAt ℝ (fun z => Ag z j) y := hdiff (contDiff_pi.1 hAg j) y
      unfold coordinateDerivative
      rw [show (fun z => (Lf - Ag) z j) = fun z => Lf z j - Ag z j from rfl,
        fderiv_fun_sub hL hA]
      rfl
    simp_rw [esub, eL, eA]
    rw [Finset.sum_sub_distrib, sub_eq_zero, Finset.sum_comm, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
  have h3 : (0 : Vec d → ℝ) = constantCoefficientPotential a (Lf - Ag) := by
    refine eq_constantCoefficientPotential hd hsym ha contDiff_const HasCompactSupport.zero
      (hLf.sub hAg) (hLfc.sub hAgc) fun y => ?_
    rw [hdivH y]
    have hg0 : ∀ y, gradient (0 : Vec d → ℝ) y = 0 := fun y => by
      funext i
      simp [gradient, coordinateDerivative]
    simp only [hg0, Matrix.mulVec_zero, Pi.zero_apply]
    simp [coordinateDerivative]
  have hsplit : Lf = Ag + (Lf - Ag) := by abel
  have h4 := constantCoefficientPotential_add (F := Ag) (G := Lf - Ag) hd hsym ha hAg hAgc
    (hLf.sub hAg) (hLfc.sub hAgc)
  rw [h1, hsplit, h4, ← h2, ← h3]
  simp [g]

end Potential

section Uniform

theorem exists_uniform_abs_le {K : Fin d → Vec d → ℝ} {α : ℝ}
    (hK : ∀ i, IsHomogeneousKernel (K i) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z : Vec d, z ≠ 0 → |K i z| ≤ C * euclideanNorm z ^ α := by
  have h := fun i => exists_abs_le_rpow_of_homogeneous (hK i).1.continuousOn (hK i).2
  choose C hC0 hC using h
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i, fun i z hz => (hC i z hz).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ i))
    (Real.rpow_nonneg (PDE.vecEuclideanNorm_nonneg z) _)

theorem exists_uniform_norm_fderiv_le {K : Fin d → Vec d → ℝ} {α : ℝ}
    (hK : ∀ i, IsHomogeneousKernel (K i) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ z : Vec d, z ≠ 0 →
      ‖fderiv ℝ (K i) z‖ ≤ C * euclideanNorm z ^ (α - 1) := by
  have h := fun i => exists_norm_fderiv_le_of_homogeneous (hK i).1 (hK i).2
  choose C hC0 hC using h
  refine ⟨∑ i, C i, Finset.sum_nonneg fun i _ => hC0 i, fun i z hz => (hC i z hz).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hC0 j) (Finset.mem_univ i))
    (Real.rpow_nonneg (PDE.vecEuclideanNorm_nonneg z) _)

/-- The decay `|∑ᵢ ∫ fᵢ(y) Kᵢ(x - y) dy| ≤ C |x|^α ‖f‖₁`, `|x| ≥ 2R`, with `C` depending only on
the kernels, homogeneous of degree `α ≤ 0`. -/
theorem exists_abs_kernelPotential_le {K : Fin d → Vec d → ℝ} {α : ℝ}
    (hK : ∀ i, IsHomogeneousKernel (K i) α) (hα : α ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → Vec d, Continuous f → HasCompactSupport f →
      ∀ R : ℝ, 0 < R → (∀ y, f y ≠ 0 → euclideanNorm y ≤ R) → ∀ x : Vec d,
        2 * R ≤ euclideanNorm x →
          |kernelPotential K f x| ≤ C * euclideanNorm x ^ α * ∫ y, euclideanNorm (f y) := by
  obtain ⟨C, hC0, hC⟩ := exists_uniform_abs_le hK
  refine ⟨d * C * 2 ^ (-α), by positivity, fun f hf hfc R hR hfR x hx => ?_⟩
  refine (abs_kernelPotential_le hC0 hα hC hf hfc hR hfR hx).trans (le_of_eq ?_)
  rw [PDE.half_rpow_eq (a := euclideanNorm x) (PDE.vecEuclideanNorm_nonneg x)]
  ring

/-- The dipole decay `|∑ᵢ ∫ fᵢ(y) Kᵢ(x - y) dy| ≤ C R |x|^{α-1} ‖f‖₁` for fields of mean zero,
`|x| ≥ 2R`, with `C` depending only on the kernels, homogeneous of degree `α ≤ 1`. -/
theorem exists_abs_kernelPotential_le_of_integral_eq_zero {K : Fin d → Vec d → ℝ} {α : ℝ}
    (hK : ∀ i, IsHomogeneousKernel (K i) α) (hα : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → Vec d, Continuous f → HasCompactSupport f →
      ∀ R : ℝ, 0 < R → (∀ y, f y ≠ 0 → euclideanNorm y ≤ R) → (∀ i, ∫ y, f y i = 0) →
        ∀ x : Vec d, 2 * R ≤ euclideanNorm x →
          |kernelPotential K f x| ≤
            C * R * euclideanNorm x ^ (α - 1) * ∫ y, euclideanNorm (f y) := by
  obtain ⟨C, hC0, hC⟩ := exists_uniform_norm_fderiv_le hK
  refine ⟨d * C * 2 ^ (-(α - 1)), by positivity, fun f hf hfc R hR hfR hmean x hx => ?_⟩
  refine (abs_kernelPotential_le_of_integral_eq_zero hC0 hα (fun i => (hK i).1) hC hf hfc hR
    hfR hmean hx).trans (le_of_eq ?_)
  rw [PDE.half_rpow_eq (a := euclideanNorm x) (PDE.vecEuclideanNorm_nonneg x)]
  ring

end Uniform

section GreenKernel

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))
include hd hsym ha

/-- The components `∂ᵢΓ_ā` of the gradient of the fundamental solution. -/
def greenGradientKernel (a : Mat d) (i : Fin d) (z : Vec d) : ℝ := PDE.newtonKernelMat a z i

/-- `∂ᵢΓ_ā` is smooth away from the origin and homogeneous of degree `1 - d`. -/
theorem isHomogeneousKernel_greenGradientKernel (i : Fin d) :
    IsHomogeneousKernel (greenGradientKernel a i) (1 - d) := by
  obtain ⟨S, hS, hdet⟩ := PDE.MatChange.exists_factor (PDE.MatChange.posDef_of_ellipticity
    (by linarith [one_le_matrixUpperBound a] : (0 : ℝ) < matrixUpperBound a) hsym
    (pde_ellipticity ha))
  set q : Vec d → ℝ := fun z => PDE.vecDot z (PDE.matVecMul a⁻¹ z) with hq_def
  have hq : ∀ z, q z = PDE.vecNormSq (PDE.matVecMul S⁻¹ z) := fun z =>
    (PDE.MatChange.vecNormSq_inv_matVecMul hS z).symm
  have hq0 : ∀ z, 0 ≤ q z := fun z => by rw [hq]; exact PDE.vecNormSq_nonneg _
  have hqpos : ∀ z : Vec d, z ≠ 0 → 0 < q z := fun z hz => by
    rw [hq]
    refine lt_of_le_of_ne (PDE.vecNormSq_nonneg _) fun h => hz ?_
    have h0 := PDE.vecNormSq_eq_zero h.symm
    have : PDE.matVecMul S (PDE.matVecMul S⁻¹ z) = z := by
      rw [PDE.MatChange.matVecMul_matVecMul, PDE.MatChange.mul_inv_self hdet,
        PDE.MatChange.matVecMul_one]
    rw [← this, h0]
    funext j
    simp [PDE.matVecMul]
  set c : ℝ := (d : ℝ) * (volume (PDE.euclideanBall (0 : Vec d) 1)).toReal * Real.sqrt a.det
  have hc : 0 < c := by
    have h1 := PDE.volume_euclideanBall_toReal_pos (0 : Vec d) (R := 1) one_pos
    have h2 : 0 < a.det := by
      rw [PDE.MatChange.det_eq_sq hS]
      exact pow_pos (abs_pos.2 hdet) 2 |>.trans_le (le_of_eq (sq_abs _)) |>.trans_le le_rfl
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hE : ∀ z, greenGradientKernel a i z = 1 / (c * q z ^ ((d : ℝ) / 2)) *
      PDE.matVecMul a⁻¹ z i := fun z => rfl
  have hqs : ContDiff ℝ (⊤ : ℕ∞) q := by
    simp only [hq_def, PDE.vecDot, PDE.matVecMul]
    fun_prop
  have hlin : ∀ i : Fin d, ContDiff ℝ (⊤ : ℕ∞) fun z : Vec d => PDE.matVecMul a⁻¹ z i :=
    fun i => by simp only [PDE.matVecMul]; fun_prop
  refine ⟨fun z hz => ?_, fun z hz t ht => ?_⟩
  · have hz' : z ≠ 0 := hz
    refine ContDiffAt.contDiffWithinAt ?_
    have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => q z ^ ((d : ℝ) / 2)) z :=
      hqs.contDiffAt.rpow_const_of_ne (hqpos z hz').ne'
    have hne : c * q z ^ ((d : ℝ) / 2) ≠ 0 :=
      (mul_pos hc (Real.rpow_pos_of_pos (hqpos z hz') _)).ne'
    have hfun : greenGradientKernel a i = fun z => 1 / (c * q z ^ ((d : ℝ) / 2)) *
        PDE.matVecMul a⁻¹ z i := funext hE
    rw [hfun]
    exact ((contDiffAt_const (c := (1 : ℝ))).div (contDiffAt_const.mul hp) hne).mul
      (hlin i).contDiffAt
  · have hqt : q (t • z) = t ^ 2 * q z := by
      simp only [hq_def, PDE.vecDot, PDE.matVecMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hlt : PDE.matVecMul a⁻¹ (t • z) i = t * PDE.matVecMul a⁻¹ z i := by
      simp only [PDE.matVecMul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hpow : (t ^ 2 * q z) ^ ((d : ℝ) / 2) = t ^ (d : ℝ) * q z ^ ((d : ℝ) / 2) := by
      rw [Real.mul_rpow (sq_nonneg t) (hq0 z), ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
      congr 2
      push_cast
      ring
    have htd : 0 < t ^ (d : ℝ) := Real.rpow_pos_of_pos ht _
    have hqz := hqpos z hz
    rw [hE, hE, hqt, hlt, hpow, Real.rpow_sub ht, Real.rpow_one]
    field_simp

/-- For `|x| > R` the potential of a field supported in the closed ball of radius `R` is the
kernel potential with the kernel `∇Γ_ā`. -/
theorem constantCoefficientPotential_eq_kernelPotential {f : Vec d → Vec d}
    (hf : Continuous f) (hfc : HasCompactSupport f) {R : ℝ}
    (hfR : ∀ y, f y ≠ 0 → euclideanNorm y ≤ R) {x : Vec d} (hx : R < euclideanNorm x) :
    constantCoefficientPotential a f x = kernelPotential (greenGradientKernel a) f x := by
  have hint : ∀ i, Integrable fun y => f y i * greenGradientKernel a i (x - y) := fun i =>
    (continuous_smul_kernel_sub
      (isHomogeneousKernel_greenGradientKernel hd hsym ha i).1.continuousOn
      (continuous_apply_of_continuous hf i)
      (notMem_tsupport_of_lt (apply_ne_zero_support hfR i) hx)).integrable_of_hasCompactSupport
      (hasCompactSupport_apply_of hfc i).mul_right
  unfold constantCoefficientPotential PDE.newtonPotentialMat kernelPotential
  rw [← integral_finsetSum _ fun i _ => hint i]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [PDE.vecDot, greenGradientKernel]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem eventuallyEq_constantCoefficientPotential {f : Vec d → Vec d}
    (hf : Continuous f) (hfc : HasCompactSupport f) {R : ℝ}
    (hfR : ∀ y, f y ≠ 0 → euclideanNorm y ≤ R) {x : Vec d} (hx : R < euclideanNorm x) :
    constantCoefficientPotential a f =ᶠ[𝓝 x] kernelPotential (greenGradientKernel a) f := by
  filter_upwards [(isOpen_lt continuous_const continuous_euclideanNorm_on_vec).mem_nhds hx]
    with x' hx' using constantCoefficientPotential_eq_kernelPotential hd hsym ha hf hfc hfR hx'

/-- `∂ₖu(x) = ∑ᵢ ∫ fᵢ(y) ∂ₖ∂ᵢΓ_ā(x - y) dy` for `|x| > R`. -/
theorem coordinateDerivative_constantCoefficientPotential_eq {f : Vec d → Vec d}
    (hf : Continuous f) (hfc : HasCompactSupport f) {R : ℝ}
    (hfR : ∀ y, f y ≠ 0 → euclideanNorm y ≤ R) {x : Vec d} (hx : R < euclideanNorm x)
    (k : Fin d) :
    coordinateDerivative k (constantCoefficientPotential a f) x =
      kernelPotential (fun i => coordinateDerivative k (greenGradientKernel a i)) f x := by
  have hd1 : (1 : ℝ) - d ≤ 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  unfold coordinateDerivative
  rw [(eventuallyEq_constantCoefficientPotential hd hsym ha hf hfc hfR hx).fderiv_eq]
  exact coordinateDerivative_kernelPotential (isHomogeneousKernel_greenGradientKernel hd hsym ha)
    hd1 hf hfc hfR hx k

/-- `∂ⱼ∂ₖu(x) = ∑ᵢ ∫ fᵢ(y) ∂ⱼ∂ₖ∂ᵢΓ_ā(x - y) dy` for `|x| > R`. -/
theorem coordinateDerivative_coordinateDerivative_constantCoefficientPotential_eq
    {f : Vec d → Vec d} (hf : Continuous f) (hfc : HasCompactSupport f) {R : ℝ}
    (hfR : ∀ y, f y ≠ 0 → euclideanNorm y ≤ R) {x : Vec d} (hx : R < euclideanNorm x)
    (j k : Fin d) :
    coordinateDerivative j (coordinateDerivative k (constantCoefficientPotential a f)) x =
      kernelPotential
        (fun i => coordinateDerivative j (coordinateDerivative k (greenGradientKernel a i))) f x :=
      by
  have hd1 : (1 : ℝ) - d - 1 ≤ 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hev : coordinateDerivative k (constantCoefficientPotential a f) =ᶠ[𝓝 x]
      kernelPotential (fun i => coordinateDerivative k (greenGradientKernel a i)) f := by
    filter_upwards [(isOpen_lt continuous_const continuous_euclideanNorm_on_vec).mem_nhds hx]
      with x' hx' using coordinateDerivative_constantCoefficientPotential_eq hd hsym ha hf hfc hfR
        hx' k
  unfold coordinateDerivative at hev ⊢
  rw [hev.fderiv_eq]
  exact coordinateDerivative_kernelPotential
    (fun i => (isHomogeneousKernel_greenGradientKernel hd hsym ha i).coordinateDerivative k)
    hd1 hf hfc hfR hx j

end GreenKernel

section Cutoff

/-- A fixed smooth cutoff, equal to `1` on `‖x‖ ≤ 1` and to `0` on `‖x‖ ≥ 2` (sup norm). -/
def unitCutoffBump (d : ℕ) : ContDiffBump (0 : Vec d) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The cutoff `χ_ρ(x) = χ(x / ρ)` at scale `ρ`. -/
def scaledCutoff (ρ : ℝ) (x : Vec d) : ℝ := unitCutoffBump d (ρ⁻¹ • x)

theorem contDiff_scaledCutoff (ρ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (scaledCutoff (d := d) ρ) :=
  (unitCutoffBump d).contDiff.comp (contDiff_const_smul ρ⁻¹)

theorem scaledCutoff_nonneg (ρ : ℝ) (x : Vec d) : 0 ≤ scaledCutoff ρ x :=
  (unitCutoffBump d).nonneg

theorem scaledCutoff_le_one (ρ : ℝ) (x : Vec d) : scaledCutoff ρ x ≤ 1 :=
  (unitCutoffBump d).le_one

theorem scaledCutoff_eq_one {ρ : ℝ} (hρ : 0 < ρ) {x : Vec d} (hx : ‖x‖ ≤ ρ) :
    scaledCutoff ρ x = 1 := by
  refine (unitCutoffBump d).one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hρ)]
  change ρ⁻¹ * ‖x‖ ≤ 1
  rw [inv_mul_le_iff₀ hρ, mul_one]
  exact hx

theorem scaledCutoff_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {x : Vec d} (hx : 2 * ρ ≤ ‖x‖) :
    scaledCutoff ρ x = 0 := by
  refine (unitCutoffBump d).zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ)]
  change 2 ≤ ρ⁻¹ * ‖x‖
  rw [le_inv_mul_iff₀ hρ]
  linarith

theorem hasCompactSupport_scaledCutoff {ρ : ℝ} (hρ : 0 < ρ) :
    HasCompactSupport (scaledCutoff (d := d) ρ) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) (2 * ρ)) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact scaledCutoff_eq_zero hρ hx.le

theorem coordinateDerivative_comp_smul_eq {φ : Vec d → ℝ} (hφ : Differentiable ℝ φ) (c : ℝ)
    (k : Fin d) :
    coordinateDerivative k (fun x => φ (c • x)) =
      fun x => c * coordinateDerivative k φ (c • x) := by
  funext x
  have h := ((hφ (c • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)).fderiv
  unfold coordinateDerivative
  rw [show (fun x => φ (c • x)) = φ ∘ fun x => c • x from rfl, h]
  simp

theorem coordinateDerivative_scaledCutoff (ρ : ℝ) (k : Fin d) :
    coordinateDerivative k (scaledCutoff (d := d) ρ) =
      fun x => ρ⁻¹ * coordinateDerivative k (unitCutoffBump d) (ρ⁻¹ • x) :=
  coordinateDerivative_comp_smul_eq
    (((unitCutoffBump d).contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)) ρ⁻¹ k

/-- `|∂ₖχ_ρ| ≤ M ρ⁻¹` and `|∂ⱼ∂ₖχ_ρ| ≤ M ρ⁻²`. -/
theorem exists_scaledCutoff_deriv_bounds :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ρ : ℝ, 0 < ρ → ∀ x : Vec d,
      (∀ k, |coordinateDerivative k (scaledCutoff ρ) x| ≤ M * ρ⁻¹) ∧
      ∀ j k, |coordinateDerivative j (coordinateDerivative k (scaledCutoff ρ)) x| ≤
        M * ρ⁻¹ ^ 2 := by
  set χ := unitCutoffBump d
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := χ.contDiff
  have hχc : HasCompactSupport χ := χ.hasCompactSupport
  have h1 : ∀ k : Fin d, ∃ C, ∀ x, ‖coordinateDerivative k χ x‖ ≤ C := fun k =>
    (contDiff_coordinateDerivative hχ k).continuous.bounded_above_of_compact_support
      (hχc.fderiv_apply ℝ (unitVector k))
  have h2 : ∀ j k : Fin d, ∃ C, ∀ x, ‖coordinateDerivative j (coordinateDerivative k χ) x‖ ≤ C :=
    fun j k => (contDiff_coordinateDerivative (contDiff_coordinateDerivative hχ k) j).continuous
      |>.bounded_above_of_compact_support ((hχc.fderiv_apply ℝ (unitVector k)).fderiv_apply ℝ
        (unitVector j))
  choose C1 hC1 using h1
  choose C2 hC2 using h2
  refine ⟨∑ k, |C1 k| + ∑ j, ∑ k, |C2 j k|, by positivity, fun ρ hρ x => ⟨fun k => ?_,
    fun j k => ?_⟩⟩
  · rw [coordinateDerivative_scaledCutoff, abs_mul, abs_of_pos (inv_pos.2 hρ), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (inv_pos.2 hρ).le
    refine ((Real.norm_eq_abs _) ▸ hC1 k _).trans ((le_abs_self _).trans ?_)
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact Finset.single_le_sum (f := fun k => |C1 k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k)
  · have hd1 : Differentiable ℝ (coordinateDerivative k χ) :=
      (contDiff_coordinateDerivative hχ k).differentiable (by simp)
    rw [coordinateDerivative_scaledCutoff]
    have e : coordinateDerivative j (fun x => ρ⁻¹ * coordinateDerivative k χ (ρ⁻¹ • x)) x =
        ρ⁻¹ * (ρ⁻¹ * coordinateDerivative j (coordinateDerivative k χ) (ρ⁻¹ • x)) := by
      have := coordinateDerivative_sum_const_mul Finset.univ (fun _ : Unit => ρ⁻¹)
        (G := fun _ x => coordinateDerivative k χ (ρ⁻¹ • x))
        (fun _ => hd1.comp (differentiable_id.const_smul ρ⁻¹)) j x
      simp only [Finset.univ_unique, Finset.sum_singleton] at this
      rw [this, coordinateDerivative_comp_smul_eq hd1]
    rw [e, ← mul_assoc, ← sq, abs_mul, abs_of_pos (by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine ((Real.norm_eq_abs _) ▸ hC2 j k _).trans ((le_abs_self _).trans ?_)
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact (Finset.single_le_sum (f := fun k => |C2 j k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ k)).trans (Finset.single_le_sum (f := fun j => ∑ k, |C2 j k|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j))

/-- The derivatives of `χ_ρ` vanish on `‖x‖ < ρ`. -/
theorem coordinateDerivative_scaledCutoff_eq_zero {ρ : ℝ} (hρ : 0 < ρ) {x : Vec d}
    (hx : ‖x‖ < ρ) (k : Fin d) : coordinateDerivative k (scaledCutoff ρ) x = 0 := by
  have h : scaledCutoff ρ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    exact scaledCutoff_eq_one hρ (le_of_lt hy)
  unfold coordinateDerivative
  rw [h.fderiv_eq]
  simp

theorem coordinateDerivative_scaledCutoff_eq_zero' {ρ : ℝ} (hρ : 0 < ρ) {x : Vec d}
    (hx : 2 * ρ < ‖x‖) (k : Fin d) : coordinateDerivative k (scaledCutoff ρ) x = 0 := by
  have h : scaledCutoff ρ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact scaledCutoff_eq_zero hρ (le_of_lt hy)
  unfold coordinateDerivative
  rw [h.fderiv_eq]
  simp

end Cutoff

end QSH.WhiteNoise
