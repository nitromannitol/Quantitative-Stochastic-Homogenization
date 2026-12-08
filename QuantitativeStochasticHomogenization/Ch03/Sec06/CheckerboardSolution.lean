import QuantitativeStochasticHomogenization.Ch03.Sec03.SkewHessian
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakLocalization

/-!
# The checkerboard solution of Lemma 3.40

Armstrong–Kuusi–Mourrat, Section 3.6, proof of Lemma 3.40. In `d = 2`, with `ã = a₁` in the first
and third quadrants and `a₂` in the others (3.152), the function `u` built in the proof: in the
first quadrant `Q = {x₁, x₂ > 0}` (the print's "`x, y > 0`"), `u(x) = v(a₁^{-1/2} x)` with
`v = r^α sin(αθ)` harmonic in the sector `S = a₁^{-1/2} Q` of opening `θ* = arccos(-3/5)`, zero on
the image of `{x₂ = 0}` and with zero normal derivative on the image of `{x₁ = 0}` ((3.155), whose
"`n·∇u`" is `n·∇v`); then `u` is reflected evenly across `{x₁ = 0}` and oddly across `{x₂ = 0}`.

Here `a₁^{-1/2}` followed by the rotation of the sector onto `{0 < θ < θ*}` is, up to a positive
factor, the real-linear map `w(y) = (5y₁ - 3y₂) + 4i y₂`, and `v = Im w^α` (principal power). The
two reflections are `x ↦ (|x₁|, |x₂|)` with the sign of `x₂`.

The book checks the equation in each quadrant and leaves the weak equation across the axes to
"symmetry". Here it is proved through the stream function `ψ` (`-2 Re w^α`, a harmonic conjugate,
reflected oddly across `{x₁ = 0}`): `ψ` is continuous on `ℝ²` because of the Neumann condition, and
`ã∇u = (∂₂ψ, -∂₁ψ)` off the axes (Cauchy–Riemann, with `a₁ ↔ a₂` under the reflections). Then
`∫ ã∇u·∇φ = ∫ ψ (∂₁∂₂φ - ∂₂∂₁φ) = 0`, by integration by parts on almost every coordinate line
(Fubini), which uses only that `u`, `ψ` are continuous and differentiable off the axes with
`|∇u|, |∇ψ| ≲ |x|^{α-1}` (locally integrable, and square integrable since `α > 0`).

## Route (book step | here)
* reduction to (3.154) by symmetry | `fold`, the sign of `x₂` in `checkerboardSolution`;
* change of variables `x ↦ a₁^{1/2} x`, sector `S`, (3.155) | `checkerboardSectorMap`;
* `θ* = arccos(-3/5)` | `arg_m3p4`; rotation and `v = r^α sin(αθ)`, `α = π/2θ*` | `sectorPow`,
  `arccos_mul_exponent` (harmonicity of `v`: holomorphy of `w^α`);
* Dirichlet condition on `{x₂ = 0}` | `sectorPow_im_of_x1`; Neumann condition on `{x₁ = 0}` |
  `sectorPow_re_of_x0` (the conjugate `Re w^α` vanishes there);
* the reflections give a solution in `ℝ²` (no proof printed) | `checkerboard_flux`,
  `hasWeakDivergence_checkerboardSolution`. DIFFERENCE OF FORM, pending lc-coord's ruling: the
  equation in `Q`, the boundary conditions and the reflection are checked together through the
  stream function, not as separate statements (3.154) ⇔ (3.155) and a reflection principle.

## Main results
* `checkerboardSolution`, `checkerboardExponent` (`α = π / (2 arccos(-3/5))`), `checkerboardMatrix`;
* `hasWeakGradient_checkerboardSolution`, `memLp_gradient_checkerboardSolution`,
  `hasWeakDivergence_checkerboardSolution`: `u ∈ H¹_loc` and `-∇·(ã∇u) = 0` weakly;
* `checkerboardSolution_smul`: `u(λx) = λ^α u(x)`; `checkerboardSolution_not_ae_zero`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

/-- One line of the slicing: `∫ (f ∂ᵢφ + ∂ᵢf φ) = 0` along a coordinate line which meets the
axes only at `t = 0`. -/
private theorem integral_line_off_axes {f φ : Vec 2 → ℝ} (hf : Continuous f)
    (hfd : ∀ x : Vec 2, x 0 ≠ 0 → x 1 ≠ 0 → DifferentiableAt ℝ f x)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) (i : Fin 2) {γ : ℝ → Vec 2}
    (hγ : ∀ t, HasDerivAt γ (unitVector i) t) (hγn : ∀ t, |t| ≤ ‖γ t‖)
    (hγ0 : ∀ t, t ≠ 0 → γ t 0 ≠ 0 ∧ γ t 1 ≠ 0)
    (hint : Integrable fun t => gradient f (γ t) i * φ (γ t)) :
    ∫ t, (gradient f (γ t) i * φ (γ t) + f (γ t) * coordinateDerivative i φ (γ t)) = 0 := by
  obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall 0
  set R' := |R| + 1
  have hout : ∀ t, R' ≤ |t| → φ (γ t) = 0 ∧ coordinateDerivative i φ (γ t) = 0 := by
    intro t ht
    have hns : γ t ∉ tsupport φ := by
      intro hm
      have := mem_closedBall_zero_iff.1 (hR hm)
      have := hγn t
      have := le_abs_self R
      linarith
    exact ⟨image_eq_zero_of_notMem_tsupport hns, by
      simp [coordinateDerivative, fderiv_of_notMem_tsupport (𝕜 := ℝ) hns]⟩
  have hφd : ∀ x, HasFDerivAt φ (fderiv ℝ φ x) x := fun x =>
    (hφ.differentiable (by simp) x).hasFDerivAt
  have hderiv : ∀ t ∈ Ioo (-R') R' \ ({0} : Set ℝ), HasDerivAt (fun t => f (γ t) * φ (γ t))
      (gradient f (γ t) i * φ (γ t) + f (γ t) * coordinateDerivative i φ (γ t)) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.2
    obtain ⟨h0, h1⟩ := hγ0 t ht0
    have hF := (hfd (γ t) h0 h1).hasFDerivAt.comp_hasDerivAt t (hγ t)
    have hP := (hφd (γ t)).comp_hasDerivAt t (hγ t)
    exact hF.mul hP
  have hcont : Continuous fun t => f (γ t) * φ (γ t) := by
    have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
    exact (hf.comp hγc).mul (hφ.continuous.comp hγc)
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hdc : Continuous fun t => f (γ t) * coordinateDerivative i φ (γ t) :=
    (hf.comp hγc).mul (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).comp hγc)
  have hR'0 : 0 ≤ R' := by positivity
  have hle : -R' ≤ R' := by linarith
  have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le _ _ hle (countable_singleton 0)
    hcont.continuousOn hderiv
    ((hint.intervalIntegrable).add (hdc.intervalIntegrable _ _))
  have hend : f (γ R') * φ (γ R') - f (γ (-R')) * φ (γ (-R')) = 0 := by
    rw [(hout R' (by rw [abs_of_nonneg hR'0])).1,
      (hout (-R') (by rw [abs_neg, abs_of_nonneg hR'0])).1]
    simp
  rw [hend, intervalIntegral.integral_of_le hle,
    setIntegral_eq_integral_of_forall_compl_eq_zero] at hFTC
  · exact hFTC
  · intro t ht
    have : R' ≤ |t| := by
      by_contra hlt
      replace hlt := lt_of_not_ge hlt
      exact ht ⟨by linarith [neg_abs_le t], (le_abs_self t).trans hlt.le⟩
    rw [(hout t this).1, (hout t this).2]
    simp


private theorem hasDerivAt_line0 (b t : ℝ) :
    HasDerivAt (fun t : ℝ => (MeasurableEquiv.finTwoArrow.symm (t, b) : Vec 2))
      (unitVector 0) t := by
  rw [hasDerivAt_pi]
  intro k
  fin_cases k
  · simpa [unitVector] using hasDerivAt_id' t
  · simpa [unitVector] using hasDerivAt_const t b

private theorem hasDerivAt_line1 (a t : ℝ) :
    HasDerivAt (fun t : ℝ => (MeasurableEquiv.finTwoArrow.symm (a, t) : Vec 2))
      (unitVector 1) t := by
  rw [hasDerivAt_pi]
  intro k
  fin_cases k
  · simpa [unitVector] using hasDerivAt_const t a
  · simpa [unitVector] using hasDerivAt_id' t

/-- **Integration by parts off the axes**: `∫ f ∂ᵢφ = -∫ ∂ᵢf φ` for `f` continuous on `ℝ²`,
differentiable off the coordinate axes, with a locally integrable gradient. -/
theorem integral_mul_coordinateDerivative_off_axes {f φ : Vec 2 → ℝ} (hf : Continuous f)
    (hfd : ∀ x : Vec 2, x 0 ≠ 0 → x 1 ≠ 0 → DifferentiableAt ℝ f x)
    (hg : ∀ i, LocallyIntegrable (fun x => gradient f x i))
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) (i : Fin 2) :
    ∫ x, f x * coordinateDerivative i φ x = -∫ x, gradient f x i * φ x := by
  have h2 : Integrable fun x => gradient f x i * φ x :=
    (hg i).integrable_smul_right_of_hasCompactSupport hφ.continuous hφc
  have hcd : Continuous (coordinateDerivative i φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs : HasCompactSupport (coordinateDerivative i φ) :=
    (hφc.fderiv ℝ).comp_left (g := fun L : Vec 2 →L[ℝ] ℝ => L (unitVector i)) (by simp)
  have h1 : Integrable fun x => f x * coordinateDerivative i φ x :=
    (hf.mul hcd).integrable_of_hasCompactSupport hcs.mul_left
  set H : Vec 2 → ℝ := fun x => gradient f x i * φ x + f x * coordinateDerivative i φ x
  have hmp := (volume_preserving_finTwoArrow ℝ).symm MeasurableEquiv.finTwoArrow
  have hH : ∫ x, H x = 0 := by
    rw [← hmp.integral_comp' H]
    have h2' : Integrable (fun p : ℝ × ℝ => gradient f (MeasurableEquiv.finTwoArrow.symm p) i *
        φ (MeasurableEquiv.finTwoArrow.symm p)) (volume.prod volume) :=
      (hmp.integrable_comp_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding).2 h2
    have hHi : Integrable (fun p : ℝ × ℝ => H (MeasurableEquiv.finTwoArrow.symm p))
        (volume.prod volume) :=
      (hmp.integrable_comp_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding).2
        (h2.add h1)
    have hne : ∀ᵐ c : ℝ, c ≠ 0 := by
      rw [ae_iff]; simp
    fin_cases i
    · rw [Measure.volume_eq_prod, integral_prod_symm _ hHi]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h2'.prod_left_ae, hne] with b hb hb0
      refine integral_line_off_axes hf hfd hφ hφc 0 (hasDerivAt_line0 b) (fun t => ?_)
        (fun t ht => ?_) hb
      · simpa using norm_le_pi_norm (MeasurableEquiv.finTwoArrow.symm (t, b) : Vec 2) 0
      · simp [ht, hb0]
    · rw [Measure.volume_eq_prod, integral_prod _ hHi]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h2'.prod_right_ae, hne] with a ha ha0
      refine integral_line_off_axes hf hfd hφ hφc 1 (hasDerivAt_line1 a) (fun t => ?_)
        (fun t ht => ?_) ha
      · simpa using norm_le_pi_norm (MeasurableEquiv.finTwoArrow.symm (a, t) : Vec 2) 1
      · simp [ht, ha0]
  rw [integral_add h2 h1] at hH
  linarith


/-- `∫ (∂₂ψ ∂₁φ - ∂₁ψ ∂₂φ) = 0`: the rotated gradient of `ψ` is weakly divergence-free. -/
theorem integral_rotGradient_off_axes {ψ φ : Vec 2 → ℝ} (hψ : Continuous ψ)
    (hψd : ∀ x : Vec 2, x 0 ≠ 0 → x 1 ≠ 0 → DifferentiableAt ℝ ψ x)
    (hg : ∀ i, LocallyIntegrable (fun x => gradient ψ x i))
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∫ x, (gradient ψ x 1 * coordinateDerivative 0 φ x -
      gradient ψ x 0 * coordinateDerivative 1 φ x) = 0 := by
  have hT : IsSpatialTest univ φ := ⟨hφ, hφc, subset_univ _⟩
  have h0 := isSpatialTest_coordinateDerivative hT 0
  have h1 := isSpatialTest_coordinateDerivative hT 1
  have e1 := integral_mul_coordinateDerivative_off_axes hψ hψd hg h0.1 h0.2.1 1
  have e0 := integral_mul_coordinateDerivative_off_axes hψ hψd hg h1.1 h1.2.1 0
  have hcomm : ∀ x, coordinateDerivative 1 (coordinateDerivative 0 φ) x =
      coordinateDerivative 0 (coordinateDerivative 1 φ) x :=
    coordinateDerivative_comm_of_contDiff_two (hφ.of_le (by simp)) 1 0
  simp_rw [hcomm] at e1
  have i1 : Integrable fun x => gradient ψ x 1 * coordinateDerivative 0 φ x :=
    (hg 1).integrable_smul_right_of_hasCompactSupport h0.1.continuous h0.2.1
  have i0 : Integrable fun x => gradient ψ x 0 * coordinateDerivative 1 φ x :=
    (hg 0).integrable_smul_right_of_hasCompactSupport h1.1.continuous h1.2.1
  rw [integral_sub i1 i0]
  linarith

/-- A continuous `f`, differentiable off the axes with a locally integrable gradient, has the
weak gradient `∇f` in every `U`. -/
theorem hasWeakGradient_off_axes (U : Set (Vec 2)) {f : Vec 2 → ℝ} (hf : Continuous f)
    (hfd : ∀ x : Vec 2, x 0 ≠ 0 → x 1 ≠ 0 → DifferentiableAt ℝ f x)
    (hg : ∀ i, LocallyIntegrable (fun x => gradient f x i)) :
    HasWeakGradient U f (gradient f) := by
  intro i
  refine ⟨hf.locallyIntegrable.locallyIntegrableOn U, (hg i).locallyIntegrableOn U,
    fun φ hφ => ?_⟩
  have h1 : ∀ x ∉ U, f x * coordinateDerivative i φ x = 0 := fun x hx => by
    have : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
    simp [coordinateDerivative, fderiv_of_notMem_tsupport (𝕜 := ℝ) this]
  have h2 : ∀ x ∉ U, gradient f x i * φ x = 0 := fun x hx => by
    have : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
    simp [image_eq_zero_of_notMem_tsupport this]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1,
    setIntegral_eq_integral_of_forall_compl_eq_zero h2]
  exact integral_mul_coordinateDerivative_off_axes hf hfd hg hφ.1 hφ.2.1 i

/-- The coordinate axes are a null set. -/
theorem ae_off_axes : ∀ᵐ x : Vec 2, x 0 ≠ 0 ∧ x 1 ≠ 0 := by
  have h : ∀ i : Fin 2, ∀ᵐ x : Vec 2, x i ≠ 0 := by
    intro i
    rw [ae_iff]
    simp only [ne_eq, not_not]
    have hne : LinearMap.ker (LinearMap.proj i : Vec 2 →ₗ[ℝ] ℝ) ≠ ⊤ := by
      intro htop
      have : (Pi.single i 1 : Vec 2) ∈ LinearMap.ker (LinearMap.proj i : Vec 2 →ₗ[ℝ] ℝ) :=
        htop ▸ Submodule.mem_top
      simp at this
    have := Measure.addHaar_submodule volume _ hne
    convert this using 2
    ext x
    simp
  exact (h 0).and (h 1)

/-! ## The explicit solution -/

/-- The matrix `a₁` of Section 3.6: eigenvalue `4` on `(1, 1)/√2`, `1` on `(-1, 1)/√2`. -/
def checkerboardA1 : Mat 2 := !![5 / 2, 3 / 2; 3 / 2, 5 / 2]

/-- The matrix `a₂` of Section 3.6: eigenvalue `1` on `(1, 1)/√2`, `4` on `(-1, 1)/√2`. -/
def checkerboardA2 : Mat 2 := !![5 / 2, -(3 / 2); -(3 / 2), 5 / 2]

/-- The matrix of `ã` of (3.152): `a₁` where `x₁ x₂ > 0`, `a₂` where `x₁ x₂ < 0` (and `a₁` on
the axes, a null set the book leaves unassigned). -/
def checkerboardMatrix (x : Vec 2) : Mat 2 :=
  if x 0 * x 1 < 0 then checkerboardA2 else checkerboardA1

/-- The exponent `α = π / (2 arccos(-3/5))` of Lemma 3.40. -/
def checkerboardExponent : ℝ := Real.pi / (2 * Real.arccos (-(3 / 5)))

private theorem arccos_pos' : 0 < Real.arccos (-(3 / 5)) := Real.arccos_pos.2 (by norm_num)

theorem checkerboardExponent_pos : 0 < checkerboardExponent :=
  div_pos Real.pi_pos (by have := arccos_pos'; positivity)

theorem checkerboardExponent_lt_one : checkerboardExponent < 1 := by
  have h := Real.pi_div_two_lt_arccos.2 (show (-(3 / 5) : ℝ) < 0 by norm_num)
  rw [checkerboardExponent, div_lt_one (by have := arccos_pos'; positivity)]
  linarith

private theorem arccos_mul_exponent :
    Real.arccos (-(3 / 5)) * checkerboardExponent = Real.pi / 2 := by
  have h := arccos_pos'.ne'
  rw [checkerboardExponent]
  field_simp

/-- The real-linear map `w(y) = (5y₁ - 3y₂) + 4i y₂`: up to a positive factor and a rotation,
the change of variables `a₁^{-1/2}` of the proof. It maps the first axis to the positive reals
and the second axis to the ray of `-3 + 4i`, at angle `θ* = arccos(-3/5)`. -/
def checkerboardSectorMap : Vec 2 →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj 0).smulRight (5 : ℂ) +
    (ContinuousLinearMap.proj 1).smulRight (⟨-3, 4⟩ : ℂ)

@[simp] theorem checkerboardSectorMap_re (y : Vec 2) :
    (checkerboardSectorMap y).re = 5 * y 0 - 3 * y 1 := by
  simp [checkerboardSectorMap]
  ring

@[simp] theorem checkerboardSectorMap_im (y : Vec 2) :
    (checkerboardSectorMap y).im = 4 * y 1 := by
  simp [checkerboardSectorMap]
  ring

/-- The folding `x ↦ (|x₁|, |x₂|)` onto the closed first quadrant (the two reflections). -/
private def fold (x : Vec 2) : Vec 2 := fun i => |x i|

/-- `w^α` on the folded point: `r^α e^{iαθ}` in the polar coordinates of the sector. -/
private def sectorPow (x : Vec 2) : ℂ :=
  checkerboardSectorMap (fold x) ^ (checkerboardExponent : ℂ)

/-- **The checkerboard solution** of Lemma 3.40: `v = r^α sin(αθ)` in the sector, pulled back to
the first quadrant by the change of variables, extended evenly across `{x₁ = 0}` and oddly
across `{x₂ = 0}`. -/
def checkerboardSolution (x : Vec 2) : ℝ :=
  if 0 ≤ x 1 then (sectorPow x).im else -(sectorPow x).im

/-- The stream function of the flux `ã∇u`: `ã∇u = (∂₂ψ, -∂₁ψ)` off the axes. In the sector it is
`-2 r^α cos(αθ)` (a harmonic conjugate), extended oddly across `{x₁ = 0}`. -/
def checkerboardStream (x : Vec 2) : ℝ :=
  if 0 ≤ x 0 then -2 * (sectorPow x).re else 2 * (sectorPow x).re

private theorem norm_m3p4 : ‖(⟨-3, 4⟩ : ℂ)‖ = 5 := by
  rw [Complex.norm_def, Complex.normSq_mk,
    show (-3 : ℝ) * -3 + 4 * 4 = 5 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

private theorem arg_m3p4 : Complex.arg (⟨-3, 4⟩ : ℂ) = Real.arccos (-(3 / 5)) := by
  rw [Complex.arg_of_im_pos (by norm_num), norm_m3p4]
  congr 1
  norm_num

private theorem sectorPow_im_of_x1 {x : Vec 2} (h : x 1 = 0) : (sectorPow x).im = 0 := by
  have hw : checkerboardSectorMap (fold x) = ((5 * |x 0| : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [fold, h]
  rw [sectorPow, hw, Complex.cpow_ofReal_im, Complex.arg_ofReal_of_nonneg (by positivity)]
  simp

private theorem sectorPow_re_of_x0 {x : Vec 2} (h : x 0 = 0) : (sectorPow x).re = 0 := by
  have hw : checkerboardSectorMap (fold x) = ((|x 1| : ℝ) : ℂ) * (⟨-3, 4⟩ : ℂ) := by
    apply Complex.ext <;> simp [fold, h] <;> ring
  rw [sectorPow, hw, Complex.cpow_ofReal_re]
  rcases eq_or_lt_of_le (abs_nonneg (x 1)) with h1 | h1
  · rw [← h1]
    simp [Real.zero_rpow checkerboardExponent_pos.ne']
  · rw [Complex.arg_real_mul _ h1, arg_m3p4, arccos_mul_exponent, Real.cos_pi_div_two]
    simp

private theorem continuous_fold : Continuous fold :=
  continuous_pi fun i => continuous_abs.comp (continuous_apply i)

private theorem continuous_sectorPow : Continuous sectorPow := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hc : Continuous fun y => checkerboardSectorMap (fold y) :=
    checkerboardSectorMap.continuous.comp continuous_fold
  refine ContinuousAt.comp (g := fun z : ℂ => z ^ (checkerboardExponent : ℂ)) ?_ hc.continuousAt
  refine Complex.continuousAt_cpow_const_of_re_pos ?_ (by simpa using checkerboardExponent_pos)
  by_cases h : x 1 = 0
  · left
    simp [fold, h]
  · right
    simp [fold, h]

theorem continuous_checkerboardSolution : Continuous checkerboardSolution := by
  have hc := Complex.continuous_im.comp continuous_sectorPow
  refine Continuous.if_le hc hc.neg continuous_const (continuous_apply 1) fun x hx => ?_
  have := sectorPow_im_of_x1 hx.symm
  simp [this]

theorem continuous_checkerboardStream : Continuous checkerboardStream := by
  have hc := Complex.continuous_re.comp continuous_sectorPow
  refine Continuous.if_le (continuous_const.mul hc) (continuous_const.mul hc) continuous_const
    (continuous_apply 0) fun x hx => ?_
  have := sectorPow_re_of_x0 hx.symm
  simp [this]

/-! ## Derivatives off the axes -/

/-- The sign `±1` (with `+1` at `0`). -/
private def sgn (t : ℝ) : ℝ := if t < 0 then -1 else 1

/-- The diagonal sign matrix of a point, `y ↦ (sgn x₁ y₁, sgn x₂ y₂)`. -/
private def signDiag (x : Vec 2) : Vec 2 →L[ℝ] Vec 2 :=
  ContinuousLinearMap.pi fun j => sgn (x j) • ContinuousLinearMap.proj j

private theorem signDiag_apply (x y : Vec 2) (j : Fin 2) : signDiag x y j = sgn (x j) * y j := by
  simp [signDiag]

/-- `α w^{α-1}` at the folded point. -/
private def kappa (x : Vec 2) : ℂ :=
  (checkerboardExponent : ℂ) * checkerboardSectorMap (fold x) ^ ((checkerboardExponent : ℂ) - 1)

private theorem eventually_sign {x : Vec 2} (hx : ∀ i, x i ≠ 0) (i : Fin 2) :
    ∀ᶠ y in nhds x, |y i| = sgn (x i) * y i ∧ (0 ≤ y i ↔ 0 ≤ x i) := by
  rcases lt_or_gt_of_ne (hx i) with h | h
  · filter_upwards [(continuous_apply i).continuousAt.eventually (gt_mem_nhds h)] with y hy
    simp [sgn, h, abs_of_neg hy, hy.not_ge, h.not_ge]
  · filter_upwards [(continuous_apply i).continuousAt.eventually (lt_mem_nhds h)] with y hy
    simp [sgn, h.not_gt, abs_of_pos hy, hy.le, h.le]

private theorem hasFDerivAt_sectorPow {x : Vec 2} (hx : ∀ i, x i ≠ 0) :
    HasFDerivAt sectorPow (kappa x • checkerboardSectorMap.comp (signDiag x)) x := by
  have hev : ∀ᶠ y in nhds x, fold y = signDiag x y := by
    filter_upwards [eventually_sign hx 0, eventually_sign hx 1] with y h0 h1
    funext j
    fin_cases j
    · simp [fold, signDiag_apply, h0.1]
    · simp [fold, signDiag_apply, h1.1]
  have hfx : fold x = signDiag x x := hev.self_of_nhds
  have hslit : checkerboardSectorMap (signDiag x x) ∈ Complex.slitPlane := by
    rw [← hfx, Complex.mem_slitPlane_iff]
    right
    simp [fold, hx 1]
  have hK := (checkerboardSectorMap.comp (signDiag x)).hasFDerivAt (x := x)
  have := (Complex.hasStrictDerivAt_cpow_const (c := (checkerboardExponent : ℂ))
    hslit).hasDerivAt.comp_hasFDerivAt x hK
  rw [kappa, hfx]
  refine this.congr_of_eventuallyEq ?_
  filter_upwards [hev] with y hy
  simp [sectorPow, hy]

private theorem differentiableAt_checkerboardSolution {x : Vec 2} (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) :
    HasFDerivAt checkerboardSolution
      (sgn (x 1) • Complex.imCLM.comp (kappa x • checkerboardSectorMap.comp (signDiag x))) x := by
  have hx : ∀ i, x i ≠ 0 := by intro i; fin_cases i <;> assumption
  refine ((Complex.imCLM.hasFDerivAt.comp x (hasFDerivAt_sectorPow hx)).const_mul
    (sgn (x 1))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_sign hx 1] with y hy
  rcases lt_or_gt_of_ne h1 with h | h
  · simp [checkerboardSolution, sgn, h, h.not_ge, hy.2]
  · simp [checkerboardSolution, sgn, h.not_gt, h.le, hy.2]


private theorem hasFDerivAt_checkerboardStream {x : Vec 2} (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) :
    HasFDerivAt checkerboardStream ((-2 * sgn (x 0)) •
      Complex.reCLM.comp (kappa x • checkerboardSectorMap.comp (signDiag x))) x := by
  have hx : ∀ i, x i ≠ 0 := by intro i; fin_cases i <;> assumption
  refine ((Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_sectorPow hx)).const_mul
    (-2 * sgn (x 0))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_sign hx 0] with y hy
  rcases lt_or_gt_of_ne h0 with h | h
  · simp [checkerboardStream, sgn, h, h.not_ge, hy.2]
  · simp [checkerboardStream, sgn, h.not_gt, h.le, hy.2]

private theorem gradient_checkerboardSolution {x : Vec 2} (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0)
    (i : Fin 2) : gradient checkerboardSolution x i =
      sgn (x 1) * (kappa x * checkerboardSectorMap (signDiag x (unitVector i))).im := by
  change fderiv ℝ checkerboardSolution x (unitVector i) = _
  rw [(differentiableAt_checkerboardSolution h0 h1).fderiv]
  simp

private theorem gradient_checkerboardStream {x : Vec 2} (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0)
    (i : Fin 2) : gradient checkerboardStream x i =
      -2 * sgn (x 0) * (kappa x * checkerboardSectorMap (signDiag x (unitVector i))).re := by
  change fderiv ℝ checkerboardStream x (unitVector i) = _
  rw [(hasFDerivAt_checkerboardStream h0 h1).fderiv]
  simp

/-- **The flux identity** `ã∇u = (∂₂ψ, -∂₁ψ)` off the axes: in each quadrant this is the
Cauchy–Riemann equation for `w^α` after the change of variables, and the reflections conjugate
`a₁` to `a₂`. -/
theorem checkerboard_flux {x : Vec 2} (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) :
    (checkerboardMatrix x).mulVec (gradient checkerboardSolution x) =
      ![gradient checkerboardStream x 1, -gradient checkerboardStream x 0] := by
  have hu := gradient_checkerboardSolution h0 h1
  have hψ := gradient_checkerboardStream h0 h1
  funext k
  fin_cases k <;>
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu, hψ]
    rcases lt_or_gt_of_ne h0 with a | a <;> rcases lt_or_gt_of_ne h1 with b | b
    · simp [checkerboardMatrix, checkerboardA1, (mul_pos_of_neg_of_neg a b).not_gt, sgn, a, b,
        signDiag_apply, unitVector, Complex.mul_re, Complex.mul_im]
      all_goals ring
    · simp [checkerboardMatrix, checkerboardA2, mul_neg_of_neg_of_pos a b, sgn, a, b.not_gt,
        signDiag_apply, unitVector, Complex.mul_re, Complex.mul_im]
      all_goals ring
    · simp [checkerboardMatrix, checkerboardA2, mul_neg_of_pos_of_neg a b, sgn, a.not_gt, b,
        signDiag_apply, unitVector, Complex.mul_re, Complex.mul_im]
      all_goals ring
    · simp [checkerboardMatrix, checkerboardA1, (mul_pos a b).not_gt, sgn, a.not_gt, b.not_gt,
        signDiag_apply, unitVector, Complex.mul_re, Complex.mul_im]
      all_goals ring

/-! ## The bound `|∇u|, |∇ψ| ≤ C|x|^{α-1}` -/

private theorem norm_le_norm_sectorMap (x : Vec 2) : ‖x‖ ≤ ‖checkerboardSectorMap (fold x)‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  have hsq : ‖checkerboardSectorMap (fold x)‖ ^ 2 =
      (5 * |x 0| - 3 * |x 1|) ^ 2 + (4 * |x 1|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [fold]
    ring
  rw [Real.norm_eq_abs]
  have : |x i| ^ 2 ≤ ‖checkerboardSectorMap (fold x)‖ ^ 2 := by
    rw [hsq]
    fin_cases i <;> simp <;>
      nlinarith [sq_nonneg (|x 0| - |x 1|), sq_nonneg |x 0|, sq_nonneg |x 1|, sq_abs (x 0),
        sq_abs (x 1)]
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).1 this

private theorem norm_kappa_le {x : Vec 2} (hx : x ≠ 0) :
    ‖kappa x‖ ≤ checkerboardExponent * ‖x‖ ^ (checkerboardExponent - 1) := by
  have hα := checkerboardExponent_pos
  rw [kappa, norm_mul, show (checkerboardExponent : ℂ) - 1 = ((checkerboardExponent - 1 : ℝ) : ℂ)
    by push_cast; ring, Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hα]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hx)
    (norm_le_norm_sectorMap x) (by linarith [checkerboardExponent_lt_one])) hα.le

private theorem abs_sgn (t : ℝ) : |sgn t| = 1 := by
  unfold sgn; split_ifs <;> norm_num

private theorem norm_sectorMap_signDiag (x : Vec 2) (i : Fin 2) :
    ‖checkerboardSectorMap (signDiag x (unitVector i))‖ = 5 := by
  have hs : ∀ t, sgn t * sgn t = 1 := by intro t; unfold sgn; split_ifs <;> norm_num
  have h : ‖checkerboardSectorMap (signDiag x (unitVector i))‖ ^ 2 = 5 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    fin_cases i <;> simp [signDiag_apply, unitVector] <;> nlinarith [hs (x 0), hs (x 1)]
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h

private theorem abs_gradient_le {x : Vec 2} (h0 : x 0 ≠ 0) (h1 : x 1 ≠ 0) (i : Fin 2) :
    |gradient checkerboardSolution x i| ≤
        10 * checkerboardExponent * ‖x‖ ^ (checkerboardExponent - 1) ∧
      |gradient checkerboardStream x i| ≤
        10 * checkerboardExponent * ‖x‖ ^ (checkerboardExponent - 1) := by
  have hx : x ≠ 0 := fun h => h0 (by simp [h])
  have hk := norm_kappa_le hx
  set z := kappa x * checkerboardSectorMap (signDiag x (unitVector i))
  have hz : ‖z‖ = ‖kappa x‖ * 5 := by rw [norm_mul, norm_sectorMap_signDiag]
  have hn := norm_nonneg (kappa x)
  constructor
  · rw [gradient_checkerboardSolution h0 h1, abs_mul, abs_sgn]
    have := Complex.abs_im_le_norm z
    nlinarith
  · rw [gradient_checkerboardStream h0 h1, abs_mul, abs_mul, abs_sgn, abs_neg, abs_two]
    have := Complex.abs_re_le_norm z
    linarith

private theorem norm_le_euclideanNorm_two (y : Vec 2) : ‖y‖ ≤ euclideanNorm y := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  fin_cases i <;> simp [euclideanSq, dot, Fin.sum_univ_two] <;>
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

private theorem locallyIntegrable_of_bound {g : Vec 2 → ℝ} (hm : Measurable g)
    (hb : ∀ x : Vec 2, x 0 ≠ 0 → x 1 ≠ 0 →
      |g x| ≤ 10 * checkerboardExponent * ‖x‖ ^ (checkerboardExponent - 1)) :
    LocallyIntegrable g := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball 0
  refine IntegrableOn.mono_set ?_ hr
  refine integrableOn_ball_of_norm_le_rpow (by simp) (α := 1 - checkerboardExponent)
    (C := 10 * checkerboardExponent) ?_ ?_ hm.aestronglyMeasurable
  · simp
    linarith [checkerboardExponent_pos]
  · filter_upwards [ae_restrict_of_ae ae_off_axes] with x hx
    rw [Real.norm_eq_abs, neg_sub]
    exact hb x hx.1 hx.2

private theorem memLp_two_of_bound {g : Vec 2 → ℝ} (hm : Measurable g)
    (hb : ∀ x : Vec 2, x 0 ≠ 0 → x 1 ≠ 0 →
      |g x| ≤ 10 * checkerboardExponent * ‖x‖ ^ (checkerboardExponent - 1)) (R : ℝ) :
    MemLp g 2 (volume.restrict (ball 0 R)) := by
  have hsub : ball (0 : Vec 2) R ⊆ Metric.ball 0 R := fun y hy => by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (norm_le_euclideanNorm_two y) (by simpa [ball] using hy)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ?_
  refine IntegrableOn.mono_set ?_ hsub
  refine integrableOn_ball_of_norm_le_rpow (by simp) (α := 2 - 2 * checkerboardExponent)
    (C := (10 * checkerboardExponent) ^ 2) ?_ ?_ (hm.pow_const 2).aestronglyMeasurable
  · simp
    linarith [checkerboardExponent_pos]
  · filter_upwards [ae_restrict_of_ae ae_off_axes] with x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 fun h => hx.1 (by simp [h])
    have hbx := hb x hx.1 hx.2
    have hsq : ‖x‖ ^ (-(2 - 2 * checkerboardExponent)) =
        ‖x‖ ^ (checkerboardExponent - 1) * ‖x‖ ^ (checkerboardExponent - 1) := by
      rw [← Real.rpow_add hxpos]
      congr 1
      ring
    rw [Real.norm_eq_abs, abs_pow, hsq]
    have h0 := abs_nonneg (g x)
    calc |g x| ^ 2 ≤ (10 * checkerboardExponent * ‖x‖ ^ (checkerboardExponent - 1)) ^ 2 :=
          pow_le_pow_left₀ h0 hbx 2
      _ = _ := by ring

theorem locallyIntegrable_gradient_checkerboardSolution (i : Fin 2) :
    LocallyIntegrable fun x => gradient checkerboardSolution x i :=
  locallyIntegrable_of_bound (measurable_fderiv_apply_const ℝ _ _)
    fun _ h0 h1 => (abs_gradient_le h0 h1 i).1

theorem locallyIntegrable_gradient_checkerboardStream (i : Fin 2) :
    LocallyIntegrable fun x => gradient checkerboardStream x i :=
  locallyIntegrable_of_bound (measurable_fderiv_apply_const ℝ _ _)
    fun _ h0 h1 => (abs_gradient_le h0 h1 i).2

/-- `∇u ∈ L²(B_R)`: `|∇u| ≲ |x|^{α-1}` and `2(α - 1) > -2`. -/
theorem memLp_gradient_checkerboardSolution (R : ℝ) (i : Fin 2) :
    MemLp (fun x => gradient checkerboardSolution x i) 2 (volume.restrict (ball 0 R)) :=
  memLp_two_of_bound (measurable_fderiv_apply_const ℝ _ _)
    (fun _ h0 h1 => (abs_gradient_le h0 h1 i).1) R

/-! ## The weak equation -/

/-- `∇u` is the weak gradient of `u` in every `U`. -/
theorem hasWeakGradient_checkerboardSolution (U : Set (Vec 2)) :
    HasWeakGradient U checkerboardSolution (gradient checkerboardSolution) :=
  hasWeakGradient_off_axes U continuous_checkerboardSolution
    (fun _ h0 h1 => (differentiableAt_checkerboardSolution h0 h1).differentiableAt)
    locallyIntegrable_gradient_checkerboardSolution

/-- **`-∇·(ã∇u) = 0` weakly** in every `U`, across the axes. -/
theorem hasWeakDivergence_checkerboardSolution (U : Set (Vec 2)) :
    HasWeakDivergence U (fun x => (checkerboardMatrix x).mulVec (gradient checkerboardSolution x))
      (fun _ => 0) := by
  have hψg := locallyIntegrable_gradient_checkerboardStream
  have hflux : ∀ᵐ x : Vec 2, (checkerboardMatrix x).mulVec (gradient checkerboardSolution x) =
      ![gradient checkerboardStream x 1, -gradient checkerboardStream x 0] := by
    filter_upwards [ae_off_axes] with x hx using checkerboard_flux hx.1 hx.2
  refine ⟨fun i => ?_, (locallyIntegrable_const 0).locallyIntegrableOn U, fun φ hφ => ?_⟩
  · fin_cases i
    · refine ((hψg 1).congr ?_).locallyIntegrableOn U
      filter_upwards [hflux] with x hx
      simp [hx]
    · refine ((hψg 0).neg.congr ?_).locallyIntegrableOn U
      filter_upwards [hflux] with x hx
      simp [hx]
  · have hz : ∀ x ∉ U, dot ((checkerboardMatrix x).mulVec (gradient checkerboardSolution x))
        (gradient φ x) = 0 := by
      intro x hx
      have : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
      simp [dot, gradient, coordinateDerivative, fderiv_of_notMem_tsupport (𝕜 := ℝ) this]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    simp only [zero_mul, integral_zero, neg_zero]
    rw [integral_congr_ae (g := fun x => gradient checkerboardStream x 1 *
      coordinateDerivative 0 φ x - gradient checkerboardStream x 0 * coordinateDerivative 1 φ x)]
    · exact integral_rotGradient_off_axes continuous_checkerboardStream
        (fun _ h0 h1 => (hasFDerivAt_checkerboardStream h0 h1).differentiableAt) hψg hφ.1 hφ.2.1
    · filter_upwards [hflux] with x hx
      rw [hx]
      simp [dot, Fin.sum_univ_two, gradient]
      ring

/-! ## Homogeneity and nontriviality -/

/-- **`u(λx) = λ^α u(x)`** for `λ > 0`. -/
theorem checkerboardSolution_smul {t : ℝ} (ht : 0 < t) (x : Vec 2) :
    checkerboardSolution (t • x) = t ^ checkerboardExponent * checkerboardSolution x := by
  have hfold : fold (t • x) = t • fold x := by
    funext i; simp [fold, abs_mul, abs_of_pos ht]
  have hW : checkerboardSectorMap (fold (t • x)) = (t : ℂ) * checkerboardSectorMap (fold x) := by
    rw [hfold, map_smul, Complex.real_smul]
  have him : (sectorPow (t • x)).im = t ^ checkerboardExponent * (sectorPow x).im := by
    rw [sectorPow, sectorPow, hW, Complex.cpow_ofReal_im, Complex.cpow_ofReal_im,
      Complex.arg_real_mul _ ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht,
      Real.mul_rpow ht.le (norm_nonneg _)]
    ring
  have hs : 0 ≤ (t • x) 1 ↔ 0 ≤ x 1 := by simp [mul_nonneg_iff_of_pos_left ht]
  by_cases h : 0 ≤ x 1
  · simp only [checkerboardSolution, h, hs.2 h, ite_true, him]
  · have h' : ¬ 0 ≤ (t • x) 1 := fun h'' => h (hs.1 h'')
    simp only [checkerboardSolution, h, h', ite_false, him]
    ring

theorem checkerboardSolution_e2 : checkerboardSolution ![0, 1] = 5 ^ checkerboardExponent := by
  have hw : checkerboardSectorMap (fold ![0, 1]) = ⟨-3, 4⟩ := by
    apply Complex.ext <;> simp [fold]
  have h01 : (0 : ℝ) ≤ (![0, 1] : Vec 2) 1 := by simp
  simp only [checkerboardSolution, h01, ite_true]
  rw [sectorPow, hw, Complex.cpow_ofReal_im, norm_m3p4,
    arg_m3p4, arccos_mul_exponent, Real.sin_pi_div_two, mul_one]

/-- `u` is not almost everywhere zero. -/
theorem checkerboardSolution_not_ae_zero : ¬ (checkerboardSolution =ᵐ[volume] 0) := by
  intro h
  have := (Continuous.ae_eq_iff_eq volume continuous_checkerboardSolution continuous_zero).1 h
  have h1 := congrFun this ![0, 1]
  rw [checkerboardSolution_e2] at h1
  exact (Real.rpow_pos_of_pos (by norm_num) _).ne' h1

end QSH
