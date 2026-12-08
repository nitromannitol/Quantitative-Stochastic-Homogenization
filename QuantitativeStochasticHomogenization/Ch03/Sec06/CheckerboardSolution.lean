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

The steps of the printed proof are done as printed: the change of variables `v(x) = u(a₁^{1/2}x)`
turns (3.154) into (3.155) (`constDivFlux_a1_comp`: `∇·(a₁∇(v ∘ a₁^{-1/2})) = (Δv) ∘ a₁^{-1/2}`,
since `a₁^{-1/2} a₁ a₁^{-1/2} = I`; `conormal0_a1_comp` for the condition on `{x₁ = 0}`); `v` is
harmonic by computing its Laplacian in polar coordinates (`laplacian_polarFun_sin`); hence `u`
solves (3.154) in `Q` (`constDivFlux_checkerboardSolution`, `checkerboardSolution_of_x1_eq_zero`,
`conormal0_checkerboardSectorHarmonic`).

The book leaves the weak equation across the axes to "symmetry"; that step is a fill. It is
proved through the stream function `ψ` (`-2 Re w^α`, a harmonic conjugate, reflected oddly across
`{x₁ = 0}`): `ψ` is continuous on `ℝ²` because of the Neumann condition, and `ã∇u = (∂₂ψ, -∂₁ψ)`
off the axes (Cauchy–Riemann, with `a₁ ↔ a₂` under the reflections). Then
`∫ ã∇u·∇φ = ∫ ψ (∂₁∂₂φ - ∂₂∂₁φ) = 0`, by integration by parts on almost every coordinate line
(Fubini), which uses only that `u`, `ψ` are continuous and differentiable off the axes with
`|∇u|, |∇ψ| ≲ |x|^{α-1}` (locally integrable, and square integrable since `α > 0`).

## Route (book step | here)
* reduction to (3.154) by symmetry | `fold`, the sign of `x₂` in `checkerboardSolution`;
* change of variables `x ↦ a₁^{1/2} x`, (3.154) ⇔ (3.155) | `mat2Map (3/4) (-1/4) (-1/4) (3/4)`
  (`= a₁^{-1/2}`), `constDivFlux_a1_comp`, `conormal0_a1_comp`;
* `θ* = arccos(-3/5)`, `v = r^α sin(πθ/(2θ*))` | `checkerboardSectorHarmonic`, `arg_m3p4`;
* boundary conditions of `v` | `checkerboardSectorHarmonic_dirichlet`,
  `checkerboardSectorHarmonic_neumann`;
* `v` harmonic iff `α = π/(2θ*)`, "by an easy computation" | `laplacian_polarFun` (the Laplacian
  in polar form), `laplacian_polarFun_sin`, `laplacian2_checkerboardSectorHarmonic`;
* `u` solves (3.154) | `checkerboardSolution_eq_sectorHarmonic`,
  `constDivFlux_checkerboardSolution`, `checkerboardSolution_of_x1_eq_zero`,
  `conormal0_checkerboardSectorHarmonic`;
* the reflections give a solution in `ℝ²` (no proof printed) | fill: `checkerboard_flux`,
  `hasWeakDivergence_checkerboardSolution`.

## Main results
* `checkerboardSolution`, `checkerboardExponent` (`α = π / (2 arccos(-3/5))`), `checkerboardMatrix`;
* `constDivFlux_checkerboardSolution`: (3.154) in `Q`, via (3.155) for `checkerboardSectorHarmonic`;
* `hasWeakGradient_checkerboardSolution`, `memLp_gradient_checkerboardSolution`,
  `hasWeakDivergence_checkerboardSolution`: `u ∈ H¹_loc` and `-∇·(ã∇u) = 0` weakly;
* `checkerboardSolution_smul`: `u(λx) = λ^α u(x)`; `checkerboardSolution_not_ae_zero`.
-/

open MeasureTheory Set
open Filter (eventually_of_mem)
open scoped Topology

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

/-! ## Polar coordinates in the upper half-plane and the Laplacian of `r^c g(θ)` -/

/-- The polar radius `r = |y|` of `y ∈ ℝ²`. -/
def polarRadius (y : Vec 2) : ℝ := Real.sqrt (y 0 ^ 2 + y 1 ^ 2)

/-- The polar angle `θ = arccos(y₁/r)`, the angle of `y` on the upper half-plane `{y₂ > 0}`. -/
def polarAngle (y : Vec 2) : ℝ := Real.arccos (y 0 / polarRadius y)

/-- A function `r^c g(θ)` in polar coordinates. -/
def polarFun (c : ℝ) (g : ℝ → ℝ) (y : Vec 2) : ℝ := polarRadius y ^ c * g (polarAngle y)

/-- The Laplacian `Δv = ∂₁∂₁v + ∂₂∂₂v`. -/
def laplacian2 (v : Vec 2 → ℝ) (y : Vec 2) : ℝ :=
  coordinateDerivative 0 (coordinateDerivative 0 v) y +
    coordinateDerivative 1 (coordinateDerivative 1 v) y

section Polar

/-- The coordinate projection `y ↦ yᵢ` as a continuous linear map. -/
private abbrev pr (i : Fin 2) : Vec 2 →L[ℝ] ℝ := ContinuousLinearMap.proj i

variable {y : Vec 2}

theorem polarRadius_pos (h : 0 < y 1) : 0 < polarRadius y :=
  Real.sqrt_pos.2 (by positivity)

theorem sq_polarRadius (y : Vec 2) : polarRadius y ^ 2 = y 0 ^ 2 + y 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem abs_div_polarRadius_lt (h : 0 < y 1) : |y 0 / polarRadius y| < 1 := by
  have hr := polarRadius_pos h
  rw [abs_div, abs_of_pos hr, div_lt_one hr]
  refine lt_of_pow_lt_pow_left₀ 2 hr.le ?_
  rw [sq_abs, sq_polarRadius]
  nlinarith

theorem cos_polarAngle (h : 0 < y 1) : Real.cos (polarAngle y) = y 0 / polarRadius y := by
  have := abs_lt.1 (abs_div_polarRadius_lt h)
  exact Real.cos_arccos this.1.le this.2.le

theorem sin_polarAngle (h : 0 < y 1) : Real.sin (polarAngle y) = y 1 / polarRadius y := by
  have hr := polarRadius_pos h
  rw [polarAngle, Real.sin_arccos]
  have e : 1 - (y 0 / polarRadius y) ^ 2 = (y 1 / polarRadius y) ^ 2 := by
    rw [div_pow, div_pow, eq_div_iff (by positivity), sub_mul, one_mul,
      div_mul_cancel₀ _ (by positivity), sq_polarRadius]
    ring
  rw [e, Real.sqrt_sq (by positivity)]

private theorem hasFDerivAt_sumSq (y : Vec 2) :
    HasFDerivAt (fun z : Vec 2 => z 0 ^ 2 + z 1 ^ 2)
      ((2 * y 0) • pr 0 + (2 * y 1) • pr 1) y := by
  have h0 := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0 y).pow 2
  have h1 := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 1 y).pow 2
  convert h0.add h1 using 1
  ext v
  simp [pr]

theorem hasFDerivAt_polarRadius (h : 0 < y 1) :
    HasFDerivAt polarRadius ((Real.cos (polarAngle y)) • pr 0 +
      (Real.sin (polarAngle y)) • pr 1) y := by
  have hr := polarRadius_pos h
  have hq : (fun z : Vec 2 => z 0 ^ 2 + z 1 ^ 2) y ≠ 0 := by
    have := sq_polarRadius y
    simp only
    nlinarith
  have hs := (hasFDerivAt_sumSq y).sqrt hq
  rw [cos_polarAngle h, sin_polarAngle h]
  refine hs.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have e : Real.sqrt (y 0 ^ 2 + y 1 ^ 2) = polarRadius y := rfl
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pr,
    ContinuousLinearMap.proj_apply]
  rw [e]
  field_simp

theorem hasFDerivAt_polarAngle (h : 0 < y 1) :
    HasFDerivAt polarAngle ((-Real.sin (polarAngle y) / polarRadius y) • pr 0
      + (Real.cos (polarAngle y) / polarRadius y) • pr 1) y := by
  have hr := polarRadius_pos h
  have hlt := abs_lt.1 (abs_div_polarRadius_lt h)
  have hinv := (hasDerivAt_inv hr.ne').comp_hasFDerivAt y (hasFDerivAt_polarRadius h)
  have hq := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 2 => ℝ) 0 y).mul hinv
  have ha := (Real.hasDerivAt_arccos hlt.1.ne' hlt.2.ne).comp_hasFDerivAt y hq
  have hsq : Real.sqrt (1 - (y 0 / polarRadius y) ^ 2) = y 1 / polarRadius y := by
    rw [← sin_polarAngle h, polarAngle, Real.sin_arccos]
  have e : polarAngle =ᶠ[𝓝 y] fun z => Real.arccos (z 0 * (polarRadius z)⁻¹) :=
    Filter.Eventually.of_forall fun z => by simp only [polarAngle, div_eq_mul_inv]
  have ha' : HasFDerivAt (fun z => Real.arccos (z 0 * (polarRadius z)⁻¹)) _ y := ha
  refine (ha'.congr_of_eventuallyEq e).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hy1 : y 1 ≠ 0 := h.ne'
  have h2 := sq_polarRadius y
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
    smul_eq_mul, pr, ContinuousLinearMap.proj_apply]
  rw [hsq, cos_polarAngle h, sin_polarAngle h]
  field_simp
  linear_combination (-v 0) * h2

/-- **The polar form of the gradient**: `∂₁(r^c g(θ)) = r^{c-1}(c cos θ g(θ) - sin θ g'(θ))` and
`∂₂(r^c g(θ)) = r^{c-1}(c sin θ g(θ) + cos θ g'(θ))` on `{y₂ > 0}`. -/
theorem hasFDerivAt_polarFun {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) (c : ℝ)
    (h : 0 < y 1) :
    HasFDerivAt (polarFun c g) (polarRadius y ^ (c - 1) •
      ((c * Real.cos (polarAngle y) * g (polarAngle y) -
          Real.sin (polarAngle y) * g' (polarAngle y)) • pr 0 +
        (c * Real.sin (polarAngle y) * g (polarAngle y) +
          Real.cos (polarAngle y) * g' (polarAngle y)) • pr 1)) y := by
  have hr := polarRadius_pos h
  have h1 := (hasFDerivAt_polarRadius h).rpow_const (p := c) (Or.inl hr.ne')
  have h2 := (hg (polarAngle y)).comp_hasFDerivAt y (hasFDerivAt_polarAngle h)
  refine (h1.mul h2).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have e : polarRadius y ^ c = polarRadius y ^ (c - 1) * polarRadius y := by
    rw [← Real.rpow_add_one hr.ne']
    ring_nf
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
    smul_eq_mul, pr, ContinuousLinearMap.proj_apply]
  rw [e]
  field_simp
  ring

theorem coordinateDerivative_zero_polarFun {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (c : ℝ) (h : 0 < y 1) :
    coordinateDerivative 0 (polarFun c g) y =
      polarFun (c - 1) (fun t => c * Real.cos t * g t - Real.sin t * g' t) y := by
  rw [coordinateDerivative, (hasFDerivAt_polarFun hg c h).fderiv, polarFun]
  simp [pr, unitVector]

theorem coordinateDerivative_one_polarFun {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (c : ℝ) (h : 0 < y 1) :
    coordinateDerivative 1 (polarFun c g) y =
      polarFun (c - 1) (fun t => c * Real.sin t * g t + Real.cos t * g' t) y := by
  rw [coordinateDerivative, (hasFDerivAt_polarFun hg c h).fderiv, polarFun]
  simp [pr, unitVector]

private theorem isOpen_upper : IsOpen {z : Vec 2 | 0 < z 1} :=
  isOpen_lt continuous_const (continuous_apply 1)

private theorem hasDerivAt_polarCoeff0 {g g' g'' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t, HasDerivAt g' (g'' t) t) (c : ℝ) :
    ∀ t, HasDerivAt (fun t => c * Real.cos t * g t - Real.sin t * g' t)
      (c * (-Real.sin t) * g t + c * Real.cos t * g' t -
        (Real.cos t * g' t + Real.sin t * g'' t)) t := fun t =>
  ((((Real.hasDerivAt_cos t).const_mul c).mul (hg t)).sub
    ((Real.hasDerivAt_sin t).mul (hg' t)))

private theorem hasDerivAt_polarCoeff1 {g g' g'' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t, HasDerivAt g' (g'' t) t) (c : ℝ) :
    ∀ t, HasDerivAt (fun t => c * Real.sin t * g t + Real.cos t * g' t)
      (c * Real.cos t * g t + c * Real.sin t * g' t +
        (-Real.sin t * g' t + Real.cos t * g'' t)) t := fun t =>
  ((((Real.hasDerivAt_sin t).const_mul c).mul (hg t)).add
    ((Real.hasDerivAt_cos t).mul (hg' t)))

/-- `r^c g(θ)` is twice differentiable on `{y₂ > 0}`, in the form used by the chain rule. -/
theorem polarFun_regular {g g' g'' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t, HasDerivAt g' (g'' t) t) (c : ℝ) (h : 0 < y 1) :
    (∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (polarFun c g) z) ∧
      ∀ k, DifferentiableAt ℝ (coordinateDerivative k (polarFun c g)) y := by
  have hU := isOpen_upper.mem_nhds h
  refine ⟨eventually_of_mem hU fun z hz => (hasFDerivAt_polarFun hg c hz).differentiableAt,
    fun k => ?_⟩
  fin_cases k
  · exact (hasFDerivAt_polarFun (hasDerivAt_polarCoeff0 hg hg' c) (c - 1) h).differentiableAt
      |>.congr_of_eventuallyEq (eventually_of_mem hU fun z hz =>
        coordinateDerivative_zero_polarFun hg c hz)
  · exact (hasFDerivAt_polarFun (hasDerivAt_polarCoeff1 hg hg' c) (c - 1) h).differentiableAt
      |>.congr_of_eventuallyEq (eventually_of_mem hU fun z hz =>
        coordinateDerivative_one_polarFun hg c hz)

/-- **The Laplacian in polar form**: `Δ(r^c g(θ)) = r^{c-2}(c² g(θ) + g''(θ))` on `{y₂ > 0}`. -/
theorem laplacian_polarFun {g g' g'' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : ∀ t, HasDerivAt g' (g'' t) t) (c : ℝ) (h : 0 < y 1) :
    laplacian2 (polarFun c g) y =
      polarRadius y ^ (c - 2) * (c ^ 2 * g (polarAngle y) + g'' (polarAngle y)) := by
  have hev : ∀ i : Fin 2, ∀ k : ℝ → ℝ, (∀ z, 0 < z 1 → coordinateDerivative i (polarFun c g) z =
      polarFun (c - 1) k z) → coordinateDerivative i (coordinateDerivative i (polarFun c g)) y =
        coordinateDerivative i (polarFun (c - 1) k) y := fun i k hk => by
    have : coordinateDerivative i (polarFun c g) =ᶠ[𝓝 y] polarFun (c - 1) k :=
      eventually_of_mem (isOpen_upper.mem_nhds h) fun z hz => hk z hz
    simp only [coordinateDerivative]
    rw [this.fderiv_eq]
  have hk0 := hasDerivAt_polarCoeff0 hg hg' c
  have hk1 := hasDerivAt_polarCoeff1 hg hg' c
  rw [laplacian2, hev 0 _ fun z hz => coordinateDerivative_zero_polarFun hg c hz,
    hev 1 _ fun z hz => coordinateDerivative_one_polarFun hg c hz,
    coordinateDerivative_zero_polarFun hk0 (c - 1) h,
    coordinateDerivative_one_polarFun hk1 (c - 1) h]
  simp only [polarFun]
  have hc : c - 1 - 1 = c - 2 := by ring
  rw [hc]
  have hsc := Real.sin_sq_add_cos_sq (polarAngle y)
  linear_combination polarRadius y ^ (c - 2) *
    (c ^ 2 * g (polarAngle y) + g'' (polarAngle y)) * hsc

/-- **`v = r^α sin(πθ/(2θ*))` is harmonic** when `α = π/(2θ*)` ("by an easy computation"):
`Δ(r^a sin(bθ)) = (a² - b²) r^{a-2} sin(bθ)`. -/
theorem laplacian_polarFun_sin (a b : ℝ) (h : 0 < y 1) :
    laplacian2 (polarFun a fun t => Real.sin (b * t)) y =
      (a ^ 2 - b ^ 2) * polarRadius y ^ (a - 2) * Real.sin (b * polarAngle y) := by
  have hg : ∀ t, HasDerivAt (fun t => Real.sin (b * t)) (Real.cos (b * t) * b) t := fun t =>
    (Real.hasDerivAt_sin (b * t)).comp t ((hasDerivAt_id t).const_mul b |>.congr_deriv
      (by simp))
  have hg' : ∀ t, HasDerivAt (fun t => Real.cos (b * t) * b) (-Real.sin (b * t) * b * b) t :=
    fun t => ((Real.hasDerivAt_cos (b * t)).comp t ((hasDerivAt_id t).const_mul b |>.congr_deriv
      (by simp))).mul_const b
  rw [laplacian_polarFun hg hg' a h]
  ring

end Polar

/-! ## Linear changes of variables in `ℝ²` -/

/-- The linear map of the matrix `[[p, q], [r, s]]`. -/
def mat2Map (p q r s : ℝ) : Vec 2 →L[ℝ] Vec 2 :=
  ContinuousLinearMap.pi fun i =>
    ![p • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
        q • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1,
      r • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
        s • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1] i

@[simp] theorem mat2Map_apply_zero (p q r s : ℝ) (z : Vec 2) :
    mat2Map p q r s z 0 = p * z 0 + q * z 1 := by
  simp [mat2Map]

@[simp] theorem mat2Map_apply_one (p q r s : ℝ) (z : Vec 2) :
    mat2Map p q r s z 1 = r * z 0 + s * z 1 := by
  simp [mat2Map]

/-- The columns of `[[p, q], [r, s]]`: `T eᵢ = (colCoeff i 0, colCoeff i 1)`. -/
def colCoeff (p q r s : ℝ) : Fin 2 → Fin 2 → ℝ := ![![p, r], ![q, s]]

private theorem mat2Map_unitVector (p q r s : ℝ) (i k : Fin 2) :
    mat2Map p q r s (unitVector i) k = colCoeff p q r s i k := by
  fin_cases i <;> fin_cases k <;> simp [colCoeff, unitVector]

private theorem clm_two (L : Vec 2 →L[ℝ] ℝ) (v : Vec 2) :
    L v = v 0 * L (unitVector 0) + v 1 * L (unitVector 1) := by
  have hv : v = v 0 • unitVector 0 + v 1 • unitVector 1 := by
    funext j
    fin_cases j <;> simp [unitVector]
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The chain rule for `f(Tz)`: `∂ᵢ(f ∘ T) = ∑ₖ Tₖᵢ (∂ₖf) ∘ T`. -/
theorem coordinateDerivative_comp_mat2 {f : Vec 2 → ℝ} {p q r s : ℝ} {z : Vec 2}
    (hf : DifferentiableAt ℝ f (mat2Map p q r s z)) (i : Fin 2) :
    coordinateDerivative i (fun y => f (mat2Map p q r s y)) z =
      colCoeff p q r s i 0 * coordinateDerivative 0 f (mat2Map p q r s z) +
        colCoeff p q r s i 1 * coordinateDerivative 1 f (mat2Map p q r s z) := by
  have hd : HasFDerivAt (fun y => f (mat2Map p q r s y))
      ((fderiv ℝ f (mat2Map p q r s z)).comp (mat2Map p q r s)) z :=
    hf.hasFDerivAt.comp z (mat2Map p q r s).hasFDerivAt
  rw [coordinateDerivative, hd.fderiv, ContinuousLinearMap.comp_apply,
    clm_two (fderiv ℝ f (mat2Map p q r s z)), mat2Map_unitVector, mat2Map_unitVector]
  rfl

private theorem eventually_coordinateDerivative_comp_mat2 {f : Vec 2 → ℝ} {p q r s : ℝ}
    {z : Vec 2} (hf : ∀ᶠ y in 𝓝 (mat2Map p q r s z), DifferentiableAt ℝ f y) (i : Fin 2) :
    coordinateDerivative i (fun y => f (mat2Map p q r s y)) =ᶠ[𝓝 z] fun y =>
      colCoeff p q r s i 0 * coordinateDerivative 0 f (mat2Map p q r s y) +
        colCoeff p q r s i 1 * coordinateDerivative 1 f (mat2Map p q r s y) := by
  filter_upwards [((mat2Map p q r s).continuous.tendsto z).eventually hf] with y hy
  exact coordinateDerivative_comp_mat2 hy i

private theorem hasFDerivAt_comb_mat2 {f : Vec 2 → ℝ} {p q r s : ℝ} {z : Vec 2}
    (hf' : ∀ k, DifferentiableAt ℝ (coordinateDerivative k f) (mat2Map p q r s z)) (i : Fin 2) :
    HasFDerivAt (fun y => colCoeff p q r s i 0 * coordinateDerivative 0 f (mat2Map p q r s y) +
        colCoeff p q r s i 1 * coordinateDerivative 1 f (mat2Map p q r s y))
      (colCoeff p q r s i 0 •
          (fderiv ℝ (coordinateDerivative 0 f) (mat2Map p q r s z)).comp (mat2Map p q r s) +
        colCoeff p q r s i 1 •
          (fderiv ℝ (coordinateDerivative 1 f) (mat2Map p q r s z)).comp (mat2Map p q r s)) z :=
  (((hf' 0).hasFDerivAt.comp z (mat2Map p q r s).hasFDerivAt).const_mul _).add
    (((hf' 1).hasFDerivAt.comp z (mat2Map p q r s).hasFDerivAt).const_mul _)

/-- Regularity of `f ∘ T` from that of `f`. -/
theorem differentiableAt_coordinateDerivative_comp_mat2 {f : Vec 2 → ℝ} {p q r s : ℝ}
    {z : Vec 2} (hf : ∀ᶠ y in 𝓝 (mat2Map p q r s z), DifferentiableAt ℝ f y)
    (hf' : ∀ k, DifferentiableAt ℝ (coordinateDerivative k f) (mat2Map p q r s z)) (i : Fin 2) :
    DifferentiableAt ℝ (coordinateDerivative i fun y => f (mat2Map p q r s y)) z :=
  (hasFDerivAt_comb_mat2 hf' i).differentiableAt.congr_of_eventuallyEq
    (eventually_coordinateDerivative_comp_mat2 hf i)

theorem eventually_differentiableAt_comp_mat2 {f : Vec 2 → ℝ} {p q r s : ℝ}
    {z : Vec 2} (hf : ∀ᶠ y in 𝓝 (mat2Map p q r s z), DifferentiableAt ℝ f y) :
    ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ (fun y => f (mat2Map p q r s y)) y := by
  filter_upwards [((mat2Map p q r s).continuous.tendsto z).eventually hf] with y hy
  exact hy.comp y (mat2Map p q r s).differentiableAt

/-- The second-order chain rule: `∂ⱼ∂ᵢ(f ∘ T) = ∑ₖₗ Tₖᵢ Tₗⱼ (∂ₗ∂ₖf) ∘ T`. -/
theorem coordinateDerivative_coordinateDerivative_comp_mat2 {f : Vec 2 → ℝ} {p q r s : ℝ}
    {z : Vec 2} (hf : ∀ᶠ y in 𝓝 (mat2Map p q r s z), DifferentiableAt ℝ f y)
    (hf' : ∀ k, DifferentiableAt ℝ (coordinateDerivative k f) (mat2Map p q r s z))
    (i j : Fin 2) :
    coordinateDerivative j (coordinateDerivative i fun y => f (mat2Map p q r s y)) z =
      ∑ k, ∑ l, colCoeff p q r s i k * colCoeff p q r s j l *
        coordinateDerivative l (coordinateDerivative k f) (mat2Map p q r s z) := by
  rw [coordinateDerivative, (eventually_coordinateDerivative_comp_mat2 hf i).fderiv_eq,
    (hasFDerivAt_comb_mat2 hf' i).fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]
  rw [clm_two (fderiv ℝ (coordinateDerivative 0 f) (mat2Map p q r s z)),
    clm_two (fderiv ℝ (coordinateDerivative 1 f) (mat2Map p q r s z))]
  simp only [mat2Map_unitVector, Fin.sum_univ_two]
  simp only [coordinateDerivative]
  ring

/-- `∇·(A∇u)` for a constant matrix `A`: `∑ᵢⱼ Aᵢⱼ ∂ᵢ∂ⱼu`. -/
def constDivFlux (A : Mat 2) (u : Vec 2 → ℝ) (x : Vec 2) : ℝ :=
  ∑ i, ∑ j, A i j * coordinateDerivative i (coordinateDerivative j u) x

/-- The conormal derivative `e₁ · A∇u` on `{x₁ = 0}`. -/
def conormal0 (A : Mat 2) (u : Vec 2 → ℝ) (x : Vec 2) : ℝ :=
  ∑ j, A 0 j * coordinateDerivative j u x

/-! ## The change of variables `x ↦ a₁^{1/2} x`: (3.154) ⇔ (3.155) -/

/-- **(3.154) ⇔ (3.155), the interior equation**: with `M = a₁^{-1/2} = ¼[[3, -1], [-1, 3]]`
and `u(x) = v(Mx)` (that is, `v(x) = u(a₁^{1/2} x)`), `∇·(a₁∇u)(x) = Δv(Mx)`, because
`M a₁ M = I`. -/
theorem constDivFlux_a1_comp {v : Vec 2 → ℝ} {x : Vec 2}
    (hv : ∀ᶠ y in 𝓝 (mat2Map (3 / 4) (-1 / 4) (-1 / 4) (3 / 4) x), DifferentiableAt ℝ v y)
    (hv' : ∀ k, DifferentiableAt ℝ (coordinateDerivative k v)
      (mat2Map (3 / 4) (-1 / 4) (-1 / 4) (3 / 4) x)) :
    constDivFlux checkerboardA1 (fun y => v (mat2Map (3 / 4) (-1 / 4) (-1 / 4) (3 / 4) y)) x =
      laplacian2 v (mat2Map (3 / 4) (-1 / 4) (-1 / 4) (3 / 4) x) := by
  simp only [constDivFlux, laplacian2, Fin.sum_univ_two,
    coordinateDerivative_coordinateDerivative_comp_mat2 hv hv']
  simp [checkerboardA1, colCoeff]
  ring

/-- **(3.154) ⇔ (3.155), the boundary condition on `{x₁ = 0}`**: `e₁ · a₁∇u(x) = ½ n · ∇v(Mx)`
with `n = (3, 1)` (`a₁^{1/2} e₁ = n/2`), normal to the ray `M{x₁ = 0}` of direction `(-1, 3)`. -/
theorem conormal0_a1_comp {v : Vec 2 → ℝ} {x : Vec 2}
    (hv : DifferentiableAt ℝ v (mat2Map (3 / 4) (-1 / 4) (-1 / 4) (3 / 4) x)) :
    conormal0 checkerboardA1 (fun y => v (mat2Map (3 / 4) (-1 / 4) (-1 / 4) (3 / 4) y)) x =
      (3 * coordinateDerivative 0 v (mat2Map (3 / 4) (-1 / 4) (-1 / 4) (3 / 4) x) +
        coordinateDerivative 1 v (mat2Map (3 / 4) (-1 / 4) (-1 / 4) (3 / 4) x)) / 2 := by
  simp only [conormal0, Fin.sum_univ_two, coordinateDerivative_comp_mat2 hv]
  simp [checkerboardA1, colCoeff]
  ring

/-- The rotation-dilation `[[6, -2], [2, 6]]` preserves harmonicity: `Δ(f ∘ S) = 40 (Δf) ∘ S`. -/
theorem laplacian2_comp_rot {f : Vec 2 → ℝ} {y : Vec 2}
    (hf : ∀ᶠ z in 𝓝 (mat2Map 6 (-2) 2 6 y), DifferentiableAt ℝ f z)
    (hf' : ∀ k, DifferentiableAt ℝ (coordinateDerivative k f) (mat2Map 6 (-2) 2 6 y)) :
    laplacian2 (fun z => f (mat2Map 6 (-2) 2 6 z)) y =
      40 * laplacian2 f (mat2Map 6 (-2) 2 6 y) := by
  simp only [laplacian2, Fin.sum_univ_two,
    coordinateDerivative_coordinateDerivative_comp_mat2 hf hf']
  simp [colCoeff]
  ring

/-! ## The sector `S`, the harmonic function `v` and (3.154) in `Q` -/

private theorem hasDerivAt_sin_mul (b : ℝ) :
    ∀ t, HasDerivAt (fun t => Real.sin (b * t)) (Real.cos (b * t) * b) t := fun t =>
  (Real.hasDerivAt_sin (b * t)).comp t ((hasDerivAt_id t).const_mul b |>.congr_deriv (by simp))

private theorem hasDerivAt_cos_mul (b : ℝ) :
    ∀ t, HasDerivAt (fun t => Real.cos (b * t) * b) (-Real.sin (b * t) * b * b) t := fun t =>
  ((Real.hasDerivAt_cos (b * t)).comp t ((hasDerivAt_id t).const_mul b |>.congr_deriv
    (by simp))).mul_const b

/-- **The harmonic function `v` of (3.155)** on the sector `S = a₁^{-1/2} Q`: `v(y) = ρ^α sin(αθ)`,
`(ρ, θ)` the polar coordinates of `Ty`, `T = [[6, -2], [2, 6]]` (`2√10` times the rotation taking
the ray `a₁^{-1/2}{x₂ = 0}` onto the positive axis). So `θ ∈ (0, θ*)` on `S`, and `v` is the
book's `r^α sin(πθ/(2θ*))` (`α = π/(2θ*)`) times `(2√10)^α`. -/
def checkerboardSectorHarmonic (y : Vec 2) : ℝ :=
  polarFun checkerboardExponent (fun t => Real.sin (checkerboardExponent * t))
    (mat2Map 6 (-2) 2 6 y)

private theorem checkerboardSectorHarmonic_regular {y : Vec 2} (hy : 0 < y 0 + 3 * y 1) :
    (∀ᶠ z in 𝓝 y, DifferentiableAt ℝ checkerboardSectorHarmonic z) ∧
      ∀ k, DifferentiableAt ℝ (coordinateDerivative k checkerboardSectorHarmonic) y := by
  have hY : 0 < mat2Map 6 (-2) 2 6 y 1 := by
    rw [mat2Map_apply_one]
    linarith
  obtain ⟨h1, h2⟩ := polarFun_regular (hasDerivAt_sin_mul checkerboardExponent)
    (hasDerivAt_cos_mul checkerboardExponent) checkerboardExponent hY
  exact ⟨eventually_differentiableAt_comp_mat2 h1,
    differentiableAt_coordinateDerivative_comp_mat2 h1 h2⟩

/-- **(3.155), the equation**: `Δv = 0` in `S` ("by an easy computation", the Laplacian in polar
coordinates, `Δ(r^α sin(bθ)) = (α² - b²) r^{α-2} sin(bθ)` with `b = π/(2θ*) = α`). It holds on
the half-plane `{y₁ + 3y₂ > 0}` containing `S`. -/
theorem laplacian2_checkerboardSectorHarmonic {y : Vec 2} (hy : 0 < y 0 + 3 * y 1) :
    laplacian2 checkerboardSectorHarmonic y = 0 := by
  have hY : 0 < mat2Map 6 (-2) 2 6 y 1 := by
    rw [mat2Map_apply_one]
    linarith
  obtain ⟨h1, h2⟩ := polarFun_regular (hasDerivAt_sin_mul checkerboardExponent)
    (hasDerivAt_cos_mul checkerboardExponent) checkerboardExponent hY
  change laplacian2 (fun z => polarFun checkerboardExponent
    (fun t => Real.sin (checkerboardExponent * t)) (mat2Map 6 (-2) 2 6 z)) y = 0
  rw [laplacian2_comp_rot h1 h2, laplacian_polarFun_sin _ _ hY]
  ring

/-- **(3.155), the Dirichlet condition**: `v = 0` on the ray `a₁^{-1/2}{x₂ = 0}` of `(3, -1)`
(`θ = 0`). -/
theorem checkerboardSectorHarmonic_dirichlet {t : ℝ} (ht : 0 < t) :
    checkerboardSectorHarmonic ![3 * t, -t] = 0 := by
  have e0 : mat2Map 6 (-2) 2 6 ![3 * t, -t] 0 = 20 * t := by
    simp only [mat2Map_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have e1 : mat2Map 6 (-2) 2 6 ![3 * t, -t] 1 = 0 := by
    simp only [mat2Map_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simp only [checkerboardSectorHarmonic, polarFun, polarAngle, polarRadius, e0, e1]
  rw [show (20 * t) ^ 2 + (0 : ℝ) ^ 2 = (20 * t) ^ 2 by ring, Real.sqrt_sq (by positivity),
    div_self (by positivity), Real.arccos_one]
  simp

/-- **(3.155), the Neumann condition**: `n · ∇v = 0` on the ray `a₁^{-1/2}{x₁ = 0}` of `(-1, 3)`
(`θ = θ*`), `n = (3, 1)` normal to it: there `∂_θ sin(αθ) = α cos(αθ*) = α cos(π/2) = 0`. -/
theorem checkerboardSectorHarmonic_neumann {t : ℝ} (ht : 0 < t) :
    3 * coordinateDerivative 0 checkerboardSectorHarmonic ![-t, 3 * t] +
      coordinateDerivative 1 checkerboardSectorHarmonic ![-t, 3 * t] = 0 := by
  set Y := mat2Map 6 (-2) 2 6 ![-t, 3 * t] with hYdef
  have e0 : Y 0 = -12 * t := by
    simp only [hYdef, mat2Map_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have e1 : Y 1 = 16 * t := by
    simp only [hYdef, mat2Map_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hY : 0 < Y 1 := by rw [e1]; positivity
  have hr : polarRadius Y = 20 * t := by
    rw [polarRadius, e0, e1, show (-12 * t) ^ 2 + (16 * t) ^ 2 = (20 * t) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hθ : polarAngle Y = Real.arccos (-(3 / 5)) := by
    rw [polarAngle, hr, e0]
    congr 1
    rw [div_eq_iff (by positivity)]
    ring
  have hc : Real.cos (checkerboardExponent * polarAngle Y) = 0 := by
    rw [hθ, mul_comm, arccos_mul_exponent, Real.cos_pi_div_two]
  have hcos := cos_polarAngle hY
  have hsin := sin_polarAngle hY
  rw [hr, e0] at hcos
  rw [hr, e1] at hsin
  have hd := ((hasFDerivAt_polarFun (hasDerivAt_sin_mul checkerboardExponent)
    checkerboardExponent hY).differentiableAt)
  change 3 * coordinateDerivative 0 (fun z => polarFun checkerboardExponent
      (fun t => Real.sin (checkerboardExponent * t)) (mat2Map 6 (-2) 2 6 z)) ![-t, 3 * t] +
    coordinateDerivative 1 (fun z => polarFun checkerboardExponent
      (fun t => Real.sin (checkerboardExponent * t)) (mat2Map 6 (-2) 2 6 z)) ![-t, 3 * t] = 0
  rw [coordinateDerivative_comp_mat2 hd 0, coordinateDerivative_comp_mat2 hd 1, ← hYdef,
    coordinateDerivative_zero_polarFun (hasDerivAt_sin_mul checkerboardExponent) _ hY,
    coordinateDerivative_one_polarFun (hasDerivAt_sin_mul checkerboardExponent) _ hY]
  simp only [polarFun, colCoeff, Matrix.cons_val_zero, Matrix.cons_val_one,
    hc, hcos, hsin]
  field_simp
  ring

/-- `u = v ∘ a₁^{-1/2}` on the first quadrant (with its boundary ray `{x₁ = 0}`): the change of
variables `v(x) = u(a₁^{1/2} x)` of the proof. Here `T a₁^{-1/2} x = (5x₁ - 3x₂, 4x₂)` is
`checkerboardSectorMap`, and `Im w^α = |w|^α sin(α arg w)`. -/
theorem checkerboardSolution_eq_sectorHarmonic {x : Vec 2} (h0 : 0 ≤ x 0) (h1 : 0 < x 1) :
    checkerboardSolution x =
      checkerboardSectorHarmonic (mat2Map (3 / 4) (-1 / 4) (-1 / 4) (3 / 4) x) := by
  have hf : fold x = x := by
    funext i
    fin_cases i
    exacts [abs_of_nonneg h0, abs_of_pos h1]
  set Y := mat2Map 6 (-2) 2 6 (mat2Map (3 / 4) (-1 / 4) (-1 / 4) (3 / 4) x) with hYdef
  have e0 : Y 0 = (checkerboardSectorMap x).re := by
    rw [checkerboardSectorMap_re]
    simp only [hYdef, mat2Map_apply_zero, mat2Map_apply_one]
    ring
  have e1 : Y 1 = (checkerboardSectorMap x).im := by
    rw [checkerboardSectorMap_im]
    simp only [hYdef, mat2Map_apply_zero, mat2Map_apply_one]
    ring
  have hw : 0 < (checkerboardSectorMap x).im := by
    rw [checkerboardSectorMap_im]
    linarith
  have hn : ‖checkerboardSectorMap x‖ = polarRadius Y := by
    rw [Complex.norm_def, Complex.normSq_apply, polarRadius, e0, e1]
    congr 1
    ring
  have harg : Complex.arg (checkerboardSectorMap x) = polarAngle Y := by
    rw [Complex.arg_of_im_pos hw, polarAngle, ← hn, e0]
  simp only [checkerboardSolution, h1.le, ↓reduceIte, sectorPow, hf, Complex.cpow_ofReal_im]
  rw [hn, harg, mul_comm (polarAngle Y)]
  rfl

private theorem coordinateDerivative_congr {f g : Vec 2 → ℝ} {x : Vec 2} (h : f =ᶠ[𝓝 x] g)
    (i j : Fin 2) :
    coordinateDerivative i (coordinateDerivative j f) x =
      coordinateDerivative i (coordinateDerivative j g) x := by
  have hj : coordinateDerivative j f =ᶠ[𝓝 x] coordinateDerivative j g := by
    filter_upwards [Filter.EventuallyEq.fderiv (𝕜 := ℝ) h] with y hy
    simp only [coordinateDerivative, hy]
  rw [coordinateDerivative, coordinateDerivative, hj.fderiv_eq]

/-- **(3.154), the equation**: `-∇·(a₁∇u) = 0` in `Q`, from `Δv = 0` in `S` by the change of
variables. -/
theorem constDivFlux_checkerboardSolution {x : Vec 2} (h0 : 0 < x 0) (h1 : 0 < x 1) :
    constDivFlux checkerboardA1 checkerboardSolution x = 0 := by
  have hU : {y : Vec 2 | 0 < y 0 ∧ 0 < y 1} ∈ 𝓝 x :=
    ((isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const (continuous_apply 1))).mem_nhds ⟨h0, h1⟩
  have hev : checkerboardSolution =ᶠ[𝓝 x] fun y =>
      checkerboardSectorHarmonic (mat2Map (3 / 4) (-1 / 4) (-1 / 4) (3 / 4) y) := by
    filter_upwards [hU] with y hy
    exact checkerboardSolution_eq_sectorHarmonic hy.1.le hy.2
  have hM : 0 < mat2Map (3 / 4) (-1 / 4) (-1 / 4) (3 / 4) x 0 +
      3 * mat2Map (3 / 4) (-1 / 4) (-1 / 4) (3 / 4) x 1 := by
    rw [mat2Map_apply_zero, mat2Map_apply_one]
    linarith
  obtain ⟨hv, hv'⟩ := checkerboardSectorHarmonic_regular hM
  have hc : constDivFlux checkerboardA1 checkerboardSolution x = constDivFlux checkerboardA1
      (fun y => checkerboardSectorHarmonic (mat2Map (3 / 4) (-1 / 4) (-1 / 4) (3 / 4) y)) x := by
    simp only [constDivFlux, coordinateDerivative_congr hev]
  rw [hc, constDivFlux_a1_comp hv hv', laplacian2_checkerboardSectorHarmonic hM]

/-- **(3.154), the Dirichlet condition**: `u = 0` on `{x₂ = 0}`. -/
theorem checkerboardSolution_of_x1_eq_zero {x : Vec 2} (h : x 1 = 0) :
    checkerboardSolution x = 0 := by
  simp [checkerboardSolution, sectorPow_im_of_x1 h]

/-- **(3.154), the Neumann condition**: `e₁ · a₁∇u = 0` on `{x₁ = 0}`, for `u` on the closed
quadrant (that is, for `v ∘ a₁^{-1/2}`, equal to `u` there), from `n · ∇v = 0` by the change of
variables. -/
theorem conormal0_checkerboardSectorHarmonic {t : ℝ} (ht : 0 < t) :
    conormal0 checkerboardA1
      (fun y => checkerboardSectorHarmonic (mat2Map (3 / 4) (-1 / 4) (-1 / 4) (3 / 4) y))
      ![0, t] = 0 := by
  have hMx : mat2Map (3 / 4) (-1 / 4) (-1 / 4) (3 / 4) ![0, t] = ![-(t / 4), 3 * (t / 4)] := by
    funext i
    fin_cases i
    · simp only [Fin.zero_eta, mat2Map_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [Fin.mk_one, mat2Map_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  have hM : 0 < mat2Map (3 / 4) (-1 / 4) (-1 / 4) (3 / 4) ![0, t] 0 +
      3 * mat2Map (3 / 4) (-1 / 4) (-1 / 4) (3 / 4) ![0, t] 1 := by
    rw [hMx]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  rw [conormal0_a1_comp (checkerboardSectorHarmonic_regular hM).1.self_of_nhds, hMx,
    checkerboardSectorHarmonic_neumann (by positivity), zero_div]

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

/-- **The flux identity** `ã∇u = (∂₂ψ, -∂₁ψ)` off the axes, a step of the fill for the weak
equation across the axes (the book: "symmetry"): in each quadrant this is the Cauchy–Riemann
equation for `w^α` after the change of variables, and the reflections conjugate `a₁` to `a₂`. -/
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

/-- **`-∇·(ã∇u) = 0` weakly** in every `U`, across the axes: a fill (the book: "symmetry"), by the
stream function, `checkerboard_flux` and integration by parts off the axes. -/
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
