import QuantitativeStochasticHomogenization.Ch10.Sec02.PeriodicFourier
import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma108Cutoffs

/-!
# Weak derivatives on the periodic cell are Fourier multipliers

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Lemma 10.8, (10.28)–(10.29): the periodic route.

For the cell `Q = □_R = (-R/2, R/2)^d`:

* `cellCoeff_weakGradient`: if `u ∈ H¹(Q)` vanishes outside a compact subset `K` of `Q`, the Fourier
  coefficients of its weak gradient are `(2πi k_l / R) û(k)`. The proof tests the weak derivative
  with the real functions `χ cos(2π k·x/R)` and `χ sin(2π k·x/R)`, `χ = 1` near `K`, and recombines;
* `H1_of_cellCoeff_multiplier`: conversely, `L²` functions `u`, `g` whose coefficients satisfy
  `ĝ_l(k) = (2πi k_l / R) û(k)` are such that `g` is the weak gradient of `u` in `Q`
  (Parseval against a smooth compactly supported test function);
* `hasWeakGradient_of_contDiff_hasCompactSupport`: a smooth function with compact support in `Q`
  is in `H¹(Q)` with weak gradient `∇ψ`.
-/

open MeasureTheory Filter Topology
open scoped Manifold ComplexConjugate

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The cell as an open bounded convex domain -/

theorem isOpen_cube_zero (R : ℝ) : IsOpen (cube (0 : Vec d) R) := by
  have e : cube (0 : Vec d) R = ⋂ i, {x : Vec d | |x i - (0 : Vec d) i| < R / 2} := by
    ext x
    simp [cube]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const

theorem convex_cube_zero (R : ℝ) : Convex ℝ (cube (0 : Vec d) R) := by
  have e : cube (0 : Vec d) R =
      ⋂ i, (LinearMap.proj i : (Vec d) →ₗ[ℝ] ℝ) ⁻¹' Metric.ball ((0 : Vec d) i) (R / 2) := by
    ext x
    simp [cube]
  rw [e]
  exact convex_iInter fun i => (convex_ball _ _).linear_preimage _

theorem cube_zero_subset_pi (R : ℝ) :
    cube (0 : Vec d) R ⊆ Set.pi Set.univ (fun _ => Set.Icc (-(R / 2)) (R / 2)) := by
  intro x hx i _
  have h : |x i - (0 : Vec d) i| < R / 2 := hx i
  rw [Pi.zero_apply, sub_zero] at h
  exact abs_le.mp h.le

theorem volume_cube_zero_lt_top (R : ℝ) : volume (cube (0 : Vec d) R) < ⊤ :=
  lt_of_le_of_lt (measure_mono (cube_zero_subset_pi R))
    (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top

theorem isOpenBoundedConvexDomain_cube_zero (R : ℝ) :
    PDE.IsOpenBoundedConvexDomain (cube (0 : Vec d) R) := by
  refine ⟨isOpen_cube_zero R, ⟨max (R / 2) 0 + 1, ?_, fun x hx i => ?_⟩, convex_cube_zero R⟩
  · have := le_max_right (R / 2) 0
    linarith
  · have h : |x i - (0 : Vec d) i| < R / 2 := hx i
    rw [Pi.zero_apply, sub_zero] at h
    have := le_max_left (R / 2) 0
    linarith

/-! ## Smooth functions with compact support are in `H¹` -/

/-- A smooth function with compact support in the cell `□_R` lies in `H¹(□_R)`, with weak gradient
`∇ψ` (it is an `H¹₀` function by the cutoff API). -/
theorem hasWeakGradient_of_contDiff_hasCompactSupport {R : ℝ} {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest (cube (0 : Vec d) R) ψ) :
    H1 (cube (0 : Vec d) R) ψ (gradient ψ) := by
  have hU := isOpenBoundedConvexDomain_cube_zero (d := d) R
  have h := H1.ofPDEH10Function (volume_cube_zero_lt_top (d := d) R).ne (hψ.toH10 hU)
  rwa [hψ.toH10_toFun hU, hψ.toH10_grad hU] at h

/-! ## Cutoffs -/

/-- A smooth cutoff, equal to one near a compact set `K` and compactly supported in the open set
`U ⊇ K`. -/
theorem exists_cutoff_one_nhds {U K : Set (Vec d)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) :
    ∃ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∀ᶠ y in 𝓝ˢ K, χ y = 1 := by
  obtain ⟨L, hLc, hLcl, hKL, hLU⟩ := exists_compact_closed_between hK hU hKU
  obtain ⟨χ, hχ1, hχ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) (I := 𝓘(ℝ, Vec d)) hK.isClosed hKL
  have hχs : ContDiff ℝ (⊤ : ℕ∞) χ := χ.contMDiff.contDiff
  have hχsupp : Function.support χ ⊆ L := fun x hx => by
    by_contra h
    exact hx (hχ0 x h)
  have hχc : HasCompactSupport χ := HasCompactSupport.of_support_subset_isCompact hLc hχsupp
  exact ⟨χ, hχs, hχc, (closure_minimal hχsupp hLcl).trans hLU, hχ1⟩

theorem coordinateDerivative_eq_zero_of_eventually_one {χ : Vec d → ℝ} {x : Vec d}
    (h : ∀ᶠ y in 𝓝 x, χ y = 1) (i : Fin d) : coordinateDerivative i χ x = 0 := by
  have h' : χ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := h
  have h2 : fderiv ℝ χ x = 0 := by
    rw [h'.fderiv_eq]
    exact fderiv_const_apply _
  simp [coordinateDerivative, h2]

/-! ## The plane waves on the cell -/

/-- The frequency `2π k_l / R` in the direction `l`. -/
def cellFreq (R : ℝ) (k : Fin d → ℤ) (l : Fin d) : ℝ := 2 * Real.pi * (k l : ℝ) / R

/-- The phase `x ↦ 2π k·x / R` as a continuous linear form. -/
def cellPhase (R : ℝ) (k : Fin d → ℤ) : Vec d →L[ℝ] ℝ :=
  ∑ i, (2 * Real.pi * (k i : ℝ) / R) • ContinuousLinearMap.proj i

theorem cellPhase_apply (R : ℝ) (k : Fin d → ℤ) (x : Vec d) :
    cellPhase R k x = 2 * Real.pi * ((∑ i, (k i : ℝ) * x i) / R) := by
  have h : cellPhase R k x = ∑ i, 2 * Real.pi * (k i : ℝ) / R * x i := by
    simp [cellPhase]
  rw [h, Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem cellPhase_unitVector (R : ℝ) (k : Fin d → ℤ) (l : Fin d) :
    cellPhase R k (unitVector l) = cellFreq R k l := by
  have h : cellPhase R k (unitVector l) = ∑ i, 2 * Real.pi * (k i : ℝ) / R * unitVector l i := by
    simp [cellPhase]
  rw [h]
  simp [unitVector, cellFreq, Pi.single_apply]

theorem coordinateDerivative_cos_cellPhase (R : ℝ) (k : Fin d → ℤ) (l : Fin d) (x : Vec d) :
    coordinateDerivative l (fun y => Real.cos (cellPhase R k y)) x =
      -(Real.sin (cellPhase R k x) * cellFreq R k l) := by
  unfold coordinateDerivative
  rw [((cellPhase R k).hasFDerivAt (x := x)).cos.fderiv, smul_apply,
    smul_eq_mul, cellPhase_unitVector]
  ring

theorem coordinateDerivative_sin_cellPhase (R : ℝ) (k : Fin d → ℤ) (l : Fin d) (x : Vec d) :
    coordinateDerivative l (fun y => Real.sin (cellPhase R k y)) x =
      Real.cos (cellPhase R k x) * cellFreq R k l := by
  unfold coordinateDerivative
  rw [((cellPhase R k).hasFDerivAt (x := x)).sin.fderiv, smul_apply,
    smul_eq_mul, cellPhase_unitVector]

theorem differentiable_cos_cellPhase (R : ℝ) (k : Fin d → ℤ) :
    Differentiable ℝ (fun y => Real.cos (cellPhase R k y)) := fun y =>
  ((cellPhase R k).hasFDerivAt (x := y)).cos.differentiableAt

theorem differentiable_sin_cellPhase (R : ℝ) (k : Fin d → ℤ) :
    Differentiable ℝ (fun y => Real.sin (cellPhase R k y)) := fun y =>
  ((cellPhase R k).hasFDerivAt (x := y)).sin.differentiableAt

theorem isSpatialTest_mul_cos {U : Set (Vec d)} {χ : Vec d → ℝ} (hχ : IsSpatialTest U χ)
    (R : ℝ) (k : Fin d → ℤ) :
    IsSpatialTest U (fun x => χ x * Real.cos (cellPhase R k x)) :=
  ⟨hχ.1.mul (Real.contDiff_cos.comp (cellPhase R k).contDiff), hχ.2.1.mul_right,
    tsupport_mul_subset_left.trans hχ.2.2⟩

theorem isSpatialTest_mul_sin {U : Set (Vec d)} {χ : Vec d → ℝ} (hχ : IsSpatialTest U χ)
    (R : ℝ) (k : Fin d → ℤ) :
    IsSpatialTest U (fun x => χ x * Real.sin (cellPhase R k x)) :=
  ⟨hχ.1.mul (Real.contDiff_sin.comp (cellPhase R k).contDiff), hχ.2.1.mul_right,
    tsupport_mul_subset_left.trans hχ.2.2⟩

/-! ## The coefficient as an average of an integral -/

/-- The character `exp(-2πi k·x/R)` of the cell. -/
def cellExp (R : ℝ) (k : Fin d → ℤ) (x : Vec d) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I) * ((∑ i, (k i : ℝ) * x i : ℝ) / R : ℝ))

/-- The unnormalised Fourier coefficient on the cell. -/
def cellInt (R : ℝ) (f : Vec d → ℂ) (k : Fin d → ℤ) : ℂ :=
  ∫ x in cube (0 : Vec d) R, cellExp R k x * f x ∂volume

theorem cellCoeff_eq (R : ℝ) (f : Vec d → ℂ) (k : Fin d → ℤ) :
    cellCoeff R f k =
      (((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)).real Set.univ)⁻¹ •
        cellInt R f k := by
  unfold cellCoeff cellInt cellExp
  rw [average_eq]

theorem cellExp_eq (R : ℝ) (k : Fin d → ℤ) (x : Vec d) :
    cellExp R k x = (Real.cos (cellPhase R k x) : ℂ) - Complex.I * (Real.sin (cellPhase R k x) : ℂ) := by
  have h1 : cellExp R k x = Complex.exp (-((cellPhase R k x : ℝ) : ℂ) * Complex.I) := by
    unfold cellExp
    congr 1
    rw [cellPhase_apply]
    push_cast
    ring
  rw [h1, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
    Complex.ofReal_sin]
  ring

theorem integrable_mul_of_abs_le_one {μ : Measure (Vec d)} {f a : Vec d → ℝ}
    (hf : Integrable f μ) (ha : Continuous a) (hb : ∀ x, |a x| ≤ 1) :
    Integrable (fun x => f x * a x) μ := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul ha.aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  show ‖f x * a x‖ ≤ ‖f x‖
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact hb x)

theorem cellInt_ofReal {R : ℝ} {f : Vec d → ℝ}
    (hf : Integrable f ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)))
    (k : Fin d → ℤ) :
    cellInt R (fun x => (f x : ℂ)) k =
      ((∫ x in cube (0 : Vec d) R, f x * Real.cos (cellPhase R k x) : ℝ) : ℂ) -
        Complex.I * ((∫ x in cube (0 : Vec d) R, f x * Real.sin (cellPhase R k x) : ℝ) : ℂ) := by
  have hcI : Integrable (fun x => f x * Real.cos (cellPhase R k x))
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) :=
    integrable_mul_of_abs_le_one hf (Real.continuous_cos.comp (cellPhase R k).continuous)
      fun x => Real.abs_cos_le_one _
  have hsI : Integrable (fun x => f x * Real.sin (cellPhase R k x))
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) :=
    integrable_mul_of_abs_le_one hf (Real.continuous_sin.comp (cellPhase R k).continuous)
      fun x => Real.abs_sin_le_one _
  have e : ∀ x, cellExp R k x * (f x : ℂ) =
      ((f x * Real.cos (cellPhase R k x) : ℝ) : ℂ) -
        Complex.I * ((f x * Real.sin (cellPhase R k x) : ℝ) : ℂ) := fun x => by
    rw [cellExp_eq]
    push_cast
    ring
  calc cellInt R (fun x => (f x : ℂ)) k
      = ∫ x in cube (0 : Vec d) R, (((f x * Real.cos (cellPhase R k x) : ℝ) : ℂ) -
          Complex.I * ((f x * Real.sin (cellPhase R k x) : ℝ) : ℂ)) :=
        integral_congr_ae (Eventually.of_forall e)
    _ = _ := by
      have hcC : Integrable (fun x => ((f x * Real.cos (cellPhase R k x) : ℝ) : ℂ))
          ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) := hcI.ofReal
      have hsC : Integrable (fun x => Complex.I * ((f x * Real.sin (cellPhase R k x) : ℝ) : ℂ))
          ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) :=
        (hsI.ofReal (𝕜 := ℂ)).const_mul Complex.I
      rw [integral_sub hcC hsC, integral_const_mul, integral_complex_ofReal,
        integral_complex_ofReal]

/-! ## Weak derivatives are multipliers -/

/-- **Weak derivatives are Fourier multipliers.** If `u ∈ H¹(□_R)` vanishes outside a compact subset
of the open cell, the Fourier coefficients of the weak gradient are
`ĝ_l(k) = (2πi k_l / R) û(k)`. -/
theorem cellCoeff_weakGradient {R : ℝ} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hu : H1 (cube (0 : Vec d) R) u g) {K : Set (Vec d)} (hK : IsCompact K)
    (hKQ : K ⊆ cube (0 : Vec d) R) (hsupp : ∀ x, x ∉ K → u x = 0) (l : Fin d)
    (k : Fin d → ℤ) :
    cellCoeff R (fun x => (g x l : ℂ)) k =
      (2 * Real.pi * Complex.I * (k l : ℂ) / R) * cellCoeff R (fun x => (u x : ℂ)) k := by
  have hQo := isOpen_cube_zero (d := d) R
  have hfin : IsFiniteMeasure ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) :=
    isFiniteMeasure_restrict.mpr (volume_cube_zero_lt_top (d := d) R).ne
  obtain ⟨χ, hχs, hχc, hχU, hχ1⟩ := exists_cutoff_one_nhds hQo hK hKQ
  have hχT : IsSpatialTest (cube (0 : Vec d) R) χ := ⟨hχs, hχc, hχU⟩
  have hχd : Differentiable ℝ χ := hχs.differentiable (by simp)
  have hχK : ∀ x ∈ K, χ x = 1 := fun x hx => hχ1.self_of_nhdsSet x hx
  have hdχ : ∀ x ∈ K, coordinateDerivative l χ x = 0 := fun x hx =>
    coordinateDerivative_eq_zero_of_eventually_one (hχ1.filter_mono (nhds_le_nhdsSet hx)) l
  have hu1 : ∀ x, u x * χ x = u x := fun x => by
    by_cases h : x ∈ K
    · rw [hχK x h, mul_one]
    · rw [hsupp x h, zero_mul]
  have hu2 : ∀ x, u x * coordinateDerivative l χ x = 0 := fun x => by
    by_cases h : x ∈ K
    · rw [hdχ x h, mul_zero]
    · rw [hsupp x h, zero_mul]
  have hui : Integrable u ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) :=
    hu.1.integrable one_le_two
  have hgi : Integrable (fun x => g x l)
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) :=
    (hu.2.1.eval l).integrable one_le_two
  -- the weak gradient vanishes almost everywhere outside `K`
  have hgvan : ∀ᵐ x ∂((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)),
      x ∉ K → g x l = 0 := by
    have hV : IsOpen (cube (0 : Vec d) R \ K) := hQo.sdiff hK.isClosed
    have hGV : HasWeakGradient (cube (0 : Vec d) R \ K) u g :=
      hasWeakGradient_mono Set.sdiff_subset hu.2.2
    have h0 := TwoScale.ae_gradient_eq_of_ae_eq hV hGV (φ := fun _ => (0 : ℝ)) contDiff_const
      ((ae_restrict_iff' hV.measurableSet).2
        (Eventually.of_forall fun x hx => (hsupp x hx.2).symm))
    have h1 := (ae_restrict_iff' hV.measurableSet).1 h0
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem hQo.measurableSet] with x hx hxQ hxK
    have := hx ⟨hxQ, hxK⟩
    rw [← this]
    simp [gradient, coordinateDerivative]
  have hgχ : ∀ᵐ x ∂((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)),
      g x l * χ x = g x l := hgvan.mono fun x hx => by
    by_cases h : x ∈ K
    · rw [hχK x h, mul_one]
    · rw [hx h, zero_mul]
  -- test with `χ cos`
  have Ia : cellFreq R k l * ∫ x in cube (0 : Vec d) R, u x * Real.sin (cellPhase R k x) =
      ∫ x in cube (0 : Vec d) R, g x l * Real.cos (cellPhase R k x) := by
    have e1 := (hu.2.2 l).2.2 _ (isSpatialTest_mul_cos hχT R k)
    have p1 : ∀ x, u x * coordinateDerivative l
        (fun y => χ y * Real.cos (cellPhase R k y)) x =
        -(cellFreq R k l * (u x * Real.sin (cellPhase R k x))) := by
      intro x
      rw [coordinateDerivative_fun_mul hχd (differentiable_cos_cellPhase R k) l x,
        coordinateDerivative_cos_cellPhase]
      linear_combination (-(Real.sin (cellPhase R k x) * cellFreq R k l)) * hu1 x +
        Real.cos (cellPhase R k x) * hu2 x
    have g1 : ∫ x in cube (0 : Vec d) R, g x l * (χ x * Real.cos (cellPhase R k x)) =
        ∫ x in cube (0 : Vec d) R, g x l * Real.cos (cellPhase R k x) :=
      integral_congr_ae (hgχ.mono fun x hx => by beta_reduce; rw [← mul_assoc, hx])
    simp only [p1] at e1
    rw [integral_neg, integral_const_mul, g1] at e1
    linarith
  -- test with `χ sin`
  have Ib : cellFreq R k l * ∫ x in cube (0 : Vec d) R, u x * Real.cos (cellPhase R k x) =
      -∫ x in cube (0 : Vec d) R, g x l * Real.sin (cellPhase R k x) := by
    have e2 := (hu.2.2 l).2.2 _ (isSpatialTest_mul_sin hχT R k)
    have p2 : ∀ x, u x * coordinateDerivative l
        (fun y => χ y * Real.sin (cellPhase R k y)) x =
        cellFreq R k l * (u x * Real.cos (cellPhase R k x)) := by
      intro x
      rw [coordinateDerivative_fun_mul hχd (differentiable_sin_cellPhase R k) l x,
        coordinateDerivative_sin_cellPhase]
      linear_combination (Real.cos (cellPhase R k x) * cellFreq R k l) * hu1 x +
        Real.sin (cellPhase R k x) * hu2 x
    have g2 : ∫ x in cube (0 : Vec d) R, g x l * (χ x * Real.sin (cellPhase R k x)) =
        ∫ x in cube (0 : Vec d) R, g x l * Real.sin (cellPhase R k x) :=
      integral_congr_ae (hgχ.mono fun x hx => by beta_reduce; rw [← mul_assoc, hx])
    simp only [p2] at e2
    rw [integral_const_mul, g2] at e2
    exact e2
  have key : cellInt R (fun x => (g x l : ℂ)) k =
      Complex.I * (cellFreq R k l : ℂ) * cellInt R (fun x => (u x : ℂ)) k := by
    rw [cellInt_ofReal hgi k, cellInt_ofReal hui k, ← Ia,
      show (∫ x in cube (0 : Vec d) R, g x l * Real.sin (cellPhase R k x)) =
        -(cellFreq R k l * ∫ x in cube (0 : Vec d) R, u x * Real.cos (cellPhase R k x)) by
        linarith]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination ((cellFreq R k l : ℂ) *
      ((∫ x in cube (0 : Vec d) R, u x * Real.sin (cellPhase R k x) : ℝ) : ℂ)) * Complex.I_sq
  have hf : (2 * Real.pi * Complex.I * (k l : ℂ) / R : ℂ) = Complex.I * (cellFreq R k l : ℂ) := by
    unfold cellFreq
    push_cast
    ring
  rw [cellCoeff_eq, cellCoeff_eq, key, hf]
  simp only [Complex.real_smul]
  ring

/-! ## Fourier multipliers are weak derivatives -/

theorem average_ofReal {α : Type*} [MeasurableSpace α] (μ : Measure α) (F : α → ℝ) :
    ⨍ x, (F x : ℂ) ∂μ = ((⨍ x, F x ∂μ : ℝ) : ℂ) := by
  rw [average_eq, average_eq, integral_complex_ofReal]
  simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]

/-- **Fourier multipliers are weak derivatives.** If `u` and the components of `g` are in `L²(□_R)`
and `ĝ_l(k) = (2πi k_l / R) û(k)` for all `l` and `k`, then `g` is the weak gradient of `u` in the
open cell. -/
theorem H1_of_cellCoeff_multiplier {R : ℝ} (hR : 0 < R) {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hu : MemLp u 2 ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)))
    (hg : ∀ l, MemLp (fun x => g x l) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)))
    (h : ∀ (l : Fin d) (k : Fin d → ℤ), cellCoeff R (fun x => (g x l : ℂ)) k =
      (2 * Real.pi * Complex.I * (k l : ℂ) / R) * cellCoeff R (fun x => (u x : ℂ)) k) :
    H1 (cube (0 : Vec d) R) u g := by
  have hQo := isOpen_cube_zero (d := d) R
  have hfin : IsFiniteMeasure ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) :=
    isFiniteMeasure_restrict.mpr (volume_cube_zero_lt_top (d := d) R).ne
  have hQpos : 0 < (((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)).real
      Set.univ) := by
    have hzero : (0 : Vec d) ∈ cube (0 : Vec d) R := by
      intro i
      simp only [Pi.zero_apply, sub_self, abs_zero]
      linarith
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (hQo.measure_pos volume ⟨0, hzero⟩).ne'
      (volume_cube_zero_lt_top (d := d) R).ne
  refine ⟨hu, MemLp.of_eval hg, ?_⟩
  intro l
  refine ⟨IntegrableOn.locallyIntegrableOn (hu.integrable one_le_two),
    IntegrableOn.locallyIntegrableOn ((hg l).integrable one_le_two), ?_⟩
  intro ψ hψ
  have hψ1 := hasWeakGradient_of_contDiff_hasCompactSupport hψ
  have hψcoeff : ∀ k : Fin d → ℤ,
      cellCoeff R (fun x => ((coordinateDerivative l ψ x : ℝ) : ℂ)) k =
        (2 * Real.pi * Complex.I * (k l : ℂ) / R) * cellCoeff R (fun x => ((ψ x : ℝ) : ℂ)) k :=
    fun k => cellCoeff_weakGradient hψ1 (K := tsupport ψ) hψ.2.1 hψ.2.2
      (fun x hx => image_eq_zero_of_notMem_tsupport hx) l k
  have hψmem : MemLp (fun x => ((ψ x : ℝ) : ℂ)) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) := hψ1.1.ofReal
  have hdψmem : MemLp (fun x => ((coordinateDerivative l ψ x : ℝ) : ℂ)) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) := (hψ1.2.1.eval l).ofReal
  have humem : MemLp (fun x => ((u x : ℝ) : ℂ)) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) := hu.ofReal
  have hgmem : MemLp (fun x => ((g x l : ℝ) : ℂ)) 2
      ((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)) := (hg l).ofReal
  have P1 := cellCoeff_parseval hR hdψmem humem
  have P2 := cellCoeff_parseval hR hψmem hgmem
  have hconj : ∀ k : Fin d → ℤ, conj (2 * (Real.pi : ℂ) * Complex.I * (k l : ℂ) / (R : ℂ)) =
      -(2 * Real.pi * Complex.I * (k l : ℂ) / R) := fun k => by
    simp only [map_div₀, map_mul, map_ofNat, map_intCast, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hfun : (fun k : Fin d → ℤ =>
      conj (cellCoeff R (fun x => ((coordinateDerivative l ψ x : ℝ) : ℂ)) k) *
        cellCoeff R (fun x => ((u x : ℝ) : ℂ)) k) =
      fun k : Fin d → ℤ => -(conj (cellCoeff R (fun x => ((ψ x : ℝ) : ℂ)) k) *
        cellCoeff R (fun x => ((g x l : ℝ) : ℂ)) k) := by
    funext k
    rw [hψcoeff k, h l k, map_mul, hconj k]
    ring
  rw [hfun] at P1
  have hP := P1.unique P2.neg
  have v1 : ⨍ x in cube (0 : Vec d) R, conj ((coordinateDerivative l ψ x : ℝ) : ℂ) *
      ((u x : ℝ) : ℂ) = ((⨍ x in cube (0 : Vec d) R, coordinateDerivative l ψ x * u x : ℝ) : ℂ) := by
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul]
    exact average_ofReal _ _
  have v2 : ⨍ x in cube (0 : Vec d) R, conj ((ψ x : ℝ) : ℂ) * ((g x l : ℝ) : ℂ) =
      ((⨍ x in cube (0 : Vec d) R, ψ x * g x l : ℝ) : ℂ) := by
    simp only [Complex.conj_ofReal, ← Complex.ofReal_mul]
    exact average_ofReal _ _
  rw [v1, v2, ← Complex.ofReal_neg] at hP
  have hAB := Complex.ofReal_injective hP
  rw [average_eq, average_eq] at hAB
  simp only [smul_eq_mul] at hAB
  have hc : (((volume : Measure (Vec d)).restrict (cube (0 : Vec d) R)).real
      Set.univ)⁻¹ ≠ 0 := inv_ne_zero hQpos.ne'
  have hI : ∫ x in cube (0 : Vec d) R, coordinateDerivative l ψ x * u x =
      -∫ x in cube (0 : Vec d) R, ψ x * g x l :=
    mul_left_cancel₀ hc (by rw [hAB]; ring)
  calc ∫ x in cube (0 : Vec d) R, u x * coordinateDerivative l ψ x
      = ∫ x in cube (0 : Vec d) R, coordinateDerivative l ψ x * u x :=
        integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    _ = -∫ x in cube (0 : Vec d) R, ψ x * g x l := hI
    _ = -∫ x in cube (0 : Vec d) R, g x l * ψ x := by
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)


end QSH
