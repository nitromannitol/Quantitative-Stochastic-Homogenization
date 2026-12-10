import QuantitativeStochasticHomogenization.Ch08.Sec04.CompactnessTools
import QuantitativeStochasticHomogenization.Ch08.Sec03.InteriorParabolicCaccioppoli
import QuantitativeStochasticHomogenization.Ch08.Sec01.SliceGradientEstimate
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientEllipticity
import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage
import EllipticRegularity.Parabolic.WeakSliceProof
import EllipticRegularity.Parabolic.LocalMax.RenormalizationPointwise
import QuantitativeStochasticHomogenization.Ch08.Sec03.Equation826
import QuantitativeStochasticHomogenization.Ch08.Sec03.CylinderOscillation

/-!
# Compactness of caloric functions

Filled gap: Step 2 of the proof of (3.46) (AKM 6127-6135, "Weak compactness in H¹ and Rellich's
theorem"), transposed to parabolic cylinders for Theorem 8.12 (AKM 19806-19814), uses a
compactness theorem of Rellich type for caloric functions which the library does not have
(ruling of 10 Dec 08:37Z). Its proof is a discrete Fréchet–Kolmogorov argument (cell averages in
space, slice values in time) with the tools of `CompactnessTools.lean`. The file holds:

* the inputs from the equation:
  - `caloricCompact_uniform_bounds`, (a): Lemma 8.1 on `Q_R` bounds every slice
    `∫_{□} v(s)²`, `s ∈ (-R²/4, 0]`, and `∫_{□ × (-R²/4, 0]} |∇v|²` by `C R⁻² ∫_{Q_R} v²`, on the
    cube `□ = □_{R/(2d)}(0) ⊆ B_{R/2}`;
  - `caloricCompact_slicePairing_sq_le`, (b): the weak slice identity and the Cauchy–Schwarz
    inequality bound the increment in time of the pairing `∫ v(t) ζ` with a `C¹` bump `ζ`
    supported in `K`: `(∫ v(t)ζ - ∫ v(s)ζ)² ≤ Λ² (t - s) ∫_K |∇ζ|² ∫_{K × (s,t]} |∇v|²`;
* the three error terms on a cell (cell Poincaré inequality, bump error, time increment):
  `caloricCompact_cell_poincare`, `caloricCompact_cell_three_terms`, `caloricCompact_cell_bound`,
  summed in `caloricCompact_slice_sum` and integrated in time in `caloricCompact_error`;
* the approximation by finitely many block indicators, `caloricCompact_approx`;
* the compactness theorem `caloricCompact_exists_subseq_cauchy`.

The compactness theorem lives on `Q_{R/(4d)} ⊆ □ × (-R²/4, 0]`, not on `Q_{R/2}` as in the print;
this is a change of constant only, immaterial after the diagonal argument over `r_j → ∞` of
Step 2 (lead decision Q-b).
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Two elementary facts -/

private theorem isOpen_ball_compact (x : Vec d) (r : ℝ) : IsOpen (ball x r) := by
  have hc : Continuous fun y : Vec d => euclideanNorm (y - x) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  exact isOpen_lt hc continuous_const

private theorem measurableSet_ball_compact (x : Vec d) (r : ℝ) : MeasurableSet (ball x r) :=
  (isOpen_ball_compact x r).measurableSet

/-- The Cauchy–Schwarz inequality for integrals, on a general measure space. -/
theorem sq_integral_mul_le_integral_sq {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f h : X → ℝ} (hf : MemLp f 2 ν) (hh : MemLp h 2 ν) :
    (∫ x, f x * h x ∂ν) ^ 2 ≤ (∫ x, f x ^ 2 ∂ν) * ∫ x, h x ^ 2 ∂ν := by
  have hff : Integrable (fun x => f x ^ 2) ν := hf.integrable_sq
  have hhh : Integrable (fun x => h x ^ 2) ν := hh.integrable_sq
  have hfh : Integrable (fun x => f x * h x) ν := hf.integrable_mul hh
  have key : ∀ t : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂ν) * (t * t) + (-2 * ∫ x, f x * h x ∂ν) * t +
      ∫ x, h x ^ 2 ∂ν := by
    intro t
    have e : (fun x => (t * f x - h x) ^ 2) =
        fun x => (t * t) * f x ^ 2 + (-2 * t) * (f x * h x) + h x ^ 2 := by
      funext x; ring
    have hI : ∫ x, (t * f x - h x) ^ 2 ∂ν = (∫ x, f x ^ 2 ∂ν) * (t * t) +
        (-2 * ∫ x, f x * h x ∂ν) * t + ∫ x, h x ^ 2 ∂ν := by
      have i1 : Integrable (fun x => t * t * f x ^ 2) ν := hff.const_mul _
      have i2 : Integrable (fun x => -2 * t * (f x * h x)) ν := hfh.const_mul _
      have i12 : Integrable (fun x => t * t * f x ^ 2 + -2 * t * (f x * h x)) ν := i1.add i2
      rw [e, integral_add i12 hhh, integral_add i1 i2, integral_const_mul, integral_const_mul]
      ring
    rw [← hI]
    exact integral_nonneg fun x => sq_nonneg _
  have hd := discrim_le_zero key
  simp only [discrim] at hd
  nlinarith

/-- A point whose coordinates are at most `R/(4d)` in absolute value lies in `B_{R/2}`. -/
private theorem mem_ball_half_of_abs_coord_le (hd : 0 < d) {R : ℝ} (hR : 0 < R) {x : Vec d}
    (hxi : ∀ i, |x i| ≤ R / (2 * d) / 2) : x ∈ ball 0 (R / 2) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  show euclideanNorm (x - 0) < R / 2
  rw [sub_zero]
  calc euclideanNorm x ≤ ∑ j, |x j| := euclideanNorm_le_sum_abs_apply x
    _ ≤ ∑ _j : Fin d, R / (2 * d) / 2 := Finset.sum_le_sum fun j _ => hxi j
    _ = R / 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
    _ < R / 2 := by linarith

/-- The cube `□_{R/(2d)}(0)` lies in the ball `B_{R/2}`. -/
theorem cube_subset_ball_caloricCompact (hd : 0 < d) {R : ℝ} (hR : 0 < R) :
    cube (0 : Vec d) (R / (2 * d)) ⊆ ball 0 (R / 2) := fun x hx =>
  mem_ball_half_of_abs_coord_le hd hR fun i => by
    have h : |x i - (0 : Vec d) i| < R / (2 * d) / 2 := hx i
    simp only [Pi.zero_apply, sub_zero] at h
    exact h.le

/-- Every time slice of `v ∈ H¹_par(B_R × I)` is in `L²(□_{R/(2d)}(0))`: the closed cube is a
compact subset of `B_R`. -/
theorem memLp_slice_cube_caloricCompact (hd : 0 < d) {R : ℝ} (hR : 0 < R) {I : Set ℝ}
    (v : PDE.ParH1Function (ball (0 : Vec d) R) I) {t : ℝ} (ht : t ∈ I) :
    MemLp (fun x => v.toFun (x, t)) 2 (volume.restrict (cube (0 : Vec d) (R / (2 * d)))) := by
  set K : Set (Vec d) := Set.pi univ fun _ => Icc (-(R / (2 * d) / 2)) (R / (2 * d) / 2)
  have hKc : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hKU : K ⊆ ball 0 R := fun x hx => by
    have h : euclideanNorm (x - 0) < R / 2 :=
      mem_ball_half_of_abs_coord_le hd hR fun i => abs_le.2 (mem_univ_pi.1 hx i)
    show euclideanNorm (x - 0) < R
    linarith
  have hcK : cube (0 : Vec d) (R / (2 * d)) ⊆ K := fun x hx => mem_univ_pi.2 fun i => by
    have h : |x i - (0 : Vec d) i| < R / (2 * d) / 2 := hx i
    simp only [Pi.zero_apply, sub_zero] at h
    exact ⟨by linarith [neg_abs_le (x i)], by linarith [le_abs_self (x i)]⟩
  exact (v.sliceL2loc t ht K hKc hKU).mono_measure (Measure.restrict_mono hcK le_rfl)

/-! ## (a) The uniform bounds -/

/-- **(a)**: Lemma 8.1 (`parabolicCaccioppoli_energy_cylinderAt` at `x = 0`, `t = 0`,
`r = R/2`, `c = 0`, `F = 0`) bounds the slices on `□ = □_{R/(2d)}(0)` at every time of
`(-R²/4, 0]` and the gradient on `□ × (-R²/4, 0]` by `C R⁻² ∫_{Q_R} v²`. -/
theorem caloricCompact_uniform_bounds {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (R : ℝ), 0 < R →
      ∀ (v : PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-R ^ 2) 0)),
      IsParabolicSolution a (ball 0 R) (Ioc (-R ^ 2) 0) v (fun _ => 0) →
      (∀ s ∈ Ioc (-(R ^ 2 / 4)) (0 : ℝ),
        IntegrableOn (fun x => v.toFun (x, s) ^ 2) (cube (0 : Vec d) (R / (2 * d))) ∧
        ∫ x in cube (0 : Vec d) (R / (2 * d)), v.toFun (x, s) ^ 2 ≤
          C * (R ^ 2)⁻¹ * ∫ z in parabolicCylinder d R, v.toFun z ^ 2) ∧
      IntegrableOn (fun z => euclideanSq (v.grad z))
        (cube (0 : Vec d) (R / (2 * d)) ×ˢ Ioc (-(R ^ 2 / 4)) 0) ∧
      ∫ z in cube (0 : Vec d) (R / (2 * d)) ×ˢ Ioc (-(R ^ 2 / 4)) 0, euclideanSq (v.grad z) ≤
        C * (R ^ 2)⁻¹ * ∫ z in parabolicCylinder d R, v.toFun z ^ 2 := by
  obtain ⟨C₀, hC₀, hcac⟩ := parabolicCaccioppoli_energy_cylinderAt (d := d) hΛ hd
  refine ⟨4 * C₀, by positivity, fun a R hR v hv => ?_⟩
  have hR2 : 0 < R / 2 := by positivity
  have hU : ball (0 : Vec d) (2 * (R / 2)) ⊆ ball 0 R := by
    rw [show 2 * (R / 2) = R by ring]
  have hI : Ioc ((0 : ℝ) - (2 * (R / 2)) ^ 2) 0 ⊆ Ioc (-R ^ 2) 0 := by
    rw [show (0 : ℝ) - (2 * (R / 2)) ^ 2 = -R ^ 2 by ring]
  have hcyl : parabolicCylinderAt (0 : Vec d) 0 (2 * (R / 2)) = parabolicCylinder d R := by
    unfold parabolicCylinderAt parabolicCylinder
    rw [show 2 * (R / 2) = R by ring, zero_sub]
  have hsub := cube_subset_ball_caloricCompact hd hR
  have hcube : MeasurableSet (cube (0 : Vec d) (R / (2 * d))) := measurableSet_cube_center _ _
  have hconst : C₀ * ((R / 2) ^ 2)⁻¹ = 4 * C₀ * (R ^ 2)⁻¹ := by
    field_simp
    ring
  have hTs : (0 : ℝ) - (R / 2) ^ 2 = -(R ^ 2 / 4) := by ring
  have key : ∀ s ∈ Ioc (-(R ^ 2 / 4)) (0 : ℝ),
      IntegrableOn (fun y => v.toFun (y, s) ^ 2) (ball 0 (R / 2)) ∧
      IntegrableOn (fun z => euclideanSq (v.grad z)) (ball 0 (R / 2) ×ˢ Ioc (-(R ^ 2 / 4)) s) ∧
      (∫ y in ball 0 (R / 2), v.toFun (y, s) ^ 2) +
          ∫ z in ball 0 (R / 2) ×ˢ Ioc (-(R ^ 2 / 4)) s, euclideanSq (v.grad z) ≤
        4 * C₀ * (R ^ 2)⁻¹ * ∫ z in parabolicCylinder d R, v.toFun z ^ 2 := by
    intro s hs
    have hs' : s ∈ Ioc ((0 : ℝ) - (R / 2) ^ 2) 0 := by rw [hTs]; exact hs
    obtain ⟨h1, h2, -, -, h5⟩ := hcac a (ball 0 R) (Ioc (-R ^ 2) 0) measurableSet_Ioc v
      (fun _ => 0) hv 0 0 (R / 2) hR2 hU hI (fun _ => MemLp.zero') 0 s hs'
    simp only [sub_zero, hTs, hcyl] at h1 h2 h5
    have hF0 : ∫ z in parabolicCylinder d R, euclideanSq ((fun _ : Vec d × ℝ => (0 : Vec d)) z)
        = 0 := by simp [euclideanSq, dot]
    rw [hF0, mul_zero, add_zero, hconst] at h5
    exact ⟨h1, h2, h5⟩
  refine ⟨fun s hs => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h5⟩ := key s hs
    refine ⟨h1.mono_set hsub, ?_⟩
    have hmono : ∫ x in cube (0 : Vec d) (R / (2 * d)), v.toFun (x, s) ^ 2 ≤
        ∫ y in ball 0 (R / 2), v.toFun (y, s) ^ 2 :=
      setIntegral_mono_set h1 (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hsub)
    have hg0 : 0 ≤ ∫ z in ball 0 (R / 2) ×ˢ Ioc (-(R ^ 2 / 4)) s, euclideanSq (v.grad z) :=
      integral_nonneg fun _ => PDE.vecNormSq_nonneg _
    linarith
  · exact (key 0 ⟨by nlinarith, le_rfl⟩).2.1.mono_set (prod_mono hsub le_rfl)
  · obtain ⟨h1, h2, h5⟩ := key 0 ⟨by nlinarith, le_rfl⟩
    have hmono : ∫ z in cube (0 : Vec d) (R / (2 * d)) ×ˢ Ioc (-(R ^ 2 / 4)) 0,
          euclideanSq (v.grad z) ≤
        ∫ z in ball 0 (R / 2) ×ˢ Ioc (-(R ^ 2 / 4)) 0, euclideanSq (v.grad z) :=
      setIntegral_mono_set h2 (ae_of_all _ fun _ => PDE.vecNormSq_nonneg _)
        (ae_of_all _ (prod_mono hsub le_rfl))
    have hv0 : 0 ≤ ∫ y in ball 0 (R / 2), v.toFun (y, 0) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    linarith

/-! ## (b) The increments of the slice pairings -/

/-- **(b)**: for a caloric `u` in `U × I` (`U` open, `I` order connected), a `C¹` bump `ζ`
supported in `K ⊆ U` and `s < t` in `I`, by the weak slice identity
`∫ u(t)ζ - ∫ u(s)ζ = -∫_{U × (s,t]} a∇u · ∇ζ` and the Cauchy–Schwarz inequality,
`(∫ u(t)ζ - ∫ u(s)ζ)² ≤ Λ² (t - s) ∫_K |∇ζ|² ∫_{K × (s,t]} |∇u|²`. -/
theorem caloricCompact_slicePairing_sq_le {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {U : Set (Vec d)} (hU : IsOpen U) {I : Set ℝ} (hI : I.OrdConnected)
    (u : PDE.ParH1Function U I) (hu : IsParabolicSolution a U I u (fun _ => 0))
    {K : Set (Vec d)} (hK : MeasurableSet K) (hKU : K ⊆ U)
    {ζ : Vec d → ℝ} (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) (hζK : tsupport ζ ⊆ K)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s < t) :
    ((∫ x in U, u.toFun (x, t) * ζ x) - ∫ x in U, u.toFun (x, s) * ζ x) ^ 2 ≤
      Λ ^ 2 * (t - s) * (∫ x in K, euclideanSq (PDE.spaceGradC1 ζ x)) *
        ∫ z in K ×ˢ Ioc s t, euclideanSq (u.grad z) := by
  obtain ⟨-, heq⟩ := PDE.ParabWeakSliceProof.result d 1 (max Λ 1) U hU I hI _
    (isParabolicCoeff_coefficientField a U I) u
    (isParabolicWeakSolution_of_isParabolicSolution a hu) ζ hζ hζc (hζK.trans hKU) s t hs ht hst
  rw [heq, neg_sq]
  set f : Vec d × ℝ → ℝ := fun z =>
    PDE.vecDot (PDE.matVecMul (a z.1) (u.grad z)) (PDE.spaceGradC1 ζ z.1) with hfdef
  have hIst : Ioc s t ⊆ I := fun τ hτ => hI.out hs ht ⟨hτ.1.le, hτ.2⟩
  have hKI : K ×ˢ Ioc s t ⊆ U ×ˢ I := prod_mono hKU hIst
  -- the integrand vanishes off `K × (s, t]`
  have hind : (U ×ˢ Ioc s t).indicator f = (K ×ˢ Ioc s t).indicator f := by
    funext z
    by_cases hz : z ∈ K ×ˢ Ioc s t
    · rw [indicator_of_mem hz, indicator_of_mem (prod_mono hKU le_rfl hz)]
    · rw [indicator_of_notMem hz]
      by_cases hzU : z ∈ U ×ˢ Ioc s t
      · rw [indicator_of_mem hzU]
        have hz1 : z.1 ∉ K := fun h => hz ⟨h, hzU.2⟩
        have hg : PDE.spaceGradC1 ζ z.1 = 0 :=
          PDE.Parabolic.WeakSlice.spaceGradC1_eq_zero_of_notMem fun h => hz1 (hζK h)
        simp [hfdef, hg, PDE.vecDot]
      · rw [indicator_of_notMem hzU]
  have hsplit : ∫ z in U ×ˢ Ioc s t, f z = ∫ z in K ×ˢ Ioc s t, f z := by
    rw [← integral_indicator (hU.measurableSet.prod measurableSet_Ioc), hind,
      integral_indicator (hK.prod measurableSet_Ioc)]
  rw [hsplit]
  -- the two square-integrable factors
  set μ := volume.restrict (K ×ˢ Ioc s t) with hμ
  set g₁ : Vec d × ℝ → ℝ := fun z => Real.sqrt (euclideanSq (u.grad z)) with hg₁
  set g₂ : Vec d × ℝ → ℝ := fun z => Real.sqrt (euclideanSq (PDE.spaceGradC1 ζ z.1)) with hg₂
  have hsqrt : ∀ w : Vec d, Real.sqrt (euclideanSq w) ^ 2 = euclideanSq w := fun w =>
    Real.sq_sqrt (PDE.vecNormSq_nonneg w)
  have hgradK : ∀ i, MemLp (fun z => u.grad z i) 2 μ := fun i =>
    (u.gradMemL2 i).mono_measure (Measure.restrict_mono hKI le_rfl)
  have hsq₁ : Integrable (fun z => euclideanSq (u.grad z)) μ := by
    show Integrable (fun z => ∑ i, u.grad z i * u.grad z i) μ
    exact integrable_finsetSum _ fun i _ => (hgradK i).integrable_mul (hgradK i)
  have hm₁ : MemLp g₁ 2 μ := by
    have hs : AEStronglyMeasurable (fun z => ∑ i, u.grad z i * u.grad z i) μ :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ
        fun i _ => (hgradK i).aestronglyMeasurable.mul (hgradK i).aestronglyMeasurable
    have hae : AEStronglyMeasurable g₁ μ := Real.continuous_sqrt.comp_aestronglyMeasurable hs
    exact (memLp_two_iff_integrable_sq hae).2
      (hsq₁.congr (ae_of_all _ fun z => (hsqrt (u.grad z)).symm))
  have hGζ := integrable_euclideanSq_spaceGradC1 hζ hζc
  have hfinI : IsFiniteMeasure (volume.restrict (Ioc s t)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hsq₂ : Integrable (fun z => euclideanSq (PDE.spaceGradC1 ζ z.1)) μ := by
    rw [hμ, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hGζ.integrableOn.comp_fst (volume.restrict (Ioc s t))
  have hm₂ : MemLp g₂ 2 μ := by
    have hc : Continuous fun x => euclideanSq (PDE.spaceGradC1 ζ x) :=
      continuous_euclideanSq_spaceGradC1 hζ
    have hae : AEStronglyMeasurable g₂ μ :=
      (Real.continuous_sqrt.comp (hc.comp continuous_fst)).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq hae).2
      (hsq₂.congr (ae_of_all _ fun z => (hsqrt (PDE.spaceGradC1 ζ z.1)).symm))
  -- the pointwise bound
  have hpt : ∀ z, ‖f z‖ ≤ Λ * (g₁ z * g₂ z) := fun z => by
    have hA := coefficientField_isEllipticMatrix a (le_max_right Λ 1) (le_max_left Λ 1) z.1
    have h := PDE.Parabolic.LocalMax.abs_vecDot_matVecMul_le hA (u.grad z)
      (PDE.spaceGradC1 ζ z.1)
    rw [max_eq_left hΛ] at h
    rw [Real.norm_eq_abs]
    calc |f z| ≤ Λ * Real.sqrt (PDE.vecNormSq (u.grad z)) *
          Real.sqrt (PDE.vecNormSq (PDE.spaceGradC1 ζ z.1)) := h
      _ = Λ * (g₁ z * g₂ z) := by simp only [hg₁, hg₂]; rw [mul_assoc]; rfl
  have hbound := norm_integral_le_of_norm_le ((hm₁.integrable_mul hm₂).const_mul Λ)
    (ae_of_all _ hpt)
  rw [integral_const_mul, Real.norm_eq_abs] at hbound
  have hcs := sq_integral_mul_le_integral_sq hm₁ hm₂
  have hI₁ : ∫ z, g₁ z ^ 2 ∂μ = ∫ z in K ×ˢ Ioc s t, euclideanSq (u.grad z) :=
    integral_congr_ae (ae_of_all _ fun z => hsqrt (u.grad z))
  have hI₂ : ∫ z, g₂ z ^ 2 ∂μ = (t - s) * ∫ x in K, euclideanSq (PDE.spaceGradC1 ζ x) := by
    rw [integral_congr_ae (g := fun z => euclideanSq (PDE.spaceGradC1 ζ z.1))
      (ae_of_all _ fun z => hsqrt (PDE.spaceGradC1 ζ z.1))]
    rw [hμ, Measure.volume_eq_prod, setIntegral_prod _ (by
      rw [← Measure.volume_eq_prod]; exact hsq₂)]
    simp only [setIntegral_const, Real.volume_real_Ioc, smul_eq_mul]
    rw [max_eq_left (by linarith), integral_const_mul]
  have hΛ0 : 0 ≤ Λ := by linarith
  have hJ0 : 0 ≤ ∫ z, g₁ z * g₂ z ∂μ :=
    integral_nonneg fun z => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc (∫ z in K ×ˢ Ioc s t, f z) ^ 2 = |∫ z in K ×ˢ Ioc s t, f z| ^ 2 := (sq_abs _).symm
    _ ≤ (Λ * ∫ z, g₁ z * g₂ z ∂μ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hbound 2
    _ = Λ ^ 2 * (∫ z, g₁ z * g₂ z ∂μ) ^ 2 := by ring
    _ ≤ Λ ^ 2 * ((∫ z, g₁ z ^ 2 ∂μ) * ∫ z, g₂ z ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg Λ)
    _ = _ := by rw [hI₁, hI₂]; ring

/-! ## The three error terms -/

private theorem volume_real_cube_eq_pow (z : Vec d) {h : ℝ} (hh : 0 < h) :
    volume.real (cube z h) = h ^ d := by
  rw [measureReal_def, cube_eq_pi_Ioo, Real.volume_pi_Ioo, ENNReal.toReal_prod]
  have e : ∀ i : Fin d, (ENNReal.ofReal (z i + h / 2 - (z i - h / 2))).toReal = h := fun i => by
    rw [show z i + h / 2 - (z i - h / 2) = h by ring, ENNReal.toReal_ofReal hh.le]
  simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem volume_cube_ne_top_center (z : Vec d) (h : ℝ) : volume (cube z h) ≠ ⊤ := by
  rw [cube_eq_pi_Ioo, Real.volume_pi_Ioo]
  exact ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top

/-- The `L²` norm as the square root of the integral of the square. -/
theorem eLpNorm_two_eq_sqrt_integral_sq {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {g : X → ℝ} (hg : MemLp g 2 ν) :
    eLpNorm g 2 ν = ENNReal.ofReal (Real.sqrt (∫ x, g x ^ 2 ∂ν)) := by
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  have e1 : (fun a => ‖g a‖ ^ (ENNReal.toReal 2)) = fun a => g a ^ 2 := by
    funext a
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, sq_abs]
  rw [e1, ENNReal.toReal_ofNat, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

/-- **Term 1, the cell Poincaré inequality**: for `f ∈ H¹(U)` with weak gradient `g` and
`□_L(0) ⊆ U`, the Poincaré inequality (1.43) on the `N^d` cells of side `h = L/N` gives
`Σ_k ∫_{K_k} (f - (f)_{K_k})² ≤ C h² ∫_{□_L} |g|²`. -/
theorem caloricCompact_cell_poincare {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    {U : Set (Vec d)} (hU : cube (0 : Vec d) L ⊆ U) {f : Vec d → ℝ} {g : Vec d → Vec d}
    (hf : H1 U f g) :
    ∑ k, ∫ x in cubeGridCell L N k, (f x - ⨍ y in cubeGridCell L N k, f y) ^ 2 ≤
      cubePoincareConstant d * (L / N) ^ 2 * ∫ x in cube (0 : Vec d) L, euclideanSq (g x) := by
  have hg : IntegrableOn (fun x => euclideanSq (g x)) (cube (0 : Vec d) L) := by
    have hc := memLp_pi_iff.1 (hf.mono hU).2.1
    show Integrable (fun x => ∑ i, g x i * g x i) _
    exact integrable_finsetSum _ fun i _ => (hc i).integrable_mul (hc i)
  rw [setIntegral_cube_eq_sum_cubeGridCell hL hN hg, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => setIntegral_sq_sub_setAverage_le _
    (div_pos hL (by exact_mod_cast hN)) (hf.mono ((cubeGridCell_subset hL hN k).trans hU))

/-- **The three terms on one cell.** For a cell `K`, a bump `ψ` of `K` with values in `[0, 1]` and
a constant `c`: `f - c = (f - (f)_K) + ((f)_K - p) + (p - c)` with `p = |K|⁻¹ ∫_K f ψ`, so
`∫_K (f - c)² ≤ 3 ∫_K (f - (f)_K)² + 3 |K|⁻¹ ∫_K f² ∫ (1_K - ψ)² + 3 |K|⁻¹ (∫_K f ψ - |K| c)²`. -/
theorem caloricCompact_cell_three_terms {K : Set (Vec d)} (hK : MeasurableSet K)
    (hK0 : 0 < volume.real K) (hKf : volume K ≠ ⊤) {f ψ : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict K)) (hψ : Continuous ψ) (hψ01 : ∀ x, ψ x ∈ Icc (0 : ℝ) 1)
    (hψK : ∀ x ∉ K, ψ x = 0) (c : ℝ) :
    ∫ x in K, (f x - c) ^ 2 ≤ 3 * (∫ x in K, (f x - ⨍ y in K, f y) ^ 2) +
      3 * (volume.real K)⁻¹ * (∫ x in K, f x ^ 2) * (∫ x, (K.indicator 1 x - ψ x) ^ 2) +
      3 * (volume.real K)⁻¹ * ((∫ x in K, f x * ψ x) - volume.real K * c) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hKf
  set V := volume.real K with hVdef
  set m := ⨍ y in K, f y with hm
  set p := V⁻¹ * ∫ x in K, f x * ψ x with hp
  have hfi : Integrable f (volume.restrict K) := hf.integrable one_le_two
  have hψm : MemLp ψ 2 (volume.restrict K) :=
    MemLp.of_bound hψ.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hψ01 x).1]; exact (hψ01 x).2)
  have h1ψ : MemLp (fun x => 1 - ψ x) 2 (volume.restrict K) := (memLp_const 1).sub hψm
  have hfψ : Integrable (fun x => f x * ψ x) (volume.restrict K) := hf.integrable_mul hψm
  have hA : Integrable (fun x => (f x - m) ^ 2) (volume.restrict K) :=
    (hf.sub (memLp_const m)).integrable_sq
  have hB : Integrable (fun x => (f x - c) ^ 2) (volume.restrict K) :=
    (hf.sub (memLp_const c)).integrable_sq
  have hpt : ∀ x, (f x - c) ^ 2 ≤ 3 * (f x - m) ^ 2 + 3 * (m - p) ^ 2 + 3 * (p - c) ^ 2 :=
    fun x => by
      nlinarith [sq_nonneg (f x - m - (m - p)), sq_nonneg (f x - m - (p - c)),
        sq_nonneg (m - p - (p - c))]
  have hA3 : Integrable (fun x => 3 * (f x - m) ^ 2) (volume.restrict K) := hA.const_mul 3
  have hint : ∫ x in K, (f x - c) ^ 2 ≤
      3 * (∫ x in K, (f x - m) ^ 2) + V * (3 * (m - p) ^ 2) + V * (3 * (p - c) ^ 2) := by
    calc ∫ x in K, (f x - c) ^ 2
        ≤ ∫ x in K, (3 * (f x - m) ^ 2 + 3 * (m - p) ^ 2 + 3 * (p - c) ^ 2) :=
          integral_mono hB ((hA3.add (integrable_const _)).add (integrable_const _)) hpt
      _ = _ := by
          rw [integral_add, integral_add, integral_const_mul, setIntegral_const,
            setIntegral_const, smul_eq_mul, smul_eq_mul]
          all_goals first
            | exact hA3
            | exact integrable_const _
            | exact hA3.add (integrable_const _)
  have e1 : ∫ x in K, f x * (1 - ψ x) = (∫ x in K, f x) - ∫ x in K, f x * ψ x := by
    rw [← integral_sub hfi hfψ]
    congr 1
    funext x
    ring
  have hmp : m - p = V⁻¹ * ∫ x in K, f x * (1 - ψ x) := by
    rw [e1, hm, hp, setAverage_eq, smul_eq_mul]
    ring
  have e2 : ∫ x, (K.indicator 1 x - ψ x) ^ 2 = ∫ x in K, (1 - ψ x) ^ 2 := by
    rw [← integral_indicator hK]
    congr 1
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, hψK x hx]
  have t2 : V * (3 * (m - p) ^ 2) ≤
      3 * V⁻¹ * (∫ x in K, f x ^ 2) * ∫ x, (K.indicator 1 x - ψ x) ^ 2 := by
    rw [hmp, e2]
    have cs := sq_setIntegral_mul_le hf h1ψ
    calc V * (3 * (V⁻¹ * ∫ x in K, f x * (1 - ψ x)) ^ 2)
        = 3 * V⁻¹ * (∫ x in K, f x * (1 - ψ x)) ^ 2 := by
          field_simp
      _ ≤ 3 * V⁻¹ * ((∫ x in K, f x ^ 2) * ∫ x in K, (1 - ψ x) ^ 2) :=
          mul_le_mul_of_nonneg_left cs (by positivity)
      _ = _ := by ring
  have t3 : V * (3 * (p - c) ^ 2) = 3 * V⁻¹ * ((∫ x in K, f x * ψ x) - V * c) ^ 2 := by
    rw [hp]
    field_simp
  linarith

/-! ## The approximation by finite sums -/

/-- The time piece `(-T₀ + lτ, -T₀ + lτ + τ]`. -/
def compactTimePiece (T0 τ : ℝ) (l : ℕ) : Set ℝ := Ioc (-T0 + l * τ) (-T0 + l * τ + τ)

/-- The bump of the cell `K_k` of side `L/N`. -/
def compactCellBump (L : ℝ) (N : ℕ) (ε : ℝ) (k : Fin d → Fin N) : Vec d → ℝ :=
  trapBump (cubeGridCenter L N k) (L / N) ε

/-- `Σ_k ∫ (1_{K_k} - ψ_k)²`, the bump error. -/
def compactBumpError (L : ℝ) (N : ℕ) (ε : ℝ) : ℝ :=
  ∑ k : Fin d → Fin N, ∫ x, ((cubeGridCell L N k).indicator 1 x - compactCellBump L N ε k x) ^ 2

/-- `Σ_k ∫ |∇ψ_k|²`. -/
def compactBumpGrad (L : ℝ) (N : ℕ) (ε : ℝ) : ℝ :=
  ∑ k : Fin d → Fin N, ∫ x, euclideanSq (PDE.spaceGradC1 (compactCellBump L N ε k) x)

/-- The coefficient `|K|⁻¹ ∫_{K_k} v(·, t_l) ψ_k` of the block `K_k × J_l`, `t_l` the right end
of `J_l`. -/
def compactCoeff {P : ℕ} (v : Vec d × ℝ → ℝ) (L : ℝ) (N : ℕ) (ε T0 τ : ℝ)
    (i : (Fin d → Fin N) × Fin P) : ℝ :=
  ((L / N) ^ d)⁻¹ * ∫ x in cubeGridCell L N i.1,
    v (x, -T0 + ((i.2 : ℕ) : ℝ) * τ + τ) * compactCellBump L N ε i.1 x

/-- The indicator of the block `K_k × J_l`. -/
def compactBlock {P : ℕ} (L : ℝ) (N : ℕ) (T0 τ : ℝ) (i : (Fin d → Fin N) × Fin P) :
    Vec d × ℝ → ℝ :=
  (cubeGridCell L N i.1 ×ˢ compactTimePiece T0 τ i.2).indicator 1

/-- The `P` time pieces cover `(-T₀, 0]` when `Pτ = T₀`, are disjoint, and their right ends lie in
`(-T₀, 0]`. -/
theorem compactTimePiece_facts {T0 τ : ℝ} (hτ : 0 < τ) {P : ℕ} (hPτ : (P : ℝ) * τ = T0) :
    (∀ t ∈ Ioc (-T0) (0 : ℝ), ∃ l : Fin P, t ∈ compactTimePiece T0 τ l) ∧
    (∀ (l l' : Fin P) (t : ℝ), t ∈ compactTimePiece T0 τ l → t ∈ compactTimePiece T0 τ l' →
      l = l') ∧
    (∀ l : Fin P, -T0 + ((l : ℕ) : ℝ) * τ + τ ∈ Ioc (-T0) (0 : ℝ)) := by
  refine ⟨fun t ht => ?_, fun l l' t h h' => ?_, fun l => ?_⟩
  · have hx0 : 0 < (t + T0) / τ := div_pos (by linarith [ht.1]) hτ
    have hxP : (t + T0) / τ ≤ P := by
      rw [div_le_iff₀ hτ]
      linarith [ht.2]
    have hm1 : 1 ≤ ⌈(t + T0) / τ⌉₊ := Nat.ceil_pos.2 hx0
    have hmP : ⌈(t + T0) / τ⌉₊ ≤ P := Nat.ceil_le.2 hxP
    have h1 : ((⌈(t + T0) / τ⌉₊ - 1 : ℕ) : ℝ) < (t + T0) / τ := by
      rw [Nat.cast_sub hm1]
      push_cast
      linarith [Nat.ceil_lt_add_one hx0.le]
    have hA : ((⌈(t + T0) / τ⌉₊ - 1 : ℕ) : ℝ) * τ < t + T0 := (lt_div_iff₀ hτ).1 h1
    have hB : t + T0 ≤ (⌈(t + T0) / τ⌉₊ : ℝ) * τ := (div_le_iff₀ hτ).1 (Nat.le_ceil _)
    have e : ((⌈(t + T0) / τ⌉₊ - 1 : ℕ) : ℝ) * τ + τ = (⌈(t + T0) / τ⌉₊ : ℝ) * τ := by
      rw [Nat.cast_sub hm1]
      push_cast
      ring
    refine ⟨⟨⌈(t + T0) / τ⌉₊ - 1, by omega⟩, show _ ∧ _ from ⟨?_, ?_⟩⟩
    · show -T0 + ((⌈(t + T0) / τ⌉₊ - 1 : ℕ) : ℝ) * τ < t
      linarith
    · show t ≤ -T0 + ((⌈(t + T0) / τ⌉₊ - 1 : ℕ) : ℝ) * τ + τ
      linarith
  · have key : ∀ p q : Fin P, (p : ℕ) < q → t ∈ compactTimePiece T0 τ p →
        t ∈ compactTimePiece T0 τ q → False := fun p q hpq hp hq => by
      have h1 : ((p : ℕ) : ℝ) + 1 ≤ (q : ℕ) := by exact_mod_cast hpq
      have h2 := mul_le_mul_of_nonneg_right h1 hτ.le
      have e : (((p : ℕ) : ℝ) + 1) * τ = ((p : ℕ) : ℝ) * τ + τ := by ring
      have h3 : t ≤ -T0 + ((p : ℕ) : ℝ) * τ + τ := hp.2
      have h4 : -T0 + ((q : ℕ) : ℝ) * τ < t := hq.1
      linarith
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hlt | hlt
    exacts [key l l' hlt h h', key l' l hlt h' h]
  · have hl : ((l : ℕ) : ℝ) + 1 ≤ P := by exact_mod_cast l.isLt
    have h2 := mul_le_mul_of_nonneg_right hl hτ.le
    have e : (((l : ℕ) : ℝ) + 1) * τ = ((l : ℕ) : ℝ) * τ + τ := by ring
    have h0 : 0 ≤ ((l : ℕ) : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) hτ.le
    exact ⟨by linarith, by linarith⟩

/-- **One cell**: the three terms of `caloricCompact_cell_three_terms` for the slice `v(·, t)`
and the coefficient taken at the later time `ts`, with terms 2 and 3 bounded by (a) and (b). -/
theorem caloricCompact_cell_bound {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ)
    {R W L T0 : ℝ} (hW : 0 ≤ W) (v : PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-R ^ 2) 0))
    (hv : IsParabolicSolution a (ball 0 R) (Ioc (-R ^ 2) 0) v (fun _ => 0))
    (hcubeU : cube (0 : Vec d) L ⊆ ball 0 R) (hTI : Ioc (-T0) 0 ⊆ Ioc (-R ^ 2) 0)
    (hgradI : IntegrableOn (fun z => euclideanSq (v.grad z)) (cube (0 : Vec d) L ×ˢ Ioc (-T0) 0))
    (hgrad : ∫ z in cube (0 : Vec d) L ×ˢ Ioc (-T0) 0, euclideanSq (v.grad z) ≤ W)
    (hslice : ∀ s ∈ Ioc (-T0) (0 : ℝ),
      MemLp (fun x => v.toFun (x, s)) 2 (volume.restrict (cube (0 : Vec d) L)) ∧
        ∫ x in cube (0 : Vec d) L, v.toFun (x, s) ^ 2 ≤ W)
    {K : Set (Vec d)} (hK : MeasurableSet K) (hKc : K ⊆ cube (0 : Vec d) L) {V : ℝ}
    (hKV : volume.real K = V) (hV : 0 < V) (hKf : volume K ≠ ⊤)
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψK : tsupport ψ ⊆ K)
    (hψ01 : ∀ x, ψ x ∈ Icc (0 : ℝ) 1)
    {t ts τ : ℝ} (ht : t ∈ Ioc (-T0) (0 : ℝ)) (hts : ts ∈ Ioc (-T0) (0 : ℝ)) (htts : t ≤ ts)
    (hτ : ts - t ≤ τ) (hτ0 : 0 ≤ τ) :
    ∫ x in K, (v.toFun (x, t) - V⁻¹ * ∫ y in K, v.toFun (y, ts) * ψ y) ^ 2 ≤
      3 * (∫ x in K, (v.toFun (x, t) - ⨍ y in K, v.toFun (y, t)) ^ 2) +
        (3 * V⁻¹ * W) * (∫ x, (K.indicator 1 x - ψ x) ^ 2) +
        (3 * V⁻¹ * Λ ^ 2 * τ * W) * ∫ x, euclideanSq (PDE.spaceGradC1 ψ x) := by
  have hf := (hslice t ht).1.mono_measure (Measure.restrict_mono hKc le_rfl)
  have hψ0 : ∀ x ∉ K, ψ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h' => hx (hψK h')
  have h3 := caloricCompact_cell_three_terms hK (by rw [hKV]; exact hV) hKf hf hψ.continuous hψ01
    hψ0 (V⁻¹ * ∫ y in K, v.toFun (y, ts) * ψ y)
  rw [hKV] at h3
  have hVi : 0 ≤ V⁻¹ := inv_nonneg.2 hV.le
  have hδk : 0 ≤ ∫ x, (K.indicator 1 x - ψ x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hG0 : 0 ≤ ∫ x, euclideanSq (PDE.spaceGradC1 ψ x) :=
    integral_nonneg fun _ => PDE.vecNormSq_nonneg _
  have hf2 : ∫ x in K, v.toFun (x, t) ^ 2 ≤ W :=
    (setIntegral_mono_set (hslice t ht).1.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ hKc)).trans (hslice t ht).2
  have hVc : V * (V⁻¹ * ∫ y in K, v.toFun (y, ts) * ψ y) = ∫ y in K, v.toFun (y, ts) * ψ y := by
    rw [← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
  have ht3 : ((∫ x in K, v.toFun (x, t) * ψ x) - V * (V⁻¹ * ∫ y in K, v.toFun (y, ts) * ψ y)) ^ 2 ≤
      Λ ^ 2 * τ * (∫ x, euclideanSq (PDE.spaceGradC1 ψ x)) * W := by
    rw [hVc]
    rcases eq_or_lt_of_le htts with heq | hlt
    · rw [heq, sub_self, sq, zero_mul]
      exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg Λ) hτ0) hG0) hW
    have hUK : ∀ s, ∫ x in ball (0 : Vec d) R, v.toFun (x, s) * ψ x =
        ∫ x in K, v.toFun (x, s) * ψ x := fun s =>
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_ball_compact 0 R)
        (hKc.trans hcubeU) fun x hx => by rw [hψ0 x hx.2, mul_zero]
    have hb := caloricCompact_slicePairing_sq_le hΛ a (isOpen_ball_compact 0 R) ordConnected_Ioc v
      hv hK (hKc.trans hcubeU) hψ hψc hψK (hTI ht) (hTI hts) hlt
    rw [hUK, hUK] at hb
    have hGK : ∫ x in K, euclideanSq (PDE.spaceGradC1 ψ x) ≤
        ∫ x, euclideanSq (PDE.spaceGradC1 ψ x) :=
      setIntegral_le_integral (integrable_euclideanSq_spaceGradC1 hψ hψc)
        (ae_of_all _ fun _ => PDE.vecNormSq_nonneg _)
    have hE : ∫ z in K ×ˢ Ioc t ts, euclideanSq (v.grad z) ≤ W :=
      (setIntegral_mono_set hgradI (ae_of_all _ fun _ => PDE.vecNormSq_nonneg _)
        (ae_of_all _ (prod_mono hKc (Ioc_subset_Ioc ht.1.le hts.2)))).trans hgrad
    rw [show ((∫ x in K, v.toFun (x, t) * ψ x) - ∫ x in K, v.toFun (x, ts) * ψ x) ^ 2 =
      ((∫ x in K, v.toFun (x, ts) * ψ x) - ∫ x in K, v.toFun (x, t) * ψ x) ^ 2 by ring]
    exact hb.trans (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hτ (sq_nonneg Λ)) hGK
      (integral_nonneg fun _ => PDE.vecNormSq_nonneg _) (mul_nonneg (sq_nonneg Λ) hτ0)) hE
      (integral_nonneg fun _ => PDE.vecNormSq_nonneg _)
      (mul_nonneg (mul_nonneg (sq_nonneg Λ) hτ0) hG0))
  refine h3.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf2
      (mul_nonneg (by norm_num) hVi)) hδk
  · calc 3 * V⁻¹ * ((∫ x in K, v.toFun (x, t) * ψ x) -
          V * (V⁻¹ * ∫ y in K, v.toFun (y, ts) * ψ y)) ^ 2
        ≤ 3 * V⁻¹ * (Λ ^ 2 * τ * (∫ x, euclideanSq (PDE.spaceGradC1 ψ x)) * W) :=
          mul_le_mul_of_nonneg_left ht3 (mul_nonneg (by norm_num) hVi)
      _ = _ := by ring

/-- **One slice**: summing the cell bounds over the cells and using the cell Poincaré inequality
for term 1. -/
theorem caloricCompact_slice_sum {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    {U : Set (Vec d)} (hU : cube (0 : Vec d) L ⊆ U) {f g : Vec d → ℝ} {G : Vec d → Vec d}
    (hf : H1 U f G) (hfc : MemLp f 2 (volume.restrict (cube (0 : Vec d) L)))
    (hg : MemLp g 2 (volume.restrict (cube (0 : Vec d) L))) (cc : (Fin d → Fin N) → ℝ)
    (hgc : ∀ k, ∀ x ∈ cubeGridCell L N k, g x = cc k) (α β : ℝ) (δ γ : (Fin d → Fin N) → ℝ)
    (hb : ∀ k, ∫ x in cubeGridCell L N k, (f x - cc k) ^ 2 ≤
      3 * (∫ x in cubeGridCell L N k, (f x - ⨍ y in cubeGridCell L N k, f y) ^ 2) +
        α * δ k + β * γ k) :
    ∫ x in cube (0 : Vec d) L, (f x - g x) ^ 2 ≤
      3 * (cubePoincareConstant d * (L / N) ^ 2 *
        ∫ x in cube (0 : Vec d) L, euclideanSq (G x)) + (α * ∑ k, δ k + β * ∑ k, γ k) := by
  have hi : IntegrableOn (fun x => (f x - g x) ^ 2) (cube (0 : Vec d) L) :=
    (hfc.sub hg).integrable_sq
  rw [setIntegral_cube_eq_sum_cubeGridCell hL hN hi]
  have hP1 := caloricCompact_cell_poincare hL hN hU hf
  have hsum : ∑ k, ∫ x in cubeGridCell L N k, (f x - g x) ^ 2 ≤
      3 * (∑ k, ∫ x in cubeGridCell L N k, (f x - ⨍ y in cubeGridCell L N k, f y) ^ 2) +
        α * ∑ k, δ k + β * ∑ k, γ k := by
    calc ∑ k, ∫ x in cubeGridCell L N k, (f x - g x) ^ 2
        = ∑ k, ∫ x in cubeGridCell L N k, (f x - cc k) ^ 2 :=
          Finset.sum_congr rfl fun k _ => setIntegral_congr_fun
            (measurableSet_cubeGridCell L N k) fun x hx => by rw [hgc k x hx]
      _ ≤ ∑ k, (3 * (∫ x in cubeGridCell L N k, (f x - ⨍ y in cubeGridCell L N k, f y) ^ 2) +
            α * δ k + β * γ k) := Finset.sum_le_sum fun k _ => hb k
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum]
  linarith

/-- **The error of the approximant for one solution**, integrated over `□ × (-T₀, 0]`. -/
theorem caloricCompact_error {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {R W L T0 : ℝ}
    (hR : 0 < R) (hW : 0 ≤ W) (hL : 0 < L) (hT0 : 0 < T0)
    (v : PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-R ^ 2) 0))
    (hv : IsParabolicSolution a (ball 0 R) (Ioc (-R ^ 2) 0) v (fun _ => 0))
    (hcubeU : cube (0 : Vec d) L ⊆ ball 0 R) (hTI : Ioc (-T0) 0 ⊆ Ioc (-R ^ 2) 0)
    (hmem : ∀ s ∈ Ioc (-T0) (0 : ℝ),
      MemLp (fun x => v.toFun (x, s)) 2 (volume.restrict (cube (0 : Vec d) L)))
    (hslice : ∀ s ∈ Ioc (-T0) (0 : ℝ), ∫ x in cube (0 : Vec d) L, v.toFun (x, s) ^ 2 ≤ W)
    (hgradI : IntegrableOn (fun z => euclideanSq (v.grad z)) (cube (0 : Vec d) L ×ˢ Ioc (-T0) 0))
    (hgrad : ∫ z in cube (0 : Vec d) L ×ˢ Ioc (-T0) 0, euclideanSq (v.grad z) ≤ W)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (h3ε : 3 * ε ≤ L / N)
    {P : ℕ} {τ : ℝ} (hτ : 0 < τ) (hPτ : (P : ℝ) * τ = T0) :
    ∫ z in cube (0 : Vec d) L ×ˢ Ioc (-T0) 0, (v.toFun z - ∑ i : (Fin d → Fin N) × Fin P,
        compactCoeff v.toFun L N ε T0 τ i * compactBlock L N T0 τ i z) ^ 2 ≤
      3 * (cubePoincareConstant d * (L / N) ^ 2 * W) +
        T0 * ((3 * ((L / N) ^ d)⁻¹ * W) * compactBumpError (d := d) L N ε +
          (3 * ((L / N) ^ d)⁻¹ * Λ ^ 2 * τ * W) * compactBumpGrad (d := d) L N ε) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < L / N := div_pos hL hNr
  have hV : 0 < (L / N) ^ d := pow_pos hh d
  have hTm : MeasurableSet (Ioc (-T0) (0 : ℝ)) := measurableSet_Ioc
  have hfinD : volume (cube (0 : Vec d) L ×ˢ Ioc (-T0) (0 : ℝ)) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (volume_cube_ne_top_center _ _) measure_Ioc_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) L ×ˢ Ioc (-T0) (0 : ℝ))) :=
    isFiniteMeasure_restrict.mpr hfinD
  obtain ⟨hcover, hJdisj, htmT⟩ := compactTimePiece_facts hτ hPτ
  have hDprod : volume.restrict (cube (0 : Vec d) L ×ˢ Ioc (-T0) (0 : ℝ)) =
      (volume.restrict (cube (0 : Vec d) L)).prod (volume.restrict (Ioc (-T0) (0 : ℝ))) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hvolT : volume.real (Ioc (-T0) (0 : ℝ)) = T0 := by
    rw [Real.volume_real_Ioc, show (0 : ℝ) - -T0 = T0 by ring, max_eq_left hT0.le]
  have hEm : ∀ i : (Fin d → Fin N) × Fin P,
      MeasurableSet (cubeGridCell L N i.1 ×ˢ compactTimePiece T0 τ i.2) := fun i =>
    (measurableSet_cubeGridCell L N i.1).prod measurableSet_Ioc
  set S : Vec d × ℝ → ℝ := fun z => ∑ i : (Fin d → Fin N) × Fin P,
    compactCoeff v.toFun L N ε T0 τ i * compactBlock L N T0 τ i z with hSdef
  have hSval : ∀ (k : Fin d → Fin N) (l : Fin P) (x : Vec d) (t : ℝ), x ∈ cubeGridCell L N k →
      t ∈ compactTimePiece T0 τ l → S (x, t) = compactCoeff v.toFun L N ε T0 τ (k, l) := by
    intro k l x t hx ht
    show ∑ i : (Fin d → Fin N) × Fin P,
      compactCoeff v.toFun L N ε T0 τ i * compactBlock L N T0 τ i (x, t) = _
    rw [Finset.sum_eq_single (k, l)]
    · simp only [compactBlock, indicator_of_mem (mk_mem_prod hx ht), Pi.one_apply, mul_one]
    · intro i _ hi
      have hnot : (x, t) ∉ cubeGridCell L N i.1 ×ˢ compactTimePiece T0 τ i.2 := fun hmem =>
        hi (Prod.ext (by
          by_contra hne
          have hdj : Disjoint (cubeGridCell L N i.1) (cubeGridCell L N k) :=
            pairwise_disjoint_cubeGridCell hL hN hne
          exact Set.disjoint_left.1 hdj hmem.1 hx) (hJdisj _ _ t hmem.2 ht))
      simp only [compactBlock, indicator_of_notMem hnot, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hfD : MemLp v.toFun 2 (volume.restrict (cube (0 : Vec d) L ×ˢ Ioc (-T0) (0 : ℝ))) :=
    v.memL2.mono_measure (Measure.restrict_mono (prod_mono hcubeU hTI) le_rfl)
  have hSD : MemLp S 2 (volume.restrict (cube (0 : Vec d) L ×ˢ Ioc (-T0) (0 : ℝ))) :=
    memLp_finsetSum _ fun i _ => ((memLp_const (1 : ℝ)).indicator (hEm i)).const_mul _
  have hsqD : Integrable (fun z => (v.toFun z - S z) ^ 2)
      (volume.restrict (cube (0 : Vec d) L ×ˢ Ioc (-T0) (0 : ℝ))) := (hfD.sub hSD).integrable_sq
  rw [hDprod] at hsqD
  have hI : ∫ z in cube (0 : Vec d) L ×ˢ Ioc (-T0) (0 : ℝ), (v.toFun z - S z) ^ 2 =
      ∫ t in Ioc (-T0) (0 : ℝ), ∫ x in cube (0 : Vec d) L, (v.toFun (x, t) - S (x, t)) ^ 2 := by
    rw [hDprod]
    exact integral_prod_symm _ hsqD
  have hgradD := hgradI
  rw [IntegrableOn, hDprod] at hgradD
  have hA_int : Integrable (fun t => ∫ x in cube (0 : Vec d) L, euclideanSq (v.grad (x, t)))
      (volume.restrict (Ioc (-T0) (0 : ℝ))) := hgradD.integral_prod_right
  have hA_eq : ∫ t in Ioc (-T0) (0 : ℝ), ∫ x in cube (0 : Vec d) L, euclideanSq (v.grad (x, t)) =
      ∫ z in cube (0 : Vec d) L ×ˢ Ioc (-T0) (0 : ℝ), euclideanSq (v.grad z) := by
    rw [hDprod]
    exact (integral_prod_symm _ hgradD).symm
  have hpt : ∀ᵐ t ∂(volume.restrict (Ioc (-T0) (0 : ℝ))),
      ∫ x in cube (0 : Vec d) L, (v.toFun (x, t) - S (x, t)) ^ 2 ≤
        3 * (cubePoincareConstant d * (L / N) ^ 2 *
          ∫ x in cube (0 : Vec d) L, euclideanSq (v.grad (x, t))) +
          ((3 * ((L / N) ^ d)⁻¹ * W) * compactBumpError (d := d) L N ε +
            (3 * ((L / N) ^ d)⁻¹ * Λ ^ 2 * τ * W) * compactBumpGrad (d := d) L N ε) := by
    have hH1 := ae_restrict_of_ae_restrict_of_subset hTI (ae_h1_slice hR v)
    filter_upwards [hH1, ae_restrict_mem hTm] with t hH ht
    obtain ⟨l, hl⟩ := hcover t ht
    have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) L)) :=
      isFiniteMeasure_restrict.mpr (volume_cube_ne_top_center _ _)
    have hEs : ∀ i : (Fin d → Fin N) × Fin P, MemLp (fun x => compactBlock L N T0 τ i (x, t)) 2
        (volume.restrict (cube (0 : Vec d) L)) := fun i =>
      MemLp.of_bound ((measurable_one.indicator (hEm i)).comp
        measurable_prodMk_right).aestronglyMeasurable 1 (ae_of_all _ fun x => by
          by_cases hx : (x, t) ∈ cubeGridCell L N i.1 ×ˢ compactTimePiece T0 τ i.2
          · simp only [compactBlock, indicator_of_mem hx, Pi.one_apply, norm_one, le_refl]
          · simp only [compactBlock, indicator_of_notMem hx, norm_zero, zero_le_one])
    have hSc : MemLp (fun x => S (x, t)) 2 (volume.restrict (cube (0 : Vec d) L)) :=
      memLp_finsetSum _ fun i _ => (hEs i).const_mul _
    have ht' := htmT l
    have hl1 : -T0 + ((l : ℕ) : ℝ) * τ < t := hl.1
    have hl2 : t ≤ -T0 + ((l : ℕ) : ℝ) * τ + τ := hl.2
    exact caloricCompact_slice_sum hL hN hcubeU hH (hmem t ht) hSc
      (fun k => compactCoeff v.toFun L N ε T0 τ (k, l)) (fun k x hx => hSval k l x t hx hl)
      (3 * ((L / N) ^ d)⁻¹ * W) (3 * ((L / N) ^ d)⁻¹ * Λ ^ 2 * τ * W)
      (fun k => ∫ x, ((cubeGridCell L N k).indicator 1 x - compactCellBump L N ε k x) ^ 2)
      (fun k => ∫ x, euclideanSq (PDE.spaceGradC1 (compactCellBump L N ε k) x)) fun k =>
      caloricCompact_cell_bound hΛ a hW v hv hcubeU hTI hgradI hgrad
        (fun s hs => ⟨hmem s hs, hslice s hs⟩) (measurableSet_cubeGridCell L N k)
        (cubeGridCell_subset hL hN k) (volume_real_cube_eq_pow _ hh) hV
        (volume_cube_ne_top_center _ _) (trapBump_contDiff _ _ _)
        (trapBump_hasCompactSupport _ hε h3ε) (tsupport_trapBump_subset _ hε h3ε)
        (trapBump_mem_Icc _ hε h3ε) ht ht' hl2 (by linarith) hτ.le
  have hF := integral_mono_of_nonneg
    (ae_of_all _ fun t => integral_nonneg fun _ => sq_nonneg _)
    (((hA_int.const_mul (cubePoincareConstant d * (L / N) ^ 2)).const_mul 3).add
      (integrable_const ((3 * ((L / N) ^ d)⁻¹ * W) * compactBumpError (d := d) L N ε +
        (3 * ((L / N) ^ d)⁻¹ * Λ ^ 2 * τ * W) * compactBumpGrad (d := d) L N ε))) hpt
  have hGint : ∫ t in Ioc (-T0) (0 : ℝ), (3 * (cubePoincareConstant d * (L / N) ^ 2 *
        ∫ x in cube (0 : Vec d) L, euclideanSq (v.grad (x, t))) +
          ((3 * ((L / N) ^ d)⁻¹ * W) * compactBumpError (d := d) L N ε +
            (3 * ((L / N) ^ d)⁻¹ * Λ ^ 2 * τ * W) * compactBumpGrad (d := d) L N ε)) =
      3 * (cubePoincareConstant d * (L / N) ^ 2 * ∫ t in Ioc (-T0) (0 : ℝ),
        ∫ x in cube (0 : Vec d) L, euclideanSq (v.grad (x, t))) +
        T0 * ((3 * ((L / N) ^ d)⁻¹ * W) * compactBumpError (d := d) L N ε +
          (3 * ((L / N) ^ d)⁻¹ * Λ ^ 2 * τ * W) * compactBumpGrad (d := d) L N ε) := by
    rw [integral_add, integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul,
      hvolT]
    · exact (hA_int.const_mul _).const_mul _
    · exact integrable_const _
  have hAW := hA_eq.trans_le hgrad
  calc ∫ z in cube (0 : Vec d) L ×ˢ Ioc (-T0) 0, (v.toFun z - ∑ i : (Fin d → Fin N) × Fin P,
        compactCoeff v.toFun L N ε T0 τ i * compactBlock L N T0 τ i z) ^ 2
      = ∫ t in Ioc (-T0) (0 : ℝ), ∫ x in cube (0 : Vec d) L, (v.toFun (x, t) - S (x, t)) ^ 2 :=
        hI
    _ ≤ _ := hF
    _ = _ := hGint
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAW
        (mul_nonneg (cubePoincareConstant_nonneg d) (sq_nonneg _)))
        (show (0 : ℝ) ≤ 3 by norm_num)) le_rfl

/-- **The finite approximation** behind the compactness: with the uniform bounds (a) as
hypotheses, for every `η > 0` there are finitely many indicator functions `1_{K_k × J_l}` (cells
`K_k` of `□_{R/(2d)}(0)`, time pieces `J_l` of `(-R²/4, 0]`) and a bound `B` such that every `v n`
is within `η` in `L²(□ × (-R²/4, 0])` of a combination of them with coefficients at most `B`. -/
theorem caloricCompact_approx {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d) (a : CoefficientField d Λ)
    {R W : ℝ} (hR : 0 < R) (hW : 0 ≤ W)
    (v : ℕ → PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-R ^ 2) 0))
    (hv : ∀ n, IsParabolicSolution a (ball 0 R) (Ioc (-R ^ 2) 0) (v n) (fun _ => 0))
    (hslice : ∀ n, ∀ s ∈ Ioc (-(R ^ 2 / 4)) (0 : ℝ),
      ∫ x in cube (0 : Vec d) (R / (2 * d)), (v n).toFun (x, s) ^ 2 ≤ W)
    (hgradI : ∀ n, IntegrableOn (fun z => euclideanSq ((v n).grad z))
      (cube (0 : Vec d) (R / (2 * d)) ×ˢ Ioc (-(R ^ 2 / 4)) 0))
    (hgrad : ∀ n, ∫ z in cube (0 : Vec d) (R / (2 * d)) ×ˢ Ioc (-(R ^ 2 / 4)) 0,
      euclideanSq ((v n).grad z) ≤ W) :
    ∀ η > (0 : ℝ), ∃ (N : ℕ) (e : Fin N → Vec d × ℝ → ℝ) (B : ℝ),
      (∀ j, MemLp (e j) 2
        (volume.restrict (cube (0 : Vec d) (R / (2 * d)) ×ˢ Ioc (-(R ^ 2 / 4)) 0))) ∧
      ∀ n, ∃ c : Fin N → ℝ, (∀ j, |c j| ≤ B) ∧
        eLpNorm (fun z => (v n).toFun z - ∑ j, c j * e j z) 2
          (volume.restrict (cube (0 : Vec d) (R / (2 * d)) ×ˢ Ioc (-(R ^ 2 / 4)) 0)) ≤
          ENNReal.ofReal η := by
  intro η hη
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set L : ℝ := R / (2 * d) with hLdef
  have hL : 0 < L := by positivity
  have hT0 : 0 < R ^ 2 / 4 := by positivity
  have hTI : Ioc (-(R ^ 2 / 4)) (0 : ℝ) ⊆ Ioc (-R ^ 2) 0 :=
    Ioc_subset_Ioc (by linarith [sq_nonneg R]) le_rfl
  have hcubeU : cube (0 : Vec d) L ⊆ ball 0 R := fun x hx => by
    have h : euclideanNorm (x - 0) < R / 2 := cube_subset_ball_caloricCompact hd hR hx
    show euclideanNorm (x - 0) < R
    linarith
  have hfinD : volume (cube (0 : Vec d) L ×ˢ Ioc (-(R ^ 2 / 4)) (0 : ℝ)) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (volume_cube_ne_top_center _ _) measure_Ioc_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) L ×ˢ Ioc (-(R ^ 2 / 4)) (0 : ℝ))) :=
    isFiniteMeasure_restrict.mpr hfinD
  have hCP := cubePoincareConstant_nonneg d
  -- the cells: term 1 is small for `N` large
  obtain ⟨N, hNgt⟩ := exists_nat_gt (9 * cubePoincareConstant d * L ^ 2 * W / η ^ 2)
  have hNr : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hNgt
  have hN0 : 0 < N := by exact_mod_cast hNr
  have hh : 0 < L / N := div_pos hL hNr
  have herr1 : 3 * (cubePoincareConstant d * (L / N) ^ 2 * W) ≤ η ^ 2 / 3 := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
    have hNN : (N : ℝ) ≤ N ^ 2 := by nlinarith
    have h2 : (L / N) ^ 2 ≤ L ^ 2 / N := by
      rw [div_pow, div_le_div_iff₀ (by positivity) hNr]
      nlinarith [mul_le_mul_of_nonneg_left hNN (sq_nonneg L)]
    have h3 : 9 * cubePoincareConstant d * L ^ 2 * W < η ^ 2 * N := by
      have h := hNgt
      rw [div_lt_iff₀ (by positivity)] at h
      linarith
    calc 3 * (cubePoincareConstant d * (L / N) ^ 2 * W)
        ≤ 3 * (cubePoincareConstant d * (L ^ 2 / N) * W) := by gcongr
      _ = (9 * cubePoincareConstant d * L ^ 2 * W) * (N : ℝ)⁻¹ / 3 := by ring
      _ ≤ (η ^ 2 * N) * (N : ℝ)⁻¹ / 3 := by gcongr
      _ = η ^ 2 / 3 := by field_simp
  set V : ℝ := (L / N) ^ d with hVdef
  have hV : 0 < V := pow_pos hh d
  -- the bumps: term 2 is small for `ε` small
  have hδ : Tendsto (fun ε => compactBumpError (d := d) L N ε) (𝓝[>] 0) (𝓝 0) := by
    have h0 := tendsto_finsetSum (Finset.univ : Finset (Fin d → Fin N))
      (f := fun k ε => ∫ x, ((cubeGridCell L N k).indicator 1 x - compactCellBump L N ε k x) ^ 2)
      (a := fun _ => (0 : ℝ))
      fun k _ => tendsto_integral_sq_indicator_sub_trapBump (cubeGridCenter L N k) hh
    simp only [Finset.sum_const_zero] at h0
    exact h0
  set X : ℝ := η ^ 2 * V / (9 * (R ^ 2 / 4) * W + 1) with hXdef
  have hX : 0 < X := by positivity
  obtain ⟨ε, hεδ, hεh, hε0⟩ := (((tendsto_order.1 hδ).2 X hX).and
    (((eventually_lt_nhds (show (0 : ℝ) < L / N / 3 by positivity)).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
  have hε : 0 < ε := hε0
  have h3ε : 3 * ε ≤ L / N := by
    have h : ε < L / N / 3 := hεh
    linarith
  have hδX : compactBumpError (d := d) L N ε < X := hεδ
  have herr2 : R ^ 2 / 4 * ((3 * V⁻¹ * W) * compactBumpError (d := d) L N ε) ≤ η ^ 2 / 3 := by
    have hXe : (9 * (R ^ 2 / 4) * W + 1) * X = η ^ 2 * V := by
      rw [hXdef]
      field_simp
    have h1 : 9 * (R ^ 2 / 4) * W * compactBumpError (d := d) L N ε ≤ η ^ 2 * V := by
      nlinarith [mul_le_mul_of_nonneg_left hδX.le (show 0 ≤ 9 * (R ^ 2 / 4) * W by positivity)]
    calc R ^ 2 / 4 * ((3 * V⁻¹ * W) * compactBumpError (d := d) L N ε)
        = (9 * (R ^ 2 / 4) * W * compactBumpError (d := d) L N ε) * V⁻¹ / 3 := by ring
      _ ≤ (η ^ 2 * V) * V⁻¹ / 3 := by gcongr
      _ = η ^ 2 / 3 := by rw [mul_assoc, mul_inv_cancel₀ hV.ne', mul_one]
  -- the time pieces: term 3 is small for `P` large
  have hG0 : 0 ≤ compactBumpGrad (d := d) L N ε := Finset.sum_nonneg fun k _ =>
    integral_nonneg fun _ => PDE.vecNormSq_nonneg _
  obtain ⟨P, hP⟩ :=
    exists_nat_gt (9 * (R ^ 2 / 4) ^ 2 * Λ ^ 2 * W * compactBumpGrad (d := d) L N ε / (η ^ 2 * V))
  have hPr : (0 : ℝ) < P := lt_of_le_of_lt (by positivity) hP
  set τ : ℝ := R ^ 2 / 4 / P with hτdef
  have hτ : 0 < τ := by positivity
  have hPτ : (P : ℝ) * τ = R ^ 2 / 4 := by
    rw [hτdef]
    field_simp
  have herr3 : R ^ 2 / 4 * ((3 * V⁻¹ * Λ ^ 2 * τ * W) * compactBumpGrad (d := d) L N ε) ≤
      η ^ 2 / 3 := by
    have h1 : 9 * (R ^ 2 / 4) ^ 2 * Λ ^ 2 * W * compactBumpGrad (d := d) L N ε < η ^ 2 * V * P := by
      have h := hP
      rw [div_lt_iff₀ (by positivity)] at h
      linarith
    calc R ^ 2 / 4 * ((3 * V⁻¹ * Λ ^ 2 * τ * W) * compactBumpGrad (d := d) L N ε)
        = (9 * (R ^ 2 / 4) ^ 2 * Λ ^ 2 * W * compactBumpGrad (d := d) L N ε) * V⁻¹ *
            (P : ℝ)⁻¹ / 3 := by
          rw [hτdef]
          ring
      _ ≤ (η ^ 2 * V * P) * V⁻¹ * (P : ℝ)⁻¹ / 3 := by gcongr
      _ = η ^ 2 / 3 := by field_simp
  obtain ⟨-, -, htmT⟩ := compactTimePiece_facts hτ hPτ
  set eqv := Fintype.equivFin ((Fin d → Fin N) × Fin P) with heqv
  refine ⟨Fintype.card ((Fin d → Fin N) × Fin P),
    fun j => compactBlock L N (R ^ 2 / 4) τ (eqv.symm j), V⁻¹ * (Real.sqrt W * Real.sqrt V),
    fun j => (memLp_const (1 : ℝ)).indicator
      ((measurableSet_cubeGridCell L N _).prod measurableSet_Ioc), fun n => ?_⟩
  refine ⟨fun j => compactCoeff (v n).toFun L N ε (R ^ 2 / 4) τ (eqv.symm j), fun j => ?_, ?_⟩
  · -- the bound on the coefficients
    show |compactCoeff (v n).toFun L N ε (R ^ 2 / 4) τ (eqv.symm j)| ≤ _
    generalize eqv.symm j = i
    have : IsFiniteMeasure (volume.restrict (cubeGridCell L N i.1)) :=
      isFiniteMeasure_restrict.mpr (volume_cube_ne_top_center _ _)
    have hsl := memLp_slice_cube_caloricCompact hd hR (v n) (hTI (htmT i.2))
    have hslK := hsl.mono_measure (Measure.restrict_mono (cubeGridCell_subset hL hN0 i.1) le_rfl)
    have hf2 : ∫ x in cubeGridCell L N i.1,
        (v n).toFun (x, -(R ^ 2 / 4) + ((i.2 : ℕ) : ℝ) * τ + τ) ^ 2 ≤ W :=
      (setIntegral_mono_set hsl.integrable_sq (ae_of_all _ fun _ => sq_nonneg _)
        (ae_of_all _ (cubeGridCell_subset hL hN0 i.1))).trans (hslice n _ (htmT i.2))
    have hψK : MemLp (compactCellBump L N ε i.1) 2 (volume.restrict (cubeGridCell L N i.1)) :=
      MemLp.of_bound (trapBump_contDiff _ _ _).continuous.aestronglyMeasurable 1
        (ae_of_all _ fun x => by
          have hb : compactCellBump L N ε i.1 x ∈ Icc (0 : ℝ) 1 :=
            trapBump_mem_Icc (cubeGridCenter L N i.1) hε h3ε x
          rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
          exact hb.2)
    have h2 : ∫ x in cubeGridCell L N i.1, compactCellBump L N ε i.1 x ^ 2 ≤ V := by
      calc ∫ x in cubeGridCell L N i.1, compactCellBump L N ε i.1 x ^ 2
          ≤ ∫ x in cubeGridCell L N i.1, (1 : ℝ) :=
            setIntegral_mono hψK.integrable_sq (integrable_const _) fun x => by
              have hb := trapBump_mem_Icc (cubeGridCenter L N i.1) hε h3ε x
              show compactCellBump L N ε i.1 x ^ 2 ≤ 1
              unfold compactCellBump
              nlinarith [hb.1, hb.2]
        _ = V := by
            rw [setIntegral_const, smul_eq_mul, mul_one]
            exact volume_real_cube_eq_pow _ hh
    have hcs := abs_setIntegral_mul_le hslK hψK
    show |((L / N) ^ d)⁻¹ * ∫ x in cubeGridCell L N i.1,
      (v n).toFun (x, -(R ^ 2 / 4) + ((i.2 : ℕ) : ℝ) * τ + τ) * compactCellBump L N ε i.1 x| ≤ _
    rw [← hVdef, abs_mul, abs_of_pos (inv_pos.2 hV)]
    exact mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul (Real.sqrt_le_sqrt hf2)
      (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (inv_nonneg.2 hV.le)
  · -- the error
    have hsum : (fun z => (v n).toFun z - ∑ j, compactCoeff (v n).toFun L N ε (R ^ 2 / 4) τ
        (eqv.symm j) * compactBlock L N (R ^ 2 / 4) τ (eqv.symm j) z) =
        fun z => (v n).toFun z - ∑ i : (Fin d → Fin N) × Fin P,
          compactCoeff (v n).toFun L N ε (R ^ 2 / 4) τ i * compactBlock L N (R ^ 2 / 4) τ i z :=
      funext fun z => by
        rw [Equiv.sum_comp eqv.symm (fun i => compactCoeff (v n).toFun L N ε (R ^ 2 / 4) τ i *
          compactBlock L N (R ^ 2 / 4) τ i z)]
    rw [hsum]
    have hmemg : MemLp (fun z => (v n).toFun z - ∑ i : (Fin d → Fin N) × Fin P,
        compactCoeff (v n).toFun L N ε (R ^ 2 / 4) τ i * compactBlock L N (R ^ 2 / 4) τ i z) 2
        (volume.restrict (cube (0 : Vec d) L ×ˢ Ioc (-(R ^ 2 / 4)) (0 : ℝ))) :=
      ((v n).memL2.mono_measure (Measure.restrict_mono (prod_mono hcubeU hTI) le_rfl)).sub
        (memLp_finsetSum _ fun i _ => ((memLp_const (1 : ℝ)).indicator
          ((measurableSet_cubeGridCell L N _).prod measurableSet_Ioc)).const_mul _)
    rw [eLpNorm_two_eq_sqrt_integral_sq hmemg]
    have herr := caloricCompact_error hΛ a hR hW hL hT0 (v n) (hv n) hcubeU hTI
      (fun s hs => memLp_slice_cube_caloricCompact hd hR (v n) (hTI hs)) (hslice n)
      (hgradI n) (hgrad n) hN0 hε h3ε hτ hPτ
    rw [← hVdef] at herr
    have e : R ^ 2 / 4 * ((3 * V⁻¹ * W) * compactBumpError (d := d) L N ε +
        (3 * V⁻¹ * Λ ^ 2 * τ * W) * compactBumpGrad (d := d) L N ε) =
        R ^ 2 / 4 * ((3 * V⁻¹ * W) * compactBumpError (d := d) L N ε) +
          R ^ 2 / 4 * ((3 * V⁻¹ * Λ ^ 2 * τ * W) * compactBumpGrad (d := d) L N ε) := by ring
    have htot : ∫ z in cube (0 : Vec d) L ×ˢ Ioc (-(R ^ 2 / 4)) (0 : ℝ),
        ((v n).toFun z - ∑ i : (Fin d → Fin N) × Fin P,
          compactCoeff (v n).toFun L N ε (R ^ 2 / 4) τ i * compactBlock L N (R ^ 2 / 4) τ i z) ^ 2 ≤
        η ^ 2 := by
      linarith
    exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_sqrt htot).trans (Real.sqrt_sq hη.le).le)

/-! ## The compactness theorem -/

/-- **Compactness of caloric functions** (Filled gap; Step 2 of (3.46), AKM 6127-6135, on
cylinders): a sequence of solutions of `∂ₜv = ∇·a∇v` in `Q_R` bounded in `L̲²(Q_R)` has a
subsequence which is Cauchy in `L̲²(Q_{R/(4d)})`. -/
theorem caloricCompact_exists_subseq_cauchy {Λ : ℝ} (hΛ : 1 ≤ Λ) (hd : 0 < d)
    (a : CoefficientField d Λ) {R M : ℝ} (hR : 0 < R)
    (v : ℕ → PDE.ParH1Function (ball (0 : Vec d) R) (Ioc (-R ^ 2) 0))
    (hv : ∀ n, IsParabolicSolution a (ball 0 R) (Ioc (-R ^ 2) 0) (v n) (fun _ => 0))
    (hM : ∀ n, scalarRms volume (parabolicCylinder d R) (v n).toFun ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ η > (0 : ℝ), ∃ N₀ : ℕ, ∀ m ≥ N₀, ∀ l ≥ N₀,
      scalarRms volume (parabolicCylinder d (R / (4 * d)))
        (fun z => (v (φ m)).toFun z - (v (φ l)).toFun z) ≤ η := by
  obtain ⟨C, hC, hbd⟩ := caloricCompact_uniform_bounds (d := d) hΛ hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set VQ := volume.real (parabolicCylinder d R) with hVQdef
  have hVQ : 0 < VQ := volume_real_parabolicCylinder_pos hR
  have hE : ∀ n, ∫ z in parabolicCylinder d R, (v n).toFun z ^ 2 ≤ VQ * M ^ 2 := fun n => by
    have hI0 : 0 ≤ ∫ z in parabolicCylinder d R, (v n).toFun z ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have hA0 : 0 ≤ VQ⁻¹ * ∫ z in parabolicCylinder d R, (v n).toFun z ^ 2 :=
      mul_nonneg (inv_nonneg.2 hVQ.le) hI0
    have hs := hM n
    unfold scalarRms at hs
    rw [setAverage_eq, smul_eq_mul] at hs
    have hsq : VQ⁻¹ * ∫ z in parabolicCylinder d R, (v n).toFun z ^ 2 ≤ M ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
      rwa [Real.sq_sqrt hA0] at h
    calc ∫ z in parabolicCylinder d R, (v n).toFun z ^ 2
        = VQ * (VQ⁻¹ * ∫ z in parabolicCylinder d R, (v n).toFun z ^ 2) := by
          rw [← mul_assoc, mul_inv_cancel₀ hVQ.ne', one_mul]
      _ ≤ VQ * M ^ 2 := mul_le_mul_of_nonneg_left hsq hVQ.le
  set W := C * (R ^ 2)⁻¹ * (VQ * M ^ 2) with hWdef
  have hW : 0 ≤ W := by positivity
  have hle : ∀ n, C * (R ^ 2)⁻¹ * ∫ z in parabolicCylinder d R, (v n).toFun z ^ 2 ≤ W :=
    fun n => mul_le_mul_of_nonneg_left (hE n) (by positivity)
  have happrox := caloricCompact_approx hΛ hd a hR hW v hv
    (fun n s hs => ((hbd a R hR (v n) (hv n)).1 s hs).2.trans (hle n))
    (fun n => (hbd a R hR (v n) (hv n)).2.1)
    (fun n => (hbd a R hR (v n) (hv n)).2.2.trans (hle n))
  set D : Set (Vec d × ℝ) := cube (0 : Vec d) (R / (2 * d)) ×ˢ Ioc (-(R ^ 2 / 4)) 0 with hDdef
  have hDsub : D ⊆ ball (0 : Vec d) R ×ˢ Ioc (-R ^ 2) 0 := prod_mono
    (fun x hx => by
      have h : euclideanNorm (x - 0) < R / 2 := cube_subset_ball_caloricCompact hd hR hx
      show euclideanNorm (x - 0) < R
      linarith)
    (Ioc_subset_Ioc (by linarith [sq_nonneg R]) le_rfl)
  have hf : ∀ n, MemLp (v n).toFun 2 (volume.restrict D) := fun n =>
    (v n).memL2.mono_measure (Measure.restrict_mono hDsub le_rfl)
  obtain ⟨φ, hφ, hcau⟩ := parCompact_exists_subseq_cauchy (μ := volume.restrict D)
    (fun n => (v n).toFun) hf happrox
  refine ⟨φ, hφ, fun η hη => ?_⟩
  set Qs := parabolicCylinder d (R / (4 * d)) with hQsdef
  have hVs : 0 < volume.real Qs := volume_real_parabolicCylinder_pos (by positivity)
  obtain ⟨N₀, hN₀⟩ := hcau (Real.sqrt (volume.real Qs) * η) (by positivity)
  refine ⟨N₀, fun m hm l hl => ?_⟩
  have hQD : Qs ⊆ D := by
    intro z hz
    unfold parabolicCylinder at hQsdef
    rw [hQsdef] at hz
    obtain ⟨hz1, hz2⟩ := hz
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hR4 : R / (4 * d) ≤ R / 4 :=
      div_le_div_of_nonneg_left hR.le (by norm_num) (by linarith)
    have hR40 : 0 < R / (4 * d) := by positivity
    refine ⟨fun i => ?_, ?_, hz2.2⟩
    · have h1 : euclideanNorm (z.1 - 0) < R / (4 * d) := hz1
      rw [sub_zero] at h1
      show |z.1 i - (0 : Vec d) i| < R / (2 * d) / 2
      rw [Pi.zero_apply, sub_zero]
      calc |z.1 i| ≤ euclideanNorm z.1 := coordinate_abs_le_euclideanNorm _ i
        _ < R / (4 * d) := h1
        _ = R / (2 * d) / 2 := by ring
    · have h2 := hz2.1
      have h3 := pow_le_pow_left₀ hR40.le hR4 2
      nlinarith [sq_nonneg R]
  have hdiff : MemLp (fun z => (v (φ m)).toFun z - (v (φ l)).toFun z) 2 (volume.restrict D) :=
    (hf _).sub (hf _)
  have hdiffQ := hdiff.mono_measure (Measure.restrict_mono hQD le_rfl)
  have h1 : eLpNorm (fun z => (v (φ m)).toFun z - (v (φ l)).toFun z) 2 (volume.restrict Qs) ≤
      ENNReal.ofReal (Real.sqrt (volume.real Qs) * η) :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono hQD le_rfl)).trans (hN₀ m hm l hl)
  rw [eLpNorm_two_eq_sqrt_integral_sq hdiffQ,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have hI0 : 0 ≤ ∫ z in Qs, ((v (φ m)).toFun z - (v (φ l)).toFun z) ^ 2 :=
    integral_nonneg fun _ => sq_nonneg _
  have h2 : ∫ z in Qs, ((v (φ m)).toFun z - (v (φ l)).toFun z) ^ 2 ≤
      volume.real Qs * η ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt hI0, mul_pow, Real.sq_sqrt hVs.le] at h
  unfold scalarRms
  rw [setAverage_eq, smul_eq_mul]
  calc Real.sqrt ((volume.real Qs)⁻¹ * ∫ z in Qs, ((v (φ m)).toFun z - (v (φ l)).toFun z) ^ 2)
      ≤ Real.sqrt ((volume.real Qs)⁻¹ * (volume.real Qs * η ^ 2)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hVs.le))
    _ = η := by
        rw [← mul_assoc, inv_mul_cancel₀ hVs.ne', one_mul, Real.sqrt_sq hη.le]

end QSH
