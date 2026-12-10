import QuantitativeStochasticHomogenization.Ch08.Sec04.CompactnessTools
import QuantitativeStochasticHomogenization.Ch08.Sec03.InteriorParabolicCaccioppoli
import QuantitativeStochasticHomogenization.Ch08.Sec01.SliceGradientEstimate
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientEllipticity
import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage
import EllipticRegularity.Parabolic.WeakSliceProof
import EllipticRegularity.Parabolic.LocalMax.RenormalizationPointwise

/-!
# Compactness of caloric functions: the uniform bounds and the slice increments

Filled gap: Step 2 of the proof of (3.46) (AKM 6127-6135, "Weak compactness in H¹ and Rellich's
theorem"), transposed to parabolic cylinders for Theorem 8.12 (AKM 19806-19814), uses a
compactness theorem of Rellich type for caloric functions which the library does not have
(ruling of 10 Dec 08:37Z). Its proof is a discrete Fréchet–Kolmogorov argument (cell averages in
space, slice values in time) with the tools of `CompactnessTools.lean`. This file holds its two
inputs from the equation:

* `caloricCompact_uniform_bounds`, (a): Lemma 8.1 on `Q_R` bounds every slice
  `∫_{□} v(s)²`, `s ∈ (-R²/4, 0]`, and `∫_{□ × (-R²/4, 0]} |∇v|²` by `C R⁻² ∫_{Q_R} v²`, on the cube
  `□ = □_{R/(2d)}(0) ⊆ B_{R/2}`;
* `caloricCompact_slicePairing_sq_le`, (b): the weak slice identity and the Cauchy–Schwarz
  inequality bound the increment in time of the pairing `∫ v(t) ζ` of a caloric function with a
  `C¹` bump `ζ` supported in `K`:
  `(∫ v(t)ζ - ∫ v(s)ζ)² ≤ Λ² (t - s) ∫_K |∇ζ|² ∫_{K × (s,t]} |∇v|²`.

The compactness theorem lives on `Q_{R/(4d)} ⊆ □ × (-R²/4, 0]`, not on `Q_{R/2}` as in the print;
this is a change of constant only, immaterial after the diagonal argument over `r_j → ∞` of
Step 2 (lead decision Q-b).
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Two elementary facts -/

/-- The Cauchy–Schwarz inequality for integrals, on a general measure space. -/
private theorem sq_integral_mul_le_q32n9c {X : Type*} [MeasurableSpace X] {ν : Measure X}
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

/-- The cube `□_{R/(2d)}(0)` lies in the ball `B_{R/2}`. -/
theorem cube_subset_ball_caloricCompact (hd : 0 < d) {R : ℝ} (hR : 0 < R) :
    cube (0 : Vec d) (R / (2 * d)) ⊆ ball 0 (R / 2) := by
  intro x hx
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hxi : ∀ i, |x i| ≤ R / (2 * d) / 2 := fun i => by
    have h : |x i - (0 : Vec d) i| < R / (2 * d) / 2 := hx i
    simp only [Pi.zero_apply, sub_zero] at h
    exact h.le
  show euclideanNorm (x - 0) < R / 2
  rw [sub_zero]
  calc euclideanNorm x ≤ ∑ j, |x j| := euclideanNorm_le_sum_abs_apply x
    _ ≤ ∑ _j : Fin d, R / (2 * d) / 2 := Finset.sum_le_sum fun j _ => hxi j
    _ = R / 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
    _ < R / 2 := by linarith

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
  have hcube : MeasurableSet (cube (0 : Vec d) (R / (2 * d))) := measurableSet_cube_q32n9c _ _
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
  have hcs := sq_integral_mul_le_q32n9c hm₁ hm₂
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

end QSH
