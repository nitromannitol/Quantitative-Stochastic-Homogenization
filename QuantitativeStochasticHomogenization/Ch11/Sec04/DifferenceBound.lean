import QuantitativeStochasticHomogenization.Ch01.Sec04.HatNegativeSobolev

/-!
# The `L²` bound of a difference quotient of a Sobolev function

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.4, proof of (11.75).

For `u ∈ H¹(U)` with weak gradient `g`, an open set `V` and a vector `h` with `x + s h ∈ U` for
all `x ∈ V` and `s ∈ [0, 1]`, almost every `x ∈ V` satisfies
`u (x + h) - u x = ∫₀¹ h · g (x + s h) ds`. This is proved by testing against smooth functions
supported in `V`, with Fubini on `V × (0, 1]` and the weak derivative applied to the translated
test function `φ (· - s h)`. The Cauchy–Schwarz and Jensen inequalities and the invariance of
Lebesgue measure under translation then give

`∫_V (u (x + h) - u x - h · q)² dx ≤ |h|² ∫_U |g - q|²`,

`integral_sq_sub_comp_add_le`, for `U` of finite measure.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-- If `f` is integrable on `U` and `A + [0,1] h ⊆ U`, then `(x, s) ↦ f (x + s h)` is integrable on
`A × (0, 1]`. -/
private theorem integrable_comp_add_smul_prod {U A : Set (Vec d)} (h : Vec d)
    (hAU : ∀ x ∈ A, ∀ s ∈ Icc (0 : ℝ) 1, x + s • h ∈ U) {f : Vec d → ℝ} (hf : Measurable f)
    (hfU : IntegrableOn f U) :
    Integrable (fun z : Vec d × ℝ => f (z.1 + z.2 • h))
      ((volume.restrict A).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  have hmeas : Measurable fun z : Vec d × ℝ => f (z.1 + z.2 • h) :=
    hf.comp (measurable_fst.add (measurable_snd.smul_const h))
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod_symm _ hmeas.enorm.aemeasurable]
  have hbound : ∀ s ∈ Ioc (0 : ℝ) 1,
      ∫⁻ x in A, ‖f (x + s • h)‖ₑ ≤ ∫⁻ x in U, ‖f x‖ₑ := by
    intro s hs
    have hmp : MeasurePreserving (fun x : Vec d => x + s • h) volume volume :=
      measurePreserving_add_right volume (s • h)
    have hemb : MeasurableEmbedding (fun x : Vec d => x + s • h) :=
      (MeasurableEquiv.addRight (s • h)).measurableEmbedding
    calc ∫⁻ x in A, ‖f (x + s • h)‖ₑ
        ≤ ∫⁻ x in (fun x : Vec d => x + s • h) ⁻¹' U, ‖f (x + s • h)‖ₑ :=
          lintegral_mono_set (fun x hx => hAU x hx s ⟨hs.1.le, hs.2⟩)
      _ = ∫⁻ x in U, ‖f x‖ₑ :=
          hmp.setLIntegral_comp_preimage_emb hemb (fun x => ‖f x‖ₑ) U
  calc ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x in A, ‖f (x + s • h)‖ₑ
      ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ x in U, ‖f x‖ₑ :=
        setLIntegral_mono' measurableSet_Ioc hbound
    _ < ⊤ := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact ENNReal.mul_lt_top hfU.2 (by simp)

/-- The directional derivative `∂_h φ = ∑ᵢ hᵢ ∂ᵢ φ`. -/
private theorem fderiv_apply_eq_sum_mul_coordinateDerivative (φ : Vec d → ℝ) (x h : Vec d) :
    fderiv ℝ φ x h = ∑ i, h i * coordinateDerivative i φ x := by
  conv_lhs => rw [← Finset.univ_sum_single h]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : Pi.single i (h i) = h i • unitVector i := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [unitVector]
    · simp [unitVector, hj]
  rw [e, map_smul, smul_eq_mul]
  rfl

/-- Translating a test function of `V` by `s h` gives a test function of `U`. -/
private theorem isSpatialTest_comp_sub_smul {U V : Set (Vec d)} (h : Vec d)
    (hVU : ∀ x ∈ V, ∀ s ∈ Icc (0 : ℝ) 1, x + s • h ∈ U) {φ : Vec d → ℝ}
    (hφ : IsSpatialTest V φ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsSpatialTest U (fun y => φ (y - s • h)) := by
  refine ⟨hφ.1.comp (contDiff_id.sub contDiff_const),
    hφ.2.1.comp_homeomorph (Homeomorph.subRight (s • h)), fun y hy => ?_⟩
  have h1 := tsupport_comp_eq_preimage φ (Homeomorph.subRight (s • h))
  have h2 : y ∈ tsupport (φ ∘ Homeomorph.subRight (s • h)) := hy
  rw [h1] at h2
  have h3 := hVU _ (hφ.2.2 h2) s hs
  simpa using h3

private theorem coordinateDerivative_comp_sub (i : Fin d) (φ : Vec d → ℝ) (c y : Vec d) :
    coordinateDerivative i (fun x => φ (x - c)) y = coordinateDerivative i φ (y - c) := by
  unfold coordinateDerivative
  rw [fderiv_comp_sub]

/-- The fundamental theorem of calculus along the segment from `y` to `y - h`. -/
private theorem comp_sub_sub_eq_intervalIntegral {φ : Vec d → ℝ} (hφ : ContDiff ℝ 1 φ)
    (y h : Vec d) :
    φ (y - h) - φ y = ∫ s in (0 : ℝ)..1, -fderiv ℝ φ (y - s • h) h := by
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => φ (y - s • h)) (-fderiv ℝ φ (y - s • h) h) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => y - s • h) (-h) s := by
      simpa using ((hasDerivAt_id s).smul_const h).const_sub y
    have h2 : HasFDerivAt φ (fderiv ℝ φ (y - s • h)) (y - s • h) :=
      ((hφ.differentiable one_ne_zero) _).hasFDerivAt
    have := h2.comp_hasDerivAt s h1
    rw [map_neg] at this
    exact this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp
  · apply Continuous.intervalIntegrable
    exact (((hφ.continuous_fderiv one_ne_zero).comp
      (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply
        continuous_const).neg

/-- The weak equations of `H¹(U)` in the direction `h`. -/
private theorem integral_mul_fderiv_eq {U : Set (Vec d)} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hu1 : IntegrableOn u U) (hg1 : ∀ i, IntegrableOn (fun x => g x i) U)
    (hw : ∀ (i : Fin d) (ψ : Vec d → ℝ), IsSpatialTest U ψ →
      ∫ x in U, u x * coordinateDerivative i ψ x = -∫ x in U, g x i * ψ x)
    {ψ : Vec d → ℝ} (hψ : IsSpatialTest U ψ) (h : Vec d) :
    ∫ x in U, u x * fderiv ℝ ψ x h = -∫ x in U, dot h (g x) * ψ x := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.1.of_le (by exact_mod_cast le_top)
  have hfc : Continuous (fderiv ℝ ψ) := hψ1.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hfc.bounded_above_of_compact_support (hψ.2.1.fderiv (𝕜 := ℝ))
  obtain ⟨C', hC'⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2.1
  have hint1 : ∀ i, Integrable (fun x => u x * coordinateDerivative i ψ x) (volume.restrict U) := by
    intro i
    refine hu1.mul_bdd (c := C * ‖unitVector i‖) ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (hfc.clm_apply continuous_const).aestronglyMeasurable
    · calc ‖coordinateDerivative i ψ x‖ ≤ ‖fderiv ℝ ψ x‖ * ‖unitVector i‖ :=
            (fderiv ℝ ψ x).le_opNorm _
        _ ≤ C * ‖unitVector i‖ := by gcongr; exact hC x
  have hint2 : ∀ i, Integrable (fun x => g x i * ψ x) (volume.restrict U) := fun i =>
    (hg1 i).mul_bdd hψ.1.continuous.aestronglyMeasurable (Filter.Eventually.of_forall hC')
  have e1 : ∀ x, u x * fderiv ℝ ψ x h =
      ∑ i, h i * (u x * coordinateDerivative i ψ x) := fun x => by
    rw [fderiv_apply_eq_sum_mul_coordinateDerivative, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∀ x, dot h (g x) * ψ x = ∑ i, h i * (g x i * ψ x) := fun x => by
    rw [dot, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e1, e2]
  rw [integral_finsetSum _ (fun i _ => (hint1 i).const_mul (h i)),
    integral_finsetSum _ (fun i _ => (hint2 i).const_mul (h i)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul, hw i ψ hψ, mul_neg]

/-- Change of variables for an integral against a test function supported in `V`, where `V + c ⊆ U`.
-/
private theorem setIntegral_mul_comp_add_eq {U V : Set (Vec d)} {φ : Vec d → ℝ}
    (hφ : tsupport φ ⊆ V)
    (c : Vec d) (hc : ∀ x ∈ V, x + c ∈ U) (F : Vec d → ℝ) :
    ∫ x in V, φ x * F (x + c) = ∫ y in U, φ (y - c) * F y := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ h)), zero_mul])]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport (f := φ) (x := y - c) (fun h => hy (by
      simpa using hc _ (hφ h))), zero_mul])]
  rw [← integral_add_right_eq_self (μ := (volume : Measure (Vec d))) (fun y => φ (y - c) * F y) c]
  simp only [add_sub_cancel_right]

/-- Measurability of the pairing `x ↦ dot h (g x)`. -/
private theorem measurable_dot_comp {g : Vec d → Vec d} (hg : Measurable g) (h : Vec d) :
    Measurable fun x => dot h (g x) :=
  Finset.measurable_sum _ fun i _ => (measurable_const.mul ((measurable_pi_apply i).comp hg))

/-- Testing the increment `u (· + h) - u` against a smooth function supported in `V`. -/
private theorem setIntegral_mul_sub_comp_add_eq {U V : Set (Vec d)} (h : Vec d)
    (hVU : ∀ x ∈ V, ∀ s ∈ Icc (0 : ℝ) 1, x + s • h ∈ U)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hgm : Measurable g)
    (hu1 : IntegrableOn u U) (hg1 : ∀ i, IntegrableOn (fun x => g x i) U)
    (hw : ∀ (i : Fin d) (ψ : Vec d → ℝ), IsSpatialTest U ψ →
      ∫ x in U, u x * coordinateDerivative i ψ x = -∫ x in U, g x i * ψ x)
    {φ : Vec d → ℝ} (hφ : IsSpatialTest V φ) :
    ∫ x in V, φ x * (u (x + h) - u x) =
      ∫ x in V, φ x * ∫ s in Ioc (0 : ℝ) 1, dot h (g (x + s • h)) := by
  have hIcc : ∀ s ∈ Ioc (0 : ℝ) 1, s ∈ Icc (0 : ℝ) 1 := fun s hs => ⟨hs.1.le, hs.2⟩
  have hVU0 : ∀ x ∈ V, x + (0 : Vec d) ∈ U := fun x hx => by
    simpa using hVU x hx 0 ⟨le_rfl, zero_le_one⟩
  have hVU1 : ∀ x ∈ V, x + h ∈ U := fun x hx => by
    simpa using hVU x hx 1 ⟨zero_le_one, le_rfl⟩
  have hVsub : V ⊆ U := fun x hx => by simpa using hVU0 x hx
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by exact_mod_cast le_top)
  have hφc : Continuous φ := hφ.1.continuous
  obtain ⟨Cφ, hCφ⟩ := hφc.bounded_above_of_compact_support hφ.2.1
  obtain ⟨Cd, hCd⟩ := (hφ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hφ.2.1.fderiv (𝕜 := ℝ))
  have hφsh : ∀ c : Vec d, Continuous fun y => φ (y - c) := fun c =>
    hφc.comp (continuous_id.sub continuous_const)
  have hIU : ∀ c : Vec d, Integrable (fun y => φ (y - c) * u y) (volume.restrict U) := fun c =>
    Integrable.bdd_mul hu1 (hφsh c).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hCφ _)
  -- translation of `u`
  have hmpe : MeasurePreserving (fun x : Vec d => x + h) volume volume :=
    measurePreserving_add_right volume h
  have hembe : MeasurableEmbedding (fun x : Vec d => x + h) :=
    (MeasurableEquiv.addRight h).measurableEmbedding
  have hu1' : IntegrableOn (fun x => u (x + h)) ((fun x : Vec d => x + h) ⁻¹' U) :=
    (hmpe.integrableOn_comp_preimage hembe).2 hu1
  have hVpre : V ⊆ (fun x : Vec d => x + h) ⁻¹' U := fun x hx => hVU1 x hx
  have i1 : Integrable (fun x => φ x * u (x + h)) (volume.restrict V) :=
    Integrable.bdd_mul (hu1'.mono_set hVpre) hφc.aestronglyMeasurable
      (Filter.Eventually.of_forall hCφ)
  have i0 : Integrable (fun x => φ x * u x) (volume.restrict V) :=
    Integrable.bdd_mul (hu1.mono_set hVsub) hφc.aestronglyMeasurable
      (Filter.Eventually.of_forall hCφ)
  have t1 := setIntegral_mul_comp_add_eq hφ.2.2 h hVU1 u
  have t0 := setIntegral_mul_comp_add_eq hφ.2.2 0 hVU0 u
  simp only [add_zero, sub_zero] at t0
  simp only [mul_sub]
  rw [integral_sub i1 i0, t1, t0, ← integral_sub (hIU h) (by simpa using hIU 0)]
  have hFTC : ∀ y, φ (y - h) * u y - φ y * u y =
      ∫ s in Ioc (0 : ℝ) 1, u y * (-fderiv ℝ φ (y - s • h) h) := by
    intro y
    have h1 := comp_sub_sub_eq_intervalIntegral hφ1 y h
    rw [intervalIntegral.integral_of_le zero_le_one] at h1
    rw [← sub_mul, h1, ← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun s => mul_comm _ _)
  have hE : Integrable (Function.uncurry fun (y : Vec d) (s : ℝ) =>
      u y * (-fderiv ℝ φ (y - s • h) h))
      ((volume.restrict U).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hcont : Continuous fun z : Vec d × ℝ => -fderiv ℝ φ (z.1 - z.2 • h) h :=
      (((hφ1.continuous_fderiv one_ne_zero).comp
        (continuous_fst.sub (continuous_snd.smul continuous_const))).clm_apply
          continuous_const).neg
    refine Integrable.mul_bdd (g := fun z : Vec d × ℝ => -fderiv ℝ φ (z.1 - z.2 • h) h)
      (Integrable.comp_fst hu1 _) (c := Cd * ‖h‖) hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_neg]
    calc ‖fderiv ℝ φ (z.1 - z.2 • h) h‖ ≤ ‖fderiv ℝ φ (z.1 - z.2 • h)‖ * ‖h‖ :=
          (fderiv ℝ φ _).le_opNorm _
      _ ≤ Cd * ‖h‖ := by gcongr; exact hCd _
  have hs : ∀ s ∈ Ioc (0 : ℝ) 1, ∫ y in U, u y * (-fderiv ℝ φ (y - s • h) h) =
      ∫ x in V, φ x * dot h (g (x + s • h)) := by
    intro s hs
    have hsI := hIcc s hs
    have hψ := isSpatialTest_comp_sub_smul h hVU hφ hsI
    have e := integral_mul_fderiv_eq hu1 hg1 hw hψ h
    have hder : ∀ y, fderiv ℝ (fun y => φ (y - s • h)) y = fderiv ℝ φ (y - s • h) :=
      fun y => fderiv_comp_sub _
    simp only [hder] at e
    have e2 := setIntegral_mul_comp_add_eq hφ.2.2 (s • h) (fun x hx => hVU x hx s hsI)
      (fun y => dot h (g y))
    simp only [mul_neg, integral_neg, e, neg_neg]
    rw [e2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)
  have hdot : IntegrableOn (fun y => dot h (g y)) U :=
    integrable_finsetSum _ fun i _ => (hg1 i).const_mul (h i)
  have hG := integrable_comp_add_smul_prod h hVU (measurable_dot_comp hgm h) hdot
  have hGφ : Integrable (Function.uncurry fun (x : Vec d) (s : ℝ) =>
      φ x * dot h (g (x + s • h)))
      ((volume.restrict V).prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    Integrable.bdd_mul hG (hφc.comp continuous_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hCφ _)
  calc ∫ y in U, (φ (y - h) * u y - φ y * u y)
      = ∫ y in U, ∫ s in Ioc (0 : ℝ) 1, u y * (-fderiv ℝ φ (y - s • h) h) :=
        integral_congr_ae (Filter.Eventually.of_forall hFTC)
    _ = ∫ s in Ioc (0 : ℝ) 1, ∫ y in U, u y * (-fderiv ℝ φ (y - s • h) h) :=
        integral_integral_swap hE
    _ = ∫ s in Ioc (0 : ℝ) 1, ∫ x in V, φ x * dot h (g (x + s • h)) :=
        setIntegral_congr_fun measurableSet_Ioc hs
    _ = ∫ x in V, ∫ s in Ioc (0 : ℝ) 1, φ x * dot h (g (x + s • h)) :=
        (integral_integral_swap hGφ).symm
    _ = ∫ x in V, φ x * ∫ s in Ioc (0 : ℝ) 1, dot h (g (x + s • h)) :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => integral_const_mul _ _)

/-- Translating an integrable function. -/
private theorem integrableOn_comp_add {U V : Set (Vec d)} {u : Vec d → ℝ} (hu : IntegrableOn u U)
    (c : Vec d) (hc : ∀ x ∈ V, x + c ∈ U) : IntegrableOn (fun x => u (x + c)) V :=
  ((measurePreserving_add_right volume c).integrableOn_comp_preimage
    (MeasurableEquiv.addRight c).measurableEmbedding).2 hu |>.mono_set fun x hx => hc x hx

/-- **The increment of `u` is the integral of its gradient along the segment**, almost everywhere
in `V`. -/
private theorem ae_sub_comp_add_eq_integral {U V : Set (Vec d)} (hV : IsOpen V) (h : Vec d)
    (hVU : ∀ x ∈ V, ∀ s ∈ Icc (0 : ℝ) 1, x + s • h ∈ U)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hgm : Measurable g)
    (hu1 : IntegrableOn u U) (hg1 : ∀ i, IntegrableOn (fun x => g x i) U)
    (hw : ∀ (i : Fin d) (ψ : Vec d → ℝ), IsSpatialTest U ψ →
      ∫ x in U, u x * coordinateDerivative i ψ x = -∫ x in U, g x i * ψ x) :
    ∀ᵐ x, x ∈ V → u (x + h) - u x = ∫ s in Ioc (0 : ℝ) 1, dot h (g (x + s • h)) := by
  have hVU0 : ∀ x ∈ V, x + (0 : Vec d) ∈ U := fun x hx => by
    simpa using hVU x hx 0 ⟨le_rfl, zero_le_one⟩
  have hVU1 : ∀ x ∈ V, x + h ∈ U := fun x hx => by
    simpa using hVU x hx 1 ⟨zero_le_one, le_rfl⟩
  have hVsub : V ⊆ U := fun x hx => by simpa using hVU0 x hx
  have hdot : IntegrableOn (fun y => dot h (g y)) U :=
    integrable_finsetSum _ fun i _ => (hg1 i).const_mul (h i)
  have hG := integrable_comp_add_smul_prod h hVU (measurable_dot_comp hgm h) hdot
  have hwV : IntegrableOn (fun x => ∫ s in Ioc (0 : ℝ) 1, dot h (g (x + s • h))) V :=
    hG.integral_prod_left
  have hu1V : IntegrableOn (fun x => u (x + h)) V := integrableOn_comp_add hu1 h hVU1
  have hf : IntegrableOn (fun x => u (x + h) - u x -
      ∫ s in Ioc (0 : ℝ) 1, dot h (g (x + s • h))) V :=
    (hu1V.sub (hu1.mono_set hVsub)).sub hwV
  have key := hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    hf.locallyIntegrableOn (fun φ hφ hφc hφV => by
      have hφt : IsSpatialTest V φ := ⟨hφ, hφc, hφV⟩
      have hφc' : Continuous φ := hφ.continuous
      obtain ⟨Cφ, hCφ⟩ := hφc'.bounded_above_of_compact_support hφc
      have e := setIntegral_mul_sub_comp_add_eq h hVU hgm hu1 hg1 hw hφt
      have i1 : Integrable (fun x => φ x * (u (x + h) - u x)) (volume.restrict V) :=
        Integrable.bdd_mul (hu1V.sub (hu1.mono_set hVsub)) hφc'.aestronglyMeasurable
          (Filter.Eventually.of_forall hCφ)
      have i2 : Integrable (fun x => φ x * ∫ s in Ioc (0 : ℝ) 1, dot h (g (x + s • h)))
          (volume.restrict V) :=
        Integrable.bdd_mul hwV hφc'.aestronglyMeasurable (Filter.Eventually.of_forall hCφ)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V) (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφV h)), zero_smul])]
      calc ∫ x in V, φ x • (u (x + h) - u x - ∫ s in Ioc (0 : ℝ) 1, dot h (g (x + s • h)))
          = ∫ x in V, (φ x * (u (x + h) - u x) -
              φ x * ∫ s in Ioc (0 : ℝ) 1, dot h (g (x + s • h))) :=
            integral_congr_ae (Filter.Eventually.of_forall fun x => by
              simp only [smul_eq_mul]; ring)
        _ = 0 := by rw [integral_sub i1 i2, e, sub_self])
  filter_upwards [key] with x hx hxV
  exact sub_eq_zero.mp (hx hxV)

/-- The Cauchy–Schwarz inequality for `dot`. -/
private theorem dot_sq_le_euclideanSq_mul (x y : Vec d) :
    dot x y ^ 2 ≤ euclideanSq x * euclideanSq y := by
  simpa [dot, euclideanSq, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

private theorem euclideanSq_nonneg' (x : Vec d) : 0 ≤ euclideanSq x := by
  unfold euclideanSq dot
  exact
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private theorem dot_sub_right (x y z : Vec d) : dot x (y - z) = dot x y - dot x z := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

/-- Jensen's inequality `(∫ F)² ≤ ∫ F²` for a probability measure. -/
private theorem sq_integral_le_integral_sq' {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {F : X → ℝ} (hF : Integrable F ν)
    (hF2 : Integrable (fun s => F s ^ 2) ν) : (∫ s, F s ∂ν) ^ 2 ≤ ∫ s, F s ^ 2 ∂ν :=
  (Even.convexOn_pow even_two).map_integral_le (continuousOn_id.pow 2) isClosed_univ
    (Filter.Eventually.of_forall fun _ => mem_univ _) hF hF2

private theorem measurable_euclideanSq_sub {g : Vec d → Vec d} (hg : Measurable g) (q : Vec d) :
    Measurable fun x => euclideanSq (g x - q) := by
  unfold euclideanSq dot
  fun_prop

/-- The difference bound for measurable representatives. -/
private theorem integrableOn_and_integral_sq_sub_comp_add_le {U V : Set (Vec d)} (hV : IsOpen V)
    (h : Vec d) (hVU : ∀ x ∈ V, ∀ s ∈ Icc (0 : ℝ) 1, x + s • h ∈ U)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hum : Measurable u) (hgm : Measurable g)
    (hu1 : IntegrableOn u U) (hg1 : ∀ i, IntegrableOn (fun x => g x i) U) (q : Vec d)
    (hE0 : IntegrableOn (fun x => euclideanSq (g x - q)) U)
    (hw : ∀ (i : Fin d) (ψ : Vec d → ℝ), IsSpatialTest U ψ →
      ∫ x in U, u x * coordinateDerivative i ψ x = -∫ x in U, g x i * ψ x) :
    IntegrableOn (fun x => (u (x + h) - u x - dot h q) ^ 2) V ∧
      ∫ x in V, (u (x + h) - u x - dot h q) ^ 2 ≤
        euclideanSq h * ∫ x in U, euclideanSq (g x - q) := by
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  have hVU0 : ∀ x ∈ V, x + (0 : Vec d) ∈ U := fun x hx => by
    simpa using hVU x hx 0 ⟨le_rfl, zero_le_one⟩
  have hVsub : V ⊆ U := fun x hx => by simpa using hVU0 x hx
  have hdot : IntegrableOn (fun y => dot h (g y)) U :=
    integrable_finsetSum _ fun i _ => (hg1 i).const_mul (h i)
  have hG := integrable_comp_add_smul_prod h hVU (measurable_dot_comp hgm h) hdot
  have hE : Integrable (Function.uncurry fun (x : Vec d) (s : ℝ) =>
      euclideanSq (g (x + s • h) - q))
      ((volume.restrict V).prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    integrable_comp_add_smul_prod h hVU (measurable_euclideanSq_sub hgm q) hE0
  have hid := ae_sub_comp_add_eq_integral hV h hVU hgm hu1 hg1 hw
  have hall : ∀ᵐ x ∂(volume.restrict V), (u (x + h) - u x - dot h q) ^ 2 ≤
      euclideanSq h * ∫ s in Ioc (0 : ℝ) 1, euclideanSq (g (x + s • h) - q) := by
    filter_upwards [ae_restrict_mem hV.measurableSet,
      (ae_restrict_iff' hV.measurableSet).2 hid, hG.prod_right_ae, hE.prod_right_ae]
      with x _ hx hGx hEx
    have hFint : Integrable (fun s => dot h (g (x + s • h)) - dot h q)
        (volume.restrict (Ioc (0 : ℝ) 1)) := hGx.sub (integrable_const _)
    have hdiff : u (x + h) - u x - dot h q =
        ∫ s in Ioc (0 : ℝ) 1, (dot h (g (x + s • h)) - dot h q) := by
      rw [hx, integral_sub hGx (integrable_const _)]
      simp
    have hpt : ∀ s : ℝ, (dot h (g (x + s • h)) - dot h q) ^ 2 ≤
        euclideanSq h * euclideanSq (g (x + s • h) - q) := fun s => by
      rw [← dot_sub_right]
      exact dot_sq_le_euclideanSq_mul _ _
    have hFm : Measurable fun s : ℝ => dot h (g (x + s • h)) - dot h q :=
      ((measurable_dot_comp hgm h).comp
        (measurable_const.add (measurable_id.smul_const h))).sub_const _
    have hF2 : Integrable (fun s => (dot h (g (x + s • h)) - dot h q) ^ 2)
        (volume.restrict (Ioc (0 : ℝ) 1)) :=
      Integrable.mono' (hEx.const_mul (euclideanSq h)) (hFm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun s => by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact hpt s)
    rw [hdiff]
    calc (∫ s in Ioc (0 : ℝ) 1, (dot h (g (x + s • h)) - dot h q)) ^ 2
        ≤ ∫ s in Ioc (0 : ℝ) 1, (dot h (g (x + s • h)) - dot h q) ^ 2 :=
          sq_integral_le_integral_sq' hFint hF2
      _ ≤ ∫ s in Ioc (0 : ℝ) 1, euclideanSq h * euclideanSq (g (x + s • h) - q) :=
          integral_mono hF2 (hEx.const_mul _) hpt
      _ = _ := integral_const_mul _ _
  have hB : Integrable (fun x => euclideanSq h *
      ∫ s in Ioc (0 : ℝ) 1, euclideanSq (g (x + s • h) - q)) (volume.restrict V) :=
    hE.integral_prod_left.const_mul _
  have hLm : Measurable fun x => (u (x + h) - u x - dot h q) ^ 2 :=
    ((((hum.comp (measurable_id.add_const h)).sub hum).sub_const _).pow_const 2)
  have hint : IntegrableOn (fun x => (u (x + h) - u x - dot h q) ^ 2) V :=
    Integrable.mono' hB hLm.aestronglyMeasurable
      (hall.mono fun x hx => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hx)
  refine ⟨hint, ?_⟩
  have hmono : ∫ x in V, (u (x + h) - u x - dot h q) ^ 2 ≤
      ∫ x in V, euclideanSq h * ∫ s in Ioc (0 : ℝ) 1, euclideanSq (g (x + s • h) - q) :=
    integral_mono_ae hint hB hall
  refine hmono.trans ?_
  rw [integral_const_mul, integral_integral_swap hE]
  refine mul_le_mul_of_nonneg_left ?_ (euclideanSq_nonneg' h)
  have hs : ∀ s ∈ Ioc (0 : ℝ) 1, ∫ x in V, euclideanSq (g (x + s • h) - q) ≤
      ∫ y in U, euclideanSq (g y - q) := by
    intro s hs
    have hmp : MeasurePreserving (fun x : Vec d => x + s • h) volume volume :=
      measurePreserving_add_right volume (s • h)
    have hemb : MeasurableEmbedding (fun x : Vec d => x + s • h) :=
      (MeasurableEquiv.addRight (s • h)).measurableEmbedding
    have hI : IntegrableOn (fun x => euclideanSq (g (x + s • h) - q))
        ((fun x : Vec d => x + s • h) ⁻¹' U) :=
      (hmp.integrableOn_comp_preimage hemb).2 hE0
    calc ∫ x in V, euclideanSq (g (x + s • h) - q)
        ≤ ∫ x in (fun x : Vec d => x + s • h) ⁻¹' U, euclideanSq (g (x + s • h) - q) :=
          setIntegral_mono_set hI (Filter.Eventually.of_forall fun x => euclideanSq_nonneg' _)
            (Filter.Eventually.of_forall fun x hx => hVU x hx s ⟨hs.1.le, hs.2⟩)
      _ = ∫ y in U, euclideanSq (g y - q) :=
          hmp.setIntegral_preimage_emb hemb (fun y => euclideanSq (g y - q)) U
  calc ∫ s in Ioc (0 : ℝ) 1, ∫ x in V, euclideanSq (g (x + s • h) - q)
      ≤ ∫ s in Ioc (0 : ℝ) 1, ∫ y in U, euclideanSq (g y - q) :=
        integral_mono_ae hE.integral_prod_right (integrable_const _)
          ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall hs))
    _ = ∫ y in U, euclideanSq (g y - q) := by simp

/-- **Difference bound** of Armstrong–Kuusi–Mourrat, proof of (11.75): for `u ∈ H¹(U)` with weak
gradient `g` and a vector `h` with `V + [0,1] h ⊆ U`, the function `u (· + h) - u - h · q` is
square integrable on `V` and its squared `L²(V)` norm is at most `|h|²` times the squared
`L²(U)` norm of `g - q`. -/
theorem integral_sq_sub_comp_add_le {U V : Set (Vec d)} (_hU : IsOpen U) (hV : IsOpen V)
    (hUfin : volume U < ⊤) (h : Vec d) (hVU : ∀ x ∈ V, ∀ s ∈ Icc (0 : ℝ) 1, x + s • h ∈ U)
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : H1 U u g) (q : Vec d) :
    IntegrableOn (fun x => (u (x + h) - u x - dot h q) ^ 2) V ∧
      ∫ x in V, (u (x + h) - u x - dot h q) ^ 2 ≤
        euclideanSq h * ∫ x in U, euclideanSq (g x - q) := by
  obtain ⟨hu2, hg2, hweak⟩ := hu
  have : IsFiniteMeasure (volume.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact hUfin⟩
  have hVsub : V ⊆ U := fun x hx => by simpa using hVU x hx 0 ⟨le_rfl, zero_le_one⟩
  set u' : Vec d → ℝ := hu2.aestronglyMeasurable.mk u with hu'
  set g' : Vec d → Vec d := hg2.aestronglyMeasurable.mk g with hg'
  have hum : Measurable u' := hu2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgm : Measurable g' := hg2.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have heu : u =ᵐ[volume.restrict U] u' := hu2.aestronglyMeasurable.ae_eq_mk
  have heg : g =ᵐ[volume.restrict U] g' := hg2.aestronglyMeasurable.ae_eq_mk
  have hu2' : MemLp u' 2 (volume.restrict U) := hu2.ae_eq heu
  have hg2' : MemLp g' 2 (volume.restrict U) := hg2.ae_eq heg
  have hu1 : IntegrableOn u' U := hu2'.integrable one_le_two
  have hg1 : ∀ i, IntegrableOn (fun x => g' x i) U := fun i =>
    (hg2'.integrable one_le_two).eval i
  have hE0 : IntegrableOn (fun x => euclideanSq (g' x - q)) U := by
    have hi : ∀ i, Integrable (fun x => (g' x i - q i) ^ 2) (volume.restrict U) := fun i => by
      have h1 : MemLp (fun x => g' x i) 2 (volume.restrict U) :=
        hg2'.of_le ((measurable_pi_apply i).comp hgm).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => norm_le_pi_norm (g' x) i)
      exact (h1.sub (memLp_const (q i))).integrable_sq
    have := integrable_finsetSum (Finset.univ : Finset (Fin d)) fun i _ => hi i
    change Integrable (fun x => euclideanSq (g' x - q)) (volume.restrict U)
    simpa [euclideanSq, dot, sq] using this
  have hw : ∀ (i : Fin d) (ψ : Vec d → ℝ), IsSpatialTest U ψ →
      ∫ x in U, u' x * coordinateDerivative i ψ x = -∫ x in U, g' x i * ψ x := by
    intro i ψ hψ
    have e := (hweak i).2.2 ψ hψ
    have e1 : ∫ x in U, u' x * coordinateDerivative i ψ x =
        ∫ x in U, u x * coordinateDerivative i ψ x :=
      integral_congr_ae (heu.mono fun x hx => by simp only [hx])
    have e2 : ∫ x in U, g' x i * ψ x = ∫ x in U, g x i * ψ x :=
      integral_congr_ae (heg.mono fun x hx => by simp only [hx])
    rw [e1, e2]
    exact e
  obtain ⟨hint, hle⟩ := integrableOn_and_integral_sq_sub_comp_add_le hV h hVU hum hgm hu1
    hg1 q hE0 hw
  have hmp : MeasurePreserving (fun x : Vec d => x + h) volume volume :=
    measurePreserving_add_right volume h
  have hemb : MeasurableEmbedding (fun x : Vec d => x + h) :=
    (MeasurableEquiv.addRight h).measurableEmbedding
  have hshift : (fun x => u (x + h)) =ᵐ[volume.restrict V] fun x => u' (x + h) := by
    have := (hmp.restrict_preimage_emb hemb U).quasiMeasurePreserving.ae_eq_comp heu
    refine ae_mono (Measure.restrict_mono (fun x hx => ?_) le_rfl) this
    simpa using hVU x hx 1 ⟨zero_le_one, le_rfl⟩
  have hid : u =ᵐ[volume.restrict V] u' :=
    ae_mono (Measure.restrict_mono hVsub le_rfl) heu
  have hae : (fun x => (u (x + h) - u x - dot h q) ^ 2) =ᵐ[volume.restrict V]
      fun x => (u' (x + h) - u' x - dot h q) ^ 2 := by
    filter_upwards [hshift, hid] with x h1 h2
    simp only [h1, h2]
  have hEg : ∫ x in U, euclideanSq (g x - q) = ∫ x in U, euclideanSq (g' x - q) :=
    integral_congr_ae (heg.mono fun x hx => by simp only [hx])
  refine ⟨hint.congr_fun_ae hae.symm, ?_⟩
  rw [hEg, integral_congr_ae hae]
  exact hle

end QSH
