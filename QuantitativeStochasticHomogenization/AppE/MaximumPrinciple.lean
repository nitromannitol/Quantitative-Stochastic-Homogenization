import QuantitativeStochasticHomogenization.Ch08.Sec01.SliceGradientEstimate
import QuantitativeStochasticHomogenization.Ch08.Sec01.CaccioppoliEnergy
import EllipticRegularity.Parabolic.Chain.H1Solution
import EllipticRegularity.Parabolic.Cauchy.Energy.PositivityNegativeEnergy
import EllipticRegularity.Parabolic.Energy.Result
import EllipticRegularity.Parabolic.WeakSlice.DuBoisReymond

open MeasureTheory Set Filter Topology

noncomputable section

namespace QSH.MaximumPrinciple

variable {d : ℕ} {Λ : ℝ}

/-- The renormalized remainder `F''(u) ξ ∇u·a∇u + F'(u) a∇u·∇ξ`. -/
def remainder (a : CoefficientField d Λ) {U : Set (Vec d)} {I : Set ℝ}
    (u : PDE.ParH1Function U I) (F : ℝ → ℝ) (ξ : Vec d → ℝ) (z : Vec d × ℝ) : ℝ :=
  deriv (deriv F) (u.toFun z) * ξ z.1 *
      PDE.vecDot (PDE.matVecMul (a z.1) (u.grad z)) (u.grad z) +
    deriv F (u.toFun z) * PDE.vecDot (PDE.matVecMul (a z.1) (u.grad z)) (PDE.spaceGradC1 ξ z.1)

/-- The slice moment `∫_U ξ F(u(·, τ))`. -/
def moment {U : Set (Vec d)} {I : Set ℝ} (u : PDE.ParH1Function U I) (F : ℝ → ℝ)
    (ξ : Vec d → ℝ) (τ : ℝ) : ℝ :=
  ∫ x in U, ξ x * F (u.toFun (x, τ))

theorem integrable_vecDot {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → Vec d}
    (hf : ∀ i, MemLp (fun z => f z i) 2 μ) (hg : ∀ i, MemLp (fun z => g z i) 2 μ) :
    Integrable (fun z => PDE.vecDot (f z) (g z)) μ := by
  unfold PDE.vecDot
  exact integrable_finsetSum _ fun i _ => (hf i).integrable_mul (hg i)

theorem memLp_flux {Λ : ℝ} (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {U : Set (Vec d)}
    {I : Set ℝ} (u : PDE.ParH1Function U I) (i : Fin d) :
    MemLp (fun z => PDE.matVecMul (a z.1) (u.grad z) i) 2 (volume.restrict (U ×ˢ I)) := by
  have h := memLp_parabolicFlux hΛ a u (F := fun _ => 0) (fun _ => MemLp.zero) i
  simpa [Matrix.mulVec, dotProduct, PDE.matVecMul] using h


/-- Testing the renormalized equation with `θ(τ) ξ(x)`: for `θ ∈ C¹_c((0, t))`,
`∫ m θ' = ∫ (∫_U r) θ`, where `m` is the slice moment and `r` the renormalized remainder. -/
theorem moment_test_identity (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU : IsOpen U) {T : ℝ} (u : PDE.ParH1Function U (Icc 0 T))
    (hu : IsParabolicSolution a U (Icc 0 T) u (fun _ => 0)) {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hFLip : ∃ C : NNReal, LipschitzWith C F) (hF' : ∃ C : NNReal, ∀ s, |deriv F s| ≤ C)
    (hF'' : ∃ C : NNReal, ∀ s, |deriv (deriv F) s| ≤ C) {ξ : Vec d → ℝ} (hξ : ContDiff ℝ 1 ξ)
    (hξc : HasCompactSupport ξ) (hξU : tsupport ξ ⊆ U) {t : ℝ} (ht : t ∈ Icc 0 T) (h0t : 0 < t)
    (hrem : IntegrableOn (remainder a u F ξ) (U ×ˢ Ioc 0 t)) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ) (hθsupport : tsupport θ ⊆ Ioo 0 t) :
    ∫ τ in Ioo 0 t, moment u F ξ τ * deriv θ τ =
      ∫ τ in Ioo 0 t, (∫ x in U, remainder a u F ξ (x, τ)) * θ τ := by
  have ha := isParabolicCoeff_coefficientField a U (Icc 0 T)
  have hw := isParabolicWeakSolution_of_isParabolicSolution a hu
  have htimeSupport : tsupport θ ⊆ interior (Icc 0 T) :=
    hθsupport.trans (interior_maximal (fun τ hτ => ⟨hτ.1.le, hτ.2.le.trans ht.2⟩) isOpen_Ioo)
  let φ : PDE.ParTestFunction U (interior (Icc 0 T)) :=
    { toFun := fun z => θ z.2 * ξ z.1
      contDiff := PDE.Parabolic.WeakSlice.contDiff_prod hθ hξ
      hasCompactSupport := PDE.Parabolic.WeakSlice.hasCompactSupport_prod hθc hξc
      tsupport_subset := PDE.Parabolic.WeakSlice.tsupport_prod_subset.trans
        (Set.prod_mono hξU htimeSupport) }
  have hφsupport : tsupport φ.toFun ⊆ U ×ˢ Ioo 0 t :=
    PDE.Parabolic.WeakSlice.tsupport_prod_subset.trans (Set.prod_mono hξU hθsupport)
  obtain ⟨hRenInt, hRenZero⟩ := PDE.Parabolic.Chain.weak_solution_renormalization_H1
    hU Set.ordConnected_Icc ha u hw F hF hFLip hF' hF'' φ ⟨le_rfl, h0t.le.trans ht.2⟩ ht h0t
    hφsupport
  have hformula (z : Vec d × ℝ) :
      PDE.Parabolic.Chain.renormalizedIntegrand (fun z : Vec d × ℝ => a z.1) u F φ.toFun z =
        -(F (u.toFun z) * deriv θ z.2 * ξ z.1) + θ z.2 * remainder a u F ξ z := by
    unfold PDE.Parabolic.Chain.renormalizedIntegrand
    rw [PDE.Parabolic.WeakSlice.parTimeDeriv_prod hθ hξ,
      PDE.Parabolic.WeakSlice.parSpaceGrad_prod hθ hξ,
      PDE.Parabolic.WeakSlice.vecDot_smul_right']
    unfold remainder
    simp only [φ]
    ring
  obtain ⟨Mθ, hMθ⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have hθrem : IntegrableOn (fun z => θ z.2 * remainder a u F ξ z) (U ×ˢ Ioc 0 t) :=
    hrem.bdd_mul ((hθ.continuous.comp continuous_snd).aestronglyMeasurable) (c := Mθ)
      (Eventually.of_forall fun z => hMθ z.2)
  have hfirst : IntegrableOn (fun z => -(F (u.toFun z) * deriv θ z.2 * ξ z.1))
      (U ×ˢ Ioc 0 t) := by
    refine (hRenInt.sub hθrem).congr (Eventually.of_forall fun z => ?_)
    change PDE.Parabolic.Chain.renormalizedIntegrand (fun z : Vec d × ℝ => a z.1) u F
      φ.toFun z - θ z.2 * remainder a u F ξ z = _
    rw [hformula z]
    ring
  have hsum0 : (∫ z in U ×ˢ Ioc 0 t, -(F (u.toFun z) * deriv θ z.2 * ξ z.1)) +
      ∫ z in U ×ˢ Ioc 0 t, θ z.2 * remainder a u F ξ z = 0 := by
    rw [← integral_add hfirst hθrem]
    refine Eq.trans ?_ hRenZero
    exact integral_congr_ae (Eventually.of_forall fun z => (hformula z).symm)
  have hfirstFubini := PDE.Parabolic.WeakSlice.integral_prod_slices hfirst
  have hremFubini := PDE.Parabolic.WeakSlice.integral_prod_slices hθrem
  have hfirstTime : (∫ z in U ×ˢ Ioc 0 t, -(F (u.toFun z) * deriv θ z.2 * ξ z.1)) =
      -∫ τ in Ioc 0 t, moment u F ξ τ * deriv θ τ := by
    rw [hfirstFubini.2, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ _ => ?_
    simp only
    rw [moment, ← integral_mul_const, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  have hremTime : (∫ z in U ×ˢ Ioc 0 t, θ z.2 * remainder a u F ξ z) =
      ∫ τ in Ioc 0 t, (∫ x in U, remainder a u F ξ (x, τ)) * θ τ := by
    rw [hremFubini.2]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ _ => ?_
    simp only
    rw [integral_const_mul, mul_comm]
  have hzθ : ∀ τ, τ ∉ Ioo 0 t → θ τ = 0 := fun τ hτ =>
    image_eq_zero_of_notMem_tsupport (fun hmem => hτ (hθsupport hmem))
  have hzθ' : ∀ τ, τ ∉ Ioo 0 t → deriv θ τ = 0 := fun τ hτ =>
    image_eq_zero_of_notMem_tsupport (fun hmem => hτ (hθsupport (tsupport_deriv_subset hmem)))
  rw [hfirstTime, hremTime] at hsum0
  have hleft : (∫ τ in Ioc 0 t, moment u F ξ τ * deriv θ τ) =
      ∫ τ in Ioo 0 t, moment u F ξ τ * deriv θ τ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      Ioo_subset_Ioc_self (fun τ hτ => by rw [hzθ' τ hτ.2, mul_zero])
  have hright : (∫ τ in Ioc 0 t, (∫ x in U, remainder a u F ξ (x, τ)) * θ τ) =
      ∫ τ in Ioo 0 t, (∫ x in U, remainder a u F ξ (x, τ)) * θ τ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
      Ioo_subset_Ioc_self (fun τ hτ => by rw [hzθ τ hτ.2, mul_zero])
  rw [← hleft, ← hright]
  linarith

/-- Products of two time slices against `ζ²` on the support `K` of `ζ`. -/
def slicePairing {U : Set (Vec d)} {I : Set ℝ} (u : PDE.ParH1Function U I) (ζ : Vec d → ℝ)
    (τ σ : ℝ) : ℝ :=
  ∫ x in tsupport ζ, ζ x ^ 2 * (u.toFun (x, τ) * u.toFun (x, σ))

theorem integrableOn_slicePairing {U : Set (Vec d)} {T : ℝ} (u : PDE.ParH1Function U (Icc 0 T))
    {ζ : Vec d → ℝ} (hζ : Continuous ζ) (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U)
    {τ σ : ℝ} (hτ : τ ∈ Icc 0 T) (hσ : σ ∈ Icc 0 T) :
    IntegrableOn (fun x => ζ x ^ 2 * (u.toFun (x, τ) * u.toFun (x, σ))) (tsupport ζ) := by
  obtain ⟨C, hC⟩ := hζ.bounded_above_of_compact_support hζc
  have h1 := u.sliceL2loc τ hτ _ hζc hζU
  have h2 := u.sliceL2loc σ hσ _ hζc hζU
  refine (h1.integrable_mul h2).bdd_mul (hζ.pow 2).aestronglyMeasurable (c := C ^ 2)
    (Eventually.of_forall fun x => ?_)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2

theorem setIntegral_tsupport_eq {U : Set (Vec d)} (hU : IsOpen U) {ζ : Vec d → ℝ}
    (hζU : tsupport ζ ⊆ U) (g : Vec d → ℝ) :
    ∫ x in U, ζ x ^ 2 * g x = ∫ x in tsupport ζ, ζ x ^ 2 * g x :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hζU fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx.2]
    ring

/-- **Local strong continuity in time**: for a weak solution and `ζ ∈ C¹_c(U)`,
`∫ ζ² |u(·, τ) - u(·, τ₀)|² → 0` as `τ → τ₀` in `[0, T]`; from the local energy identity of the
library (continuity of `∫ ζ² u(·, τ)²`) and the weak continuity of `u`. -/
theorem tendsto_slice_sq (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU : IsOpen U) {T : ℝ} (u : PDE.ParH1Function U (Icc 0 T))
    (hu : IsParabolicSolution a U (Icc 0 T) u (fun _ => 0)) {ζ : Vec d → ℝ}
    (hζ : ContDiff ℝ 1 ζ) (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U) {τ₀ : ℝ}
    (hτ₀ : τ₀ ∈ Icc 0 T) :
    Tendsto (fun τ => ∫ x in tsupport ζ, ζ x ^ 2 * (u.toFun (x, τ) - u.toFun (x, τ₀)) ^ 2)
      (𝓝[Icc 0 T] τ₀) (𝓝 0) := by
  have _hΛ := hΛ
  set K := tsupport ζ with hKdef
  have hK : IsCompact K := hζc
  have hKm : MeasurableSet K := (isClosed_tsupport ζ).measurableSet
  have ha := isParabolicCoeff_coefficientField a U (Icc 0 T)
  have hw := isParabolicWeakSolution_of_isParabolicSolution a hu
  let η : PDE.ParCutoff U (Icc 0 T) :=
    { toFun := fun z => ζ z.1
      contDiff := hζ.comp contDiff_fst
      compact_support := ⟨K ×ˢ Icc 0 T, hK.prod isCompact_Icc, Set.prod_mono hζU subset_rfl,
        fun z hz hzK => image_eq_zero_of_notMem_tsupport fun h => hzK ⟨h, hz.2⟩⟩ }
  obtain ⟨-, hcont, -⟩ := PDE.Parabolic.energy_identity d 1 (max Λ 1) U hU (Icc 0 T)
    Set.ordConnected_Icc _ ha u hw η
  -- the diagonal pairing is continuous
  have hdiag : ContinuousOn (fun τ => slicePairing u ζ τ τ) (Icc 0 T) := by
    refine (hcont.const_smul (2 : ℝ)).congr fun τ _ => ?_
    show slicePairing u ζ τ τ = 2 * ((1 / 2 : ℝ) * ∫ x in U, ζ x ^ 2 * u.toFun (x, τ) ^ 2)
    rw [setIntegral_tsupport_eq hU hζU (fun x => u.toFun (x, τ) ^ 2), slicePairing,
      ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    ring
  -- the pairing with the fixed slice is continuous (weak continuity)
  obtain ⟨C, hC⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  set ψ : Vec d → ℝ := fun x => ζ x ^ 2 * u.toFun (x, τ₀) with hψdef
  have hψK : MemLp ψ 2 (volume.restrict K) := by
    refine (u.sliceL2loc τ₀ hτ₀ K hK hζU).of_le_mul (c := C ^ 2)
      ((hζ.continuous.pow 2).aestronglyMeasurable.mul
        (u.sliceL2loc τ₀ hτ₀ K hK hζU).aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [hψdef]
    simp only [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC x) 2)
      (norm_nonneg _)
  have hψind : K.indicator ψ = ψ := by
    funext x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, ψ, image_eq_zero_of_notMem_tsupport hx]
  have hψ : PDE.IsL2c U ψ := by
    refine ⟨?_, K, hK, hζU, fun x hx => by simp [ψ, image_eq_zero_of_notMem_tsupport hx]⟩
    show MemLp ψ 2 (volume.restrict U)
    rw [← hψind, memLp_indicator_iff_restrict hKm, Measure.restrict_restrict hKm,
      Set.inter_eq_left.2 hζU]
    exact hψK
  have hoff : ContinuousOn (fun τ => slicePairing u ζ τ τ₀) (Icc 0 T) := by
    refine (u.weakCont ψ hψ).congr fun τ _ => ?_
    simp only [slicePairing, ψ]
    rw [show (∫ x in U, u.toFun (x, τ) * (ζ x ^ 2 * u.toFun (x, τ₀))) =
        ∫ x in U, ζ x ^ 2 * (u.toFun (x, τ) * u.toFun (x, τ₀)) from
      integral_congr_ae (Eventually.of_forall fun x => by simp only; ring),
      setIntegral_tsupport_eq hU hζU]
  have hlim : Tendsto (fun τ => slicePairing u ζ τ τ - 2 * slicePairing u ζ τ τ₀ +
      slicePairing u ζ τ₀ τ₀) (𝓝[Icc 0 T] τ₀) (𝓝 0) := by
    have h := ((hdiag τ₀ hτ₀).tendsto.sub ((hoff τ₀ hτ₀).tendsto.const_mul 2)).add
      (tendsto_const_nhds (x := slicePairing u ζ τ₀ τ₀))
    convert h using 2
    ring
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have h1 := integrableOn_slicePairing u hζ.continuous hζc hζU hτ hτ
  have h2 := integrableOn_slicePairing u hζ.continuous hζc hζU hτ hτ₀
  have h3 := integrableOn_slicePairing u hζ.continuous hζc hζU hτ₀ hτ₀
  have h1' : Integrable (fun x => ζ x ^ 2 * (u.toFun (x, τ) * u.toFun (x, τ)))
    (volume.restrict K) := h1
  have h2' : Integrable (fun x => 2 * (ζ x ^ 2 * (u.toFun (x, τ) * u.toFun (x, τ₀))))
    (volume.restrict K) := h2.const_mul 2
  have h3' : Integrable (fun x => ζ x ^ 2 * (u.toFun (x, τ₀) * u.toFun (x, τ₀)))
    (volume.restrict K) := h3
  have e : ∫ x in K, ζ x ^ 2 * (u.toFun (x, τ) - u.toFun (x, τ₀)) ^ 2 =
      ∫ x in K, (ζ x ^ 2 * (u.toFun (x, τ) * u.toFun (x, τ)) -
        2 * (ζ x ^ 2 * (u.toFun (x, τ) * u.toFun (x, τ₀))) +
        ζ x ^ 2 * (u.toFun (x, τ₀) * u.toFun (x, τ₀))) :=
    integral_congr_ae (Eventually.of_forall fun x => by ring)
  show slicePairing u ζ τ τ - 2 * slicePairing u ζ τ τ₀ + slicePairing u ζ τ₀ τ₀ = _
  have h12 : Integrable (fun x => ζ x ^ 2 * (u.toFun (x, τ) * u.toFun (x, τ)) -
      2 * (ζ x ^ 2 * (u.toFun (x, τ) * u.toFun (x, τ₀)))) (volume.restrict K) := h1'.sub h2'
  rw [e, integral_add h12 h3', integral_sub h1' h2', integral_const_mul]
  rfl

/-- **Continuity of the slice moment** `τ ↦ ∫_U ζ² F(u(·, τ))` on `[0, T]`, for Lipschitz `F`
with `F(0) = 0`: by the local strong continuity and the Cauchy–Schwarz inequality. -/
theorem continuousOn_moment (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU : IsOpen U) {T : ℝ} (u : PDE.ParH1Function U (Icc 0 T))
    (hu : IsParabolicSolution a U (Icc 0 T) u (fun _ => 0)) {F : ℝ → ℝ} {L : NNReal}
    (hFL : LipschitzWith L F) (hF0 : F 0 = 0) {ζ : Vec d → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U) :
    ContinuousOn (moment u F (fun x => ζ x ^ 2)) (Icc 0 T) := by
  intro τ₀ hτ₀
  set K := tsupport ζ with hKdef
  have hK : IsCompact K := hζc
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hζ.continuous.bounded_above_of_compact_support hζc
  have hmK : ∀ τ, moment u F (fun x => ζ x ^ 2) τ = ∫ x in K, ζ x ^ 2 * F (u.toFun (x, τ)) :=
    fun τ => setIntegral_tsupport_eq hU hζU _
  have hζ2m : AEStronglyMeasurable (fun x => ζ x ^ 2) (volume.restrict K) :=
    (hζ.continuous.pow 2).aestronglyMeasurable
  have hζ2b : ∀ x, ‖ζ x ^ 2‖ ≤ C ^ 2 := fun x => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2
  have hFint : ∀ τ ∈ Icc 0 T, Integrable (fun x => ζ x ^ 2 * F (u.toFun (x, τ)))
      (volume.restrict K) := fun τ hτ =>
    ((hFL.comp_memLp hF0 (u.sliceL2loc τ hτ K hK hζU)).integrable one_le_two).bdd_mul hζ2m
      (c := C ^ 2) (Eventually.of_forall hζ2b)
  have hE := tendsto_slice_sq hΛ a hU u hu hζ hζc hζU hτ₀
  set c : ℝ := ∫ x in K, ζ x ^ 2 with hc
  have hbound : Tendsto (fun τ => (L : ℝ) * (Real.sqrt c *
      Real.sqrt (∫ x in K, ζ x ^ 2 * (u.toFun (x, τ) - u.toFun (x, τ₀)) ^ 2)))
      (𝓝[Icc 0 T] τ₀) (𝓝 0) := by
    have h := ((Real.continuous_sqrt.tendsto 0).comp hE).const_mul (Real.sqrt c) |>.const_mul
      (L : ℝ)
    simpa using h
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rw [hmK, hmK, ← integral_sub (hFint τ hτ) (hFint τ₀ hτ₀)]
  have hw : MemLp (fun x => u.toFun (x, τ) - u.toFun (x, τ₀)) 2 (volume.restrict K) :=
    (u.sliceL2loc τ hτ K hK hζU).sub (u.sliceL2loc τ₀ hτ₀ K hK hζU)
  have hf : MemLp (fun x => |ζ x|) (ENNReal.ofReal 2) (volume.restrict K) := by
    rw [ENNReal.ofReal_ofNat]
    exact MemLp.of_bound hζ.continuous.abs.aestronglyMeasurable C
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_abs]; exact hC x)
  have hg : MemLp (fun x => |ζ x| * |u.toFun (x, τ) - u.toFun (x, τ₀)|) (ENNReal.ofReal 2)
      (volume.restrict K) := by
    rw [ENNReal.ofReal_ofNat]
    refine hw.of_le_mul (c := C) (hζ.continuous.abs.aestronglyMeasurable.mul
      hw.aestronglyMeasurable.norm) (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_abs]
    exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _ ▸ hC x)) (abs_nonneg _)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun x => abs_nonneg (ζ x))
    (Eventually.of_forall fun x => mul_nonneg (abs_nonneg (ζ x)) (abs_nonneg _)) hf hg
  have hgint : Integrable (fun x => |ζ x| * (|ζ x| * |u.toFun (x, τ) - u.toFun (x, τ₀)|))
      (volume.restrict K) := by
    rw [ENNReal.ofReal_ofNat] at hf hg
    exact hf.integrable_mul hg
  calc ‖∫ x in K, (ζ x ^ 2 * F (u.toFun (x, τ)) - ζ x ^ 2 * F (u.toFun (x, τ₀)))‖
      ≤ ∫ x in K, (L : ℝ) * (|ζ x| * (|ζ x| * |u.toFun (x, τ) - u.toFun (x, τ₀)|)) := by
        refine norm_integral_le_of_norm_le (hgint.const_mul _) (Eventually.of_forall fun x => ?_)
        rw [← mul_sub, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
        have hl := hFL.dist_le_mul (u.toFun (x, τ)) (u.toFun (x, τ₀))
        rw [Real.dist_eq, Real.dist_eq] at hl
        calc |ζ x| ^ 2 * |F (u.toFun (x, τ)) - F (u.toFun (x, τ₀))|
            ≤ |ζ x| ^ 2 * ((L : ℝ) * |u.toFun (x, τ) - u.toFun (x, τ₀)|) :=
              mul_le_mul_of_nonneg_left hl (by positivity)
          _ = _ := by ring
    _ = (L : ℝ) * ∫ x in K, |ζ x| * (|ζ x| * |u.toFun (x, τ) - u.toFun (x, τ₀)|) :=
        integral_const_mul _ _
    _ ≤ (L : ℝ) * (Real.sqrt c *
          Real.sqrt (∫ x in K, ζ x ^ 2 * (u.toFun (x, τ) - u.toFun (x, τ₀)) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (hCS.trans (le_of_eq ?_)) L.coe_nonneg
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, hc]
        congr 2
        · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [Real.rpow_two, sq_abs]
        · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [Real.rpow_two, mul_pow, sq_abs]

theorem continuous_deriv_deriv {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    Continuous (deriv (deriv F)) := by
  have h1 : ContDiff ℝ 1 (deriv F) := (contDiff_succ_iff_deriv.mp hF).2.2
  exact h1.continuous_deriv le_rfl

theorem continuous_spaceGradC1 {ξ : Vec d → ℝ} (hξ : ContDiff ℝ 1 ξ) (i : Fin d) :
    Continuous (fun x => PDE.spaceGradC1 ξ x i) :=
  (hξ.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem exists_bound_spaceGradC1 {ξ : Vec d → ℝ} (hξ : ContDiff ℝ 1 ξ)
    (hξc : HasCompactSupport ξ) (i : Fin d) : ∃ C, ∀ x, ‖PDE.spaceGradC1 ξ x i‖ ≤ C := by
  have hc : HasCompactSupport (fun x => PDE.spaceGradC1 ξ x i) :=
    (hξc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (PDE.basisVec i)) (by simp)
  exact (continuous_spaceGradC1 hξ i).bounded_above_of_compact_support hc

/-- The renormalized remainder is integrable on `U × (0, t]`, `U` of finite measure. -/
theorem integrableOn_remainder (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hUfin : volume U < ⊤) {T : ℝ} (u : PDE.ParH1Function U (Icc 0 T)) {F : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) (hF' : ∃ C : NNReal, ∀ s, |deriv F s| ≤ C)
    (hF'' : ∃ C : NNReal, ∀ s, |deriv (deriv F) s| ≤ C) {ξ : Vec d → ℝ} (hξ : ContDiff ℝ 1 ξ)
    (hξc : HasCompactSupport ξ) {t : ℝ} (ht : t ≤ T) :
    IntegrableOn (remainder a u F ξ) (U ×ˢ Ioc 0 t) := by
  set μ := volume.restrict (U ×ˢ Ioc 0 t)
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hUfin (by simp)⟩
  have hsub : U ×ˢ Ioc 0 t ⊆ U ×ˢ Icc 0 T :=
    Set.prod_mono subset_rfl (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht))
  have hμ : μ ≤ volume.restrict (U ×ˢ Icc 0 T) := Measure.restrict_mono hsub le_rfl
  have hflux : ∀ i, MemLp (fun z => PDE.matVecMul (a z.1) (u.grad z) i) 2 μ :=
    fun i => (memLp_flux hΛ a u i).mono_measure hμ
  have hgrad : ∀ i, MemLp (fun z => u.grad z i) 2 μ := fun i => (u.gradMemL2 i).mono_measure hμ
  have humeas : AEStronglyMeasurable u.toFun μ := u.memL2.aestronglyMeasurable.mono_measure hμ
  obtain ⟨C₁, hC₁⟩ := hF'
  obtain ⟨C₂, hC₂⟩ := hF''
  obtain ⟨Cξ, hCξ⟩ := hξ.continuous.bounded_above_of_compact_support hξc
  have hterm1 : Integrable (fun z => deriv (deriv F) (u.toFun z) * ξ z.1 *
      PDE.vecDot (PDE.matVecMul (a z.1) (u.grad z)) (u.grad z)) μ := by
    refine (integrable_vecDot hflux hgrad).bdd_mul (c := C₂ * Cξ)
      (((continuous_deriv_deriv hF).comp_aestronglyMeasurable humeas).mul
        (hξ.continuous.comp continuous_fst).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hC₂ _) (hCξ _) (norm_nonneg _) C₂.coe_nonneg
  have hgξ : ∀ i, MemLp (fun z : Vec d × ℝ => PDE.spaceGradC1 ξ z.1 i) 2 μ := fun i => by
    obtain ⟨C, hC⟩ := exists_bound_spaceGradC1 hξ hξc i
    exact MemLp.of_bound ((continuous_spaceGradC1 hξ i).comp continuous_fst).aestronglyMeasurable
      C (Eventually.of_forall fun z => hC z.1)
  have hterm2 : Integrable (fun z => deriv F (u.toFun z) *
      PDE.vecDot (PDE.matVecMul (a z.1) (u.grad z)) (PDE.spaceGradC1 ξ z.1)) μ :=
    (integrable_vecDot hflux hgξ).bdd_mul (c := C₁)
      (((hF.continuous_deriv (by norm_num)).comp_aestronglyMeasurable humeas))
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hC₁ _)
  exact hterm1.add hterm2

/-- **The renormalized slab identity with a spatial cutoff**: for `t ∈ (0, T]`,
`∫_U ζ² F(u(·, 0)) - ∫_U ζ² F(u(·, t)) = ∫_0^t ∫_U (F''(u) ζ² ∇u·a∇u + F'(u) a∇u·∇(ζ²))`. -/
theorem moment_slab_identity (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU : IsOpen U) (hUfin : volume U < ⊤) {T : ℝ} (u : PDE.ParH1Function U (Icc 0 T))
    (hu : IsParabolicSolution a U (Icc 0 T) u (fun _ => 0)) {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    {L : NNReal} (hFL : LipschitzWith L F) (hF0 : F 0 = 0)
    (hF' : ∃ C : NNReal, ∀ s, |deriv F s| ≤ C)
    (hF'' : ∃ C : NNReal, ∀ s, |deriv (deriv F) s| ≤ C) {ζ : Vec d → ℝ} (hζ : ContDiff ℝ 1 ζ)
    (hζc : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U) {t : ℝ} (ht : t ∈ Icc 0 T)
    (h0t : 0 < t) :
    moment u F (fun x => ζ x ^ 2) 0 - moment u F (fun x => ζ x ^ 2) t =
      ∫ τ in Ioo 0 t, ∫ x in U, remainder a u F (fun x => ζ x ^ 2) (x, τ) := by
  set ξ : Vec d → ℝ := fun x => ζ x ^ 2 with hξdef
  have hξ : ContDiff ℝ 1 ξ := hζ.pow 2
  have hξc : HasCompactSupport ξ := hζc.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  have hξU : tsupport ξ ⊆ U := (tsupport_comp_subset (g := fun y : ℝ => y ^ 2) (by simp) ζ).trans hζU
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hm₀ := continuousOn_moment hΛ a hU u hu hFL hF0 hζ hζc hζU
  let clip : ℝ → ℝ := fun τ => max 0 (min T τ)
  have hclipCont : Continuous clip := by fun_prop
  have hclipRange (τ : ℝ) : clip τ ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hclipEq (τ : ℝ) (hτ : τ ∈ Icc 0 T) : clip τ = τ := by
    simp only [clip]; rw [min_eq_right hτ.2, max_eq_right hτ.1]
  let m : ℝ → ℝ := fun τ => moment u F ξ (clip τ)
  have hm : Continuous m :=
    continuousOn_univ.mp (hm₀.comp hclipCont.continuousOn fun τ _ => hclipRange τ)
  have hrem := integrableOn_remainder hΛ a hUfin u hF hF' hF'' hξ hξc ht.2
  have hg : IntegrableOn (fun τ => ∫ x in U, remainder a u F ξ (x, τ)) (Ioo 0 t) :=
    (PDE.Parabolic.WeakSlice.integral_prod_slices hrem).1.mono_set Ioo_subset_Ioc_self
  have hid := PDE.Parabolic.WeakSlice.dubois_reymond h0t m _ hm hg fun θ hθ hθc hθsupport => by
    calc
      _ = ∫ τ in Ioo 0 t, moment u F ξ τ * deriv θ τ := by
        refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
        simp only [m]
        rw [hclipEq τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩]
      _ = _ := moment_test_identity a hU u hu hF ⟨L, hFL⟩ hF' hF'' hξ hξc hξU
          ht h0t hrem hθ hθc hθsupport
  simp only [m, hclipEq 0 ⟨le_rfl, hT⟩, hclipEq t ht] at hid
  exact hid

/-! ## The boundary layer estimate -/

/-- One-dimensional Cauchy–Schwarz: `(∫₀ʰ f)² ≤ h ∫₀ʰ f²` for continuous `f`. -/
theorem sq_intervalIntegral_le {f : ℝ → ℝ} (hf : Continuous f) {h : ℝ} (hh : 0 ≤ h) :
    (∫ s in (0 : ℝ)..h, f s) ^ 2 ≤ h * ∫ s in (0 : ℝ)..h, f s ^ 2 := by
  set A := ∫ s in (0 : ℝ)..h, f s
  set B := ∫ s in (0 : ℝ)..h, f s ^ 2
  have h0 : 0 ≤ ∫ s in (0 : ℝ)..h, (h * f s - A) ^ 2 :=
    intervalIntegral.integral_nonneg hh fun s _ => sq_nonneg _
  have hexp : (∫ s in (0 : ℝ)..h, (h * f s - A) ^ 2) = h ^ 2 * B - h * A ^ 2 := by
    have e : (fun s => (h * f s - A) ^ 2) = fun s => (h ^ 2 * f s ^ 2 - 2 * h * A * f s) + A ^ 2 := by
      funext s; ring
    have i1 : IntervalIntegrable (fun s => h ^ 2 * f s ^ 2) volume 0 h :=
      ((hf.pow 2).const_mul _).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => 2 * h * A * f s) volume 0 h :=
      (hf.const_mul _).intervalIntegrable _ _
    rw [e, intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
      intervalIntegral.integral_sub i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rcases hh.lt_or_eq with hpos | hzero
  · have : h * A ^ 2 ≤ h * (h * B) := by nlinarith
    exact le_of_mul_le_mul_left this hpos
  · subst hzero; simp [A]

/-- Tonelli and translation invariance: `∫ ∫₀ʰ φ(x + s e) ds dx = h ∫ φ` for continuous
`φ` (in `[0, ∞]`). -/
theorem lintegral_shift_average {φ : Vec d → ℝ} (hφ : Continuous φ) (e : Vec d) (h : ℝ) :
    ∫⁻ x, ∫⁻ s in Ioc 0 h, ENNReal.ofReal (φ (x + s • e)) =
      ENNReal.ofReal h * ∫⁻ x, ENNReal.ofReal (φ x) := by
  rw [lintegral_lintegral_swap]
  · have : ∀ s : ℝ, ∫⁻ x, ENNReal.ofReal (φ (x + s • e)) = ∫⁻ x, ENNReal.ofReal (φ x) :=
      fun s => lintegral_add_right_eq_self (fun x => ENNReal.ofReal (φ x)) (s • e)
    simp only [this, setLIntegral_const, Real.volume_Ioc, sub_zero]
    rw [mul_comm]
  · exact (ENNReal.continuous_ofReal.comp (hφ.comp (continuous_fst.add
      (continuous_snd.smul continuous_const)))).measurable.aemeasurable

/-- The fundamental theorem of calculus on a segment and Cauchy–Schwarz:
`v(x)² ≤ h ∫₀ʰ (∂_e v(x + s e))² ds` if `v(x + h e) = 0`. -/
theorem sq_le_of_shift_zero {v : Vec d → ℝ} (hv : ContDiff ℝ 1 v) (e : Vec d) {h : ℝ}
    (hh : 0 ≤ h) {x : Vec d} (hzero : v (x + h • e) = 0) :
    v x ^ 2 ≤ h * ∫ s in (0 : ℝ)..h, (fderiv ℝ v (x + s • e) e) ^ 2 := by
  have hline : Continuous fun s : ℝ => fderiv ℝ v (x + s • e) e :=
    ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hFTC : ∫ s in (0 : ℝ)..h, fderiv ℝ v (x + s • e) e =
      v (x + h • e) - v (x + (0 : ℝ) • e) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => v (x + s • e))
      (fun s _ => ?_) (hline.intervalIntegrable _ _)
    have h1 := ((hv.differentiable one_ne_zero) (x + s • e)).hasFDerivAt.comp_hasDerivAt s
      (((hasDerivAt_id s).smul_const e).const_add x)
    rw [one_smul] at h1
    exact h1
  rw [hzero, zero_smul, add_zero, zero_sub] at hFTC
  have := sq_intervalIntegral_le hline hh
  rw [hFTC, neg_sq] at this
  exact this

/-- Integrating the pointwise bound: if `v(x)² ≤ h ∫₀ʰ φ(x + s e) ds` on `S`, then
`∫_S v² ≤ h² ∫ φ`. -/
theorem integral_sq_le_of_pointwise {v φ : Vec d → ℝ} {S : Set (Vec d)} (hvi : IntegrableOn (fun x => v x ^ 2) S)
    (hφ : Continuous φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφi : Integrable φ) (e : Vec d) {h : ℝ}
    (hh : 0 < h) (hS : MeasurableSet S)
    (hpt : ∀ x ∈ S, v x ^ 2 ≤ h * ∫ s in (0 : ℝ)..h, φ (x + s • e)) :
    ∫ x in S, v x ^ 2 ≤ h ^ 2 * ∫ x, φ x := by
  have hrhs : 0 ≤ h ^ 2 * ∫ x, φ x := mul_nonneg (sq_nonneg h) (integral_nonneg hφ0)
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs,
    ofReal_integral_eq_lintegral_ofReal hvi (Eventually.of_forall fun _ => sq_nonneg _)]
  have hinner : ∀ x, ENNReal.ofReal (∫ s in (0 : ℝ)..h, φ (x + s • e)) =
      ∫⁻ s in Ioc 0 h, ENNReal.ofReal (φ (x + s • e)) := fun x => by
    rw [intervalIntegral.integral_of_le hh.le]
    exact ofReal_integral_eq_lintegral_ofReal
      (((hφ.comp (continuous_const.add (continuous_id.smul continuous_const))).integrableOn_Icc).mono_set
        Ioc_subset_Icc_self) (Eventually.of_forall fun _ => hφ0 _)
  calc ∫⁻ x in S, ENNReal.ofReal (v x ^ 2)
      ≤ ∫⁻ x in S, ENNReal.ofReal (h * ∫ s in (0 : ℝ)..h, φ (x + s • e)) :=
        setLIntegral_mono' hS fun x hx => ENNReal.ofReal_le_ofReal (hpt x hx)
    _ ≤ ∫⁻ x, ENNReal.ofReal (h * ∫ s in (0 : ℝ)..h, φ (x + s • e)) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal h * ∫⁻ x, ∫⁻ s in Ioc 0 h, ENNReal.ofReal (φ (x + s • e)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun x => ?_
        rw [ENNReal.ofReal_mul hh.le, hinner x]
    _ = ENNReal.ofReal h * (ENNReal.ofReal h * ∫⁻ x, ENNReal.ofReal (φ x)) := by
        rw [lintegral_shift_average hφ e h]
    _ = ENNReal.ofReal (h ^ 2 * ∫ x, φ x) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hφi (Eventually.of_forall hφ0),
          ← ENNReal.ofReal_mul hh.le, ← ENNReal.ofReal_mul hh.le]
        congr 1
        ring

/-- **Boundary layer estimate for smooth functions.** If `v(x + h e) = 0` for every `x ∈ S`, then
`∫_S v² ≤ h² ∫ (∂_e v)²`: write `v(x) = -∫₀ʰ ∂_e v(x + s e) ds`, use Cauchy–Schwarz and the
translation invariance of Lebesgue measure. -/
theorem integral_sq_le_of_shift_zero {v : Vec d → ℝ} (hv : ContDiff ℝ 1 v)
    (hvc : HasCompactSupport v) (e : Vec d) {h : ℝ} (hh : 0 < h) {S : Set (Vec d)}
    (hS : MeasurableSet S) (hzero : ∀ x ∈ S, v (x + h • e) = 0) :
    ∫ x in S, v x ^ 2 ≤ h ^ 2 * ∫ x, (fderiv ℝ v x e) ^ 2 := by
  have hf' : Continuous fun y => fderiv ℝ v y e :=
    (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgc : HasCompactSupport fun y => (fderiv ℝ v y e) ^ 2 := by
    refine hvc.mono' fun y hy => ?_
    by_contra hn
    apply hy
    have h0 : fderiv ℝ v y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hn (tsupport_fderiv_subset ℝ h)
    simp [h0]
  have hvc2 : HasCompactSupport fun y => v y ^ 2 := by
    refine hvc.mono' fun y hy => subset_tsupport _ ?_
    intro h0
    apply hy
    simp [h0]
  have hvi : IntegrableOn (fun x => v x ^ 2) S :=
    ((hv.continuous.pow 2).integrable_of_hasCompactSupport hvc2).integrableOn
  exact integral_sq_le_of_pointwise hvi (hf'.pow 2) (fun _ => sq_nonneg _)
    ((hf'.pow 2).integrable_of_hasCompactSupport hgc) e hh hS
    fun x hx => sq_le_of_shift_zero hv e hh.le (hzero x hx)

/-- **Boundary layer estimate in `H¹₀`.** Let `w ∈ H¹₀(U)` with gradient `g`, `σ = ±1`, `ℓ > 0`,
and `S ⊆ U` such that `x + ℓσeᵢ ∉ U` for `x ∈ S`. Then `∫_S w² ≤ 4ℓ² ∫_U gᵢ²`: the smooth estimate
`integral_sq_le_of_shift_zero` for the approximations in the definition of `H¹₀(U)`, and a limit. -/
theorem H01_integral_sq_le_of_shift {U : Set (Vec d)} {w : Vec d → ℝ}
    {g : Vec d → Vec d} (hw : H01 U w g) (i : Fin d) {σ : ℝ} (hσ : σ ^ 2 = 1) {ℓ : ℝ}
    (hℓ : 0 < ℓ) {S : Set (Vec d)} (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hshift : ∀ x ∈ S, x + ℓ • (σ • unitVector i) ∉ U) :
    ∫ x in S, w x ^ 2 ≤ 4 * ℓ ^ 2 * ∫ x in U, g x i ^ 2 := by
  obtain ⟨hwL2, hgL2, -, v, hv, hv0, hv1⟩ := hw
  have hgi : MemLp (fun x => g x i) 2 (volume.restrict U) :=
    hgL2.of_le ((continuous_apply i).comp_aestronglyMeasurable hgL2.aestronglyMeasurable)
      (Eventually.of_forall fun x => norm_le_pi_norm (g x) i)
  have hvL2 : ∀ n, MemLp (v n) 2 (volume.restrict U) := fun n =>
    ((hv n).1.continuous.memLp_of_hasCompactSupport (hv n).2.1).restrict U
  have hdvL2 : ∀ n j, MemLp (fun x => gradient (v n) x j) 2 (volume.restrict U) := fun n j =>
    (((((hv n).1.continuous_fderiv (by simp)).clm_apply continuous_const)).memLp_of_hasCompactSupport
      (((hv n).2.1.fderiv (𝕜 := ℝ)).comp_left (g := fun L : Vec d →L[ℝ] ℝ => L (unitVector j))
        (by simp))).restrict U
  -- the bound for each approximation
  have hstep : ∀ n, ∫ x in S, w x ^ 2 ≤
      2 * ℓ ^ 2 * (2 * (∫ x in U, g x i ^ 2) + 2 * ∫ x in U, euclideanSq (gradient (v n) x - g x)) +
        2 * ∫ x in U, (v n x - w x) ^ 2 := by
    intro n
    obtain ⟨hvs, hvc, hvU⟩ := hv n
    have hv1' : ContDiff ℝ 1 (v n) := hvs.of_le (by simp)
    have hzero : ∀ x ∈ S, v n (x + ℓ • (σ • unitVector i)) = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hshift x hx (hvU h)
    have hsmooth := integral_sq_le_of_shift_zero hv1' hvc (σ • unitVector i) hℓ hS hzero
    have hderiv : ∀ x, (fderiv ℝ (v n) x (σ • unitVector i)) ^ 2 = gradient (v n) x i ^ 2 := by
      intro x
      rw [map_smul, smul_eq_mul, mul_pow, hσ, one_mul]
      rfl
    simp only [hderiv] at hsmooth
    have hglob : ∫ x, gradient (v n) x i ^ 2 = ∫ x in U, gradient (v n) x i ^ 2 := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      have : fderiv ℝ (v n) x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hx (hvU (tsupport_fderiv_subset ℝ h))
      simp [gradient, coordinateDerivative, this]
    have hdiffL2 : MemLp (fun x => v n x - w x) 2 (volume.restrict U) := (hvL2 n).sub hwL2
    have hgdiff : Integrable (fun x => euclideanSq (gradient (v n) x - g x)) (volume.restrict U) := by
      unfold euclideanSq dot
      refine integrable_finsetSum _ fun j _ => ?_
      have hj : MemLp (fun x => (gradient (v n) x - g x) j) 2 (volume.restrict U) := by
        have hgj : MemLp (fun x => g x j) 2 (volume.restrict U) :=
          hgL2.of_le ((continuous_apply j).comp_aestronglyMeasurable hgL2.aestronglyMeasurable)
            (Eventually.of_forall fun x => norm_le_pi_norm (g x) j)
        exact (hdvL2 n j).sub hgj
      exact hj.integrable_mul hj
    -- pointwise bounds
    have h1 : ∫ x in S, w x ^ 2 ≤ ∫ x in S, (2 * v n x ^ 2 + 2 * (v n x - w x) ^ 2) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) ?_
        (Eventually.of_forall fun x => by nlinarith [sq_nonneg (v n x + (v n x - w x))])
      have hA : IntegrableOn (fun x => 2 * v n x ^ 2 + 2 * (v n x - w x) ^ 2) U :=
        ((hvL2 n).integrable_sq.const_mul 2).add (hdiffL2.integrable_sq.const_mul 2)
      exact hA.mono_set hSU
    have h2 : ∫ x in S, (2 * v n x ^ 2 + 2 * (v n x - w x) ^ 2) ≤
        2 * (ℓ ^ 2 * ∫ x in U, gradient (v n) x i ^ 2) + 2 * ∫ x in U, (v n x - w x) ^ 2 := by
      have hB1 : IntegrableOn (fun x => 2 * v n x ^ 2) U := (hvL2 n).integrable_sq.const_mul 2
      have hB2 : IntegrableOn (fun x => 2 * (v n x - w x) ^ 2) U :=
        hdiffL2.integrable_sq.const_mul 2
      rw [integral_add (hB1.mono_set hSU) (hB2.mono_set hSU), integral_const_mul,
        integral_const_mul]
      have h3 : ∫ x in S, (v n x - w x) ^ 2 ≤ ∫ x in U, (v n x - w x) ^ 2 :=
        setIntegral_mono_set hdiffL2.integrable_sq
          (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hSU)
      rw [← hglob]
      linarith
    have h4 : ∫ x in U, gradient (v n) x i ^ 2 ≤
        2 * (∫ x in U, g x i ^ 2) + 2 * ∫ x in U, euclideanSq (gradient (v n) x - g x) := by
      have hC1 : Integrable (fun x => 2 * g x i ^ 2) (volume.restrict U) :=
        hgi.integrable_sq.const_mul 2
      have hC2 : Integrable (fun x => 2 * euclideanSq (gradient (v n) x - g x))
        (volume.restrict U) := hgdiff.const_mul 2
      have hC12 : Integrable (fun x => 2 * g x i ^ 2 +
          2 * euclideanSq (gradient (v n) x - g x)) (volume.restrict U) := hC1.add hC2
      have hsplit : ∫ x in U, (2 * g x i ^ 2 + 2 * euclideanSq (gradient (v n) x - g x)) =
          2 * (∫ x in U, g x i ^ 2) + 2 * ∫ x in U, euclideanSq (gradient (v n) x - g x) := by
        rw [integral_add hC1 hC2, integral_const_mul, integral_const_mul]
      rw [← hsplit]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        hC12 (Eventually.of_forall fun x => ?_)
      have hsingle : (gradient (v n) x i - g x i) ^ 2 ≤ euclideanSq (gradient (v n) x - g x) := by
        unfold euclideanSq dot
        rw [sq]
        exact Finset.single_le_sum (f := fun j => (gradient (v n) x - g x) j *
          (gradient (v n) x - g x) j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      simp only
      nlinarith [sq_nonneg (gradient (v n) x i + (gradient (v n) x i - g x i)),
        sq_nonneg (g x i - (gradient (v n) x i - g x i))]
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * ℓ ^ 2)
    linarith
  have hlim : Tendsto (fun n : ℕ => 2 * ℓ ^ 2 * (2 * (∫ x in U, g x i ^ 2) +
      2 * ∫ x in U, euclideanSq (gradient (v n) x - g x)) + 2 * ∫ x in U, (v n x - w x) ^ 2)
      atTop (𝓝 (4 * ℓ ^ 2 * ∫ x in U, g x i ^ 2)) := by
    have h := (((tendsto_const_nhds (x := 2 * ∫ x in U, g x i ^ 2)).add (hv1.const_mul 2)).const_mul (2 * ℓ ^ 2)).add
      (hv0.const_mul 2)
    convert h using 2
    ring
  exact ge_of_tendsto' hlim hstep

/-! ## Geometry of the boundary layer of a ball -/

theorem euclideanSq_add_smul_unitVector (x : Vec d) (i : Fin d) (c : ℝ) :
    euclideanSq (x + c • unitVector i) = euclideanSq x + 2 * c * x i + c ^ 2 := by
  have hpt : ∀ j, (x + c • unitVector i) j * (x + c • unitVector i) j =
      x j * x j + (if j = i then 2 * c * x i + c ^ 2 else 0) := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [unitVector]; ring
    · simp [unitVector, hj]
  unfold euclideanSq dot
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem continuous_euclideanSq : Continuous (euclideanSq : Vec d → ℝ) := by
  unfold euclideanSq dot
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)

theorem mem_ball_zero_iff {R : ℝ} (hR : 0 < R) (x : Vec d) :
    x ∈ ball (0 : Vec d) R ↔ euclideanSq x < R ^ 2 := by
  simp only [ball, Set.mem_ofPred_eq, sub_zero, euclideanNorm]
  rw [Real.sqrt_lt' hR]

theorem measurableSet_ball_zero {R : ℝ} (hR : 0 < R) : MeasurableSet (ball (0 : Vec d) R) := by
  have : ball (0 : Vec d) R = {x | euclideanSq x < R ^ 2} := by
    ext x; exact mem_ball_zero_iff hR x
  rw [this]
  exact measurableSet_lt continuous_euclideanSq.measurable measurable_const

/-- A piece of the boundary layer `{(R - 2h)² ≤ |x|²}` of `B_R` on which the `i`-th coordinate
is comparable to `|x|` and has the sign `σ`. -/
def layerPiece (R h : ℝ) (i : Fin d) (σ : ℝ) : Set (Vec d) :=
  {x | x ∈ ball (0 : Vec d) R ∧ (R - 2 * h) ^ 2 ≤ euclideanSq x ∧
    euclideanSq x ≤ d * x i ^ 2 ∧ 0 ≤ σ * x i}

theorem measurableSet_layerPiece {R h : ℝ} (hR : 0 < R) (i : Fin d) (σ : ℝ) :
    MeasurableSet (layerPiece R h i σ : Set (Vec d)) := by
  have e : (layerPiece R h i σ : Set (Vec d)) = ball (0 : Vec d) R ∩
      ({x | (R - 2 * h) ^ 2 ≤ euclideanSq x} ∩
        ({x : Vec d | euclideanSq x ≤ d * x i ^ 2} ∩ {x | 0 ≤ σ * x i})) := by
    ext x; simp [layerPiece]; tauto
  rw [e]
  refine (measurableSet_ball_zero hR).inter ((measurableSet_le measurable_const
    continuous_euclideanSq.measurable).inter ((measurableSet_le continuous_euclideanSq.measurable
    (((continuous_apply i).pow 2).const_mul _).measurable).inter
    (measurableSet_le measurable_const ((continuous_apply i).const_mul _).measurable)))

/-- Leaving the ball: from a point of a layer piece, the shift by `4 d h` in the direction `σ eᵢ`
leaves `B_R`. -/
theorem shift_notMem_ball {R h : ℝ} (hh : 0 < h) (h4 : 4 * h ≤ R) {i : Fin d} {σ : ℝ}
    (hσ : σ ^ 2 = 1) {x : Vec d} (hx : x ∈ layerPiece R h i σ) :
    x + (4 * (d + 1) * h) • (σ • unitVector i) ∉ ball (0 : Vec d) R := by
  have hR : 0 < R := by linarith
  obtain ⟨-, hQ1, hQ2, ha⟩ := hx
  rw [mem_ball_zero_iff hR, smul_smul, euclideanSq_add_smul_unitVector, not_lt]
  set a := σ * x i with hadef
  set Q := euclideanSq x
  have ha2 : a ^ 2 = x i ^ 2 := by rw [hadef, mul_pow, hσ, one_mul]
  have hR2 : 0 < R - 2 * h := by linarith
  have hQpos : 0 < Q := lt_of_lt_of_le (by positivity) hQ1
  have hd : (1 : ℝ) ≤ d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · exfalso
      have hd0 : (d : ℝ) = 0 := by exact_mod_cast h0
      rw [hd0, zero_mul] at hQ2
      linarith
    · exact_mod_cast h0
  have hda2 : (R - 2 * h) ^ 2 ≤ (d * a) ^ 2 := by
    have : Q ≤ d ^ 2 * a ^ 2 := by
      rw [ha2]; nlinarith [sq_nonneg (x i)]
    nlinarith
  have hda0 : 0 ≤ d * a := mul_nonneg (by linarith) ha
  have hda : R - 2 * h ≤ d * a := by
    by_contra hc
    push Not at hc
    nlinarith
  have key : 2 * (4 * (d + 1) * h * σ) * x i = 8 * h * (d * a) + 8 * h * a := by
    rw [hadef]; ring
  rw [key]
  nlinarith [mul_le_mul_of_nonneg_left hda (by linarith : (0 : ℝ) ≤ 8 * h),
    sq_nonneg (4 * (d + 1) * h * σ), mul_nonneg hh.le ha]

/-- The layer pieces cover the boundary layer. -/
theorem exists_layerPiece {R h : ℝ} (h2 : 0 < R - 2 * h) {x : Vec d}
    (hx : x ∈ ball (0 : Vec d) R) (hL : (R - 2 * h) ^ 2 ≤ euclideanSq x) :
    ∃ i : Fin d, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ x ∈ layerPiece R h i σ := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : euclideanSq x = 0 := by simp [euclideanSq, dot, hemp]
    nlinarith
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => x j ^ 2) hne
  have hQ : euclideanSq x ≤ d * x i ^ 2 := by
    unfold euclideanSq dot
    calc ∑ j, x j * x j ≤ ∑ _j : Fin d, x i ^ 2 :=
          Finset.sum_le_sum fun j hj => by rw [← sq]; exact hi j hj
      _ = d * x i ^ 2 := by simp
  by_cases hs : 0 ≤ x i
  · exact ⟨i, 1, Or.inl rfl, hx, hL, hQ, by simpa using hs⟩
  · exact ⟨i, -1, Or.inr rfl, hx, hL, hQ, by linarith⟩

/-! ## Cutoffs of the ball `B_R` at distance `h` from the boundary -/

/-- The cutoff equal to `1` on `B_{R-2h}` and supported in `B_{R-h}`. -/
def layerCutoff (R h : ℝ) : Vec d → ℝ := PDE.canonicalBallCutoff (0 : Vec d) (R - 2 * h) (R - h)

section LayerCutoff

variable {R h : ℝ} (hh : 0 < h) (h4 : 4 * h ≤ R)
include hh h4

theorem layerCutoff_contDiff : ContDiff ℝ 1 (layerCutoff (d := d) R h) :=
  (PDE.canonicalBallCutoff_smooth (0 : Vec d) (by linarith) (by linarith)).of_le (by simp)

theorem layerCutoff_hasCompactSupport : HasCompactSupport (layerCutoff (d := d) R h) :=
  PDE.canonicalBallCutoff_hasCompactSupport (by linarith) (by linarith)

theorem tsupport_layerCutoff_subset : tsupport (layerCutoff (d := d) R h) ⊆ ball (0 : Vec d) R := by
  intro x hx
  have h1 := PDE.canonicalBallCutoff_tsupport_subset_outer (x₀ := (0 : Vec d))
    (r := R - 2 * h) (R := R - h) (by linarith) (by linarith) hx
  simp only [PDE.euclideanBall, PDE.euclideanSqDist, sub_zero, Set.mem_ofPred_eq] at h1
  rw [mem_ball_zero_iff (by linarith)]
  have h2 : euclideanSq x = PDE.vecNormSq x := rfl
  rw [h2]
  nlinarith

theorem layerCutoff_eq_one {x : Vec d} (hx : euclideanSq x < (R - 2 * h) ^ 2) :
    layerCutoff R h x = 1 :=
  PDE.canonicalBallCutoff_eq_one_on_inner (by linarith) (by linarith)
    (by simpa [PDE.euclideanBall, PDE.euclideanSqDist] using
      (show PDE.vecNormSq x < (R - 2 * h) ^ 2 from hx))

theorem spaceGradC1_layerCutoff_eq_zero {x : Vec d} (hx : euclideanSq x < (R - 2 * h) ^ 2) :
    PDE.spaceGradC1 (layerCutoff R h) x = 0 := by
  have hopen : IsOpen {y : Vec d | euclideanSq y < (R - 2 * h) ^ 2} :=
    isOpen_lt continuous_euclideanSq continuous_const
  have hev : layerCutoff (d := d) R h =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy => layerCutoff_eq_one hh h4 hy
  funext j
  simp [PDE.spaceGradC1, hev.fderiv_eq]

theorem abs_spaceGradC1_layerCutoff_le (x : Vec d) (j : Fin d) :
    |PDE.spaceGradC1 (layerCutoff R h) x j| ≤ 32 / h := by
  have hb := PDE.canonicalBallCutoff_gradient_bound (x₀ := (0 : Vec d)) (r := R - 2 * h)
    (R := R - h) (by linarith) (by linarith) x
  rw [show R - h - (R - 2 * h) = h by ring] at hb
  exact (PDE.abs_apply_le_vecEuclideanNorm _ j).trans hb

end LayerCutoff

/-! ## The boundary layer estimate on the ball -/

/-- The boundary layer `{(R - 2h)² ≤ |x|²}`. -/
def layer (R h : ℝ) : Set (Vec d) := {x | (R - 2 * h) ^ 2 ≤ euclideanSq x}

theorem measurableSet_layer (R h : ℝ) : MeasurableSet (layer (d := d) R h) :=
  measurableSet_le measurable_const continuous_euclideanSq.measurable

/-- **Boundary layer estimate on `B_R`** for `w ∈ H¹₀(B_R)` with gradient `g`:
`∫_{B_R ∩ {|x| ≥ R - 2h}} w² ≤ 8 (4(d+1)h)² ∫_{B_R} |g|²`, by covering the layer with the pieces
`layerPiece` and the estimate `H01_integral_sq_le_of_shift` on each. -/
theorem H01_layer_integral_le {R h : ℝ} (hh : 0 < h) (h4 : 4 * h ≤ R) {w : Vec d → ℝ}
    {g : Vec d → Vec d} (hw : H01 (ball (0 : Vec d) R) w g) :
    ∫ x in ball (0 : Vec d) R, (layer R h).indicator (fun x => w x ^ 2) x ≤
      8 * (4 * (d + 1) * h) ^ 2 * ∫ x in ball (0 : Vec d) R, euclideanSq (g x) := by
  have hR : 0 < R := by linarith
  set U := ball (0 : Vec d) R with hUdef
  have hU : MeasurableSet U := measurableSet_ball_zero hR
  set ℓ : ℝ := 4 * (d + 1) * h with hℓdef
  have hℓ : 0 < ℓ := by positivity
  have hw2 : Integrable (fun x => w x ^ 2) (volume.restrict U) := hw.1.integrable_sq
  have hgi : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict U) := fun i =>
    hw.2.1.of_le ((continuous_apply i).comp_aestronglyMeasurable hw.2.1.aestronglyMeasurable)
      (Eventually.of_forall fun x => norm_le_pi_norm (g x) i)
  have hP : ∀ i (σ : ℝ), MeasurableSet (layerPiece R h i σ : Set (Vec d)) :=
    fun i σ => measurableSet_layerPiece hR i σ
  have hPU : ∀ i (σ : ℝ), (layerPiece R h i σ : Set (Vec d)) ⊆ U := fun i σ x hx => hx.1
  have hpiece : ∀ i (σ : ℝ), (σ = 1 ∨ σ = -1) →
      ∫ x in U, (layerPiece R h i σ).indicator (fun x => w x ^ 2) x ≤
        4 * ℓ ^ 2 * ∫ x in U, g x i ^ 2 := by
    intro i σ hσ
    have hσ2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> simp [h]
    rw [integral_indicator (hP i σ), Measure.restrict_restrict (hP i σ),
      Set.inter_eq_left.2 (hPU i σ)]
    exact H01_integral_sq_le_of_shift hw i hσ2 hℓ (hP i σ) (hPU i σ)
      fun x hx => shift_notMem_ball hh h4 hσ2 hx
  have hind : ∀ i (σ : ℝ), Integrable ((layerPiece R h i σ).indicator (fun x => w x ^ 2))
      (volume.restrict U) := fun i σ => hw2.indicator (hP i σ)
  have hsum : Integrable (fun x => ∑ i, ((layerPiece R h i 1).indicator (fun x => w x ^ 2) x +
      (layerPiece R h i (-1)).indicator (fun x => w x ^ 2) x)) (volume.restrict U) :=
    integrable_finsetSum _ fun i _ => (hind i 1).add (hind i (-1))
  calc ∫ x in U, (layer R h).indicator (fun x => w x ^ 2) x
      ≤ ∫ x in U, ∑ i, ((layerPiece R h i 1).indicator (fun x => w x ^ 2) x +
          (layerPiece R h i (-1)).indicator (fun x => w x ^ 2) x) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
          Set.indicator_nonneg (fun _ _ => sq_nonneg _) x) hsum ?_
        filter_upwards [ae_restrict_mem hU] with x hxU
        by_cases hxL : x ∈ layer R h
        · obtain ⟨i, σ, hσ, hxP⟩ := exists_layerPiece (by linarith) hxU hxL
          rw [Set.indicator_of_mem hxL]
          have hterm : w x ^ 2 ≤ (layerPiece R h i 1).indicator (fun x => w x ^ 2) x +
              (layerPiece R h i (-1)).indicator (fun x => w x ^ 2) x := by
            rcases hσ with rfl | rfl
            · rw [Set.indicator_of_mem hxP]
              linarith [Set.indicator_nonneg (fun y (_ : y ∈ layerPiece R h i (-1)) =>
                sq_nonneg (w y)) x]
            · rw [Set.indicator_of_mem hxP (f := fun x => w x ^ 2)]
              linarith [Set.indicator_nonneg (fun y (_ : y ∈ layerPiece R h i 1) =>
                sq_nonneg (w y)) x]
          refine hterm.trans (Finset.single_le_sum (f := fun i =>
            (layerPiece R h i 1).indicator (fun x => w x ^ 2) x +
              (layerPiece R h i (-1)).indicator (fun x => w x ^ 2) x) (fun j _ => ?_)
            (Finset.mem_univ i))
          exact add_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) x)
            (Set.indicator_nonneg (fun _ _ => sq_nonneg _) x)
        · rw [Set.indicator_of_notMem hxL]
          exact Finset.sum_nonneg fun j _ => add_nonneg
            (Set.indicator_nonneg (fun _ _ => sq_nonneg _) x)
            (Set.indicator_nonneg (fun _ _ => sq_nonneg _) x)
    _ = ∑ i, ((∫ x in U, (layerPiece R h i 1).indicator (fun x => w x ^ 2) x) +
          ∫ x in U, (layerPiece R h i (-1)).indicator (fun x => w x ^ 2) x) := by
        exact (integral_finsetSum _ fun i _ => (hind i 1).add (hind i (-1))).trans
          (Finset.sum_congr rfl fun i _ => integral_add (hind i 1) (hind i (-1)))
    _ ≤ ∑ i, (8 * ℓ ^ 2 * ∫ x in U, g x i ^ 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := hpiece i 1 (Or.inl rfl)
        have h2 := hpiece i (-1) (Or.inr rfl)
        linarith
    _ = 8 * ℓ ^ 2 * ∫ x in U, euclideanSq (g x) := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ => (hgi i).integrable_sq]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [euclideanSq, dot, sq]

theorem integrable_euclideanSq_grad {U : Set (Vec d)} {T : ℝ} (u : PDE.ParH1Function U (Icc 0 T))
    {J : Set ℝ} (hJ : J ⊆ Icc 0 T) :
    IntegrableOn (fun z => euclideanSq (u.grad z)) (U ×ˢ J) := by
  have hμ : volume.restrict (U ×ˢ J) ≤ volume.restrict (U ×ˢ Icc 0 T) :=
    Measure.restrict_mono (Set.prod_mono subset_rfl hJ) le_rfl
  exact integrable_vecDot (fun i => (u.gradMemL2 i).mono_measure hμ)
    (fun i => (u.gradMemL2 i).mono_measure hμ)

/-- **The boundary layer estimate in space-time**, for `u` with `u(·, τ) ∈ H¹₀(B_R)` for almost
every `τ ∈ J`. -/
theorem spacetime_layer_le {R h : ℝ} (hh : 0 < h) (h4 : 4 * h ≤ R) {T : ℝ}
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc 0 T)) {J : Set ℝ} (hJ : J ⊆ Icc 0 T)
    (hH01 : ∀ᵐ τ ∂(volume.restrict J),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ)) :
    ∫ z in ball (0 : Vec d) R ×ˢ J, (layer R h).indicator (fun _ => (1 : ℝ)) z.1 * u.toFun z ^ 2 ≤
      8 * (4 * (d + 1) * h) ^ 2 * ∫ z in ball (0 : Vec d) R ×ˢ J, euclideanSq (u.grad z) := by
  have hμ : volume.restrict ((ball (0 : Vec d) R) ×ˢ J) ≤ volume.restrict ((ball (0 : Vec d) R) ×ˢ Icc 0 T) :=
    Measure.restrict_mono (Set.prod_mono subset_rfl hJ) le_rfl
  have hu2 : Integrable (fun z => u.toFun z ^ 2) (volume.restrict ((ball (0 : Vec d) R) ×ˢ J)) :=
    (u.memL2.mono_measure hμ).integrable_sq
  have hI1 : IntegrableOn (fun z => (layer R h).indicator (fun _ => (1 : ℝ)) z.1 * u.toFun z ^ 2)
      ((ball (0 : Vec d) R) ×ˢ J) :=
    hu2.bdd_mul (c := 1) (((measurable_const.indicator (measurableSet_layer R h)).comp
      measurable_fst).aestronglyMeasurable) (Eventually.of_forall fun z => by
        by_cases hz : z.1 ∈ layer R h <;> simp [Set.indicator, hz])
  have hI2 := integrable_euclideanSq_grad u hJ
  have hs1 := PDE.Parabolic.WeakSlice.integral_prod_slices hI1
  have hs2 := PDE.Parabolic.WeakSlice.integral_prod_slices hI2
  rw [hs1.2, hs2.2, ← integral_const_mul]
  refine setIntegral_mono_ae_restrict hs1.1 (hs2.1.const_mul _) ?_
  filter_upwards [hH01] with τ hτ
  have hL := H01_layer_integral_le hh h4 hτ
  refine le_trans (le_of_eq ?_) hL
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ layer R h <;> simp [Set.indicator, hx, PDE.parSlice]

/-- Pointwise algebra of the error term: `|F'(s)| ≤ C|s|`, `|qⱼ| ≤ G` give
`|F'(s) f·q| ≤ (CG/2)(d μ s² + |f|²/μ)`. -/
theorem abs_mul_vecDot_le {C G μ s Fp : ℝ} (f q : Vec d) (hC : 0 ≤ C) (hG : 0 ≤ G) (hμ : 0 < μ)
    (hFp : |Fp| ≤ C * |s|) (hq : ∀ j, |q j| ≤ G) :
    |Fp * PDE.vecDot f q| ≤ C * G / 2 * (d * μ * s ^ 2 + euclideanSq f / μ) := by
  have h1 : |PDE.vecDot f q| ≤ ∑ j, |f j| * G := by
    unfold PDE.vecDot
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hq j) (abs_nonneg _)
  have h2 : ∀ j, |s| * |f j| ≤ (μ * s ^ 2 + f j * f j / μ) / 2 := by
    intro j
    have hs2 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
    have hf2 : f j * f j = |f j| ^ 2 := by rw [sq_abs]; ring
    rw [hs2, hf2]
    have e : (μ * |s| ^ 2 + |f j| ^ 2 / μ) / 2 - |s| * |f j| =
        (μ * |s| - |f j|) ^ 2 / (2 * μ) := by
      field_simp
      ring
    nlinarith [div_nonneg (sq_nonneg (μ * |s| - |f j|)) (by positivity : (0 : ℝ) ≤ 2 * μ)]
  have hsum : ∑ j, (μ * s ^ 2 + f j * f j / μ) / 2 = (d * μ * s ^ 2 + euclideanSq f / μ) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_div]
    simp [euclideanSq, dot]
    ring
  rw [abs_mul]
  calc |Fp| * |PDE.vecDot f q| ≤ C * |s| * ∑ j, |f j| * G :=
        mul_le_mul hFp h1 (abs_nonneg _) (by positivity)
    _ = C * G * ∑ j, |s| * |f j| := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ C * G * ∑ j, (μ * s ^ 2 + f j * f j / μ) / 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h2 j) (by positivity)
    _ = C * G / 2 * (d * μ * s ^ 2 + euclideanSq f / μ) := by rw [hsum]; ring

/-! ## The contraction estimate -/

theorem euclideanSq_nonneg_mp (v : Vec d) : 0 ≤ euclideanSq v := by
  unfold euclideanSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem continuous_euclideanNorm : Continuous (euclideanNorm : Vec d → ℝ) :=
  Real.continuous_sqrt.comp continuous_euclideanSq

theorem isOpen_ball_zero (R : ℝ) : IsOpen (ball (0 : Vec d) R) :=
  isOpen_lt (continuous_euclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

theorem volume_ball_zero_lt_top (R : ℝ) : volume (ball (0 : Vec d) R) < ⊤ := by
  have hR : 0 < |R| + 1 := by positivity
  refine lt_of_le_of_lt (measure_mono fun x hx => ?_)
    (measure_closedBall_lt_top (x := (0 : Vec d)) (r := |R| + 1))
  have hx' : euclideanSq x < (|R| + 1) ^ 2 := (mem_ball_zero_iff hR x).1 (by
    simp only [ball, Set.mem_ofPred_eq] at hx ⊢; linarith [le_abs_self R])
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg hR.le).2 fun i => ?_
  rw [Real.norm_eq_abs]
  have hi : x i ^ 2 ≤ euclideanSq x := by
    unfold euclideanSq dot
    have := Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
      (Finset.mem_univ i)
    simpa [sq] using this
  exact (abs_lt_of_sq_lt_sq (hi.trans_lt hx') hR.le).le

theorem spaceGradC1_sq {ζ : Vec d → ℝ} (hζ : Differentiable ℝ ζ) (x : Vec d) :
    PDE.spaceGradC1 (fun y => ζ y ^ 2) x = (2 * ζ x) • PDE.spaceGradC1 ζ x := by
  funext j
  have h := (hζ x).hasFDerivAt.pow 2
  simp only [PDE.spaceGradC1, h.fderiv, Pi.smul_apply, smul_eq_mul,
    smul_apply]
  norm_num

theorem integrableOn_cutoff_F {U : Set (Vec d)} (hU : MeasurableSet U) {T : ℝ}
    (u : PDE.ParH1Function U (Icc 0 T)) {F : ℝ → ℝ} {L : NNReal} (hFL : LipschitzWith L F)
    (hF0 : F 0 = 0) {ζ : Vec d → ℝ} (hζ : Continuous ζ) (hζc : HasCompactSupport ζ)
    (hζU : tsupport ζ ⊆ U) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    IntegrableOn (fun x => ζ x ^ 2 * F (u.toFun (x, τ))) U := by
  obtain ⟨C, hC⟩ := hζ.bounded_above_of_compact_support hζc
  have hK : IsCompact (tsupport ζ) := hζc
  have : IsFiniteMeasure (volume.restrict (tsupport ζ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hKi : IntegrableOn (fun x => ζ x ^ 2 * F (u.toFun (x, τ))) (tsupport ζ) :=
    ((hFL.comp_memLp hF0 (u.sliceL2loc τ hτ _ hK hζU)).integrable one_le_two).bdd_mul
      (hζ.pow 2).aestronglyMeasurable (c := C ^ 2) (Eventually.of_forall fun x => by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hC x) 2)
  exact hKi.of_forall_sdiff_eq_zero hU fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx.2]; ring

/-- The flux `a∇u`. -/
def flux (a : CoefficientField d Λ) {U : Set (Vec d)} {I : Set ℝ} (u : PDE.ParH1Function U I)
    (z : Vec d × ℝ) : Vec d :=
  PDE.matVecMul (a z.1) (u.grad z)

theorem vecDot_flux_grad_nonneg (a : CoefficientField d Λ) {U : Set (Vec d)} {I : Set ℝ}
    (u : PDE.ParH1Function U I) (z : Vec d × ℝ) :
    0 ≤ PDE.vecDot (flux a u z) (u.grad z) := by
  have h := (a.elliptic z.1 (u.grad z)).1
  have e : PDE.vecDot (flux a u z) (u.grad z) = dot (u.grad z) ((a z.1).mulVec (u.grad z)) := by
    simp only [flux, PDE.vecDot, PDE.matVecMul, dot, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [e]
  refine le_trans ?_ h
  exact euclideanSq_nonneg_mp _

/-- **The cutoff moment at time `t`**: with `ζ` the cutoff of `B_R` at distance `h`, and `μ > 0`,
`∫ ζ² F(u(·, t)) ≤ 32 C (128 d (d+1)² μ ∫∫ |∇u|² + μ⁻¹ ∫∫_{layer} |a∇u|²)`. The renormalized slab
identity, the sign of the term with `F''`, the pointwise algebra and the boundary layer estimate. -/
theorem moment_layerCutoff_le (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {R h : ℝ} (hh : 0 < h)
    (h4 : 4 * h ≤ R) {T : ℝ} (u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc 0 T))
    (hu : IsParabolicSolution a (ball (0 : Vec d) R) (Icc 0 T) u (fun _ => 0)) {t : ℝ}
    (ht : t ∈ Icc 0 T) (h0t : 0 < t)
    (hH01 : ∀ᵐ τ ∂(volume.restrict (Ioo 0 t)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ))
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {L : NNReal} (hFL : LipschitzWith L F) (hF0 : F 0 = 0)
    (hF' : ∃ C : NNReal, ∀ s, |deriv F s| ≤ C) (hF'' : ∃ C : NNReal, ∀ s, |deriv (deriv F) s| ≤ C)
    (hF''nn : ∀ s, 0 ≤ deriv (deriv F) s) {CF : ℝ} (hCF : 0 ≤ CF)
    (hF'lin : ∀ s, |deriv F s| ≤ CF * |s|)
    (hinit : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), F (u.toFun (x, 0)) = 0)
    {μ : ℝ} (hμ : 0 < μ) :
    moment u F (fun x => layerCutoff R h x ^ 2) t ≤
      32 * CF * (128 * d * (d + 1) ^ 2 * μ *
        (∫ z in ball (0 : Vec d) R ×ˢ Ioo 0 t, euclideanSq (u.grad z)) +
        1 / μ * ∫ z in ball (0 : Vec d) R ×ˢ Ioo 0 t,
          (layer R h).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z)) := by
  set ζ : Vec d → ℝ := layerCutoff R h with hζdef
  set ξ : Vec d → ℝ := fun x => ζ x ^ 2 with hξdef
  have hR : 0 < R := by linarith
  have hU : IsOpen (ball (0 : Vec d) R) := isOpen_ball_zero R
  have hUm : MeasurableSet (ball (0 : Vec d) R) := hU.measurableSet
  have hζ : ContDiff ℝ 1 ζ := layerCutoff_contDiff hh h4
  have hζc : HasCompactSupport ζ := layerCutoff_hasCompactSupport hh h4
  have hζU : tsupport ζ ⊆ (ball (0 : Vec d) R) := tsupport_layerCutoff_subset hh h4
  have hξ : ContDiff ℝ 1 ξ := hζ.pow 2
  have hξc : HasCompactSupport ξ := hζc.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  have hslab := moment_slab_identity hΛ a hU (volume_ball_zero_lt_top R) u hu hF hFL hF0 hF' hF''
    hζ hζc hζU ht h0t
  have hm0 : moment u F ξ 0 = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hinit] with x hx
    simp [hx]
  have hJ : Ioo 0 t ⊆ Icc 0 T := fun τ hτ => ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
  have hremI : IntegrableOn (remainder a u F ξ) ((ball (0 : Vec d) R) ×ˢ Ioo 0 t) :=
    (integrableOn_remainder hΛ a (volume_ball_zero_lt_top R) u hF hF' hF'' hξ hξc ht.2).mono_set
      (Set.prod_mono subset_rfl Ioo_subset_Ioc_self)
  have hmt : moment u F ξ t = -∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, remainder a u F ξ z := by
    rw [(PDE.Parabolic.WeakSlice.integral_prod_slices hremI).2]
    linarith
  -- the bound of `-r`
  set B : Vec d × ℝ → ℝ := fun z => 32 * CF * (d * μ / h ^ 2) *
      ((layer R h).indicator (fun _ => (1 : ℝ)) z.1 * u.toFun z ^ 2) +
    32 * CF / μ * ((layer R h).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z))
    with hBdef
  have hμT : volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t) ≤ volume.restrict ((ball (0 : Vec d) R) ×ˢ Icc 0 T) :=
    Measure.restrict_mono (Set.prod_mono subset_rfl hJ) le_rfl
  have hind : AEStronglyMeasurable (fun z : Vec d × ℝ =>
      (layer R h).indicator (fun _ => (1 : ℝ)) z.1) (volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t)) :=
    ((measurable_const.indicator (measurableSet_layer R h)).comp measurable_fst).aestronglyMeasurable
  have hindb : ∀ z : Vec d × ℝ, ‖(layer R h).indicator (fun _ => (1 : ℝ)) z.1‖ ≤ 1 := fun z => by
    by_cases hz : z.1 ∈ layer R h <;> simp [Set.indicator, hz]
  have hI1 : Integrable (fun z => (layer R h).indicator (fun _ => (1 : ℝ)) z.1 * u.toFun z ^ 2)
      (volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t)) :=
    (u.memL2.mono_measure hμT).integrable_sq.bdd_mul hind (c := 1)
      (Eventually.of_forall hindb)
  have hflux : ∀ i, MemLp (fun z => flux a u z i) 2 (volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t)) :=
    fun i => (memLp_flux hΛ a u i).mono_measure hμT
  have hI2 : Integrable (fun z => (layer R h).indicator (fun _ => (1 : ℝ)) z.1 *
      euclideanSq (flux a u z)) (volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t)) :=
    (integrable_vecDot hflux hflux).bdd_mul hind (c := 1) (Eventually.of_forall hindb)
  have hBI : Integrable B (volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t)) :=
    (hI1.const_mul _).add (hI2.const_mul _)
  have hpt : ∀ z, -remainder a u F ξ z ≤ B z := by
    intro z
    have hterm1 : 0 ≤ deriv (deriv F) (u.toFun z) * ξ z.1 *
        PDE.vecDot (PDE.matVecMul (a z.1) (u.grad z)) (u.grad z) :=
      mul_nonneg (mul_nonneg (hF''nn _) (sq_nonneg _)) (vecDot_flux_grad_nonneg a u z)
    have hgrad : PDE.spaceGradC1 ξ z.1 = (2 * ζ z.1) • PDE.spaceGradC1 ζ z.1 :=
      spaceGradC1_sq (hζ.differentiable one_ne_zero) z.1
    unfold remainder
    by_cases hz : z.1 ∈ layer R h
    · have hq : ∀ j, |PDE.spaceGradC1 ξ z.1 j| ≤ 64 / h := by
        intro j
        rw [hgrad, Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul]
        have h1 : |ζ z.1| ≤ 1 := by
          have h0 : 0 ≤ ζ z.1 := PDE.canonicalBallCutoff_nonneg _ _ _ _
          have h1' : ζ z.1 ≤ 1 := PDE.canonicalBallCutoff_le_one _ _ _ _
          rw [abs_of_nonneg h0]
          exact h1'
        have h2 := abs_spaceGradC1_layerCutoff_le hh h4 z.1 j
        calc |2| * |ζ z.1| * |PDE.spaceGradC1 ζ z.1 j| ≤ 2 * 1 * (32 / h) := by
              rw [abs_two]
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
                (abs_nonneg _) (by norm_num)
          _ = 64 / h := by ring
      have hE := abs_mul_vecDot_le (μ := μ / h) (flux a u z) (PDE.spaceGradC1 ξ z.1) hCF
        (by positivity) (by positivity) (hF'lin (u.toFun z)) hq
      have halg : CF * (64 / h) / 2 * (d * (μ / h) * u.toFun z ^ 2 +
          euclideanSq (flux a u z) / (μ / h)) = B z := by
        simp only [hBdef, Set.indicator_of_mem hz]
        field_simp
        ring
      rw [halg] at hE
      have := neg_abs_le (deriv F (u.toFun z) * PDE.vecDot (flux a u z) (PDE.spaceGradC1 ξ z.1))
      simp only [flux] at this hE
      linarith
    · have hz' : euclideanSq z.1 < (R - 2 * h) ^ 2 := lt_of_not_ge hz
      have hzero : PDE.spaceGradC1 ξ z.1 = 0 := by
        rw [hgrad, spaceGradC1_layerCutoff_eq_zero hh h4 hz', smul_zero]
      have hB0 : B z = 0 := by simp [hBdef, Set.indicator_of_notMem hz]
      have hv0 : PDE.vecDot (PDE.matVecMul (a z.1) (u.grad z)) 0 = 0 := by simp [PDE.vecDot]
      rw [hzero, hB0, hv0, mul_zero, add_zero]
      linarith
  have hmono : -∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, remainder a u F ξ z ≤ ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, B z := by
    rw [← integral_neg]
    exact integral_mono hremI.neg hBI hpt
  have hBint : ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, B z = 32 * CF * (d * μ / h ^ 2) *
      (∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, (layer R h).indicator (fun _ => (1 : ℝ)) z.1 * u.toFun z ^ 2) +
      32 * CF / μ * ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t,
        (layer R h).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z) := by
    rw [integral_add (hI1.const_mul _) (hI2.const_mul _), integral_const_mul,
      integral_const_mul]
  have hP := spacetime_layer_le hh h4 u hJ hH01
  have hE0 : 0 ≤ ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, euclideanSq (u.grad z) :=
    integral_nonneg fun z => euclideanSq_nonneg_mp _
  have hc : 0 ≤ 32 * CF * (d * μ / h ^ 2) := by positivity
  have hP' := mul_le_mul_of_nonneg_left hP hc
  calc moment u F ξ t ≤ ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, B z := by rw [hmt]; exact hmono
    _ ≤ 32 * CF * (d * μ / h ^ 2) * (8 * (4 * (d + 1) * h) ^ 2 *
          ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, euclideanSq (u.grad z)) +
        32 * CF / μ * ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t,
          (layer R h).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z) := by
        rw [hBint]
        linarith
    _ = _ := by
        field_simp
        ring

/-- **Renormalized contraction on a ball with zero lateral data.** Let `u` solve
`(∂ₜ - ∇·a∇)u = 0` in `(0, T) × B_R` with `u(·, τ) ∈ H¹₀(B_R)` for almost every `τ`, and let
`F ≥ 0` be convex, `C²`, with `F(0) = 0`, bounded `F'` and `F''`, and `|F'(s)| ≤ C|s|`. If
`F(u(·, 0)) = 0` then `F(u(·, t)) = 0` almost everywhere, for every `t ∈ [0, T]`. -/
theorem ae_F_eq_zero (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {R : ℝ} (hR : 0 < R) {T : ℝ}
    (u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc 0 T))
    (hu : IsParabolicSolution a (ball (0 : Vec d) R) (Icc 0 T) u (fun _ => 0))
    (hH01 : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ))
    {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) {L : NNReal} (hFL : LipschitzWith L F) (hF0 : F 0 = 0)
    (hF' : ∃ C : NNReal, ∀ s, |deriv F s| ≤ C) (hF'' : ∃ C : NNReal, ∀ s, |deriv (deriv F) s| ≤ C)
    (hFnn : ∀ s, 0 ≤ F s) (hF''nn : ∀ s, 0 ≤ deriv (deriv F) s) {CF : ℝ} (hCF : 0 ≤ CF)
    (hF'lin : ∀ s, |deriv F s| ≤ CF * |s|)
    (hinit : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), F (u.toFun (x, 0)) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), F (u.toFun (x, t)) = 0 := by
  rcases ht.1.lt_or_eq with h0t | h0t
  swap
  · subst h0t; exact hinit
  have hH01t : ∀ᵐ τ ∂(volume.restrict (Ioo 0 t)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ) :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hH01
  set E : ℝ := ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, euclideanSq (u.grad z)
  set K : ℝ := 32 * CF * (128 * d * (d + 1) ^ 2 * E)
  -- the radii exhausting `B_R`
  have hU : (ball (0 : Vec d) R) = ⋃ n : ℕ, ball (0 : Vec d) (R - R / (n + 2)) := by
    ext x
    simp only [Set.mem_iUnion, ball, Set.mem_ofPred_eq]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt (R / (R - euclideanNorm (x - 0)))
      refine ⟨n, ?_⟩
      have hpos : 0 < R - euclideanNorm (x - 0) := by linarith
      have h1 : R / (R - euclideanNorm (x - 0)) < n + 2 := by linarith
      have h2 : R / (n + 2) < R - euclideanNorm (x - 0) := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hpos] at h1
        linarith
      linarith
    · rintro ⟨n, hn⟩
      have : 0 < R / (n + 2) := by positivity
      linarith
  suffices hsuff : ∀ n : ℕ, ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (R - R / (n + 2)))),
      F (u.toFun (x, t)) = 0 by
    have := (ae_restrict_iUnion_iff _ _).2 hsuff
    rwa [← hU] at this
  intro n
  set r : ℝ := R - R / (n + 2) with hrdef
  have hr : 0 < r := by
    have : R / (n + 2) < R := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hrR : r < R := by
    have : 0 < R / (n + 2) := by positivity
    linarith
  set c : ℝ := min (R / 4) ((R - r) / 2) with hcdef
  have hc : 0 < c := lt_min (by linarith) (by linarith)
  -- the cutoffs at distance `h ≤ c` are `1` on `B_r`
  have hcut : ∀ h, 0 < h → h ≤ c → ∀ x ∈ ball (0 : Vec d) r, layerCutoff R h x = 1 := by
    intro h hh hhc x hx
    have h4 : 4 * h ≤ R := by have := min_le_left (R / 4) ((R - r) / 2); linarith
    refine layerCutoff_eq_one hh h4 ?_
    have hx' := (mem_ball_zero_iff hr x).1 hx
    have : r ≤ R - 2 * h := by have := min_le_right (R / 4) ((R - r) / 2); linarith
    nlinarith
  have hrU : ball (0 : Vec d) r ⊆ (ball (0 : Vec d) R) := fun x hx => by
    simp only [ball, Set.mem_ofPred_eq] at hx ⊢; linarith
  have hrm : MeasurableSet (ball (0 : Vec d) r) := (isOpen_ball_zero r).measurableSet
  -- `∫_{B_r} F(u(t))` is bounded by the cutoff moments
  have hFr : ∀ h, 0 < h → h ≤ c →
      IntegrableOn (fun x => F (u.toFun (x, t))) (ball (0 : Vec d) r) ∧
      ∫ x in ball (0 : Vec d) r, F (u.toFun (x, t)) ≤
        moment u F (fun x => layerCutoff R h x ^ 2) t := by
    intro h hh hhc
    have h4 : 4 * h ≤ R := by have := min_le_left (R / 4) ((R - r) / 2); linarith
    have hint := integrableOn_cutoff_F (isOpen_ball_zero R).measurableSet u hFL hF0
      (layerCutoff_contDiff hh h4).continuous (layerCutoff_hasCompactSupport hh h4)
      (tsupport_layerCutoff_subset hh h4) (τ := t) ⟨h0t.le, ht.2⟩
    have heq : ∀ x ∈ ball (0 : Vec d) r,
        layerCutoff R h x ^ 2 * F (u.toFun (x, t)) = F (u.toFun (x, t)) := fun x hx => by
      rw [hcut h hh hhc x hx]; ring
    have hintr : IntegrableOn (fun x => F (u.toFun (x, t))) (ball (0 : Vec d) r) :=
      (hint.mono_set hrU).congr_fun heq hrm
    refine ⟨hintr, ?_⟩
    rw [← setIntegral_congr_fun hrm heq]
    exact setIntegral_mono_set hint (Eventually.of_forall fun x =>
      mul_nonneg (sq_nonneg _) (hFnn _)) (Eventually.of_forall hrU)
  have hFrI := (hFr c hc le_rfl).1
  -- the layer term tends to zero
  set hs : ℕ → ℝ := fun k => c / (k + 1)
  have hspos : ∀ k, 0 < hs k := fun k => by positivity
  have hsle : ∀ k, hs k ≤ c := fun k => div_le_self hc.le (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  have hs0 : Tendsto hs atTop (𝓝 0) :=
    ((tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat 1)).congr
      fun k => by simp [hs]
  have hJ : Ioo 0 t ⊆ Icc 0 T := fun τ hτ => ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
  have hμT : volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t) ≤ volume.restrict ((ball (0 : Vec d) R) ×ˢ Icc 0 T) :=
    Measure.restrict_mono (Set.prod_mono subset_rfl hJ) le_rfl
  have hflux : Integrable (fun z => euclideanSq (flux a u z)) (volume.restrict ((ball (0 : Vec d) R) ×ˢ Ioo 0 t)) :=
    integrable_vecDot (fun i => (memLp_flux hΛ a u i).mono_measure hμT)
      (fun i => (memLp_flux hΛ a u i).mono_measure hμT)
  have hlayer : Tendsto (fun k => ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t,
      (layer R (hs k)).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z))
      atTop (𝓝 0) := by
    have hlim0 : Tendsto (fun k => ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t,
        (layer R (hs k)).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z))
        atTop (𝓝 (∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, (0 : ℝ))) := ?_
    · rwa [integral_zero] at hlim0
    refine tendsto_integral_of_dominated_convergence (fun z => euclideanSq (flux a u z))
      (fun k => (((measurable_const.indicator (measurableSet_layer R (hs k))).comp
        measurable_fst).aestronglyMeasurable).mul hflux.aestronglyMeasurable) hflux
      (fun k => Eventually.of_forall fun z => ?_) ?_
    · have hnn : 0 ≤ euclideanSq (flux a u z) := euclideanSq_nonneg_mp _
      by_cases hz : z.1 ∈ layer R (hs k)
      · simp [Set.indicator, hz, abs_of_nonneg hnn]
      · simpa [Set.indicator, hz] using hnn
    · filter_upwards [ae_restrict_mem ((isOpen_ball_zero R).measurableSet.prod measurableSet_Ioo)]
        with z hz
      have hzU := (mem_ball_zero_iff hR z.1).1 hz.1
      have hlim : Tendsto (fun k => (R - 2 * hs k) ^ 2) atTop (𝓝 (R ^ 2)) := by
        have := ((tendsto_const_nhds (x := R)).sub (hs0.const_mul 2)).pow 2
        simpa using this
      have hev := hlim.eventually (lt_mem_nhds hzU)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with k hk
      have : z.1 ∉ layer R (hs k) := fun hm => by
        simp only [layer, Set.mem_ofPred_eq] at hm; linarith
      simp [Set.indicator_of_notMem this]
  -- for every `μ > 0`, `∫_{B_r} F(u(t)) ≤ K μ`
  have hbound : ∀ μ, 0 < μ → ∫ x in ball (0 : Vec d) r, F (u.toFun (x, t)) ≤ K * μ := by
    intro μ hμ
    have hstep : ∀ k, ∫ x in ball (0 : Vec d) r, F (u.toFun (x, t)) ≤
        32 * CF * (128 * d * (d + 1) ^ 2 * μ * E + 1 / μ * ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t,
          (layer R (hs k)).indicator (fun _ => (1 : ℝ)) z.1 * euclideanSq (flux a u z)) := by
      intro k
      have h4 : 4 * hs k ≤ R := by
        have := min_le_left (R / 4) ((R - r) / 2); linarith [hsle k]
      exact (hFr (hs k) (hspos k) (hsle k)).2.trans (moment_layerCutoff_le hΛ a (hspos k) h4 u hu
        ht h0t hH01t hF hFL hF0 hF' hF'' hF''nn hCF hF'lin hinit hμ)
    have hlim : Tendsto (fun k => 32 * CF * (128 * d * (d + 1) ^ 2 * μ * E + 1 / μ *
        ∫ z in (ball (0 : Vec d) R) ×ˢ Ioo 0 t, (layer R (hs k)).indicator (fun _ => (1 : ℝ)) z.1 *
          euclideanSq (flux a u z))) atTop (𝓝 (K * μ)) := by
      have := ((tendsto_const_nhds (x := 128 * (d : ℝ) * (d + 1) ^ 2 * μ * E)).add
        (hlayer.const_mul (1 / μ))).const_mul (32 * CF)
      convert this using 2
      simp only [K]; ring
    exact ge_of_tendsto' hlim hstep
  have hle0 : ∫ x in ball (0 : Vec d) r, F (u.toFun (x, t)) ≤ 0 := by
    have hlim : Tendsto (fun μ => K * μ) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_const_mul K).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun μ hμ => hbound μ hμ)
  have hzero : ∫ x in ball (0 : Vec d) r, F (u.toFun (x, t)) = 0 :=
    le_antisymm hle0 (integral_nonneg fun x => hFnn _)
  exact (integral_eq_zero_iff_of_nonneg (fun x => hFnn _) hFrI).1 hzero

/-! ## The weak minimum and maximum principles -/

open PDE.Parabolic.Cauchy.Energy in
/-- `F_ε(M - u(·, t)) = 0` for the profile `F_ε` of the negative part (the library's
`cauchyNegativeEnergy ε`), if `u(·, 0) ≤ M` and `M ≥ 0`: `ae_F_eq_zero` for `s ↦ F_ε(M - s)`. -/
theorem ae_negativeEnergy_sub_eq_zero (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {R : ℝ}
    (hR : 0 < R) {T : ℝ} (u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc 0 T))
    (hu : IsParabolicSolution a (ball (0 : Vec d) R) (Icc 0 T) u (fun _ => 0))
    (hH01 : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ))
    {M : ℝ} (hM : 0 ≤ M) {ε : ℝ} (hε : 0 < ε)
    (hinit : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), u.toFun (x, 0) ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)),
      cauchyNegativeEnergy ε (M - u.toFun (x, t)) = 0 := by
  set G : ℝ → ℝ := fun s => cauchyNegativeEnergy ε (M - s) with hGdef
  have hG1 : ∀ s, HasDerivAt G (-cauchyNegativeFirstIntegral ε (M - s)) s := fun s => by
    have h := (cauchyNegativeEnergy_hasDerivAt ε hε (M - s)).comp s
      ((hasDerivAt_id' s).const_sub M)
    rw [mul_neg_one] at h
    exact h
  have hdG : deriv G = fun s => -cauchyNegativeFirstIntegral ε (M - s) :=
    funext fun s => (hG1 s).deriv
  have hG2 : ∀ s, HasDerivAt (fun s => -cauchyNegativeFirstIntegral ε (M - s))
      (cauchyNegativeSource ε (M - s)) s := fun s => by
    have h := ((cauchyNegativeFirstIntegral_hasDerivAt ε hε (M - s)).comp s
      ((hasDerivAt_id' s).const_sub M)).neg
    rw [mul_neg_one, neg_neg] at h
    exact h
  have hddG : deriv (deriv G) = fun s => cauchyNegativeSource ε (M - s) := by
    rw [hdG]; exact funext fun s => (hG2 s).deriv
  have hGc : ContDiff ℝ 2 G :=
    ((cauchyNegativeEnergy_contDiff ε hε).of_le (by norm_num)).comp (contDiff_const.sub contDiff_id)
  have hG'b : ∀ s, |deriv G s| ≤ 2 * ε := fun s => by
    rw [hdG, abs_neg]
    have := cauchyNegativeEnergy_deriv_abs_le ε hε (M - s)
    rwa [cauchyNegativeEnergy_deriv ε hε] at this
  have hGL : LipschitzWith ⟨2 * ε, by positivity⟩ G :=
    lipschitzWith_of_nnnorm_deriv_le (fun s => (hG1 s).differentiableAt) fun s => by
      exact NNReal.coe_le_coe.1 (by rw [coe_nnnorm, Real.norm_eq_abs]; exact hG'b s)
  have hlin : ∀ s, |deriv G s| ≤ 1 * |s| := by
    intro s
    rw [hdG, abs_neg, one_mul]
    by_cases hs : s ≤ M
    · rw [cauchyNegativeFirstIntegral_eq_zero_of_nonneg ε hε (by linarith), abs_zero]
      exact abs_nonneg _
    · push Not at hs
      refine (cauchyNegativeFirstIntegral_abs_le_abs ε hε _).trans ?_
      rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
      linarith
  exact ae_F_eq_zero hΛ a hR u hu hH01 hGc hGL
    (by simp [G, cauchyNegativeEnergy_zero_of_nonneg ε hε hM])
    ⟨⟨2 * ε, by positivity⟩, hG'b⟩
    ⟨1, fun s => by
      rw [hddG, abs_of_nonneg (cauchyNegativeSource_nonneg ε hε _)]
      exact_mod_cast cauchyNegativeSource_le_one ε hε _⟩
    (fun s => cauchyNegativeEnergy_nonneg ε hε _)
    (fun s => by rw [hddG]; exact cauchyNegativeSource_nonneg ε hε _) zero_le_one hlin
    (by filter_upwards [hinit] with x hx
        exact cauchyNegativeEnergy_zero_of_nonneg ε hε (by linarith)) ht

open PDE.Parabolic.Cauchy.Energy in
/-- **Weak maximum principle** on `(0, T) × B_R` with zero lateral data: if `u` solves
`(∂ₜ - ∇·a∇)u = 0`, `u(·, τ) ∈ H¹₀(B_R)` for almost every `τ ∈ (0, T)`, and `u(·, 0) ≤ M` with
`M ≥ 0`, then `u(·, t) ≤ M` almost everywhere, for every `t ∈ [0, T]`. -/
theorem parabolic_maximum_principle (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {R : ℝ}
    (hR : 0 < R) {T : ℝ} (u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc 0 T))
    (hu : IsParabolicSolution a (ball (0 : Vec d) R) (Icc 0 T) u (fun _ => 0))
    (hH01 : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ))
    {M : ℝ} (hM : 0 ≤ M)
    (hinit : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), u.toFun (x, 0) ≤ M)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), u.toFun (x, t) ≤ M := by
  have hall : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), ∀ n : ℕ,
      cauchyNegativeEnergy (1 / ((n : ℝ) + 1)) (M - u.toFun (x, t)) = 0 := by
    rw [ae_all_iff]
    intro n
    exact ae_negativeEnergy_sub_eq_zero hΛ a hR u hu hH01 hM (by positivity) hinit ht
  filter_upwards [hall] with x hx
  by_contra hnot
  push Not at hnot
  have hden : 0 < u.toFun (x, t) - M := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (u.toFun (x, t) - M))
  have hle : M - u.toFun (x, t) ≤ -2 * (1 / ((n : ℝ) + 1)) := by
    have h1 : 2 / (u.toFun (x, t) - M) < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hden] at h1
    have h2 : 2 * (1 / ((n : ℝ) + 1)) ≤ u.toFun (x, t) - M := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hpos := cauchyNegativeEnergy_pos_of_le (1 / ((n : ℝ) + 1)) (by positivity) hle
  rw [hx n] at hpos
  exact lt_irrefl 0 hpos

open PDE.Parabolic.Cauchy.Energy in
/-- **Weak minimum principle** on `(0, T) × B_R` with zero lateral data: if `u` solves
`(∂ₜ - ∇·a∇)u = 0`, `u(·, τ) ∈ H¹₀(B_R)` for almost every `τ ∈ (0, T)`, and `u(·, 0) ≥ 0`, then
`u(·, t) ≥ 0` almost everywhere, for every `t ∈ [0, T]`. Stampacchia's argument with the convex
profiles `F_ε` of the negative part (`cauchyNegativeEnergy ε`), through `ae_F_eq_zero`. -/
theorem parabolic_minimum_principle (hΛ : 1 ≤ Λ) (a : CoefficientField d Λ) {R : ℝ}
    (hR : 0 < R) {T : ℝ} (u : PDE.ParH1Function (ball (0 : Vec d) R) (Icc 0 T))
    (hu : IsParabolicSolution a (ball (0 : Vec d) R) (Icc 0 T) u (fun _ => 0))
    (hH01 : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)),
      H01 (ball (0 : Vec d) R) (PDE.parSlice u.toFun τ) (PDE.parSlice u.grad τ))
    (hinit : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), 0 ≤ u.toFun (x, 0))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), 0 ≤ u.toFun (x, t) := by
  have hall : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), ∀ n : ℕ,
      cauchyNegativeEnergy (1 / ((n : ℝ) + 1)) (u.toFun (x, t)) = 0 := by
    rw [ae_all_iff]
    intro n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    obtain ⟨L, hL⟩ := cauchyNegativeEnergy_lipschitz ε hε
    exact ae_F_eq_zero hΛ a hR u hu hH01 ((cauchyNegativeEnergy_contDiff ε hε).of_le
      (by norm_num)) hL (cauchyNegativeEnergy_zero_of_nonneg ε hε le_rfl)
      ⟨⟨2 * ε, by positivity⟩, fun s => cauchyNegativeEnergy_deriv_abs_le ε hε s⟩
      ⟨1, fun s => by exact_mod_cast cauchyNegativeEnergy_secondDeriv_abs_le ε hε s⟩
      (fun s => cauchyNegativeEnergy_nonneg ε hε s)
      (fun s => by rw [cauchyNegativeEnergy_secondDeriv ε hε]; exact cauchyNegativeSource_nonneg ε hε s)
      zero_le_one
      (fun s => by
        rw [cauchyNegativeEnergy_deriv ε hε, one_mul]
        exact cauchyNegativeFirstIntegral_abs_le_abs ε hε s)
      (by filter_upwards [hinit] with x hx
          exact cauchyNegativeEnergy_zero_of_nonneg ε hε hx) ht
  filter_upwards [hall] with x hx
  by_contra hnot
  push Not at hnot
  have hden : 0 < -u.toFun (x, t) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (-u.toFun (x, t)))
  have hle : u.toFun (x, t) ≤ -2 * (1 / ((n : ℝ) + 1)) := by
    have h1 : 2 / (-u.toFun (x, t)) < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ hden] at h1
    have h2 : 2 * (1 / ((n : ℝ) + 1)) ≤ -u.toFun (x, t) := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hpos := cauchyNegativeEnergy_pos_of_le (1 / ((n : ℝ) + 1)) (by positivity) hle
  rw [hx n] at hpos
  exact lt_irrefl 0 hpos

end QSH.MaximumPrinciple
