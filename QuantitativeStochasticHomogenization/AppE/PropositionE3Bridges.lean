import QuantitativeStochasticHomogenization.AppE.PropositionE3Balls
import QuantitativeStochasticHomogenization.Ch08.Sec01.SliceGradientEstimate
import EllipticRegularity.Parabolic.Nash.WeakHarnackProof
import EllipticRegularity.Parabolic.Rescale.Affine
import EllipticRegularity.Parabolic.Rescale.SpatialRestrict

/-!
# Proposition E.3: bridges to the parabolic library

Library lemmas (no book statement) for Proposition E.3 (AKM.txt 30286–30300), whose printed proof
only cites the parabolic De Giorgi–Nash–Moser theory. They connect the tools of the
`elliptic_regularity` library to arbitrary cylinders `B_ρ(c) × (T₀ - ρ², T₀]`:

* restriction of `H¹_par` functions and of weak super- and subsolutions to smaller cylinders
  (`restrictParH1Time`, `isParabolicWeakSupersolution_restrict`,
  `isParabolicWeakSubsolution_restrict`);
* the parabolic rescaling of weak super- and subsolutions to the unit cylinder
  (`isParabolicWeakSupersolution_rescale`, `isParabolicWeakSubsolution_rescale`), copies of the
  library's `isParabolicWeakSolution_rescale` with nonnegative tests;
* the weak Harnack inequality of the library (`PDE.Ch5NashWeakHarnackProof.result`, on
  `B₁ × (-1, 0]`) on every cylinder, in mean form (`weakHarnack_cylinder`) and in measure form
  (`weakHarnack_cylinder_measure`): a nonnegative supersolution that is at least `m` on a fraction
  `η` of the lower window is at least `c(η) m` on the upper window.

The windows are the images of the library's windows `B_{1/2} × (-3/4, -1/2)` and
`B_{1/2} × (-1/4, 0]` under `(y, s) ↦ (c + ρ y, T₀ + ρ² s)` (`lowerWindow`, `upperWindow`).
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH.E3

open PDE PDE.Parabolic.Rescale

variable {d : ℕ}

/-! ### Restriction to smaller cylinders -/

/-- Restriction of an `H¹_par` function to a smaller time set (same representatives). -/
def restrictParH1Time {U : Set (Vec d)} {I J : Set ℝ} (hJI : J ⊆ I) (u : ParH1Function U I) :
    ParH1Function U J where
  toFun := u.toFun
  grad := u.grad
  memL2 := u.memL2.mono_measure (Measure.restrict_mono (prod_mono subset_rfl hJI) le_rfl)
  gradMemL2 i := (u.gradMemL2 i).mono_measure
    (Measure.restrict_mono (prod_mono subset_rfl hJI) le_rfl)
  sliceWeakGradient := ae_mono (Measure.restrict_mono hJI le_rfl) u.sliceWeakGradient
  sliceL2loc t ht K hK hKU := u.sliceL2loc t (hJI ht) K hK hKU
  weakCont ψ hψ := (u.weakCont ψ hψ).mono hJI

/-- A test function of `V × interior J` is a test function of `U × interior I` when `V ⊆ U` and
`J ⊆ I`. -/
def ParTestFunction.extend {U V : Set (Vec d)} {I J : Set ℝ} (hVU : V ⊆ U) (hJI : J ⊆ I)
    (φ : ParTestFunction V (interior J)) : ParTestFunction U (interior I) where
  toFun := φ.toFun
  contDiff := φ.contDiff
  hasCompactSupport := φ.hasCompactSupport
  tsupport_subset _ hz :=
    ⟨hVU (φ.tsupport_subset hz).1, interior_mono hJI (φ.tsupport_subset hz).2⟩

/-- The weak integral of a test function over any set containing its support is the integral
over the whole space. -/
theorem setIntegral_parWeakIntegrand_eq (a : ParCoeffField d) {U : Set (Vec d)} {I : Set ℝ}
    (u : ParH1Function U I) {φ : Vec d × ℝ → ℝ} {S : Set (Vec d × ℝ)}
    (hS : tsupport φ ⊆ S) :
    ∫ z in S, parWeakIntegrand a u φ z = ∫ z, parWeakIntegrand a u φ z :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hz =>
    parWeakIntegrand_eq_zero_of_notMem_tsupport a u fun h => hz (hS h)

/-- A weak supersolution on `U × I` restricts to a weak supersolution on `V × J`, for `V ⊆ U` and
`J ⊆ I` (same representatives). -/
theorem isParabolicWeakSupersolution_restrict {a : ParCoeffField d} {U V : Set (Vec d)}
    {I J : Set ℝ} (hVU : V ⊆ U) (hJI : J ⊆ I) {u : ParH1Function U I}
    (hu : IsParabolicWeakSupersolution a U I u) :
    IsParabolicWeakSupersolution a V J (restrictParH1Space hVU (restrictParH1Time hJI u)) := by
  intro φ hφ
  obtain ⟨hint, hpos⟩ := hu (ParTestFunction.extend hVU hJI φ) hφ
  have hVJ : tsupport φ.toFun ⊆ V ×ˢ J := fun z hz =>
    ⟨(φ.tsupport_subset hz).1, interior_subset (φ.tsupport_subset hz).2⟩
  have hUI : tsupport φ.toFun ⊆ U ×ˢ I := fun z hz => ⟨hVU (hVJ hz).1, hJI (hVJ hz).2⟩
  refine ⟨hint.mono_set (prod_mono hVU hJI), ?_⟩
  change 0 ≤ ∫ z in V ×ˢ J, parWeakIntegrand a u φ.toFun z
  rw [setIntegral_parWeakIntegrand_eq a u hVJ, ← setIntegral_parWeakIntegrand_eq a u hUI]
  exact hpos

/-- A weak subsolution on `U × I` restricts to a weak subsolution on `V × J`, for `V ⊆ U` and
`J ⊆ I` (same representatives). -/
theorem isParabolicWeakSubsolution_restrict {a : ParCoeffField d} {U V : Set (Vec d)}
    {I J : Set ℝ} (hVU : V ⊆ U) (hJI : J ⊆ I) {u : ParH1Function U I}
    (hu : IsParabolicWeakSubsolution a U I u) :
    IsParabolicWeakSubsolution a V J (restrictParH1Space hVU (restrictParH1Time hJI u)) := by
  intro φ hφ
  obtain ⟨hint, hneg⟩ := hu (ParTestFunction.extend hVU hJI φ) hφ
  have hVJ : tsupport φ.toFun ⊆ V ×ˢ J := fun z hz =>
    ⟨(φ.tsupport_subset hz).1, interior_subset (φ.tsupport_subset hz).2⟩
  have hUI : tsupport φ.toFun ⊆ U ×ˢ I := fun z hz => ⟨hVU (hVJ hz).1, hJI (hVJ hz).2⟩
  refine ⟨hint.mono_set (prod_mono hVU hJI), ?_⟩
  change ∫ z in V ×ˢ J, parWeakIntegrand a u φ.toFun z ≤ 0
  rw [setIntegral_parWeakIntegrand_eq a u hVJ, ← setIntegral_parWeakIntegrand_eq a u hUI]
  exact hneg

/-! ### Rescaling of super- and subsolutions -/

/-- The weak integral of the rescaled function against a unit-cylinder test is `r²` times the
volume factor times the weak integral of `u` against the pulled-back test (the computation of the
library's `isParabolicWeakSolution_rescale`). -/
theorem rescale_weakIntegral (a : ParCoeffField d) (c : Vec d) {r : ℝ} (hr : 0 < r) (T₀ : ℝ)
    {I' : Set ℝ} (hI'meas : MeasurableSet I') (hI' : Ioc (T₀ - r ^ 2) T₀ ⊆ I')
    (u : ParH1Function (euclideanBall c r) I')
    (φ : ParTestFunction (euclideanBall (0 : Vec d) 1) (interior (Ioc (-1 : ℝ) 0)))
    (hint : IntegrableOn (parWeakIntegrand a u (pullbackTest c hr T₀ hI' φ).toFun)
      (euclideanBall c r ×ˢ I')) :
    IntegrableOn (parWeakIntegrand (fun z => a (cylMap c r T₀ z)) (rescaleParH1 c hr T₀ hI' u)
        φ.toFun) (euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0) ∧
      ∫ z in euclideanBall (0 : Vec d) 1 ×ˢ Ioc (-1 : ℝ) 0,
          parWeakIntegrand (fun z => a (cylMap c r T₀ z)) (rescaleParH1 c hr T₀ hI' u)
            φ.toFun z =
        r ^ 2 * ((ENNReal.ofReal ((r ^ (d + 2))⁻¹)).toReal *
          ∫ w in euclideanBall c r ×ˢ I',
            parWeakIntegrand a u (pullbackTest c hr T₀ hI' φ).toFun w) := by
  set φ' := pullbackTest c hr T₀ hI' φ with hφ'
  have hcomp : φ'.toFun ∘ cylMap c r T₀ = φ.toFun := pullbackTest_comp_cylMap c hr T₀ hI' φ
  have hBm : MeasurableSet (euclideanBall c r) := (isOpen_euclideanBall c r).measurableSet
  have hsub : euclideanBall c r ×ˢ Ioc (T₀ - r ^ 2) T₀ ⊆ euclideanBall c r ×ˢ I' :=
    prod_mono subset_rfl hI'
  have hvanish : ∀ w ∈ (euclideanBall c r ×ˢ I') \ (euclideanBall c r ×ˢ Ioc (T₀ - r ^ 2) T₀),
      parWeakIntegrand a u φ'.toFun w = 0 := by
    intro w hw
    exact parWeakIntegrand_eq_zero_of_notMem_tsupport a u fun hmem =>
      hw.2 (tsupport_pullbackTest_subset c hr T₀ hI' φ hmem)
  have hint0 : IntegrableOn (parWeakIntegrand a u φ'.toFun)
      (euclideanBall c r ×ˢ Ioc (T₀ - r ^ 2) T₀) := hint.mono_set hsub
  have heq := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
    (hBm.prod hI'meas) hsub hvanish
  have hfun : parWeakIntegrand (fun z => a (cylMap c r T₀ z)) (rescaleParH1 c hr T₀ hI' u)
      φ.toFun = fun z => r ^ 2 * parWeakIntegrand a u φ'.toFun (cylMap c r T₀ z) := by
    funext z
    rw [← hcomp]
    exact parWeakIntegrand_rescale a c hr T₀ hI' u φ'.contDiff z
  have hF := cylMap_measurableEmbedding c hr T₀
  have hmap := map_restrict_unitCylinder c hr T₀
  rw [hfun]
  refine ⟨?_, ?_⟩
  · exact (integrable_comp_of_map_eq_smul hF ENNReal.ofReal_ne_top hmap hint0).const_mul _
  · rw [integral_const_mul]
    have h := integral_comp_of_map_eq_smul hF hmap (parWeakIntegrand a u φ'.toFun)
    rw [h, ← heq, smul_eq_mul]

/-- **Rescaling of weak supersolutions** to the unit cylinder `B₁ × (-1, 0]` via
`(y, s) ↦ (c + r y, T₀ + r² s)`: the pulled-back test of a nonnegative test is nonnegative. -/
theorem isParabolicWeakSupersolution_rescale (a : ParCoeffField d) (c : Vec d) {r : ℝ}
    (hr : 0 < r) (T₀ : ℝ) {I' : Set ℝ} (hI'meas : MeasurableSet I')
    (hI' : Ioc (T₀ - r ^ 2) T₀ ⊆ I') (u : ParH1Function (euclideanBall c r) I')
    (hu : IsParabolicWeakSupersolution a (euclideanBall c r) I' u) :
    IsParabolicWeakSupersolution (fun z => a (cylMap c r T₀ z)) (euclideanBall (0 : Vec d) 1)
      (Ioc (-1 : ℝ) 0) (rescaleParH1 c hr T₀ hI' u) := by
  intro φ hφ
  obtain ⟨hint, hpos⟩ := hu (pullbackTest c hr T₀ hI' φ) fun z => hφ _
  obtain ⟨hint', heq⟩ := rescale_weakIntegral a c hr T₀ hI'meas hI' u φ hint
  refine ⟨hint', ?_⟩
  rw [heq]
  exact mul_nonneg (sq_nonneg r) (mul_nonneg ENNReal.toReal_nonneg hpos)

/-- **Rescaling of weak subsolutions** to the unit cylinder `B₁ × (-1, 0]` via
`(y, s) ↦ (c + r y, T₀ + r² s)`. -/
theorem isParabolicWeakSubsolution_rescale (a : ParCoeffField d) (c : Vec d) {r : ℝ}
    (hr : 0 < r) (T₀ : ℝ) {I' : Set ℝ} (hI'meas : MeasurableSet I')
    (hI' : Ioc (T₀ - r ^ 2) T₀ ⊆ I') (u : ParH1Function (euclideanBall c r) I')
    (hu : IsParabolicWeakSubsolution a (euclideanBall c r) I' u) :
    IsParabolicWeakSubsolution (fun z => a (cylMap c r T₀ z)) (euclideanBall (0 : Vec d) 1)
      (Ioc (-1 : ℝ) 0) (rescaleParH1 c hr T₀ hI' u) := by
  intro φ hφ
  obtain ⟨hint, hneg⟩ := hu (pullbackTest c hr T₀ hI' φ) fun z => hφ _
  obtain ⟨hint', heq⟩ := rescale_weakIntegral a c hr T₀ hI'meas hI' u φ hint
  refine ⟨hint', ?_⟩
  rw [heq]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r)
    (mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg hneg)

/-! ### The windows of the weak Harnack inequality on `B_ρ(c) × (T₀ - ρ², T₀]` -/

/-- The lower window `B_{ρ/2}(c) × (T₀ - 3ρ²/4, T₀ - ρ²/2)`. -/
def lowerWindow (c : Vec d) (ρ T₀ : ℝ) : Set (Vec d × ℝ) :=
  euclideanBall c (ρ / 2) ×ˢ Ioo (T₀ - 3 * ρ ^ 2 / 4) (T₀ - ρ ^ 2 / 2)

/-- The upper window `B_{ρ/2}(c) × (T₀ - ρ²/4, T₀]`. -/
def upperWindow (c : Vec d) (ρ T₀ : ℝ) : Set (Vec d × ℝ) :=
  euclideanBall c (ρ / 2) ×ˢ Ioc (T₀ - ρ ^ 2 / 4) T₀

/-- The image of an open interval under the time map `s ↦ T₀ + r² s`. -/
theorem timeMap_image_Ioo' (T₀ : ℝ) {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    timeMap T₀ r '' Ioo a b = Ioo (T₀ + r ^ 2 * a) (T₀ + r ^ 2 * b) := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  ext t
  constructor
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    rw [timeMap_apply]
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(t - T₀) / r ^ 2, ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ hr2]; nlinarith
    · rw [div_lt_iff₀ hr2]; nlinarith
    · rw [timeMap_apply]; field_simp; ring

/-- The image of a half-open interval under the time map `s ↦ T₀ + r² s`. -/
theorem timeMap_image_Ioc' (T₀ : ℝ) {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    timeMap T₀ r '' Ioc a b = Ioc (T₀ + r ^ 2 * a) (T₀ + r ^ 2 * b) := by
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  ext t
  constructor
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    rw [timeMap_apply]
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(t - T₀) / r ^ 2, ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ hr2]; nlinarith
    · rw [div_le_iff₀ hr2]; nlinarith
    · rw [timeMap_apply]; field_simp; ring

/-- The image of `B_{1/2} × (-3/4, -1/2)` under `cylMap c r T₀` is `lowerWindow c r T₀`. -/
theorem cylMap_image_lowerWindow (c : Vec d) {r : ℝ} (hr : 0 < r) (T₀ : ℝ) :
    cylMap c r T₀ '' (euclideanBall (0 : Vec d) (1 / 2) ×ˢ Ioo (-3 / 4 : ℝ) (-1 / 2)) =
      lowerWindow c r T₀ := by
  have e1 : spaceMap c r 0 = c := by simp [spaceMap_apply]
  rw [cylMap_image_prod, spaceMap_image_euclideanBall c 0 hr, timeMap_image_Ioo' T₀ hr, e1,
    lowerWindow, show r * (1 / 2) = r / 2 by ring,
    show T₀ + r ^ 2 * (-3 / 4) = T₀ - 3 * r ^ 2 / 4 by ring,
    show T₀ + r ^ 2 * (-1 / 2) = T₀ - r ^ 2 / 2 by ring]

/-- The image of `B_{1/2} × (-1/4, 0]` under `cylMap c r T₀` is `upperWindow c r T₀`. -/
theorem cylMap_image_upperWindow (c : Vec d) {r : ℝ} (hr : 0 < r) (T₀ : ℝ) :
    cylMap c r T₀ '' (euclideanBall (0 : Vec d) (1 / 2) ×ˢ Ioc (-1 / 4 : ℝ) 0) =
      upperWindow c r T₀ := by
  have e1 : spaceMap c r 0 = c := by simp [spaceMap_apply]
  rw [cylMap_image_prod, spaceMap_image_euclideanBall c 0 hr, timeMap_image_Ioc' T₀ hr, e1,
    upperWindow, show r * (1 / 2) = r / 2 by ring,
    show T₀ + r ^ 2 * (-1 / 4) = T₀ - r ^ 2 / 4 by ring, show T₀ + r ^ 2 * 0 = T₀ by ring]

/-- Normalized integrals are invariant under the parabolic rescaling. -/
theorem mean_lintegral_comp_cylMap (c : Vec d) {r : ℝ} (hr : 0 < r) (T₀ : ℝ)
    (S : Set (Vec d × ℝ)) (g : Vec d × ℝ → ℝ≥0∞) :
    (volume S)⁻¹ * ∫⁻ z in S, g (cylMap c r T₀ z) =
      (volume (cylMap c r T₀ '' S))⁻¹ * ∫⁻ w in cylMap c r T₀ '' S, g w := by
  set k := ENNReal.ofReal ((r ^ (d + 2))⁻¹) with hk
  have hk0 : k ≠ 0 := ofReal_inv_pow_ne_zero hr (d + 2)
  have hkt : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hF := cylMap_measurableEmbedding c hr T₀
  have hmap := map_restrict_cylMap c hr T₀ S
  have hint : ∫⁻ z in S, g (cylMap c r T₀ z) = k * ∫⁻ w in cylMap c r T₀ '' S, g w := by
    rw [← hF.lintegral_map g, hmap, lintegral_smul_measure, smul_eq_mul]
  have hvol : volume S = k * volume (cylMap c r T₀ '' S) := by
    have h1 : ((volume : Measure (Vec d × ℝ)).restrict S).map (cylMap c r T₀) univ =
        volume S := by
      rw [hF.map_apply, preimage_univ, Measure.restrict_apply_univ]
    rw [← h1, hmap, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  rw [hint, hvol, ENNReal.mul_inv (Or.inl hk0) (Or.inl hkt), mul_mul_mul_comm,
    ENNReal.inv_mul_cancel hk0 hkt, one_mul]

/-- Balls increase with the radius. -/
theorem mem_euclideanBall_of_le {c x : Vec d} {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (hx : x ∈ euclideanBall c r) : x ∈ euclideanBall c s := by
  have h : euclideanSqDist x c < r ^ 2 := hx
  show euclideanSqDist x c < s ^ 2
  nlinarith [mul_le_mul hrs hrs hr (hr.trans hrs)]

/-- The lower window lies in `B_ρ(c) × I'`. -/
theorem lowerWindow_subset {c : Vec d} {ρ T₀ : ℝ} (hρ : 0 < ρ) {I' : Set ℝ}
    (hI' : Ioc (T₀ - ρ ^ 2) T₀ ⊆ I') : lowerWindow c ρ T₀ ⊆ euclideanBall c ρ ×ˢ I' := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  have hρ2 := pow_pos hρ 2
  exact ⟨mem_euclideanBall_of_le (by positivity) (by linarith) hx,
    hI' ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

/-- The lower window has positive volume. -/
theorem volume_lowerWindow_ne_zero (c : Vec d) {ρ : ℝ} (hρ : 0 < ρ) (T₀ : ℝ) :
    volume (lowerWindow c ρ T₀) ≠ 0 := by
  have hρ2 := pow_pos hρ 2
  rw [lowerWindow, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  refine mul_ne_zero ?_ ?_
  · exact (ENNReal.toReal_pos_iff.1
      (PDE.volume_euclideanBall_toReal_pos c (by positivity : (0 : ℝ) < ρ / 2))).1.ne'
  · exact (ENNReal.ofReal_pos.2 (by linarith)).ne'

/-- The lower window has finite volume. -/
theorem volume_lowerWindow_ne_top (c : Vec d) {ρ : ℝ} (hρ : 0 < ρ) (T₀ : ℝ) :
    volume (lowerWindow c ρ T₀) ≠ ⊤ := by
  rw [lowerWindow, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  exact ENNReal.mul_ne_top (ENNReal.toReal_pos_iff.1
    (PDE.volume_euclideanBall_toReal_pos c (by positivity : (0 : ℝ) < ρ / 2))).2.ne
    ENNReal.ofReal_ne_top

/-! ### The weak Harnack inequality on every cylinder -/

/-- **Weak Harnack inequality on `B_ρ(c) × (T₀ - ρ², T₀]`**, from the library's weak Harnack
inequality on `B₁ × (-1, 0]` (`PDE.Ch5NashWeakHarnackProof.result`) by parabolic rescaling: for
`q ∈ (0, 1)` there is `C(d, Λ, q)` with
`(⨍_{lower window} v^{q(d+2)/d})^{d/(q(d+2))} ≤ C ess inf_{upper window} v` for every nonnegative
weak supersolution `v`. -/
theorem weakHarnack_cylinder (hd : 0 < d) (Lam : ℝ) (hLam : 1 ≤ Lam) (q : ℝ) (hq0 : 0 < q)
    (hq1 : q < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ParCoeffField d) (c : Vec d) (ρ : ℝ), 0 < ρ → ∀ (T₀ : ℝ)
      (I' : Set ℝ), MeasurableSet I' → Ioc (T₀ - ρ ^ 2) T₀ ⊆ I' →
      IsParabolicCoeff 1 Lam a (euclideanBall c ρ) I' →
      ∀ v : ParH1Function (euclideanBall c ρ) I',
      IsParabolicWeakSupersolution a (euclideanBall c ρ) I' v →
      (∀ᵐ z ∂(volume.restrict (euclideanBall c ρ ×ˢ I')), 0 ≤ v.toFun z) →
      ((volume (lowerWindow c ρ T₀))⁻¹ *
          ∫⁻ z in lowerWindow c ρ T₀, ENNReal.ofReal (v.toFun z) ^ (q * ((d : ℝ) + 2) / d)) ^
            (1 / (q * ((d : ℝ) + 2) / d)) ≤
        ENNReal.ofReal C * essInf (fun z => ENNReal.ofReal (v.toFun z))
          (volume.restrict (upperWindow c ρ T₀)) := by
  obtain ⟨C, hC, hWH⟩ := PDE.Ch5NashWeakHarnackProof.result d hd Lam hLam q hq0 hq1
  refine ⟨C, hC, ?_⟩
  intro a c ρ hρ T₀ I' hI'm hI' ha v hv hpos
  have hμ₀ : (volume : Measure (Vec d × ℝ)).restrict (euclideanBall c ρ ×ˢ Ioc (T₀ - ρ ^ 2) T₀) ≤
      (volume : Measure (Vec d × ℝ)).restrict (euclideanBall c ρ ×ˢ I') :=
    Measure.restrict_mono (prod_mono subset_rfl hI') le_rfl
  have hposU := ae_comp_of_map_eq_smul (cylMap_measurableEmbedding c hρ T₀)
    (map_restrict_unitCylinder c hρ T₀) (ae_mono hμ₀ hpos)
  have h := hWH (fun z => a (cylMap c ρ T₀ z)) (isParabolicCoeff_rescale a c hρ T₀ hI' ha)
    (rescaleParH1 c hρ T₀ hI' v) (isParabolicWeakSupersolution_rescale a c hρ T₀ hI'm hI' v hv)
    hposU
  have hmapP : ((volume : Measure (Vec d × ℝ)).restrict
      (euclideanBall (0 : Vec d) (1 / 2) ×ˢ Ioc (-1 / 4 : ℝ) 0)).map (cylMap c ρ T₀) =
      ENNReal.ofReal ((ρ ^ (d + 2))⁻¹) •
        (volume : Measure (Vec d × ℝ)).restrict (upperWindow c ρ T₀) := by
    rw [map_restrict_cylMap c hρ T₀, cylMap_image_upperWindow c hρ T₀]
  have hess := essInf_comp_of_map_eq_smul (cylMap_measurableEmbedding c hρ T₀)
    (ofReal_inv_pow_ne_zero hρ (d + 2)) hmapP (fun w => ENNReal.ofReal (v.toFun w))
  have hmean := mean_lintegral_comp_cylMap c hρ T₀
    (euclideanBall (0 : Vec d) (1 / 2) ×ˢ Ioo (-3 / 4 : ℝ) (-1 / 2))
    (fun w => ENNReal.ofReal (v.toFun w) ^ (q * ((d : ℝ) + 2) / d))
  rw [cylMap_image_lowerWindow c hρ T₀] at hmean
  calc ((volume (lowerWindow c ρ T₀))⁻¹ *
          ∫⁻ z in lowerWindow c ρ T₀, ENNReal.ofReal (v.toFun z) ^ (q * ((d : ℝ) + 2) / d)) ^
            (1 / (q * ((d : ℝ) + 2) / d))
      = ((volume (euclideanBall (0 : Vec d) (1 / 2) ×ˢ Ioo (-3 / 4 : ℝ) (-1 / 2)))⁻¹ *
          ∫⁻ z in euclideanBall (0 : Vec d) (1 / 2) ×ˢ Ioo (-3 / 4 : ℝ) (-1 / 2),
            ENNReal.ofReal (v.toFun (cylMap c ρ T₀ z)) ^ (q * ((d : ℝ) + 2) / d)) ^
            (1 / (q * ((d : ℝ) + 2) / d)) := by rw [hmean]
    _ ≤ ENNReal.ofReal C * essInf (fun z => ENNReal.ofReal (v.toFun (cylMap c ρ T₀ z)))
          (volume.restrict (euclideanBall (0 : Vec d) (1 / 2) ×ˢ Ioc (-1 / 4 : ℝ) 0)) := h
    _ = ENNReal.ofReal C * essInf (fun z => ENNReal.ofReal (v.toFun z))
          (volume.restrict (upperWindow c ρ T₀)) := by
        rw [← hess]
        rfl

/-- **Weak Harnack inequality on `B_ρ(c) × (T₀ - ρ², T₀]`, measure form**: there are `p > 0` and
`C(d, Λ)` such that, for every nonnegative weak supersolution `v`,
every `m` and every `η`, if `v ≥ m`
on a fraction `η` of the lower window, then `m η^{1/p} ≤ C ess inf_{upper window} v`. (Chebyshev's
inequality in `weakHarnack_cylinder` with `q = 1/2`.) -/
theorem weakHarnack_cylinder_measure (hd : 0 < d) (Lam : ℝ) (hLam : 1 ≤ Lam) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧ ∀ (a : ParCoeffField d) (c : Vec d) (ρ : ℝ), 0 < ρ →
      ∀ (T₀ : ℝ) (I' : Set ℝ), MeasurableSet I' → Ioc (T₀ - ρ ^ 2) T₀ ⊆ I' →
      IsParabolicCoeff 1 Lam a (euclideanBall c ρ) I' →
      ∀ v : ParH1Function (euclideanBall c ρ) I',
      IsParabolicWeakSupersolution a (euclideanBall c ρ) I' v →
      (∀ᵐ z ∂(volume.restrict (euclideanBall c ρ ×ˢ I')), 0 ≤ v.toFun z) →
      ∀ m η : ℝ, ENNReal.ofReal η * volume (lowerWindow c ρ T₀) ≤
          volume (lowerWindow c ρ T₀ ∩ {z | m ≤ v.toFun z}) →
        ENNReal.ofReal m * ENNReal.ofReal η ^ (1 / p) ≤
          ENNReal.ofReal C * essInf (fun z => ENNReal.ofReal (v.toFun z))
            (volume.restrict (upperWindow c ρ T₀)) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨C, hC, hWH⟩ := weakHarnack_cylinder hd Lam hLam (1 / 2) (by norm_num) (by norm_num)
  set p : ℝ := 1 / 2 * ((d : ℝ) + 2) / d with hp
  have hp0 : 0 < p := by positivity
  refine ⟨p, C, hp0, hC, ?_⟩
  intro a c ρ hρ T₀ I' hI'm hI' ha v hv hpos m η hη
  have hWsub : lowerWindow c ρ T₀ ⊆ euclideanBall c ρ ×ˢ I' := lowerWindow_subset hρ hI'
  have hW0 := volume_lowerWindow_ne_zero c hρ T₀
  have hWt := volume_lowerWindow_ne_top c hρ T₀
  have hfm : AEMeasurable (fun z => ENNReal.ofReal (v.toFun z) ^ p)
      (volume.restrict (lowerWindow c ρ T₀)) := by
    have hvm : AEStronglyMeasurable v.toFun (volume.restrict (lowerWindow c ρ T₀)) :=
      v.memL2.aestronglyMeasurable.mono_measure (Measure.restrict_mono hWsub le_rfl)
    exact (ENNReal.measurable_ofReal.comp_aemeasurable hvm.aemeasurable).pow_const p
  have hmarkov := mul_meas_ge_le_lintegral₀ hfm (ENNReal.ofReal m ^ p)
  have hset : volume (lowerWindow c ρ T₀ ∩ {z | m ≤ v.toFun z}) ≤
      (volume.restrict (lowerWindow c ρ T₀))
        {z | ENNReal.ofReal m ^ p ≤ ENNReal.ofReal (v.toFun z) ^ p} := by
    refine le_trans (measure_mono ?_) (Measure.le_restrict_apply _ _)
    intro z hz
    exact ⟨ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hz.2) hp0.le, hz.1⟩
  have h1 : ENNReal.ofReal m ^ p * (ENNReal.ofReal η * volume (lowerWindow c ρ T₀)) ≤
      ∫⁻ z in lowerWindow c ρ T₀, ENNReal.ofReal (v.toFun z) ^ p :=
    le_trans (by gcongr; exact hη.trans hset) hmarkov
  have hmean : ENNReal.ofReal m ^ p * ENNReal.ofReal η ≤
      (volume (lowerWindow c ρ T₀))⁻¹ *
        ∫⁻ z in lowerWindow c ρ T₀, ENNReal.ofReal (v.toFun z) ^ p := by
    calc ENNReal.ofReal m ^ p * ENNReal.ofReal η
        = (volume (lowerWindow c ρ T₀))⁻¹ *
            (ENNReal.ofReal m ^ p * (ENNReal.ofReal η * volume (lowerWindow c ρ T₀))) := by
          rw [mul_comm (ENNReal.ofReal η) (volume (lowerWindow c ρ T₀)),
            mul_left_comm (ENNReal.ofReal m ^ p), ← mul_assoc, ENNReal.inv_mul_cancel hW0 hWt,
            one_mul]
      _ ≤ _ := by gcongr
  have hp1 : (0 : ℝ) ≤ 1 / p := by positivity
  have hleft : (ENNReal.ofReal m ^ p * ENNReal.ofReal η) ^ (1 / p) =
      ENNReal.ofReal m * ENNReal.ofReal η ^ (1 / p) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp1, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
      ENNReal.rpow_one]
  rw [← hleft]
  exact (ENNReal.rpow_le_rpow hmean hp1).trans (hWH a c ρ hρ T₀ I' hI'm hI' ha v hv hpos)

end QSH.E3
