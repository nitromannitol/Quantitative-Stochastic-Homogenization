import QuantitativeStochasticHomogenization.Ch03.Sec05.HalfBallTangential
import QuantitativeStochasticHomogenization.Ch03.Sec03.EllipsoidSmoothTransfer
import QuantitativeStochasticHomogenization.Ch03.Sec03.WeakRestriction
import QuantitativeStochasticHomogenization.Ch03.Sec03.SolutionLimit
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakProduct
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevLinearEstimates
import QuantitativeStochasticHomogenization.Ch04.Sec03.TrialGapCore
import QuantitativeStochasticHomogenization.AppB.ExtensionH2C11

/-!
# Lemma 3.30, third step: the iteration (3.123)

Armstrong–Kuusi–Mourrat, Section 3.5, the proof of Lemma 3.30: "The Caccioppoli estimate (cf.
Lemma C.8) then implies that, for `r ∈ (0, R)` and `σ ∈ [½, 1)`,
`‖∇u_m‖_{L²(E_{σr})} ≤ C_m ((1 - σ) r)⁻¹ ‖u_m‖_{L²(E_r)}`. This gives iteratively that
`‖∇u_{m-1}‖_{L²(E_{r/2})} ≤ C_m r^{-m} ‖u‖_{L²(E_r)}`" (3.123), `u_m = (∇')^m u`.

* `hasWeakGradient_gradient_of_contDiffOn`, `ae_eq_gradient_of_contDiffOn`: on an open set the
  weak gradient of a function that agrees a.e. with a smooth `v` is `∇v` a.e.; this identifies the
  weak tangential derivatives with the derivatives of the smooth representative.
* `HalfBallZeroSolution.caccioppoli`: the Caccioppoli estimate of the first step for the constant
  matrix `A` and `e = e_i`.
* `halfBall_tangential_iterate`, `halfBall_gradient_tangentialDeriv_le` ((3.123)): for a list `ks`
  of `m` tangential directions, `∂_{ks} v` with `v` the smooth representative satisfies
  `‖∇ ∂_{ks} v‖_{L̲²(E_{R/2^{m+1}})} ≤ C(m, d, Λ) R^{-(m+1)} ‖u‖_{L̲²(E_R)}`. The radii halve at each
  derivative (the tangential second derivatives are taken on `E_{R/2}`), with `σ = ½` in the
  Caccioppoli estimate; the constant depends on `m`, as printed.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Weak and classical derivatives on open sets -/

private theorem contDiff_mul_of_tsupport_subset {U : Set (Vec d)} (hU : IsOpen U)
    {φ f : Vec d → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφU : tsupport φ ⊆ U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) : ContDiff ℝ (⊤ : ℕ∞) (fun x => φ x * f x) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ U
  · exact hφ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
  · have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hφU h)
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (hev.mono fun y hy => by simp [show φ y = 0 from hy])

/-- The classical derivative of a smooth function on an open set is its weak derivative there. -/
theorem hasWeakGradient_gradient_of_contDiffOn {U : Set (Vec d)} (hU : IsOpen U)
    {f : Vec d → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) : HasWeakGradient U f (gradient f) := by
  intro j
  have hfc : ContinuousOn f U := hf.continuousOn
  have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => coordinateDerivative j f x) U :=
    (hf.fderiv_of_isOpen hU (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffOn_const
  refine ⟨hfc.locallyIntegrableOn hU.measurableSet,
    hdf.continuousOn.locallyIntegrableOn hU.measurableSet, fun φ hφ => ?_⟩
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun x => φ x * f x) :=
    contDiff_mul_of_tsupport_subset hU hφ.1 hφ.2.2 hf
  have hFc : HasCompactSupport (fun x => φ x * f x) := hφ.2.1.mul_right
  have h0 : ∫ x, coordinateDerivative j (fun x => φ x * f x) x = 0 := by
    have := setIntegral_mul_coordinateDerivative_of_contDiff (U := univ)
      (contDiff_const (c := (1 : ℝ))) ⟨hF, hFc, subset_univ _⟩ j
    simpa [coordinateDerivative] using this
  have hprod : ∀ x, coordinateDerivative j (fun x => φ x * f x) x =
      f x * coordinateDerivative j φ x + coordinateDerivative j f x * φ x := by
    intro x
    by_cases hx : x ∈ U
    · have hφd : DifferentiableAt ℝ φ x := hφ.1.differentiable (by simp) x
      have hfd : DifferentiableAt ℝ f x :=
        (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
      simp only [coordinateDerivative]
      rw [fderiv_fun_mul hφd hfd]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    · have hxs : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
      have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hxs
      have hev2 : (fun x => φ x * f x) =ᶠ[𝓝 x] fun _ => 0 :=
        hev.mono fun y hy => by simp [show φ y = 0 from hy]
      have h1 : fderiv ℝ (fun x => φ x * f x) x = 0 := by
        rw [hev2.fderiv_eq]; exact fderiv_const_apply _
      have h2 : fderiv ℝ φ x = 0 := by
        rw [hev.fderiv_eq]; exact fderiv_const_apply _
      have h3 : φ x = 0 := image_eq_zero_of_notMem_tsupport hxs
      simp [coordinateDerivative, h1, h2, h3]
  have hφj := isSpatialTest_coordinateDerivative hφ j
  have hI1 : Integrable (fun x => f x * coordinateDerivative j φ x) :=
    (integrableOn_mul_spatialTest (hfc.locallyIntegrableOn hU.measurableSet) hφj).integrable_of_forall_notMem_eq_zero
      fun x hx => by rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφj.2.2 h), mul_zero]
  have hI2 : Integrable (fun x => coordinateDerivative j f x * φ x) :=
    (integrableOn_mul_spatialTest (hdf.continuousOn.locallyIntegrableOn hU.measurableSet)
      hφ).integrable_of_forall_notMem_eq_zero
      fun x hx => by rw [image_eq_zero_of_notMem_tsupport fun h => hx (hφ.2.2 h), mul_zero]
  have hsum : ∫ x, (f x * coordinateDerivative j φ x + coordinateDerivative j f x * φ x) = 0 := by
    rw [← h0]; congr 1; funext x; rw [hprod]
  rw [integral_add hI1 hI2] at hsum
  rw [setIntegral_eq_integral_of_tsupport_subset hφj.2.2,
    setIntegral_eq_integral_of_tsupport_subset hφ.2.2]
  simp only [gradient]
  linarith

/-- A weak gradient is one of every function that agrees a.e. on the set. -/
theorem HasWeakGradient.congr_fun_ae {U : Set (Vec d)} {w v : Vec d → ℝ} {g : Vec d → Vec d}
    (h : HasWeakGradient U w g) (hwv : ∀ᵐ x ∂(volume.restrict U), w x = v x) :
    HasWeakGradient U v g := fun j =>
  ⟨(h j).1.congr hwv, (h j).2.1, fun φ hφ => by
    rw [← (h j).2.2 φ hφ]
    refine integral_congr_ae ?_
    filter_upwards [hwv] with x hx
    rw [hx]⟩

/-- On an open set, the weak gradient of a function agreeing a.e. with a smooth `v` is `∇v`
a.e. -/
theorem ae_eq_gradient_of_contDiffOn {U : Set (Vec d)} (hU : IsOpen U) {w v : Vec d → ℝ}
    {g : Vec d → Vec d} (h : HasWeakGradient U w g) (hwv : ∀ᵐ x ∂(volume.restrict U), w x = v x)
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) : ∀ᵐ x ∂(volume.restrict U), g x = gradient v x :=
  (ae_restrict_iff' hU.measurableSet).2
    ((h.congr_fun_ae hwv).ae_eq hU (hasWeakGradient_gradient_of_contDiffOn hU hv))

/-! ## Tangential derivatives of the smooth representative -/

/-- `∂_{ks} v = ∂_{k₀} ∂_{k₁} ⋯ v` for a list `ks = [k₀, k₁, …]`. -/
def tangentialDeriv (ks : List (Fin d)) (v : Vec d → ℝ) : Vec d → ℝ :=
  ks.foldr (fun k f => coordinateDerivative k f) v

@[simp] theorem tangentialDeriv_nil (v : Vec d → ℝ) : tangentialDeriv [] v = v := rfl

@[simp] theorem tangentialDeriv_cons (k : Fin d) (ks : List (Fin d)) (v : Vec d → ℝ) :
    tangentialDeriv (k :: ks) v = coordinateDerivative k (tangentialDeriv ks v) := rfl

theorem contDiffOn_coordinateDerivative {U : Set (Vec d)} (hU : IsOpen U) {f : Vec d → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (k : Fin d) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivative k f) U :=
  (hf.fderiv_of_isOpen hU (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffOn_const

theorem contDiffOn_tangentialDeriv {U : Set (Vec d)} (hU : IsOpen U) {v : Vec d → ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) : ∀ ks : List (Fin d),
    ContDiffOn ℝ (⊤ : ℕ∞) (tangentialDeriv ks v) U
  | [] => hv
  | k :: ks => contDiffOn_coordinateDerivative hU (contDiffOn_tangentialDeriv hU hv ks) k

/-! ## The Caccioppoli estimate and its iteration -/

/-- The Caccioppoli estimate of the first step for `HalfBallZeroSolution`: `C(d, Λ)` with
`‖∇u‖_{L̲²(E_{σr})} ≤ C ((1 - σ) r)⁻¹ ‖u‖_{L̲²(E_r)}` for `r ∈ (0, R]`, `σ ∈ [½, 1)`. -/
theorem HalfBallZeroSolution.exists_caccioppoli {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Mat d), A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ (i : Fin d) (R : ℝ) (u : Vec d → ℝ) (g : Vec d → Vec d),
      HalfBallZeroSolution A i R u g → ∀ r σ : ℝ, 0 < r → r ≤ R → 1 / 2 ≤ σ → σ < 1 →
        vectorRms volume (ball 0 (σ * r) ∩ {x | 0 < x i}) g ≤
          C * ((1 - σ) * r)⁻¹ * scalarRms volume (ball 0 r ∩ {x | 0 < x i}) u := by
  obtain ⟨C, hC, h⟩ := halfBall_caccioppoli (d := d) hΛ
  refine ⟨C, hC, fun A hAt hA i R u g hs r σ hr hrR hσ hσ1 => ?_⟩
  obtain ⟨hu, hg, hw, hdiv, hext⟩ := hs
  have := h (constantCoefficientField A hAt (fun ξ => (hA ξ).1) (fun ξ => (hA ξ).2))
    (unitVector i) (euclideanNorm_unitVector i) R u g
    (by rw [halfSpace_unitVector]; exact hu) (by rw [halfSpace_unitVector]; exact hg)
    (by rw [halfSpace_unitVector]; exact hw) (by rw [halfSpace_unitVector]; exact hdiv)
    (by rw [halfSpace_unitVector]; exact hext) r σ hr hrR hσ hσ1
  rwa [halfSpace_unitVector] at this

theorem halfBall_subset {R R' : ℝ} (h : R' ≤ R) (i : Fin d) :
    ball (0 : Vec d) R' ∩ {x | 0 < x i} ⊆ ball 0 R ∩ {x | 0 < x i} := fun x hx =>
  ⟨(show euclideanNorm (x - 0) < R from lt_of_lt_of_le hx.1 h), hx.2⟩

/-- **The iteration**: the tangential derivatives `∂_{ks} v` (`|ks| = m`) of the smooth
representative are, on `E_{R/2^m}`, again `HalfBallZeroSolution`s (with a weak gradient equal
a.e. to their classical gradient), and `‖∂_{ks} v‖_{L̲²(E_{R/2^m})} ≤ C(m, d, Λ) R^{-m}
‖u‖_{L̲²(E_R)}`. -/
theorem halfBall_tangential_iterate {Λ : ℝ} (hΛ : 1 ≤ Λ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Mat d), A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ (i : Fin d) (R : ℝ), 0 < R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d) (v : Vec d → ℝ),
      HalfBallZeroSolution A i R u g → ContDiffOn ℝ (⊤ : ℕ∞) v (ball 0 R ∩ {x | 0 < x i}) →
      (∀ᵐ x ∂(volume.restrict (ball 0 R ∩ {x | 0 < x i})), u x = v x) →
      ∀ ks : List (Fin d), ks.length = m → (∀ k ∈ ks, k ≠ i) →
        ∃ Dw : Vec d → Vec d,
          HalfBallZeroSolution A i (R / 2 ^ m) (tangentialDeriv ks v) Dw ∧
          (∀ᵐ x ∂(volume.restrict (ball 0 (R / 2 ^ m) ∩ {x | 0 < x i})),
            Dw x = gradient (tangentialDeriv ks v) x) ∧
          scalarRms volume (ball 0 (R / 2 ^ m) ∩ {x | 0 < x i}) (tangentialDeriv ks v) ≤
            C * (R ^ m)⁻¹ * scalarRms volume (ball 0 R ∩ {x | 0 < x i}) u := by
  obtain ⟨C₀, hC₀, hcac⟩ := HalfBallZeroSolution.exists_caccioppoli (d := d) hΛ
  induction m with
  | zero =>
    refine ⟨1, zero_le_one, fun A hAt hA i R hR u g v hs hv huv ks hks hki => ?_⟩
    have hks0 : ks = [] := List.length_eq_zero_iff.1 hks
    subst hks0
    obtain ⟨hu, hg, hw, hdiv, hext⟩ := hs
    have hE := isOpen_halfBall R i
    simp only [pow_zero, div_one, tangentialDeriv_nil, inv_one, mul_one, one_mul]
    refine ⟨g, ⟨?_, hg, hw.congr_fun_ae huv, hdiv, ?_⟩, ae_eq_gradient_of_contDiffOn hE hw huv hv,
      (scalarRms_congr_ae huv).ge⟩
    · exact hu.ae_eq huv
    · refine hext.congr_fun_ae ?_
      have : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)), x ∈ {x : Vec d | 0 < x i} →
          u x = v x := by
        rw [ae_restrict_iff' (isOpen_ball_vitali 0 R).measurableSet]
        have h' := (ae_restrict_iff' hE.measurableSet).1 huv
        filter_upwards [h'] with x hx hxB hxH using hx ⟨hxB, hxH⟩
      filter_upwards [this] with x hx
      by_cases hxH : x ∈ {x : Vec d | 0 < x i}
      · simp [indicator_of_mem hxH, hx hxH]
      · simp [indicator_of_notMem hxH]
  | succ m ih =>
    obtain ⟨C, hC, hiter⟩ := ih
    refine ⟨C₀ * 2 ^ (m + 1) * C, by positivity,
      fun A hAt hA i R hR u g v hs hv huv ks hks hki => ?_⟩
    obtain ⟨k, ks', rfl⟩ : ∃ k ks', ks = k :: ks' := by
      cases ks with
      | nil => simp at hks
      | cons k ks' => exact ⟨k, ks', rfl⟩
    simp only [List.length_cons, add_left_inj] at hks
    have hki' : ∀ k' ∈ ks', k' ≠ i := fun k' hk' => hki k' (List.mem_cons_of_mem k hk')
    have hk : k ≠ i := hki k List.mem_cons_self
    obtain ⟨Dw, hsol, hDw, hbd⟩ := hiter A hAt hA i R hR u g v hs hv huv ks' hks hki'
    have hbdd : ∀ ξ : Vec d, euclideanNorm (A.mulVec ξ) ≤ Λ * euclideanNorm ξ :=
      euclideanNorm_mulVec_le_mul_of_bounds (by linarith) hAt hA
    have hRm : 0 < R / 2 ^ m := by positivity
    obtain ⟨G, hG⟩ := hsol.tangential (fun ξ => (hA ξ).1) hbdd hk hRm
    rw [div_div, ← pow_succ] at hG
    have hRm1 : 0 < R / 2 ^ (m + 1) := by positivity
    have hsub := halfBall_subset (d := d) (show R / 2 ^ (m + 1) ≤ R / 2 ^ m from
      div_le_div_of_nonneg_left hR.le (by positivity) (pow_le_pow_right₀ (by norm_num)
        (Nat.le_succ m))) i
    -- the component `k` of `Dw` is `∂_k ∂_{ks'} v` a.e.
    have hcomp : ∀ᵐ x ∂(volume.restrict (ball 0 (R / 2 ^ (m + 1)) ∩ {x | 0 < x i})),
        Dw x k = tangentialDeriv (k :: ks') v x := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hDw] with x hx
      rw [hx]; rfl
    have hvk : ContDiffOn ℝ (⊤ : ℕ∞) (tangentialDeriv (k :: ks') v)
        (ball 0 (R / 2 ^ (m + 1)) ∩ {x | 0 < x i}) :=
      (contDiffOn_tangentialDeriv (isOpen_halfBall R i) hv _).mono
        (halfBall_subset (div_le_self hR.le (one_le_pow₀ (by norm_num))) i)
    obtain ⟨hu', hg', hw', hdiv', hext'⟩ := hG
    have hE' := isOpen_halfBall (R / 2 ^ (m + 1)) i
    refine ⟨G, ⟨hu'.ae_eq hcomp, hg', hw'.congr_fun_ae hcomp, hdiv', ?_⟩,
      ae_eq_gradient_of_contDiffOn hE' hw' hcomp hvk, ?_⟩
    · refine hext'.congr_fun_ae ?_
      have : ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) (R / 2 ^ (m + 1)))),
          x ∈ {x : Vec d | 0 < x i} → Dw x k = tangentialDeriv (k :: ks') v x := by
        rw [ae_restrict_iff' (isOpen_ball_vitali 0 _).measurableSet]
        have h' := (ae_restrict_iff' hE'.measurableSet).1 hcomp
        filter_upwards [h'] with x hx hxB hxH using hx ⟨hxB, hxH⟩
      filter_upwards [this] with x hx
      by_cases hxH : x ∈ {x : Vec d | 0 < x i}
      · simp [indicator_of_mem hxH, hx hxH]
      · simp [indicator_of_notMem hxH]
    · -- `‖∂_k w‖ ≤ ‖∇w‖ ≤ C₀ (R/2^{m+1})⁻¹ ‖w‖` on `E_{R/2^{m+1}} ⊆ E_{R/2^m}`
      have hcac' := hcac A hAt hA i (R / 2 ^ m) (tangentialDeriv ks' v) Dw hsol (R / 2 ^ m)
        (1 / 2) hRm le_rfl le_rfl (by norm_num)
      have hhalf : 1 / 2 * (R / 2 ^ m) = R / 2 ^ (m + 1) := by rw [pow_succ]; field_simp
      rw [hhalf] at hcac'
      have hc1 : scalarRms volume (ball 0 (R / 2 ^ (m + 1)) ∩ {x | 0 < x i})
          (tangentialDeriv (k :: ks') v) ≤
          vectorRms volume (ball 0 (R / 2 ^ (m + 1)) ∩ {x | 0 < x i}) Dw := by
        rw [← scalarRms_congr_ae hcomp]
        exact scalarRms_coord_le_vectorRms (fun j => (hsol.2.1 j).mono_measure
          (Measure.restrict_mono hsub le_rfl)) k
      have hinv : ((1 - 1 / 2) * (R / 2 ^ m))⁻¹ = 2 ^ (m + 1) * (R ^ (m + 1))⁻¹ * R ^ m := by
        field_simp; ring
      calc scalarRms volume (ball 0 (R / 2 ^ (m + 1)) ∩ {x | 0 < x i})
            (tangentialDeriv (k :: ks') v)
          ≤ C₀ * ((1 - 1 / 2) * (R / 2 ^ m))⁻¹ *
            scalarRms volume (ball 0 (R / 2 ^ m) ∩ {x | 0 < x i}) (tangentialDeriv ks' v) :=
            hc1.trans hcac'
        _ ≤ C₀ * ((1 - 1 / 2) * (R / 2 ^ m))⁻¹ *
            (C * (R ^ m)⁻¹ * scalarRms volume (ball 0 R ∩ {x | 0 < x i}) u) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = C₀ * 2 ^ (m + 1) * C * (R ^ (m + 1))⁻¹ *
            scalarRms volume (ball 0 R ∩ {x | 0 < x i}) u := by
            rw [hinv]; field_simp

end QSH
