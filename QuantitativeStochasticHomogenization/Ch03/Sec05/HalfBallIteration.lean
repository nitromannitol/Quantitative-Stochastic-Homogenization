import QuantitativeStochasticHomogenization.Ch03.Sec05.HalfBallTangential
import QuantitativeStochasticHomogenization.Ch03.Sec03.EllipsoidSmoothTransfer
import QuantitativeStochasticHomogenization.Ch03.Sec03.WeakRestriction
import QuantitativeStochasticHomogenization.Ch03.Sec03.SolutionLimit
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakProduct
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevLinearEstimates
import QuantitativeStochasticHomogenization.Ch04.Sec03.TrialGapCore
import QuantitativeStochasticHomogenization.AppB.ExtensionH2C11
import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# Lemma 3.30, third step: the iteration (3.123)

Armstrong–Kuusi–Mourrat, Section 3.5, the proof of Lemma 3.30: "The Caccioppoli estimate (cf.
Lemma C.8) then implies that, for `r ∈ (0, R)` and `σ ∈ [½, 1)`,
`‖∇u_m‖_{L²(E_{σr})} ≤ C_m ((1 - σ) r)⁻¹ ‖u_m‖_{L²(E_r)}`. This gives iteratively that
`‖∇u_{m-1}‖_{L²(E_{r/2})} ≤ C_m r^{-m} ‖u‖_{L²(E_r)}`" (3.123), `u_m = (∇')^m u`.

* `hasWeakGradient_gradient_of_contDiffOn`, `ae_eq_gradient_of_contDiffOn`: on an open set the
  weak gradient of a function that agrees a.e. with a smooth `v` is `∇v` a.e.; this identifies the
  weak tangential derivatives with the derivatives of the smooth representative.
* `HalfBallZeroSolution.exists_caccioppoli`: the Caccioppoli estimate of the first step for the
  constant matrix `A` and `e = e_i`.
* `HalfBallZeroSolution.congr_ae`, `coordinateDerivative_comm_of_contDiffOn`: a.e. congruence and
  the symmetry of second derivatives on open sets.
* `memLp_halfBall_of_local`, `HalfBallZeroSolution.tangential_sigma`: for a smooth `w` with
  `(w, ∇w)` a `HalfBallZeroSolution` on `E_R`, `k ≠ i` and `σ ∈ (0, 1)`, `(∂_k w, ∇∂_k w)` is one
  on `E_{σR}`. Near the flat part the square integrability of `∇∂_k w` comes from the tangential
  difference quotients on half balls `B_{(1-σ)R}(c) ∩ {x_i > 0}` centered on the flat part, away
  from it from the continuity of the smooth `w`; finitely many such half balls cover.
* `halfBall_tangential_iterate` ((3.123)): `N` steps of size `R/(4N)`, i.e. `σ = r'/r ∈ [½, 1)`
  with `(1 - σ) r = R/(4N)`; for `|ks| ≤ N` tangential directions,
  `‖∂_{ks} w‖_{L̲²(E_{R(1-|ks|/(4N))})} ≤ C^{|ks|} R^{-|ks|} ‖w‖_{L̲²(E_R)}`, `C = C(N, d, Λ)`.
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
    (integrableOn_mul_spatialTest (hfc.locallyIntegrableOn hU.measurableSet)
      hφj).integrable_of_forall_notMem_eq_zero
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

/-! ## Congruence -/

theorem HasWeakGradient.congr_grad_ae {U : Set (Vec d)} {w : Vec d → ℝ} {g g' : Vec d → Vec d}
    (h : HasWeakGradient U w g) (hgg : ∀ᵐ x ∂(volume.restrict U), g x = g' x) :
    HasWeakGradient U w g' := fun j =>
  ⟨(h j).1, (h j).2.1.congr (by filter_upwards [hgg] with x hx; rw [hx]), fun φ hφ => by
    rw [(h j).2.2 φ hφ]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hgg] with x hx
    rw [hx]⟩

private theorem ae_indicator_congr {R : ℝ} {i : Fin d} {f f' : Vec d → ℝ}
    (h : ∀ᵐ x ∂(volume.restrict (ball 0 R ∩ {x | 0 < x i})), f x = f' x) :
    ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) R)),
      {x : Vec d | 0 < x i}.indicator f x = {x : Vec d | 0 < x i}.indicator f' x := by
  have h' := (ae_restrict_iff' (isOpen_halfBall R i).measurableSet).1 h
  rw [ae_restrict_iff' (isOpen_ball_vitali 0 R).measurableSet]
  filter_upwards [h'] with x hx hxB
  by_cases hxH : x ∈ {x : Vec d | 0 < x i}
  · simp [indicator_of_mem hxH, hx ⟨hxB, hxH⟩]
  · simp [indicator_of_notMem hxH]

/-- `HalfBallZeroSolution` only depends on the a.e. classes on `E_R`. -/
theorem HalfBallZeroSolution.congr_ae {A : Mat d} {i : Fin d} {R : ℝ} {u u' : Vec d → ℝ}
    {g g' : Vec d → Vec d} (h : HalfBallZeroSolution A i R u g)
    (hu : ∀ᵐ x ∂(volume.restrict (ball 0 R ∩ {x | 0 < x i})), u x = u' x)
    (hg : ∀ᵐ x ∂(volume.restrict (ball 0 R ∩ {x | 0 < x i})), g x = g' x) :
    HalfBallZeroSolution A i R u' g' := by
  obtain ⟨hu2, hg2, hw, hdiv, hext⟩ := h
  have hgj : ∀ j, ∀ᵐ x ∂(volume.restrict (ball 0 R ∩ {x | 0 < x i})), g x j = g' x j :=
    fun j => by filter_upwards [hg] with x hx; rw [hx]
  refine ⟨hu2.ae_eq hu, fun j => (hg2 j).ae_eq (hgj j),
    (hw.congr_fun_ae hu).congr_grad_ae hg, ⟨fun l => (hdiv.1 l).congr ?_, hdiv.2.1,
      fun φ hφ => ?_⟩, ?_⟩
  · filter_upwards [hg] with x hx; rw [hx]
  · rw [← hdiv.2.2 φ hφ]
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx]
  · refine (hext.congr_fun_ae (ae_indicator_congr hu)).congr_grad_ae ?_
    have := fun j => ae_indicator_congr (R := R) (hgj j)
    filter_upwards [ae_all_iff.2 this] with x hx
    funext j
    have := hx j
    by_cases hxH : x ∈ {x : Vec d | 0 < x i}
    · simpa [indicator_of_mem hxH] using this
    · simp [indicator_of_notMem hxH]

/-! ## Symmetry of second derivatives on open sets -/

theorem coordinateDerivative_comm_of_contDiffOn {U : Set (Vec d)} (hU : IsOpen U)
    {f : Vec d → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) {x : Vec d} (hx : x ∈ U) (j k : Fin d) :
    coordinateDerivative j (coordinateDerivative k f) x =
      coordinateDerivative k (coordinateDerivative j f) x := by
  have hfx : ContDiffAt ℝ (⊤ : ℕ∞) f x := hf.contDiffAt (hU.mem_nhds hx)
  have hc : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hfx.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have e : ∀ a b : Fin d, coordinateDerivative a (coordinateDerivative b f) x =
      fderiv ℝ (fderiv ℝ f) x (unitVector a) (unitVector b) := by
    intro a b
    unfold coordinateDerivative
    rw [fderiv_clm_apply hc (differentiableAt_const _)]
    simp
  rw [e, e]
  exact (hfx.isSymmSndFDerivAt (by simp)) _ _

/-! ## Square integrability near the flat part from local pieces -/

private theorem euclideanNorm_update_le (x : Vec d) (i : Fin d) :
    euclideanNorm (Function.update x i 0) ≤ euclideanNorm x := by
  refine Real.sqrt_le_sqrt ?_
  unfold euclideanSq dot
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp [mul_self_nonneg]
  · simp [Function.update_of_ne hj]

private theorem euclideanNorm_sub_update (x : Vec d) (i : Fin d) :
    euclideanNorm (x - Function.update x i 0) = |x i| := by
  have : x - Function.update x i 0 = x i • unitVector i := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [unitVector]
    · simp [unitVector, hj]
  rw [this, euclideanNorm_smul_unitVector_eq_abs]

/-- A function continuous on `E_R` and square integrable on every half ball
`B_{(1-σ)R/2}(c) ∩ {x_i > 0}` centered on the flat part, `|c| ≤ σR`, is square integrable on
`E_{σR}`: these half balls and a compact part of `E_R` away from the flat part cover `E_{σR}`. -/
theorem memLp_halfBall_of_local {R σ : ℝ} (hR : 0 < R) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {i : Fin d} {F : Vec d → ℝ} (hF : ContinuousOn F (ball 0 R ∩ {x | 0 < x i}))
    (hloc : ∀ c : Vec d, c i = 0 → euclideanNorm c ≤ σ * R →
      MemLp F 2 (volume.restrict (ball c ((1 - σ) * R / 2) ∩ {x | 0 < x i}))) :
    MemLp F 2 (volume.restrict (ball 0 (σ * R) ∩ {x | 0 < x i})) := by
  set ρ := (1 - σ) * R with hρdef
  have hρ : 0 < ρ := mul_pos (by linarith) hR
  have hσR : σ * R < R := by nlinarith
  set K : Set (Vec d) := {c | c i = 0 ∧ euclideanNorm c ≤ σ * R} with hKdef
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_eq (continuous_apply i) continuous_const).inter
        (isClosed_le continuous_euclideanNorm_vec continuous_const)
    · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨σ * R, fun c hc => ?_⟩
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      rw [Real.norm_eq_abs]
      exact (abs_apply_le_euclideanNorm c j).trans hc.2
  obtain ⟨t, htK, hcover⟩ := hKc.elim_nhds_subcover (fun c => ball c (ρ / 4))
    fun c _ => (isOpen_ball_vitali c _).mem_nhds
      (show euclideanNorm (c - c) < ρ / 4 by simp [euclideanNorm, euclideanSq, dot]; positivity)
  set T' : Set (Vec d) := {x | euclideanNorm x ≤ σ * R ∧ ρ / 4 ≤ x i} with hT'def
  have hT'c : IsCompact T' := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_euclideanNorm_vec continuous_const).inter
        (isClosed_le continuous_const (continuous_apply i))
    · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨σ * R, fun c hc => ?_⟩
      rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
      rw [Real.norm_eq_abs]
      exact (abs_apply_le_euclideanNorm c j).trans hc.1
  have hT'E : T' ⊆ ball 0 R ∩ {x | 0 < x i} := fun x hx =>
    ⟨(show euclideanNorm (x - 0) < R by rw [sub_zero]; linarith [hx.1]),
      (show 0 < x i by linarith [hx.2, show 0 < ρ / 4 by positivity])⟩
  have hF2 : ContinuousOn (fun x => F x ^ 2) (ball 0 R ∩ {x | 0 < x i}) := hF.pow 2
  have hIT : IntegrableOn (fun x => F x ^ 2) T' := (hF2.mono hT'E).integrableOn_compact hT'c
  have hIloc : IntegrableOn (fun x => F x ^ 2)
      (⋃ c ∈ t, ball c (ρ / 2) ∩ {x | 0 < x i}) :=
    integrableOn_finset_iUnion.2 fun c hc => (hloc c (htK c hc).1 (htK c hc).2).integrable_sq
  have hsub : ball 0 (σ * R) ∩ {x | 0 < x i} ⊆
      T' ∪ ⋃ c ∈ t, ball c (ρ / 2) ∩ {x | 0 < x i} := by
    intro x hx
    have hxn : euclideanNorm x < σ * R := by
      have : euclideanNorm (x - 0) < σ * R := hx.1
      rwa [sub_zero] at this
    by_cases hxi : ρ / 4 ≤ x i
    · exact Or.inl ⟨hxn.le, hxi⟩
    · refine Or.inr ?_
      set x' := Function.update x i 0 with hx'def
      have hx'K : x' ∈ K := ⟨by simp [hx'def], (euclideanNorm_update_le x i).trans hxn.le⟩
      obtain ⟨c, hct, hc⟩ := mem_iUnion₂.1 (hcover hx'K)
      refine mem_iUnion₂.2 ⟨c, hct, ?_, hx.2⟩
      have h1 : euclideanNorm (x - x') < ρ / 4 := by
        rw [euclideanNorm_sub_update, abs_of_pos hx.2]
        linarith
      have h2 : euclideanNorm (x' - c) < ρ / 4 := hc
      show euclideanNorm (x - c) < ρ / 2
      calc euclideanNorm (x - c) = euclideanNorm ((x - x') + (x' - c)) := by
            congr 1; abel
        _ ≤ euclideanNorm (x - x') + euclideanNorm (x' - c) := euclideanNorm_add_le' _ _
        _ < ρ / 2 := by linarith
  have hmeas : AEStronglyMeasurable F (volume.restrict (ball 0 (σ * R) ∩ {x | 0 < x i})) :=
    (hF.mono (halfBall_subset hσR.le i)).aestronglyMeasurable
      (isOpen_halfBall (σ * R) i).measurableSet
  refine (memLp_two_iff_integrable_sq hmeas).2 ?_
  exact (hIT.union hIloc).mono_set hsub

/-! ## The tangential step on `E_{σR}` -/

/-- **The tangential step**: if `w` is smooth on `E_R` and `(w, ∇w)` is a `HalfBallZeroSolution`
on `E_R`, then for `k ≠ i` and `σ ∈ (0, 1)`, `(∂_k w, ∇∂_k w)` is one on `E_{σR}`. The square
integrability of `∇ ∂_k w` up to the flat part comes from the tangential difference quotients on
the half balls `B_{(1-σ)R}(c) ∩ {x_i > 0}`, `c` on the flat part. -/
theorem HalfBallZeroSolution.tangential_sigma {A : Mat d} {Λ : ℝ}
    (hcoer : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (A.mulVec ξ))
    (hbdd : ∀ ξ : Vec d, euclideanNorm (A.mulVec ξ) ≤ Λ * euclideanNorm ξ)
    {i k : Fin d} (hki : k ≠ i) {R σ : ℝ} (hR : 0 < R) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {w : Vec d → ℝ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (ball 0 R ∩ {x | 0 < x i}))
    (h : HalfBallZeroSolution A i R w (gradient w)) :
    HalfBallZeroSolution A i (σ * R) (coordinateDerivative k w)
      (gradient (coordinateDerivative k w)) := by
  have hE := isOpen_halfBall R i
  have hσR : σ * R ≤ R := by nlinarith
  have hsub := halfBall_subset (d := d) hσR i
  have hE' := isOpen_halfBall (σ * R) i
  set G : Vec d → Vec d := fun x j => coordinateDerivative k (coordinateDerivative j w) x
    with hGdef
  have hwj : ∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDerivative j w) (ball 0 R ∩ {x | 0 < x i}) :=
    fun j => contDiffOn_coordinateDerivative hE hw j
  -- `∂_k ∂_j w` is the weak derivative of `∂_j w` on every open subset of `E_R`
  have hGd : ∀ (V : Set (Vec d)), IsOpen V → V ⊆ ball 0 R ∩ {x | 0 < x i} → ∀ j,
      HasWeakPartialDerivative V k (fun x => gradient w x j) (fun x => G x j) :=
    fun V hV hVE j => hasWeakGradient_gradient_of_contDiffOn hV ((hwj j).mono hVE) k
  -- square integrability on `E_{σR}`
  have hGL2 : ∀ j, MemLp (fun x => G x j) 2 (volume.restrict (ball 0 (σ * R) ∩ {x | 0 < x i})) := by
    intro j
    refine memLp_halfBall_of_local hR hσ0 hσ1
      ((contDiffOn_coordinateDerivative hE (hwj j) k).continuousOn) fun c hci hcn => ?_
    have hρ : 0 < (1 - σ) * R := mul_pos (by linarith) hR
    have hcB : ball c ((1 - σ) * R) ⊆ ball 0 R := fun y hy => by
      have h1 : euclideanNorm (y - c) < (1 - σ) * R := hy
      show euclideanNorm (y - 0) < R
      calc euclideanNorm (y - 0) = euclideanNorm ((y - c) + c) := by congr 1; abel
        _ ≤ euclideanNorm (y - c) + euclideanNorm c := euclideanNorm_add_le' _ _
        _ < R := by nlinarith
    obtain ⟨G', hG'L2, hG'd⟩ := h.exists_tangentialDerivative hcoer hbdd hki hρ hcB
    have hV : IsOpen (ball c ((1 - σ) * R / 2) ∩ {x | 0 < x i}) :=
      (isOpen_ball_vitali c _).inter (isOpen_lt continuous_const (continuous_apply i))
    have hVE : ball c ((1 - σ) * R / 2) ∩ {x | 0 < x i} ⊆ ball 0 R ∩ {x | 0 < x i} :=
      inter_subset_inter_left _ fun y hy => hcB (show euclideanNorm (y - c) < (1 - σ) * R from
        lt_of_lt_of_le hy (by linarith))
    have hae := (hG'd j).ae_eq hV (hGd _ hV hVE j)
    refine (hG'L2 j).ae_eq ?_
    exact (ae_restrict_iff' hV.measurableSet).2 hae
  have hstep := h.of_tangentialDerivative hki (mul_pos hσ0 hR) hσR hGL2
    (hGd _ hE' hsub)
  refine hstep.congr_ae (Eventually.of_forall fun x => rfl) ?_
  refine (ae_restrict_iff' hE'.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
  funext j
  exact coordinateDerivative_comm_of_contDiffOn hE hw (hsub hx) k j

/-! ## The iteration -/

/-- **The iteration (3.123)**: with `N` steps of size `R/(4N)`, for a list `ks` of at most `N`
tangential directions, `(∂_{ks} w, ∇ ∂_{ks} w)` is a `HalfBallZeroSolution` on
`E_{R(1 - |ks|/(4N))}` and
`‖∂_{ks} w‖_{L̲²(E_{R(1-|ks|/(4N))})} ≤ C^{|ks|} R^{-|ks|} ‖w‖_{L̲²(E_R)}`,
`C = C(N, d, Λ)`: each step is the Caccioppoli estimate `‖∇w'‖_{L̲²(E_{σr})} ≤
C₀ ((1-σ) r)⁻¹ ‖w'‖_{L̲²(E_r)}` with `(1 - σ) r = R/(4N)`. -/
theorem halfBall_tangential_iterate {Λ : ℝ} (hΛ : 1 ≤ Λ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Mat d), A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ (i : Fin d) (R : ℝ), 0 < R → ∀ w : Vec d → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) w (ball 0 R ∩ {x | 0 < x i}) →
      HalfBallZeroSolution A i R w (gradient w) →
      ∀ ks : List (Fin d), ks.length ≤ N → (∀ k ∈ ks, k ≠ i) →
        HalfBallZeroSolution A i (R * (1 - ks.length / (4 * N)))
            (tangentialDeriv ks w) (gradient (tangentialDeriv ks w)) ∧
          scalarRms volume (ball 0 (R * (1 - ks.length / (4 * N))) ∩ {x | 0 < x i})
              (tangentialDeriv ks w) ≤
            C ^ ks.length * (R ^ ks.length)⁻¹ *
              scalarRms volume (ball 0 R ∩ {x | 0 < x i}) w := by
  obtain ⟨C₀, hC₀, hcac⟩ := HalfBallZeroSolution.exists_caccioppoli (d := d) hΛ
  refine ⟨4 * N * C₀, by positivity, fun A hAt hA i R hR w hw hs => ?_⟩
  have hbdd : ∀ ξ : Vec d, euclideanNorm (A.mulVec ξ) ≤ Λ * euclideanNorm ξ :=
    euclideanNorm_mulVec_le_mul_of_bounds (by linarith) hAt hA
  have hE := isOpen_halfBall R i
  intro ks
  induction ks with
  | nil =>
    intro _ _
    simp only [List.length_nil, CharP.cast_eq_zero, zero_div, sub_zero, mul_one, pow_zero,
      inv_one, tangentialDeriv_nil, one_mul, le_refl, and_true]
    exact hs
  | cons k ks ih =>
    intro hlen hki
    simp only [List.length_cons] at hlen ⊢
    have hk : k ≠ i := hki k List.mem_cons_self
    obtain ⟨hsol, hbd⟩ := ih (by omega) fun k' hk' => hki k' (List.mem_cons_of_mem k hk')
    set m := ks.length with hm
    have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hmN : (m : ℝ) + 1 ≤ N := by exact_mod_cast hlen
    set r := R * (1 - m / (4 * N)) with hr
    set r' := R * (1 - ((m + 1 : ℕ) : ℝ) / (4 * N)) with hr'
    have hrpos : 0 < r := by
      rw [hr]; refine mul_pos hR ?_
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hr'pos : 0 < r' := by
      rw [hr']; refine mul_pos hR ?_
      rw [sub_pos, div_lt_one (by positivity)]; push_cast; linarith
    have hrr' : r - r' = R / (4 * N) := by rw [hr, hr']; push_cast; field_simp; ring
    have hrR : r ≤ R := by
      rw [hr]; refine mul_le_of_le_one_right hR.le ?_
      have : 0 ≤ (m : ℝ) / (4 * N) := by positivity
      linarith
    set σ := r' / r with hσ
    have hσr : σ * r = r' := by rw [hσ]; field_simp
    have hσ1 : σ < 1 := by rw [hσ, div_lt_one hrpos]; linarith [show 0 < R / (4 * N) by positivity]
    have hσ0 : 0 < σ := div_pos hr'pos hrpos
    have hσ2 : 1 / 2 ≤ σ := by
      rw [hσ, le_div_iff₀ hrpos]
      have h1 : R * (3 / 4) ≤ r' := by
        have : ((m + 1 : ℕ) : ℝ) / (4 * N) ≤ 1 / 4 := by
          rw [div_le_iff₀ (by positivity)]; push_cast; linarith
        rw [hr']; nlinarith
      nlinarith
    have hwr : ContDiffOn ℝ (⊤ : ℕ∞) (tangentialDeriv ks w) (ball 0 r ∩ {x | 0 < x i}) :=
      (contDiffOn_tangentialDeriv hE hw ks).mono (halfBall_subset hrR i)
    have hnext := hsol.tangential_sigma (fun ξ => (hA ξ).1) hbdd hk hrpos hσ0 hσ1 hwr
    rw [hσr] at hnext
    have hr'eq : R * (1 - ((ks.length + 1 : ℕ) : ℝ) / (4 * N)) = r' := rfl
    refine ⟨by rw [tangentialDeriv_cons]; exact hnext, ?_⟩
    rw [tangentialDeriv_cons]
    -- `‖∂_k w'‖ ≤ ‖∇w'‖ ≤ C₀ (R/(4N))⁻¹ ‖w'‖`
    have hcac' := hcac A hAt hA i r (tangentialDeriv ks w) (gradient (tangentialDeriv ks w)) hsol r
      σ hrpos le_rfl hσ2 hσ1
    rw [hσr, show (1 - σ) * r = R / (4 * N) by rw [sub_mul, one_mul, hσr, hrr']] at hcac'
    have hsub' := halfBall_subset (d := d)
      (show r' ≤ r by linarith [show 0 < R / (4 * N) by positivity]) i
    have hc1 : scalarRms volume (ball 0 r' ∩ {x | 0 < x i})
        (coordinateDerivative k (tangentialDeriv ks w)) ≤
        vectorRms volume (ball 0 r' ∩ {x | 0 < x i}) (gradient (tangentialDeriv ks w)) :=
      scalarRms_coord_le_vectorRms (fun j => (hsol.2.1 j).mono_measure
        (Measure.restrict_mono hsub' le_rfl)) k
    calc scalarRms volume (ball 0 r' ∩ {x | 0 < x i})
          (coordinateDerivative k (tangentialDeriv ks w))
        ≤ C₀ * (R / (4 * N))⁻¹ * scalarRms volume (ball 0 r ∩ {x | 0 < x i})
            (tangentialDeriv ks w) := hc1.trans hcac'
      _ ≤ C₀ * (R / (4 * N))⁻¹ * ((4 * N * C₀) ^ m * (R ^ m)⁻¹ *
            scalarRms volume (ball 0 R ∩ {x | 0 < x i}) w) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (4 * N * C₀) ^ (m + 1) * (R ^ (m + 1))⁻¹ *
            scalarRms volume (ball 0 R ∩ {x | 0 < x i}) w := by
          field_simp; ring

end QSH
