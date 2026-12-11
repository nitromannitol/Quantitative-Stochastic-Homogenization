import QuantitativeStochasticHomogenization.AppB.KadlecApproximationFlat
import QuantitativeStochasticHomogenization.AppB.H2Energy

/-!
# Approximation of `H² ∩ H¹₀` in one chart and in the interior

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.18 on convex domains (AKM 28572-28586, which
cite Grisvard 3.1.2.1). Plan row K3, step 2 (density), the route "flatten, odd reflection,
mollify, unflatten" in one chart, and the interior piece.

Filled gap (AKM 28572-28586 cite the result without proof).

* `IsW01p.h01_two`: `W^{1,2}_0` in the norm (B.1) is `H¹₀` in the sense of (1.7).
* `IsW2p.ae_eq_hessian`: the weak second derivatives of a function are unique a.e.
* `isW2p_of_contDiff`: a smooth compactly supported function is in `H²(U)` with its classical
  derivatives.
* `exists_kadlecApprox_chart`: let `Φ` flatten a chart in which `U` is `{(Φ x)_i > 0}` on
  `P = Φ⁻¹(B_r(z))`, `z_i = 0`, with `γ` smooth. For `u ∈ H² ∩ H¹₀(U)` and a cutoff `ζ` supported
  in `P`, the function `(ζu) ∘ Φ⁻¹` is approximated on the half-ball by the smooth `ψ_n` of the
  flat step, and the `ψ_n ∘ Φ` are smooth, vanish on `∂U`, and their second derivatives converge
  to those of `ζu` in `L²(U)`.
* `exists_kadlecApprox_interior`: a function of `H²(U)` vanishing outside a compact subset of `U` is
  approximated by its mollifications, supported in `U`.
-/

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Convolution Matrix

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Preliminaries -/

private theorem tsupport_coordDeriv_subset_kc (k : Fin d) (f : Vec d → ℝ) :
    tsupport (coordinateDerivative k f) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ (unitVector k)

private theorem tendsto_integral_sq_kc {μ : Measure (Vec d)} {f : ℕ → Vec d → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (h : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 0) := by
  have e : ∀ n, ∫ x, f n x ^ 2 ∂μ = (eLpNorm (f n) 2 μ ^ 2).toReal := fun n => by
    rw [eLpNorm_two_sq_eq_ofReal_integral_kad (hf n),
      ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _)]
  simp only [e]
  have h2 : Tendsto (fun n => eLpNorm (f n) 2 μ ^ 2) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.pow (n := 2) h
    rwa [zero_pow two_ne_zero] at this
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  rwa [ENNReal.toReal_zero] at this

/-- **`W^{1,2}_0` in the norm (B.1) is `H¹₀` in the sense of (1.7)**: the approximation in the norm
is an approximation in the integrals of the squares. -/
theorem IsW01p.h01_two {U : Set (Vec d)} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (h : IsW01p U 2 u g) : H01 U u g := by
  obtain ⟨⟨hu, hg, hw⟩, v, hv, hconv⟩ := h
  have hvm : ∀ n, MemLp (v n) 2 (volume.restrict U) := fun n =>
    ((hv n).1.continuous.memLp_of_hasCompactSupport (hv n).2.1).restrict U
  have hDvm : ∀ n k, MemLp (fun x => gradient (v n) x k) 2 (volume.restrict U) := fun n k =>
    ((contDiff_top_coordinateDerivative (hv n).1 k).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.coordinateDerivative (hv n).2.1 k)).restrict U
  have h0 : Tendsto (fun n => eLpNorm (fun x => v n x - u x) 2 (volume.restrict U)) atTop
      (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ => zero_le)
      fun n => le_self_add
  have hk : ∀ k, Tendsto (fun n => eLpNorm (fun x => gradient (v n) x k - g x k) 2
      (volume.restrict U)) atTop (𝓝 0) := fun k =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hconv (fun _ => zero_le)
      fun n => (Finset.single_le_sum (f := fun k => eLpNorm (fun x =>
        (gradient (v n) x - g x) k) 2 (volume.restrict U)) (fun _ _ => zero_le)
        (Finset.mem_univ k)).trans le_add_self
  refine ⟨hu, hg, hw, v, hv, tendsto_integral_sq_kc (fun n => (hvm n).sub hu) h0, ?_⟩
  have e : ∀ n, ∫ x in U, euclideanSq (gradient (v n) x - g x) =
      ∑ k : Fin d, ∫ x in U, (gradient (v n) x k - g x k) ^ 2 := fun n => by
    simp only [euclideanSq, dot, Pi.sub_apply]
    rw [← integral_finsetSum _ fun k _ => ?_]
    · simp only [sq]
    · exact ((hDvm n k).sub (hg.eval k)).integrable_sq
  simp only [e]
  have := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun k _ =>
    tendsto_integral_sq_kc (fun n => (hDvm n k).sub (hg.eval k)) (hk k)
  simpa using this

/-- **Uniqueness of the weak second derivatives**: two `W^{2,p}(U)` descriptions of a.e. the same
function have a.e. the same second derivatives in `U`. -/
theorem IsW2p.ae_eq_hessian {U : Set (Vec d)} (hU : IsOpen U) {p : ℝ≥0∞} {f f' : Vec d → ℝ}
    {G G' : Vec d → Vec d} {H H' : Fin d → Vec d → Vec d} (h : IsW2p U p f G H)
    (h' : IsW2p U p f' G' H') (hf : f =ᵐ[volume.restrict U] f') (k : Fin d) :
    ∀ᵐ x ∂(volume.restrict U), H k x = H' k x := by
  have hG := HasWeakGradient.ae_eq hU (h.1.2.2.congr_ae hf EventuallyEq.rfl) h'.1.2.2
  have hGU : ∀ᵐ x ∂(volume.restrict U), G x = G' x :=
    (ae_restrict_iff' hU.measurableSet).2 hG
  exact (ae_restrict_iff' hU.measurableSet).2 (HasWeakGradient.ae_eq hU
    ((h.2 k).2.2.congr_ae (hGU.mono fun x hx => congrFun hx k) EventuallyEq.rfl) (h'.2 k).2.2)

/-- The difference of two functions of `W^{2,p}(U)`. -/
theorem IsW2p.sub {U : Set (Vec d)} {p : ℝ≥0∞} {u v : Vec d → ℝ} {Du Dv : Vec d → Vec d}
    {D2u D2v : Fin d → Vec d → Vec d} (hu : IsW2p U p u Du D2u) (hv : IsW2p U p v Dv D2v) :
    IsW2p U p (fun x => u x - v x) (fun x => Du x - Dv x) (fun k x => D2u k x - D2v k x) :=
  (hu.linearCombination hv 1 (-1)).congr_ae
    (Eventually.of_forall fun x => by simp [sub_eq_add_neg])
    (Eventually.of_forall fun x => by simp [sub_eq_add_neg]) fun k =>
      Eventually.of_forall fun x => by simp [sub_eq_add_neg]

private theorem isW1p_of_contDiff_kc (U : Set (Vec d)) {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) : IsW1p U 2 ψ (gradient ψ) := by
  have hd : ∀ k, Continuous (coordinateDerivative k ψ) := fun k =>
    (contDiff_top_coordinateDerivative hψ k).continuous
  refine ⟨(hψ.continuous.memLp_of_hasCompactSupport hψc).restrict U,
    memLp_pi_iff.2 fun k => ((hd k).memLp_of_hasCompactSupport
      (HasCompactSupport.coordinateDerivative hψc k)).restrict U, fun j => ?_⟩
  have hf : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hgj : Continuous (fun x => gradient ψ x j) := hd j
  refine ⟨hψ.continuous.locallyIntegrable.locallyIntegrableOn _,
    hgj.locallyIntegrable.locallyIntegrableOn _, fun φ hφ => ?_⟩
  have hφc : Continuous φ := hφ.1.continuous
  have hdφ := isSpatialTest_coordinateDerivative hφ j
  have hdφc : Continuous (coordinateDerivative j φ) := hdφ.1.continuous
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Vec d))) (f := ψ) (g := φ) (v := unitVector j)
    ((hgj.mul hφc).integrable_of_hasCompactSupport hφ.2.1.mul_left)
    ((hψ.continuous.mul hdφc).integrable_of_hasCompactSupport hdφ.2.1.mul_left)
    ((hψ.continuous.mul hφc).integrable_of_hasCompactSupport hφ.2.1.mul_left)
    (fun x _ => hf x) (fun x _ => hφ.1.differentiable (by simp) x)
  have hU1 : ∫ x in U, ψ x * coordinateDerivative j φ x =
      ∫ x, ψ x * coordinateDerivative j φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hdφ.2.2 h)), mul_zero]
  have hU2 : ∫ x in U, gradient ψ x j * φ x = ∫ x, gradient ψ x j * φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h)), mul_zero]
  rw [hU1, hU2]
  exact hibp

/-- A smooth compactly supported function is in `H²(U)`, with its classical first and second
derivatives. -/
theorem isW2p_of_contDiff (U : Set (Vec d)) {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) : IsW2p U 2 ψ (gradient ψ) (smoothHess ψ) :=
  ⟨isW1p_of_contDiff_kc U hψ hψc, fun k => isW1p_of_contDiff_kc U
    (contDiff_top_coordinateDerivative hψ k) (HasCompactSupport.coordinateDerivative hψc k)⟩

private theorem eLpNorm_le_w2pNorm_kc (U : Set (Vec d)) (p : ℝ≥0∞) (u : Vec d → ℝ)
    (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d) (k j : Fin d) :
    eLpNorm (fun x => D2u k x j) p (volume.restrict U) ≤ w2pNorm U p u Du D2u := by
  unfold w2pNorm
  refine le_trans ?_ le_add_self
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∑ j : Fin d,
    eLpNorm (fun x => D2u k x j) p (volume.restrict U)) (fun _ _ => zero_le) (Finset.mem_univ k))
  exact Finset.single_le_sum (f := fun j => eLpNorm (fun x => D2u k x j) p (volume.restrict U))
    (fun _ _ => zero_le) (Finset.mem_univ j)

/-- In a chart `P` on which `U = {(Φ x)_i > 0}`, the boundary points have `(Φ x)_i = 0`. -/
theorem apply_eq_zero_of_mem_frontier_of_chart {U P : Set (Vec d)} (hU : IsOpen U)
    (hP : IsOpen P) {Φ : Vec d → Vec d} (hΦ : ContinuousOn Φ P) {i : Fin d}
    (hUP : ∀ x ∈ P, x ∈ U ↔ 0 < Φ x i) {x : Vec d} (hx : x ∈ frontier U) (hxP : x ∈ P) :
    Φ x i = 0 := by
  rw [hU.frontier_eq] at hx
  have h1 : ¬ 0 < Φ x i := fun h => hx.2 ((hUP x hxP).2 h)
  by_contra hne
  have hlt : Φ x i < 0 := lt_of_le_of_ne (not_lt.1 h1) hne
  have hT : IsOpen (P ∩ Φ ⁻¹' {y | y i < 0}) :=
    hΦ.isOpen_inter_preimage hP (isOpen_lt (continuous_apply i) continuous_const)
  obtain ⟨y, ⟨hyP, hyi⟩, hyU⟩ := mem_closure_iff.1 hx.1 _ hT ⟨hxP, hlt⟩
  have h2 := (hUP y hyP).1 hyU
  have h3 : Φ y i < 0 := hyi
  linarith

/-- The flattening is as smooth as the chart function. -/
theorem contDiffAt_chartFlatten_of_contDiffAt (Q : Mat d) {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {x : Vec d} {n : WithTop ℕ∞}
    (hγ : ContDiffAt ℝ n γ (coordsExcept i (Q *ᵥ x))) :
    ContDiffAt ℝ n (chartFlatten Q i γ) x := by
  have h1 : ContDiffAt ℝ n (chartShear i (fun z => -γ z)) (Q *ᵥ x) :=
    contDiffAt_id.add ((hγ.neg.comp (Q *ᵥ x) (coordsExceptCLM i).contDiff.contDiffAt).smul
      contDiffAt_const)
  exact h1.comp x (LinearMap.toContinuousLinearMap (Matrix.toLin' Q)).contDiff.contDiffAt

/-! ## The chart step -/

/-- **The approximation in one chart** (plan row K3, step 2: flatten, odd reflection, mollify,
unflatten). Let `Φ = chartFlatten Q i γ` with `γ` smooth on `W`, `P = Φ⁻¹(B_r(z))` with `z_i = 0`,
and `U = {(Φ x)_i > 0}` on `P`. For `u ∈ H² ∩ H¹₀(U)` and `ζ` smooth with compact support in `P`
there are smooth compactly supported `φ_n` vanishing on `∂U` whose second derivatives converge in
`L²(U)` to those of `ζu` (the Leibniz formula of `IsW2p.smooth_mul`). -/
theorem exists_kadlecApprox_chart {U : Set (Vec d)} (hU : IsOpen U) {Q : Mat d}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ) {i : Fin d}
    {γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ} {W : Set ({j : Fin d // j ≠ i} → ℝ)} (hW : IsOpen W)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ W) {M L : ℝ≥0}
    (hM : ∀ k, ∀ p ∈ W, |shearSlope i γ k p| ≤ M)
    (hL : ∀ k, LipschitzOnWith L (shearSlope i γ k) W) {z : Vec d} (hz : z i = 0) {r : ℝ}
    (hzW : ball z r ⊆ chartFlatDomain i W)
    (hUP : ∀ x ∈ chartFlatten Q i γ ⁻¹' ball z r, x ∈ U ↔ 0 < chartFlatten Q i γ x i)
    {ζ : Vec d → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζP : tsupport ζ ⊆ chartFlatten Q i γ ⁻¹' ball z r) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    {D2u : Fin d → Vec d → Vec d} (hu0 : H01 U u Du) (hu : IsW2p U 2 u Du D2u) :
    ∃ φ : ℕ → Vec d → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧ (∀ n, HasCompactSupport (φ n)) ∧
      (∀ n, ∀ x ∈ frontier U, φ n x = 0) ∧
      ∀ k j, Tendsto (fun n => eLpNorm (fun x => smoothHess (φ n) k x j -
        (ζ x • D2u k x + Du x k • gradient ζ x +
          (coordinateDerivative k ζ x • Du x + u x • gradient (coordinateDerivative k ζ) x)) j)
        2 (volume.restrict U)) atTop (𝓝 0) := by
  have hγ1 : ContDiffOn ℝ 1 γ W := hγ.of_le (by exact_mod_cast le_top)
  have hPo : IsOpen (chartFlatten Q i γ ⁻¹' ball z r) :=
    isOpen_preimage_chartFlatten hW hγ.continuousOn (isOpen_ball z r) hzW
  have hPW : chartFlatten Q i γ ⁻¹' ball z r ⊆ chartDomain Q i W := preimage_chartFlatten_subset hzW
  have hUPo : IsOpen (U ∩ chartFlatten Q i γ ⁻¹' ball z r) := hU.inter hPo
  have hUPW : U ∩ chartFlatten Q i γ ⁻¹' ball z r ⊆ chartDomain Q i W :=
    inter_subset_right.trans hPW
  have hBo : IsOpen (ball z r ∩ {y : Vec d | 0 < y i}) :=
    (isOpen_ball z r).inter (isOpen_lt continuous_const (continuous_apply i))
  have hBW : ball z r ∩ {y : Vec d | 0 < y i} ⊆ chartFlatDomain i W := inter_subset_left.trans hzW
  have hΦc : ContinuousOn (chartFlatten Q i γ) (chartDomain Q i W) :=
    continuousOn_chartFlatten Q hγ.continuousOn
  -- the two sides of the chart
  have hpre : chartUnflatten Q i γ ⁻¹' (U ∩ chartFlatten Q i γ ⁻¹' ball z r) =
      ball z r ∩ {y | 0 < y i} := by
    ext y
    have key : chartUnflatten Q i γ y ∈ chartFlatten Q i γ ⁻¹' ball z r ↔ y ∈ ball z r := by
      rw [mem_preimage, chartFlatten_chartUnflatten hQ]
    constructor
    · rintro ⟨hyU, hyP⟩
      have h := (hUP _ hyP).1 hyU
      rw [chartFlatten_chartUnflatten hQ] at h
      exact ⟨key.1 hyP, h⟩
    · rintro ⟨hyB, hyi⟩
      have hyP := key.2 hyB
      refine ⟨(hUP _ hyP).2 ?_, hyP⟩
      rw [chartFlatten_chartUnflatten hQ]
      exact hyi
  have hpre2 : chartFlatten Q i γ ⁻¹' (ball z r ∩ {y | 0 < y i}) =
      U ∩ chartFlatten Q i γ ⁻¹' ball z r := by
    ext x
    constructor
    · rintro ⟨hxB, hxi⟩
      exact ⟨(hUP x hxB).2 hxi, hxB⟩
    · rintro ⟨hxU, hxP⟩
      exact ⟨hxP, (hUP x hxP).1 hxU⟩
  -- the localized function and its flattening
  have hv0 : H01 (U ∩ chartFlatten Q i γ ⁻¹' ball z r) (fun x => ζ x * u x)
      (fun x => ζ x • Du x + u x • gradient ζ x) :=
    hu0.smooth_mul_of_subset hζ hζc inter_subset_left fun x hx => ⟨hx.2, hζP hx.1⟩
  have hv := (hu.smooth_mul hζ hζc).mono (inter_subset_left (t := chartFlatten Q i γ ⁻¹' ball z r))
  have hw0 := H01.comp_chartUnflatten hQ hW hγ1 (M := (M : ℝ)) hM hUPo hUPW hv0
  obtain ⟨D2w, hw, -⟩ := IsW2p.comp_chartUnflatten hQ hW hγ1 hM hL hUPo hUPW hv
  rw [hpre] at hw0 hw
  have hKc : IsCompact (chartFlatten Q i γ '' tsupport ζ) :=
    (show IsCompact (tsupport ζ) from hζc).image_of_continuousOn (hΦc.mono (hζP.trans hPW))
  have hKB : chartFlatten Q i γ '' tsupport ζ ⊆ ball z r := by
    rintro _ ⟨x, hx, rfl⟩
    exact hζP hx
  -- the flat step
  obtain ⟨K', ψ, hK'c, hK'B, hψs, hψK', hψ0, hconv⟩ := exists_smooth_approx_halfBall hz hKc hKB
    hw0 hw fun y hy => by
      have h : chartUnflatten Q i γ y ∉ tsupport ζ := fun h =>
        hy ⟨_, h, chartFlatten_chartUnflatten hQ i γ y⟩
      simp only [image_eq_zero_of_notMem_tsupport h, zero_mul]
  -- back to the physical side
  set S := chartUnflatten Q i γ '' K' with hS
  have hSc : IsCompact S := hK'c.image_of_continuousOn
    ((continuousOn_chartUnflatten Q hγ.continuousOn).mono (hK'B.trans hzW))
  have hSP : S ⊆ chartFlatten Q i γ ⁻¹' ball z r := by
    rintro _ ⟨y, hy, rfl⟩
    show chartFlatten Q i γ (chartUnflatten Q i γ y) ∈ ball z r
    rw [chartFlatten_chartUnflatten hQ]
    exact hK'B hy
  have hφ0 : ∀ n x, x ∉ S → ψ n (chartFlatten Q i γ x) = 0 := fun n x hx =>
    image_eq_zero_of_notMem_tsupport fun h =>
      hx ⟨_, hψK' n h, chartUnflatten_chartFlatten hQ i γ x⟩
  have hφS : ∀ n, tsupport (fun x => ψ n (chartFlatten Q i γ x)) ⊆ S := fun n =>
    closure_minimal (fun x hx => by
      by_contra h
      exact hx (hφ0 n x h)) hSc.isClosed
  have hφc : ∀ n, HasCompactSupport (fun x => ψ n (chartFlatten Q i γ x)) := fun n =>
    hSc.of_isClosed_subset (isClosed_tsupport _) (hφS n)
  have hφs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (fun x => ψ n (chartFlatten Q i γ x)) := fun n =>
    contDiff_iff_contDiffAt.2 fun x => by
      by_cases hx : x ∈ chartDomain Q i W
      · exact (hψs n).contDiffAt.comp x
          (contDiffAt_chartFlatten_of_contDiffAt Q (hγ.contDiffAt (hW.mem_nhds hx)))
      · have hxS : x ∉ S := fun h => hx (hPW (hSP h))
        refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [hSc.isClosed.isOpen_compl.mem_nhds hxS] with y hy
        exact hφ0 n y hy
  refine ⟨fun n x => ψ n (chartFlatten Q i γ x), hφs, hφc, fun n x hx => ?_, fun k j => ?_⟩
  · -- vanishing on the boundary
    by_cases hxS : x ∈ S
    · exact hψ0 n _ (apply_eq_zero_of_mem_frontier_of_chart hU hPo (hΦc.mono hPW) hUP hx
        (hSP hxS))
    · exact hφ0 n x hxS
  -- the convergence of the second derivatives
  have hb : ∀ n, eLpNorm (fun x => smoothHess (fun x => ψ n (chartFlatten Q i γ x)) k x j -
      (ζ x • D2u k x + Du x k • gradient ζ x +
        (coordinateDerivative k ζ x • Du x + u x • gradient (coordinateDerivative k ζ) x)) j)
      2 (volume.restrict U) ≤
      ENNReal.ofReal (1 + d ^ 2 * (1 + M) + d ^ 4 * (1 + M) ^ 2 + d ^ 4 * L) *
        w2pNorm (ball z r ∩ {y | 0 < y i}) 2
          (fun x => ψ n x - ζ (chartUnflatten Q i γ x) * u (chartUnflatten Q i γ x))
          (fun x => gradient (ψ n) x - (chartUnflattenJacobian Q i γ x)ᵀ *ᵥ
            (ζ (chartUnflatten Q i γ x) • Du (chartUnflatten Q i γ x) +
              u (chartUnflatten Q i γ x) • gradient ζ (chartUnflatten Q i γ x)))
          (fun k x => smoothHess (ψ n) k x - D2w k x) := by
    intro n
    have hψc : HasCompactSupport (ψ n) := hK'c.of_isClosed_subset (isClosed_tsupport _) (hψK' n)
    have hd := (isW2p_of_contDiff (ball z r ∩ {y | 0 < y i}) (hψs n) hψc).sub hw
    obtain ⟨D2f, hf, hfn⟩ := IsW2p.comp_chartFlatten hQ hW hγ1 hM hL hBo hBW hd
    rw [hpre2] at hf hfn
    have hg := (isW2p_of_contDiff (U ∩ chartFlatten Q i γ ⁻¹' ball z r) (hφs n) (hφc n)).sub hv
    have hae := IsW2p.ae_eq_hessian hUPo hf hg
      (Eventually.of_forall fun x => by simp only [chartUnflatten_chartFlatten hQ]) k
    have hsupp : Function.support (fun x => smoothHess (fun x => ψ n (chartFlatten Q i γ x)) k x j -
        (ζ x • D2u k x + Du x k • gradient ζ x +
          (coordinateDerivative k ζ x • Du x + u x • gradient (coordinateDerivative k ζ) x)) j) ⊆
        chartFlatten Q i γ ⁻¹' ball z r := by
      intro x hx
      by_contra hxP
      apply hx
      have hxS : x ∉ S := fun h => hxP (hSP h)
      have hxζ : x ∉ tsupport ζ := fun h => hxP (hζP h)
      have h1 : smoothHess (fun x => ψ n (chartFlatten Q i γ x)) k x j = 0 :=
        image_eq_zero_of_notMem_tsupport (f := coordinateDerivative j
          (coordinateDerivative k fun x => ψ n (chartFlatten Q i γ x))) fun h =>
          hxS (hφS n ((tsupport_coordDeriv_subset_kc k _) ((tsupport_coordDeriv_subset_kc j _) h)))
      have h2 : ζ x = 0 := image_eq_zero_of_notMem_tsupport hxζ
      have h3 : gradient ζ x = 0 := funext fun j' =>
        image_eq_zero_of_notMem_tsupport (f := coordinateDerivative j' ζ) fun h =>
          hxζ (tsupport_coordDeriv_subset_kc j' ζ h)
      have h4 : coordinateDerivative k ζ x = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hxζ (tsupport_coordDeriv_subset_kc k ζ h)
      have h5 : gradient (coordinateDerivative k ζ) x = 0 := funext fun j' =>
        image_eq_zero_of_notMem_tsupport (f := coordinateDerivative j' (coordinateDerivative k ζ))
          fun h => hxζ ((tsupport_coordDeriv_subset_kc k ζ)
          (tsupport_coordDeriv_subset_kc j' _ h))
      simp only [h1, h2, h3, h4, h5, zero_smul, smul_zero, add_zero, Pi.zero_apply, sub_zero]
    have hmeas : AEStronglyMeasurable (fun x =>
        smoothHess (fun x => ψ n (chartFlatten Q i γ x)) k x j -
        (ζ x • D2u k x + Du x k • gradient ζ x +
          (coordinateDerivative k ζ x • Du x + u x • gradient (coordinateDerivative k ζ) x)) j)
        (volume.restrict U) :=
      (continuous_smoothHess ((hφs n).of_le (WithTop.coe_le_coe.2 le_top))
        k j).aestronglyMeasurable.sub
        ((((hu.smooth_mul hζ hζc).2 k).2.1.eval j).aestronglyMeasurable)
    rw [← eLpNorm_restrict_eq_of_support_subset hmeas hsupp,
      Measure.restrict_restrict hPo.measurableSet, inter_comm (chartFlatten Q i γ ⁻¹' ball z r) U]
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_))
      ((eLpNorm_le_w2pNorm_kc _ 2 _ _ D2f k j).trans hfn)
    filter_upwards [hae] with x hx
    simp only [hx, Pi.sub_apply]
  have hlim := ENNReal.Tendsto.const_mul hconv
    (Or.inr (ENNReal.ofReal_ne_top (r := 1 + d ^ 2 * (1 + (M : ℝ)) + d ^ 4 * (1 + (M : ℝ)) ^ 2 +
      d ^ 4 * (L : ℝ))))
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hb

/-! ## The interior piece -/

private theorem scaledUnitKernel_eq_zero_kc {a : ℝ} (ha : 0 < a) {y : Vec d} (hy : a < ‖y‖) :
    PDE.scaledConvexApproxKernel (PDE.unitConvexApproxKernel (d := d)) a y = 0 := by
  have hρ := PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)
  have hn : a⁻¹ • y ∉ tsupport (PDE.unitConvexApproxKernel (d := d)) := fun h => by
    have h1 := hρ.support_subset_closedBall h
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg ha.le,
      inv_mul_le_iff₀ ha, mul_one] at h1
    linarith
  simp [PDE.scaledConvexApproxKernel, image_eq_zero_of_notMem_tsupport hn]

/-- **The interior piece**: a function of `H²(U)` vanishing outside a compact subset of `U` is
approximated by its mollifications, which are smooth with compact support in `U`; their second
derivatives converge in `L²(U)`. -/
theorem exists_kadlecApprox_interior {U K : Set (Vec d)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {v : Vec d → ℝ} {Dv : Vec d → Vec d} {D2v : Fin d → Vec d → Vec d}
    (hv : IsW2p U 2 v Dv D2v) (hv0 : ∀ x, x ∉ K → v x = 0) :
    ∃ φ : ℕ → Vec d → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧ (∀ n, HasCompactSupport (φ n)) ∧
      (∀ n, tsupport (φ n) ⊆ U) ∧
      ∀ k j, Tendsto (fun n => eLpNorm (fun x => smoothHess (φ n) k x j - D2v k x j) 2
        (volume.restrict U)) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨hT, -⟩ := IsW2p.univ_of_forall_notMem_eq_zero hU hK hKU hv hv0
  set G := U.indicator Dv with hG
  set H : Fin d → Vec d → Vec d := fun k => U.indicator (D2v k) with hH
  have hWm : MemLp v 2 volume := by simpa using hT.1.1
  have hGm : ∀ k, MemLp (fun x => G x k) 2 volume := fun k => by
    simpa using hT.1.2.1.eval k
  have hHm : ∀ k j, MemLp (fun x => H k x j) 2 volume := fun k j => by
    simpa using (hT.2 k).2.1.eval j
  set a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) * δ with ha_def
  have ha : ∀ n, 0 < a n := fun n => by positivity
  have haδ : ∀ n, a n ≤ δ := fun n => by
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    exact mul_le_of_le_one_left hδ.le h1
  have hρ := PDE.isConvexApproxKernel_unitConvexApproxKernel (d := d)
  set Kn : ℕ → Vec d → ℝ := fun n =>
    PDE.scaledConvexApproxKernel (PDE.unitConvexApproxKernel (d := d)) (a n) with hKn
  have hKc : ∀ n, HasCompactSupport (Kn n) := fun n =>
    PDE.hasCompactSupport_scaledConvexApproxKernel hρ.compactSupport (ha n)
  have hKs : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (Kn n) := fun n =>
    PDE.contDiff_scaledConvexApproxKernel hρ _
  set ψ : ℕ → Vec d → ℝ := fun n => Kn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] v with hψ
  have hd1 : ∀ n k, coordinateDerivative k (ψ n) =
      Kn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun x => G x k := fun n k =>
    coordinateDerivative_convolution_of_hasWeakPartialDerivative (hKc n) (hKs n)
      (hWm.locallyIntegrable one_le_two) (hT.1.2.2 k)
  have hd2 : ∀ n k j, coordinateDerivative j (coordinateDerivative k (ψ n)) =
      Kn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fun x => H k x j := fun n k j => by
    rw [hd1 n k]
    exact coordinateDerivative_convolution_of_hasWeakPartialDerivative (hKc n) (hKs n)
      ((hGm k).locallyIntegrable one_le_two) ((hT.2 k).2.2 j)
  have hsupp : ∀ n, tsupport (ψ n) ⊆ Metric.cthickening δ K := fun n => by
    refine closure_minimal ?_ Metric.isClosed_cthickening
    refine (support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)).trans ?_
    rintro x ⟨y, hy, w, hw, rfl⟩
    have hya : ‖y‖ ≤ a n := by
      by_contra h
      exact hy (scaledUnitKernel_eq_zero_kc (ha n) (not_le.1 h))
    have hwK : w ∈ K := by
      by_contra h
      exact hw (hv0 w h)
    exact Metric.mem_cthickening_of_dist_le (y + w) w δ K hwK
      (by rw [dist_eq_norm, add_sub_cancel_right]; exact hya.trans (haδ n))
  refine ⟨ψ, fun n => (hKc n).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hKs n)
    (hWm.locallyIntegrable one_le_two), fun n => hK.cthickening.of_isClosed_subset
    (isClosed_tsupport _) (hsupp n), fun n => (hsupp n).trans hδU, fun k j => ?_⟩
  have hρ' : Homogenization.IsConvexApproxKernel (PDE.unitConvexApproxKernel (d := d)) :=
    ⟨hρ.smooth, hρ.compactSupport, hρ.support_subset_closedBall, hρ.nonneg, hρ.setIntegral_one⟩
  have hrw : Tendsto (fun n => eLpNorm (fun x => (Kn n ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      fun y => H k y j) x - H k x j) 2 volume) atTop (𝓝 0) :=
    Homogenization.tendsto_eLpNorm_sub_zero_convolution_scaledConvexApproxKernel
    hρ' one_le_two (by norm_num) (hHm k j) hδ tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun n => by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrw (fun _ => zero_le)
    fun n => ?_
  refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  simp only [smoothHess, hd2 n k j, hH, indicator_of_mem hx]

end QSH
