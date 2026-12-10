import QuantitativeStochasticHomogenization.AppB.C11Lipschitz
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.Convex.Deriv

/-!
# Approximation of a bounded convex domain by smooth convex domains

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix B, Proposition B.18 on convex domains. The book cites Grisvard, *Elliptic Problems in
Nonsmooth Domains*, 3.1.2.1 (via Theorem 3.2.1.2): a bounded convex domain `U` is the increasing
union of smooth convex domains `U_m ⊆ U`, on which the `H²` estimate holds with a constant that
does not depend on `m` (Kadlec's inequality). This file constructs the domains `U_m`.

Filled gap (proof of the cited Grisvard 3.1.2.1 / Stein VI.5 construction, RULING-B18-B14 §2).

Fix `c ∈ U` and `r > 0` with `B_r(c) ⊆ U`, and let `g(x) = gauge(U - c)(x - c)` be the gauge of `U`
centered at `c`: `g` is convex, `r⁻¹`-Lipschitz, and `U = {g < 1}`. Mollify `g` with a normed bump
of radius `ε_m = r η_m`, `η_m = 3^{-m}/4`: the result `g_m` is smooth, convex, and
`|g_m - g| ≤ η_m`. Then
`U_m = {G_m < 1}`, `G_m(x) = g_m(x) + 2 η_m + |x - c|² / (m + 1)`.
Since `g + η_m ≤ G_m` and `G_{m+1} ≤ G_m`, the sets `U_m` increase, `closure U_m ⊆ U`, and every
point of `U` lies in some `U_m`.

Each `U_m` is the sublevel set of a smooth convex function, and such a set is a smooth convex
domain (`isSmoothConvexDomain_of_sublevel`). Near a boundary point, in the coordinates of the chart
of `AppB/ConvexLipschitz.lean`, the domain lies above the graph of the lower end of its vertical
slices, `γ(w) = inf {t : G(Qᵀ(w, t)) < 1}`. This function is convex (the domain is convex), and
`G(Qᵀ(w, γ(w))) = 1`; the vertical derivative of `G` is negative there (convexity of `G` along the
vertical line and `G < 1` at the height of the center), so the implicit function theorem
(Mathlib's `ContDiffAt.implicitFunction`) gives a smooth solution of `G(Qᵀ(w, ψ(w))) = 1` near each
`w`, which equals `γ` near `w` by convexity along vertical lines. On a smaller ball every
derivative of `γ` is Lipschitz.

* `IsSmoothConvexDomain`: a convex domain with `C^∞` convex charts whose derivatives of every
  order are Lipschitz; `IsSmoothConvexDomain.isCkAlphaDomain` and
  `IsSmoothConvexDomain.isConvexOrC11Domain`.
* `exists_contDiff_convexOn_approx`: the mollification of a convex Lipschitz function.
* `isSmoothConvexDomain_of_sublevel`: `{G < 1}` for `G` smooth and convex.
* `exists_smoothConvexDomain_approx`: the domains `U_m`.
-/

open Set Filter MeasureTheory
open scoped Matrix NNReal Topology ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Smooth convex domains -/

/-- **A smooth convex domain**: an open connected convex set with, at every boundary point, a
one-sided orthogonal chart (as in Definition B.1) whose graph function `γ` is `C^∞` and convex on
a convex open set `W` of horizontal coordinates, with every derivative Lipschitz on `W`. -/
def IsSmoothConvexDomain (U : Set (Vec d)) : Prop :=
  IsOpen U ∧ IsConnected U ∧ Convex ℝ U ∧
    ∀ x ∈ frontier U, ∃ N : Set (Vec d), IsOpen N ∧ x ∈ N ∧
      ∃ Q ∈ Matrix.orthogonalGroup (Fin d) ℝ, ∃ (i : Fin d)
        (γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ) (W : Set ({j : Fin d // j ≠ i} → ℝ)),
        IsOpen W ∧ Convex ℝ W ∧ MapsTo (fun y => coordsExcept i (Q *ᵥ y)) N W ∧
        ContDiffOn ℝ ∞ γ W ∧ (∀ k : ℕ, ∃ C : ℝ≥0, HolderOnWith C 1 (iteratedFDeriv ℝ k γ) W) ∧
        ConvexOn ℝ W γ ∧
        U ∩ N = {y ∈ N | γ (coordsExcept i (Q *ᵥ y)) < (Q *ᵥ y) i}

/-- A smooth convex domain is a `C^{k,1}` domain for every `k`. -/
theorem IsSmoothConvexDomain.isCkAlphaDomain {U : Set (Vec d)} (h : IsSmoothConvexDomain U)
    (k : ℕ) : IsCkAlphaDomain k 1 U := by
  obtain ⟨ho, hc, -, hch⟩ := h
  refine ⟨ho, hc, fun x hx => ?_⟩
  obtain ⟨N, hNo, hxN, Q, hQ, i, γ, W, hWo, -, hmaps, hγ, hH, -, hUN⟩ := hch x hx
  exact ⟨N, hNo, hxN, Q, hQ, i, γ, W, hWo, hmaps, ⟨contDiffOn_infty.1 hγ k, hH k⟩, hUN⟩

/-- A smooth convex domain is a `C^{1,1}` domain. -/
theorem IsSmoothConvexDomain.isConvexOrC11Domain {U : Set (Vec d)} (h : IsSmoothConvexDomain U) :
    IsConvexOrC11Domain U :=
  Or.inr (h.isCkAlphaDomain 1)

/-! ## Auxiliary facts -/

private theorem natCast_le_infty (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.2 le_top

/-- A continuous linear map `ℝ → ℝ` with `L 1 ≠ 0` is invertible. -/
private theorem isInvertible_of_apply_one_ne_zero {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) :
    L.IsInvertible :=
  ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (L 1) h),
    ContinuousLinearMap.ext_ring (by simp [ContinuousLinearEquiv.unitsEquivAut_apply])⟩

/-- On a ball whose closure lies in a ball where `γ` is `C^∞`, every derivative of `γ` is
Lipschitz. -/
theorem exists_holderOnWith_iteratedFDeriv_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {γ : E → ℝ} {w₀ : E} {ρ ρ' : ℝ}
    (hγ : ContDiffOn ℝ ∞ γ (Metric.ball w₀ ρ)) (hρ : ρ' < ρ) (k : ℕ) :
    ∃ C : ℝ≥0, HolderOnWith C 1 (iteratedFDeriv ℝ k γ) (Metric.ball w₀ ρ') := by
  have hKs : Metric.closedBall w₀ ρ' ⊆ Metric.ball w₀ ρ := Metric.closedBall_subset_ball hρ
  have hat : ∀ y ∈ Metric.ball w₀ ρ, ContDiffAt ℝ ∞ γ y := fun y hy =>
    hγ.contDiffAt (Metric.isOpen_ball.mem_nhds hy)
  have hcont : ContinuousOn (iteratedFDeriv ℝ (k + 1) γ) (Metric.closedBall w₀ ρ') :=
    fun y hy => ((hat y (hKs hy)).iteratedFDeriv_right (m := 0) (i := k + 1)
      (by rw [zero_add]; exact natCast_le_infty _)).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_closedBall w₀ ρ').exists_bound_of_continuousOn hcont
  refine ⟨M.toNNReal, holderOnWith_one.2
    ((convex_ball w₀ ρ').lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      (fun y hy => ?_) (fun y hy => ?_))⟩
  · exact ((hat y (hKs (Metric.ball_subset_closedBall hy))).iteratedFDeriv_right (m := 1) (i := k)
      (by exact_mod_cast natCast_le_infty (1 + k))).differentiableAt one_ne_zero
  · have e : ‖fderiv ℝ (iteratedFDeriv ℝ k γ) y‖ = ‖iteratedFDeriv ℝ (k + 1) γ y‖ :=
      norm_fderiv_iteratedFDeriv
    rw [← NNReal.coe_le_coe, coe_nnnorm, e]
    exact (hM y (Metric.ball_subset_closedBall hy)).trans (Real.le_coe_toNNReal M)

/-! ## Mollification of a convex Lipschitz function -/

/-- **Mollification of a convex Lipschitz function.** The convolution of a `K`-Lipschitz convex
`g` with a normed bump function of radius `ε` is smooth, convex, and within `K ε` of `g`. -/
theorem exists_contDiff_convexOn_approx {g : Vec d → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hgc : ConvexOn ℝ univ g) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Vec d → ℝ, ContDiff ℝ ∞ h ∧ ConvexOn ℝ univ h ∧ ∀ x, |h x - g x| ≤ K * ε := by
  let φ : ContDiffBump (0 : Vec d) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  set ψ : Vec d → ℝ := φ.normed volume with hψ
  have hψc : Continuous ψ := (φ.contDiff_normed (n := 0)).continuous
  have hint : ∀ z : Vec d, Integrable (fun t => ψ t * g (z - t)) := fun z =>
    (hψc.mul (hg.continuous.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (φ.hasCompactSupport_normed.mul_right (f' := fun t => g (z - t)))
  refine ⟨convolution ψ g (ContinuousLinearMap.lsmul ℝ ℝ) volume, ?_, ?_, fun x => ?_⟩
  · exact φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hg.continuous.locallyIntegrable
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have key : ∀ t, ψ t * g (a • x + b • y - t) ≤
        a * (ψ t * g (x - t)) + b * (ψ t * g (y - t)) := fun t => by
      have e : a • (x - t) + b • (y - t) = a • x + b • y - t := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
      have hc := hgc.2 (mem_univ (x - t)) (mem_univ (y - t)) ha hb hab
      rw [e, smul_eq_mul, smul_eq_mul] at hc
      have := mul_le_mul_of_nonneg_left hc (φ.nonneg_normed (μ := volume) t)
      calc ψ t * g (a • x + b • y - t) ≤ ψ t * (a * g (x - t) + b * g (y - t)) := this
        _ = a * (ψ t * g (x - t)) + b * (ψ t * g (y - t)) := by ring
    refine le_trans (integral_mono (hint _)
      (((hint x).const_mul a).add ((hint y).const_mul b)) key) (le_of_eq ?_)
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_add ((hint x).const_mul a) ((hint y).const_mul b)
  · have hd := φ.dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := K * ε)
      hg.continuous.aestronglyMeasurable fun y hy => by
        have hy' : dist y x < ε := hy
        exact (hg.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left hy'.le K.coe_nonneg)
    rwa [Real.dist_eq] at hd

/-! ## Charts of sublevel sets of smooth convex functions -/

namespace ConvexChart

/-- The map `(w, t) ↦ Qᵀ (w, t)` is smooth. -/
theorem contDiff_mulVec_embed (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    ContDiff ℝ ∞ (fun p : ({j : Fin d // j ≠ i} → ℝ) × ℝ => Qᵀ *ᵥ embed i p.1 p.2) := by
  have he : ContDiff ℝ ∞ (fun p : ({j : Fin d // j ≠ i} → ℝ) × ℝ => embed i p.1 p.2) := by
    refine contDiff_pi.2 fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [embed_apply_self]
      exact contDiff_snd
    · simp only [embed_apply_of_ne _ _ _ hj]
      exact (contDiff_apply ℝ ℝ (⟨j, hj⟩ : {k : Fin d // k ≠ i})).comp contDiff_fst
  have hQ : ContDiff ℝ ∞ (fun v : Vec d => Qᵀ *ᵥ v) := by
    have := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin Qᵀ)).contDiff (n := ∞)
    rw [LinearMap.coe_toContinuousLinearMap', Matrix.coe_mulVecLin] at this
    exact this
  exact hQ.comp he

/-- A boundary point of a bounded open convex set gives chart data around the axis through an
interior point `x₀` (the construction of `isLipschitzDomain_of_convex`). -/
theorem exists_chartData_of_mem_frontier {U : Set (Vec d)} (hU : IsOpen U) (hc : Convex ℝ U)
    (hb : Bornology.IsBounded U) {x₀ x : Vec d} (hx₀ : x₀ ∈ U) (hx : x ∈ frontier U) :
    ∃ (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) (δ C : ℝ),
      ChartData U Q i x₀ δ (coordsExcept i (Q *ᵥ x)) ((Q *ᵥ x₀) i) C ∧
        (Q *ᵥ x) i < (Q *ᵥ x₀) i := by
  have hxU : x ∉ U := by
    have := hx.2
    rwa [hU.interior_eq] at this
  have hxne : x₀ ≠ x := fun h => hxU (h ▸ hx₀)
  obtain ⟨i⟩ : Nonempty (Fin d) := by
    by_contra hd
    rw [not_nonempty_iff] at hd
    exact hxne (Subsingleton.elim _ _)
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have hball : ∀ v : Vec d, dot v v < ε ^ 2 → x₀ + v ∈ U := by
    intro v hv
    apply hεU
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, pi_norm_lt_iff hε]
    intro j
    rw [Real.norm_eq_abs]
    refine abs_lt_of_sq_lt_sq ?_ hε.le
    have : v j * v j ≤ dot v v :=
      Finset.single_le_sum (f := fun j => v j * v j) (fun _ _ => mul_self_nonneg _)
        (Finset.mem_univ j)
    nlinarith
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  have hbound : ∀ y ∈ U, ∀ j, |y j| ≤ C := fun y hy j => by
    have := (norm_le_pi_norm y j).trans (hC y hy)
    rwa [Real.norm_eq_abs] at this
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hbound x₀ hx₀ i)
  have hq : 0 < dot (x₀ - x) (x₀ - x) := by
    have h0 : 0 ≤ dot (x₀ - x) (x₀ - x) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    refine lt_of_le_of_ne h0 fun h1 => hxne ?_
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg ((x₀ - x) j))).1 h1.symm
    ext j
    have h2 := mul_self_eq_zero.1 (this j (Finset.mem_univ j))
    simpa [sub_eq_zero] using h2
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = √(dot (x₀ - x) (x₀ - x)) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; exact Real.sqrt_pos.2 hq
  have hρ2 : ρ ^ 2 = dot (x₀ - x) (x₀ - x) := by rw [hρ]; exact Real.sq_sqrt hq.le
  obtain ⟨u, hu⟩ : ∃ u : Vec d, u = ρ⁻¹ • (x - x₀) := ⟨_, rfl⟩
  have hu1 : dot u u = 1 := by
    have : dot u u = ρ⁻¹ ^ 2 * dot (x₀ - x) (x₀ - x) := by
      rw [hu]
      simp only [dot, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum, sq]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, ← hρ2]
    field_simp
  have hQ := householder_mem_orthogonalGroup (u + unitVector i)
  set Q := BallChart.householder (u + unitVector i) with hQdef
  have hQx : Q *ᵥ (x - x₀) = (-ρ) • unitVector i := by
    have h1 : x - x₀ = ρ • u := by
      rw [hu, smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul]
    rw [h1, Matrix.mulVec_smul, BallChart.householder_mulVec_unit i hu1, smul_neg, neg_smul]
  have hQxj : ∀ j, (Q *ᵥ x) j - (Q *ᵥ x₀) j = -ρ * unitVector i j := fun j => by
    have := congrFun hQx j
    rwa [Matrix.mulVec_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
  have hemb : embed i (coordsExcept i (Q *ᵥ x)) ((Q *ᵥ x₀) i) = Q *ᵥ x₀ := by
    ext j
    by_cases hj : j = i
    · subst hj
      exact embed_apply_self _ _ _
    · rw [embed_apply_of_ne _ _ _ hj]
      have := hQxj j
      simp only [unitVector, Pi.single_apply, hj, ite_false, mul_zero] at this
      change (Q *ᵥ x) j = (Q *ᵥ x₀) j
      linarith
  have hQt : Qᵀ *ᵥ (Q *ᵥ x₀) = x₀ := by
    rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ,
      Matrix.one_mulVec]
  refine ⟨Q, i, ε, C, ⟨hc, hU, hQ, hε, hball, hbound, hC0, by rw [hemb, hQt]⟩, ?_⟩
  have := hQxj i
  simp only [unitVector, Pi.single_eq_same, mul_one] at this
  linarith

namespace ChartData

variable {U : Set (Vec d)} {Q : Matrix (Fin d) (Fin d) ℝ} {i : Fin d} {x₀ : Vec d} {δ : ℝ}
  {w₀ : {j : Fin d // j ≠ i} → ℝ} {t₂ C : ℝ}

/-- The lower end of the vertical slices is a convex function of the horizontal coordinates. -/
theorem convexOn_sInf_slice (h : ChartData U Q i x₀ δ w₀ t₂ C) :
    ConvexOn ℝ (Metric.ball w₀ (radius d δ)) fun w => sInf (slice U Q i w) := by
  refine ⟨convex_ball _ _, fun w hw w' hw' a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨t, ht, htl⟩ := exists_lt_of_csInf_lt ⟨t₂, h.t₂_mem_slice hw⟩
    (lt_add_of_pos_right (sInf (slice U Q i w)) (half_pos hε))
  obtain ⟨t', ht', htl'⟩ := exists_lt_of_csInf_lt ⟨t₂, h.t₂_mem_slice hw'⟩
    (lt_add_of_pos_right (sInf (slice U Q i w')) (half_pos hε))
  have hmem : a * t + b * t' ∈ slice U Q i (a • w + b • w') := by
    rw [mem_slice_iff, mulVec_embed_comb]
    exact h.convex ht ht' ha hb hab
  have h1 := mul_le_mul_of_nonneg_left htl.le ha
  have h2 := mul_le_mul_of_nonneg_left htl'.le hb
  calc sInf (slice U Q i (a • w + b • w')) ≤ a * t + b * t' := csInf_le (h.bddBelow_slice _) hmem
    _ ≤ a * (sInf (slice U Q i w) + ε / 2) + b * (sInf (slice U Q i w') + ε / 2) := by linarith
    _ = a * sInf (slice U Q i w) + b * sInf (slice U Q i w') + ε / 2 := by
        rw [← sub_eq_zero]; linear_combination (ε / 2) * hab
    _ < _ := by linarith

/-- Over a ball of radius `ρ' ≤ radius d δ`, below the height `t₂`, `U` is the region above the
graph of the lower end of the vertical slices. -/
theorem inter_eq_graph (h : ChartData U Q i x₀ δ w₀ t₂ C) {ρ' : ℝ} (hρ' : ρ' ≤ radius d δ) :
    U ∩ {y | coordsExcept i (Q *ᵥ y) ∈ Metric.ball w₀ ρ' ∧ (Q *ᵥ y) i < t₂} =
      {y ∈ {y | coordsExcept i (Q *ᵥ y) ∈ Metric.ball w₀ ρ' ∧ (Q *ᵥ y) i < t₂} |
        sInf (slice U Q i (coordsExcept i (Q *ᵥ y))) < (Q *ᵥ y) i} := by
  ext y
  constructor
  · rintro ⟨hyU, hyN⟩
    refine ⟨hyN, ?_⟩
    have hyU' : (embed i (coordsExcept i (Q *ᵥ y)) ((Q *ᵥ y) i)) = Q *ᵥ y :=
      embed_coordsExcept i _
    have : (Q *ᵥ y) i ∈ slice U Q i (coordsExcept i (Q *ᵥ y)) := by
      rw [mem_slice_iff, hyU', Matrix.mulVec_mulVec, h.transpose_mul_self, Matrix.one_mulVec]
      exact hyU
    exact (h.mem_slice_iff_lt (lt_of_lt_of_le hyN.1 hρ') hyN.2).1 this
  · rintro ⟨hyN, hlt⟩
    refine ⟨?_, hyN⟩
    have := (h.mem_slice_iff_lt (lt_of_lt_of_le hyN.1 hρ') hyN.2).2 hlt
    rw [mem_slice_iff, embed_coordsExcept, Matrix.mulVec_mulVec, h.transpose_mul_self,
      Matrix.one_mulVec] at this
    exact this

/-- The lower end of a vertical slice lies below `t₂`. -/
theorem sInf_slice_lt (h : ChartData U Q i x₀ δ w₀ t₂ C) {w : {j : Fin d // j ≠ i} → ℝ}
    (hw : dist w w₀ < radius d δ) : sInf (slice U Q i w) < t₂ := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ((h.isOpen_slice w).mem_nhds (h.t₂_mem_slice hw))
  have hmem : t₂ - ε / 2 ∈ slice U Q i w := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  linarith [csInf_le (h.bddBelow_slice w) hmem]

section Sublevel

variable {G : Vec d → ℝ}

/-- A convex function is convex along every vertical line of the chart. -/
theorem convexOn_vertical (hGc : ConvexOn ℝ univ G) (Q : Matrix (Fin d) (Fin d) ℝ) (i : Fin d)
    (w : {j : Fin d // j ≠ i} → ℝ) :
    ConvexOn ℝ univ fun t => G (Qᵀ *ᵥ embed i w t) := by
  refine ⟨convex_univ, fun t _ t' _ a b ha hb hab => ?_⟩
  have hw : a • w + b • w = w := by rw [← add_smul, hab, one_smul]
  have e := mulVec_embed_comb Q i a b w w t t'
  rw [hw] at e
  simp only [smul_eq_mul]
  rw [e]
  exact hGc.2 (mem_univ _) (mem_univ _) ha hb hab

/-- If `U = {G < 1}` with `G` continuous, `G = 1` at the lower end of a vertical slice. -/
theorem apply_sInf_slice_eq_one (h : ChartData U Q i x₀ δ w₀ t₂ C)
    (hUG : ∀ y, y ∈ U ↔ G y < 1) (hG : Continuous G) {w : {j : Fin d // j ≠ i} → ℝ}
    (hw : dist w w₀ < radius d δ) : G (Qᵀ *ᵥ embed i w (sInf (slice U Q i w))) = 1 := by
  have hlt := h.sInf_slice_lt hw
  refine le_antisymm ?_ (not_lt.1 fun h1 => ?_)
  · have hcont : Continuous fun t : ℝ => G (Qᵀ *ᵥ embed i w t) :=
      hG.comp ((contDiff_mulVec_embed Q i).continuous.comp
        (Continuous.prodMk continuous_const continuous_id))
    have hsub : Ioo (sInf (slice U Q i w)) t₂ ⊆ {t | G (Qᵀ *ᵥ embed i w t) ≤ 1} := fun t ht =>
      ((hUG _).1 ((h.mem_slice_iff_lt hw ht.2).2 ht.1)).le
    have hcl := closure_minimal hsub (isClosed_le hcont continuous_const)
    rw [closure_Ioo hlt.ne] at hcl
    exact hcl ⟨le_rfl, hlt.le⟩
  · have hmem : sInf (slice U Q i w) ∈ slice U Q i w := (hUG _).2 h1
    exact lt_irrefl _ ((h.mem_slice_iff_lt hw hlt).1 hmem)

/-- Below `t₂`, the only zero of `G - 1` on a vertical line is the lower end of the slice. -/
theorem eq_sInf_slice (h : ChartData U Q i x₀ δ w₀ t₂ C) (hUG : ∀ y, y ∈ U ↔ G y < 1)
    (hG : Continuous G) (hGc : ConvexOn ℝ univ G) {w : {j : Fin d // j ≠ i} → ℝ}
    (hw : dist w w₀ < radius d δ) {s : ℝ} (hs : s < t₂) (hGs : G (Qᵀ *ᵥ embed i w s) = 1) :
    s = sInf (slice U Q i w) := by
  set γ := sInf (slice U Q i w) with hγdef
  have hns : s ∉ slice U Q i w := fun hm => by
    have := (hUG _).1 hm
    linarith
  have hle : s ≤ γ := not_lt.1 fun hlt => hns ((h.mem_slice_iff_lt hw hs).2 hlt)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have hγ1 : G (Qᵀ *ᵥ embed i w γ) = 1 := h.apply_sInf_slice_eq_one hUG hG hw
  have hγt : γ < t₂ := h.sInf_slice_lt hw
  have ht2 : G (Qᵀ *ᵥ embed i w t₂) < 1 := (hUG _).1 (h.t₂_mem_slice hw)
  have hd : 0 < t₂ - s := by linarith
  set a := (t₂ - γ) / (t₂ - s) with ha
  set b := (γ - s) / (t₂ - s) with hb
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hd.le
  have hb0 : 0 < b := div_pos (by linarith) hd
  have hab : a + b = 1 := by rw [ha, hb, ← add_div]; field_simp; ring
  have e : a • s + b • t₂ = γ := by
    rw [smul_eq_mul, smul_eq_mul, ha, hb]; field_simp; ring
  have hc := (convexOn_vertical hGc Q i w).2 (mem_univ s) (mem_univ t₂) ha0 hb0.le hab
  dsimp only at hc
  rw [e, hγ1, hGs, smul_eq_mul, smul_eq_mul] at hc
  have : b * G (Qᵀ *ᵥ embed i w t₂) < b * 1 := mul_lt_mul_of_pos_left ht2 hb0
  linarith

/-- **The graph function of a sublevel set of a smooth convex function is smooth.** -/
theorem contDiffAt_sInf_slice (h : ChartData U Q i x₀ δ w₀ t₂ C) (hUG : ∀ y, y ∈ U ↔ G y < 1)
    (hG : ContDiff ℝ ∞ G) (hGc : ConvexOn ℝ univ G) {w : {j : Fin d // j ≠ i} → ℝ}
    (hw : dist w w₀ < radius d δ) :
    ContDiffAt ℝ ∞ (fun w => sInf (slice U Q i w)) w := by
  set γ : ({j : Fin d // j ≠ i} → ℝ) → ℝ := fun w => sInf (slice U Q i w) with hγdef
  set f : ({j : Fin d // j ≠ i} → ℝ) × ℝ → ℝ := fun p => G (Qᵀ *ᵥ embed i p.1 p.2) with hfdef
  have hf : ContDiff ℝ ∞ f := hG.comp (contDiff_mulVec_embed Q i)
  set u : ({j : Fin d // j ≠ i} → ℝ) × ℝ := (w, γ w) with hudef
  have hfu : f u = 1 := h.apply_sInf_slice_eq_one hUG hG.continuous hw
  have hγt : γ w < t₂ := h.sInf_slice_lt hw
  have hderiv : HasDerivAt (fun t => f (w, t))
      (fderiv ℝ f u ((0 : {j : Fin d // j ≠ i} → ℝ), (1 : ℝ))) (γ w) := by
    have h1 : HasDerivAt (fun t : ℝ => ((w, t) : ({j : Fin d // j ≠ i} → ℝ) × ℝ))
        ((0 : {j : Fin d // j ≠ i} → ℝ), (1 : ℝ)) (γ w) :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact ((hf.differentiable (by simp)).differentiableAt (x := u)).hasFDerivAt.comp_hasDerivAt
      (γ w) h1
  have hneg : fderiv ℝ f u ((0 : {j : Fin d // j ≠ i} → ℝ), (1 : ℝ)) < 0 := by
    have hsl := (convexOn_vertical hGc Q i w).le_slope_of_hasDerivAt (mem_univ _) (mem_univ t₂)
      hγt hderiv
    rw [slope_def_field] at hsl
    have ht2 : G (Qᵀ *ᵥ embed i w t₂) < 1 := (hUG _).1 (h.t₂_mem_slice hw)
    have hq : (G (Qᵀ *ᵥ embed i w t₂) - G (Qᵀ *ᵥ embed i w (γ w))) / (t₂ - γ w) < 0 := by
      have : G (Qᵀ *ᵥ embed i w (γ w)) = 1 := hfu
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith
  have hinv :
      (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ ({j : Fin d // j ≠ i} → ℝ) ℝ).IsInvertible :=
    isInvertible_of_apply_one_ne_zero (by simpa using hneg.ne)
  have cdf : ContDiffAt ℝ ∞ f u := hf.contDiffAt
  have pn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hψ0 : cdf.implicitFunction pn hinv w = γ w := cdf.implicitFunction_apply_self pn hinv
  have hψc : ContDiffAt ℝ ∞ (cdf.implicitFunction pn hinv) w :=
    cdf.contDiffAt_implicitFunction pn hinv
  have hψeq := cdf.eventually_apply_implicitFunction pn hinv
  have hψlt : ∀ᶠ x in 𝓝 w, cdf.implicitFunction pn hinv x < t₂ :=
    hψc.continuousAt.eventually (Iio_mem_nhds (by rw [hψ0]; exact hγt))
  have hball : ∀ᶠ x in 𝓝 w, x ∈ Metric.ball w₀ (radius d δ) := Metric.isOpen_ball.mem_nhds hw
  have heq : γ =ᶠ[𝓝 w] cdf.implicitFunction pn hinv := by
    filter_upwards [hψeq, hψlt, hball] with x h1 h2 h3
    exact (h.eq_sInf_slice hUG hG.continuous hGc h3 h2 (h1.trans hfu)).symm
  exact hψc.congr_of_eventuallyEq heq

end Sublevel

end ChartData

end ConvexChart

open ConvexChart in
/-- **The sublevel set `{G < 1}` of a smooth convex function is a smooth convex domain**, when it is
bounded and nonempty. -/
theorem isSmoothConvexDomain_of_sublevel {G : Vec d → ℝ} (hG : ContDiff ℝ ∞ G)
    (hGc : ConvexOn ℝ univ G) (hb : Bornology.IsBounded {x | G x < 1})
    (hne : {x | G x < 1}.Nonempty) : IsSmoothConvexDomain {x | G x < 1} := by
  set U := {x | G x < 1} with hUdef
  have hUo : IsOpen U := isOpen_lt hG.continuous continuous_const
  have hUc : Convex ℝ U := by simpa only [mem_univ, true_and] using hGc.convex_lt 1
  refine ⟨hUo, ⟨hne, hUc.isPreconnected⟩, hUc, fun x hx => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨Q, i, δ, C, h, hlt⟩ := exists_chartData_of_mem_frontier hUo hUc hb hx₀ hx
  have hUG : ∀ y, y ∈ U ↔ G y < 1 := fun y => Iff.rfl
  have hr := radius_pos i h.delta_pos
  have hγ : ContDiffOn ℝ ∞ (fun w => sInf (slice U Q i w))
      (Metric.ball (coordsExcept i (Q *ᵥ x)) (radius d δ)) := fun w hw =>
    (h.contDiffAt_sInf_slice hUG hG hGc hw).contDiffWithinAt
  have hQc : Continuous fun y : Vec d => Q *ᵥ y := continuous_const.matrix_mulVec continuous_id
  have hcw : Continuous fun y : Vec d => coordsExcept i (Q *ᵥ y) :=
    (continuous_coordsExcept i).comp hQc
  have hsub : Metric.ball (coordsExcept i (Q *ᵥ x)) (radius d δ / 2) ⊆
      Metric.ball (coordsExcept i (Q *ᵥ x)) (radius d δ) :=
    Metric.ball_subset_ball (half_le_self hr.le)
  refine ⟨{y | coordsExcept i (Q *ᵥ y) ∈ Metric.ball (coordsExcept i (Q *ᵥ x)) (radius d δ / 2) ∧
      (Q *ᵥ y) i < (Q *ᵥ x₀) i},
    (Metric.isOpen_ball.preimage hcw).inter (isOpen_lt ((continuous_apply i).comp hQc)
      continuous_const), ⟨Metric.mem_ball_self (half_pos hr), hlt⟩, Q, h.orth, i,
    fun w => sInf (slice U Q i w), Metric.ball (coordsExcept i (Q *ᵥ x)) (radius d δ / 2),
    Metric.isOpen_ball, convex_ball _ _, fun y hy => hy.1, hγ.mono hsub,
    fun k => exists_holderOnWith_iteratedFDeriv_ball hγ (half_lt_self hr) k,
    h.convexOn_sInf_slice.subset hsub (convex_ball _ _), h.inter_eq_graph (half_le_self hr.le)⟩

/-! ## The approximating domains -/

/-- The quadratic `x ↦ |x - c|²` is convex. -/
theorem convexOn_euclideanSq_sub (c : Vec d) : ConvexOn ℝ univ fun x => euclideanSq (x - c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [euclideanSq, dot, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  obtain rfl : b = 1 - a := by linarith
  nlinarith [mul_nonneg ha hb, sq_nonneg (x j - y j)]

/-- **Approximation of a bounded convex domain by smooth convex domains** (Grisvard 3.1.2.1).
A nonempty bounded open convex set `U` is the increasing union of smooth convex domains `U_m`
with `closure U_m ⊆ U`; every compact subset of `U` lies in some `U_m`. -/
theorem exists_smoothConvexDomain_approx {U : Set (Vec d)} (hUo : IsOpen U) (hne : U.Nonempty)
    (hc : Convex ℝ U) (hb : Bornology.IsBounded U) :
    ∃ V : ℕ → Set (Vec d), (∀ m, IsSmoothConvexDomain (V m)) ∧ (∀ m, (V m).Nonempty) ∧
      (∀ m, closure (V m) ⊆ U) ∧ Monotone V ∧ ⋃ m, V m = U ∧
      ∀ K, IsCompact K → K ⊆ U → ∃ m, K ⊆ V m := by
  obtain ⟨c, hcU⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUo c hcU
  -- the gauge of `U` centered at `c`
  set S : Set (Vec d) := (fun z => c + z) ⁻¹' U with hSdef
  have hS : Convex ℝ S := hc.translate_preimage_right c
  have hS0 : (0 : Vec d) ∈ S := by simpa [hSdef] using hcU
  have hSo : IsOpen S := hUo.preimage (continuous_const.add continuous_id)
  have hSball : Metric.ball (0 : Vec d) r ⊆ S := fun z hz => by
    apply hball
    rw [mem_ball_zero_iff] at hz
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hz
  have habs : Absorbent ℝ S := absorbent_nhds_zero (hSo.mem_nhds hS0)
  set g : Vec d → ℝ := fun x => gauge S (-c + x) with hgdef
  have hgU : ∀ x, g x < 1 ↔ x ∈ U := by
    intro x
    have hset := setOfPred_gauge_lt_one_eq_self_of_isOpen hS hS0 hSo
    have e : (-c + x ∈ S) ↔ x ∈ U := by simp [hSdef]
    rw [← e, ← hset]
    rfl
  set K : ℝ≥0 := (⟨r, hr.le⟩ : ℝ≥0)⁻¹ with hKdef
  have hK : (K : ℝ) = r⁻¹ := NNReal.coe_inv (⟨r, hr.le⟩ : ℝ≥0)
  have hgL : LipschitzWith K g := by
    have hL := hS.lipschitzWith_gauge (r := ⟨r, hr.le⟩) (by exact_mod_cast hr) hSball
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have := hL.dist_le_mul (-c + x) (-c + y)
    rwa [dist_add_left] at this
  have hgc : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    have e : -c + (a • x + b • y) = a • (-c + x) + b • (-c + y) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    show gauge S (-c + (a • x + b • y)) ≤ a • gauge S (-c + x) + b • gauge S (-c + y)
    rw [e]
    calc gauge S (a • (-c + x) + b • (-c + y))
        ≤ gauge S (a • (-c + x)) + gauge S (b • (-c + y)) := gauge_add_le hS habs _ _
      _ = a • gauge S (-c + x) + b • gauge S (-c + y) := by
          rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb]
  have hg0 : g c = 0 := by simp [hgdef, gauge_zero]
  -- the mollified gauges
  set η : ℕ → ℝ := fun m => 1 / 4 * (1 / 3) ^ m with hηdef
  have hη0 : ∀ m, 0 < η m := fun m => by positivity
  have hη1 : ∀ m, η m ≤ 1 / 4 := fun m =>
    mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hηs : ∀ m, 3 * η (m + 1) = η m := fun m => by simp only [hηdef, pow_succ]; ring
  choose h hcd hcv happ using fun m => exists_contDiff_convexOn_approx hgL hgc
    (mul_pos hr (hη0 m))
  have happ' : ∀ m x, |h m x - g x| ≤ η m := fun m x => by
    have := happ m x
    rwa [hK, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at this
  set q : ℕ → Vec d → ℝ := fun m x => 1 / ((m : ℝ) + 1) * euclideanSq (x - c) with hqdef
  have hq0 : ∀ m x, 0 ≤ q m x := fun m x => mul_nonneg (by positivity) (euclideanSq_nonneg _)
  set G : ℕ → Vec d → ℝ := fun m x => h m x + 2 * η m + q m x with hGdef
  have hGd : ∀ m, ContDiff ℝ ∞ (G m) := fun m => by
    have hsq : ContDiff ℝ ∞ fun x : Vec d => euclideanSq (x - c) := by
      simp only [euclideanSq, dot, Pi.sub_apply]
      exact ContDiff.sum fun j _ => ((contDiff_apply ℝ ℝ j).sub contDiff_const).mul
        ((contDiff_apply ℝ ℝ j).sub contDiff_const)
    exact ((hcd m).add contDiff_const).add (contDiff_const.mul hsq)
  have hGc : ∀ m, ConvexOn ℝ univ (G m) := fun m =>
    ((hcv m).add (convexOn_const _ convex_univ)).add
      ((convexOn_euclideanSq_sub c).smul (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1)))
  have hGlow : ∀ m x, g x + η m ≤ G m x := fun m x => by
    have := (abs_le.1 (happ' m x)).1
    have := hq0 m x
    simp only [hGdef]
    linarith
  have hGup : ∀ m x, G m x ≤ g x + 3 * η m + q m x := fun m x => by
    have := (abs_le.1 (happ' m x)).2
    simp only [hGdef]
    linarith
  set V : ℕ → Set (Vec d) := fun m => {x | G m x < 1} with hVdef
  have hVU : ∀ m, V m ⊆ U := fun m x hx => (hgU x).1 (by
    have := hGlow m x
    have := hη0 m
    simp only [hVdef, mem_ofPred_eq] at hx
    linarith)
  have hcV : ∀ m, c ∈ V m := fun m => by
    have h1 := hGup m c
    have h2 : q m c = 0 := by simp [hqdef, euclideanSq, dot]
    have := hη1 m
    show G m c < 1
    rw [hg0, h2] at h1
    linarith
  have hmono : Monotone V := by
    refine monotone_nat_of_le_succ fun m x hx => ?_
    have h1 := hGup (m + 1) x
    have h2 := hGlow m x
    have h3 : q (m + 1) x ≤ q m x := by
      simp only [hqdef]
      refine mul_le_mul_of_nonneg_right ?_ (euclideanSq_nonneg _)
      exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
    have h4 : G m x = h m x + 2 * η m + q m x := rfl
    have h5 := (abs_le.1 (happ' m x)).1
    have := hηs m
    simp only [hVdef, mem_ofPred_eq] at hx ⊢
    linarith
  have hunion : ⋃ m, V m = U := by
    refine Subset.antisymm (iUnion_subset hVU) fun x hx => ?_
    have hgx := (hgU x).2 hx
    have ht : Tendsto (fun m : ℕ => 3 * η m + q m x) atTop (𝓝 0) := by
      have a := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num)).const_mul (3 * (1 / 4))
      have b := (tendsto_const_nhds (x := euclideanSq (x - c))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      have := a.add b
      rw [mul_zero, zero_add] at this
      refine this.congr fun m => ?_
      simp only [hηdef, hqdef]
      ring
    obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds (sub_pos.2 hgx))).exists
    exact mem_iUnion.2 ⟨m, by
      show G m x < 1
      linarith [hGup m x]⟩
  refine ⟨V, fun m => isSmoothConvexDomain_of_sublevel (hGd m) (hGc m) (hb.subset (hVU m))
      ⟨c, hcV m⟩, fun m => ⟨c, hcV m⟩, fun m => ?_, hmono, hunion, fun K' hK' hK'U => ?_⟩
  · refine (closure_lt_subset_le (hGd m).continuous continuous_const).trans fun x hx => ?_
    refine (hgU x).1 ?_
    have := hGlow m x
    have := hη0 m
    simp only [mem_ofPred_eq] at hx
    linarith
  · exact hK'.elim_directed_cover V (fun m => isOpen_lt (hGd m).continuous continuous_const)
      (hK'U.trans hunion.symm.subset) hmono.directed_le

end QSH
