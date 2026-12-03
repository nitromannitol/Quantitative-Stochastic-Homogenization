import QuantitativeStochasticHomogenization.Ch11.Sec03.MuMeasurability
import QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergyMeasurability
import QuantitativeStochasticHomogenization.AppB.PropositionB11
import PDEFoundation.Sobolev.W1p.ConvexApprox.Density

/-!
# Measurability of the subadditive quantity `μ*`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.3: the expectations `E μ*(□ₙ, q)` of (11.42) require
`L ↦ μ*(U, q)` to be measurable.

* `measurable_muStar`: for a bounded open convex `U` and `q ∈ ℝᵈ`, the map `L ↦ μ*(U, q)` is
  `F_U`-measurable. The supremum (11.17) over `H¹(U)` equals the supremum over a countable set of
  fields with continuous gradient, independent of `L`: the gradients of such functions are dense
  among the gradients of `H¹(U)` in `L²(U)`, a separable space, by the smooth approximation on
  convex domains, and the functional `⨍_U (-L(G, ·) + q·G)` is continuous in `G ∈ L²(U)` by the
  first-order bounds (11.8) for `L`. The functional at each such field is `F_U`-measurable by
  `measurable_setIntegral_toFun_comp`, since the field is bounded on `U`.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

open BaseExponent

variable {d : ℕ} {Λ K : ℝ}

/-- First-order upper bound with a free parameter `s > 0`:
`L(H') ≤ L(H) + (s/2) |a(H)|² + (1/(2s) + Λ/2) |H' - H|²`. -/
private theorem toFun_le_add_euclideanSq (L : Lagrangian d Λ K) (H H' : Vec d) (x : Vec d)
    {s : ℝ} (hs : 0 < s) :
    L.toFun H' x ≤ L.toFun H x + s / 2 * euclideanSq (L.flux H x) +
      (1 / (2 * s) + Λ / 2) * euclideanSq (H' - H) := by
  have h1 := L.le_add_dot_flux_add H H' x
  have h2 := dot_le (L.flux H x) (H' - H)
  have ha := euclideanNorm_sq (L.flux H x)
  have hw := euclideanNorm_sq (H' - H)
  have h3 : 0 ≤ (s * euclideanNorm (L.flux H x) - euclideanNorm (H' - H)) ^ 2 / (2 * s) := by
    positivity
  have h4 : (s * euclideanNorm (L.flux H x) - euclideanNorm (H' - H)) ^ 2 / (2 * s) =
      s / 2 * euclideanNorm (L.flux H x) ^ 2 + 1 / (2 * s) * euclideanNorm (H' - H) ^ 2 -
        euclideanNorm (L.flux H x) * euclideanNorm (H' - H) := by
    field_simp
    ring
  rw [ha, hw] at h4
  linarith

/-- The energy is controlled by the `L²` distance: for `H, H' ∈ L²(U)` and `s > 0`,
`∫_U L(H') ≤ ∫_U L(H) + (s/2) ∫_U |a(H)|² + (1/(2s) + Λ/2) ∫_U |H' - H|²`. -/
private theorem integral_toFun_le_add (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) {H H' : Vec d → Vec d} (hH : MemLp H 2 (volume.restrict U))
    (hH' : MemLp H' 2 (volume.restrict U)) {s : ℝ} (hs : 0 < s) :
    ∫ x in U, L.toFun (H' x) x ≤ (∫ x in U, L.toFun (H x) x) +
      s / 2 * (∫ x in U, euclideanSq (L.flux (H x) x)) +
        (1 / (2 * s) + Λ / 2) * (∫ x in U, euclideanSq (H' x - H x)) := by
  have hf := integrable_euclideanSq_of_memLp (L.memLp_flux_comp hU hH)
  have hw := integrable_euclideanSq_of_memLp (hH'.sub hH)
  have hi1 : Integrable (fun x => L.toFun (H x) x) (volume.restrict U) :=
    L.integrable_toFun_comp hU hH
  have hi2 : Integrable (fun x => s / 2 * euclideanSq (L.flux (H x) x)) (volume.restrict U) :=
    hf.const_mul _
  have hi3 : Integrable (fun x => (1 / (2 * s) + Λ / 2) * euclideanSq (H' x - H x))
      (volume.restrict U) := hw.const_mul _
  have hi12 : Integrable (fun x => L.toFun (H x) x + s / 2 * euclideanSq (L.flux (H x) x))
      (volume.restrict U) := hi1.add hi2
  have hmono : ∫ x in U, L.toFun (H' x) x ≤ ∫ x in U, (L.toFun (H x) x +
      s / 2 * euclideanSq (L.flux (H x) x) + (1 / (2 * s) + Λ / 2) * euclideanSq (H' x - H x)) :=
    integral_mono (L.integrable_toFun_comp hU hH') (hi12.add hi3)
      fun x => toFun_le_add_euclideanSq L (H x) (H' x) x hs
  rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
    integral_const_mul] at hmono
  exact hmono

/-- **Continuity of the energy in `L²`**: for `H ∈ L²(U)` and `η > 0`, there is `δ > 0` such that
`⨍_U L(H') < ⨍_U L(H) + η` for every `H' ∈ L²(U)` with `∫_U |H' - H|² < δ`. -/
private theorem exists_setAverage_toFun_lt (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) {H : Vec d → Vec d} (hH : MemLp H 2 (volume.restrict U)) {η : ℝ}
    (hη : 0 < η) : ∃ δ > 0, ∀ H' : Vec d → Vec d, MemLp H' 2 (volume.restrict U) →
      ∫ x in U, euclideanSq (H' x - H x) < δ →
        ⨍ x in U, L.toFun (H' x) x < (⨍ x in U, L.toFun (H x) x) + η := by
  have hV : 0 ≤ (volume.real U)⁻¹ := inv_nonneg.mpr measureReal_nonneg
  set A : ℝ := (volume.real U)⁻¹ * ∫ x in U, euclideanSq (L.flux (H x) x) with hA
  have hA0 : 0 ≤ A := mul_nonneg hV (integral_nonneg fun x => euclideanSq_nonneg _)
  set s : ℝ := η / (2 * (A + 1)) with hs
  have hs0 : 0 < s := by positivity
  set C : ℝ := (volume.real U)⁻¹ * (1 / (2 * s) + Λ / 2) with hC
  refine ⟨η / (2 * (|C| + 1)), by positivity, fun H' hH' hlt => ?_⟩
  have hint := integral_toFun_le_add L hU hH hH' hs0
  have h1 : s / 2 * A ≤ η / 4 := by
    have : s / 2 * A ≤ s / 2 * (A + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : s / 2 * (A + 1) = η / 4 := by
      rw [hs]
      field_simp
      ring
    linarith
  have h2 : C * ∫ x in U, euclideanSq (H' x - H x) < η / 2 := by
    have hW0 : 0 ≤ ∫ x in U, euclideanSq (H' x - H x) :=
      integral_nonneg fun x => euclideanSq_nonneg _
    calc C * ∫ x in U, euclideanSq (H' x - H x)
        ≤ |C| * ∫ x in U, euclideanSq (H' x - H x) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) hW0
      _ ≤ |C| * (η / (2 * (|C| + 1))) := mul_le_mul_of_nonneg_left hlt.le (abs_nonneg C)
      _ < η / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [abs_nonneg C]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have h3 := mul_le_mul_of_nonneg_left hint hV
  have h4 : (volume.real U)⁻¹ * ((∫ x in U, L.toFun (H x) x) +
      s / 2 * (∫ x in U, euclideanSq (L.flux (H x) x)) +
        (1 / (2 * s) + Λ / 2) * (∫ x in U, euclideanSq (H' x - H x))) =
      (volume.real U)⁻¹ * (∫ x in U, L.toFun (H x) x) + s / 2 * A +
        C * ∫ x in U, euclideanSq (H' x - H x) := by
    rw [hA, hC]
    ring
  have h5 := h3.trans_eq h4
  linarith


/-- The functional of (11.17) splits as `-⨍_U L(G, ·) + ⨍_U q·G` for `G ∈ L²(U)`. -/
private theorem setAverage_neg_toFun_add_dot (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) {g : Vec d → Vec d} (hg : MemLp g 2 (volume.restrict U)) (q : Vec d) :
    ⨍ x in U, (-L.toFun (g x) x + dot q (g x)) =
      -(⨍ x in U, L.toFun (g x) x) + ⨍ x in U, dot q (g x) := by
  rw [setAverage_eq, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    integral_add (f := fun x => -L.toFun (g x) x) (L.integrable_toFun_comp hU hg).neg
      (integrable_dot_left_of_memLp hU hg q), integral_neg]
  ring

/-- **Continuity of the functional of (11.17) in `L²`**: for `g ∈ L²(U)` and `η > 0`, there is
`δ > 0` such that `⨍_U (-L(g) + q·g) < ⨍_U (-L(g') + q·g') + η` for every `g' ∈ L²(U)` with
`‖g' - g‖_{L²(U)} < δ`. -/
private theorem exists_lt_add_of_norm_lt (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hU0 : volume U ≠ 0) (hU : volume U ≠ ⊤) (q : Vec d) {g : Vec d → Vec d}
    (hg : MemLp g 2 (volume.restrict U)) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (g' : Vec d → Vec d) (hg' : MemLp g' 2 (volume.restrict U)),
      ‖hg'.toLp g' - hg.toLp g‖ < δ →
        ⨍ x in U, (-L.toFun (g x) x + dot q (g x)) <
          (⨍ x in U, (-L.toFun (g' x) x + dot q (g' x))) + η := by
  have := isFiniteMeasure_restrict.mpr hU
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hU
  obtain ⟨δ₁, hδ₁, hcl⟩ := exists_setAverage_toFun_lt L hU hg (show 0 < η / 4 by positivity)
  have hq := euclideanSq_nonneg q
  set s : ℝ := η / (4 * (euclideanSq q + 1)) with hs
  have hs0 : 0 < s := by positivity
  set C : ℝ := s⁻¹ * (d * (volume.real U)⁻¹) with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨min 1 (min (η / (4 * (C + 1))) (δ₁ / (d + 1))),
    lt_min one_pos (lt_min (by positivity) (by positivity)), fun g' hg' hn => ?_⟩
  set n : ℝ := ‖hg'.toLp g' - hg.toLp g‖ with hn_def
  have hn0 : 0 ≤ n := norm_nonneg _
  have hn1 : n < 1 := hn.trans_le (min_le_left _ _)
  have hn2 : n < η / (4 * (C + 1)) := hn.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hn3 : n < δ₁ / (d + 1) := hn.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hnn : n ^ 2 ≤ n := by nlinarith
  have hn2' : n * (4 * (C + 1)) < η := (lt_div_iff₀ (by positivity)).1 hn2
  have hn3' : n * (d + 1) < δ₁ := (lt_div_iff₀ (by positivity)).1 hn3
  have hsq : ∫ x in U, euclideanSq (g' x - g x) ≤ d * n ^ 2 := by
    have h := integral_euclideanSq_le_card_mul_norm_sq (hg'.toLp g' - hg.toLp g)
    refine le_of_eq_of_le (integral_congr_ae ?_) h
    filter_upwards [Lp.coeFn_sub (hg'.toLp g') (hg.toLp g), hg'.coeFn_toLp,
      hg.coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hδ : ∫ x in U, euclideanSq (g' x - g x) < δ₁ := by
    have : (d : ℝ) * n ^ 2 ≤ d * n := mul_le_mul_of_nonneg_left hnn (Nat.cast_nonneg d)
    nlinarith
  have step1 := hcl g' hg' hδ
  have hL := abs_setAverage_dot_sub_le hU0 hU q (hg.toLp g) (hg'.toLp g') hs0
  have e1 : ⨍ x in U, dot q ((hg.toLp g) x) ∂volume = ⨍ x in U, dot q (g x) ∂volume := by
    refine average_congr ?_
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx]
  have e2 : ⨍ x in U, dot q ((hg'.toLp g') x) ∂volume = ⨍ x in U, dot q (g' x) ∂volume := by
    refine average_congr ?_
    filter_upwards [hg'.coeFn_toLp] with x hx
    rw [hx]
  rw [e1, e2] at hL
  have hCn : s⁻¹ * (d * (volume.real U)⁻¹ * ‖hg'.toLp g' - hg.toLp g‖ ^ 2) = C * n ^ 2 := by
    rw [hC, hn_def]
    ring
  rw [hCn] at hL
  have h4 : s * euclideanSq q ≤ η / 4 := by
    rw [hs, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h5 : C * n ^ 2 ≤ η / 4 := by
    have : C * n ^ 2 ≤ C * n := mul_le_mul_of_nonneg_left hnn hC0
    nlinarith
  have hab := (abs_le.mp hL).1
  rw [setAverage_neg_toFun_add_dot L hU hg q, setAverage_neg_toFun_add_dot L hU hg' q]
  linarith

/-- The gradients of the functions of `H¹(U)` with continuous gradient, as elements of
`L²(U)`. -/
private def continuousH1GradientSet (U : Set (Vec d)) :
    Set (Lp (Vec d) 2 (volume.restrict U)) :=
  {F | ∃ (u : Vec d → ℝ) (g : Vec d → Vec d) (h : H1 U u g), Continuous g ∧ F = h.2.1.toLp g}

/-- A function of `W^{1,2}(U)` of the elliptic regularity library lies in `H¹(U)`. -/
private theorem h1_of_w1pFunction {U : Set (Vec d)} (hU : volume U ≠ ⊤)
    (w : PDE.W1pFunction U 2) : H1 U w.toFun w.grad := by
  have := isFiniteMeasure_restrict.mpr hU
  refine ⟨w.memLp, memLp_pi_iff.mpr w.gradMemLp, fun i => ⟨?_, ?_, fun φ hφ => ?_⟩⟩
  · exact IntegrableOn.locallyIntegrableOn (w.memLp.integrable one_le_two)
  · exact IntegrableOn.locallyIntegrableOn ((w.gradMemLp i).integrable one_le_two)
  · simpa only [coordinateDerivative, unitVector, PDE.basisVec] using
      w.hasWeakGradient i φ hφ.1 hφ.2.1 hφ.2.2

/-- **Smooth approximation of `H¹(U)` gradients**: on a bounded open convex set, every gradient
of a function of `H¹(U)` is within `ε` in `L²(U)` of a gradient of a function of `H¹(U)` that is
continuous. -/
private theorem exists_mem_continuousH1GradientSet_dist_lt {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty)
    {F : Lp (Vec d) 2 (volume.restrict U)} (hF : F ∈ h1GradientSet U) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ∈ continuousH1GradientSet U, dist b F < ε := by
  obtain ⟨u, g, h, rfl⟩ := hF
  obtain ⟨x0, hx0⟩ := hne
  have hU := isOpenBoundedConvexDomain_of_isBounded hUo hUb hUc
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  obtain ⟨r0, hr0, hr0U⟩ := Metric.isOpen_iff.1 hUo x0 hx0
  have hr : 0 < r0 / 2 := half_pos hr0
  have hball : Metric.closedBall x0 (r0 / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr0)).trans hr0U
  have hp : (1 : ℝ≥0∞) ≤ 2 := one_le_two
  have hpT : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  let w : PDE.W1pFunction U 2 := (show IsW1p U 2 u g from h).toW1pFunction
  have hlim := PDE.W1pFunction.tendsto_convexApproxSmoothW1p_grad_euclidean_eLpNorm_sub hU hp hpT
    w hball hr
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  set ψ := PDE.W1pFunction.convexApproxSmoothW1p hU hp w x0 hr N with hψdef
  have hψ : H1 U ψ.toFun ψ.grad := h1_of_w1pFunction hUt ψ
  have hcont : Continuous ψ.grad := by
    rw [hψdef, PDE.W1pFunction.convexApproxSmoothW1p_grad]
    exact PDE.ContDiff.continuous_classicalGradient
      ((PDE.W1pFunction.contDiff_convexApproxSmoothW1p_toFun hU hp w x0 hr N).of_le
        (by exact_mod_cast le_top))
  refine ⟨_, ⟨ψ.toFun, ψ.grad, hψ, hcont, rfl⟩, ?_⟩
  rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  refine ENNReal.toReal_lt_of_lt_ofReal (lt_of_le_of_lt
    (eLpNorm_mono_real (hψ.2.1.sub h.2.1).aestronglyMeasurable fun x => ?_) hN)
  refine (pi_norm_le_iff_of_nonneg (PDE.vecEuclideanNorm_nonneg _)).2 fun i => ?_
  exact PDE.abs_apply_le_vecEuclideanNorm (ψ.grad x - g x) i

/-- **A countable family of fields computes `μ*`**: there is a sequence `g` of continuous
gradients of functions of `H¹(U)`, independent of `L`, with
`μ*(U, q) = supₙ ⨍_U (-L(gₙ, ·) + q·gₙ)`. -/
private theorem exists_muStar_eq_iSup {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (q : Vec d) :
    ∃ g : ℕ → Vec d → Vec d, (∀ n, ∃ u, H1 U u (g n)) ∧ (∀ n, Continuous (g n)) ∧
      ∀ L : Lagrangian d Λ K, L.muStar U q =
        ⨆ n, ⨍ x in U, (-L.toFun (g n x) x + dot q (g n x)) := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  by_cases hU0 : volume U = 0
  · refine ⟨fun _ _ => 0, fun _ => ⟨_, H1_zero U⟩, fun _ => continuous_const, fun L => ?_⟩
    have h0 : ∀ g : Vec d → Vec d,
        ⨍ x in U, (-L.toFun (g x) x + dot q (g x)) ∂volume = 0 := fun g => by
      rw [Measure.restrict_eq_zero.2 hU0, average_zero_measure]
    have hS : {E : ℝ | ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), H1 U u g ∧
        E = ⨍ x in U, (-L.toFun (g x) x + dot q (g x)) ∂volume} = {0} := by
      ext E
      simp only [Set.mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨u, g, -, rfl⟩
        exact h0 g
      · rintro rfl
        exact ⟨_, _, H1_zero U, (h0 _).symm⟩
    unfold Lagrangian.muStar
    rw [hS, csSup_singleton]
    simp only [h0, ciSup_const]
  have hne : U.Nonempty := nonempty_of_measure_ne_zero hU0
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨T, hTc, hTB, hBT⟩ :=
    TopologicalSpace.exists_countable_dense_subset (continuousH1GradientSet U)
  have h0 : (H1_zero U).2.1.toLp (fun _ => (0 : Vec d)) ∈ continuousH1GradientSet U :=
    ⟨_, _, H1_zero U, continuous_const, rfl⟩
  have hTne : T.Nonempty := by
    by_contra hT
    rw [Set.not_nonempty_iff_eq_empty] at hT
    have := hBT h0
    rw [hT, closure_empty] at this
    exact this
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hTne
  have hfB : ∀ n, f n ∈ continuousH1GradientSet U := fun n => hTB (hf ▸ ⟨n, rfl⟩)
  choose u g h hgc hfg using hfB
  refine ⟨g, fun n => ⟨u n, h n⟩, hgc, fun L => ?_⟩
  have hbdd : BddAbove (Set.range fun n =>
      ⨍ x in U, (-L.toFun (g n x) x + dot q (g n x))) :=
    ⟨L.muStar U q, by rintro _ ⟨n, rfl⟩; exact L.le_muStar_of_H1 hU (h n) q⟩
  refine le_antisymm ?_ (ciSup_le fun n => L.le_muStar_of_H1 hU (h n) q)
  refine csSup_le ⟨_, 0, fun _ => 0, H1_zero U, rfl⟩ ?_
  rintro _ ⟨u', g', hg', rfl⟩
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨δ, hδ, hcl⟩ := exists_lt_add_of_norm_lt L hU0 hU q hg'.2.1 hη
  obtain ⟨b, hb, hbd⟩ := exists_mem_continuousH1GradientSet_dist_lt hUo hUb hUc hne
    (F := hg'.2.1.toLp g') ⟨u', g', hg', rfl⟩ (half_pos hδ)
  obtain ⟨t, ht, htd⟩ := Metric.mem_closure_iff.1 (hBT hb) (δ / 2) (half_pos hδ)
  rw [hf] at ht
  obtain ⟨n, rfl⟩ := ht
  have hn : ‖(h n).2.1.toLp (g n) - hg'.2.1.toLp g'‖ < δ := by
    rw [← dist_eq_norm, ← hfg n]
    refine (dist_triangle _ b _).trans_lt ?_
    rw [dist_comm]
    linarith
  have := hcl (g n) (h n).2.1 hn
  have := le_ciSup hbdd n
  linarith

/-- **Measurability of `μ*`**: for a bounded open convex set `U` and `q ∈ ℝᵈ`, the map
`L ↦ μ*(U, q)` is `F_U`-measurable. -/
theorem measurable_muStar {U : Set (Vec d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUc : Convex ℝ U) (q : Vec d) :
    Measurable[lagrangianLocalSigma U] (fun L : Lagrangian d Λ K => L.muStar U q) := by
  obtain ⟨g, hg, hgc, key⟩ := exists_muStar_eq_iSup (Λ := Λ) (K := K) hUo hUb hUc q
  rw [funext key]
  refine Measurable.iSup fun n => ?_
  obtain ⟨u, hn⟩ := hg n
  have hcont : Continuous (fun q : Vec d => euclideanNorm q) := by
    unfold euclideanNorm euclideanSq dot
    fun_prop
  obtain ⟨R, hR⟩ := hUb.isCompact_closure.exists_bound_of_continuousOn
    (hcont.comp (hgc n)).continuousOn
  have hfun : (fun L : Lagrangian d Λ K => ⨍ x in U, (-L.toFun (g n x) x + dot q (g n x))) =
      fun L => (volume.real U)⁻¹ *
        (-(∫ x in U, L.toFun (g n x) x) + ∫ x in U, dot q (g n x)) := by
    funext L
    rw [setAverage_neg_toFun_add_dot L hUb.measure_lt_top.ne hn.2.1 q, setAverage_eq,
      setAverage_eq, smul_eq_mul, smul_eq_mul]
    ring
  rw [hfun]
  exact measurable_const.mul ((measurable_setIntegral_toFun_comp hUo hUb (hgc n).measurable
    ⟨R, fun x hx => (Real.le_norm_self _).trans (hR x (subset_closure hx))⟩).neg.add_const _)

end QSH
