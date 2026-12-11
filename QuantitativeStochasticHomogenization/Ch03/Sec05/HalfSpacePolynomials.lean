import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma335

/-!
# `Ā_k(H_e)` is the set of restrictions of `Ā_k` to `H_e`: (3.143), Exercise 3.36

Armstrong–Kuusi–Mourrat, Section 3.5 (AKM 7817-7882), plan rows G3 and G10 (the inputs of the
rows (3.47) and (3.42)/(3.76) of the Theorem 3.8 table for Theorem 3.38, and of (3.150)).

  "The purpose of Exercises 3.34 and 3.36 is to show that Ā_k(H_e) := {...} is simply the set of
   restrictions of elements of Ā_k = Ā_k(ℝ^d) to H_e." (AKM 7817-7825)
  "Exercise 3.34 Verify the claim that Ā_k(H_e) = {u|_{H_e} : u ∈ Ā_k}, (3.143)" (AKM 7827-7828)
  "Exercise 3.36 Verify (3.143) using Lemma 3.35." (AKM 7882)

* G10 (`mvPolynomial_eq_zero_of_eqOn_open`, `mvPolynomial_eq_zero_of_ae_restrict`,
  `eq_zero_of_mem_harmonicPolys_of_ae_restrict`): a polynomial vanishing on a nonempty open set,
  or almost everywhere on it, is zero (it vanishes on a box with infinite sides).
* `mem_halfSpaceHarmonicSpace_of_mem_harmonicPolys`: every `q ∈ Ā_k` belongs to `Ā_k(H_e)`, with
  trace `q` itself.
* G3 (`exists_harmonicPolys_ae_eq_of_mem_halfSpaceHarmonicSpace`): every `u ∈ Ā_k(H_e)` agrees
  almost everywhere on `H_e` with some `q ∈ Ā_k`, and `q` has the trace of `u`. As the exercise
  says, by Lemma 3.35: with data the trace `p` (Hölder seminorm `0`), Lemma 3.35 on `E_r` gives
  `p_r ∈ Ā_k` with `‖u − p_r‖_{L̲²(E_s)} ⩽ C (s/r)^{k+1} ‖u‖_{L̲²(E_r)} → 0` as `r → ∞`; the
  restrictions of `Ā_k` to `E_s` form a finite-dimensional, hence closed, subspace of `L²(E_s)`,
  so `u` agrees on `E_s` with an element of `Ā_k`, which does not depend on `s` by G10.
* (3.143) modulo almost-everywhere equality (`classSpan_halfSpaceHarmonicSpace_eq`) and the
  dimension count of (3.150) for `Ā_k(H_e)` (`finrank_classSpan_halfSpaceHarmonicSpace`,
  `finrank_classSpan_halfSpaceHarmonicSpace_eq`): the classes of `1_{H_e} u`, `u ∈ Ā_k(H_e)`, are
  the image of `Ā_k` under the restriction to `H_e`, which is injective by G10, so
  `dim Ā_k(H_e) = dim Ā_k`.
-/

open MeasureTheory Filter Set MvPolynomial
open scoped ENNReal NNReal Topology

noncomputable section

namespace QSH

namespace HalfSpace338

open HalfSpace335

/-! ## G10: unique continuation of polynomials -/

section UniqueContinuation

variable {d : ℕ}

/-- Filled gap (G10): a polynomial vanishing on a nonempty open set is zero (it vanishes on a box
with infinite sides). -/
theorem mvPolynomial_eq_zero_of_eqOn_open {P : MvPolynomial (Fin d) ℝ} {U : Set (Vec d)}
    (hU : IsOpen U) (hne : U.Nonempty) (h : ∀ x ∈ U, eval x P = 0) : P = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  -- `Metric.ball` on `Vec d` is the sup-norm cube: the box with sides `(x₀ i − ε, x₀ i + ε)`
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  refine funext_set (fun i => Metric.ball (x₀ i) ε) (fun i => ?_) fun x hx => ?_
  · rw [Real.ball_eq_Ioo]
    exact Set.Ioo_infinite (by linarith)
  · rw [map_zero]
    refine h x (hball ?_)
    rw [ball_pi x₀ hε]
    exact hx

/-- Filled gap (G10): a polynomial vanishing almost everywhere on a nonempty open set is zero. -/
theorem mvPolynomial_eq_zero_of_ae_restrict {P : MvPolynomial (Fin d) ℝ} {U : Set (Vec d)}
    (hU : IsOpen U) (hne : U.Nonempty) (h : ∀ᵐ x ∂(volume.restrict U), eval x P = 0) :
    P = 0 := by
  have hc : Continuous fun x : Vec d => eval x P :=
    (PDE.contDiff_eval_mvPolynomial P (n := 0)).continuous
  exact mvPolynomial_eq_zero_of_eqOn_open hU hne fun x hx =>
    Measure.eqOn_open_of_ae_eq (f := fun x => eval x P) (g := fun _ => (0 : ℝ)) h hU
      hc.continuousOn continuousOn_const hx

/-- Filled gap (G10): an element of `Ā_k` vanishing almost everywhere on a nonempty open set is
zero. -/
theorem eq_zero_of_mem_harmonicPolys_of_ae_restrict {A : Mat d} {k : ℕ} {p : Vec d → ℝ}
    (hp : p ∈ harmonicPolys A k) {U : Set (Vec d)} (hU : IsOpen U) (hne : U.Nonempty)
    (h : p =ᵐ[volume.restrict U] 0) : p = 0 := by
  obtain ⟨P, -, hPe⟩ := hp.1
  have hP : P = 0 := mvPolynomial_eq_zero_of_ae_restrict hU hne (by
    filter_upwards [h] with x hx
    rw [← hPe x]
    exact hx)
  funext x
  rw [hPe x, hP, map_zero]
  rfl

end UniqueContinuation

variable {n : ℕ}

/-! ## `Ā_k ⊆ Ā_k(H_e)` -/

private theorem polyWeightedL1_le_pow {σ : Type*} {P : MvPolynomial σ ℝ} {k : ℕ}
    (hP : P.totalDegree ≤ k) {r : ℝ} (hr : 1 ≤ r) :
    polyWeightedL1 r P ≤ r ^ k * polyWeightedL1 1 P := by
  unfold polyWeightedL1
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  rw [one_pow, mul_one, mul_comm]
  have hdeg : u.degree ≤ k := (le_totalDegree hu).trans hP
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr hdeg) (abs_nonneg _)

/-- A pointwise bound gives a bound of the normalized `L²` norm (as
`Lemma329.scalarRms_le_of_ae_abs_le`, which this file does not import). -/
private theorem scalarRms_le_of_ae_abs_le' {E : Set (Vec (n + 1))} (hE0 : 0 < volume.real E)
    (hEt : volume E < ⊤) {h : Vec (n + 1) → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ᵐ y ∂(volume.restrict E), |h y| ≤ B) : scalarRms volume E h ≤ B := by
  have : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.2 hEt.ne
  have hI : ∫ y in E, h y ^ 2 ≤ ∫ y in E, B ^ 2 :=
    integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _) (integrable_const _)
      (by
        filter_upwards [hh] with y hy
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hy 2)
  rw [setIntegral_const, smul_eq_mul] at hI
  unfold scalarRms
  rw [setAverage_eq, smul_eq_mul]
  calc Real.sqrt ((volume.real E)⁻¹ * ∫ y in E, h y ^ 2)
      ≤ Real.sqrt ((volume.real E)⁻¹ * (volume.real E * B ^ 2)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hI (inv_nonneg.2 hE0.le))
    _ = B := by rw [← mul_assoc, inv_mul_cancel₀ hE0.ne', one_mul, Real.sqrt_sq hB]

/-- `r^{−(k+1)} ‖P‖_{L̲²(E_r)} → 0` for a polynomial `P` of degree at most `k`. -/
private theorem tendsto_scalarRms_poly {e : Vec (n + 1)} (he : euclideanNorm e = 1) {k : ℕ}
    {P : MvPolynomial (Fin (n + 1)) ℝ} (hP : P.totalDegree ≤ k) :
    Tendsto (fun r : ℝ => (r ^ (k + 1))⁻¹ *
      scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => eval x P)) atTop (𝓝 0) := by
  set M := polyWeightedL1 1 P
  have hlim : Tendsto (fun r : ℝ => M * r⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact mul_nonneg (inv_nonneg.2 (pow_pos hr _).le) (scalarRms_nonneg _ _)
  · filter_upwards [eventually_ge_atTop 1] with r hr
    have hr0 : 0 < r := one_pos.trans_le hr
    have hEt : volume (ball (0 : Vec (n + 1)) r ∩ halfSpace e) < ⊤ :=
      (isBounded_ball 0 r).subset inter_subset_left |>.measure_lt_top
    have hb : scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => eval x P) ≤
        polyWeightedL1 r P := by
      refine scalarRms_le_of_ae_abs_le' (measureReal_halfBall_dir_pos he hr0) hEt
        (polyWeightedL1_nonneg hr0.le P) ?_
      refine (ae_restrict_iff' ((isOpen_ball 0 r).measurableSet.inter
        (halfSpace_measurableSet e))).2 (Eventually.of_forall fun x hx => ?_)
      refine abs_eval_le_polyWeightedL1 (fun i => ?_) P
      have hx' : euclideanNorm (x - 0) < r := hx.1
      rw [sub_zero] at hx'
      exact (coordinate_abs_le_euclideanNorm x i).trans hx'.le
    have hrk : 0 < r ^ (k + 1) := pow_pos hr0 _
    calc (r ^ (k + 1))⁻¹ * scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => eval x P)
        ≤ (r ^ (k + 1))⁻¹ * (r ^ k * M) :=
          mul_le_mul_of_nonneg_left (hb.trans (polyWeightedL1_le_pow hP hr)) (inv_pos.2 hrk).le
      _ = M * r⁻¹ := by field_simp; ring

/-- `Ā_k ⊆ Ā_k(H_e)` (the inclusion `⊇` of (3.143)): an `ā`-harmonic polynomial of degree at most
`k` is, on every `E_R`, an `H¹` solution with its own trace on the flat part. -/
theorem mem_halfSpaceHarmonicSpace_of_mem_harmonicPolys {A : Mat (n + 1)} {e : Vec (n + 1)}
    (he : euclideanNorm e = 1) {k : ℕ} {q : Vec (n + 1) → ℝ} (hq : q ∈ harmonicPolys A k) :
    q ∈ halfSpaceHarmonicSpace A e k := by
  obtain ⟨P, hP, hPe⟩ := hq.1
  obtain rfl : q = fun x => eval x P := funext hPe
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec (n + 1) => eval x P) :=
    PDE.contDiff_eval_mvPolynomial P
  have hdivP : polyDivGrad A P = 0 := ((mem_harmonicPolys_iff A hP).1 hq).2
  refine ⟨⟨P, hP, fun R _ => ?_⟩, tendsto_scalarRms_poly he hP⟩
  set E := ball (0 : Vec (n + 1)) R ∩ halfSpace e
  have hEm : MeasurableSet E :=
    (isOpen_ball 0 R).measurableSet.inter (halfSpace_measurableSet e)
  have hEK : E ⊆ Metric.closedBall 0 R := inter_subset_left.trans (ball_zero_subset_closedBall R)
  have hK := isCompact_closedBall (0 : Vec (n + 1)) R
  have hgc : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => gradient (fun y => eval y P) x i) := fun i =>
    contDiff_coordinateDerivative' hs i
  refine ⟨gradient fun y => eval y P, ⟨memLp_restrict_of_continuous hs.continuous hK hEK hEm,
    ?_, hasWeakGradient_of_contDiff hs⟩, ?_, ?_⟩
  · exact (memLp_pi_iff (f := gradient fun y => eval y P)).2 fun i =>
      memLp_restrict_of_continuous (hgc i).continuous hK hEK hEm
  · have hFc : ∀ j, Continuous (fun x => A.mulVec (gradient (fun y => eval y P) x) j) := fun j => by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun i _ => continuous_const.mul (hgc i).continuous
    refine ⟨fun j => (hFc j).locallyIntegrable.locallyIntegrableOn _,
      locallyIntegrableOn_const _, fun ψ hψ => ?_⟩
    rw [setIntegral_dot_mulVec_gradient A hs hψ]
    simp only [zero_mul, integral_zero, neg_zero, neg_eq_zero]
    rw [← integral_zero (Vec (n + 1)) ℝ]
    refine setIntegral_congr_fun hEm fun x _ => ?_
    simp only [divGrad_eval, hdivP, map_zero, zero_mul]
  · simp only [sub_self]
    simpa [VanishesOnFrontierWithin, Set.indicator] using
      hasWeakGradient_mono (subset_univ (ball (0 : Vec (n + 1)) R))
        (hasWeakGradient_const (0 : ℝ))

/-! ## G3: every element of `Ā_k(H_e)` is the restriction of an element of `Ā_k` -/

private theorem totalDegree_taylorPoly_zero' (k : ℕ) :
    (PDE.taylorPoly (fun _ : Vec (n + 1) => (0 : ℝ)) k).totalDegree ≤ 0 := by
  have h : PDE.taylorPoly (fun _ : Vec (n + 1) => (0 : ℝ)) k = 0 := by
    refine MvPolynomial.funext fun x => ?_
    rw [PDE.eval_taylorPoly, map_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp
  rw [h, totalDegree_zero]

/-- Lemma 3.35 with polynomial data `P` of degree at most `k` (Hölder seminorm `0`): the real form
`lemma335_real` with `g = 0`, `P₀ = −P`, `H = 0`, at `γ = 1`. -/
private theorem exists_approx (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A : Mat (n + 1), HomogenizedMatrixBounds A Λ →
      ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ r : ℝ, 0 < r →
      ∀ P : MvPolynomial (Fin (n + 1)) ℝ, P.totalDegree ≤ k →
      ∀ (u : Vec (n + 1) → ℝ) (G : Vec (n + 1) → Vec (n + 1)),
        H1 (ball 0 r ∩ halfSpace e) u G →
        HasWeakDivergence (ball 0 r ∩ halfSpace e) (fun x => A.mulVec (G x)) (fun _ => 0) →
        VanishesOnFrontierWithin (ball 0 r) (halfSpace e) (fun x => u x - eval x P)
          (fun x => G x - gradient (fun y => eval y P) x) →
        ∃ p ∈ harmonicPolys A k, ∀ s : ℝ, 0 < s → s ≤ r →
          scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => u x - p x) ≤
            C * (s / r) ^ (k + 1) * scalarRms volume (ball 0 r ∩ halfSpace e) u := by
  obtain ⟨C, hC, hreal⟩ := lemma335_real hd hΛ 1 k le_rfl
  refine ⟨C, hC, fun A hA e he r hr P hP u G hu hdiv hvan => ?_⟩
  have hvan' : VanishesOnFrontierWithin (ball 0 r) (halfSpace e)
      (fun x => u x - ((fun _ => (0 : ℝ)) x - eval x (-P)))
      (fun x => G x - gradient (fun y => (fun _ => (0 : ℝ)) y - eval y (-P)) x) := by
    simpa only [map_neg, zero_sub, neg_neg] using hvan
  obtain ⟨p, hp, hps⟩ := hreal A hA e he 1 one_pos r hr (fun _ => 0) contDiff_const
    ((totalDegree_taylorPoly_zero' 1).trans (Nat.zero_le k)) 0 le_rfl (fun x _ y _ => by
      rw [iteratedFDeriv_const_of_ne one_ne_zero]; simp) (-P) (by rwa [totalDegree_neg])
    u G hu hdiv hvan'
  exact ⟨p, hp, fun s hs hsr => by simpa only [mul_zero, add_zero] using hps s hs hsr⟩

/-- The finite-dimensional limit: if elements `p_j` of a finite-dimensional space `V` of functions
in `L²(U)` converge to `u` in `L̲²(U)`, then `u` agrees on `U` with an element of `V` (the image of
`V` in `L²(U)` is closed). -/
private theorem exists_mem_ae_eq_of_tendsto {d : ℕ} {V : Submodule ℝ (Vec d → ℝ)}
    [FiniteDimensional ℝ V] {U : Set (Vec d)} (hU0 : 0 < volume.real U)
    (hV : ∀ p ∈ V, MemLp p 2 (volume.restrict U)) {u : Vec d → ℝ}
    (hu : MemLp u 2 (volume.restrict U)) {p : ℕ → Vec d → ℝ} (hp : ∀ j, p j ∈ V)
    (hlim : Tendsto (fun j => scalarRms volume U (fun x => u x - p j x)) atTop (𝓝 0)) :
    ∃ q ∈ V, u =ᵐ[volume.restrict U] q := by
  let T : V →ₗ[ℝ] Lp ℝ 2 (volume.restrict U) :=
    { toFun := fun v => (hV v v.2).toLp v
      map_add' := fun v w => MemLp.toLp_add _ _
      map_smul' := fun c v => MemLp.toLp_const_smul _ _ }
  have hclosed : IsClosed (LinearMap.range T : Set (Lp ℝ 2 (volume.restrict U))) :=
    Submodule.closed_of_finiteDimensional _
  have hmem : hu.toLp u ∈ LinearMap.range T := by
    have ht : Tendsto (fun j => (hV _ (hp j)).toLp (p j)) atTop (𝓝 (hu.toLp u)) := by
      refine (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' p (fun j => hV _ (hp j)) u hu).2 ?_
      have e : ∀ j, eLpNorm (p j - u) 2 (volume.restrict U) = ENNReal.ofReal
          (Real.sqrt (volume.real U) * scalarRms volume U (fun x => u x - p j x)) := by
        intro j
        rw [eLpNorm_eq_ofReal_sqrt_mul_scalarRms hU0 ((hV _ (hp j)).sub hu)]
        rw [show scalarRms volume U (p j - u) = scalarRms volume U (fun x => u x - p j x) by
          unfold scalarRms; congr 2; funext x; simp only [Pi.sub_apply]; ring]
      simp_rw [e]
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal ?_
      simpa using hlim.const_mul (Real.sqrt (volume.real U))
    exact hclosed.mem_of_tendsto ht (Eventually.of_forall fun j => ⟨⟨p j, hp j⟩, rfl⟩)
  obtain ⟨v, hv⟩ := hmem
  exact ⟨v, v.2, ((MemLp.toLp_eq_toLp_iff (hV v v.2) hu).1 hv).symm⟩

/-- A trace is unchanged by changing the function almost everywhere on `H_e`: if `u = g` on
`B_R ∩ ∂H_e` and `u = q` almost everywhere on `H_e`, `q` smooth, then `q = g` on `B_R ∩ ∂H_e`
(the weak gradient of `u` on `E_R` is `∇q`). -/
private theorem vanishes_of_ae_eq {R : ℝ} {e : Vec (n + 1)} {u q g : Vec (n + 1) → ℝ}
    {G : Vec (n + 1) → Vec (n + 1)} (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hG : HasWeakGradient (ball 0 R ∩ halfSpace e) u G)
    (huq : u =ᵐ[volume.restrict (halfSpace e)] q)
    (hvan : VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => u x - g x)
      (fun x => G x - gradient g x)) :
    VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => q x - g x)
      (fun x => gradient q x - gradient g x) := by
  have hEo : IsOpen (ball (0 : Vec (n + 1)) R ∩ halfSpace e) :=
    (isOpen_ball 0 R).inter (halfSpace_isOpen e)
  have hH : ∀ᵐ x ∂(volume : Measure (Vec (n + 1))), x ∈ halfSpace e → u x = q x :=
    (ae_restrict_iff' (halfSpace_measurableSet e)).1 huq
  have hqG : HasWeakGradient (ball 0 R ∩ halfSpace e) q G :=
    hG.congr_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_right huq) EventuallyEq.rfl
  have hGq : ∀ᵐ x ∂(volume : Measure (Vec (n + 1))), x ∈ ball 0 R ∩ halfSpace e →
      G x = gradient q x := by
    filter_upwards [ae_all_iff.2 fun i =>
      (hqG i).ae_eq hEo (hasWeakGradient_of_contDiff (U := ball 0 R ∩ halfSpace e) hq i)]
      with x hx hxE
    funext i
    exact hx i hxE
  refine hvan.congr_ae ?_ ?_
  · refine ae_restrict_of_ae ?_
    filter_upwards [hH] with x hx
    by_cases hxH : x ∈ halfSpace e
    · simp only [indicator_of_mem hxH, hx hxH]
    · simp only [indicator_of_notMem hxH]
  · refine (ae_restrict_iff' (isOpen_ball 0 R).measurableSet).2 ?_
    filter_upwards [hGq] with x hx hxB
    by_cases hxH : x ∈ halfSpace e
    · simp only [indicator_of_mem hxH, hx ⟨hxB, hxH⟩]
    · simp only [indicator_of_notMem hxH]

/-- **Filled gap (G3, Exercise 3.36)**, the inclusion `⊆` of (3.143): every `u ∈ Ā_k(H_e)` agrees
almost everywhere on `H_e` with some `q ∈ Ā_k`, and `q` has the trace of `u` on `∂H_e`. Printed
hint "Verify (3.143) using Lemma 3.35" (AKM 7882): Lemma 3.35 on `E_r` with data the trace `P`
(Hölder seminorm `0`, `exists_approx`) gives `p_r ∈ Ā_k` with
`‖u − p_r‖_{L̲²(E_s)} ⩽ C (s/r)^{k+1} ‖u‖_{L̲²(E_r)}`, which tends to `0` as `r → ∞` by the growth
condition; `Ā_k` is finite dimensional, so `u` agrees on `E_s` with an element `q_s` of `Ā_k`
(`exists_mem_ae_eq_of_tendsto`), and `q_s = q_1` by G10. -/
theorem exists_harmonicPolys_ae_eq_of_mem_halfSpaceHarmonicSpace (hd : 2 ≤ n + 1) {Λ : ℝ}
    (hΛ : 1 ≤ Λ) {A : Mat (n + 1)} (hA : HomogenizedMatrixBounds A Λ) {e : Vec (n + 1)}
    (he : euclideanNorm e = 1) {k : ℕ} {u : Vec (n + 1) → ℝ}
    (hu : u ∈ halfSpaceHarmonicSpace A e k) :
    ∃ q ∈ harmonicPolys A k, u =ᵐ[volume.restrict (halfSpace e)] q ∧
      ∀ P : MvPolynomial (Fin (n + 1)) ℝ, ∀ R : ℝ, ∀ G : Vec (n + 1) → Vec (n + 1),
        H1 (ball 0 R ∩ halfSpace e) u G →
        VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => u x - eval x P)
          (fun x => G x - gradient (fun y => eval y P) x) →
        VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => q x - eval x P)
          (fun x => gradient q x - gradient (fun y => eval y P) x) := by
  obtain ⟨⟨P, hP, hPR⟩, hgrow⟩ := hu
  obtain ⟨C, -, happrox⟩ := exists_approx hd hΛ k
  have := finiteDimensional_harmonicPolysSubmodule A k
  have hloc : ∀ s : ℝ, 0 < s → ∃ q ∈ harmonicPolys A k,
      u =ᵐ[volume.restrict (ball 0 s ∩ halfSpace e)] q := by
    intro s hs
    have hpj : ∀ j : ℕ, ∃ p ∈ harmonicPolys A k,
        scalarRms volume (ball 0 s ∩ halfSpace e) (fun x => u x - p x) ≤
          C * s ^ (k + 1) * (((s + j) ^ (k + 1))⁻¹ *
            scalarRms volume (ball 0 (s + j) ∩ halfSpace e) u) := by
      intro j
      have hr : 0 < s + j := by positivity
      obtain ⟨G, hG1, hGdiv, hGvan⟩ := hPR (s + j) hr
      obtain ⟨p, hp, hps⟩ := happrox A hA e he (s + j) hr P hP u G hG1 hGdiv hGvan
      refine ⟨p, hp, (hps s hs (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])).trans_eq ?_⟩
      rw [div_pow]
      ring
    choose p hp hps using hpj
    have hV : ∀ q ∈ harmonicPolysSubmodule A k,
        MemLp q 2 (volume.restrict (ball 0 s ∩ halfSpace e)) := fun q hq =>
      (hq.2 s hs).1.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    obtain ⟨G, hG1, -, -⟩ := hPR s hs
    have hlim : Tendsto (fun j : ℕ => C * s ^ (k + 1) * (((s + j) ^ (k + 1))⁻¹ *
        scalarRms volume (ball 0 (s + j) ∩ halfSpace e) u)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun j : ℕ => s + (j : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
      simpa using (hgrow.comp h1).const_mul (C * s ^ (k + 1))
    exact exists_mem_ae_eq_of_tendsto (V := harmonicPolysSubmodule A k)
      (measureReal_halfBall_dir_pos he hs) hV hG1.1 hp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun j => scalarRms_nonneg _ _) hps)
  obtain ⟨q, hq, hqu⟩ := hloc 1 one_pos
  have hE1o : IsOpen (ball (0 : Vec (n + 1)) 1 ∩ halfSpace e) :=
    (isOpen_ball 0 1).inter (halfSpace_isOpen e)
  have hall : ∀ N : ℕ, u =ᵐ[volume.restrict (ball 0 ((N : ℝ) + 1) ∩ halfSpace e)] q := by
    intro N
    obtain ⟨q', hq', hq'u⟩ := hloc ((N : ℝ) + 1) (by positivity)
    have hsub : ball (0 : Vec (n + 1)) 1 ∩ halfSpace e ⊆ ball 0 ((N : ℝ) + 1) ∩ halfSpace e :=
      fun x hx => ⟨show euclideanNorm (x - 0) < (N : ℝ) + 1 from
        lt_of_lt_of_le (show euclideanNorm (x - 0) < 1 from hx.1)
          (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]), hx.2⟩
    have h0 : (fun x => q' x - q x) =ᵐ[volume.restrict (ball 0 1 ∩ halfSpace e)] 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hq'u, hqu] with x h1 h2
      simp [← h1, ← h2]
    have hdiff : (fun x => q' x - q x) ∈ harmonicPolys A k :=
      (harmonicPolysSubmodule A k).sub_mem hq' hq
    have hz := eq_zero_of_mem_harmonicPolys_of_ae_restrict hdiff hE1o
      ⟨_, smul_mem_ball_halfSpace he one_pos⟩ h0
    have hqq : q' = q := funext fun x => sub_eq_zero.1 (congrFun hz x)
    rwa [hqq] at hq'u
  have hUn : halfSpace e = ⋃ N : ℕ, ball (0 : Vec (n + 1)) ((N : ℝ) + 1) ∩ halfSpace e := by
    ext x
    simp only [mem_iUnion]
    refine ⟨fun hx => ?_, fun ⟨_, hx⟩ => hx.2⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (euclideanNorm x)
    refine ⟨N, ?_, hx⟩
    show euclideanNorm (x - 0) < (N : ℝ) + 1
    rw [sub_zero]
    linarith
  have hae : u =ᵐ[volume.restrict (halfSpace e)] q := by
    rw [hUn]
    exact (ae_restrict_iUnion_iff _ _).2 hall
  obtain ⟨Q, -, hQe⟩ := hq.1
  have hqs : ContDiff ℝ (⊤ : ℕ∞) q := by
    rw [show q = fun x => eval x Q from funext hQe]
    exact PDE.contDiff_eval_mvPolynomial Q
  exact ⟨q, hq, hae, fun P' R G hG1 hvan => vanishes_of_ae_eq hqs hG1.2.2 hae hvan⟩

/-! ## (3.143) modulo almost-everywhere equality and `dim Ā_k(H_e) = dim Ā_k` -/

private theorem indicator_ae_eq_of_ae_restrict {e : Vec (n + 1)} {u q : Vec (n + 1) → ℝ}
    (h : u =ᵐ[volume.restrict (halfSpace e)] q) :
    (halfSpace e).indicator u =ᵐ[volume] (halfSpace e).indicator q := by
  filter_upwards [(ae_restrict_iff' (halfSpace_measurableSet e)).1 h] with x hx
  by_cases hxH : x ∈ halfSpace e
  · simp only [indicator_of_mem hxH, hx hxH]
  · simp only [indicator_of_notMem hxH]

/-- **(3.143) modulo almost-everywhere equality** (filled gap G3, Exercise 3.36): the classes of
`1_{H_e} u`, `u ∈ Ā_k(H_e)`, span the same space as the classes of the restrictions `1_{H_e} q`,
`q ∈ Ā_k`. -/
theorem classSpan_halfSpaceHarmonicSpace_eq (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {A : Mat (n + 1)} (hA : HomogenizedMatrixBounds A Λ) {e : Vec (n + 1)}
    (he : euclideanNorm e = 1) (k : ℕ) :
    classSpan ((halfSpace e).indicator '' halfSpaceHarmonicSpace A e k) =
      classSpan ((halfSpace e).indicator '' harmonicPolys A k) := by
  refine le_antisymm ?_
    (classSpan_mono (image_mono fun q hq => mem_halfSpaceHarmonicSpace_of_mem_harmonicPolys he hq))
  rw [classSpan, Submodule.map_le_iff_le_comap, Submodule.span_le]
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨q, hq, hae, -⟩ :=
    exists_harmonicPolys_ae_eq_of_mem_halfSpaceHarmonicSpace hd hΛ hA he hu
  rw [SetLike.mem_coe, Submodule.mem_comap, mkQ_eq_iff.2 (indicator_ae_eq_of_ae_restrict hae)]
  exact ⟨_, Submodule.subset_span ⟨q, hq, rfl⟩, rfl⟩

/-- The multiplication by `1_S`, as a linear map. -/
private def indicatorₗ (S : Set (Vec (n + 1))) : (Vec (n + 1) → ℝ) →ₗ[ℝ] (Vec (n + 1) → ℝ) where
  toFun f := S.indicator f
  map_add' f g := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  map_smul' c f := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]

/-- The restriction `Ā_k → L²(H_e)`, `Q ↦ [1_{H_e} Q]`. -/
private def restrictMap (e : Vec (n + 1)) :
    MvPolynomial (Fin (n + 1)) ℝ →ₗ[ℝ] (Vec (n + 1) → ℝ) ⧸ aeNullSubmodule (n + 1) :=
  (aeNullSubmodule (n + 1)).mkQ ∘ₗ (indicatorₗ (halfSpace e) ∘ₗ polyEvalₗ (n + 1))

/-- Filled gap (G10): the restriction to `H_e` is injective on polynomials. -/
private theorem restrictMap_injective {e : Vec (n + 1)} (he : euclideanNorm e = 1) :
    Function.Injective (restrictMap e) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro Q hQ
  have h0 : (aeNullSubmodule (n + 1)).mkQ ((halfSpace e).indicator fun x => eval x Q) =
      (aeNullSubmodule (n + 1)).mkQ 0 := by
    rw [map_zero]
    exact hQ
  refine mvPolynomial_eq_zero_of_ae_restrict (halfSpace_isOpen e)
    ⟨_, (smul_mem_ball_halfSpace he one_pos).2⟩ ?_
  refine (ae_restrict_iff' (halfSpace_measurableSet e)).2 ?_
  filter_upwards [mkQ_eq_iff.1 h0] with x hx hxH
  simpa [indicator_of_mem hxH] using hx

private theorem classSpan_harmonicPolys_eq_map (A : Mat (n + 1)) (e : Vec (n + 1)) (k : ℕ) :
    classSpan ((halfSpace e).indicator '' harmonicPolys A k) =
      (harmonicPolySpace A k).map (restrictMap e) := by
  have h1 : (halfSpace e).indicator '' harmonicPolys A k =
      (indicatorₗ (halfSpace e) ∘ₗ polyEvalₗ (n + 1)) '' (harmonicPolySpace A k) := by
    rw [harmonicPolys_eq_image, Submodule.map_coe, ← Set.image_comp]
    rfl
  rw [classSpan, h1, Submodule.span_image, Submodule.span_eq, restrictMap]
  simp only [Submodule.map_comp]

/-- **`dim Ā_k(H_e) = dim Ā_k`** (filled gaps G3, G10; the `Ā` part of (3.150)): the classes of
`1_{H_e} u`, `u ∈ Ā_k(H_e)`, span a finite-dimensional space of the dimension of `span Ā_k`, by
(3.143) (`classSpan_halfSpaceHarmonicSpace_eq`) and the injectivity of the restriction of
polynomials to `H_e` (G10). -/
theorem finrank_classSpan_halfSpaceHarmonicSpace (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {A : Mat (n + 1)} (hA : HomogenizedMatrixBounds A Λ) {e : Vec (n + 1)}
    (he : euclideanNorm e = 1) (k : ℕ) :
    FiniteDimensional ℝ (classSpan ((halfSpace e).indicator '' halfSpaceHarmonicSpace A e k)) ∧
      Module.finrank ℝ (classSpan ((halfSpace e).indicator '' halfSpaceHarmonicSpace A e k)) =
        Module.finrank ℝ (Submodule.span ℝ (harmonicPolys A k)) := by
  have := finiteDimensional_harmonicPolySpace A k
  let φ := (LinearEquiv.ofEq _ _ ((classSpan_halfSpaceHarmonicSpace_eq hd hΛ hA he k).trans
    (classSpan_harmonicPolys_eq_map A e k))).trans
    (Submodule.equivMapOfInjective _ (restrictMap_injective he) (harmonicPolySpace A k)).symm
  exact ⟨LinearEquiv.finiteDimensional φ.symm, by rw [φ.finrank_eq, finrank_span_harmonicPolys_eq]⟩

/-- The count of (3.150) for `Ā_k(H_e)`, for `A` positive definite (as `homogenizedMatrix P`,
`posDef_homogenizedMatrix`): `C(d+k−1, k) + C(d+k−2, k−1)` for `k ⩾ 1`, and `1` for `k = 0`. -/
theorem finrank_classSpan_halfSpaceHarmonicSpace_eq (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    {A : Mat (n + 1)} (hA : HomogenizedMatrixBounds A Λ) (hApd : A.PosDef) {e : Vec (n + 1)}
    (he : euclideanNorm e = 1) (k : ℕ) :
    Module.finrank ℝ (classSpan ((halfSpace e).indicator '' halfSpaceHarmonicSpace A e k)) =
      if k = 0 then 1 else (n + 1 + k - 1).choose k + (n + 1 + k - 2).choose (k - 1) := by
  rw [(finrank_classSpan_halfSpaceHarmonicSpace hd hΛ hA he k).2]
  exact finrank_span_harmonicPolys hApd (Nat.succ_pos n) k

end HalfSpace338

end QSH
