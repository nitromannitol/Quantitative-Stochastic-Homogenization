import QuantitativeStochasticHomogenization.Ch11.Sec02.MaximizerExistence

/-!
# Second-order expansion and differentiability of `μ*(U, ·)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.2, Lemma 11.2, Steps 4 and 5 of the proof, (11.20), (11.27) and (11.29).

* `Lagrangian.IsMaximizer.muStar_sub_sub_dot_bounds`: the second-order expansion (11.29) of
  `μ*(U, ·)` at `q`, with the linear term `(q' - q) · ⨍_U ∇u(·, U, q)`. The gradients of two
  maximizers satisfy `|q' - q|² ≤ Λ² ⨍_U |∇u' - ∇u|²` (by the first variation (11.22) tested
  against the affine function `(q' - q) · x`, and the Lipschitz bound (11.7)); the quadratic
  response (11.24) at each of the two maximizers then bounds the left side.
* `Lagrangian.differentiable_muStar` and `Lagrangian.IsMaximizer.gradient_muStar`: (11.27),
  `μ*(U, ·)` is differentiable with `D_q μ*(U, q) = ⨍_U ∇u(·, U, q)`, a consequence of (11.29).
* `Lagrangian.muStar_midpoint_bounds`: (11.20), the two-sided midpoint bound for `μ*(U, ·)`, from
  (11.29) at the midpoint towards each of the two points.
-/

open MeasureTheory

noncomputable section

namespace QSH

namespace Lagrangian

variable {d : ℕ} {Λ K : ℝ}

/-! ## Elementary lemmas -/

private theorem euclideanSq_le_card_mul_norm_sq_ms (x : Vec d) :
    euclideanSq x ≤ d * ‖x‖ ^ 2 := by
  calc euclideanSq x = ∑ i, x i * x i := rfl
    _ ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at this
        nlinarith [abs_mul_abs_self (x i), abs_nonneg (x i)]
    _ = d * ‖x‖ ^ 2 := by simp

private theorem euclideanSq_smul_ms (t : ℝ) (x : Vec d) :
    euclideanSq (t • x) = t ^ 2 * euclideanSq x := by
  simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem dot_add_left_ms (x y z : Vec d) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem dot_sub_left_ms (x y z : Vec d) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- `x · y ≤ ½ |x|² + ½ |y|²`. -/
private theorem dot_le_half_add_ms (x y : Vec d) :
    dot x y ≤ 1 / 2 * euclideanSq x + 1 / 2 * euclideanSq y := by
  have h : 0 ≤ euclideanSq (x - y) := euclideanSq_nonneg _
  have e : euclideanSq (x - y) = euclideanSq x - 2 * dot x y + euclideanSq y := by
    simp only [euclideanSq, dot, Pi.sub_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  linarith

/-- `Λ ≥ 1` as soon as `d ≥ 1`, by (11.10). -/
private theorem one_le_of_pos_ms (L : Lagrangian d Λ K) (hd : 0 < d) : 1 ≤ Λ := by
  have h1 := L.quarter_le_midpoint (unitVector ⟨0, hd⟩) 0 0
  have h2 := L.midpoint_le (unitVector ⟨0, hd⟩) 0 0
  have e : euclideanSq (unitVector (⟨0, hd⟩ : Fin d) - 0) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  rw [e] at h1 h2
  linarith

private theorem euclideanNorm_sq_ms (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x :=
  Real.sq_sqrt (euclideanSq_nonneg x)

private theorem integrable_dot_ms {μ : Measure (Vec d)} {F G : Vec d → Vec d}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) : Integrable (fun x => dot (F x) (G x)) μ := by
  simp only [dot]
  exact integrable_finsetSum _ fun i _ => (MemLp.eval hF i).integrable_mul (MemLp.eval hG i)

/-- `⨍_U e · F = e · ⨍_U F` for a constant vector `e`. -/
private theorem setAverage_dot_ms {U : Set (Vec d)} (hU : volume U ≠ ⊤) (e : Vec d)
    {F : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict U)) :
    ⨍ x in U, dot e (F x) ∂volume = dot e (fun i => ⨍ x in U, F x i ∂volume) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  simp only [setAverage_eq, smul_eq_mul, dot]
  rw [integral_finsetSum _ fun i _ => ((MemLp.eval hF i).integrable one_le_two).const_mul (e i)]
  simp only [Finset.mul_sum, integral_const_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The average of a pointwise inequality. -/
private theorem setAverage_le_ms {U : Set (Vec d)} {f k : Vec d → ℝ}
    (hf : Integrable f (volume.restrict U)) (hk : Integrable k (volume.restrict U))
    (h : ∀ x, f x ≤ k x) : ⨍ x in U, f x ∂volume ≤ ⨍ x in U, k x ∂volume := by
  simp only [setAverage_eq, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono hf hk h) (inv_nonneg.mpr measureReal_nonneg)

/-- The average of a difference. -/
private theorem setAverage_sub_ms {U : Set (Vec d)} {f k : Vec d → ℝ}
    (hf : Integrable f (volume.restrict U)) (hk : Integrable k (volume.restrict U)) :
    ⨍ x in U, (f x - k x) ∂volume = ⨍ x in U, f x ∂volume - ⨍ x in U, k x ∂volume := by
  simp only [setAverage_eq, smul_eq_mul]
  rw [integral_sub hf hk, mul_sub]

/-- The average of a sum. -/
private theorem setAverage_add_ms {U : Set (Vec d)} {f k : Vec d → ℝ}
    (hf : Integrable f (volume.restrict U)) (hk : Integrable k (volume.restrict U)) :
    ⨍ x in U, (f x + k x) ∂volume = ⨍ x in U, f x ∂volume + ⨍ x in U, k x ∂volume := by
  simp only [setAverage_eq, smul_eq_mul]
  rw [integral_add hf hk, mul_add]

/-- The average of `c + c' f`. -/
private theorem setAverage_const_add_mul_ms {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hU : volume U ≠ ⊤) (c c' : ℝ) {f : Vec d → ℝ} (hf : Integrable f (volume.restrict U)) :
    ⨍ x in U, (c + c' * f x) ∂volume = c + c' * ⨍ x in U, f x ∂volume := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  rw [setAverage_add_ms (integrable_const c) (hf.const_mul c'), setAverage_const hU0 hU]
  simp only [setAverage_eq, smul_eq_mul, integral_const_mul]
  ring

/-- Changing `q` to `q'` in the functional of (11.17) adds `(q' - q) · ⨍_U G`. -/
private theorem average_functional_shift_ms (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) (q q' : Vec d) {G : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict U)) :
    ⨍ x in U, (-L.toFun (G x) x + dot q' (G x)) ∂volume =
      ⨍ x in U, (-L.toFun (G x) x + dot q (G x)) ∂volume +
        dot (q' - q) (fun i => ⨍ x in U, G x i ∂volume) := by
  have i1 := (L.integrable_toFun_comp hU hG).neg
  have i2 := integrable_dot_comp hU q hG
  have i3 := integrable_dot_comp hU (q' - q) hG
  have e : ∀ x, -L.toFun (G x) x + dot q' (G x) =
      (-L.toFun (G x) x + dot q (G x)) + dot (q' - q) (G x) := fun x => by
    rw [dot_sub_left_ms]; ring
  simp only [e]
  rw [setAverage_add_ms (f := fun x => -L.toFun (G x) x + dot q (G x)) (i1.add i2) i3,
    setAverage_dot_ms hU _ hG]

/-- The Lipschitz bound (11.7), averaged: `|q' - q|² ≤ Λ² ⨍_U |∇u' - ∇u|²` for two maximizers. -/
private theorem euclideanSq_le_setAverage_ms {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {q q' : Vec d}
    {u u' : Vec d → ℝ} {g g' : Vec d → Vec d} (hu : L.IsMaximizer U q u g)
    (hu' : L.IsMaximizer U q' u' g') :
    euclideanSq (q' - q) ≤ Λ ^ 2 * ⨍ x in U, euclideanSq (g' x - g x) ∂volume := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hg : MemLp g 2 (volume.restrict U) := hu.1.2.1
  have hg' : MemLp g' 2 (volume.restrict U) := hu'.1.2.1
  have hA := L.memLp_flux_comp hUt hg
  have hA' := L.memLp_flux_comp hUt hg'
  have hc : MemLp (fun _ : Vec d => q' - q) 2 (volume.restrict U) := memLp_const _
  have hconst : (fun i => ⨍ _x in U, (q' - q) i ∂volume) = q' - q :=
    funext fun i => setAverage_const hU0 hUt _
  have v1 := hu.setAverage_dot_flux_eq hUb hU0 (H1.linear hUb (q' - q))
  have v2 := hu'.setAverage_dot_flux_eq hUb hU0 (H1.linear hUb (q' - q))
  simp only [hconst] at v1 v2
  have iD := integrable_dot_ms hc hA
  have iD' := integrable_dot_ms hc hA'
  have key : ⨍ x in U, dot (q' - q) (L.flux (g' x) x - L.flux (g x) x) ∂volume =
      euclideanSq (q' - q) := by
    simp only [dot_sub_right_eq]
    rw [setAverage_sub_ms iD' iD, v1, v2, ← dot_sub_left_ms]
    rfl
  have hS := integrable_euclideanSq_of_memLp (hg'.sub hg)
  have hle : ⨍ x in U, dot (q' - q) (L.flux (g' x) x - L.flux (g x) x) ∂volume ≤
      ⨍ x in U, (1 / 2 * euclideanSq (q' - q) + Λ ^ 2 / 2 * euclideanSq (g' x - g x)) ∂volume := by
    refine setAverage_le_ms (integrable_dot_ms hc (hA'.sub hA))
      ((integrable_const _).add (hS.const_mul _)) fun x => ?_
    refine (dot_le_half_add_ms _ _).trans ?_
    have h1 := L.euclideanNorm_flux_sub_le (g' x) (g x) x
    have h2 : euclideanSq (L.flux (g' x) x - L.flux (g x) x) ≤
        Λ ^ 2 * euclideanSq (g' x - g x) := by
      have := pow_le_pow_left₀ (euclideanNorm_nonneg _) h1 2
      rw [mul_pow] at this
      rwa [← euclideanNorm_sq_ms, ← euclideanNorm_sq_ms]
    linarith
  rw [key, setAverage_const_add_mul_ms (f := fun x => euclideanSq (g' x - g x)) hU0 hUt _ _
    hS] at hle
  linarith

/-! ## The expansion (11.29) -/

/-- **The second-order expansion (11.29) of `μ*(U, ·)`** at `q`:
`|q' - q|² / (2Λ²) ≤ μ*(U, q') - μ*(U, q) - (q' - q) · ⨍_U ∇u(·, U, q) ≤ ½ |q' - q|²`. -/
theorem IsMaximizer.muStar_sub_sub_dot_bounds {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty)
    {q : Vec d} {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : L.IsMaximizer U q u g) (q' : Vec d) :
    1 / (2 * Λ ^ 2) * euclideanSq (q' - q) ≤
        L.muStar U q' - L.muStar U q - dot (q' - q) (fun i => ⨍ x in U, g x i ∂volume) ∧
      L.muStar U q' - L.muStar U q - dot (q' - q) (fun i => ⨍ x in U, g x i ∂volume) ≤
        (1 / 2 : ℝ) * euclideanSq (q' - q) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : q' = q := Subsingleton.elim _ _
    simp [euclideanSq, dot]
  have hΛ := one_le_of_pos_ms L hd
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUo.measure_pos volume hne).ne'
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  obtain ⟨u', g', hu'⟩ := exists_isMaximizer L hUo hUb hUc hne q'
  have hg : MemLp g 2 (volume.restrict U) := hu.1.2.1
  have hg' : MemLp g' 2 (volume.restrict U) := hu'.1.2.1
  have hbd := euclideanSq_le_setAverage_ms hUb hU0 hu hu'
  have hsub : ⨍ x in U, euclideanSq (g x - g' x) ∂volume =
      ⨍ x in U, euclideanSq (g' x - g x) ∂volume := by
    congr 1
    funext x
    exact euclideanSq_sub_comm _ _
  have lowResp := (hu'.quadraticResponse hUb hU0 hu.1).1
  have upResp := (hu.quadraticResponse hUb hU0 hu'.1).1
  rw [hsub, average_functional_shift_ms L hUt q q' hg, hu.2] at lowResp
  have hq' : L.muStar U q' = ⨍ x in U, (-L.toFun (g' x) x + dot q (g' x)) ∂volume +
      dot (q' - q) (fun i => ⨍ x in U, g' x i ∂volume) := by
    rw [← average_functional_shift_ms L hUt q q' hg', hu'.2]
  have hdot : dot (q' - q) (fun i => ⨍ x in U, g' x i ∂volume) -
      dot (q' - q) (fun i => ⨍ x in U, g x i ∂volume) ≤
      1 / 2 * euclideanSq (q' - q) + 1 / 2 * ⨍ x in U, euclideanSq (g' x - g x) ∂volume := by
    rw [← setAverage_dot_ms hUt _ hg', ← setAverage_dot_ms hUt _ hg,
      ← setAverage_sub_ms (integrable_dot_comp hUt _ hg') (integrable_dot_comp hUt _ hg),
      ← setAverage_const_add_mul_ms (f := fun x => euclideanSq (g' x - g x)) hU0 hUt _ _
        (integrable_euclideanSq_of_memLp (hg'.sub hg))]
    refine setAverage_le_ms ((integrable_dot_comp hUt _ hg').sub (integrable_dot_comp hUt _ hg))
      ((integrable_const _).add ((integrable_euclideanSq_of_memLp (hg'.sub hg)).const_mul _))
      fun x => ?_
    have := dot_le_half_add_ms (q' - q) (g' x - g x)
    rwa [dot_sub_right_eq] at this
  have hΛ2 : 0 < Λ ^ 2 := by positivity
  constructor
  · have h1 : 1 / (2 * Λ ^ 2) * euclideanSq (q' - q) ≤
        1 / (2 * Λ ^ 2) * (Λ ^ 2 * ⨍ x in U, euclideanSq (g' x - g x) ∂volume) :=
      mul_le_mul_of_nonneg_left hbd (by positivity)
    have h2 : 1 / (2 * Λ ^ 2) * (Λ ^ 2 * ⨍ x in U, euclideanSq (g' x - g x) ∂volume) =
        1 / 2 * ⨍ x in U, euclideanSq (g' x - g x) ∂volume := by
      field_simp
    linarith
  · linarith

/-! ## Differentiability (11.27) -/

/-- The derivative of `μ*(U, ·)` at `q`, as a continuous linear map. -/
private theorem hasFDerivAt_muStar {L : Lagrangian d Λ K} {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) {q : Vec d}
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : L.IsMaximizer U q u g) :
    HasFDerivAt (L.muStar U)
      (∑ i, (⨍ x in U, g x i ∂volume) • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)) q := by
  set G : Vec d := fun i => ⨍ x in U, g x i ∂volume with hG
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  set C : ℝ := d / 2 with hC
  have hC0 : 0 ≤ C := by positivity
  have hM : 0 < C + 1 := by linarith
  have hball : Metric.ball (0 : Vec d) (c / (C + 1)) ∈ nhds (0 : Vec d) :=
    Metric.ball_mem_nhds _ (div_pos hc hM)
  filter_upwards [hball] with h hh
  rw [mem_ball_zero_iff] at hh
  obtain ⟨b1, b2⟩ := hu.muStar_sub_sub_dot_bounds hUo hUb hUc hne (q + h)
  rw [add_sub_cancel_left] at b1 b2
  have hl : (∑ i, (⨍ x in U, g x i ∂volume) •
      (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)) h = dot h G := by
    simp only [sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, dot, hG]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hb1 : 0 ≤ 1 / (2 * Λ ^ 2) * euclideanSq h := by
    have := euclideanSq_nonneg h
    positivity
  rw [hl, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have hs := euclideanSq_le_card_mul_norm_sq_ms h
  have hn := norm_nonneg h
  have hq : (1 / 2 : ℝ) * euclideanSq h ≤ C * ‖h‖ ^ 2 := by
    calc (1 / 2 : ℝ) * euclideanSq h ≤ 1 / 2 * (d * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = C * ‖h‖ ^ 2 := by rw [hC]; ring
  have hlt : ‖h‖ * (C + 1) ≤ c := by
    have := mul_lt_mul_of_pos_right hh hM
    rw [div_mul_cancel₀ _ hM.ne'] at this
    exact this.le
  have : C * ‖h‖ ^ 2 ≤ c * ‖h‖ := by
    nlinarith [mul_nonneg hn hn, mul_nonneg hC0 hn, mul_nonneg hn (mul_nonneg hn hn)]
  linarith

/-- **Differentiability (11.27)**: `μ*(U, ·)` is differentiable. -/
theorem differentiable_muStar (L : Lagrangian d Λ K) {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) :
    Differentiable ℝ (L.muStar U) := fun q => by
  obtain ⟨u, g, hu⟩ := exists_isMaximizer L hUo hUb hUc hne q
  exact (hasFDerivAt_muStar hUo hUb hUc hne hu).differentiableAt

/-- **The gradient of `μ*(U, ·)` (11.27)**: `D_q μ*(U, q) = ⨍_U ∇u(·, U, q)`. -/
theorem IsMaximizer.gradient_muStar {L : Lagrangian d Λ K} {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) {q : Vec d}
    {u : Vec d → ℝ} {g : Vec d → Vec d} (hu : L.IsMaximizer U q u g) :
    gradient (L.muStar U) q = fun i => ⨍ x in U, g x i ∂volume := by
  funext i
  simp only [gradient, coordinateDerivative]
  rw [(hasFDerivAt_muStar hUo hUb hUc hne hu).fderiv]
  simp [unitVector, Pi.single_apply]

/-! ## The midpoint bounds (11.20) -/

/-- **Uniform convexity and `C^{1,1}` of `μ*(U, ·)` (11.20)**. -/
theorem muStar_midpoint_bounds (L : Lagrangian d Λ K) {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) (q₁ q₂ : Vec d) :
    1 / (4 * Λ ^ 2) * euclideanSq (q₁ - q₂) ≤
        L.muStar U q₁ + L.muStar U q₂ - 2 * L.muStar U ((1 / 2 : ℝ) • (q₁ + q₂)) ∧
      L.muStar U q₁ + L.muStar U q₂ - 2 * L.muStar U ((1 / 2 : ℝ) • (q₁ + q₂)) ≤
        (1 / 4 : ℝ) * euclideanSq (q₁ - q₂) := by
  obtain ⟨u, g, hu⟩ := exists_isMaximizer L hUo hUb hUc hne ((1 / 2 : ℝ) • (q₁ + q₂))
  obtain ⟨a1, a2⟩ := hu.muStar_sub_sub_dot_bounds hUo hUb hUc hne q₁
  obtain ⟨b1, b2⟩ := hu.muStar_sub_sub_dot_bounds hUo hUb hUc hne q₂
  set m : Vec d := (1 / 2 : ℝ) • (q₁ + q₂) with hm
  set G : Vec d := fun i => ⨍ x in U, g x i ∂volume with hG
  have e0 : (q₁ - m) + (q₂ - m) = 0 := by
    ext i
    simp only [hm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have e1 : dot (q₁ - m) G + dot (q₂ - m) G = 0 := by
    rw [← dot_add_left_ms, e0]
    simp [dot]
  have s1 : euclideanSq (q₁ - m) = 1 / 4 * euclideanSq (q₁ - q₂) := by
    have : q₁ - m = (1 / 2 : ℝ) • (q₁ - q₂) := by
      ext i
      simp only [hm, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [this, euclideanSq_smul_ms]
    ring
  have s2 : euclideanSq (q₂ - m) = 1 / 4 * euclideanSq (q₁ - q₂) := by
    have : q₂ - m = (-(1 / 2 : ℝ)) • (q₁ - q₂) := by
      ext i
      simp only [hm, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [this, euclideanSq_smul_ms]
    ring
  rw [s1] at a1 a2
  rw [s2] at b1 b2
  have e2 : 1 / (4 * Λ ^ 2) * euclideanSq (q₁ - q₂) =
      1 / (2 * Λ ^ 2) * (1 / 4 * euclideanSq (q₁ - q₂)) +
        1 / (2 * Λ ^ 2) * (1 / 4 * euclideanSq (q₁ - q₂)) := by
    by_cases hΛ : Λ = 0
    · simp [hΛ]
    · field_simp
      ring
  constructor
  · linarith
  · linarith

end Lagrangian

end QSH
