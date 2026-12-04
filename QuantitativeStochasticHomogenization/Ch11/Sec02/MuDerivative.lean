import QuantitativeStochasticHomogenization.Ch11.Sec02.MinimizerSolution

/-!
# Second-order expansion and differentiability of `μ(U, ·)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.2, Lemma 11.2, Steps 3 and 5 of the proof, (11.19), (11.26) and (11.28).

* `Lagrangian.IsMinimizer.mu_sub_sub_dot_bounds`: the second-order expansion (11.28) of
  `μ(U, ·)` at `p`, with the linear term `(p' - p) · ⨍_U D_pL(∇v(·, U, p), ·)`. The gradients of
  two minimizers satisfy `⨍_U |∇v' - ∇v|² ≤ Λ² |p' - p|²` (by the strong monotonicity (11.6),
  the Lipschitz bound (11.7) and the first variation (11.23) tested against the difference of the
  two minimizers) and `|p' - p|² ≤ ⨍_U |∇v' - ∇v|²` (Jensen); the first-order bounds for `L`
  then bound the left side.
* `Lagrangian.differentiable_mu` and `Lagrangian.IsMinimizer.gradient_mu`: (11.26), `μ(U, ·)` is
  differentiable with `D_p μ(U, p) = ⨍_U D_pL(∇v(·, U, p), ·)`, a consequence of (11.28).
* `Lagrangian.mu_midpoint_bounds`: (11.19), the two-sided midpoint bound for `μ(U, ·)`, from
  (11.28) at the midpoint towards each of the two points.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace QSH

namespace Lagrangian

variable {d : ℕ} {Λ K : ℝ}

/-! ## Elementary lemmas -/

private theorem dot_sub_right_mu (x y z : Vec d) : dot x (y - z) = dot x y - dot x z := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem dot_comm_mu (x y : Vec d) : dot x y = dot y x := by
  simp only [dot]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem dot_add_left_mu (x y z : Vec d) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem dot_smul_left_mu (t : ℝ) (x y : Vec d) : dot (t • x) y = t * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem euclideanSq_smul_mu (t : ℝ) (x : Vec d) :
    euclideanSq (t • x) = t ^ 2 * euclideanSq x := by
  simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem euclideanSq_neg_mu (x : Vec d) : euclideanSq (-x) = euclideanSq x := by
  simp only [euclideanSq, dot, Pi.neg_apply, neg_mul_neg]

private theorem euclideanSq_le_card_mul_norm_sq (x : Vec d) :
    euclideanSq x ≤ d * ‖x‖ ^ 2 := by
  calc euclideanSq x = ∑ i, x i * x i := rfl
    _ ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at this
        nlinarith [abs_mul_abs_self (x i), abs_nonneg (x i)]
    _ = d * ‖x‖ ^ 2 := by simp

private theorem euclideanNorm_sq_mu (x : Vec d) : euclideanNorm x ^ 2 = euclideanSq x :=
  Real.sq_sqrt (euclideanSq_nonneg x)

private theorem dot_le_euclideanNorm_mul_mu (x y : Vec d) :
    dot x y ≤ euclideanNorm x * euclideanNorm y := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y
  simpa only [euclideanNorm, euclideanSq, dot, sq] using h

private theorem integrable_dot_mu {μ : Measure (Vec d)} {F G : Vec d → Vec d}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) : Integrable (fun x => dot (F x) (G x)) μ := by
  simp only [dot]
  exact integrable_finsetSum _ fun i _ => (MemLp.eval hF i).integrable_mul (MemLp.eval hG i)

/-- The integral of `e · F` against a constant vector `e` is `e` dotted with the integrals of the
components of `F`. -/
private theorem integral_dot_const_mu {U : Set (Vec d)} (hU : volume U ≠ ⊤) (e : Vec d)
    {F : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict U)) :
    ∫ x in U, dot e (F x) = dot e (fun i => ∫ x in U, F x i) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  simp only [dot]
  rw [integral_finsetSum _ fun i _ => ((MemLp.eval hF i).integrable one_le_two).const_mul _]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-- The average of `e · F` against a constant vector `e`. -/
private theorem setAverage_dot_const_mu {U : Set (Vec d)} (hU : volume U ≠ ⊤) (e : Vec d)
    {F : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict U)) :
    dot e (fun i => ⨍ x in U, F x i ∂volume) =
      (volume.real U)⁻¹ * ∫ x in U, dot e (F x) := by
  rw [integral_dot_const_mu hU e hF]
  simp only [dot, setAverage_eq, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `Λ ≥ 0` as soon as `d ≥ 1`, by (11.10). -/
private theorem zero_le_of_pos (L : Lagrangian d Λ K) (hd : 0 < d) : 0 ≤ Λ := by
  have h1 := L.quarter_le_midpoint (unitVector ⟨0, hd⟩) 0 0
  have h2 := L.midpoint_le (unitVector ⟨0, hd⟩) 0 0
  have e : euclideanSq (unitVector (⟨0, hd⟩ : Fin d) - 0) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  rw [e] at h1 h2
  linarith

/-- The first-order bounds of `L`, integrated over `U` along two `L²` fields `G` and `G'`. -/
private theorem integral_tangent_mu (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) {G G' : Vec d → Vec d} (hG : MemLp G 2 (volume.restrict U))
    (hG' : MemLp G' 2 (volume.restrict U)) :
    ((∫ x in U, L.toFun (G x) x) + (∫ x in U, dot (L.flux (G x) x) (G' x - G x)) +
        (1 / 2 : ℝ) * ∫ x in U, euclideanSq (G' x - G x) ≤ ∫ x in U, L.toFun (G' x) x) ∧
      (∫ x in U, L.toFun (G' x) x ≤ (∫ x in U, L.toFun (G x) x) +
        (∫ x in U, dot (L.flux (G x) x) (G' x - G x)) +
        Λ / 2 * ∫ x in U, euclideanSq (G' x - G x)) := by
  have hf := L.memLp_flux_comp hU hG
  have i1 := L.integrable_toFun_comp hU hG
  have i2 := L.integrable_toFun_comp hU hG'
  have i3 : Integrable (fun x => dot (L.flux (G x) x) (G' x - G x)) (volume.restrict U) :=
    integrable_dot_mu hf (hG'.sub hG)
  have i4 : Integrable (fun x => euclideanSq (G' x - G x)) (volume.restrict U) :=
    integrable_euclideanSq_of_memLp (hG'.sub hG)
  have i13 : Integrable (fun x => L.toFun (G x) x + dot (L.flux (G x) x) (G' x - G x))
      (volume.restrict U) := i1.add i3
  have iA : Integrable (fun x => L.toFun (G x) x + dot (L.flux (G x) x) (G' x - G x) +
      (1 / 2 : ℝ) * euclideanSq (G' x - G x)) (volume.restrict U) := i13.add (i4.const_mul _)
  have iB : Integrable (fun x => L.toFun (G x) x + dot (L.flux (G x) x) (G' x - G x) +
      Λ / 2 * euclideanSq (G' x - G x)) (volume.restrict U) := i13.add (i4.const_mul _)
  constructor
  · have h := integral_mono iA i2 fun x => L.add_dot_flux_add_le (G x) (G' x) x
    rwa [integral_add i13 (i4.const_mul _), integral_add i1 i3, integral_const_mul] at h
  · have h := integral_mono i2 iB fun x => L.le_add_dot_flux_add (G x) (G' x) x
    rwa [integral_add i13 (i4.const_mul _), integral_add i1 i3, integral_const_mul] at h

/-- The pointwise estimate behind `⨍ |g' - g|² ≤ Λ² |p' - p|²`. -/
private theorem pointwise_mu (L : Lagrangian d Λ K) (g g' e : Vec d) (x : Vec d) :
    euclideanSq (g' - g) ≤ dot (g' - g - e) (L.flux g' x - L.flux g x) +
      (1 / 2 : ℝ) * euclideanSq (g' - g) + Λ ^ 2 / 2 * euclideanSq e := by
  have h1 := L.euclideanSq_le_dot_flux_sub g' g x
  have h2 := L.euclideanNorm_flux_sub_le g' g x
  have h3 := dot_le_euclideanNorm_mul_mu (L.flux g' x - L.flux g x) e
  have h4 : euclideanNorm (L.flux g' x - L.flux g x) * euclideanNorm e ≤
      Λ * euclideanNorm (g' - g) * euclideanNorm e :=
    mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
  have e1 : dot (L.flux g' x - L.flux g x) (g' - g) =
      dot (g' - g - e) (L.flux g' x - L.flux g x) + dot (L.flux g' x - L.flux g x) e := by
    simp only [dot, Pi.sub_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 := euclideanNorm_sq_mu (g' - g)
  have e3 := euclideanNorm_sq_mu e
  nlinarith [sq_nonneg (euclideanNorm (g' - g) - Λ * euclideanNorm e)]

/-- The quantities of (11.28) for two minimizers, in integral form: with `D = ∇v' - ∇v` and
`e = p' - p`, `∫_U |D|² ≤ |U| Λ² |e|²`, `|U| |e|² ≤ ∫_U |D|²` and `∫_U e · D = |U| |e|²`. -/
private theorem gradient_diff_aux (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {p p' : Vec d} {v v' : Vec d → ℝ}
    {g g' : Vec d → Vec d} (hv : L.IsMinimizer U p v g) (hv' : L.IsMinimizer U p' v' g') :
    volume.real U * euclideanSq (p' - p) ≤ ∫ x in U, euclideanSq (g' x - g x) ∧
      ∫ x in U, euclideanSq (g' x - g x) ≤ volume.real U * (Λ ^ 2 * euclideanSq (p' - p)) ∧
      ∫ x in U, dot (p' - p) (L.flux (g x) x) = ∫ x in U, dot (g' x - g x) (L.flux (g x) x) := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hg : MemLp g 2 (volume.restrict U) := (hv.h1 hUb).2.1
  have hg' : MemLp g' 2 (volume.restrict U) := (hv'.h1 hUb).2.1
  have hw := hv'.1.sub hv.1
  have hh : MemLp (fun x => g' x - p' - (g x - p)) 2 (volume.restrict U) := hw.2.1
  have hD : MemLp (fun x => g' x - g x) 2 (volume.restrict U) := hg'.sub hg
  have hA := L.memLp_flux_comp hUt hg
  have hA' := L.memLp_flux_comp hUt hg'
  have fv := hv.integral_dot_flux_eq_zero hUb hU0 hw
  have fv' := hv'.integral_dot_flux_eq_zero hUb hU0 hw
  have mean : ∀ i, ∫ x in U, (g' x - g x) i = volume.real U * (p' - p) i := by
    intro i
    have h0 := setIntegral_eq_zero_of_H01 hUt hw i
    have e : ∀ x, (g' x - p' - (g x - p)) i = (g' x - g x) i - (p' - p) i := fun x => by
      simp only [Pi.sub_apply]; ring
    simp only [e] at h0
    rw [integral_sub ((MemLp.eval hD i).integrable one_le_two) (integrable_const _)] at h0
    rw [setIntegral_const, smul_eq_mul] at h0
    linarith
  have hconst : ∫ x in U, dot (p' - p) (g' x - g x) = volume.real U * euclideanSq (p' - p) := by
    rw [integral_dot_const_mu hUt _ hD]
    simp only [mean, dot, euclideanSq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hJ : 0 ≤ ∫ x in U, euclideanSq (g' x - g x - (p' - p)) :=
    integral_nonneg fun x => euclideanSq_nonneg _
  have iS := integrable_euclideanSq_of_memLp hD
  have iE : Integrable (fun x => dot (p' - p) (g' x - g x)) (volume.restrict U) :=
    integrable_dot_mu (memLp_const _) hD
  have expand : ∀ x, euclideanSq (g' x - g x - (p' - p)) = euclideanSq (g' x - g x) -
      2 * dot (p' - p) (g' x - g x) + euclideanSq (p' - p) := fun x => by
    simp only [euclideanSq, dot, Pi.sub_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hJe : ∫ x in U, euclideanSq (g' x - g x - (p' - p)) =
      (∫ x in U, euclideanSq (g' x - g x)) - 2 * (volume.real U * euclideanSq (p' - p)) +
        volume.real U * euclideanSq (p' - p) := by
    simp only [expand]
    have i1 : Integrable (fun x => euclideanSq (g' x - g x) - 2 * dot (p' - p) (g' x - g x))
        (volume.restrict U) := iS.sub (iE.const_mul 2)
    rw [integral_add i1 (integrable_const _), integral_sub iS (iE.const_mul 2),
      integral_const_mul, hconst, setIntegral_const, smul_eq_mul]
  -- the bound by `Λ² |e|²`
  have hE : ∫ x in U, dot (g' x - p' - (g x - p)) (L.flux (g' x) x - L.flux (g x) x) = 0 := by
    have e : ∀ x, dot (g' x - p' - (g x - p)) (L.flux (g' x) x - L.flux (g x) x) =
        dot (g' x - p' - (g x - p)) (L.flux (g' x) x) -
          dot (g' x - p' - (g x - p)) (L.flux (g x) x) := fun x => dot_sub_right_mu _ _ _
    simp only [e]
    rw [integral_sub (integrable_dot_mu hh hA') (integrable_dot_mu hh hA), fv, fv', sub_zero]
  have hpt : ∫ x in U, euclideanSq (g' x - g x) ≤
      ∫ x in U, (dot (g' x - p' - (g x - p)) (L.flux (g' x) x - L.flux (g x) x) +
        (1 / 2 : ℝ) * euclideanSq (g' x - g x) + Λ ^ 2 / 2 * euclideanSq (p' - p)) := by
    refine integral_mono iS ?_ fun x => ?_
    · exact ((integrable_dot_mu hh (hA'.sub hA)).add (iS.const_mul _)).add (integrable_const _)
    · have := pointwise_mu L (g x) (g' x) (p' - p) x
      have e : g' x - p' - (g x - p) = g' x - g x - (p' - p) := by abel
      rw [e]
      exact this
  have hpt' : ∫ x in U, (dot (g' x - p' - (g x - p)) (L.flux (g' x) x - L.flux (g x) x) +
        (1 / 2 : ℝ) * euclideanSq (g' x - g x) + Λ ^ 2 / 2 * euclideanSq (p' - p)) =
      (1 / 2 : ℝ) * (∫ x in U, euclideanSq (g' x - g x)) +
        volume.real U * (Λ ^ 2 / 2 * euclideanSq (p' - p)) := by
    have ih : Integrable (fun x => dot (g' x - p' - (g x - p))
        (L.flux (g' x) x - L.flux (g x) x)) (volume.restrict U) :=
      integrable_dot_mu hh (hA'.sub hA)
    have i1 : Integrable (fun x => dot (g' x - p' - (g x - p))
        (L.flux (g' x) x - L.flux (g x) x) + (1 / 2 : ℝ) * euclideanSq (g' x - g x))
        (volume.restrict U) := ih.add (iS.const_mul _)
    rw [integral_add i1 (integrable_const _), integral_add ih (iS.const_mul _),
      integral_const_mul, hE, setIntegral_const, smul_eq_mul]
    rw [zero_add]
  -- the first variation of `v` against the difference of the minimizers
  have hFV : ∫ x in U, dot (g' x - p' - (g x - p)) (L.flux (g x) x) = 0 := fv
  have hFV' : ∫ x in U, dot (g' x - g x) (L.flux (g x) x) =
      ∫ x in U, dot (p' - p) (L.flux (g x) x) := by
    have e : ∀ x, dot (g' x - p' - (g x - p)) (L.flux (g x) x) =
        dot (g' x - g x) (L.flux (g x) x) - dot (p' - p) (L.flux (g x) x) := fun x => by
      have : g' x - p' - (g x - p) = (g' x - g x) - (p' - p) := by abel
      rw [this, dot_comm_mu, dot_sub_right_mu, dot_comm_mu (L.flux (g x) x),
        dot_comm_mu (L.flux (g x) x)]
    simp only [e] at hFV
    rw [integral_sub (integrable_dot_mu hD hA) (integrable_dot_mu (memLp_const _) hA)] at hFV
    linarith
  refine ⟨?_, ?_, hFV'.symm⟩
  · rw [hJe] at hJ
    linarith
  · have hS2 : ∫ x in U, euclideanSq (g' x - g x) ≤
        (1 / 2 : ℝ) * (∫ x in U, euclideanSq (g' x - g x)) +
          volume.real U * (Λ ^ 2 / 2 * euclideanSq (p' - p)) := hpt.trans_eq hpt'
    have e : volume.real U * (Λ ^ 2 / 2 * euclideanSq (p' - p)) =
        volume.real U * (Λ ^ 2 * euclideanSq (p' - p)) / 2 := by ring
    linarith

/-! ## The expansion (11.28) -/

/-- **The second-order expansion (11.28) of `μ(U, ·)`** at `p`:
`½ |p' - p|² ≤ μ(U, p') - μ(U, p) - (p' - p) · ⨍_U D_pL(∇v(·, U, p), ·) ≤ (Λ³/2) |p' - p|²`. -/
theorem IsMinimizer.mu_sub_sub_dot_bounds {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {p : Vec d} {v : Vec d → ℝ}
    {g : Vec d → Vec d} (hv : L.IsMinimizer U p v g) (p' : Vec d) :
    (1 / 2 : ℝ) * euclideanSq (p' - p) ≤
        L.mu U p' - L.mu U p - dot (p' - p) (fun i => ⨍ x in U, L.flux (g x) x i ∂volume) ∧
      L.mu U p' - L.mu U p - dot (p' - p) (fun i => ⨍ x in U, L.flux (g x) x i ∂volume) ≤
        Λ ^ 3 / 2 * euclideanSq (p' - p) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : p' = p := Subsingleton.elim _ _
    simp [euclideanSq, dot]
  have hΛ := zero_le_of_pos L hd
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  obtain ⟨v', g', hv'⟩ := exists_isMinimizer L hUb hU0 p'
  obtain ⟨h1, h2, h3⟩ := gradient_diff_aux L hUb hU0 hv hv'
  have hg : MemLp g 2 (volume.restrict U) := (hv.h1 hUb).2.1
  have hg' : MemLp g' 2 (volume.restrict U) := (hv'.h1 hUb).2.1
  have hA := L.memLp_flux_comp hUt hg
  obtain ⟨t1, t2⟩ := integral_tangent_mu L hUt hg hg'
  have hdot := setAverage_dot_const_mu hUt (p' - p) hA
  have hDA : ∫ x in U, dot (L.flux (g x) x) (g' x - g x) =
      ∫ x in U, dot (p' - p) (L.flux (g x) x) := by
    rw [h3]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => dot_comm_mu _ _)
  have e1 : ∫ x in U, L.toFun (g x) x = volume.real U * L.mu U p := by
    have h := hv.2
    rw [setAverage_eq, smul_eq_mul] at h
    rw [← h, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
  have e2 : ∫ x in U, L.toFun (g' x) x = volume.real U * L.mu U p' := by
    have h := hv'.2
    rw [setAverage_eq, smul_eq_mul] at h
    rw [← h, ← mul_assoc, mul_inv_cancel₀ hV.ne', one_mul]
  have hVT : volume.real U * (L.mu U p' - L.mu U p -
      dot (p' - p) (fun i => ⨍ x in U, L.flux (g x) x i ∂volume)) =
      (∫ x in U, L.toFun (g' x) x) - (∫ x in U, L.toFun (g x) x) -
        ∫ x in U, dot (p' - p) (L.flux (g x) x) := by
    rw [hdot, e1, e2, mul_sub, mul_sub, mul_inv_cancel_left₀ hV.ne']
  constructor
  · refine le_of_mul_le_mul_left ?_ hV
    rw [hVT]
    linarith
  · refine le_of_mul_le_mul_left ?_ hV
    rw [hVT]
    have h4 := mul_le_mul_of_nonneg_left h2 (div_nonneg hΛ (zero_le_two) : 0 ≤ Λ / 2)
    have e3 : volume.real U * (Λ ^ 3 / 2 * euclideanSq (p' - p)) =
        Λ / 2 * (volume.real U * (Λ ^ 2 * euclideanSq (p' - p))) := by ring
    rw [e3]
    linarith

/-! ## Differentiability (11.26) -/

/-- The derivative of `μ(U, ·)` at `p`, as a continuous linear map. -/
private theorem hasFDerivAt_mu {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {p : Vec d} {v : Vec d → ℝ}
    {g : Vec d → Vec d} (hv : L.IsMinimizer U p v g) :
    HasFDerivAt (L.mu U)
      (∑ i, (⨍ x in U, L.flux (g x) x i ∂volume) • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ))
      p := by
  set G : Vec d := fun i => ⨍ x in U, L.flux (g x) x i ∂volume with hG
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  set C : ℝ := |Λ| ^ 3 / 2 * d with hC
  have hC0 : 0 ≤ C := by positivity
  have hM : 0 < C + 1 := by linarith
  have hball : Metric.ball (0 : Vec d) (c / (C + 1)) ∈ 𝓝 (0 : Vec d) :=
    Metric.ball_mem_nhds _ (div_pos hc hM)
  filter_upwards [hball] with h hh
  rw [mem_ball_zero_iff] at hh
  obtain ⟨b1, b2⟩ := hv.mu_sub_sub_dot_bounds hUb hU0 (p + h)
  rw [add_sub_cancel_left] at b1 b2
  have hl : (∑ i, (⨍ x in U, L.flux (g x) x i ∂volume) •
      (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)) h = dot h G := by
    simp only [sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, dot, hG]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hl, Real.norm_eq_abs, abs_of_nonneg (by linarith [euclideanSq_nonneg h])]
  have hs := euclideanSq_le_card_mul_norm_sq h
  have hΛ3 : Λ ^ 3 ≤ |Λ| ^ 3 := by
    exact (le_abs_self _).trans_eq (abs_pow _ _)
  have hn := norm_nonneg h
  have hq : Λ ^ 3 / 2 * euclideanSq h ≤ C * ‖h‖ ^ 2 := by
    calc Λ ^ 3 / 2 * euclideanSq h ≤ |Λ| ^ 3 / 2 * euclideanSq h :=
          mul_le_mul_of_nonneg_right (by linarith) (euclideanSq_nonneg h)
      _ ≤ |Λ| ^ 3 / 2 * (d * ‖h‖ ^ 2) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = C * ‖h‖ ^ 2 := by rw [hC]; ring
  have hlt : ‖h‖ * (C + 1) ≤ c := by
    have := mul_lt_mul_of_pos_right hh hM
    rw [div_mul_cancel₀ _ hM.ne'] at this
    exact this.le
  have : C * ‖h‖ ^ 2 ≤ c * ‖h‖ := by
    nlinarith [mul_nonneg hn hn, mul_nonneg hC0 hn, mul_nonneg hn (mul_nonneg hn hn)]
  linarith

/-- **Differentiability (11.26)**: `μ(U, ·)` is differentiable. -/
theorem differentiable_mu (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) : Differentiable ℝ (L.mu U) := fun p => by
  obtain ⟨v, g, hv⟩ := exists_isMinimizer L hUb hU0 p
  exact (hasFDerivAt_mu hUb hU0 hv).differentiableAt

/-- **The gradient of `μ(U, ·)` (11.26)**: `D_p μ(U, p) = ⨍_U D_pL(∇v(·, U, p), ·)`. -/
theorem IsMinimizer.gradient_mu {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {p : Vec d} {v : Vec d → ℝ}
    {g : Vec d → Vec d} (hv : L.IsMinimizer U p v g) :
    gradient (L.mu U) p = fun i => ⨍ x in U, L.flux (g x) x i ∂volume := by
  funext i
  simp only [gradient, coordinateDerivative]
  rw [(hasFDerivAt_mu hUb hU0 hv).fderiv]
  simp [unitVector, Pi.single_apply]

/-! ## The midpoint bounds (11.19) -/

/-- **Uniform convexity and `C^{1,1}` of `μ(U, ·)` (11.19)**. -/
theorem mu_midpoint_bounds (L : Lagrangian d Λ K) {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) (p₁ p₂ : Vec d) :
    (1 / 4 : ℝ) * euclideanSq (p₁ - p₂) ≤
        L.mu U p₁ + L.mu U p₂ - 2 * L.mu U ((1 / 2 : ℝ) • (p₁ + p₂)) ∧
      L.mu U p₁ + L.mu U p₂ - 2 * L.mu U ((1 / 2 : ℝ) • (p₁ + p₂)) ≤
        Λ ^ 3 / 4 * euclideanSq (p₁ - p₂) := by
  obtain ⟨v, g, hv⟩ := exists_isMinimizer L hUb hU0 ((1 / 2 : ℝ) • (p₁ + p₂))
  obtain ⟨a1, a2⟩ := hv.mu_sub_sub_dot_bounds hUb hU0 p₁
  obtain ⟨b1, b2⟩ := hv.mu_sub_sub_dot_bounds hUb hU0 p₂
  set m : Vec d := (1 / 2 : ℝ) • (p₁ + p₂) with hm
  set G : Vec d := fun i => ⨍ x in U, L.flux (g x) x i ∂volume with hG
  have e0 : (p₁ - m) + (p₂ - m) = 0 := by
    ext i
    simp only [hm, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have e1 : dot (p₁ - m) G + dot (p₂ - m) G = 0 := by
    rw [← dot_add_left_mu, e0]
    simp [dot]
  have s1 : euclideanSq (p₁ - m) = 1 / 4 * euclideanSq (p₁ - p₂) := by
    have : p₁ - m = (1 / 2 : ℝ) • (p₁ - p₂) := by
      ext i
      simp only [hm, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [this, euclideanSq_smul_mu]
    ring
  have s2 : euclideanSq (p₂ - m) = 1 / 4 * euclideanSq (p₁ - p₂) := by
    have : p₂ - m = (-(1 / 2 : ℝ)) • (p₁ - p₂) := by
      ext i
      simp only [hm, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [this, euclideanSq_smul_mu]
    ring
  rw [s1] at a1 a2
  rw [s2] at b1 b2
  constructor <;> nlinarith

end Lagrangian

end QSH
