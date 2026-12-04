import QuantitativeStochasticHomogenization.Ch11.Sec03.Proposition118
import QuantitativeStochasticHomogenization.Ch11.Sec03.CoarseLagrangianScales

/-!
# Convexity and duality of the effective Lagrangian

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.3: the properties of the effective Lagrangian `L̄` and its convex dual `L̄*`
needed for Theorem 11.4. They are obtained from the corresponding properties of the coarse
Lagrangians `L̄ₙ` by letting `n → ∞`, using `L̄ₙ → L̄` and `D L̄ₙ → D L̄`.

* `effLagrangian_quadratic_bounds`: for all `p, p'`,
  `½ |p' - p|² ≤ L̄(p') - L̄(p) - (p' - p) · D L̄(p) ≤ (Λ² / 2) |p' - p|²`;
* `euclideanNorm_gradient_effLagrangian_le`: `|D L̄(p)| ≤ Λ² (|p| + 2K)`;
* `dot_sub_effLagrangian_le_effLagrangianDual`: `p · q - L̄(p) ≤ L̄*(q)`;
* `effLagrangianDual_gradient_effLagrangian`: `L̄*(D L̄(p)) = p · D L̄(p) - L̄(p)`;
* `exists_gradient_effLagrangian_eq`: every `q` is `D L̄(p)` for some `p` with
  `|p| ≤ 2 (|q| + 2 Λ² K)`.

The supremum defining `L̄*` is finite because the lower quadratic bound makes
`p ↦ p · q - L̄(p)` bounded above.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ K : ℝ}

private lemma continuous_euclideanNorm_aux' : Continuous (euclideanNorm (d := d)) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

private lemma continuous_dot_right_aux (v : Vec d) : Continuous fun q : Vec d => dot v q := by
  unfold dot
  fun_prop

private lemma continuous_dot_left_aux (v : Vec d) : Continuous fun q : Vec d => dot q v := by
  unfold dot
  fun_prop

private lemma dot_comm_aux (x y : Vec d) : dot x y = dot y x := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma dot_sub_left_aux (x y z : Vec d) : dot (x - y) z = dot x z - dot y z := by
  unfold dot
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma dot_sub_right_aux (x y z : Vec d) : dot x (y - z) = dot x y - dot x z := by
  rw [dot_comm_aux, dot_sub_left_aux, dot_comm_aux y, dot_comm_aux z]

private lemma euclideanSq_nonneg_aux' (x : Vec d) : 0 ≤ euclideanSq x :=
  show 0 ≤ ∑ i, x i * x i from Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

private lemma euclideanSq_eq_norm_sq_aux (x : Vec d) : euclideanSq x = euclideanNorm x ^ 2 :=
  (Real.sq_sqrt (euclideanSq_nonneg_aux' x)).symm

private lemma euclideanNorm_sub_le_aux (x y : Vec d) :
    euclideanNorm (x - y) ≤ euclideanNorm x + euclideanNorm y := by
  have h : ∀ z : Vec d, euclideanNorm z = ‖(WithLp.toLp 2 z : EuclideanSpace ℝ (Fin d))‖ :=
    fun z => by
      rw [EuclideanSpace.norm_eq]
      unfold euclideanNorm euclideanSq dot
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      change z i * z i = ‖z i‖ ^ 2
      rw [Real.norm_eq_abs, sq_abs, pow_two]
  rw [h, h, h]
  exact norm_sub_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y)

private lemma dot_le_quarter_add_aux (p v : Vec d) :
    dot p v ≤ euclideanSq p / 4 + euclideanSq v := by
  have h : ∀ i, p i * v i ≤ p i * p i / 4 + v i * v i := fun i => by
    nlinarith [sq_nonneg (p i / 2 - v i)]
  unfold dot euclideanSq dot
  calc ∑ i, p i * v i ≤ ∑ i, (p i * p i / 4 + v i * v i) := Finset.sum_le_sum fun i _ => h i
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_div]

private lemma abs_apply_le_euclideanNorm_aux (x : Vec d) (i : Fin d) :
    |x i| ≤ euclideanNorm x := by
  refine Real.abs_le_sqrt ?_
  exact (Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j))
    (Finset.mem_univ i)).trans_eq (by simp [euclideanSq, dot, sq])

private lemma euclideanNorm_zero_aux : euclideanNorm (0 : Vec d) = 0 := by
  simp [euclideanNorm, euclideanSq, dot]

private lemma tendsto_dot_sub_aux {f : ℕ → ℝ} {g : ℕ → Vec d} {a : ℝ} {b : Vec d}
    (v : Vec d) (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun n => f n - dot v (g n)) atTop (𝓝 (a - dot v b)) :=
  hf.sub (((continuous_dot_right_aux v).tendsto _).comp hg)

/-- **Quadratic bounds for `L̄`**: for all `p, p'`,
`½ |p' - p|² ≤ L̄(p') - L̄(p) - (p' - p) · D L̄(p) ≤ (Λ² / 2) |p' - p|²`, the limit as `n → ∞` of
the bounds for the coarse Lagrangians `L̄ₙ`. -/
theorem effLagrangian_quadratic_bounds [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (p p' : Vec d) :
    (1 / 2 : ℝ) * euclideanSq (p' - p) ≤
        effLagrangian P p' - effLagrangian P p - dot (p' - p) (gradient (effLagrangian P) p) ∧
      effLagrangian P p' - effLagrangian P p - dot (p' - p) (gradient (effLagrangian P) p) ≤
        Λ ^ 2 / 2 * euclideanSq (p' - p) := by
  have h : Tendsto (fun n : ℕ => coarseLagrangian P (triadicCube d n) p' -
      coarseLagrangian P (triadicCube d n) p -
        dot (p' - p) (gradient (coarseLagrangian P (triadicCube d n)) p)) atTop
      (𝓝 (effLagrangian P p' - effLagrangian P p -
        dot (p' - p) (gradient (effLagrangian P) p))) := by
    have h1 := tendsto_coarseLagrangian_triadicCube_effLagrangian hK hP p'
    have h2 := tendsto_coarseLagrangian_triadicCube_effLagrangian hK hP p
    exact tendsto_dot_sub_aux (p' - p) (h1.sub h2)
      (tendsto_gradient_coarseLagrangian_triadicCube hK hP p)
  exact ⟨ge_of_tendsto' h fun n => (coarseLagrangian_quadratic_bounds hP n p p').1,
    le_of_tendsto' h fun n => (coarseLagrangian_quadratic_bounds hP n p p').2⟩

/-- **Gradient bound for `L̄`**: `|D L̄(p)| ≤ Λ² (|p| + 2K)`. -/
theorem euclideanNorm_gradient_effLagrangian_le [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (p : Vec d) :
    euclideanNorm (gradient (effLagrangian P) p) ≤ Λ ^ 2 * (euclideanNorm p + 2 * K) :=
  le_of_tendsto' (((continuous_euclideanNorm_aux').tendsto _).comp
    (tendsto_gradient_coarseLagrangian_triadicCube hK hP p)) fun n =>
    euclideanNorm_gradient_coarseLagrangian_le hP (by linarith) n p

/-- The lower quadratic bound, in the form `p' · q - L̄(p') ≤ p · q - L̄(p) - ½ |p' - p|²` at
`q = D L̄(p)`. -/
private lemma dot_sub_le_of_gradient_aux [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (p p' : Vec d) :
    dot p' (gradient (effLagrangian P) p) - effLagrangian P p' ≤
      dot p (gradient (effLagrangian P) p) - effLagrangian P p -
        (1 / 2 : ℝ) * euclideanSq (p' - p) := by
  have h := (effLagrangian_quadratic_bounds hK hP p p').1
  rw [dot_sub_left_aux] at h
  linarith

/-- The function `p ↦ p · q - L̄(p)` is bounded above. -/
private lemma bddAbove_dot_sub_aux [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (q : Vec d) :
    BddAbove (Set.range fun p : Vec d => dot p q - effLagrangian P p) := by
  set b := gradient (effLagrangian P) 0 with hb
  refine ⟨-effLagrangian P 0 + euclideanSq (q - b), ?_⟩
  rintro _ ⟨p, rfl⟩
  have h := (effLagrangian_quadratic_bounds hK hP 0 p).1
  rw [sub_zero] at h
  have h2 := dot_le_quarter_add_aux p (q - b)
  have h3 : dot p (q - b) = dot p q - dot p b := dot_sub_right_aux p q b
  have h4 : 0 ≤ euclideanSq p := euclideanSq_nonneg_aux' p
  simp only [hb] at h2 h3 ⊢
  linarith

/-- **Fenchel inequality**: `p · q - L̄(p) ≤ L̄*(q)`. -/
theorem dot_sub_effLagrangian_le_effLagrangianDual [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (p q : Vec d) :
    dot p q - effLagrangian P p ≤ effLagrangianDual P q :=
  le_ciSup (f := fun p : Vec d => dot p q - effLagrangian P p) (bddAbove_dot_sub_aux hK hP q) p

/-- **Fenchel equality**: `L̄*(D L̄(p)) = p · D L̄(p) - L̄(p)`. -/
theorem effLagrangianDual_gradient_effLagrangian [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (p : Vec d) :
    effLagrangianDual P (gradient (effLagrangian P) p) =
      dot p (gradient (effLagrangian P) p) - effLagrangian P p := by
  refine IsLUB.ciSup_eq (IsGreatest.isLUB ⟨⟨p, rfl⟩, ?_⟩)
  rintro _ ⟨p', rfl⟩
  have h := dot_sub_le_of_gradient_aux hK hP p p'
  have h4 := euclideanSq_nonneg_aux' (p' - p)
  linarith

/-- **Surjectivity of `D L̄` with a bound**: every `q` is `D L̄(p)` for some `p` with
`|p| ≤ 2 (|q| + 2 Λ² K)`. -/
theorem exists_gradient_effLagrangian_eq [NeZero d] {P : Measure (Lagrangian d Λ K)}
    (hK : 1 ≤ K) (hP : LagrangianLawHypotheses P) (q : Vec d) :
    ∃ p : Vec d, gradient (effLagrangian P) p = q ∧
      euclideanNorm p ≤ 2 * (euclideanNorm q + 2 * Λ ^ 2 * K) := by
  set b := gradient (effLagrangian P) 0 with hb
  set R : ℝ := 2 * euclideanNorm (q - b) with hR
  have hR0 : 0 ≤ R := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have hRle : R ≤ 2 * (euclideanNorm q + 2 * Λ ^ 2 * K) := by
    have h1 := euclideanNorm_sub_le_aux q b
    have h2 := euclideanNorm_gradient_effLagrangian_le hK hP (0 : Vec d)
    rw [euclideanNorm_zero_aux] at h2
    simp only [hb, hR]
    nlinarith
  let φ : Vec d → ℝ := fun p' => effLagrangian P p' - dot p' q
  have hdiff := differentiable_effLagrangian hK hP (P := P)
  have hφc : Continuous φ :=
    (hdiff.continuous).sub (continuous_dot_left_aux q)
  have hS : IsCompact {p' : Vec d | euclideanNorm p' ≤ R} := by
    refine (isCompact_closedBall (0 : Vec d) R).of_isClosed_subset
      (isClosed_le continuous_euclideanNorm_aux' continuous_const) fun p' hp' => ?_
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg hR0).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact (abs_apply_le_euclideanNorm_aux p' i).trans hp'
  obtain ⟨p, hpS, hmin⟩ := hS.exists_isMinOn ⟨0, by simpa [euclideanNorm_zero_aux] using hR0⟩
    hφc.continuousOn
  have hglob : ∀ p' : Vec d, φ p ≤ φ p' := fun p' => by
    by_cases hp' : euclideanNorm p' ≤ R
    · exact hmin hp'
    · have h0 : φ p ≤ φ 0 := hmin (by simpa [euclideanNorm_zero_aux] using hR0)
      have hlt : R < euclideanNorm p' := not_le.1 hp'
      have hsq : 4 * euclideanSq (q - b) < euclideanSq p' := by
        rw [euclideanSq_eq_norm_sq_aux, euclideanSq_eq_norm_sq_aux]
        have : 2 * euclideanNorm (q - b) < euclideanNorm p' := hlt
        have h5 : 0 ≤ euclideanNorm (q - b) := Real.sqrt_nonneg _
        nlinarith
      have h := (effLagrangian_quadratic_bounds hK hP 0 p').1
      rw [sub_zero] at h
      have h2 := dot_le_quarter_add_aux p' (q - b)
      have h3 : dot p' (q - b) = dot p' q - dot p' b := dot_sub_right_aux p' q b
      have h6 : φ 0 = effLagrangian P 0 := by simp [φ, dot]
      simp only [φ] at h0 h6 ⊢
      simp only [hb] at h2 h3 hsq
      linarith
  have hloc : IsLocalMin φ p := Filter.Eventually.of_forall hglob
  have hd : HasFDerivAt φ (fderiv ℝ (effLagrangian P) p - ((∑ i, q i •
      (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)))) p := by
    have e : φ = fun p' => effLagrangian P p' -
        (∑ i, q i • (ContinuousLinearMap.proj i : Vec d →L[ℝ] ℝ)) p' := by
      funext p'
      simp only [φ, sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, dot, mul_comm]
    rw [e]
    exact (hdiff p).hasFDerivAt.sub (ContinuousLinearMap.hasFDerivAt _)
  have h0 := hloc.fderiv_eq_zero
  rw [hd.fderiv] at h0
  refine ⟨p, funext fun i => ?_, hpS.trans hRle⟩
  have := congrArg (fun L : Vec d →L[ℝ] ℝ => L (unitVector i)) h0
  simp only [sub_apply, zero_apply,
    sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, unitVector] at this
  have e : ∑ j, q j * (Pi.single i (1 : ℝ) : Vec d) j = q i := by
    simp [Pi.single_apply]
  rw [e] at this
  exact sub_eq_zero.mp this

end QSH
