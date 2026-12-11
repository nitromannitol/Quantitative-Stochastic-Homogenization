import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma335Gram
import QuantitativeStochasticHomogenization.Ch03.Sec05.HalfBallCore

/-!
# Test functions on `E_r` vanishing on `∂H_e` (erratum E-3.35-q of Lemma 3.35)

For the duality bound on the trace of `q ∈ Ā_k` we test with
`Φ_ι(x) = Ψ_ι(r⁻¹ F x)`, `Ψ_ι(y) = θ(|y|²) y_0 (y')^ι`, where `F = halfSpaceFrame` is the
symmetric orthogonal matrix with `(F x)_0 = x · e`. Then `Φ_ι` is smooth, supported in `B_r`,
vanishes on `∂H_e` (`traceTestFn_eq_zero_of_dot_eq_zero`), its normal derivative on the
hyperplane is `r⁻¹ θ(|y/r|²) (y/r)^ι` (`fderiv_traceTestFn_chart`), and its second derivatives are
`O(r⁻²)` uniformly in `e` (`abs_testOp_traceTestFn_le`).
-/

open Set Filter Topology MvPolynomial MeasureTheory

noncomputable section

namespace QSH

open HalfSpace335

variable {n k : ℕ}

/-! ## The profile `Ψ_ι` -/

/-- `Ψ_ι(y) = θ(|y|²) y_0 (y')^ι`. -/
private def testProfile (ι : GramIndex n k) (y : Vec (n + 1)) : ℝ :=
  hyperplaneBump y * (y 0 * gramMono ι (Fin.tail y))

theorem contDiff_hyperplaneBump {m : ℕ∞} : ContDiff ℝ m (hyperplaneBump (n := n)) :=
  contDiff_traceBumpProfile.comp contDiff_euclideanSq_gr

theorem contDiff_testProfile (ι : GramIndex n k) {m : ℕ∞} : ContDiff ℝ m (testProfile ι) := by
  refine contDiff_hyperplaneBump.mul ((contDiff_apply ℝ ℝ 0).mul ?_)
  unfold gramMono Fin.tail
  exact contDiff_prod fun j _ => (contDiff_apply ℝ ℝ j.succ).pow _

theorem hasCompactSupport_testProfile (ι : GramIndex n k) :
    HasCompactSupport (testProfile ι) :=
  hasCompactSupport_hyperplaneBump.mul_right

theorem euclideanSq_cons_zero (z : Vec n) :
    euclideanSq (Fin.cons 0 z : Vec (n + 1)) = euclideanSq z := by
  simp [euclideanSq, dot, Fin.sum_univ_succ]

/-- `DΨ_ι(0, z) h = θ(|z|²) z^ι h_0`. -/
theorem fderiv_testProfile_cons_zero (ι : GramIndex n k) (z : Vec n) (h : Vec (n + 1)) :
    fderiv ℝ (testProfile ι) (Fin.cons 0 z) h = hyperplaneBump z * gramMono ι z * h 0 := by
  set p : Vec (n + 1) := Fin.cons 0 z
  have hB : HasFDerivAt (hyperplaneBump (n := n + 1)) (fderiv ℝ hyperplaneBump p) p :=
    (contDiff_hyperplaneBump (m := 1)).differentiable one_ne_zero p |>.hasFDerivAt
  have hL : HasFDerivAt (fun y : Vec (n + 1) => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).hasFDerivAt
  have hMd : Differentiable ℝ fun y : Vec (n + 1) => gramMono ι (Fin.tail y) := by
    unfold gramMono Fin.tail; fun_prop
  have hM := (hMd p).hasFDerivAt
  have h : HasFDerivAt (fun y => hyperplaneBump y * (y 0 * gramMono ι (Fin.tail y))) _ p :=
    hB.mul (hL.mul hM)
  have e : testProfile ι = fun y => hyperplaneBump y * (y 0 * gramMono ι (Fin.tail y)) := rfl
  rw [e, h.fderiv]
  have hp0 : p 0 = 0 := rfl
  have hpt : Fin.tail p = z := Fin.tail_cons _ _
  have hpb : hyperplaneBump p = hyperplaneBump z := by
    simp only [hyperplaneBump, p, euclideanSq_cons_zero]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply, hp0, hpt, hpb, zero_mul, add_zero, zero_add]
  ring

/-- A bound on the second derivatives of `Ψ_ι`. -/
theorem exists_bound_fderiv_fderiv_testProfile (ι : GramIndex n k) :
    ∃ K, ∀ p, ‖fderiv ℝ (fderiv ℝ (testProfile ι)) p‖ ≤ K := by
  have h2 : ContDiff ℝ 1 (fderiv ℝ (testProfile ι)) :=
    (contDiff_testProfile ι (m := 2)).fderiv_right (by norm_num)
  exact (h2.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (((hasCompactSupport_testProfile ι).fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))

/-- The bound `K_ι` on `‖D²Ψ_ι‖`. -/
def HalfSpace335.testHessBound (ι : GramIndex n k) : ℝ :=
  Classical.choose (exists_bound_fderiv_fderiv_testProfile ι)

theorem norm_fderiv_fderiv_testProfile_le (ι : GramIndex n k) (p : Vec (n + 1)) :
    ‖fderiv ℝ (fderiv ℝ (testProfile ι)) p‖ ≤ testHessBound ι :=
  Classical.choose_spec (exists_bound_fderiv_fderiv_testProfile ι) p

theorem testHessBound_nonneg (ι : GramIndex n k) : 0 ≤ testHessBound ι :=
  (norm_nonneg (fderiv ℝ (fderiv ℝ (testProfile ι)) 0)).trans
    (norm_fderiv_fderiv_testProfile_le ι 0)

/-! ## The rescaled rotation `x ↦ r⁻¹ F x` -/

variable {e : Vec (n + 1)} (he : euclideanNorm e = 1)

/-- `ℓ(x) = r⁻¹ F x`. -/
private def testScale (r : ℝ) : Vec (n + 1) →L[ℝ] Vec (n + 1) :=
  r⁻¹ • LinearMap.toContinuousLinearMap (Matrix.toLin' (halfSpaceFrame he))

theorem testScale_apply (r : ℝ) (x : Vec (n + 1)) :
    testScale he r x = r⁻¹ • (halfSpaceFrame he).mulVec x := by
  simp [testScale, Matrix.toLin'_apply]

private theorem euclideanSq_smul_tf (c : ℝ) (v : Vec (n + 1)) :
    euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
  simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem euclideanSq_testScale (r : ℝ) (x : Vec (n + 1)) :
    euclideanSq (testScale he r x) = r⁻¹ ^ 2 * euclideanSq x := by
  obtain ⟨hFt, hFF, -⟩ := halfSpaceFrame_spec he
  rw [testScale_apply, euclideanSq_smul_tf, ← sq_euclideanNorm,
    euclideanNorm_mulVec_of_orth hFt hFF, sq_euclideanNorm]

theorem testScale_apply_zero (r : ℝ) (x : Vec (n + 1)) :
    testScale he r x 0 = r⁻¹ * dot x e := by
  obtain ⟨hFt, hFF, hdot⟩ := halfSpaceFrame_spec he
  have h := hdot ((halfSpaceFrame he).mulVec x)
  rw [mulVec_mulVec_self_of_orth hFF] at h
  rw [testScale_apply, Pi.smul_apply, smul_eq_mul, h]

theorem testScale_chart (r : ℝ) (y : Fin n → ℝ) :
    testScale he r (halfSpaceChart he (y, 0)) = Fin.cons 0 (r⁻¹ • y) := by
  obtain ⟨hFt, hFF, -⟩ := halfSpaceFrame_spec he
  rw [testScale_apply, halfSpaceChart, kadlecChartCLM_apply, hFt,
    mulVec_mulVec_self_of_orth hFF, Fin.insertNth_zero']
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem euclideanNorm_testScale_unitVector {r : ℝ} (hr : 0 < r) (i : Fin (n + 1)) :
    euclideanNorm (testScale he r (unitVector i)) = r⁻¹ := by
  unfold euclideanNorm
  rw [euclideanSq_testScale]
  have h1 : euclideanSq (unitVector i : Vec (n + 1)) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  rw [h1, mul_one, Real.sqrt_sq (inv_nonneg.2 hr.le)]

private theorem norm_le_euclideanNorm_tf (v : Vec (n + 1)) : ‖v‖ ≤ euclideanNorm v :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [Real.norm_eq_abs]; exact abs_apply_le_euclideanNorm v i

/-! ## The test functions `Φ_ι = Ψ_ι ∘ ℓ` -/

/-- `Φ_ι(x) = Ψ_ι(r⁻¹ F x)`. -/
def traceTestFn (r : ℝ) (ι : GramIndex n k) (x : Vec (n + 1)) : ℝ :=
  testProfile ι (testScale he r x)

theorem contDiff_traceTestFn (r : ℝ) (ι : GramIndex n k) {m : ℕ∞} :
    ContDiff ℝ m (traceTestFn he r ι) :=
  (contDiff_testProfile ι).comp (testScale he r).contDiff

theorem traceTestFn_eq_zero_of_dot_eq_zero (r : ℝ) (ι : GramIndex n k) {x : Vec (n + 1)}
    (hx : dot x e = 0) : traceTestFn he r ι x = 0 := by
  simp only [traceTestFn, testProfile]
  rw [testScale_apply_zero, hx]
  ring

theorem traceTestFn_eq_zero_of_le {r : ℝ} (hr : 0 < r) (ι : GramIndex n k) {x : Vec (n + 1)}
    (hx : r ^ 2 / 2 ≤ euclideanSq x) : traceTestFn he r ι x = 0 := by
  simp only [traceTestFn, testProfile, hyperplaneBump]
  rw [traceBumpProfile_eq_zero, zero_mul]
  rw [euclideanSq_testScale, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  linarith

theorem tsupport_traceTestFn_subset {r : ℝ} (hr : 0 < r) (ι : GramIndex n k) :
    tsupport (traceTestFn he r ι) ⊆ ball 0 r := by
  have hK : IsClosed {x : Vec (n + 1) | euclideanSq x ≤ r ^ 2 / 2} :=
    isClosed_le continuous_euclideanSq_gr continuous_const
  refine (closure_minimal (fun x hx => ?_) hK).trans fun x hx => ?_
  · by_contra h
    exact hx (traceTestFn_eq_zero_of_le he hr ι (le_of_lt (not_le.1 h)))
  · show euclideanNorm (x - 0) < r
    rw [sub_zero]
    unfold euclideanNorm
    rw [show r = Real.sqrt (r ^ 2) from (Real.sqrt_sq hr.le).symm]
    have hx' : euclideanSq x ≤ r ^ 2 / 2 := hx
    have hr2 : r ^ 2 / 2 < r ^ 2 := by nlinarith
    exact Real.sqrt_lt_sqrt (euclideanSq_nonneg x) (lt_of_le_of_lt hx' hr2)

theorem hasCompactSupport_traceTestFn {r : ℝ} (hr : 0 < r) (ι : GramIndex n k) :
    HasCompactSupport (traceTestFn he r ι) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec (n + 1)) r) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  obtain ⟨i, hi⟩ : ∃ i, r < |x i| := by
    by_contra h
    push Not at h
    exact absurd ((pi_norm_le_iff_of_nonneg hr.le).2 fun i => by
      rw [Real.norm_eq_abs]; exact h i) (not_le.2 hx)
  refine traceTestFn_eq_zero_of_le he hr ι ?_
  have h1 := sq_apply_le_euclideanSq x i
  have h2 : r ^ 2 < x i ^ 2 := by
    rw [← sq_abs (x i)]; nlinarith [abs_nonneg (x i)]
  nlinarith

/-- `DΦ_ι(x) v = DΨ_ι(ℓx)(ℓv)`. -/
theorem fderiv_traceTestFn (r : ℝ) (ι : GramIndex n k) (x v : Vec (n + 1)) :
    fderiv ℝ (traceTestFn he r ι) x v =
      fderiv ℝ (testProfile ι) (testScale he r x) (testScale he r v) := by
  have hd : DifferentiableAt ℝ (testProfile ι) (testScale he r x) :=
    (contDiff_testProfile ι (m := 1)).differentiable one_ne_zero _
  have e : traceTestFn he r ι = testProfile ι ∘ testScale he r := rfl
  rw [e, fderiv_comp x hd (testScale he r).differentiableAt, ContinuousLinearMap.fderiv]
  rfl

/-- The normal derivative on the hyperplane: `DΦ_ι(chart(y, 0)) v = r⁻¹ θ(|y/r|²)(y/r)^ι (v·e)`. -/
theorem fderiv_traceTestFn_chart (r : ℝ) (ι : GramIndex n k) (y : Fin n → ℝ)
    (v : Vec (n + 1)) :
    fderiv ℝ (traceTestFn he r ι) (halfSpaceChart he (y, 0)) v =
      r⁻¹ * hyperplaneBump (r⁻¹ • y) * gramMono ι (r⁻¹ • y) * dot v e := by
  rw [fderiv_traceTestFn, testScale_chart, fderiv_testProfile_cons_zero, testScale_apply_zero]
  ring

/-- `∂_j Φ_ι = (y ↦ DΨ_ι(y)(ℓ e_j)) ∘ ℓ`. -/
theorem coordinateDerivative_traceTestFn (r : ℝ) (ι : GramIndex n k) (j : Fin (n + 1)) :
    coordinateDerivative j (traceTestFn he r ι) = fun x =>
      fderiv ℝ (testProfile ι) (testScale he r x) (testScale he r (unitVector j)) :=
  funext fun x => fderiv_traceTestFn he r ι x _

/-- `∂_i ∂_j Φ_ι(x) = D²Ψ_ι(ℓx)(ℓ e_i, ℓ e_j)`. -/
theorem coordinateDerivative_coordinateDerivative_traceTestFn (r : ℝ) (ι : GramIndex n k)
    (i j : Fin (n + 1)) (x : Vec (n + 1)) :
    coordinateDerivative i (coordinateDerivative j (traceTestFn he r ι)) x =
      fderiv ℝ (fderiv ℝ (testProfile ι)) (testScale he r x) (testScale he r (unitVector i))
        (testScale he r (unitVector j)) := by
  rw [coordinateDerivative_traceTestFn]
  set w := testScale he r (unitVector j)
  have hc : Differentiable ℝ (fderiv ℝ (testProfile ι)) :=
    ((contDiff_testProfile ι (m := 2)).fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero
  have e : (fun x => fderiv ℝ (testProfile ι) (testScale he r x) w) =
      (fun p => fderiv ℝ (testProfile ι) p w) ∘ testScale he r := rfl
  have hd : DifferentiableAt ℝ (fun p => fderiv ℝ (testProfile ι) p w) (testScale he r x) :=
    (hc _).clm_apply (differentiableAt_const w)
  unfold coordinateDerivative
  rw [e, fderiv_comp x hd (testScale he r).differentiableAt, ContinuousLinearMap.fderiv,
    fderiv_clm_apply (hc _) (differentiableAt_const w)]
  simp

/-- `L* f = ∑_{ij} S_{ij} ∂_i ∂_j f`. -/
def HalfSpace335.testOp (S : Mat (n + 1)) (f : Vec (n + 1) → ℝ) (x : Vec (n + 1)) : ℝ :=
  ∑ i, ∑ j, S i j * coordinateDerivative i (coordinateDerivative j f) x

/-- `|L* Φ_ι| ⩽ (n+1)² Λ K_ι r⁻²` when `|S_{ij}| ⩽ Λ`. -/
theorem abs_testOp_traceTestFn_le {S : Mat (n + 1)} {Λ : ℝ} (hS : ∀ i j, |S i j| ≤ Λ)
    {r : ℝ} (hr : 0 < r) (ι : GramIndex n k) (x : Vec (n + 1)) :
    |testOp S (traceTestFn he r ι) x| ≤
      ((n + 1 : ℕ) : ℝ) ^ 2 * Λ * testHessBound ι * (r⁻¹) ^ 2 := by
  have hΛ : 0 ≤ Λ := (abs_nonneg _).trans (hS 0 0)
  have hterm : ∀ i j, |S i j * coordinateDerivative i (coordinateDerivative j
      (traceTestFn he r ι)) x| ≤ Λ * testHessBound ι * (r⁻¹) ^ 2 := by
    intro i j
    rw [coordinateDerivative_coordinateDerivative_traceTestFn, abs_mul]
    have h1 := (fderiv ℝ (fderiv ℝ (testProfile ι)) (testScale he r x)).le_opNorm₂
      (testScale he r (unitVector i)) (testScale he r (unitVector j))
    have hi := (norm_le_euclideanNorm_tf (testScale he r (unitVector i))).trans_eq
      (euclideanNorm_testScale_unitVector he hr i)
    have hj := (norm_le_euclideanNorm_tf (testScale he r (unitVector j))).trans_eq
      (euclideanNorm_testScale_unitVector he hr j)
    have hK := norm_fderiv_fderiv_testProfile_le ι (testScale he r x)
    rw [← Real.norm_eq_abs (fderiv ℝ (fderiv ℝ (testProfile ι)) _ _ _)]
    have hri : 0 ≤ r⁻¹ := inv_nonneg.2 hr.le
    calc |S i j| * ‖fderiv ℝ (fderiv ℝ (testProfile ι)) (testScale he r x)
          (testScale he r (unitVector i)) (testScale he r (unitVector j))‖
        ≤ Λ * (testHessBound ι * r⁻¹ * r⁻¹) := by
          refine mul_le_mul (hS i j) (h1.trans ?_) (norm_nonneg _) hΛ
          refine mul_le_mul (mul_le_mul hK hi (norm_nonneg _) (testHessBound_nonneg ι)) hj
            (norm_nonneg _) (mul_nonneg (testHessBound_nonneg ι) hri)
      _ = Λ * testHessBound ι * (r⁻¹) ^ 2 := by ring
  unfold testOp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |∑ j, S i j * coordinateDerivative i (coordinateDerivative j
        (traceTestFn he r ι)) x|
      ≤ ∑ _i : Fin (n + 1), ∑ _j : Fin (n + 1), Λ * testHessBound ι * (r⁻¹) ^ 2 :=
        Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun j _ => hterm i j)
    _ = _ := by simp; ring

end QSH
