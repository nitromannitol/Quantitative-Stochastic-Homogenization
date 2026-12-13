import QuantitativeStochasticHomogenization.Ch03.Sec05.Implication346HalfSpaceStep
import QuantitativeStochasticHomogenization.Ch03.Sec05.HalfSpacePolynomials
import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem326HalfSpace
import QuantitativeStochasticHomogenization.Ch03.Sec05.Equation352HalfSpace

/-!
# (3.46) on half balls above a random scale, for every `p ∈ Ā_k(H_e)` (plan row H10c, gap G9)

Armstrong–Kuusi–Mourrat, proof of Theorem 3.38 (AKM 7962-7963: it "follows closely that of
Theorem 3.8"), the step (3.46) of the proof of Theorem 3.8 (AKM 6051-6156) in the
random form of `statementII_succ`, on the half balls `E_r = B_r ∩ H_e`:
`(i)_k`, `(ii)_k` and `(iii')_k` on half balls give `(ii)_{k+1}` on half balls.

* `scalarRms_homogeneousComponents_halfBall`, `scalarRms_poly_growth_halfBall`: (3.27) for
  polynomials on half balls (as `scalarRms_homogeneousComponents_zero`; `H_e` is a cone).
* `growth_halfSpaceHarmonicSpace`: the growth (3.27) of `Ā_k(H_e)`, from (3.143)
  (`HalfSpace338.exists_harmonicPolys_ae_eq_of_mem_halfSpaceHarmonicSpace`, gap G3): the
  hypothesis N1 of `implication_346_homogeneous_halfSpace` (report qa-358j).
* `HalfStatementI`, `HalfStatementII`, `HalfStatementIIIPrime`: the forms of `(i)_k`, `(ii)_k`,
  `(iii')_k` on half balls used by the induction (as `StatementI`, `StatementII`,
  `StatementIIIPrime`, with `E_r` for `B_r`, `A_k(H_e)`, `Ā_k(H_e)` for `A_k`, `Ā_k`, the unit
  vector `e` before the law). Filled gap (G9: the print does not say which trace the solution of
  `(ii)_k` has, nor which data `(iii')_k` is used with): in `(ii)_k` the solution has the trace of
  `p` (that of any `q ∈ Ā_k` with `p = q` a.e. on `H_e`); `(iii')_k` is stated for zero data and
  zero-trace corrections (note N2 of report qa-358j).
* `statementII_succ_halfSpace`: `(i)_k`, `(ii)_k`, `(iii')_k` ⇒ `(ii)_{k+1}`, step by step as
  `statementII_succ`: `p = q` a.e. (G3), `q` = (part of degree `≤ k`) + (part of degree `k+1`),
  the first by `(ii)_k`, the second by `implication_346_homogeneous_halfSpace` with (3.52) on half
  balls (`HalfSpace352.equation_3_52_halfSpace`), the sum by the algebra of `A_k(H_e)`.
* `halfStatements_zero` (`(i)₀` from `HalfSpace338.statementI_zero`, `(ii)₀` directly from G3
  and the constant solution, `(iii')₀` from `statementIIIPrime_zero`) and
  `halfStatementII_one`: `(ii)₁`.
* `dyadic_bound`, `sum_bound`, `differentiable_of_mem_harmonicPolys` are public: the deterministic
  form `HalfSpace358.ii_succ_at_halfSpace` (plan row H14a) uses them.
-/

open MeasureTheory Filter Set Topology MvPolynomial

noncomputable section

namespace QSH

namespace HalfSpace346

variable {n : ℕ}

/-! ## (3.27) for polynomials on half balls -/

/-- `‖f(t ·)‖_{L̲²(E_r)} ⩽ t^{−d/2} ‖f‖_{L̲²(E_r)}` for `t ∈ (0, 1]` (`t E_r = E_{tr}`). -/
private theorem scalarRms_comp_smul_halfBall_le {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    {t r : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (hr : 0 < r) {f : Vec (n + 1) → ℝ}
    (hf : MemLp f 2 (volume.restrict (ball 0 r ∩ halfSpace e))) :
    scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => f (t • x)) ≤
      (1 / t) ^ (((n + 1 : ℕ) : ℝ) / 2) * scalarRms volume (ball 0 r ∩ halfSpace e) f := by
  have e1 := TwoScale.scalarRms_comp_smul ht0 (ball (0 : Vec (n + 1)) r ∩ halfSpace e) f
  rw [← halfBall_dir_eq_smul ht0] at e1
  rw [e1]
  have h := scalarRms_halfBall_dir_le he (mul_pos ht0 hr) (by nlinarith : t * r ≤ r)
    hf.integrable_sq
  rwa [show r / (t * r) = 1 / t by field_simp] at h

/-- **(3.27) for polynomials on half balls**: the homogeneous components of a polynomial of
degree at most `k` satisfy `‖Q‖ ⩽ ∑_m ‖Q_m‖ ⩽ C ‖Q‖` in `L̲²(E_r)`, with `C(k, d)` (the proof of
`scalarRms_homogeneousComponents_zero`: `Q_m` is a combination of the dilates `Q(t_j ·)`,
`t_j ∈ (0, 1]`, and `t_j E_r ⊆ E_r`). -/
theorem scalarRms_homogeneousComponents_halfBall (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : Vec (n + 1), euclideanNorm e = 1 →
      ∀ Q : MvPolynomial (Fin (n + 1)) ℝ, Q.totalDegree ≤ k → ∀ r : ℝ, 0 < r →
      scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => eval x Q) ≤
        ∑ m ∈ Finset.range (k + 1), scalarRms volume (ball 0 r ∩ halfSpace e)
          (fun x => eval x (homogeneousComponent m Q)) ∧
      ∑ m ∈ Finset.range (k + 1), scalarRms volume (ball 0 r ∩ halfSpace e)
          (fun x => eval x (homogeneousComponent m Q)) ≤
        C * scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => eval x Q) := by
  obtain ⟨t, L, ht0, ht1, hcomb⟩ := exists_vandermonde_combination (d := n + 1) k
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∑ m : Fin (k + 1), ∑ j : Fin (k + 1),
      |L m j| * (1 / t j) ^ (((n + 1 : ℕ) : ℝ) / 2) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (by have := ht0 j; positivity) _)
  refine ⟨C, hC0, fun e he Q hQ r hr => ⟨?_, ?_⟩⟩
  · have e1 : (fun x => eval x Q) = fun x => ∑ m ∈ Finset.range (k + 1),
        (1 : ℝ) * eval x (homogeneousComponent m Q) := by
      funext x; rw [eval_eq_sum_homogeneousComponent hQ]; simp
    rw [e1]
    refine (scalarRms_finset_sum_le _ (fun m => (memLp_eval_halfBall _ e r).1) _).trans
      (le_of_eq ?_)
    simp
  · have hcomp : ∀ m : Fin (k + 1), (fun x => eval x (homogeneousComponent (m : ℕ) Q)) =
        fun x => ∑ j ∈ Finset.univ, L m j * eval (t j • x) Q := fun m => by
      funext x
      exact hcomb Q hQ m x
    have hmem : ∀ j : Fin (k + 1), MemLp (fun x => eval (t j • x) Q) 2
        (volume.restrict (ball (0 : Vec (n + 1)) r ∩ halfSpace e)) := fun j => by
      obtain ⟨Q', -, hQ'⟩ := exists_poly_comp_mulVec
        (t j • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) Q
      have e1 : (fun x => eval (t j • x) Q) = fun x => eval x Q' := by
        funext x; rw [hQ', Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [e1]; exact (memLp_eval_halfBall Q' e r).1
    rw [← Fin.sum_univ_eq_sum_range (fun m => scalarRms volume (ball 0 r ∩ halfSpace e)
      (fun x => eval x (homogeneousComponent m Q)))]
    calc ∑ m : Fin (k + 1), scalarRms volume (ball 0 r ∩ halfSpace e)
          (fun x => eval x (homogeneousComponent (m : ℕ) Q))
        ≤ ∑ m : Fin (k + 1), ∑ j : Fin (k + 1), |L m j| *
            ((1 / t j) ^ (((n + 1 : ℕ) : ℝ) / 2) *
              scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => eval x Q)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [hcomp m]
          refine (scalarRms_finset_sum_le _ hmem _).trans (Finset.sum_le_sum fun j _ => ?_)
          exact mul_le_mul_of_nonneg_left (scalarRms_comp_smul_halfBall_le he (ht0 j) (ht1 j) hr
            (f := fun x => eval x Q) (memLp_eval_halfBall Q e r).1) (abs_nonneg _)
      _ = C * scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => eval x Q) := by
          rw [hC, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring

/-- The homogeneous components on half balls: `‖Q_m‖_{L̲²(E_{tr})} = t^m ‖Q_m‖_{L̲²(E_r)}`. -/
theorem scalarRms_halfBall_homogeneousComponent {e : Vec (n + 1)} (he : euclideanNorm e = 1)
    (m : ℕ) (Q : MvPolynomial (Fin (n + 1)) ℝ) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    scalarRms volume (ball 0 (t * r) ∩ halfSpace e) (fun x => eval x (homogeneousComponent m Q)) =
      t ^ m * scalarRms volume (ball 0 r ∩ halfSpace e)
        (fun x => eval x (homogeneousComponent m Q)) :=
  (family353_halfBall he (k := m)
    (fun t _ x => PDE.eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous m Q) t x)
    (fun r _ => (memLp_eval_halfBall _ e r).1)).hom t ht r

/-- **The growth of a polynomial on half balls**, from (3.27):
`‖Q‖_{L̲²(E_{tρ})} ⩽ C t^k ‖Q‖_{L̲²(E_ρ)}` for `t ⩾ 1` (as `scalarRms_poly_growth`). -/
theorem scalarRms_poly_growth_halfBall (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ e : Vec (n + 1), euclideanNorm e = 1 →
      ∀ Q : MvPolynomial (Fin (n + 1)) ℝ, Q.totalDegree ≤ k → ∀ t ρ : ℝ, 0 < ρ → 1 ≤ t →
      scalarRms volume (ball 0 (t * ρ) ∩ halfSpace e) (fun x => eval x Q) ≤
        C * t ^ k * scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => eval x Q) := by
  obtain ⟨C, hC0, h27⟩ := scalarRms_homogeneousComponents_halfBall (n := n) k
  refine ⟨C, hC0, fun e he Q hQ t ρ hρ ht => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  obtain ⟨h1, -⟩ := h27 e he Q hQ (t * ρ) (mul_pos ht0 hρ)
  obtain ⟨-, h2⟩ := h27 e he Q hQ ρ hρ
  calc scalarRms volume (ball 0 (t * ρ) ∩ halfSpace e) (fun x => eval x Q)
      ≤ ∑ m ∈ Finset.range (k + 1), scalarRms volume (ball 0 (t * ρ) ∩ halfSpace e)
          (fun x => eval x (homogeneousComponent m Q)) := h1
    _ ≤ ∑ m ∈ Finset.range (k + 1), t ^ k * scalarRms volume (ball 0 ρ ∩ halfSpace e)
          (fun x => eval x (homogeneousComponent m Q)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [scalarRms_halfBall_homogeneousComponent he m Q ht0 ρ]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ ht (by have := Finset.mem_range.1 hm; omega)) (scalarRms_nonneg _ _)
    _ = t ^ k * ∑ m ∈ Finset.range (k + 1), scalarRms volume (ball 0 ρ ∩ halfSpace e)
          (fun x => eval x (homogeneousComponent m Q)) := by
        rw [Finset.mul_sum]
    _ ≤ t ^ k * (C * scalarRms volume (ball 0 ρ ∩ halfSpace e) (fun x => eval x Q)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- `L̲²(E_R)` norms do not see a change on a null subset of `H_e`. -/
theorem scalarRms_halfBall_congr {e : Vec (n + 1)} {f g : Vec (n + 1) → ℝ}
    (h : f =ᵐ[volume.restrict (halfSpace e)] g) (R : ℝ) :
    scalarRms volume (ball 0 R ∩ halfSpace e) f = scalarRms volume (ball 0 R ∩ halfSpace e) g :=
  scalarRms_congr_ae (ae_restrict_of_ae_restrict_of_subset inter_subset_right h)

/-- **The growth (3.27) of `Ā_k(H_e)`** (note N1 of report qa-358j), from (3.143) (gap G3):
`p ∈ Ā_k(H_e)` agrees a.e. on `H_e` with some `q ∈ Ā_k`
(`HalfSpace338.exists_harmonicPolys_ae_eq_of_mem_halfSpaceHarmonicSpace`), and `q` grows as a
polynomial of degree at most `k` (`scalarRms_poly_growth_halfBall`); `C(k, d)`. -/
theorem growth_halfSpaceHarmonicSpace (hd : 2 ≤ n + 1) {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Mat (n + 1)), HomogenizedMatrixBounds A Λ →
      ∀ e : Vec (n + 1), euclideanNorm e = 1 → ∀ p ∈ halfSpaceHarmonicSpace A e k,
      ∀ t ρ : ℝ, 0 < ρ → 1 ≤ t →
      scalarRms volume (ball 0 (t * ρ) ∩ halfSpace e) p ≤
        C * t ^ k * scalarRms volume (ball 0 ρ ∩ halfSpace e) p := by
  obtain ⟨C, hC0, hg⟩ := scalarRms_poly_growth_halfBall (n := n) k
  refine ⟨C, hC0, fun A hA e he p hp t ρ hρ ht => ?_⟩
  obtain ⟨q, ⟨⟨Q, hQ, hQe⟩, -⟩, hpq, -⟩ :=
    HalfSpace338.exists_harmonicPolys_ae_eq_of_mem_halfSpaceHarmonicSpace hd hΛ hA he hp
  have hqQ : q = fun x => eval x Q := funext hQe
  rw [scalarRms_halfBall_congr hpq, scalarRms_halfBall_congr hpq, hqQ]
  exact hg e he Q hQ t ρ hρ ht

/-! ## The algebra used by the step -/

/-- `A_k(H_e) ⊆ A_{k+1}(H_e)`. -/
theorem halfSpaceGrowthSpace_succ {Λ : ℝ} {a : CoefficientField (n + 1) Λ} {e : Vec (n + 1)}
    {k : ℕ} {v : Vec (n + 1) → ℝ} (hv : v ∈ halfSpaceGrowthSpace a e k) :
    v ∈ halfSpaceGrowthSpace a e (k + 1) := by
  obtain ⟨⟨P, hP, hPR⟩, hg⟩ := hv
  refine ⟨⟨P, hP.trans (Nat.le_succ k), hPR⟩, ?_⟩
  have h := hg.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [pow_succ r (k + 1), mul_inv]
  ring

/-- An element of `Ā_k` is differentiable (it is a polynomial). -/
theorem differentiable_of_mem_harmonicPolys {A : Mat (n + 1)} {k : ℕ}
    {q : Vec (n + 1) → ℝ} (hq : q ∈ harmonicPolys A k) : Differentiable ℝ q := by
  obtain ⟨⟨P, -, hPe⟩, -⟩ := hq
  rw [show q = fun x => eval x P from funext hPe]
  exact (PDE.contDiff_eval_mvPolynomial P (n := 1)).differentiable one_ne_zero

/-- Two elements of `Ā_k` that agree a.e. on `H_e` are equal (gap G10,
`HalfSpace338.mvPolynomial_eq_zero_of_ae_restrict`). -/
theorem eq_of_ae_eq_halfSpace {A : Mat (n + 1)} {k : ℕ} {e : Vec (n + 1)}
    (he : euclideanNorm e = 1) {q q' : Vec (n + 1) → ℝ} (hq : q ∈ harmonicPolys A k)
    (hq' : q' ∈ harmonicPolys A k) (h : q =ᵐ[volume.restrict (halfSpace e)] q') : q = q' := by
  obtain ⟨⟨Q, -, hQe⟩, -⟩ := hq
  obtain ⟨⟨Q', -, hQ'e⟩, -⟩ := hq'
  have hne : (halfSpace e).Nonempty := ⟨_, (smul_mem_ball_halfSpace he one_pos).2⟩
  have h0 : Q - Q' = 0 := HalfSpace338.mvPolynomial_eq_zero_of_ae_restrict
    (halfSpace_isOpen e) hne (by
      filter_upwards [h] with x hx
      rw [map_sub, ← hQe x, ← hQ'e x, hx, sub_self])
  funext x
  rw [hQe x, hQ'e x, ← sub_eq_zero, ← map_sub, h0, map_zero]

/-- A constant solves the equation on `E_R` with itself as trace. -/
theorem isSolutionHalfBall_const {Λ : ℝ} (a : CoefficientField (n + 1) Λ) (e : Vec (n + 1))
    (R c : ℝ) : IsSolutionHalfBall a e R (fun _ => c) (fun _ => c) := by
  have hEt : volume (ball (0 : Vec (n + 1)) R ∩ halfSpace e) ≠ ⊤ :=
    ((isBounded_ball 0 R).subset inter_subset_left).measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec (n + 1)) R ∩ halfSpace e)) :=
    isFiniteMeasure_restrict.2 hEt
  refine ⟨fun _ => 0, ⟨memLp_const c, MemLp.zero,
    hasWeakGradient_mono (subset_univ _) (hasWeakGradient_const c)⟩, ?_, ?_⟩
  · simpa only [Matrix.mulVec_zero] using
      (hasWeakDivergence_const_field (0 : Vec (n + 1))).mono' (subset_univ _)
  · simp only [sub_self, HalfSpace338.gradient_const_eq_zero]
    simpa [VanishesOnFrontierWithin, Set.indicator] using
      hasWeakGradient_mono (subset_univ (ball (0 : Vec (n + 1)) R))
        (hasWeakGradient_const (0 : ℝ))

/-! ## The statements on half balls -/

/-- Statement `(i)_k` on half balls above a random scale (the form of `StatementI` with `E_R`,
`A_k(H_e)`, `Ā_k(H_e)`; the unit vector `e` before the law, as `HalfSpace338.statementI_zero`). -/
def HalfStatementI (d : ℕ) (Λ s : ℝ) (k : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
    ∀ e : Vec d, euclideanNorm e = 1 →
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ u ∈ halfSpaceGrowthSpace a e k, ∃ p ∈ halfSpaceHarmonicSpace (homogenizedMatrix P) e k,
        ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - p x) ≤
          C * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e) p

/-- Statement `(ii)_k` on half balls above a random scale (the form of `StatementII`). Filled
gap (G9): the solution `u` has the trace of `p`, that of every `q ∈ Ā_k` with `p = q` a.e. on
`H_e` (by (3.143) there is one, and by G10 only one). -/
def HalfStatementII (d : ℕ) (Λ s : ℝ) (k : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
    ∀ e : Vec d, euclideanNorm e = 1 →
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ p ∈ halfSpaceHarmonicSpace (homogenizedMatrix P) e k, ∃ u ∈ halfSpaceGrowthSpace a e k,
        (∀ q ∈ harmonicPolys (homogenizedMatrix P) k, p =ᵐ[volume.restrict (halfSpace e)] q →
          ∀ R : ℝ, 0 < R → IsSolutionHalfBall a e R q u) ∧
        ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - p x) ≤
          C * R ^ (-δ) * scalarRms volume (ball 0 R ∩ halfSpace e) p

/-- The estimate `(iii')_k` on half balls (the form of `StatementIIIPrime`), for zero data and
corrections `φ ∈ A_k(H_e)` with zero trace: the form used by
`implication_346_homogeneous_halfSpace` (filled gap G9; note N2 of report qa-358j). -/
def HalfStatementIIIPrime (d : ℕ) (Λ s : ℝ) (k : ℕ) : Prop :=
  ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 / 2 ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ → ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
    ∀ e : Vec d, euclideanNorm e = 1 →
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
      ∀ R : ℝ, X a ≤ R → ∀ w, IsSolutionHalfBall a e R (fun _ => 0) w →
        ∃ φ ∈ halfSpaceGrowthSpace a e k,
          (∀ R' : ℝ, 0 < R' → IsSolutionHalfBall a e R' (fun _ => 0) φ) ∧
          ∀ r : ℝ, X a ≤ r → r ≤ R →
            scalarRms volume (ball 0 r ∩ halfSpace e) (fun x => w x - φ x) ≤
              C * (r / R) ^ ((k : ℝ) + 1 - δ / 2) * scalarRms volume (ball 0 R ∩ halfSpace e) w

/-! ## The base case -/

/-- **`(i)₀`, `(ii)₀`, `(iii')₀` on half balls** (gap G8), from `HalfSpace338.statementI_zero`
(any `δ`, `C = 0`), `HalfSpace338.statementIIIPrime_zero` with the data `c = 0` (correction
`φ = 0`), and for `(ii)₀`: `p = q` a.e. with `q ∈ Ā_0` constant (G3), and `u = q`. -/
theorem halfStatements_zero {d : ℕ} (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) :
    HalfStatementI d Λ s 0 ∧ HalfStatementII d Λ s 0 ∧ HalfStatementIIIPrime d Λ s 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨CX, hCX, h0⟩ := HalfSpace338.statementI_zero hd hΛ hs hsd
  obtain ⟨δ₁, hδ₁0, hδ₁2, h3⟩ := HalfSpace338.statementIIIPrime_zero hd hΛ hs hsd
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  refine ⟨⟨1 / 2, by norm_num, le_rfl, 0, CX, le_rfl, hCX, fun e he P hP => ?_⟩,
    ⟨1 / 2, by norm_num, le_rfl, 0, CX, le_rfl, hCX, fun e he P hP => ?_⟩,
    ⟨δ₁, hδ₁0, hδ₁2, fun δ hδ0 hδ1 => ?_⟩⟩
  · obtain ⟨X, hXos, hX1, hae⟩ := h0 e he P hP
    refine ⟨X, hXos, hX1, ?_⟩
    filter_upwards [hae] with a ha
    intro u hu
    obtain ⟨p, hp, hb⟩ := ha u hu
    exact ⟨p, hp, fun R hR => hb (1 / 2) 0 le_rfl R hR⟩
  · obtain ⟨X, hXos, hX1, -⟩ := h0 e he P hP
    have hbd : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
      ⟨euclideanSq_le_dot_homogenizedMatrix hP hΛ0 ξ, (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2⟩
    refine ⟨X, hXos, hX1, Eventually.of_forall fun a p hp => ?_⟩
    obtain ⟨q, hq, hpq, -⟩ :=
      HalfSpace338.exists_harmonicPolys_ae_eq_of_mem_halfSpaceHarmonicSpace hd hΛ.le hbd he hp
    obtain ⟨c, hc⟩ := HalfSpace338.eq_const_of_mem_harmonicPolys_zero hq
    have hqc : q = fun _ => c := funext hc
    refine ⟨fun _ => c, HalfSpace338.const_mem_halfSpaceGrowthSpace a he 0 c,
      fun q' hq' hpq' R _ => ?_, fun R _ => ?_⟩
    · rw [← eq_of_ae_eq_halfSpace he hq hq' (hpq.symm.trans hpq'), hqc]
      exact isSolutionHalfBall_const a e R c
    · have h00 : scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => c - p x) =
          scalarRms volume (ball 0 R ∩ halfSpace e) (fun _ => (0 : ℝ)) :=
        scalarRms_halfBall_congr (by filter_upwards [hpq] with x hx; rw [hx, hc, sub_self]) R
      rw [h00]
      unfold scalarRms
      simp
  · obtain ⟨C, CX₃, hC, hCX₃, h⟩ := h3 δ hδ0 hδ1
    refine ⟨C, CX₃, hC, hCX₃, fun e he P hP => ?_⟩
    obtain ⟨X, hXos, hX1, hae⟩ := h e he P hP
    refine ⟨X, hXos, hX1, ?_⟩
    filter_upwards [hae] with a ha
    rintro R hR w ⟨G, hG1, hGdiv, hGvan⟩
    have hv : VanishesOnFrontierWithin (ball 0 R) (halfSpace e) (fun x => w x - 0) G := by
      simpa [HalfSpace338.gradient_const_eq_zero] using hGvan
    refine ⟨fun _ => 0, zero_mem_halfSpaceGrowthSpace a e 0,
      fun R' _ => isSolutionHalfBall_const a e R' 0, fun r hr hrR => ?_⟩
    simpa using ha R hR 0 w G hG1 hGdiv hv r hr hrR

/-! ## The step `(ii)_k ⇒ (ii)_{k+1}` -/

/-- The part of top degree on `E_R`, from the dyadic radii (as in `statementII_succ`): if
`‖u − q‖_{L̲²(E_{2^j r₀})} ⩽ K (2^j r₀)^{−δ} ‖q‖_{L̲²(E_{2^j r₀})}` for every `j`, with `q`
homogeneous of degree `m`, then `‖u − q‖_{L̲²(E_R)} ⩽ 2^{d/2} K 2^m R^{−δ} ‖q‖_{L̲²(E_R)}` for
`R ⩾ r₀` (the `j` with `R ⩽ 2^j r₀ ⩽ 2R`). -/
theorem dyadic_bound {e : Vec (n + 1)} (he : euclideanNorm e = 1) {m : ℕ}
    {qt u : Vec (n + 1) → ℝ} (hqt : ∀ t : ℝ, 0 < t → ∀ x, qt (t • x) = t ^ m * qt x)
    (hqL2 : ∀ r : ℝ, 0 < r → MemLp qt 2 (volume.restrict (ball 0 r ∩ halfSpace e)))
    (huL2 : ∀ r : ℝ, 0 < r → MemLp u 2 (volume.restrict (ball 0 r ∩ halfSpace e)))
    {r₀ K δ : ℝ} (hr₀ : 0 < r₀) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hb : ∀ j : ℕ, scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e) (fun x => u x - qt x) ≤
      K * (2 ^ j * r₀) ^ (-δ) * scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e) qt)
    {R : ℝ} (hR : r₀ ≤ R) :
    scalarRms volume (ball 0 R ∩ halfSpace e) (fun x => u x - qt x) ≤
      2 ^ (((n + 1 : ℕ) : ℝ) / 2) * K * 2 ^ m * R ^ (-δ) *
        scalarRms volume (ball 0 R ∩ halfSpace e) qt := by
  classical
  have hR0 : 0 < R := lt_of_lt_of_le hr₀ hR
  have hex : ∃ j : ℕ, R ≤ 2 ^ j * r₀ := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (R / r₀) (one_lt_two : (1 : ℝ) < 2)
    exact ⟨j, by rw [div_lt_iff₀ hr₀] at hj; linarith⟩
  obtain ⟨j, hjdef⟩ : ∃ j, j = Nat.find hex := ⟨_, rfl⟩
  have hj1 : R ≤ 2 ^ j * r₀ := by rw [hjdef]; exact Nat.find_spec hex
  have hj2 : 2 ^ j * r₀ ≤ 2 * R := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, pow_zero, one_mul]; linarith
    · have h := Nat.find_min hex (show j - 1 < Nat.find hex by rw [← hjdef]; omega)
      push Not at h
      have e2 : (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      rw [e2]; nlinarith
  have hρj : 0 < (2 : ℝ) ^ j * r₀ := by positivity
  have hE := family353_halfBall he hqt hqL2
  have h1 := scalarRms_halfBall_dir_le he hR0 hj1 ((huL2 _ hρj).sub (hqL2 _ hρj)).integrable_sq
  have hratio : (2 ^ j * r₀ / R) ^ (((n + 1 : ℕ) : ℝ) / 2) ≤ 2 ^ (((n + 1 : ℕ) : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) (by rw [div_le_iff₀ hR0]; linarith) (by positivity)
  have hpow : (2 ^ j * r₀ : ℝ) ^ (-δ) ≤ R ^ (-δ) :=
    Real.rpow_le_rpow_of_nonpos hR0 hj1 (by linarith)
  have hhom : scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e) qt ≤
      2 ^ m * scalarRms volume (ball 0 R ∩ halfSpace e) qt := by
    have ht : 0 < 2 ^ j * r₀ / R := by positivity
    have h : scalarRms volume (ball 0 (2 ^ j * r₀ / R * R) ∩ halfSpace e) qt =
        (2 ^ j * r₀ / R) ^ m * scalarRms volume (ball 0 R ∩ halfSpace e) qt := hE.hom _ ht R
    rw [div_mul_cancel₀ _ hR0.ne'] at h
    rw [h]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le
      (by rw [div_le_iff₀ hR0]; linarith) _) (scalarRms_nonneg _ _)
  have hs : (0 : ℝ) ≤ 2 ^ (((n + 1 : ℕ) : ℝ) / 2) := by positivity
  calc _ ≤ 2 ^ (((n + 1 : ℕ) : ℝ) / 2) * (K * (2 ^ j * r₀) ^ (-δ) *
        scalarRms volume (ball 0 (2 ^ j * r₀) ∩ halfSpace e) qt) :=
        h1.trans (mul_le_mul hratio (hb j) (scalarRms_nonneg _ _) hs)
    _ ≤ 2 ^ (((n + 1 : ℕ) : ℝ) / 2) * (K * R ^ (-δ) *
        (2 ^ m * scalarRms volume (ball 0 R ∩ halfSpace e) qt)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hpow hK) hhom
          (scalarRms_nonneg _ _) (mul_nonneg hK (Real.rpow_nonneg hR0.le _))) hs
    _ = _ := by ring

/-- The sum of the two parts on `E_R` (the end of `statementII_succ`): with `q = q_low + q_top`,
`‖q_top‖ ⩽ C' ‖q‖`, the bound `B R^{−δ} ‖q_top‖` for `u_q − q_top` and `C₂ R^{−δ₂} ‖q_low‖`
for `v − q_low`, `R ⩾ 1` and `δ ⩽ δ₂`. -/
theorem sum_bound {E : Set (Vec (n + 1))} {q ql qt uq v : Vec (n + 1) → ℝ}
    (hdec : ∀ x, q x = ql x + qt x) (hq : MemLp q 2 (volume.restrict E))
    (hql : MemLp ql 2 (volume.restrict E)) (hqt : MemLp qt 2 (volume.restrict E))
    (huq : MemLp uq 2 (volume.restrict E)) (hv : MemLp v 2 (volume.restrict E))
    {B C' C₂ δ δ₂ R : ℝ} (hB : 0 ≤ B) (hC₂ : 0 ≤ C₂) (hR : 1 ≤ R) (hδ : δ ≤ δ₂)
    (hct : scalarRms volume E qt ≤ C' * scalarRms volume E q)
    (h1 : scalarRms volume E (fun x => uq x - qt x) ≤ B * R ^ (-δ) * scalarRms volume E qt)
    (h2 : scalarRms volume E (fun x => v x - ql x) ≤ C₂ * R ^ (-δ₂) * scalarRms volume E ql) :
    scalarRms volume E (fun x => uq x + v x - q x) ≤
      (B * C' + C₂ * (1 + C')) * R ^ (-δ) * scalarRms volume E q := by
  have hRδ : 0 ≤ R ^ (-δ) := Real.rpow_nonneg (by linarith) _
  have hpow : R ^ (-δ₂) ≤ R ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hsplit := scalarRms_add_le (f := fun x => uq x - qt x) (g := fun x => v x - ql x)
    (huq.sub hqt) (hv.sub hql)
  have e1 : (fun x => (uq x - qt x) + (v x - ql x)) = fun x => uq x + v x - q x :=
    funext fun x => by rw [hdec x]; ring
  rw [e1] at hsplit
  have hcl : scalarRms volume E ql ≤ (1 + C') * scalarRms volume E q := by
    have h := scalarRms_le_add_of_sub hq hql
    rw [show (fun x => q x - ql x) = qt from funext fun x => by rw [hdec x]; ring] at h
    linarith
  calc _ ≤ B * R ^ (-δ) * scalarRms volume E qt + C₂ * R ^ (-δ₂) * scalarRms volume E ql :=
        hsplit.trans (add_le_add h1 h2)
    _ ≤ B * R ^ (-δ) * (C' * scalarRms volume E q) +
        C₂ * R ^ (-δ) * ((1 + C') * scalarRms volume E q) :=
        add_le_add (mul_le_mul_of_nonneg_left hct (mul_nonneg hB hRδ))
          (mul_le_mul (mul_le_mul_of_nonneg_left hpow hC₂) hcl (scalarRms_nonneg _ _)
            (mul_nonneg hC₂ hRδ))
    _ = _ := by ring

/-- **(3.46) on half balls above a random scale, for every `p ∈ Ā_{k+1}(H_e)`** (plan row H10c,
gap G9): `(i)_k`, `(ii)_k` and `(iii')_k` on half balls give `(ii)_{k+1}` on half balls. The
proof of `statementII_succ` on `E_R`, step by step: `δ = min(δ₁, δ₂, δ₃, γ)`; (3.52) on half
balls (`HalfSpace352.equation_3_52_halfSpace`); the random scale `max(X₁, X₂, X₃, X₅, H)`; then,
for `p ∈ Ā_{k+1}(H_e)`, `p = q` a.e. on `H_e` with `q ∈ Ā_{k+1}` ((3.143), gap G3), `q` = (sum of
the homogeneous parts of degree `⩽ k`, in `Ā_k ⊆ Ā_k(H_e)`) + (part of degree `k+1`); the second
by `implication_346_homogeneous_halfSpace` (its growth hypothesis by
`growth_halfSpaceHarmonicSpace`), the first by `(ii)_k`, and `u = u_q + v`. Filled gap (G9): the
trace of `u` is `q` (the traces add), and the zero-data form of `(iii')_k`. -/
theorem statementII_succ_halfSpace {d : ℕ} (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ}
    (hs : 0 < s) (hsd : s < d) {k : ℕ} (hI : HalfStatementI d Λ s k)
    (hII : HalfStatementII d Λ s k) (hIII : HalfStatementIIIPrime d Λ s k) :
    HalfStatementII d Λ s (k + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  obtain ⟨δ₁, hδ₁0, hδ₁2, C₁, CX₁, hC₁, hCX₁, hi1⟩ := hI
  obtain ⟨δ₂, hδ₂0, -, C₂, CX₂, hC₂, hCX₂, hii1⟩ := hII
  obtain ⟨δ₃, hδ₃0, -, hiii⟩ := hIII
  obtain ⟨γ, hγ, C52, CX52, hCX52, hC52, h352⟩ :=
    HalfSpace352.equation_3_52_halfSpace hd hΛ hs hsd
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (min δ₁ δ₂) (min δ₃ γ) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδdef]; exact lt_min (lt_min hδ₁0 hδ₂0) (lt_min hδ₃0 hγ)
  have hδ1 : δ ≤ δ₁ := by rw [hδdef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δ₂ := by rw [hδdef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ δ₃ := by rw [hδdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδγ : δ ≤ γ := by rw [hδdef]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hδh : δ ≤ 1 / 2 := hδ1.trans hδ₁2
  obtain ⟨C₃, CX₃, hC₃, hCX₃, hiii3⟩ := hiii δ hδ0 hδ3
  obtain ⟨C27, hC27, h27⟩ := growth_halfSpaceHarmonicSpace hd hΛ.le k
  obtain ⟨K, hK, h346⟩ := implication_346_homogeneous_halfSpace (n := n) (k := k + 1) (by omega)
    hδ0 (by linarith) (hC52 (k + 1)) hC₃ hC27
  obtain ⟨H, hH1, hHs⟩ := exists_scale_rpow_le C₁ (by norm_num : (0 : ℝ) < 1 / 2) hδ0
  obtain ⟨Cc, hCc, hcomp⟩ := scalarRms_homogeneousComponents_halfBall (n := n) (k + 1)
  refine ⟨δ, hδ0, hδh, 2 ^ (((n + 1 : ℕ) : ℝ) / 2) * K * 2 ^ (k + 1) * Cc + C₂ * (1 + Cc),
    (2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max ((2 : ℝ) ^ s⁻¹ * max CX₁ CX₂)
      ((2 : ℝ) ^ s⁻¹ * max CX₃ CX52)) (H / Real.log 2 ^ s⁻¹), by positivity, by positivity,
    fun e he P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨X₁, hX₁os, hX₁1, hX₁ae⟩ := hi1 e he P hP
  obtain ⟨X₂, hX₂os, hX₂1, hX₂ae⟩ := hii1 e he P hP
  obtain ⟨X₃, hX₃os, hX₃1, hX₃ae⟩ := hiii3 e he P hP
  obtain ⟨X₅, hX₅os, hX₅1, hX₅ae⟩ := h352 P hP
  have hHos : OsBound P (fun _ => H) s (H / Real.log 2 ^ s⁻¹) :=
    osBound_of_le_const measurable_const hs (by linarith) (Eventually.of_forall fun _ => le_rfl)
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hP hΛ0 ξ, (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2⟩
  refine ⟨fun a => max (max (max (X₁ a) (X₂ a)) (max (X₃ a) (X₅ a))) H,
    osBound_max (osBound_max (osBound_max hX₁os hX₂os) (osBound_max hX₃os hX₅os)) hHos,
    fun a => le_max_of_le_right hH1, ?_⟩
  filter_upwards [hX₁ae, hX₂ae, hX₃ae, hX₅ae] with a ha1 ha2 ha3 ha5
  intro p hp
  obtain ⟨r₀, hr₀def⟩ : ∃ r₀, r₀ = max (max (max (X₁ a) (X₂ a)) (max (X₃ a) (X₅ a))) H :=
    ⟨_, rfl⟩
  have hX₁r : X₁ a ≤ r₀ := by
    rw [hr₀def]; exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hX₂r : X₂ a ≤ r₀ := by
    rw [hr₀def]; exact le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hX₃r : X₃ a ≤ r₀ := by
    rw [hr₀def]; exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have hX₅r : X₅ a ≤ r₀ := by
    rw [hr₀def]; exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have hHr : H ≤ r₀ := by rw [hr₀def]; exact le_max_right _ _
  have hr₀1 : 1 ≤ r₀ := hH1.trans hHr
  have hr₀ : 0 < r₀ := by linarith
  -- (3.143): `p = q` a.e. on `H_e`, `q ∈ Ā_{k+1}`; the parts of `q`
  obtain ⟨q, hq, hpq, -⟩ :=
    HalfSpace338.exists_harmonicPolys_ae_eq_of_mem_halfSpaceHarmonicSpace hd hΛ.le hbd he hp
  obtain ⟨⟨Q, hQ, hQe⟩, -⟩ := id hq
  have hqA := homogeneousComponent_mem_harmonicPolys hq hQ hQe (k + 1)
  have hqhom : ∀ t : ℝ, 0 < t → ∀ x, eval (t • x) (homogeneousComponent (k + 1) Q) =
      t ^ (k + 1) * eval x (homogeneousComponent (k + 1) Q) :=
    fun t _ x => PDE.eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous (k + 1) Q) t x
  have hLA : (fun x => ∑ m ∈ Finset.range (k + 1), eval x (homogeneousComponent m Q)) ∈
      harmonicPolys (homogenizedMatrix P) k :=
    finset_sum_mem_harmonicPolys _ fun m hm => harmonicPolys_mono
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
      (homogeneousComponent_mem_harmonicPolys hq hQ hQe m)
  have hqdec : ∀ x, q x = (∑ m ∈ Finset.range (k + 1), eval x (homogeneousComponent m Q)) +
      eval x (homogeneousComponent (k + 1) Q) := fun x => by
    rw [hQe x, eval_eq_sum_homogeneousComponent hQ, Finset.sum_range_succ]
  -- the part of degree `k + 1`, by (3.46) on half balls
  obtain ⟨uq, huq, huqtr, hbq⟩ := h346 hΛ.le a (homogenizedMatrix P) e he
    (fun x => eval x (homogeneousComponent (k + 1) Q)) hqA hqhom r₀ C₁ hr₀ hC₁ (hHs r₀ hHr)
    (fun r hr => by
      obtain ⟨u, G, h1, h2, h3, hb⟩ := ha5 e he (k + 1) r (hX₅r.trans hr) _ hqA
      refine ⟨u, ⟨G, h1, h2, h3⟩, hb.trans ?_⟩
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (hC52 (k + 1)))
        (scalarRms_nonneg _ _)
      exact Real.rpow_le_rpow_of_exponent_le (hr₀1.trans hr) (by linarith))
    (fun R hR w hw => by
      obtain ⟨φ, hφ, hφtr, hb⟩ := ha3 R (hX₃r.trans hR) w hw
      refine ⟨φ, hφ, hφtr, fun r hr hrR => ?_⟩
      have e : ((k + 1 : ℕ) : ℝ) - δ / 2 = (k : ℝ) + 1 - δ / 2 := by push_cast; ring
      rw [e]
      exact hb r (hX₃r.trans hr) hrR)
    (fun φ hφ => by
      obtain ⟨p', hp', hb⟩ := ha1 φ hφ
      refine ⟨p', hp', fun R hR => (hb R (hX₁r.trans hR)).trans ?_⟩
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC₁) (scalarRms_nonneg _ _)
      exact Real.rpow_le_rpow_of_exponent_le (hr₀1.trans hR) (by linarith))
    (fun p' hp' t ρ hρ ht => h27 _ hbd e he p' hp' t ρ hρ ht)
  -- the part of degree at most `k`, by `(ii)_k`
  obtain ⟨v, hv, hvtr, hbv⟩ :=
    ha2 _ (HalfSpace338.mem_halfSpaceHarmonicSpace_of_mem_harmonicPolys he hLA)
  have hvtr' := hvtr _ hLA Filter.EventuallyEq.rfl
  refine ⟨fun x => uq x + v x,
    add_mem_halfSpaceGrowthSpace huq (halfSpaceGrowthSpace_succ hv), ?_, fun R hR' => ?_⟩
  · -- the trace of `u` is `q`
    intro q' hq' hpq' R hR
    rw [← eq_of_ae_eq_halfSpace he hq hq' (hpq.symm.trans hpq'),
      show q = fun x => eval x (homogeneousComponent (k + 1) Q) +
        ∑ m ∈ Finset.range (k + 1), eval x (homogeneousComponent m Q) from
        funext fun x => by rw [hqdec x, add_comm]]
    exact (huqtr R hR).add (differentiable_of_mem_harmonicPolys hqA)
      (differentiable_of_mem_harmonicPolys hLA) (hvtr' R hR)
  · have hR : r₀ ≤ R := by rw [hr₀def]; exact hR'
    have hR0 : 0 < R := lt_of_lt_of_le hr₀ hR
    have hL2 : ∀ {f : Vec (n + 1) → ℝ} {g : Vec (n + 1) → ℝ},
        (∀ R : ℝ, 0 < R → IsSolutionHalfBall a e R g f) →
        ∀ r : ℝ, 0 < r → MemLp f 2 (volume.restrict (ball 0 r ∩ halfSpace e)) := fun h r hr => by
      obtain ⟨G, hG⟩ := h r hr
      exact hG.1.1
    have hsub : ∀ {f : Vec (n + 1) → ℝ}, MemLp f 2 (volume.restrict (ball (0 : Vec (n + 1)) R)) →
        MemLp f 2 (volume.restrict (ball 0 R ∩ halfSpace e)) := fun h =>
      h.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
    have hqL2 : MemLp q 2 (volume.restrict (ball 0 R ∩ halfSpace e)) := by
      rw [show q = fun x => eval x Q from funext hQe]; exact (memLp_eval_halfBall Q e R).1
    have hct : scalarRms volume (ball 0 R ∩ halfSpace e)
        (fun x => eval x (homogeneousComponent (k + 1) Q)) ≤
        Cc * scalarRms volume (ball 0 R ∩ halfSpace e) q := by
      have h := (hcomp e he Q hQ R hR0).2
      have hs1 := Finset.single_le_sum (f := fun m => scalarRms volume (ball 0 R ∩ halfSpace e)
        (fun x => eval x (homogeneousComponent m Q)))
        (fun i _ => scalarRms_nonneg _ _) (by simp : k + 1 ∈ Finset.range (k + 1 + 1))
      rw [show (fun x => eval x Q) = q from funext fun x => (hQe x).symm] at h
      exact hs1.trans h
    have hb := sum_bound hqdec hqL2 (hsub (hLA.2 R hR0).1) (hsub (hqA.2 R hR0).1)
      (hL2 huqtr R hR0) (hL2 hvtr' R hR0) (by positivity) hC₂ (hr₀1.trans hR) hδ2 hct
      (dyadic_bound he hqhom (fun r _ => (memLp_eval_halfBall _ e r).1)
        (hL2 huqtr) hr₀ hK hδ0.le hbq hR) (hbv R (hX₂r.trans hR))
    rw [scalarRms_halfBall_congr hpq R,
      scalarRms_halfBall_congr (g := fun x => uq x + v x - q x)
        (by filter_upwards [hpq] with x hx; rw [hx]) R]
    exact hb.trans_eq (by ring)

/-- **`(ii)₁` on half balls** (plan row H10c): `statementII_succ_halfSpace` at `k = 0`, with the
inputs `(i)₀`, `(ii)₀`, `(iii')₀` of `halfStatements_zero`. -/
theorem halfStatementII_one {d : ℕ} (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) : HalfStatementII d Λ s 1 := by
  obtain ⟨hI, hII, hIII⟩ := halfStatements_zero hd hΛ hs hsd
  exact statementII_succ_halfSpace hd hΛ hs hsd hI hII hIII

end HalfSpace346

end QSH
