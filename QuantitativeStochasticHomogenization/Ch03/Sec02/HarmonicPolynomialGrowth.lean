import QuantitativeStochasticHomogenization.Ch03.Sec02.HarmonicPolynomials
import QuantitativeStochasticHomogenization.Ch03.Sec02.Lemma34
import QuantitativeStochasticHomogenization.Ch03.Sec03.ScalarRmsCalculus
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleDeviationBound
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallScaling
import PDEFoundation.Monotonicity.Core.Homogeneous

/-!
# The growth of polynomials and (3.24) on the printed range

Armstrong–Kuusi–Mourrat, Section 3.2.

* (3.27) for polynomials centered at the origin (`scalarRms_homogeneousComponents_zero`): the
  homogeneous components of a polynomial `Q` of degree at most `k` satisfy
  `‖Q‖ ≤ ∑_m ‖Q_m‖ ≤ C ‖Q‖` in `L̲²(B_r)`, with `C(k, d)`; by homogeneity `Q(t v) = ∑_i t^i Q_i(v)`,
  so each component is a fixed combination of `Q(t_j ·)` for `k + 1` distinct `t_j ∈ (0, 1]`.
  Consequently `‖Q‖_{L̲²(B_s)} ≤ C (s/t)^k ‖Q‖_{L̲²(B_t)}` for `0 < t ≤ s`
  (`scalarRms_poly_growth`).
* **(3.24) on the printed range** (`exists_harmonicPoly_scalarRms_ball_le_half`): for `h`
  `A`-harmonic in `B_ρ` there is `q ∈ Ā_k` with
  `‖h - q‖_{L̲²(B_t)} ≤ C (t/ρ)^{k+1} ‖h‖_{L̲²(B_ρ)}` for every `t ∈ (0, ρ/2]`, as printed. The
  library's `exists_harmonicPoly_scalarRms_ball_le` gives it for
  `t ≤ t₀ = ρ/(4√Λ)` (the change of variables to the Laplacian); for `t ∈ (t₀, ρ/2]`
  (fill) `(t/ρ)^{k+1} ≥ (4√Λ)^{-(k+1)}`, and `‖h - q‖_{L̲²(B_t)} ≤ ‖h‖_{L̲²(B_t)} + ‖q‖_{L̲²(B_t)}`
  with `‖q‖_{L̲²(B_t)} ≤ C (t/t₀)^k ‖q‖_{L̲²(B_{t₀})}` and `‖q‖_{L̲²(B_{t₀})}` bounded by the small
  range.
-/

open MeasureTheory Filter Set Topology
open scoped Pointwise

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

theorem abs_eval_mvPolynomial_le {P : MvPolynomial (Fin d) ℝ} {k : ℕ} (hP : P.totalDegree ≤ k) {r : ℝ}
    (hr : 1 ≤ r) {x : Vec d} (hx : euclideanNorm x ≤ r) :
    |MvPolynomial.eval x P| ≤ (∑ s ∈ P.support, |P.coeff s|) * r ^ k := by
  have hxi : ∀ i, |x i| ≤ r := fun i => by
    have h : x i ^ 2 ≤ euclideanSq x := by
      rw [euclideanSq, dot, sq]
      exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    exact (Real.abs_le_sqrt h).trans hx
  conv_lhs => rw [P.as_sum, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [MvPolynomial.eval_monomial, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Finsupp.prod, Finset.abs_prod]
  calc ∏ i ∈ s.support, |x i ^ s i| ≤ ∏ i ∈ s.support, r ^ s i :=
        by
          gcongr with i hi
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hxi i) _
    _ = r ^ (s.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ r ^ k := pow_le_pow_right₀ hr ((MvPolynomial.le_totalDegree hs).trans hP)

theorem memLp_eval_ball (P : MvPolynomial (Fin d) ℝ) (r : ℝ) :
    MemLp (fun x => MvPolynomial.eval x P) 2 (volume.restrict (ball (0 : Vec d) r)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Vec d) r)) :=
    isFiniteMeasure_restrict.mpr (volume_ball_ne_top' 0 r)
  refine MemLp.of_bound (MvPolynomial.continuous_eval P).aestronglyMeasurable
    ((∑ s ∈ P.support, |P.coeff s|) * max r 1 ^ P.totalDegree) ?_
  refine (ae_restrict_iff' (measurableSet_ball' 0 r)).2 (Eventually.of_forall fun x hx => ?_)
  rw [Real.norm_eq_abs]
  exact abs_eval_mvPolynomial_le le_rfl (le_max_right r 1)
    ((mem_ball_zero_iff'.1 hx).le.trans (le_max_left r 1))

theorem eval_eq_sum_homogeneousComponent {Q : MvPolynomial (Fin d) ℝ} {k : ℕ}
    (hQ : Q.totalDegree ≤ k) (v : Vec d) :
    MvPolynomial.eval v Q =
      ∑ i ∈ Finset.range (k + 1), MvPolynomial.eval v (MvPolynomial.homogeneousComponent i Q) := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent Q]
  rw [map_sum]
  refine Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
    fun i hi hni => ?_
  rw [MvPolynomial.homogeneousComponent_eq_zero, map_zero]
  simp only [Finset.mem_range] at hi hni
  omega

theorem eval_smul_eq_sum {Q : MvPolynomial (Fin d) ℝ} {k : ℕ} (hQ : Q.totalDegree ≤ k) (t : ℝ)
    (v : Vec d) :
    MvPolynomial.eval (t • v) Q = ∑ i ∈ Finset.range (k + 1),
      t ^ i * MvPolynomial.eval v (MvPolynomial.homogeneousComponent i Q) := by
  rw [eval_eq_sum_homogeneousComponent hQ]
  exact Finset.sum_congr rfl fun i _ => PDE.eval_smul_of_isHomogeneous
    (MvPolynomial.homogeneousComponent_isHomogeneous i Q) t v

/-- The homogeneous components of a polynomial of degree at most `k` are fixed combinations of its
dilates by `t_j ∈ (0, 1]`. -/
theorem exists_vandermonde_combination (k : ℕ) :
    ∃ (t : Fin (k + 1) → ℝ) (L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ), (∀ j, 0 < t j) ∧
      (∀ j, t j ≤ 1) ∧
      ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k → ∀ (m : Fin (k + 1)) (x : Vec d),
        MvPolynomial.eval x (MvPolynomial.homogeneousComponent (m : ℕ) Q) =
          ∑ j, L m j * MvPolynomial.eval (t j • x) Q := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (k + 1) → ℝ, t = fun j : Fin (k + 1) => (((j : ℕ) : ℝ) + 1) / (k + 1) :=
    ⟨_, rfl⟩
  have ht0 : ∀ j, 0 < t j := fun j => by rw [ht]; positivity
  have ht1 : ∀ j, t j ≤ 1 := fun j => by
    rw [ht, div_le_one (by positivity)]
    have := j.isLt
    have : ((j : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hinj : Function.Injective t := fun i j hij => by
    rw [ht] at hij
    simp only at hij
    have h := (div_left_inj' (by positivity : ((k : ℝ) + 1) ≠ 0)).1 hij
    exact Fin.ext (by exact_mod_cast (add_right_cancel h))
  obtain ⟨L, hL⟩ : ∃ L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ, L = (Matrix.vandermonde t)⁻¹ :=
    ⟨_, rfl⟩
  have hdet : (Matrix.vandermonde t).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 hinj
  have hLV : L * Matrix.vandermonde t = 1 := by
    rw [hL]; exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)
  have hdelta : ∀ m i : Fin (k + 1), ∑ j, L m j * t j ^ (i : ℕ) = if m = i then 1 else 0 := by
    intro m i
    have h := congrFun (congrFun hLV m) i
    simp only [Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.one_apply] at h
    exact h
  refine ⟨t, L, ht0, ht1, fun Q hQ m x => ?_⟩
  simp_rw [eval_smul_eq_sum hQ, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, ← Finset.sum_mul, hdelta]
  simp

/-- **(3.27) for polynomials, centered at the origin**: the homogeneous components of a polynomial
of degree at most `k` satisfy `‖Q‖ ≤ ∑_m ‖Q_m‖ ≤ C ‖Q‖` in `L̲²(B_r)`, with `C(k, d)`. -/
theorem scalarRms_homogeneousComponents_zero (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k → ∀ r : ℝ, 0 < r →
      scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q) ≤
        ∑ m ∈ Finset.range (k + 1), scalarRms volume (ball 0 r)
          (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) ∧
      ∑ m ∈ Finset.range (k + 1), scalarRms volume (ball 0 r)
          (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) ≤
        C * scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q) := by
  obtain ⟨t, L, ht0, ht1, hcomb⟩ := exists_vandermonde_combination (d := d) k
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = ∑ m : Fin (k + 1), ∑ j : Fin (k + 1),
      |L m j| * Real.sqrt ((1 / t j) ^ d) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hC]; positivity
  refine ⟨C, hC0, fun Q hQ r hr => ⟨?_, ?_⟩⟩
  · have e : (fun x => MvPolynomial.eval x Q) = fun x => ∑ m ∈ Finset.range (k + 1),
        (1 : ℝ) * MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q) := by
      funext x; rw [eval_eq_sum_homogeneousComponent hQ]; simp
    rw [e]
    refine (scalarRms_finset_sum_le _ (fun m => memLp_eval_ball _ r) _).trans (le_of_eq ?_)
    simp
  · -- each component is a combination of the dilates `Q(t_j ·)`
    have hcomp : ∀ m : Fin (k + 1), (fun x => MvPolynomial.eval x
        (MvPolynomial.homogeneousComponent (m : ℕ) Q)) =
        fun x => ∑ j ∈ Finset.univ, L m j * MvPolynomial.eval (t j • x) Q := by
      intro m
      funext x
      exact hcomb Q hQ m x
    have hdil : ∀ j : Fin (k + 1), scalarRms volume (ball 0 r)
        (fun x => MvPolynomial.eval (t j • x) Q) ≤
        Real.sqrt ((1 / t j) ^ d) * scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q) := by
      intro j
      have e : scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval (t j • x) Q) =
          scalarRms volume (t j • ball 0 r) (fun z => MvPolynomial.eval z Q) :=
        TwoScale.scalarRms_comp_smul (ht0 j) _ (fun z => MvPolynomial.eval z Q)
      rw [e, smul_ball_zero (ht0 j)]
      have h := scalarRms_ball_le (mul_pos (ht0 j) hr)
        (by nlinarith [ht1 j] : t j * r ≤ r) (memLp_eval_ball Q r)
      rwa [show r / (t j * r) = 1 / t j by field_simp] at h
    have hmem : ∀ j : Fin (k + 1), MemLp (fun x => MvPolynomial.eval (t j • x) Q) 2
        (volume.restrict (ball (0 : Vec d) r)) := fun j => by
      obtain ⟨Q', -, hQ'⟩ := exists_poly_comp_mulVec (t j • (1 : Matrix (Fin d) (Fin d) ℝ)) Q
      have e : (fun x => MvPolynomial.eval (t j • x) Q) = fun x => MvPolynomial.eval x Q' := by
        funext x; rw [hQ', Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [e]; exact memLp_eval_ball Q' r
    rw [← Fin.sum_univ_eq_sum_range (fun m => scalarRms volume (ball 0 r)
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)))]
    calc ∑ m : Fin (k + 1), scalarRms volume (ball 0 r)
          (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent (m : ℕ) Q))
        ≤ ∑ m : Fin (k + 1), ∑ j : Fin (k + 1), |L m j| * (Real.sqrt ((1 / t j) ^ d) *
            scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [hcomp m]
          refine (scalarRms_finset_sum_le _ hmem _).trans (Finset.sum_le_sum fun j _ => ?_)
          exact mul_le_mul_of_nonneg_left (hdil j) (abs_nonneg _)
      _ = C * scalarRms volume (ball 0 r) (fun x => MvPolynomial.eval x Q) := by
          rw [hC, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring

/-- The growth of a polynomial of degree at most `k`, from (3.27):
`‖Q‖_{L̲²(B_s)} ≤ C (s/t)^k ‖Q‖_{L̲²(B_t)}` for `0 < t ≤ s`. -/
theorem scalarRms_poly_growth (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k → ∀ t s : ℝ, 0 < t → t ≤ s →
      scalarRms volume (ball 0 s) (fun x => MvPolynomial.eval x Q) ≤
        C * (s / t) ^ k * scalarRms volume (ball 0 t) (fun x => MvPolynomial.eval x Q) := by
  obtain ⟨C, hC0, h27⟩ := scalarRms_homogeneousComponents_zero (d := d) k
  refine ⟨C, hC0, fun Q hQ t s ht hts => ?_⟩
  have hs : 0 < s := lt_of_lt_of_le ht hts
  have hc : 0 < s / t := div_pos hs ht
  have hc1 : 1 ≤ s / t := (one_le_div ht).2 hts
  have hscale : ∀ m, scalarRms volume (ball 0 s)
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) =
      (s / t) ^ m * scalarRms volume (ball 0 t)
        (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) := fun m => by
    have hball : ball (0 : Vec d) s = (s / t) • ball 0 t := by
      rw [smul_ball_zero hc, div_mul_cancel₀ s ht.ne']
    have e := TwoScale.scalarRms_comp_smul hc (ball (0 : Vec d) t)
      (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q))
    rw [← hball] at e
    rw [← e]
    have e2 : (fun y => MvPolynomial.eval ((s / t) • y) (MvPolynomial.homogeneousComponent m Q)) =
        fun y => (s / t) ^ m * MvPolynomial.eval y (MvPolynomial.homogeneousComponent m Q) := by
      funext y
      exact PDE.eval_smul_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous m Q) _ y
    rw [e2, scalarRms_const_mul, abs_of_pos (pow_pos hc m)]
  obtain ⟨h1, -⟩ := h27 Q hQ s hs
  obtain ⟨-, h2⟩ := h27 Q hQ t ht
  calc scalarRms volume (ball 0 s) (fun x => MvPolynomial.eval x Q)
      ≤ ∑ m ∈ Finset.range (k + 1), scalarRms volume (ball 0 s)
          (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) := h1
    _ ≤ ∑ m ∈ Finset.range (k + 1), (s / t) ^ k * scalarRms volume (ball 0 t)
          (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) := by
        refine Finset.sum_le_sum fun m hm => ?_
        rw [hscale m]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ hc1 (by have := Finset.mem_range.1 hm; omega)) (scalarRms_nonneg _ _)
    _ = (s / t) ^ k * ∑ m ∈ Finset.range (k + 1), scalarRms volume (ball 0 t)
          (fun x => MvPolynomial.eval x (MvPolynomial.homogeneousComponent m Q)) := by
        rw [Finset.mul_sum]
    _ ≤ (s / t) ^ k * (C * scalarRms volume (ball 0 t) (fun x => MvPolynomial.eval x Q)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- **(3.24) for `A`-harmonic functions on balls, on the printed range `t ∈ (0, ρ/2]`**: for a
symmetric `A` with `1 ≤ A ≤ Λ` and `h` `A`-harmonic in `B_ρ`, there is `q ∈ Ā_k` with
`‖h - q‖_{L̲²(B_t)} ≤ C (t/ρ)^{k+1} ‖h‖_{L̲²(B_ρ)}` for every `t ∈ (0, ρ/2]`, with `C(k, d, Λ)`.
For `t ≤ ρ/(4√Λ)` this is `exists_harmonicPoly_scalarRms_ball_le`; for `t ∈ (ρ/(4√Λ), ρ/2]` (fill)
the triangle inequality, the growth of the polynomial `q` (`scalarRms_poly_growth`) from
`t₀ = ρ/(4√Λ)` to `t`, and `(t/ρ)^{k+1} ≥ (4√Λ)^{-(k+1)}`. -/
theorem exists_harmonicPoly_scalarRms_ball_le_half (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) (k : ℕ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∀ ρ : ℝ, 0 < ρ → ∀ h : Vec d → ℝ, IsL2HarmonicOn A (ball 0 ρ) h →
      ∃ q ∈ harmonicPolys A k, ∀ t : ℝ, 0 < t → t ≤ ρ / 2 →
        scalarRms volume (ball 0 t) (fun x => h x - q x) ≤
          C₁ * (t / ρ) ^ (k + 1) * scalarRms volume (ball 0 ρ) h := by
  obtain ⟨C₀, hC₀, happ⟩ := exists_harmonicPoly_scalarRms_ball_le hd hΛ k
  obtain ⟨Cg, hCg, hgrow⟩ := scalarRms_poly_growth (d := d) k
  have hsΛ1 : 1 ≤ Real.sqrt Λ := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hΛ
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 4 * Real.sqrt Λ := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hL]; linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = Real.sqrt (L ^ d) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; exact Real.sqrt_nonneg _
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = S + Cg * L ^ k * (S + C₀) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨C₀ + K * L ^ (k + 1), by positivity, fun A hsym hA ρ hρ h hh => ?_⟩
  obtain ⟨q, hq, hqb⟩ := happ A hsym hA ρ hρ h hh
  refine ⟨q, hq, fun t ht htρ => ?_⟩
  set N := scalarRms volume (ball 0 ρ) h with hNdef
  have hN0 : 0 ≤ N := scalarRms_nonneg _ _
  have htρ0 : 0 ≤ (t / ρ) ^ (k + 1) := by positivity
  by_cases hsmall : t ≤ ρ / (4 * Real.sqrt Λ)
  · calc scalarRms volume (ball 0 t) (fun x => h x - q x) ≤ C₀ * (t / ρ) ^ (k + 1) * N :=
          hqb t ht hsmall
      _ ≤ (C₀ + K * L ^ (k + 1)) * (t / ρ) ^ (k + 1) * N := by
          have : C₀ ≤ C₀ + K * L ^ (k + 1) := le_add_of_nonneg_right (by positivity)
          gcongr
  · -- the range `ρ/(4√Λ) < t ≤ ρ/2` (fill)
    rw [not_le] at hsmall
    rw [← hL] at hsmall
    obtain ⟨t₀, ht₀def⟩ : ∃ t₀ : ℝ, t₀ = ρ / L := ⟨_, rfl⟩
    have ht₀ : 0 < t₀ := by rw [ht₀def]; exact div_pos hρ hL0
    have ht₀t : t₀ ≤ t := by rw [ht₀def]; exact hsmall.le
    have htρ' : t ≤ ρ := by linarith
    have hρL : ρ < L * t := by rwa [div_lt_iff₀ hL0, mul_comm] at hsmall
    have hhρ : MemLp h 2 (volume.restrict (ball (0 : Vec d) ρ)) := hh.1
    obtain ⟨Q, hQdeg, hQ⟩ := hq.1
    have hqt : MemLp q 2 (volume.restrict (ball (0 : Vec d) t)) := (hq.2 t ht).1
    have hqt₀ : MemLp q 2 (volume.restrict (ball (0 : Vec d) t₀)) := (hq.2 t₀ ht₀).1
    have hht : MemLp h 2 (volume.restrict (ball (0 : Vec d) t)) :=
      hhρ.mono_measure (Measure.restrict_mono (ball_zero_subset_ball_zero htρ') le_rfl)
    have ht₀ρ : t₀ ≤ ρ := ht₀t.trans htρ'
    have hht₀ : MemLp h 2 (volume.restrict (ball (0 : Vec d) t₀)) :=
      hhρ.mono_measure (Measure.restrict_mono (ball_zero_subset_ball_zero ht₀ρ) le_rfl)
    -- `‖h‖_{L̲²(B_t)} ≤ S N`
    have h2 : scalarRms volume (ball 0 t) h ≤ S * N := by
      refine (scalarRms_ball_le ht htρ' hhρ).trans (mul_le_mul_of_nonneg_right ?_ hN0)
      rw [hS]
      refine Real.sqrt_le_sqrt (pow_le_pow_left₀ (div_nonneg hρ.le ht.le) ?_ d)
      rw [div_le_iff₀ ht]
      exact hρL.le
    -- `‖q‖_{L̲²(B_{t₀})} ≤ (S + C₀) N`
    have h4 : scalarRms volume (ball 0 t₀) q ≤ (S + C₀) * N := by
      have hsub := scalarRms_sub_le (g := fun x => h x - q x) hht₀ (hht₀.sub hqt₀)
      have e : (fun x => h x - (h x - q x)) = q := by funext x; ring
      rw [e] at hsub
      have ha : scalarRms volume (ball 0 t₀) h ≤ S * N := by
        refine (scalarRms_ball_le ht₀ ht₀ρ hhρ).trans (le_of_eq ?_)
        rw [hS, ht₀def, div_div_cancel₀ hρ.ne']
      have hb : scalarRms volume (ball 0 t₀) (fun x => h x - q x) ≤ C₀ * N := by
        refine (hqb t₀ ht₀ (by rw [ht₀def, hL])).trans ?_
        have h1 : (t₀ / ρ) ^ (k + 1) ≤ 1 :=
          pow_le_one₀ (div_nonneg ht₀.le hρ.le) ((div_le_one hρ).2 ht₀ρ)
        have := mul_le_mul_of_nonneg_left h1 hC₀
        nlinarith
      linarith
    -- the growth of `q` from `t₀` to `t`
    have h3 : scalarRms volume (ball 0 t) q ≤ Cg * L ^ k * ((S + C₀) * N) := by
      have hqe : q = fun x => MvPolynomial.eval x Q := funext hQ
      have hg := hgrow Q hQdeg t₀ t ht₀ ht₀t
      rw [← hqe] at hg
      have htt₀ : t / t₀ ≤ L := by
        rw [ht₀def, div_div_eq_mul_div, div_le_iff₀ hρ]
        nlinarith
      have hpow : (t / t₀) ^ k ≤ L ^ k :=
        pow_le_pow_left₀ (div_nonneg ht.le ht₀.le) htt₀ k
      calc scalarRms volume (ball 0 t) q ≤ Cg * (t / t₀) ^ k * scalarRms volume (ball 0 t₀) q := hg
        _ ≤ Cg * L ^ k * ((S + C₀) * N) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow hCg) h4 (scalarRms_nonneg _ _) (by positivity)
    have hmain : scalarRms volume (ball 0 t) (fun x => h x - q x) ≤ K * N := by
      have h1 := scalarRms_sub_le hht hqt
      rw [hK]
      nlinarith
    have hLt : 1 ≤ (L * (t / ρ)) ^ (k + 1) := by
      refine one_le_pow₀ ?_
      rw [mul_div_assoc', le_div_iff₀ hρ, one_mul]
      exact hρL.le
    calc scalarRms volume (ball 0 t) (fun x => h x - q x) ≤ K * N := hmain
      _ ≤ K * (L * (t / ρ)) ^ (k + 1) * N := by
          have := mul_le_mul_of_nonneg_left hLt hK0
          nlinarith
      _ = K * L ^ (k + 1) * (t / ρ) ^ (k + 1) * N := by rw [mul_pow]; ring
      _ ≤ (C₀ + K * L ^ (k + 1)) * (t / ρ) ^ (k + 1) * N := by
          gcongr
          exact le_add_of_nonneg_left hC₀

end QSH
