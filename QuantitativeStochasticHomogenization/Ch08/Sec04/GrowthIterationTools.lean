import QuantitativeStochasticHomogenization.Ch08.Sec04.ParabolicPolyGrowth
import QuantitativeStochasticHomogenization.Ch08.Sec04.Dimension
import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricPolynomialEstimate
import QuantitativeStochasticHomogenization.Ch03.Sec03.GrowthIteration

/-!
# Tools for the parabolic growth iteration: the parts of parabolic weight `i`

Armstrong–Kuusi–Mourrat, Section 8.4, Theorem 8.12, whose proof is that of Theorem 3.8 with balls
replaced by parabolic cylinders (AKM.txt 19812-19815). The growth iteration in the proof of (3.47)
(`Ch03/Sec03/GrowthIteration.lean`, `Ch03/Sec03/GrowthIterationHigher.lean`) splits a polynomial
into its homogeneous parts. Its parabolic form splits a space-time polynomial into its parts of
parabolic weight `i` (`parabolicPart`, `ParabolicPolyGrowth.lean`), which scale like `r^i` under
`(x, t) ↦ (r x, r² t)`. This file collects the facts the parabolic iteration uses:

* each part is a fixed combination of the dilates `P(τ_j x, τ_j² t)` (`exists_parabolicPart_eq_dilates`),
  so it is linear in `P` (`parabolicPart_sub`), it is bounded by `P` on every cylinder
  (`scalarRms_parabolicPart_le`, the parabolic form of the bound on the homogeneous parts in (3.27)),
  and the parts of a caloric polynomial are caloric (`parabolicPart_mem_caloricPolys`);
* the part of weight `i` is the evaluation of a polynomial of parabolic degree at most `i`
  (`parabolicPartPoly`);
* `‖f‖_{L̲²(Q_r)} = r^m ‖f‖_{L̲²(Q_1)}` for `f` of parabolic weight `m`
  (`scalarRms_parabolicCylinder_homogeneous`);
* the caloric polynomials of parabolic weight exactly `k` form a finite-dimensional space
  (`homogeneousCaloric`), in which geometric Cauchy sequences for `‖·‖_{L̲²(Q_1)}` converge
  (`exists_limit_homogeneousCaloric`), as `homogeneousHarmonic` in the elliptic proof.
-/

open MeasureTheory Filter Set Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Normalized norms -/

theorem abs_scalarRms_sub_le_gen {X : Type*} [MeasurableSpace X] {μ : Measure X} {U : Set X}
    {f g : X → ℝ} (hf : MemLp f 2 (μ.restrict U)) (hg : MemLp g 2 (μ.restrict U)) :
    |scalarRms μ U f - scalarRms μ U g| ≤ scalarRms μ U (fun x => f x - g x) := by
  have h1 := scalarRms_le_add_of_sub_gen hg hf
  have h2 := scalarRms_le_add_of_sub_gen hf hg
  have e : scalarRms μ U (fun x => g x - f x) = scalarRms μ U (fun x => f x - g x) := by
    have h := scalarRms_const_mul_gen (μ := μ) U (fun x => f x - g x) (-1)
    rw [abs_neg, abs_one, one_mul] at h
    rw [← h]
    congr 1
    funext x
    ring
  rw [e] at h1
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `‖f‖_{L̲²(Q_r)} = r^m ‖f‖_{L̲²(Q_1)}` for `f(λx, λ²t) = λ^m f(x, t)`. -/
theorem scalarRms_parabolicCylinder_homogeneous {f : Vec d × ℝ → ℝ} {m : ℕ}
    (hf : ∀ (l : ℝ) (z : Vec d × ℝ), f (l • z.1, l ^ 2 * z.2) = l ^ m * f z) {r : ℝ}
    (hr : 0 < r) :
    scalarRms volume (parabolicCylinder d r) f =
      r ^ m * scalarRms volume (parabolicCylinder d 1) f := by
  have h := scalarRms_comp_parabolicRescale hr one_pos f
  rw [mul_one] at h
  rw [← h, show (fun y : Vec d × ℝ => f (r • y.1, r ^ 2 * y.2)) = fun y => r ^ m * f y from
    funext fun y => hf r y, scalarRms_const_mul_gen, abs_of_pos (pow_pos hr m)]

/-- `‖P(τ ·)‖_{L̲²(Q_t)} ≤ τ^{-(d+2)/2} ‖P‖_{L̲²(Q_t)}` for `τ ∈ (0, 1]`. -/
theorem scalarRms_parabolicDilate_le (P : MvPolynomial (Option (Fin d)) ℝ) {τ t : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (ht : 0 < t) :
    scalarRms volume (parabolicCylinder d t)
        (fun y => evalSpaceTime P (τ • y.1, τ ^ 2 * y.2)) ≤
      Real.sqrt ((1 / τ) ^ (d + 2)) *
        scalarRms volume (parabolicCylinder d t) (evalSpaceTime P) := by
  have hcont : Continuous (evalSpaceTime P) := (contDiff_evalSpaceTime P (n := 0)).continuous
  have h1 := scalarRms_comp_parabolicRescale hτ0 ht (evalSpaceTime P)
  have h2 := scalarRms_parabolicCylinder_le (mul_pos hτ0 ht)
    (mul_le_of_le_one_left ht.le hτ1) (memLp_parabolicCylinder_of_continuous hcont t)
  rw [show t / (τ * t) = 1 / τ by rw [mul_comm, ← div_div, div_self ht.ne']] at h2
  exact h1.le.trans h2

/-! ## The parts of parabolic weight `i` -/

section Parts

theorem monomialParabolicWeight_eq (m : Option (Fin d) →₀ ℕ) :
    monomialParabolicWeight m = 2 * m none + ∑ j, m (some j) := by
  unfold monomialParabolicWeight
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_option]
  ring

theorem spaceTimeMonomial_dilate (m : Option (Fin d) →₀ ℕ) (l : ℝ) (z : Vec d × ℝ) :
    spaceTimeMonomial m (l • z.1, l ^ 2 * z.2) =
      l ^ monomialParabolicWeight m * spaceTimeMonomial m z := by
  unfold spaceTimeMonomial
  rw [Fintype.prod_option, Fintype.prod_option, monomialParabolicWeight_eq, pow_add, pow_mul]
  simp only [Option.elim_none, Option.elim_some, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

/-- The part of parabolic weight `i` scales like `λ^i`. -/
theorem parabolicPart_dilate (P : MvPolynomial (Option (Fin d)) ℝ) (i : ℕ) (l : ℝ)
    (z : Vec d × ℝ) :
    parabolicPart P i (l • z.1, l ^ 2 * z.2) = l ^ i * parabolicPart P i z := by
  unfold parabolicPart
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [spaceTimeMonomial_dilate, (Finset.mem_filter.1 hm).2]
  ring

theorem continuous_spaceTimeMonomial (m : Option (Fin d) →₀ ℕ) :
    Continuous (spaceTimeMonomial (d := d) m) := by
  unfold spaceTimeMonomial
  refine continuous_finsetProd _ fun i _ => ?_
  rcases i with _ | j
  · exact continuous_snd.pow _
  · exact ((continuous_apply j).comp continuous_fst).pow _

theorem continuous_parabolicPart (P : MvPolynomial (Option (Fin d)) ℝ) (i : ℕ) :
    Continuous (parabolicPart P i) := by
  unfold parabolicPart
  exact continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_spaceTimeMonomial m)

theorem memLp_parabolicPart (P : MvPolynomial (Option (Fin d)) ℝ) (i : ℕ) (t : ℝ) :
    MemLp (parabolicPart P i) 2 (volume.restrict (parabolicCylinder d t)) :=
  memLp_parabolicCylinder_of_continuous (continuous_parabolicPart P i) t

theorem memLp_parabolicCylinder_evalSpaceTime (P : MvPolynomial (Option (Fin d)) ℝ) (t : ℝ) :
    MemLp (evalSpaceTime P) 2 (volume.restrict (parabolicCylinder d t)) :=
  memLp_parabolicCylinder_of_continuous (contDiff_evalSpaceTime P (n := 0)).continuous t

/-- `P = ∑_{i ≤ k} P_i` for `P` of parabolic degree at most `k`. -/
theorem evalSpaceTime_eq_sum_parabolicPart {P : MvPolynomial (Option (Fin d)) ℝ} {k : ℕ}
    (hP : parabolicDegree P ≤ k) (z : Vec d × ℝ) :
    evalSpaceTime P z = ∑ i ∈ Finset.range (k + 1), parabolicPart P i z := by
  have h := evalSpaceTime_dilate_eq_sum hP 1 z
  simp only [one_smul, one_pow, one_mul, Prod.mk.eta] at h
  exact h

/-- **The parts as combinations of dilates**: `P_m(z) = ∑_j L_{mj} P(τ_j x, τ_j² t)`, with
`τ_j ∈ (0, 1]` and `L` depending only on `k`. -/
theorem exists_parabolicPart_eq_dilates (k : ℕ) :
    ∃ (τ : Fin (k + 1) → ℝ) (L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ), (∀ j, 0 < τ j) ∧
      (∀ j, τ j ≤ 1) ∧ ∀ P : MvPolynomial (Option (Fin d)) ℝ, parabolicDegree P ≤ k →
        ∀ (m : Fin (k + 1)) (z : Vec d × ℝ), parabolicPart P m z =
          ∑ j, L m j * evalSpaceTime P (τ j • z.1, τ j ^ 2 * z.2) := by
  obtain ⟨τ, L, hτ0, hτ1, hcomb⟩ := exists_vandermonde_coeffs k
  refine ⟨τ, L, hτ0, hτ1, fun P hP m z => ?_⟩
  have hc : parabolicPart P m z =
      ∑ j, L m j * ∑ i ∈ Finset.range (k + 1), τ j ^ i * parabolicPart P i z :=
    hcomb (fun i => parabolicPart P i z) m
  rw [hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [evalSpaceTime_dilate_eq_sum hP]

theorem parabolicDegree_sub_le {P Q : MvPolynomial (Option (Fin d)) ℝ} {k : ℕ}
    (hP : parabolicDegree P ≤ k) (hQ : parabolicDegree Q ≤ k) : parabolicDegree (P - Q) ≤ k := by
  unfold parabolicDegree at *
  rw [map_sub]
  exact (MvPolynomial.totalDegree_sub _ _).trans (max_le hP hQ)

theorem parabolicPart_sub {P Q : MvPolynomial (Option (Fin d)) ℝ} {k : ℕ}
    (hP : parabolicDegree P ≤ k) (hQ : parabolicDegree Q ≤ k) {m : ℕ} (hm : m ≤ k)
    (z : Vec d × ℝ) :
    parabolicPart (P - Q) m z = parabolicPart P m z - parabolicPart Q m z := by
  obtain ⟨τ, L, -, -, h⟩ := exists_parabolicPart_eq_dilates (d := d) k
  have e : ∀ R : MvPolynomial (Option (Fin d)) ℝ, parabolicDegree R ≤ k → parabolicPart R m z =
      ∑ j, L ⟨m, Nat.lt_succ_of_le hm⟩ j * evalSpaceTime R (τ j • z.1, τ j ^ 2 * z.2) :=
    fun R hR => h R hR ⟨m, Nat.lt_succ_of_le hm⟩ z
  rw [e _ (parabolicDegree_sub_le hP hQ), e _ hP, e _ hQ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [evalSpaceTime, map_sub]
  ring

/-- **The parts are bounded by the polynomial** on every cylinder (the parabolic form of the bound
on the homogeneous parts in (3.27)). -/
theorem scalarRms_parabolicPart_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : MvPolynomial (Option (Fin d)) ℝ, parabolicDegree P ≤ k →
      ∀ m : ℕ, m ≤ k → ∀ r : ℝ, 0 < r →
        scalarRms volume (parabolicCylinder d r) (parabolicPart P m) ≤
          C * scalarRms volume (parabolicCylinder d r) (evalSpaceTime P) := by
  obtain ⟨τ, L, hτ0, hτ1, h⟩ := exists_parabolicPart_eq_dilates (d := d) k
  have hrow : ∀ i : Fin (k + 1), 0 ≤ ∑ j : Fin (k + 1), |L i j| * Real.sqrt ((1 / τ j) ^ (d + 2)) :=
    fun i => Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨∑ i : Fin (k + 1), ∑ j : Fin (k + 1), |L i j| * Real.sqrt ((1 / τ j) ^ (d + 2)),
    Finset.sum_nonneg fun i _ => hrow i, fun P hP m hm r hr => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : Fin (k + 1), (i : ℕ) = m := ⟨⟨m, Nat.lt_succ_of_le hm⟩, rfl⟩
  have e : parabolicPart P i = fun z => ∑ j, L i j * evalSpaceTime P (τ j • z.1, τ j ^ 2 * z.2) :=
    funext fun z => h P hP i z
  have hcont : Continuous (evalSpaceTime P) := (contDiff_evalSpaceTime P (n := 0)).continuous
  have hgm : ∀ j : Fin (k + 1), MemLp
      (fun y : Vec d × ℝ => evalSpaceTime P (τ j • y.1, τ j ^ 2 * y.2)) 2
      (volume.restrict (parabolicCylinder d r)) := fun j =>
    memLp_parabolicCylinder_of_continuous (hcont.comp
      (by fun_prop : Continuous fun y : Vec d × ℝ => (τ j • y.1, τ j ^ 2 * y.2))) r
  rw [e]
  refine (scalarRms_finset_sum_le_gen (μ := volume) (U := parabolicCylinder d r) Finset.univ
    (f := fun j y => evalSpaceTime P (τ j • y.1, τ j ^ 2 * y.2)) hgm (fun j => L i j)).trans ?_
  have hN : 0 ≤ scalarRms volume (parabolicCylinder d r) (evalSpaceTime P) := Real.sqrt_nonneg _
  calc ∑ j, |L i j| * scalarRms volume (parabolicCylinder d r)
        (fun y => evalSpaceTime P (τ j • y.1, τ j ^ 2 * y.2))
      ≤ ∑ j, |L i j| * Real.sqrt ((1 / τ j) ^ (d + 2)) *
          scalarRms volume (parabolicCylinder d r) (evalSpaceTime P) :=
        Finset.sum_le_sum fun j _ => by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (scalarRms_parabolicDilate_le P (hτ0 j) (hτ1 j) hr)
            (abs_nonneg _)
    _ = (∑ j, |L i j| * Real.sqrt ((1 / τ j) ^ (d + 2))) *
          scalarRms volume (parabolicCylinder d r) (evalSpaceTime P) := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum
          (f := fun i : Fin (k + 1) => ∑ j : Fin (k + 1), |L i j| * Real.sqrt ((1 / τ j) ^ (d + 2)))
          (fun i _ => hrow i) (Finset.mem_univ i)) hN

/-- `‖P‖_{L̲²(Q_r)} ≤ ∑_{m ≤ n} r^m ‖P_m‖_{L̲²(Q_1)}` for `P` of parabolic degree at most `n`. -/
theorem scalarRms_le_sum_parabolicParts {P : MvPolynomial (Option (Fin d)) ℝ} {n : ℕ}
    (hP : parabolicDegree P ≤ n) {r : ℝ} (hr : 0 < r) :
    scalarRms volume (parabolicCylinder d r) (evalSpaceTime P) ≤
      ∑ m ∈ Finset.range (n + 1),
        r ^ m * scalarRms volume (parabolicCylinder d 1) (parabolicPart P m) := by
  have e : evalSpaceTime P = fun z => ∑ m ∈ Finset.range (n + 1), (1 : ℝ) * parabolicPart P m z :=
    funext fun z => by simp only [one_mul]; exact evalSpaceTime_eq_sum_parabolicPart hP z
  rw [e]
  refine (scalarRms_finset_sum_le_gen (μ := volume) (U := parabolicCylinder d r)
    (Finset.range (n + 1)) (f := fun m => parabolicPart P m) (fun m => memLp_parabolicPart P m r)
    (fun _ => 1)).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
  rw [abs_one, one_mul]
  exact scalarRms_parabolicCylinder_homogeneous (parabolicPart_dilate P m) hr

end Parts

/-! ## The parts of a caloric polynomial -/

section CaloricParts

/-- The dilates `(x, t) ↦ p(λx, λ²t)` of an element of `Ā_k` are in `Ā_k`. -/
theorem dilate_mem_caloricPolys {A : Mat d} {k : ℕ} {p : Vec d × ℝ → ℝ}
    (hp : p ∈ caloricPolys A k) (l : ℝ) :
    (fun z : Vec d × ℝ => p (l • z.1, l ^ 2 * z.2)) ∈ caloricPolys A k := by
  have hN : (l • (1 : Mat d)) * A * (l • (1 : Mat d)).transpose = l ^ 2 • A := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, sq]
  have h := comp_linear_mem_caloricPolys hp hN
  have e : (fun z : Vec d × ℝ => p ((l • (1 : Mat d)).mulVec z.1, l ^ 2 * z.2)) =
      fun z => p (l • z.1, l ^ 2 * z.2) := by
    funext z
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  rwa [e] at h

theorem sum_mem_caloricPolys {A : Mat d} {k : ℕ} {ι : Type*} (s : Finset ι)
    {p : ι → Vec d × ℝ → ℝ} (hp : ∀ i ∈ s, p i ∈ caloricPolys A k) (c : ι → ℝ) :
    (fun z => ∑ i ∈ s, c i * p i z) ∈ caloricPolys A k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_caloricPolys A k
  | insert i s hi ih =>
    have h := const_mul_add_mem_caloricPolys (hp i (Finset.mem_insert_self i s))
      (ih fun j hj => hp j (Finset.mem_insert_of_mem hj)) (c i)
    convert h using 2 with z
    rw [Finset.sum_insert hi]

/-- The parts of a caloric polynomial are caloric. -/
theorem parabolicPart_mem_caloricPolys {A : Mat d} {k : ℕ} {P : MvPolynomial (Option (Fin d)) ℝ}
    (hP : parabolicDegree P ≤ k) (hPA : evalSpaceTime P ∈ caloricPolys A k) {m : ℕ}
    (hm : m ≤ k) : parabolicPart P m ∈ caloricPolys A k := by
  obtain ⟨τ, L, -, -, h⟩ := exists_parabolicPart_eq_dilates (d := d) k
  obtain ⟨i, rfl⟩ : ∃ i : Fin (k + 1), (i : ℕ) = m := ⟨⟨m, Nat.lt_succ_of_le hm⟩, rfl⟩
  have e : parabolicPart P i = fun z => ∑ j, L i j * evalSpaceTime P (τ j • z.1, τ j ^ 2 * z.2) :=
    funext fun z => h P hP i z
  rw [e]
  exact sum_mem_caloricPolys Finset.univ
    (p := fun j z => evalSpaceTime P (τ j • z.1, τ j ^ 2 * z.2))
    (fun j _ => dilate_mem_caloricPolys hPA (τ j)) (L i)

/-- The part of weight `i` as a polynomial: the sum of the monomials of weight `i`. -/
def parabolicPartPoly (P : MvPolynomial (Option (Fin d)) ℝ) (i : ℕ) :
    MvPolynomial (Option (Fin d)) ℝ :=
  ∑ m ∈ P.support with monomialParabolicWeight m = i, MvPolynomial.monomial m (P.coeff m)

theorem evalSpaceTime_parabolicPartPoly (P : MvPolynomial (Option (Fin d)) ℝ) (i : ℕ)
    (z : Vec d × ℝ) : evalSpaceTime (parabolicPartPoly P i) z = parabolicPart P i z := by
  unfold parabolicPartPoly parabolicPart evalSpaceTime
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype]
  · rfl
  · intro i
    exact pow_zero _

theorem parabolicDegree_monomial_le (s : Option (Fin d) →₀ ℕ) (c : ℝ) :
    parabolicDegree (MvPolynomial.monomial s c) ≤ monomialParabolicWeight s := by
  unfold parabolicDegree
  rw [MvPolynomial.bind₁_monomial]
  have hprod : (∏ i ∈ s.support, parabolicSubstitution d i ^ s i) =
      ∏ i, parabolicSubstitution d i ^ s i :=
    Finsupp.prod_fintype s (fun i e => parabolicSubstitution d i ^ e) (fun i => pow_zero _)
  rw [hprod]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  rw [monomialParabolicWeight_eq, Fintype.sum_option]
  refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
  · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    rw [show parabolicSubstitution d none = MvPolynomial.X none ^ 2 from rfl,
      MvPolynomial.totalDegree_X_pow]
    omega
  · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    rw [show parabolicSubstitution d (some j) = MvPolynomial.X (some j) from rfl,
      MvPolynomial.totalDegree_X]
    omega

theorem parabolicDegree_sum_le {ι : Type*} {s : Finset ι}
    {f : ι → MvPolynomial (Option (Fin d)) ℝ} {n : ℕ}
    (h : ∀ i ∈ s, parabolicDegree (f i) ≤ n) : parabolicDegree (∑ i ∈ s, f i) ≤ n := by
  unfold parabolicDegree at *
  rw [map_sum]
  exact (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem parabolicDegree_parabolicPartPoly_le (P : MvPolynomial (Option (Fin d)) ℝ) (i : ℕ) :
    parabolicDegree (parabolicPartPoly P i) ≤ i := by
  unfold parabolicPartPoly
  exact parabolicDegree_sum_le fun m hm =>
    (parabolicDegree_monomial_le m _).trans (Finset.mem_filter.1 hm).2.le

end CaloricParts

/-! ## The homogeneous caloric polynomials of weight `k` -/

section Homogeneous

/-- The `A`-caloric polynomials of parabolic weight exactly `k`, as a space of functions. -/
def homogeneousCaloric (A : Mat d) (k : ℕ) : Submodule ℝ (Vec d × ℝ → ℝ) where
  carrier := {f | f ∈ caloricPolys A k ∧
    ∀ (l : ℝ) (z : Vec d × ℝ), f (l • z.1, l ^ 2 * z.2) = l ^ k * f z}
  zero_mem' := ⟨zero_mem_caloricPolys A k, fun l z => by simp⟩
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨add_mem_caloricPolys hf hg, fun l z => ?_⟩
    simp only [Pi.add_apply, hf', hg', mul_add]
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine ⟨const_mul_mem_caloricPolys hf c, fun l z => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hf']
    ring

/-- The part of weight `k` of an element of `Ā_{k+1}` is in `homogeneousCaloric A k`. -/
theorem parabolicPart_mem_homogeneousCaloric {A : Mat d} {k : ℕ}
    {P : MvPolynomial (Option (Fin d)) ℝ} (hP : parabolicDegree P ≤ k + 1)
    (hPA : evalSpaceTime P ∈ caloricPolys A (k + 1)) :
    parabolicPart P k ∈ homogeneousCaloric A k := by
  have hc := parabolicPart_mem_caloricPolys hP hPA (Nat.le_succ k)
  refine ⟨⟨⟨parabolicPartPoly P k, parabolicDegree_parabolicPartPoly_le P k,
    fun z => (evalSpaceTime_parabolicPartPoly P k z).symm⟩, hc.2⟩, parabolicPart_dilate P k⟩

theorem finiteDimensional_homogeneousCaloric (A : Mat d) (k : ℕ) :
    FiniteDimensional ℝ (homogeneousCaloric A k) := by
  have hpos : 0 < Module.finrank ℝ (Submodule.span ℝ (caloricPolys A k)) := by
    rw [finrank_span_caloricPolys]
    exact Nat.choose_pos (Nat.le_add_right d k)
  have := Module.finite_of_finrank_pos hpos
  exact Submodule.finiteDimensional_of_le (fun f hf => Submodule.subset_span hf.1)

/-- An element of `Ā_k` vanishing almost everywhere on `Q_1` vanishes. -/
theorem eq_zero_of_mem_caloricPolys_ae {A : Mat d} {k : ℕ} {f : Vec d × ℝ → ℝ}
    (hf : f ∈ caloricPolys A k)
    (h0 : ∀ᵐ z ∂(volume.restrict (parabolicCylinder d 1)), f z = 0) : f = 0 := by
  obtain ⟨P, -, hPe⟩ := hf.1
  have hP : P = 0 := eq_zero_of_ae_evalSpaceTime_eq_zero one_pos
    (h0.mono fun z hz => by rw [← hPe]; exact hz)
  funext z
  rw [hPe, hP]
  simp [evalSpaceTime]

/-- **Limits in `homogeneousCaloric A k`**: a geometric Cauchy sequence for `‖·‖_{L̲²(Q_1)}`
converges, with the tail bound (the parabolic copy of `exists_limit_homogeneousHarmonic`). -/
theorem exists_limit_homogeneousCaloric (A : Mat d) (k : ℕ) {q : ℕ → Vec d × ℝ → ℝ}
    (hq : ∀ m, q m ∈ homogeneousCaloric A k) {B ρ : ℝ} (hρ1 : ρ < 1)
    (hinc : ∀ m, scalarRms volume (parabolicCylinder d 1) (fun z => q m z - q (m + 1) z) ≤
      B * ρ ^ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Q ∈ homogeneousCaloric A k, ∀ m,
      scalarRms volume (parabolicCylinder d 1) (fun z => q m z - Q z) ≤
        C * (B * ρ ^ m / (1 - ρ)) := by
  classical
  have := finiteDimensional_homogeneousCaloric A k
  set V := homogeneousCaloric A k with hV
  set b := Module.finBasis ℝ V
  set μ := volume.restrict (parabolicCylinder d 1) with hμ
  -- the coordinates
  let L : (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ] (Vec d × ℝ → ℝ) :=
    V.subtype.comp b.equivFun.symm.toLinearMap
  have hLV : ∀ c, L c ∈ V := fun c => Submodule.coe_mem _
  have hmemL : ∀ c, MemLp (L c) 2 μ := fun c =>
    memLp_parabolicCylinder_of_mem_caloricPolys (hLV c).1 1
  let T : (Fin (Module.finrank ℝ V) → ℝ) →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun c => (hmemL c).toLp _
      map_add' := fun c c' => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by rw [map_add])
      map_smul' := fun a c => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by rw [map_smul]) }
  have hTc : ∀ c, T c = (hmemL c).toLp _ := fun c => rfl
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have hae : ∀ᵐ x ∂μ, L c x = 0 := by
      have h1 := MemLp.coeFn_toLp (hmemL c)
      rw [← hTc, hc] at h1
      filter_upwards [h1.symm.trans (Lp.coeFn_zero _ _ _)] with x hx
      exact hx
    have h0 := eq_zero_of_mem_caloricPolys_ae (hLV c).1 hae
    have h1 : b.equivFun.symm c = 0 := Subtype.ext h0
    have h2 := congrArg b.equivFun h1
    rwa [LinearEquiv.apply_symm_apply, map_zero] at h2
  obtain ⟨K, hK0, hK⟩ := T.exists_antilipschitzWith hker
  let T' := LinearMap.toContinuousLinearMap T
  have hvol : 0 < volume.real (parabolicCylinder d 1) := volume_real_parabolicCylinder_pos one_pos
  set sv := Real.sqrt (volume.real (parabolicCylinder d 1))⁻¹ with hsv
  have hsv0 : 0 < sv := Real.sqrt_pos.2 (inv_pos.2 hvol)
  have hN : ∀ c, scalarRms volume (parabolicCylinder d 1) (L c) = sv * ‖T c‖ := fun c => by
    rw [hTc]; exact scalarRms_eq_mul_norm_toLp_of_memLp (hmemL c)
  have hlow : ∀ c, ‖c‖ ≤ K / sv * scalarRms volume (parabolicCylinder d 1) (L c) := fun c => by
    have h := hK.le_mul_dist c 0
    rw [map_zero, dist_zero_right, dist_zero_right] at h
    rw [hN]
    calc ‖c‖ ≤ K * ‖T c‖ := h
      _ = K / sv * (sv * ‖T c‖) := by field_simp
  have hupp : ∀ c, scalarRms volume (parabolicCylinder d 1) (L c) ≤ sv * ‖T'‖ * ‖c‖ := fun c => by
    rw [hN, mul_assoc]
    exact mul_le_mul_of_nonneg_left (T'.le_opNorm c) hsv0.le
  -- the coordinates of `q m`
  set cq : ℕ → (Fin (Module.finrank ℝ V) → ℝ) := fun m => b.equivFun ⟨q m, hq m⟩
  have hqL : ∀ m, L (cq m) = q m := fun m => by
    show ((b.equivFun.symm (b.equivFun ⟨q m, hq m⟩) : V) : Vec d × ℝ → ℝ) = q m
    rw [LinearEquiv.symm_apply_apply]
  have hdist : ∀ m, dist (cq m) (cq (m + 1)) ≤ (K / sv * B) * ρ ^ m := fun m => by
    rw [dist_eq_norm]
    have e : L (cq m - cq (m + 1)) = q m - q (m + 1) := by
      rw [map_sub, hqL, hqL]
    calc ‖cq m - cq (m + 1)‖
        ≤ K / sv * scalarRms volume (parabolicCylinder d 1) (L (cq m - cq (m + 1))) := hlow _
      _ ≤ K / sv * (B * ρ ^ m) := by
          rw [e]
          exact mul_le_mul_of_nonneg_left (hinc m) (div_nonneg (NNReal.coe_nonneg K) hsv0.le)
      _ = _ := by ring
  obtain ⟨cl, hcl⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hρ1 hdist)
  refine ⟨sv * ‖T'‖ * (K / sv), mul_nonneg (mul_nonneg hsv0.le (norm_nonneg _))
    (div_nonneg (NNReal.coe_nonneg K) hsv0.le), L cl, hLV _, fun m => ?_⟩
  have h := dist_le_of_le_geometric_of_tendsto _ _ hρ1 hdist hcl m
  rw [dist_eq_norm] at h
  have e : L (cq m - cl) = q m - L cl := by
    rw [map_sub, hqL]
  calc scalarRms volume (parabolicCylinder d 1) (fun z => q m z - L cl z)
      = scalarRms volume (parabolicCylinder d 1) (L (cq m - cl)) :=
        congrArg (scalarRms volume (parabolicCylinder d 1)) e.symm
    _ ≤ sv * ‖T'‖ * ‖cq m - cl‖ := hupp _
    _ ≤ sv * ‖T'‖ * (K / sv * B * ρ ^ m / (1 - ρ)) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg hsv0.le (norm_nonneg _))
    _ = _ := by ring

end Homogeneous

end QSH
