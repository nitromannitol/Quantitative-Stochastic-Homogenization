import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicPolyDimension
import QuantitativeStochasticHomogenization.Ch03.Sec03.Lemma39Proof
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectorTensorIdentity
import QuantitativeStochasticHomogenization.Ch03.Sec03.LinearChangeOfVariables
import QuantitativeStochasticHomogenization.Ch03.Sec03.ExcessIteration
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorMeasurability
import QuantitativeStochasticHomogenization.AppB.ExtensionH2C11

/-!
# Corollary 3.10: higher regularity, generalized (AKM, p. 96)

**Book, verbatim (AKM.txt 6745-6777).** "Corollary 3.10 (Higher regularity theory, generalized)
Fix s ∈ (0, d). There exist an exponent δ(s, d, Λ) ∈ (0, 1/2] and a random variable X_s satisfying
the estimate X_s ⩽ O_s(C(s, d, Λ)) (3.77) such that the following statements hold, for every
k ∈ N: (i)_k There exists C(k, d, Λ) < ∞ such that, for every u ∈ 𝒫_k, there exists p ∈ P_k such
that u ∈ A_k[p] and, for every R ⩾ X_s, ‖u − p‖_{L̲²(B_R)} ⩽ C R^{−δ} ‖p‖_{L̲²(B_R)}. (3.78)
(ii)_k For every p ∈ P_k, there exists u ∈ A_k[p] satisfying (3.40) for every R ⩾ X_s.
(iii)_k There exists C(k, d, Λ) < ∞ such that, for every R ⩾ X_s, p ∈ P_k and solution
u ∈ H¹(B_R) of the equation −∇·(a∇u) = −∇·(ā∇p) =: f in B_R, there exists φ ∈ A_k[p] such that,
for every r ∈ [X_s, R], ‖u − φ‖_{L̲²(B_r)} ⩽ C (r/R)^{k+1} ‖u‖_{L̲²(B_R)}
+ C (r/R)^{k+1} ( Σ_{j=0}^{k−1} R^j ‖∇^j f‖_{L^∞(B_R)} + R^{k−1+β} [∇^{k−1} f]_{C^{0,β}(B_R)} ).
(3.79) In particular, P-almost surely, we have, for every k ∈ N and p ∈ P_k,
dim(A_k[p]) = dim(A_k) = binom(d+k−1, k) + binom(d+k−2, k−1). (3.80)"

Proof (6778-6781): "The corollary is immediate from Theorem 3.8 and Lemma 3.9. Indeed, we may use
the lemma and linearity to reduce the statement of the corollary to Theorem 3.8."

**Readings** (statement batch qa-193).
1. In (i)_k "u ∈ 𝒫_k" is the union `⋃_{p ∈ P_k} A_k[p]`; the coefficient of `∇p` is `ā`.
2. One `δ` and one `X_s` for every `k`; the constants `C(k)` are chosen before the law.
3. (ii)_k "satisfying (3.40)": with `u, p` of (ii)_k, (3.40) is (3.78); this is Lemma 3.9.
4. ROUTE DEVIATION (erratum E-3.10-scale): (3.79) is stated with R^{j+2}‖∇^j f‖_{L^∞(B_R)}
   (j < k) in place of the printed R^j (a factor R² is missing in the print: the f-bracket must
   be scaled like ‖u‖, since u(R·) solves an equation with right side R²f(R·)); the Hölder term
   R^{k−1+β}[∇^{k−1}f]_{C^{0,β}(B_R)} is omitted because ∇^{k−1}f ≡ 0 for f = −∇·(ā∇p),
   p ∈ P_k. The printed R^j form is plausible for the corollary but unproved; it is false for
   (3.83).
5. (3.80): the affine part `A_k[p] = v + A_k` for `v ∈ A_k[p]` is stated here
   (`corollary_3_10_affine`); the dimension count is `equation_3_80` (Corollary310Dimension.lean).

**The reduction by linearity.** Write `L = ∇·ā∇` on polynomials (`polyDivGrad`). A projection `T`
of `P_k` onto a complement of the `ā`-harmonic polynomials, with `L(Tp) = Lp`, `T² = T`, `T = 0`
on `ker L`, and the scale-free bounds
(N1) `‖Tp‖_{L̲²(B_R)} ⩽ C ‖p‖_{L̲²(B_R)}` and (N2) `‖Tp‖_{L̲²(B_R)} ⩽ C R² ‖Lp‖_{L̲²(B_R)}`,
with `C(k, d, Λ)` independent of `ā`, is built degree by degree for the Laplacian
(`exists_isGradedProjection`, finite dimension and homogeneity) and carried to `ā = M Mᵀ` by the
change of variables `x ↦ M⁻¹x` (`isGradedProjection_transport`). Since `A_k[p]` only depends on
`Lp` (`mem_solutionGrowthSpaceSource_eval_iff`), (i)_k and (iii)_k follow from Lemma 3.9 for `Tp`
and Theorem 3.8 for the difference, and (ii)_k is Lemma 3.9.
-/

open MeasureTheory Filter Set Topology
open MvPolynomial (eval pderiv homogeneousComponent homogeneousSubmodule)

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The weak and the algebraic equation for polynomials -/

private theorem hasWeakGradient_gradient_of_contDiff₂ {G : Vec d → ℝ}
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (U : Set (Vec d)) : HasWeakGradient U G (gradient G) := fun i =>
  ⟨hG.continuous.locallyIntegrable.locallyIntegrableOn U,
    (continuous_coordinateDerivative (hG.of_le (by simp)) i).locallyIntegrable.locallyIntegrableOn
      U,
    fun φ hφ => setIntegral_mul_coordinateDerivative_of_contDiff hG hφ i⟩

/-- The coordinates of `A∇H` are polynomials. -/
theorem mulVec_gradient_eval (A : Mat d) (H : MvPolynomial (Fin d) ℝ) (x : Vec d) (i : Fin d) :
    (A.mulVec (gradient (fun y => eval y H) x)) i =
      eval x (∑ j, MvPolynomial.C (A i j) * pderiv j H) := by
  simp only [Matrix.mulVec, dotProduct, gradient, coordinateDerivative_eval_mvPolynomial, map_sum,
    map_mul, MvPolynomial.eval_C]

/-- **The weak divergence of `A∇H`** for a polynomial `H` is the polynomial `∇·A∇H`. -/
theorem hasWeakDivergence_mulVec_gradient_eval (A : Mat d) (H : MvPolynomial (Fin d) ℝ)
    (U : Set (Vec d)) :
    HasWeakDivergence U (fun x => A.mulVec (gradient (fun y => eval y H) x))
      (fun x => eval x (polyDivGrad A H)) := by
  have hF : ∀ i, HasWeakGradient U (fun x => (A.mulVec (gradient (fun y => eval y H) x)) i)
      (gradient fun x => eval x (∑ j, MvPolynomial.C (A i j) * pderiv j H)) := by
    intro i
    have e : (fun x => (A.mulVec (gradient (fun y => eval y H) x)) i) =
        fun x => eval x (∑ j, MvPolynomial.C (A i j) * pderiv j H) :=
      funext fun x => mulVec_gradient_eval A H x i
    rw [e]
    exact hasWeakGradient_gradient_of_contDiff₂ (contDiff_eval_mvPolynomial _) U
  have h := hasWeakDivergence_of_hasWeakGradient hF
  convert h using 1
  funext x
  simp only [gradient, coordinateDerivative_eval_mvPolynomial]
  simp only [polyDivGrad_apply, map_sum, MvPolynomial.pderiv_C_mul, MvPolynomial.smul_eq_C_mul,
    map_mul, MvPolynomial.eval_C]

/-- **An `A`-harmonic polynomial (weakly, in every ball) solves `∇·A∇H = 0` as a polynomial.** -/
theorem polyDivGrad_eq_zero_of_mem_harmonicPolys {A : Mat d} {k : ℕ}
    {H : MvPolynomial (Fin d) ℝ} (hH : (fun x => eval x H) ∈ harmonicPolys A k) :
    polyDivGrad A H = 0 := by
  obtain ⟨-, hharm⟩ := hH
  obtain ⟨-, gh, -, hgh, hdiv⟩ := hharm 1 one_pos
  set U := ball (0 : Vec d) 1 with hUdef
  have hU : IsOpen U := isOpen_ball 0 1
  have hUm : MeasurableSet U := measurableSet_ball 0 1
  have hcl := hasWeakGradient_gradient_of_contDiff₂ (contDiff_eval_mvPolynomial H) U
  have hae := HasWeakGradient.ae_eq hU hgh hcl
  have hdiv' : HasWeakDivergence U
      (fun x => A.mulVec (gradient (fun y => eval y H) x)) (fun _ => 0) := by
    refine ⟨fun i => ?_, hdiv.2.1, fun ψ hψ => ?_⟩
    · exact (hasWeakDivergence_mulVec_gradient_eval A H U).1 i
    · rw [← hdiv.2.2 ψ hψ]
      refine integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' hUm).2 hae] with x hx
      rw [hx]
  have h3 := HasWeakDivergence.ae_eq hU (hasWeakDivergence_mulVec_gradient_eval A H U) hdiv'
  have hrms : scalarRms volume U (fun x => eval x (polyDivGrad A H)) = 0 := by
    unfold scalarRms
    rw [setAverage_eq, integral_congr_ae (g := fun _ => (0 : ℝ)) ?_, integral_zero, smul_zero,
      Real.sqrt_zero]
    filter_upwards [(ae_restrict_iff' hUm).2 h3] with x hx
    rw [hx, sq, mul_zero]
  exact eq_zero_of_scalarRms_eq_zero le_rfl one_pos hrms

/-- `A[p](B_R) = A[p + H](B_R)` for a polynomial `H` with `∇·A∇H = 0`. -/
theorem isSourceSolutionBall_add_iff {a : CoefficientField d Λ} {A : Mat d}
    {p u : Vec d → ℝ} {R : ℝ} (hp : Differentiable ℝ p) {H : MvPolynomial (Fin d) ℝ}
    (hH : polyDivGrad A H = 0) :
    IsSourceSolutionBall a A (fun x => p x + eval x H) R u ↔ IsSourceSolutionBall a A p R u := by
  have hHd := differentiable_eval_mvPolynomial (d := d) H
  have hdivH := hasWeakDivergence_mulVec_gradient_eval A H (ball (0 : Vec d) R)
  simp only [hH, map_zero] at hdivH
  constructor
  · rintro ⟨hu, g, hg, hgr, hd⟩
    refine ⟨hu, g, hg, hgr, ?_⟩
    have h := hasWeakDivergence_add hd hdivH
    convert h using 1
    · funext x
      rw [gradient_add_of_differentiable hp hHd, Matrix.mulVec_add]
      abel
    · funext x; simp
  · rintro ⟨hu, g, hg, hgr, hd⟩
    refine ⟨hu, g, hg, hgr, ?_⟩
    have h := hasWeakDivergence_add hd (hasWeakDivergence_const_smul hdivH (-1))
    convert h using 1
    · funext x
      rw [gradient_add_of_differentiable hp hHd, Matrix.mulVec_add]
      simp only [neg_smul, one_smul]
      abel
    · funext x; simp

/-- `A[p](B_R)` depends on the polynomial `p` only through `∇·A∇p`. -/
theorem isSourceSolutionBall_eval_iff {a : CoefficientField d Λ} {A : Mat d}
    {P₁ P₂ : MvPolynomial (Fin d) ℝ} (h : polyDivGrad A P₁ = polyDivGrad A P₂) {R : ℝ}
    {u : Vec d → ℝ} :
    IsSourceSolutionBall a A (fun x => eval x P₁) R u ↔
      IsSourceSolutionBall a A (fun x => eval x P₂) R u := by
  have e : (fun x => eval x P₁) = fun x => eval x P₂ + eval x (P₁ - P₂) :=
    funext fun x => by simp
  rw [e]
  exact isSourceSolutionBall_add_iff (differentiable_eval_mvPolynomial P₂)
    (by rw [map_sub, h, sub_self])

/-- `A_k[p]` depends on the polynomial `p` only through `∇·A∇p`. -/
theorem mem_solutionGrowthSpaceSource_eval_iff {a : CoefficientField d Λ} {A : Mat d} {k : ℕ}
    {P₁ P₂ : MvPolynomial (Fin d) ℝ} (h : polyDivGrad A P₁ = polyDivGrad A P₂)
    {u : Vec d → ℝ} :
    u ∈ solutionGrowthSpaceSource a A k (fun x => eval x P₁) ↔
      u ∈ solutionGrowthSpaceSource a A k (fun x => eval x P₂) :=
  ⟨fun hu => ⟨fun R hR => (isSourceSolutionBall_eval_iff h).1 (hu.1 R hR), hu.2⟩,
    fun hu => ⟨fun R hR => (isSourceSolutionBall_eval_iff h).2 (hu.1 R hR), hu.2⟩⟩

/-! ## Polynomial algebra: linear changes of variables, homogeneous parts of `∇·A∇` -/

/-- The polynomial `Q(N·)`. -/
def compMat (N : Mat d) : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ :=
  MvPolynomial.bind₁ fun i => ∑ j, MvPolynomial.C (N i j) * MvPolynomial.X j

theorem eval_compMat (N : Mat d) (Q : MvPolynomial (Fin d) ℝ) (x : Vec d) :
    eval x (compMat N Q) = eval (N.mulVec x) Q := by
  have e : (fun i => eval x (∑ j, MvPolynomial.C (N i j) * MvPolynomial.X j)) = N.mulVec x := by
    funext i
    simp [Matrix.mulVec, dotProduct]
  rw [compMat, eval_bind₁', e]

theorem totalDegree_compMat_le (N : Mat d) (Q : MvPolynomial (Fin d) ℝ) :
    (compMat N Q).totalDegree ≤ Q.totalDegree := by
  refine totalDegree_bind₁_le _ (fun i => ?_) Q
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

theorem compMat_compMat {N N' : Mat d} (h : ∀ x : Vec d, N'.mulVec (N.mulVec x) = x)
    (Q : MvPolynomial (Fin d) ℝ) : compMat N (compMat N' Q) = Q :=
  MvPolynomial.funext fun x => by rw [eval_compMat, eval_compMat, h]

/-- The chain rule for `Q(N·)`. -/
theorem pderiv_compMat (N : Mat d) (i : Fin d) (Q : MvPolynomial (Fin d) ℝ) :
    pderiv i (compMat N Q) = ∑ k, MvPolynomial.C (N k i) * compMat N (pderiv k Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [compMat]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have hX : compMat N (MvPolynomial.X n) = ∑ j, MvPolynomial.C (N n j) * MvPolynomial.X j :=
      MvPolynomial.bind₁_X_right _ _
    have hdX : pderiv i (∑ j, MvPolynomial.C (N n j) * MvPolynomial.X j :
        MvPolynomial (Fin d) ℝ) = MvPolynomial.C (N n i) := by
      simp [MvPolynomial.pderiv_X, Pi.single_apply]
    have hk : ∀ k, compMat N (pderiv k (p * MvPolynomial.X n)) =
        compMat N p * (if n = k then 1 else 0) +
          (∑ j, MvPolynomial.C (N n j) * MvPolynomial.X j) * compMat N (pderiv k p) := by
      intro k
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul,
        map_mul, hX, Pi.single_apply]
      split_ifs <;> simp
    rw [map_mul, hX, Derivation.leibniz, hdX, hp, smul_eq_mul, smul_eq_mul]
    simp only [hk, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [mul_comm (compMat N p)]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring

private theorem sum_four_perm {α : Type*} [AddCommMonoid α]
    (F : Fin d → Fin d → Fin d → Fin d → α) :
    ∑ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ l, ∑ k, ∑ j, ∑ i, F i j k l := by
  calc ∑ i, ∑ j, ∑ k, ∑ l, F i j k l = ∑ i, ∑ j, ∑ l, ∑ k, F i j k l :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ l, ∑ j, ∑ k, F i j k l := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ j, ∑ k, F i j k l := Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ k, ∑ j, F i j k l :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ l, ∑ k, ∑ i, ∑ j, F i j k l := Finset.sum_congr rfl fun l _ => Finset.sum_comm
    _ = ∑ l, ∑ k, ∑ j, ∑ i, F i j k l :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm

/-- `∇·A∇(Q(N·)) = (∇·(N A Nᵀ)∇Q)(N·)`. -/
theorem polyDivGrad_compMat (A N : Mat d) (Q : MvPolynomial (Fin d) ℝ) :
    polyDivGrad A (compMat N Q) = compMat N (polyDivGrad (N * A * N.transpose) Q) := by
  rw [polyDivGrad_apply, polyDivGrad_apply]
  simp only [pderiv_compMat, map_sum, MvPolynomial.pderiv_C_mul, Finset.mul_sum,
    Finset.smul_sum, map_smul, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
    Finset.sum_smul]
  rw [sum_four_perm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul]
  ring

theorem totalDegree_polyDivGrad_le (A : Mat d) {k : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P.totalDegree ≤ k) : (polyDivGrad A P).totalDegree ≤ k := by
  have h := polyDivGrad_mem_restrictTotalDegree A (k := k) (P := P)
    ((MvPolynomial.mem_restrictTotalDegree _ _ _).2 (by omega))
  exact (MvPolynomial.mem_restrictTotalDegree _ _ _).1 h

theorem polyDivGrad_mem_homogeneousSubmodule (A : Mat d) {n : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ homogeneousSubmodule (Fin d) ℝ n) :
    polyDivGrad A P ∈ homogeneousSubmodule (Fin d) ℝ (n - 2) := by
  rw [polyDivGrad_apply]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  rw [MvPolynomial.mem_homogeneousSubmodule] at hP ⊢
  have h := (hP.pderiv (i := j)).pderiv (i := i)
  rwa [show n - 1 - 1 = n - 2 by omega] at h

theorem homogeneousComponent_mem (m : ℕ) (Q : MvPolynomial (Fin d) ℝ) :
    homogeneousComponent m Q ∈ homogeneousSubmodule (Fin d) ℝ m :=
  (MvPolynomial.mem_homogeneousSubmodule _ _).2
    (MvPolynomial.homogeneousComponent_isHomogeneous m Q)

private theorem polyDivGrad_homogeneousComponent_of_lt (A : Mat d) (Q : MvPolynomial (Fin d) ℝ)
    {m : ℕ} (hm : m < 2) : polyDivGrad A (homogeneousComponent m Q) = 0 :=
  polyDivGrad_eq_zero A (k := m) (by omega) ((MvPolynomial.mem_restrictTotalDegree _ _ _).2
    (MvPolynomial.homogeneousComponent_isHomogeneous m Q).totalDegree_le)

/-- The homogeneous part of degree `m - 2` of `∇·A∇Q` is `∇·A∇` of the part of degree `m`. -/
theorem homogeneousComponent_polyDivGrad (A : Mat d) (Q : MvPolynomial (Fin d) ℝ) {m : ℕ}
    (hm : 2 ≤ m) :
    homogeneousComponent (m - 2) (polyDivGrad A Q) = polyDivGrad A (homogeneousComponent m Q) := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent Q]
  rw [map_sum, map_sum]
  have hmem : ∀ n, polyDivGrad A (homogeneousComponent n Q) ∈
      homogeneousSubmodule (Fin d) ℝ (n - 2) :=
    fun n => polyDivGrad_mem_homogeneousSubmodule A (homogeneousComponent_mem n Q)
  rw [Finset.sum_eq_single m]
  · rw [MvPolynomial.homogeneousComponent_of_mem (hmem m), ite_eq_left rfl]
  · intro n _ hnm
    rw [MvPolynomial.homogeneousComponent_of_mem (hmem n)]
    split_ifs with h
    · exact polyDivGrad_homogeneousComponent_of_lt A Q (by omega)
    · rfl
  · intro hm'
    have hlt : Q.totalDegree < m := by rw [Finset.mem_range] at hm'; omega
    rw [MvPolynomial.homogeneousComponent_eq_zero _ _ hlt, map_zero, map_zero]

theorem polyDivGrad_homogeneousComponent_eq_zero {A : Mat d} {H : MvPolynomial (Fin d) ℝ}
    (hH : polyDivGrad A H = 0) (m : ℕ) : polyDivGrad A (homogeneousComponent m H) = 0 := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · exact polyDivGrad_homogeneousComponent_of_lt A H hm
  · rw [← homogeneousComponent_polyDivGrad A H hm, hH, map_zero]

theorem sum_range_homogeneousComponent {Q : MvPolynomial (Fin d) ℝ} {k : ℕ}
    (hQ : Q.totalDegree ≤ k) : ∑ m ∈ Finset.range (k + 1), homogeneousComponent m Q = Q := by
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent Q]
  symm
  refine Finset.sum_subset (fun x hx => ?_) fun i _ hi => ?_
  · simp only [Finset.mem_range] at hx ⊢; omega
  · exact MvPolynomial.homogeneousComponent_eq_zero _ _
      (by simp only [Finset.mem_range] at hi; omega)

/-! ## `L̲²` norms of polynomials on balls -/

theorem scalarRms_zero_fun (U : Set (Vec d)) : scalarRms volume U (fun _ => (0 : ℝ)) = 0 := by
  unfold scalarRms; simp

theorem scalarRms_ball_of_mem_homogeneous {n : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ homogeneousSubmodule (Fin d) ℝ n) {R : ℝ} (hR : 0 < R) :
    scalarRms volume (ball 0 R) (fun x => eval x P) =
      R ^ n * scalarRms volume (ball 0 1) (fun x => eval x P) := by
  have h := scalarRms_ball_homogeneous (q := fun x => eval x P)
    (fun t _ x => PDE.eval_smul_of_isHomogeneous
      ((MvPolynomial.mem_homogeneousSubmodule _ _).1 hP) t x) (r := 1) hR
  rwa [mul_one] at h

theorem scalarRms_eval_sum_le {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial (Fin d) ℝ)
    (R : ℝ) :
    scalarRms volume (ball 0 R) (fun x => eval x (∑ i ∈ s, P i)) ≤
      ∑ i ∈ s, scalarRms volume (ball 0 R) (fun x => eval x (P i)) := by
  have h := scalarRms_finset_sum_le s (fun i => memLp_eval_ball (P i) R) (fun _ => 1)
  simp only [abs_one, one_mul] at h
  simpa only [map_sum] using h

/-- A linear map of polynomials is bounded in `L̲²(B_r)` on the polynomials of degree `≤ k`. -/
theorem exists_scalarRms_eval_linearMap_le (k : ℕ) {r : ℝ} (hr : 0 < r)
    (T : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k →
      scalarRms volume (ball 0 r) (fun x => eval x (T Q)) ≤
        C * scalarRms volume (ball 0 r) (fun x => eval x Q) := by
  obtain ⟨S, hS⟩ := exists_finset_exponents (d := d) k
  choose c hc0 hc using fun s : Fin d →₀ ℕ =>
    exists_abs_le_scalarRms_of_linear (d := d) k hr (MvPolynomial.lcoeff ℝ s)
  obtain ⟨f, hf⟩ : ∃ f : (Fin d →₀ ℕ) → Vec d → ℝ,
      f = fun s x => eval x (T (MvPolynomial.monomial s 1)) := ⟨_, rfl⟩
  refine ⟨∑ s ∈ S, c s * scalarRms volume (ball 0 r) (f s),
    Finset.sum_nonneg fun s _ => mul_nonneg (hc0 s) (scalarRms_nonneg _ _), fun Q hQ => ?_⟩
  have hQS : Q = ∑ s ∈ S, Q.coeff s • MvPolynomial.monomial s (1 : ℝ) := by
    conv_lhs => rw [Q.as_sum]
    refine (Finset.sum_subset (hS Q hQ) fun s _ hs => ?_).trans
      (Finset.sum_congr rfl fun s _ => ?_)
    · rw [MvPolynomial.notMem_support_iff.1 hs, MvPolynomial.monomial_zero]
    · rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have he : (fun x => eval x (T Q)) = fun x => ∑ s ∈ S, Q.coeff s * f s x := by
    funext x
    conv_lhs => rw [hQS]
    simp only [hf, map_sum, map_smul, MvPolynomial.smul_eval]
  rw [he]
  refine (scalarRms_finset_sum_le S (fun s => by rw [hf]; exact memLp_eval_ball _ r) _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => ?_
  have h1 : |Q.coeff s| ≤ c s * scalarRms volume (ball 0 r) (fun x => eval x Q) := hc s Q hQ
  calc |Q.coeff s| * scalarRms volume (ball 0 r) (f s)
      ≤ (c s * scalarRms volume (ball 0 r) (fun x => eval x Q)) *
          scalarRms volume (ball 0 r) (f s) :=
        mul_le_mul_of_nonneg_right h1 (scalarRms_nonneg _ _)
    _ = _ := by ring

/-- Polynomials of degree `≤ k` on concentric balls: `‖Q‖_{L̲²(B_{tr})} ≤ t^k C ‖Q‖_{L̲²(B_r)}`. -/
theorem exists_scalarRms_ball_mul_le (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k → ∀ r t : ℝ, 0 < r →
      1 ≤ t → scalarRms volume (ball 0 (t * r)) (fun x => eval x Q) ≤
        t ^ k * C * scalarRms volume (ball 0 r) (fun x => eval x Q) := by
  obtain ⟨C, hC0, hC⟩ := scalarRms_homogeneousComponents_zero (d := d) k
  refine ⟨C, hC0, fun Q hQ r t hr ht => ?_⟩
  have htr : 0 < t * r := mul_pos (by linarith) hr
  have htk : 0 ≤ t ^ k := pow_nonneg (by linarith) k
  refine (hC Q hQ (t * r) htr).1.trans ?_
  have hterm : ∀ m ∈ Finset.range (k + 1),
      scalarRms volume (ball 0 (t * r)) (fun x => eval x (homogeneousComponent m Q)) ≤
        t ^ k * scalarRms volume (ball 0 r) (fun x => eval x (homogeneousComponent m Q)) := by
    intro m hm
    rw [scalarRms_ball_homogeneousComponent m Q htr, scalarRms_ball_homogeneousComponent m Q hr,
      mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ ht (by simp only [Finset.mem_range] at hm; omega))
      (mul_nonneg (pow_nonneg hr.le m) (scalarRms_nonneg _ _))
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC Q hQ r hr).2 htk

/-- `‖f‖_{L̲²(B_R)} ≤ sup_{B_R} |f|` for continuous `f`, with the sup written as the zeroth
derivative. -/
theorem scalarRms_le_iSup_norm_iteratedFDeriv_zero {f : Vec d → ℝ} (hf : Continuous f) {R : ℝ}
    (hR : 0 < R) :
    scalarRms volume (ball 0 R) f ≤ ⨆ x : ball (0 : Vec d) R, ‖iteratedFDeriv ℝ 0 f x.1‖ := by
  have hsub := ball_subset_closedBall_zero (d := d) R
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall (0 : Vec d) R).exists_bound_of_continuousOn hf.continuousOn
  have hbdd : BddAbove (Set.range fun x : ball (0 : Vec d) R => ‖iteratedFDeriv ℝ 0 f x.1‖) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨x, rfl⟩
    show ‖iteratedFDeriv ℝ 0 f x.1‖ ≤ B
    rw [norm_iteratedFDeriv_zero]
    exact hB x.1 (hsub x.2)
  have hfS : ∀ x ∈ ball (0 : Vec d) R,
      |f x| ≤ ⨆ x : ball (0 : Vec d) R, ‖iteratedFDeriv ℝ 0 f x.1‖ := fun x hx => by
    have := le_ciSup hbdd ⟨x, hx⟩
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hS0 : 0 ≤ ⨆ x : ball (0 : Vec d) R, ‖iteratedFDeriv ℝ 0 f x.1‖ :=
    Real.iSup_nonneg fun _ => norm_nonneg _
  have hvol : 0 < volume.real (ball (0 : Vec d) R) := volume_real_ball_pos 0 hR
  have hint : ∫ x in ball (0 : Vec d) R, f x ^ 2 ≤
      ∫ _ in ball (0 : Vec d) R, (⨆ x : ball (0 : Vec d) R, ‖iteratedFDeriv ℝ 0 f x.1‖) ^ 2 := by
    refine setIntegral_mono_on ?_ ?_ (measurableSet_ball 0 R) fun x hx => ?_
    · exact ((hf.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Vec d) R)).mono_set hsub
    · exact (continuous_const.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : Vec d) R)).mono_set hsub
    · rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfS x hx) 2
  rw [setIntegral_const, smul_eq_mul] at hint
  unfold scalarRms
  rw [← Real.sqrt_sq hS0]
  refine Real.sqrt_le_sqrt ?_
  rw [setAverage_eq, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hvol.le)).trans (le_of_eq ?_)
  rw [← mul_assoc, inv_mul_cancel₀ hvol.ne', one_mul]

/-! ## The projection onto a complement of the `A`-harmonic polynomials, for one `A` -/

/-- `K_m(A)`: the kernel of `∇·A∇` among the homogeneous polynomials of degree `m`. -/
def homogeneousKernel (A : Mat d) (m : ℕ) : Submodule ℝ (homogeneousSubmodule (Fin d) ℝ m) :=
  (LinearMap.ker (polyDivGrad A)).comap (homogeneousSubmodule (Fin d) ℝ m).subtype

/-- `Q^{(m)}`: a complement of `K_m(A)` in the homogeneous polynomials of degree `m`. -/
def kernelComplement (A : Mat d) (m : ℕ) : Submodule ℝ (homogeneousSubmodule (Fin d) ℝ m) :=
  (Submodule.exists_isCompl (homogeneousKernel A m)).choose

theorem isCompl_kernelComplement (A : Mat d) (m : ℕ) :
    IsCompl (kernelComplement A m) (homogeneousKernel A m) :=
  (Submodule.exists_isCompl (homogeneousKernel A m)).choose_spec.symm

/-- The homogeneous part of degree `m`, as a homogeneous polynomial. -/
def homogeneousPart (m : ℕ) :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] homogeneousSubmodule (Fin d) ℝ m :=
  LinearMap.codRestrict _ (homogeneousComponent m) fun Q => homogeneousComponent_mem m Q

/-- The part of degree `m` projected onto `Q^{(m)}` along `K_m(A)`. -/
def degreeProjection (A : Mat d) (m : ℕ) :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  (homogeneousSubmodule (Fin d) ℝ m).subtype ∘ₗ
    (kernelComplement A m).projection (homogeneousKernel A m) (isCompl_kernelComplement A m) ∘ₗ
      homogeneousPart m

/-- The projection `P_k → Q_k = ⊕_{m ≤ k} Q^{(m)}` along the `A`-harmonic polynomials. -/
def gradedProjection (A : Mat d) (k : ℕ) :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  ∑ m ∈ Finset.range (k + 1), degreeProjection A m

theorem degreeProjection_apply (A : Mat d) (m : ℕ) (Q : MvPolynomial (Fin d) ℝ) :
    degreeProjection A m Q = ((kernelComplement A m).projection (homogeneousKernel A m)
      (isCompl_kernelComplement A m) (homogeneousPart m Q) : MvPolynomial (Fin d) ℝ) := rfl

theorem gradedProjection_apply (A : Mat d) (k : ℕ) (Q : MvPolynomial (Fin d) ℝ) :
    gradedProjection A k Q = ∑ m ∈ Finset.range (k + 1), degreeProjection A m Q := by
  simp [gradedProjection, LinearMap.sum_apply]

theorem degreeProjection_mem (A : Mat d) (m : ℕ) (Q : MvPolynomial (Fin d) ℝ) :
    degreeProjection A m Q ∈ homogeneousSubmodule (Fin d) ℝ m :=
  SetLike.coe_mem _

theorem polyDivGrad_degreeProjection (A : Mat d) (m : ℕ) (Q : MvPolynomial (Fin d) ℝ) :
    polyDivGrad A (degreeProjection A m Q) = polyDivGrad A (homogeneousComponent m Q) := by
  have h := Submodule.sub_projection_mem (isCompl_kernelComplement A m) (homogeneousPart m Q)
  simp only [homogeneousKernel, Submodule.mem_comap, LinearMap.mem_ker, map_sub,
    Submodule.subtype_apply] at h
  exact (sub_eq_zero.1 h).symm

theorem degreeProjection_eq_zero {A : Mat d} {m : ℕ} {Q : MvPolynomial (Fin d) ℝ}
    (h : polyDivGrad A (homogeneousComponent m Q) = 0) : degreeProjection A m Q = 0 := by
  have hx : homogeneousPart m Q ∈ homogeneousKernel A m := by
    simp only [homogeneousKernel, homogeneousPart, Submodule.mem_comap, LinearMap.mem_ker,
      Submodule.subtype_apply, LinearMap.codRestrict_apply]
    exact h
  rw [degreeProjection_apply, (Submodule.projection_apply_eq_zero_iff _).2 hx,
    ZeroMemClass.coe_zero]

theorem degreeProjection_homogeneousComponent (A : Mat d) (m : ℕ) (Q : MvPolynomial (Fin d) ℝ) :
    degreeProjection A m (homogeneousComponent m Q) = degreeProjection A m Q := by
  have : homogeneousPart m (homogeneousComponent m Q) = homogeneousPart (d := d) m Q :=
    Subtype.ext (by
      simp only [homogeneousPart, LinearMap.codRestrict_apply]
      rw [MvPolynomial.homogeneousComponent_of_mem (homogeneousComponent_mem m Q), ite_eq_left rfl])
  rw [degreeProjection_apply, degreeProjection_apply, this]

theorem degreeProjection_idem (A : Mat d) (m : ℕ) (Q : MvPolynomial (Fin d) ℝ) :
    degreeProjection A m (degreeProjection A m Q) = degreeProjection A m Q := by
  have hx : homogeneousPart m (degreeProjection A m Q) =
      (kernelComplement A m).projection (homogeneousKernel A m) (isCompl_kernelComplement A m)
        (homogeneousPart m Q) :=
    Subtype.ext (by
      simp only [homogeneousPart, LinearMap.codRestrict_apply]
      rw [MvPolynomial.homogeneousComponent_of_mem (degreeProjection_mem A m Q), ite_eq_left rfl]
      rfl)
  rw [degreeProjection_apply A m (degreeProjection A m Q), hx,
    Submodule.projection_apply_of_mem_left _ (Submodule.projection_apply_mem _ _)]
  rfl

theorem degreeProjection_of_ne (A : Mat d) {m n : ℕ} (hmn : m ≠ n) (Q : MvPolynomial (Fin d) ℝ) :
    degreeProjection A m (degreeProjection A n Q) = 0 := by
  have hx : homogeneousPart m (degreeProjection A n Q) = 0 :=
    Subtype.ext (by
      simp only [homogeneousPart, LinearMap.codRestrict_apply, ZeroMemClass.coe_zero]
      rw [MvPolynomial.homogeneousComponent_of_mem (degreeProjection_mem A n Q), ite_eq_right hmn])
  rw [degreeProjection_apply, hx, map_zero, ZeroMemClass.coe_zero]

/-- `∇·A∇` is injective on `Q^{(m)}`: it has a linear left inverse there. -/
theorem exists_leftInverse_degreeProjection (A : Mat d) (m : ℕ) :
    ∃ T : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ, ∀ Q : MvPolynomial (Fin d) ℝ,
      T (polyDivGrad A (degreeProjection A m Q)) = degreeProjection A m Q := by
  let f : kernelComplement A m →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
    polyDivGrad A ∘ₗ (homogeneousSubmodule (Fin d) ℝ m).subtype ∘ₗ (kernelComplement A m).subtype
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (K := ℝ)
    (V := kernelComplement A m) (V' := MvPolynomial (Fin d) ℝ) f (by
    rw [LinearMap.ker_eq_bot']
    intro w hw
    have hK : (w : homogeneousSubmodule (Fin d) ℝ m) ∈ homogeneousKernel A m := by
      simp only [homogeneousKernel, Submodule.mem_comap, LinearMap.mem_ker,
        Submodule.subtype_apply]
      exact hw
    have h0 := Submodule.disjoint_def.1 (isCompl_kernelComplement A m).disjoint _ w.2 hK
    exact Subtype.ext (by simpa using h0))
  refine ⟨(homogeneousSubmodule (Fin d) ℝ m).subtype ∘ₗ (kernelComplement A m).subtype ∘ₗ g,
    fun Q => ?_⟩
  let w : kernelComplement A m :=
    ⟨(kernelComplement A m).projection (homogeneousKernel A m) (isCompl_kernelComplement A m)
      (homogeneousPart m Q), Submodule.projection_apply_mem _ _⟩
  have hfw : f w = polyDivGrad A (degreeProjection A m Q) := rfl
  rw [← hfw]
  simp only [LinearMap.comp_apply]
  rw [show g (f w) = w from LinearMap.congr_fun hg w]
  rfl

theorem totalDegree_gradedProjection_le (A : Mat d) (k : ℕ) (Q : MvPolynomial (Fin d) ℝ) :
    (gradedProjection A k Q).totalDegree ≤ k := by
  rw [gradedProjection_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  exact ((MvPolynomial.mem_homogeneousSubmodule _ _).1
    (degreeProjection_mem A m Q)).totalDegree_le.trans
      (by simp only [Finset.mem_range] at hm; omega)

theorem polyDivGrad_gradedProjection (A : Mat d) {k : ℕ} {Q : MvPolynomial (Fin d) ℝ}
    (hQ : Q.totalDegree ≤ k) : polyDivGrad A (gradedProjection A k Q) = polyDivGrad A Q := by
  rw [gradedProjection_apply, map_sum]
  simp only [polyDivGrad_degreeProjection]
  rw [← map_sum, sum_range_homogeneousComponent hQ]

theorem gradedProjection_idem (A : Mat d) (k : ℕ) (Q : MvPolynomial (Fin d) ℝ) :
    gradedProjection A k (gradedProjection A k Q) = gradedProjection A k Q := by
  have h : ∀ m ∈ Finset.range (k + 1),
      degreeProjection A m (gradedProjection A k Q) = degreeProjection A m Q := by
    intro m hm
    rw [gradedProjection_apply, map_sum, Finset.sum_eq_single m]
    · exact degreeProjection_idem A m Q
    · intro n _ hnm
      exact degreeProjection_of_ne A (Ne.symm hnm) Q
    · intro h
      exact absurd hm h
  rw [gradedProjection_apply A k (gradedProjection A k Q), Finset.sum_congr rfl h,
    ← gradedProjection_apply]

theorem gradedProjection_eq_zero {A : Mat d} {k : ℕ} {Q : MvPolynomial (Fin d) ℝ}
    (h : polyDivGrad A Q = 0) : gradedProjection A k Q = 0 := by
  rw [gradedProjection_apply]
  exact Finset.sum_eq_zero fun m _ =>
    degreeProjection_eq_zero (polyDivGrad_homogeneousComponent_eq_zero h m)

/-- (N1) for one `A`. -/
theorem exists_scalarRms_gradedProjection_le (A : Mat d) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k → ∀ R : ℝ, 0 < R →
      scalarRms volume (ball 0 R) (fun x => eval x (gradedProjection A k Q)) ≤
        C * scalarRms volume (ball 0 R) (fun x => eval x Q) := by
  obtain ⟨C27, hC27, h27⟩ := scalarRms_homogeneousComponents_zero (d := d) k
  choose c hc0 hc using fun m : ℕ =>
    exists_scalarRms_eval_linearMap_le (d := d) k one_pos (degreeProjection A m)
  have hc₁0 : 0 ≤ ∑ m ∈ Finset.range (k + 1), c m := Finset.sum_nonneg fun m _ => hc0 m
  refine ⟨(∑ m ∈ Finset.range (k + 1), c m) * C27, mul_nonneg hc₁0 hC27, fun Q hQ R hR => ?_⟩
  have hterm : ∀ m ∈ Finset.range (k + 1),
      scalarRms volume (ball 0 R) (fun x => eval x (degreeProjection A m Q)) ≤
        (∑ m ∈ Finset.range (k + 1), c m) *
          scalarRms volume (ball 0 R) (fun x => eval x (homogeneousComponent m Q)) := by
    intro m hm
    have hmk : m ≤ k := by simp only [Finset.mem_range] at hm; omega
    have hdeg : (homogeneousComponent m Q).totalDegree ≤ k :=
      (MvPolynomial.homogeneousComponent_isHomogeneous m Q).totalDegree_le.trans hmk
    rw [scalarRms_ball_of_mem_homogeneous (degreeProjection_mem A m Q) hR,
      scalarRms_ball_homogeneousComponent m Q hR, ← degreeProjection_homogeneousComponent A m Q]
    refine (mul_le_mul_of_nonneg_left (hc m _ hdeg) (pow_nonneg hR.le m)).trans ?_
    have h1 : c m ≤ ∑ m ∈ Finset.range (k + 1), c m := Finset.single_le_sum (fun i _ => hc0 i) hm
    have h2 := mul_nonneg (pow_nonneg hR.le m) (scalarRms_nonneg (d := d) (ball 0 1)
      (fun x => eval x (homogeneousComponent m Q)))
    nlinarith
  rw [gradedProjection_apply]
  refine (scalarRms_eval_sum_le _ _ R).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h27 Q hQ R hR).2 hc₁0

/-- (N2) for one `A`. -/
theorem exists_scalarRms_gradedProjection_le_polyDivGrad (A : Mat d) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k → ∀ R : ℝ, 0 < R →
      scalarRms volume (ball 0 R) (fun x => eval x (gradedProjection A k Q)) ≤
        C * R ^ 2 * scalarRms volume (ball 0 R) (fun x => eval x (polyDivGrad A Q)) := by
  obtain ⟨C27, hC27, h27⟩ := scalarRms_homogeneousComponents_zero (d := d) k
  choose S hS using fun m : ℕ => exists_leftInverse_degreeProjection A m
  choose e he0 he using fun m : ℕ => exists_scalarRms_eval_linearMap_le (d := d) k one_pos (S m)
  refine ⟨(∑ m ∈ Finset.range (k + 1), e m) * C27,
    mul_nonneg (Finset.sum_nonneg fun m _ => he0 m) hC27, fun Q hQ R hR => ?_⟩
  have hLQ : (polyDivGrad A Q).totalDegree ≤ k := totalDegree_polyDivGrad_le A hQ
  have hF := scalarRms_nonneg (d := d) (ball 0 R) (fun x => eval x (polyDivGrad A Q))
  have hterm : ∀ m ∈ Finset.range (k + 1),
      scalarRms volume (ball 0 R) (fun x => eval x (degreeProjection A m Q)) ≤
        e m * (C27 * R ^ 2 *
          scalarRms volume (ball 0 R) (fun x => eval x (polyDivGrad A Q))) := by
    intro m hm
    have hmk : m ≤ k := by simp only [Finset.mem_range] at hm; omega
    have hinv := hS m Q
    rw [polyDivGrad_degreeProjection] at hinv
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · rw [polyDivGrad_homogeneousComponent_of_lt A Q hm2, map_zero] at hinv
      rw [← hinv]
      simp only [map_zero, scalarRms_zero_fun]
      exact mul_nonneg (he0 m) (mul_nonneg (mul_nonneg hC27 (sq_nonneg R)) hF)
    · rw [← homogeneousComponent_polyDivGrad A Q hm2] at hinv
      have hGdeg : (homogeneousComponent (m - 2) (polyDivGrad A Q)).totalDegree ≤ k :=
        (MvPolynomial.homogeneousComponent_isHomogeneous _ _).totalDegree_le.trans (by omega)
      rw [scalarRms_ball_of_mem_homogeneous (degreeProjection_mem A m Q) hR, ← hinv]
      have h2 := scalarRms_ball_homogeneousComponent (m - 2) (polyDivGrad A Q) hR
      have hpow : R ^ m = R ^ 2 * R ^ (m - 2) := by rw [← pow_add]; congr 1; omega
      have h3 : scalarRms volume (ball 0 R)
          (fun x => eval x (homogeneousComponent (m - 2) (polyDivGrad A Q))) ≤
          C27 * scalarRms volume (ball 0 R) (fun x => eval x (polyDivGrad A Q)) :=
        (Finset.single_le_sum (f := fun j => scalarRms volume (ball 0 R)
          (fun x => eval x (homogeneousComponent j (polyDivGrad A Q))))
          (fun j _ => scalarRms_nonneg _ _) (Finset.mem_range.2 (by omega))).trans
          (h27 _ hLQ R hR).2
      refine (mul_le_mul_of_nonneg_left (he m _ hGdeg) (pow_nonneg hR.le m)).trans ?_
      rw [hpow]
      calc R ^ 2 * R ^ (m - 2) * (e m * scalarRms volume (ball 0 1)
            (fun x => eval x (homogeneousComponent (m - 2) (polyDivGrad A Q))))
          = e m * (R ^ 2 * scalarRms volume (ball 0 R)
            (fun x => eval x (homogeneousComponent (m - 2) (polyDivGrad A Q)))) := by
            rw [h2]; ring
        _ ≤ e m * (R ^ 2 * (C27 * scalarRms volume (ball 0 R)
            (fun x => eval x (polyDivGrad A Q)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (sq_nonneg R)) (he0 m)
        _ = _ := by ring
  rw [gradedProjection_apply]
  refine (scalarRms_eval_sum_le _ _ R).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
  rw [← Finset.sum_mul]
  ring

/-- The properties of the projection `T : P_k → Q_k` used for Corollary 3.10, with the constant
`C` of (N1) and (N2). -/
def IsGradedProjection (A : Mat d) (k : ℕ)
    (T : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ) (C : ℝ) : Prop :=
  ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k →
    (T Q).totalDegree ≤ k ∧ polyDivGrad A (T Q) = polyDivGrad A Q ∧ T (T Q) = T Q ∧
    (polyDivGrad A Q = 0 → T Q = 0) ∧ ∀ R : ℝ, 0 < R →
      scalarRms volume (ball 0 R) (fun x => eval x (T Q)) ≤
        C * scalarRms volume (ball 0 R) (fun x => eval x Q) ∧
      scalarRms volume (ball 0 R) (fun x => eval x (T Q)) ≤
        C * R ^ 2 * scalarRms volume (ball 0 R) (fun x => eval x (polyDivGrad A Q))

/-- The projection for one `A`, with a constant depending on `A`. -/
theorem exists_isGradedProjection (A : Mat d) (k : ℕ) :
    ∃ (T : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ) (C : ℝ), 0 ≤ C ∧
      IsGradedProjection A k T C := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_scalarRms_gradedProjection_le A k
  obtain ⟨C₂, hC₂, h₂⟩ := exists_scalarRms_gradedProjection_le_polyDivGrad A k
  refine ⟨gradedProjection A k, max C₁ C₂, le_max_of_le_left hC₁, fun Q hQ =>
    ⟨totalDegree_gradedProjection_le A k Q, polyDivGrad_gradedProjection A hQ,
      gradedProjection_idem A k Q, fun h => gradedProjection_eq_zero h, fun R hR => ⟨?_, ?_⟩⟩⟩
  · exact (h₁ Q hQ R hR).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (scalarRms_nonneg _ _))
  · exact (h₂ Q hQ R hR).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg R)) (scalarRms_nonneg _ _))

/-! ## A constant independent of `ā`: transport from the Laplacian -/

theorem scalarRms_eval_compMat_inv_le {M : Mat d} (hdet : M.det ≠ 0) (hΛ : 0 < Λ)
    (hA : HomogenizedMatrixBounds (M * M.transpose) Λ)
    (hsym : (M * M.transpose).transpose = M * M.transpose) (Q : MvPolynomial (Fin d) ℝ)
    {R : ℝ} (hR : 0 < R) :
    scalarRms volume (ball 0 R) (fun x => eval x (compMat M⁻¹ Q)) ≤
      Real.sqrt |M.det| * scalarRms volume (ball 0 R) (fun x => eval x Q) := by
  have hEB := matrixEllipsoid_subset_ball_sqrt hdet hΛ hA hsym R
  have hL2 : MemLp (fun x => eval x (compMat M⁻¹ Q)) 2 (volume.restrict (matrixEllipsoid M R)) :=
    (memLp_eval_ball _ (Real.sqrt Λ * R)).mono_measure (Measure.restrict_mono hEB le_rfl)
  have h1 := scalarRms_le_sqrt_mul_of_subset (ball_subset_matrixEllipsoid hdet hA R)
    (volume_ball_ne_zero' 0 hR) (volume_matrixEllipsoid_lt_top M R).ne
    (volume_real_matrixEllipsoid M R).le (abs_nonneg _) hL2.integrable_sq
  rw [scalarRms_matrixEllipsoid_eq hdet R] at h1
  have e : (fun y => eval (M.mulVec y) (compMat M⁻¹ Q)) = fun y => eval y Q := by
    funext y
    rw [eval_compMat, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
  rwa [e] at h1

theorem scalarRms_eval_compMat_le {M : Mat d} (hdet : M.det ≠ 0) (hΛ : 0 < Λ)
    (hA : HomogenizedMatrixBounds (M * M.transpose) Λ)
    (hsym : (M * M.transpose).transpose = M * M.transpose) (Q : MvPolynomial (Fin d) ℝ)
    {R : ℝ} (hR : 0 < R) :
    scalarRms volume (ball 0 R) (fun x => eval x (compMat M Q)) ≤
      Real.sqrt (Real.sqrt Λ ^ d / |M.det|) *
        scalarRms volume (ball 0 (Real.sqrt Λ * R)) (fun x => eval x Q) := by
  have hEB := matrixEllipsoid_subset_ball_sqrt hdet hΛ hA hsym R
  have hsΛ : 0 < Real.sqrt Λ := Real.sqrt_pos.2 hΛ
  have hdet0 : 0 < |M.det| := abs_pos.2 hdet
  have hvol : volume.real (ball (0 : Vec d) (Real.sqrt Λ * R)) ≤
      (Real.sqrt Λ ^ d / |M.det|) * volume.real (matrixEllipsoid M R) := by
    rw [volume_real_matrixEllipsoid, volume_real_ball_mul hsΛ R]
    apply le_of_eq
    rw [div_mul_eq_mul_div, eq_div_iff hdet0.ne']
    ring
  have h1 := scalarRms_le_sqrt_mul_of_subset hEB (volume_matrixEllipsoid_ne_zero hdet hR)
    (volume_ball_ne_top' 0 _) hvol (by positivity) (memLp_eval_ball Q _).integrable_sq
  rw [scalarRms_matrixEllipsoid_eq hdet R] at h1
  have e : (fun y => eval (M.mulVec y) Q) = fun y => eval y (compMat M Q) :=
    funext fun y => (eval_compMat M Q y).symm
  rwa [e] at h1

/-- **Transport.** A projection for the Laplacian gives one for `ā = M Mᵀ`, by `x ↦ M⁻¹x`. -/
theorem isGradedProjection_transport {M : Mat d} (hdet : M.det ≠ 0) (hΛ : 1 ≤ Λ)
    (hA : HomogenizedMatrixBounds (M * M.transpose) Λ)
    (hsym : (M * M.transpose).transpose = M * M.transpose) {k : ℕ}
    {T : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ} {C₀ C27 : ℝ}
    (hT : IsGradedProjection 1 k T C₀) (hC₀ : 0 ≤ C₀)
    (h27 : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k → ∀ r t : ℝ, 0 < r → 1 ≤ t →
      scalarRms volume (ball 0 (t * r)) (fun x => eval x Q) ≤
        t ^ k * C27 * scalarRms volume (ball 0 r) (fun x => eval x Q)) :
    IsGradedProjection (M * M.transpose) k
      ((compMat M⁻¹).toLinearMap ∘ₗ T ∘ₗ (compMat M).toLinearMap)
      (Real.sqrt (Real.sqrt Λ ^ d) * C₀ * Real.sqrt Λ ^ k * C27) := by
  have hΛ0 : 0 < Λ := by linarith
  have hu := isUnit_iff_ne_zero.2 hdet
  have hdet0 : 0 < |M.det| := abs_pos.2 hdet
  have hMinv : ∀ x : Vec d, M.mulVec (M⁻¹.mulVec x) = x := fun x => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu, Matrix.one_mulVec]
  have hinvM : ∀ x : Vec d, M⁻¹.mulVec (M.mulVec x) = x := fun x => by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu, Matrix.one_mulVec]
  have hc1 : ∀ P, compMat M⁻¹ (compMat M P) = P := compMat_compMat hMinv
  have hc2 : ∀ P, compMat M (compMat M⁻¹ P) = P := compMat_compMat hinvM
  have hId : M⁻¹ * (M * M.transpose) * M⁻¹.transpose = 1 := by
    have h1 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hu
    have h2 : M.transpose * M⁻¹.transpose = 1 := by
      rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul, h2]
  have hL1 : ∀ P, polyDivGrad 1 (compMat M P) = compMat M (polyDivGrad (M * M.transpose) P) :=
    fun P => by rw [polyDivGrad_compMat, Matrix.mul_one]
  have hLA : ∀ W, polyDivGrad (M * M.transpose) (compMat M⁻¹ W) =
      compMat M⁻¹ (polyDivGrad 1 W) := fun W => by rw [polyDivGrad_compMat, hId]
  have hsΛ1 : 1 ≤ Real.sqrt Λ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hΛ
  have hprod : Real.sqrt |M.det| * Real.sqrt (Real.sqrt Λ ^ d / |M.det|) =
      Real.sqrt (Real.sqrt Λ ^ d) := by
    rw [← Real.sqrt_mul (abs_nonneg _)]
    congr 1
    field_simp
  intro Q hQ
  have hQ' : (compMat M Q).totalDegree ≤ k := (totalDegree_compMat_le M Q).trans hQ
  obtain ⟨hdeg, hL, hidem, hzero, hN⟩ := hT (compMat M Q) hQ'
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  refine ⟨(totalDegree_compMat_le _ _).trans hdeg, by rw [hLA, hL, hL1, hc1],
    by rw [hc2, hidem], fun h => by rw [hzero (by rw [hL1, h, map_zero]), map_zero],
    fun R hR => ⟨?_, ?_⟩⟩
  · have hRt := h27 Q hQ R (Real.sqrt Λ) hR hsΛ1
    calc _ ≤ Real.sqrt |M.det| *
          scalarRms volume (ball 0 R) (fun x => eval x (T (compMat M Q))) :=
          scalarRms_eval_compMat_inv_le hdet hΛ0 hA hsym _ hR
      _ ≤ Real.sqrt |M.det| *
          (C₀ * scalarRms volume (ball 0 R) (fun x => eval x (compMat M Q))) :=
          mul_le_mul_of_nonneg_left (hN R hR).1 (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt |M.det| * (C₀ * (Real.sqrt (Real.sqrt Λ ^ d / |M.det|) *
          (Real.sqrt Λ ^ k * C27 * scalarRms volume (ball 0 R) (fun x => eval x Q)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC₀)
            (Real.sqrt_nonneg _)
          exact (scalarRms_eval_compMat_le hdet hΛ0 hA hsym Q hR).trans
            (mul_le_mul_of_nonneg_left hRt (Real.sqrt_nonneg _))
      _ = _ := by rw [← hprod]; ring
  · have hLQ := totalDegree_polyDivGrad_le (M * M.transpose) hQ
    have hRt := h27 _ hLQ R (Real.sqrt Λ) hR hsΛ1
    have hN2 := (hN R hR).2
    rw [hL1] at hN2
    calc _ ≤ Real.sqrt |M.det| *
          scalarRms volume (ball 0 R) (fun x => eval x (T (compMat M Q))) :=
          scalarRms_eval_compMat_inv_le hdet hΛ0 hA hsym _ hR
      _ ≤ Real.sqrt |M.det| * (C₀ * R ^ 2 * scalarRms volume (ball 0 R)
          (fun x => eval x (compMat M (polyDivGrad (M * M.transpose) Q)))) :=
          mul_le_mul_of_nonneg_left hN2 (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt |M.det| * (C₀ * R ^ 2 * (Real.sqrt (Real.sqrt Λ ^ d / |M.det|) *
          (Real.sqrt Λ ^ k * C27 * scalarRms volume (ball 0 R)
            (fun x => eval x (polyDivGrad (M * M.transpose) Q))))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
            (mul_nonneg hC₀ (sq_nonneg R))) (Real.sqrt_nonneg _)
          exact (scalarRms_eval_compMat_le hdet hΛ0 hA hsym _ hR).trans
            (mul_le_mul_of_nonneg_left hRt (Real.sqrt_nonneg _))
      _ = _ := by rw [← hprod]; ring

/-- **(N1) and (N2) with a constant `C(k, d, Λ)`** for every symmetric `ā` with `1 ≤ ā ≤ Λ`. -/
theorem exists_uniform_isGradedProjection (hΛ : 1 ≤ Λ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : Mat d, A.transpose = A → HomogenizedMatrixBounds A Λ →
      ∃ T : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ, IsGradedProjection A k T C := by
  obtain ⟨T₀, C₀, hC₀, hT₀⟩ := exists_isGradedProjection (1 : Mat d) k
  obtain ⟨C27, hC27, h27⟩ := exists_scalarRms_ball_mul_le (d := d) k
  refine ⟨Real.sqrt (Real.sqrt Λ ^ d) * C₀ * Real.sqrt Λ ^ k * C27,
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC₀)
      (pow_nonneg (Real.sqrt_nonneg _) k)) hC27, fun A hsym hA => ?_⟩
  obtain ⟨M, hdet, hMA⟩ := exists_mul_transpose_eq hsym hA
  have hA' : HomogenizedMatrixBounds (M * M.transpose) Λ := by rw [hMA]; exact hA
  have hsym' : (M * M.transpose).transpose = M * M.transpose := by rw [hMA]; exact hsym
  have h := isGradedProjection_transport hdet hΛ hA' hsym' hT₀ hC₀ h27
  rw [hMA] at h
  exact ⟨_, h⟩

/-! ## The statement -/

/-- `P_k`: the polynomial functions on `ℝ^d` of degree at most `k`. -/
def polynomialFunctions (d k : ℕ) : Set (Vec d → ℝ) :=
  {p | ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ k ∧ ∀ x, p x = MvPolynomial.eval x P}

/-- `f = -∇·(A∇p)`. -/
def divergenceRhs (A : Mat d) (p : Vec d → ℝ) : Vec d → ℝ :=
  fun x => -∑ i, coordinateDerivative i (fun y => (A.mulVec (gradient p y)) i) x

theorem divergenceRhs_eval (A : Mat d) (P : MvPolynomial (Fin d) ℝ) :
    divergenceRhs A (fun y => eval y P) = fun x => (-1) * eval x (polyDivGrad A P) := by
  funext x
  have e : ∀ i, (fun y => (A.mulVec (gradient (fun z => eval z P) y)) i) =
      fun y => eval y (∑ j, MvPolynomial.C (A i j) * pderiv j P) :=
    fun i => funext fun y => mulVec_gradient_eval A P y i
  simp only [divergenceRhs, e, coordinateDerivative_eval_mvPolynomial]
  simp only [polyDivGrad_apply, map_sum, MvPolynomial.pderiv_C_mul, MvPolynomial.smul_eq_C_mul,
    map_mul, MvPolynomial.eval_C, neg_one_mul]

/-- The `j = 0` term of the bracket of (3.79) bounds `R² ‖∇·ā∇p‖_{L̲²(B_R)}` (and `∇·ā∇p = 0`
when `k = 0`). -/
theorem sq_mul_scalarRms_polyDivGrad_le (A : Mat d) {P : MvPolynomial (Fin d) ℝ} {k : ℕ}
    (hP : P.totalDegree ≤ k) {R : ℝ} (hR : 0 < R) :
    R ^ 2 * scalarRms volume (ball 0 R) (fun x => eval x (polyDivGrad A P)) ≤
      ∑ j ∈ Finset.range k, R ^ (j + 2) * ⨆ x : ball (0 : Vec d) R,
        ‖iteratedFDeriv ℝ j (divergenceRhs A (fun y => eval y P)) x.1‖ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : polyDivGrad A P = 0 :=
      polyDivGrad_eq_zero A (k := 0) (by norm_num)
        ((MvPolynomial.mem_restrictTotalDegree _ _ _).2 hP)
    simp [h0, scalarRms_zero_fun]
  · have hS : ∀ j ∈ Finset.range k, 0 ≤ R ^ (j + 2) * ⨆ x : ball (0 : Vec d) R,
        ‖iteratedFDeriv ℝ j (divergenceRhs A (fun y => eval y P)) x.1‖ :=
      fun j _ => mul_nonneg (pow_nonneg hR.le _) (Real.iSup_nonneg fun _ => norm_nonneg _)
    refine le_trans ?_ (Finset.single_le_sum hS (Finset.mem_range.2 hk))
    rw [zero_add]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hR.le 2)
    have hcont : Continuous (divergenceRhs A (fun y => eval y P)) := by
      rw [divergenceRhs_eval]; exact continuous_const.mul (MvPolynomial.continuous_eval _)
    have h := scalarRms_le_iSup_norm_iteratedFDeriv_zero hcont hR
    have hrms : scalarRms volume (ball 0 R) (divergenceRhs A (fun y => eval y P)) =
        scalarRms volume (ball 0 R) (fun x => eval x (polyDivGrad A P)) := by
      rw [divergenceRhs_eval, scalarRms_const_mul, abs_neg, abs_one, one_mul]
    rwa [hrms] at h

/-- **(3.80), the affine structure**: for `v ∈ A_k[p]`, `A_k[p] = v + A_k`. -/
theorem corollary_3_10_affine (P : Measure (CoefficientField d Λ))
    (a : CoefficientField d Λ) (k : ℕ) {p v : Vec d → ℝ}
    (hv : v ∈ solutionGrowthSpaceSource a (homogenizedMatrix P) k p) (u : Vec d → ℝ) :
    u ∈ solutionGrowthSpaceSource a (homogenizedMatrix P) k p ↔
      (fun x => u x - v x) ∈ solutionGrowthSpace a k := by
  refine ⟨fun hu => sub_mem_solutionGrowthSpace_of_source hu hv, fun hu => ?_⟩
  have h := add_mem_solutionGrowthSpaceSource hv hu
  have e : (fun x => v x + (u x - v x)) = u := funext fun x => by ring
  rwa [e] at h

/-! ## The reduction to Theorem 3.8 and Lemma 3.9, for one coefficient field -/

/-- (i)_k for one coefficient field: from Lemma 3.9 for `Tp'` and Theorem 3.8 (i). -/
theorem corollary_3_10_i_of {a : CoefficientField d Λ} {A : Mat d} {k : ℕ}
    {T : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ} {CN C38 C39 δ δ38 δ39 Xa : ℝ}
    (hT : IsGradedProjection A k T CN) (hC38 : 0 ≤ C38) (hC39 : 0 ≤ C39)
    (hX : 1 ≤ Xa) (hδ38 : δ ≤ δ38) (hδ39 : δ ≤ δ39)
    (h39 : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k →
      ∃ u ∈ solutionGrowthSpaceSource a A k (fun x => eval x Q), ∀ R : ℝ, Xa ≤ R →
        scalarRms volume (ball 0 R) (fun x => u x - eval x Q) ≤
          C39 * R ^ (-δ39) * scalarRms volume (ball 0 R) (fun x => eval x Q))
    (h38 : ∀ u ∈ solutionGrowthSpace a k, ∃ p ∈ harmonicPolys A k, ∀ R : ℝ, Xa ≤ R →
      scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
        C38 * R ^ (-δ38) * scalarRms volume (ball 0 R) p)
    (u : Vec d → ℝ)
    (hu : ∃ p' ∈ polynomialFunctions d k, u ∈ solutionGrowthSpaceSource a A k p') :
    ∃ p ∈ polynomialFunctions d k, u ∈ solutionGrowthSpaceSource a A k p ∧
      ∀ R : ℝ, Xa ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
        (C39 * CN + C38 * (1 + CN)) * R ^ (-δ) * scalarRms volume (ball 0 R) p := by
  obtain ⟨p', ⟨P', hP', hp'e⟩, hu⟩ := hu
  obtain rfl : p' = fun x => eval x P' := funext hp'e
  obtain ⟨hdeg, hL, hidem, -, -⟩ := hT P' hP'
  have huq : u ∈ solutionGrowthSpaceSource a A k (fun x => eval x (T P')) :=
    (mem_solutionGrowthSpaceSource_eval_iff hL).2 hu
  obtain ⟨v, hv, hvb⟩ := h39 (T P') hdeg
  obtain ⟨h, hh, hhb⟩ := h38 _ (sub_mem_solutionGrowthSpace_of_source huq hv)
  obtain ⟨H, hH, hhe⟩ := hh.1
  obtain rfl : h = fun x => eval x H := funext hhe
  have hLH : polyDivGrad A H = 0 := polyDivGrad_eq_zero_of_mem_harmonicPolys hh
  have hdegs : (T P' + H).totalDegree ≤ k :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le hdeg hH)
  refine ⟨fun x => eval x (T P' + H), ⟨T P' + H, hdegs, fun x => rfl⟩,
    (mem_solutionGrowthSpaceSource_eval_iff (by rw [map_add, hLH, add_zero, hL])).2 hu,
    fun R hR => ?_⟩
  have hR1 : 1 ≤ R := hX.trans hR
  have hR0 : 0 < R := by linarith
  have hTs : T (T P' + H) = T P' := by
    rw [map_add, hidem, (hT H hH).2.2.2.1 hLH, add_zero]
  have hq : scalarRms volume (ball 0 R) (fun x => eval x (T P')) ≤
      CN * scalarRms volume (ball 0 R) (fun x => eval x (T P' + H)) := by
    have := ((hT _ hdegs).2.2.2.2 R hR0).1
    rwa [hTs] at this
  have hhn : scalarRms volume (ball 0 R) (fun x => eval x H) ≤
      scalarRms volume (ball 0 R) (fun x => eval x (T P' + H)) +
        scalarRms volume (ball 0 R) (fun x => eval x (T P')) := by
    have e : (fun x => eval x H) = fun x => eval x (T P' + H) - eval x (T P') :=
      funext fun x => by rw [map_add]; ring
    rw [e]
    exact scalarRms_sub_le (memLp_eval_ball _ R) (memLp_eval_ball _ R)
  have e : (fun x => u x - eval x (T P' + H)) =
      fun x => (v x - eval x (T P')) + ((u x - v x) - eval x H) :=
    funext fun x => by rw [map_add]; ring
  have huR := (huq.1 R hR0).1
  have hvR := (hv.1 R hR0).1
  have hadd := scalarRms_add_le (f := fun x => v x - eval x (T P'))
    (g := fun x => (u x - v x) - eval x H) (hvR.sub (memLp_eval_ball _ R))
    ((huR.sub hvR).sub (memLp_eval_ball _ R))
  have b1 := hvb R hR
  have b2 := hhb R hR
  beta_reduce at b2
  have hρ0 : 0 ≤ R ^ (-δ) := Real.rpow_nonneg hR0.le _
  have hρ38 : R ^ (-δ38) ≤ R ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hρ39 : R ^ (-δ39) ≤ R ^ (-δ) := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hqn := scalarRms_nonneg (d := d) (ball 0 R) (fun x => eval x (T P'))
  have hHn := scalarRms_nonneg (d := d) (ball 0 R) (fun x => eval x H)
  have hpn := scalarRms_nonneg (d := d) (ball 0 R) (fun x => eval x (T P' + H))
  have s1 : C39 * R ^ (-δ39) * scalarRms volume (ball 0 R) (fun x => eval x (T P')) ≤
      C39 * R ^ (-δ) * (CN * scalarRms volume (ball 0 R) (fun x => eval x (T P' + H))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hρ39 hC39) hq hqn (mul_nonneg hC39 hρ0)
  have s2 : C38 * R ^ (-δ38) * scalarRms volume (ball 0 R) (fun x => eval x H) ≤
      C38 * R ^ (-δ) * ((1 + CN) * scalarRms volume (ball 0 R) (fun x => eval x (T P' + H))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hρ38 hC38) (by linarith) hHn (mul_nonneg hC38 hρ0)
  rw [e]
  have hfin : (C39 * CN + C38 * (1 + CN)) * R ^ (-δ) *
      scalarRms volume (ball 0 R) (fun x => eval x (T P' + H)) =
      C39 * R ^ (-δ) * (CN * scalarRms volume (ball 0 R) (fun x => eval x (T P' + H))) +
        C38 * R ^ (-δ) * ((1 + CN) *
          scalarRms volume (ball 0 R) (fun x => eval x (T P' + H))) := by ring
  rw [hfin]
  linarith

/-- (ii)_k for one coefficient field: Lemma 3.9. -/
theorem corollary_3_10_ii_of {a : CoefficientField d Λ} {A : Mat d} {k : ℕ}
    {C39 δ δ39 Xa : ℝ} (hX : 1 ≤ Xa) (hδ39 : δ ≤ δ39) (hC39 : 0 ≤ C39)
    (h39 : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k →
      ∃ u ∈ solutionGrowthSpaceSource a A k (fun x => eval x Q), ∀ R : ℝ, Xa ≤ R →
        scalarRms volume (ball 0 R) (fun x => u x - eval x Q) ≤
          C39 * R ^ (-δ39) * scalarRms volume (ball 0 R) (fun x => eval x Q))
    (p : Vec d → ℝ) (hp : p ∈ polynomialFunctions d k) :
    ∃ u ∈ solutionGrowthSpaceSource a A k p, ∀ R : ℝ, Xa ≤ R →
      scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
        C39 * R ^ (-δ) * scalarRms volume (ball 0 R) p := by
  obtain ⟨P, hP, hpe⟩ := hp
  obtain rfl : p = fun x => eval x P := funext hpe
  obtain ⟨u, hu, hub⟩ := h39 P hP
  refine ⟨u, hu, fun R hR => (hub R hR).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (hX.trans hR) (by linarith)) hC39) (scalarRms_nonneg _ _)

/-- (iii)_k for one coefficient field: Lemma 3.9 for `Tp`, Theorem 3.8 (iii) for the
difference, (N2), and the `j = 0` term of the bracket. -/
theorem corollary_3_10_iii_of {a : CoefficientField d Λ} {A : Mat d} {k : ℕ}
    {T : MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ} {CN C38 C39 δ39 Xa : ℝ}
    (hT : IsGradedProjection A k T CN) (hCN : 0 ≤ CN) (hC38 : 0 ≤ C38) (hC39 : 0 ≤ C39)
    (hX : 1 ≤ Xa) (hδ39 : 0 ≤ δ39)
    (h39 : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k →
      ∃ u ∈ solutionGrowthSpaceSource a A k (fun x => eval x Q), ∀ R : ℝ, Xa ≤ R →
        scalarRms volume (ball 0 R) (fun x => u x - eval x Q) ≤
          C39 * R ^ (-δ39) * scalarRms volume (ball 0 R) (fun x => eval x Q))
    (h38 : ∀ R : ℝ, Xa ≤ R → ∀ u, IsSolutionBall a R u → ∃ φ ∈ solutionGrowthSpace a k,
      ∀ r : ℝ, Xa ≤ r → r ≤ R → scalarRms volume (ball 0 r) (fun x => u x - φ x) ≤
        C38 * (r / R) ^ (k + 1) * scalarRms volume (ball 0 R) u)
    (R : ℝ) (hR : Xa ≤ R) (p : Vec d → ℝ) (hp : p ∈ polynomialFunctions d k) (u : Vec d → ℝ)
    (hu : IsSourceSolutionBall a A p R u) :
    ∃ φ ∈ solutionGrowthSpaceSource a A k p, ∀ r : ℝ, Xa ≤ r → r ≤ R →
      scalarRms volume (ball 0 r) (fun x => u x - φ x) ≤
        C38 * (r / R) ^ (k + 1) * scalarRms volume (ball 0 R) u +
        C38 * (C39 + 1) * CN * (r / R) ^ (k + 1) * ∑ j ∈ Finset.range k, R ^ (j + 2) *
          ⨆ x : ball (0 : Vec d) R, ‖iteratedFDeriv ℝ j (divergenceRhs A p) x.1‖ := by
  obtain ⟨P, hP, hpe⟩ := hp
  obtain rfl : p = fun x => eval x P := funext hpe
  have hR1 : 1 ≤ R := hX.trans hR
  have hR0 : 0 < R := by linarith
  obtain ⟨hdeg, hL, -, -, hN⟩ := hT P hP
  have huq : IsSourceSolutionBall a A (fun x => eval x (T P)) R u :=
    (isSourceSolutionBall_eval_iff hL).2 hu
  obtain ⟨v, hv, hvb⟩ := h39 (T P) hdeg
  have hvR := hv.1 R hR0
  obtain ⟨φ', hφ', hφb⟩ := h38 R hR _ (huq.sub hvR)
  refine ⟨fun x => v x + φ' x,
    (mem_solutionGrowthSpaceSource_eval_iff hL).1 (add_mem_solutionGrowthSpaceSource hv hφ'),
    fun r hr hrR => ?_⟩
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = ∑ j ∈ Finset.range k, R ^ (j + 2) *
      ⨆ x : ball (0 : Vec d) R,
        ‖iteratedFDeriv ℝ j (divergenceRhs A (fun x => eval x P)) x.1‖ := ⟨_, rfl⟩
  rw [← hSdef]
  have hsum := sq_mul_scalarRms_polyDivGrad_le A hP hR0
  rw [← hSdef] at hsum
  have e : (fun x => u x - (v x + φ' x)) = fun x => (u x - v x) - φ' x :=
    funext fun x => by ring
  rw [e]
  refine (hφb r hr hrR).trans ?_
  have huv := scalarRms_sub_le hu.1 hvR.1
  have hv1 := scalarRms_add_le (f := fun x => v x - eval x (T P)) (g := fun x => eval x (T P))
    (hvR.1.sub (memLp_eval_ball _ R)) (memLp_eval_ball _ R)
  simp only [sub_add_cancel] at hv1
  have hρ : R ^ (-δ39) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)
  have hqn := scalarRms_nonneg (d := d) (ball 0 R) (fun x => eval x (T P))
  have b1 : scalarRms volume (ball 0 R) (fun x => v x - eval x (T P)) ≤
      C39 * scalarRms volume (ball 0 R) (fun x => eval x (T P)) :=
    (hvb R hR).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hρ hC39).trans_eq (mul_one _)) hqn)
  have hq2 : scalarRms volume (ball 0 R) (fun x => eval x (T P)) ≤ CN * S :=
    ((hN R hR0).2.trans_eq (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left hsum hCN)
  have hX' : scalarRms volume (ball 0 R) (fun x => u x - v x) ≤
      scalarRms volume (ball 0 R) u + (C39 + 1) * CN * S := by
    have h3 : (C39 + 1) * scalarRms volume (ball 0 R) (fun x => eval x (T P)) ≤
        (C39 + 1) * (CN * S) := mul_le_mul_of_nonneg_left hq2 (by linarith)
    nlinarith
  have ht : 0 ≤ (r / R) ^ (k + 1) := pow_nonneg (div_nonneg (by linarith) hR0.le) _
  calc C38 * (r / R) ^ (k + 1) * scalarRms volume (ball 0 R) (fun x => u x - v x)
      ≤ C38 * (r / R) ^ (k + 1) * (scalarRms volume (ball 0 R) u + (C39 + 1) * CN * S) :=
        mul_le_mul_of_nonneg_left hX' (mul_nonneg hC38 ht)
    _ = _ := by ring

/-! ## Corollary 3.10 -/

/-- ROUTE DEVIATION (erratum E-3.10-scale): (3.79) is stated with R^{j+2}‖∇^j f‖_{L^∞(B_R)}
(j < k) in place of the printed R^j (a factor R² is missing in the print: the f-bracket must be
scaled like ‖u‖, since u(R·) solves an equation with right side R²f(R·)); the Hölder term
R^{k−1+β}[∇^{k−1}f]_{C^{0,β}(B_R)} is omitted because ∇^{k−1}f ≡ 0 for f = −∇·(ā∇p), p ∈ P_k.
The printed R^j form is plausible for the corollary but unproved; it is false for (3.83).

**Corollary 3.10** (AKM, p. 96): (i)_k, (ii)_k and (iii)_k with one `δ ∈ (0, ½]` and one random
scale `X_s ≤ O_s(C)` (3.77) for every `k`, the constants `C(k)` chosen before the law. By the
printed route: (ii)_k is Lemma 3.9; (i)_k and (iii)_k are Lemma 3.9 for the projection `Tp` and
Theorem 3.8 for the difference. -/
theorem corollary_3_10 (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s) (hsd : s < d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ (C : ℕ → ℝ) (CX : ℝ), (∀ k, 0 ≤ C k) ∧ 0 < CX ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P, ∀ k : ℕ,
      -- (i)_k, (3.78)
      (∀ u, (∃ p' ∈ polynomialFunctions d k,
          u ∈ solutionGrowthSpaceSource a (homogenizedMatrix P) k p') →
        ∃ p ∈ polynomialFunctions d k, u ∈ solutionGrowthSpaceSource a (homogenizedMatrix P) k p ∧
          ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
            C k * R ^ (-δ) * scalarRms volume (ball 0 R) p) ∧
      -- (ii)_k
      (∀ p ∈ polynomialFunctions d k,
        ∃ u ∈ solutionGrowthSpaceSource a (homogenizedMatrix P) k p,
          ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
            C k * R ^ (-δ) * scalarRms volume (ball 0 R) p) ∧
      -- (iii)_k, (3.79)
      (∀ R : ℝ, X a ≤ R → ∀ p ∈ polynomialFunctions d k, ∀ u,
        IsSourceSolutionBall a (homogenizedMatrix P) p R u →
        ∃ φ ∈ solutionGrowthSpaceSource a (homogenizedMatrix P) k p,
          ∀ r : ℝ, X a ≤ r → r ≤ R →
            scalarRms volume (ball 0 r) (fun x => u x - φ x) ≤
              C k * (r / R) ^ (k + 1) * scalarRms volume (ball 0 R) u +
              C k * (r / R) ^ (k + 1) * ∑ j ∈ Finset.range k, R ^ (j + 2) *
                ⨆ x : ball (0 : Vec d) R,
                  ‖iteratedFDeriv ℝ j (divergenceRhs (homogenizedMatrix P) p) x.1‖) := by
  obtain ⟨δ₃, hδ₃0, hδ₃2, C₃, CX₃, hC₃, hCX₃, h38⟩ := theorem_3_8_uniform hd hΛ hs hsd
  obtain ⟨δ₉, hδ₉0, C₉, CX₉, hC₉, hCX₉, h39⟩ := lemma_3_9 hd hΛ hs hsd
  choose CN hCN hproj using fun k : ℕ => exists_uniform_isGradedProjection (d := d) hΛ.le k
  have hCk : ∀ k, 0 ≤ (C₃ k + 1) * (C₉ k + 1) * (CN k + 1) := fun k =>
    mul_nonneg (mul_nonneg (by linarith [hC₃ k]) (by linarith [hC₉ k])) (by linarith [hCN k])
  refine ⟨min δ₃ δ₉, lt_min hδ₃0 hδ₉0, (min_le_left _ _).trans hδ₃2,
    fun k => (C₃ k + 1) * (C₉ k + 1) * (CN k + 1), (2 : ℝ) ^ s⁻¹ * max CX₃ CX₉, hCk,
    by have : 0 < max CX₃ CX₉ := lt_max_of_lt_left hCX₃
       positivity, fun P hP => ?_⟩
  obtain ⟨X₃, hX₃, hX₃1, h38ae⟩ := h38 P hP
  obtain ⟨X₉, hX₉, -, h39ae⟩ := h39 P hP
  have hΛ0 : (0 : ℝ) ≤ Λ := by linarith
  have hsym := homogenizedMatrix_transpose hP hΛ0
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix P) Λ := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hP hΛ0 ξ, (homogenizedMatrix_dot_bounds hP hΛ0 ξ).2⟩
  refine ⟨fun a => max (X₃ a) (X₉ a), osBound_max hX₃ hX₉,
    fun a => (hX₃1 a).trans (le_max_left _ _), ?_⟩
  filter_upwards [h38ae, h39ae] with a ha38 ha39
  intro k
  obtain ⟨T, hT⟩ := hproj k _ hsym hbd
  obtain ⟨h38i, -, h38iii⟩ := ha38 k
  have hXa1 : 1 ≤ max (X₃ a) (X₉ a) := (hX₃1 a).trans (le_max_left _ _)
  have h39' : ∀ Q : MvPolynomial (Fin d) ℝ, Q.totalDegree ≤ k →
      ∃ u ∈ solutionGrowthSpaceSource a (homogenizedMatrix P) k (fun x => eval x Q),
        ∀ R : ℝ, max (X₃ a) (X₉ a) ≤ R →
          scalarRms volume (ball 0 R) (fun x => u x - eval x Q) ≤
            C₉ k * R ^ (-δ₉) * scalarRms volume (ball 0 R) (fun x => eval x Q) := by
    intro Q hQ
    obtain ⟨u, hu, hub⟩ := ha39 k Q hQ
    exact ⟨u, hu, fun R hR => hub R ((le_max_right _ _).trans hR)⟩
  have h38i' : ∀ u ∈ solutionGrowthSpace a k, ∃ p ∈ harmonicPolys (homogenizedMatrix P) k,
      ∀ R : ℝ, max (X₃ a) (X₉ a) ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
        C₃ k * R ^ (-δ₃) * scalarRms volume (ball 0 R) p := by
    intro u hu
    obtain ⟨p, hp, hpb⟩ := h38i u hu
    exact ⟨p, hp, fun R hR => hpb R ((le_max_left _ _).trans hR)⟩
  have h38iii' : ∀ R : ℝ, max (X₃ a) (X₉ a) ≤ R → ∀ u, IsSolutionBall a R u →
      ∃ φ ∈ solutionGrowthSpace a k, ∀ r : ℝ, max (X₃ a) (X₉ a) ≤ r → r ≤ R →
        scalarRms volume (ball 0 r) (fun x => u x - φ x) ≤
          C₃ k * (r / R) ^ (k + 1) * scalarRms volume (ball 0 R) u := by
    intro R hR u hu
    obtain ⟨φ, hφ, hφb⟩ := h38iii R ((le_max_left _ _).trans hR) u hu
    exact ⟨φ, hφ, fun r hr hrR => hφb r ((le_max_left _ _).trans hr) hrR⟩
  have ha := hC₃ k
  have hb := hC₉ k
  have hc := hCN k
  have hab := mul_nonneg ha hb
  have habc := mul_nonneg hab hc
  have hac := mul_nonneg ha hc
  have hbc := mul_nonneg hb hc
  refine ⟨fun u hu => ?_, fun p hp => ?_, fun R hR p hp u hu => ?_⟩
  · obtain ⟨p, hp, hup, hb'⟩ := corollary_3_10_i_of hT ha hb hXa1 (min_le_left _ _)
      (min_le_right _ _) h39' h38i' u hu
    refine ⟨p, hp, hup, fun R hR => (hb' R hR).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _))
      (scalarRms_nonneg _ _))⟩
    nlinarith
  · obtain ⟨u, hu, hb'⟩ := corollary_3_10_ii_of hXa1 (min_le_right _ _) hb h39' p hp
    refine ⟨u, hu, fun R hR => (hb' R hR).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _))
      (scalarRms_nonneg _ _))⟩
    nlinarith
  · obtain ⟨φ, hφ, hb'⟩ := corollary_3_10_iii_of hT hc ha hb hXa1 hδ₉0.le h39' h38iii' R hR p hp
      u hu
    refine ⟨φ, hφ, fun r hr hrR => (hb' r hr hrR).trans ?_⟩
    have hR0 : 0 < R := by linarith
    have ht : 0 ≤ (r / R) ^ (k + 1) := pow_nonneg (div_nonneg (by linarith) hR0.le) _
    have hS : 0 ≤ ∑ j ∈ Finset.range k, R ^ (j + 2) * ⨆ x : ball (0 : Vec d) R,
        ‖iteratedFDeriv ℝ j (divergenceRhs (homogenizedMatrix P) p) x.1‖ :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (pow_nonneg hR0.le _) (Real.iSup_nonneg fun _ => norm_nonneg _)
    have hu0 := scalarRms_nonneg (d := d) (ball 0 R) u
    have h1 : C₃ k ≤ (C₃ k + 1) * (C₉ k + 1) * (CN k + 1) := by nlinarith
    have h2 : C₃ k * (C₉ k + 1) * CN k ≤ (C₃ k + 1) * (C₉ k + 1) * (CN k + 1) := by nlinarith
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 ht) hu0)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 ht) hS)

end QSH
