import QuantitativeStochasticHomogenization.AppB.PolynomialCorrection
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Finite extrapolation for the integer-order Lipschitz extension

The Lagrange nodes lie in a short positive interval. Their weights reproduce
the restriction of every polynomial of total degree less than k to a ray,
evaluated at its origin. Derivatives beyond the total degree vanish.
-/

open scoped BigOperators
noncomputable section
namespace QSH.SteinLipschitz

variable {d k : ℕ}

/-- The k equally spaced nodes in [1,1+ε]. -/
def node (ε : ℝ) (i : Fin k) : ℝ := 1 + ε * ((i : ℝ) / ((k : ℝ) + 1))

theorem node_bounds {ε : ℝ} (hε : 0 ≤ ε) (i : Fin k) :
    1 ≤ node ε i ∧ node ε i ≤ 1 + ε := by
  have h1 : 0 < (k : ℝ) + 1 := by positivity
  have hi : (i : ℝ) ≤ k + 1 := by exact_mod_cast i.isLt.le.trans (Nat.le_succ k)
  constructor
  · unfold node
    exact le_add_of_nonneg_right (by positivity)
  · unfold node
    linarith [mul_le_of_le_one_right hε ((div_le_one h1).mpr hi)]

theorem node_injective {ε : ℝ} (hε : 0 < ε) :
    Function.Injective (node (k := k) ε) := by
  intro i j hij
  have h1 : 0 < (k : ℝ) + 1 := by positivity
  have he : ε * ((i : ℝ) / (k + 1)) = ε * ((j : ℝ) / (k + 1)) := by
    unfold node at hij
    linarith
  have hh := (mul_right_inj' hε.ne').mp he
  apply Fin.ext
  have h : (i : ℝ) = (j : ℝ) := (div_left_inj' h1.ne').mp hh
  exact_mod_cast h

/-- The extrapolation weights evaluate the Lagrange basis at zero. -/
def weight (ε : ℝ) (i : Fin k) : ℝ :=
  (Lagrange.basis Finset.univ (node ε) i).eval 0

theorem lagrange_reproduction {ε : ℝ} (hε : 0 < ε)
    (P : Polynomial ℝ) (hP : P.natDegree < k) :
    ∑ i : Fin k, weight ε i * P.eval (node ε i) = P.eval 0 := by
  classical
  have hd : P.degree < ((Finset.univ : Finset (Fin k)).card : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (by simpa using (show (P.natDegree : WithBot ℕ) < k
      from WithBot.coe_lt_coe.mpr hP))
  have he := Lagrange.eq_interpolate (node_injective (k := k) hε).injOn hd
  have h := congrArg (Polynomial.eval (0 : ℝ)) he
  simpa only [Lagrange.interpolate_apply, weight,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, mul_comm] using h.symm

/-- Restrict a multivariable polynomial to the affine line y+t w. -/
def ray (P : MvPolynomial (Fin d) ℝ) (y w : Vec d) : Polynomial ℝ :=
  MvPolynomial.aeval (fun i => Polynomial.C (y i) + Polynomial.C (w i) * Polynomial.X) P

theorem ray_degree_le (P : MvPolynomial (Fin d) ℝ) (y w : Vec d) :
    (ray P y w).natDegree ≤ P.totalDegree := by
  unfold ray
  have h := MvPolynomial.aeval_natDegree_le (m := P.totalDegree) (n := 1) P le_rfl
    (fun i => Polynomial.C (y i) + Polynomial.C (w i) * Polynomial.X)
    (fun i => (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      (by simpa using Polynomial.natDegree_C_mul_X_pow_le (w i) 1)))
  exact h.trans_eq (Nat.mul_one _)

theorem ray_eval (P : MvPolynomial (Fin d) ℝ) (y w : Vec d) (t : ℝ) :
    (ray P y w).eval t = MvPolynomial.eval (y + t • w) P := by
  unfold ray
  change Polynomial.evalRingHom t (MvPolynomial.aeval _ P) = _
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  have hR : (Polynomial.evalRingHom t).comp (algebraMap ℝ (Polynomial ℝ)) = RingHom.id ℝ := by
    ext a
    simp [Polynomial.algebraMap_eq]
  have hF : (Polynomial.evalRingHom t) ∘
      (fun i => Polynomial.C (y i) + Polynomial.C (w i) * Polynomial.X) = y + t • w := by
    funext i
    change (Polynomial.C (y i) + Polynomial.C (w i) * Polynomial.X).eval t = y i + t * w i
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_X, mul_comm (w i) t]
  rw [hR, hF, MvPolynomial.eval₂_id]

theorem polynomial_reproduction {ε : ℝ} (hε : 0 < ε)
    (P : MvPolynomial (Fin d) ℝ) (hP : P.totalDegree < k) (y w : Vec d) :
    ∑ i : Fin k, weight ε i * MvPolynomial.eval (y + node ε i • w) P =
      MvPolynomial.eval y P := by
  have h := lagrange_reproduction hε (ray P y w) ((ray_degree_le P y w).trans_lt hP)
  simpa only [ray_eval, zero_smul, add_zero] using h

/-- All iterated coordinate derivatives of order greater than the total
degree of a polynomial vanish, including repeated coordinate indices. -/
theorem listPderiv_zero_of_degree_lt (P : MvPolynomial (Fin d) ℝ) (l : List (Fin d))
    (hP : P.totalDegree < l.length) : listPderiv l P = 0 := by
  classical
  rw [MvPolynomial.as_sum P, map_sum]
  refine Finset.sum_eq_zero fun β hβ => ?_
  have hdeg := (MvPolynomial.le_totalDegree hβ).trans_lt hP
  rw [← sum_listCount l, Finsupp.sum_fintype _ _ (fun _ => rfl),
    Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
  have hcoord : ∃ i, β i < listCount l i := by
    by_contra hn
    push Not at hn
    exact (not_le_of_gt hdeg) (Finset.sum_le_sum fun i _ => hn i)
  obtain ⟨i, hi⟩ := hcoord
  rw [listPderiv_monomial]
  have hh : ∏ j : Fin d, ((β j).descFactorial (listCount l j) : ℝ) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.descFactorial_eq_zero_iff_lt.mpr hi]; simp)
  simp [hh]

end QSH.SteinLipschitz
