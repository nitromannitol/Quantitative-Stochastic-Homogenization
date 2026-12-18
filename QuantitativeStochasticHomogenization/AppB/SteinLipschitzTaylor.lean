import QuantitativeStochasticHomogenization.AppB.SteinLipschitzExteriorEstimate
import PDEFoundation.Monotonicity.Core.TaylorPoly

/-!
# Taylor matching at the boundary

Construct the polynomial matching the coordinate derivatives at a
specified point, then apply the pinned Taylor formula along rays to the
residual. This supplies the vanishing of the lower-order difference
between a smooth function and its exterior integral as the depth goes
to zero.
-/

open MeasureTheory Filter Set MvPolynomial
open scoped NNReal ENNReal Topology ContDiff
noncomputable section
namespace QSH.SteinLipschitz

variable {d : ℕ}

private theorem listDerivative_perm {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {l l' : List (Fin d)} (h : l.Perm l') : listDerivative l f = listDerivative l' f := by
  induction h with
  | nil => rfl
  | cons i _ ih => rw [listDerivative_cons,listDerivative_cons,ih]
  | swap i j l =>
    simp only [listDerivative_cons]
    funext x
    exact coordinateDerivative_comm_of_contDiff_two ((contDiff_listDerivative hf l).of_le (by simp)) _ _ x
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem listDerivative_sub_smooth {f g : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (l : List (Fin d)) :
    listDerivative l (fun x => f x-g x) = fun x => listDerivative l f x-listDerivative l g x := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [listDerivative_cons,ih]
    funext x
    unfold coordinateDerivative
    change fderiv ℝ (listDerivative l f - listDerivative l g) x (unitVector i) = _
    rw [fderiv_sub ((contDiff_listDerivative hf l).differentiable (by simp) x)
      ((contDiff_listDerivative hg l).differentiable (by simp) x)]
    rfl

/-- A polynomial matches every derivative through order k at the chosen
center. The recursive construction uses the same top polynomial as the
mean-zero correction. -/
theorem exists_taylor_matching (k : ℕ) {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (y : Vec d) :
    ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ k ∧ ∀ l : List (Fin d), l.length ≤ k →
      listDerivative l f y = eval y (listPderiv l P) := by
  induction k generalizing f with
  | zero =>
    refine ⟨MvPolynomial.C (f y),by simp,fun l hl => ?_⟩
    have he : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    simp [listDerivative]
  | succ k ih =>
    let P := topPolynomial (k+1) fun l => listDerivative l f y
    have hP := totalDegree_topPolynomial_le (k+1) (fun l => listDerivative l f y)
    have hP' (l : List (Fin d)) (hl : l.length = k+1) :
        listPderiv l P = MvPolynomial.C (listDerivative l f y) :=
      listPderiv_topPolynomial (fun l l' _ hp => congrFun (listDerivative_perm hf hp) y) hl
    let p := fun x => eval x P
    have hp := contDiff_eval_mvPolynomial P (n := (⊤ : ℕ∞))
    obtain ⟨Q,hQ,hQ'⟩ := ih (hf.sub hp)
    refine ⟨P+Q,(totalDegree_add P Q).trans (max_le hP (hQ.trans (Nat.le_succ k))),fun l hl => ?_⟩
    rw [map_add,eval_add]
    by_cases hlt : l.length ≤ k
    · have h := hQ' l hlt
      rw [listDerivative_sub_smooth hf hp, listDerivative_eval] at h
      linarith
    · rw [hP' l (by omega),listPderiv_zero_of_degree_lt Q l (by omega),eval_C]
      simp

private theorem matching_iteratedFDeriv (k : ℕ) {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {y : Vec d} {P : MvPolynomial (Fin d) ℝ}
    (hP : ∀ l : List (Fin d), l.length ≤ k → listDerivative l f y = eval y (listPderiv l P)) :
    ∀ j ≤ k, iteratedFDeriv ℝ j (fun x => f x-eval x P) y = 0 := by
  intro j hj
  have hp := contDiff_eval_mvPolynomial P (n := (⊤ : ℕ∞))
  apply norm_eq_zero.mp
  refine le_antisymm ((norm_iteratedFDeriv_le_sum_listDerivative (hf.sub hp) j y).trans_eq ?_) (norm_nonneg _)
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [listDerivative_sub_smooth hf hp, listDerivative_eval]
  change ‖listDerivative (List.ofFn w) f y - eval y (listPderiv (List.ofFn w) P)‖ = 0
  rw [hP _ (by simpa using hj),sub_self,norm_zero]

/-- Uniform Taylor remainder of a smooth compactly supported function,
using the matching polynomial of degree k−1 at every evaluation point. -/
theorem exists_taylor_remainder {f : Vec d → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport f) {k : ℕ} (hk : 0 < k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Vec d, ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree < k ∧
      (∀ j < k, iteratedFDeriv ℝ j (fun x => f x-eval x P) y = 0) ∧
      ∀ x, |f x-eval x P| ≤ M * ‖x-y‖ ^ k := by
  have hD : Continuous (iteratedFDeriv ℝ k f) := hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)
  have hDc : HasCompactSupport (iteratedFDeriv ℝ k f) := hfc.iteratedFDeriv k
  obtain ⟨M,hM⟩ := hD.bounded_above_of_compact_support hDc
  refine ⟨max M 0,le_max_right _ _,fun y => ?_⟩
  obtain ⟨P,hP,hPw⟩ := exists_taylor_matching (k-1) hf y
  have hP' : P.totalDegree < k := by omega
  have hzero := matching_iteratedFDeriv (k-1) hf hPw
  refine ⟨P,hP',fun j hj => hzero j (by omega),fun x => ?_⟩
  let w := fun z => f z-eval z P
  let v := fun z => w (z+y)
  have hp := contDiff_eval_mvPolynomial P (n := (⊤ : ℕ∞))
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := (hf.sub hp).comp (contDiff_id.add contDiff_const)
  obtain ⟨ξ,hξ,he⟩ := PDE.taylor_line (U := (univ : Set (Vec d))) isOpen_univ
    (fun _ _ _ _ => mem_univ _) hv.contDiffOn (x := x-y) (mem_univ _) (k-1)
  have hsum : ∑ j ∈ Finset.range ((k-1)+1), (j.factorial : ℝ)⁻¹ *
      iteratedFDeriv ℝ j v 0 (fun _ => x-y) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [show v = fun z => w (z+y) from rfl,iteratedFDeriv_comp_add_right,zero_add,
      hzero j (by have := Finset.mem_range.mp hj; omega),zero_apply,mul_zero]
  rw [hsum,zero_add,show k-1+1 = k by omega] at he
  have hder : ∀ z, iteratedFDeriv ℝ k v z = iteratedFDeriv ℝ k f (z+y) := by
    intro z
    rw [show v = fun z => w (z+y) from rfl,iteratedFDeriv_comp_add_right,
      show w = fun z => f z-eval z P from rfl,
      fun_iteratedFDeriv_sub_apply (hf.contDiffAt.of_le (by exact_mod_cast le_top))
        (hp.contDiffAt.of_le (by exact_mod_cast le_top)),
      polynomial_iteratedFDeriv_zero hP',sub_zero]
  rw [hder] at he
  change |w x| ≤ _
  have he' : w x = v (x-y) := by simp [v]
  rw [he',he,abs_div,abs_of_nonneg (by positivity : 0 ≤ (k.factorial:ℝ))]
  calc _ ≤ |iteratedFDeriv ℝ k f (ξ • (x-y)+y) (fun _ => x-y)| :=
      div_le_self (abs_nonneg _) (by exact_mod_cast Nat.factorial_pos k)
    _ ≤ ‖iteratedFDeriv ℝ k f (ξ • (x-y)+y)‖ * ‖x-y‖ ^ k := by
      simpa only [Real.norm_eq_abs,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (iteratedFDeriv ℝ k f (ξ • (x-y)+y)).le_opNorm (fun _ => x-y)
    _ ≤ _ := mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left _ _)) (by positivity)

end QSH.SteinLipschitz
