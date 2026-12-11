import QuantitativeStochasticHomogenization.Front.Notation
import Mathlib

/-!
# Multi-index derivatives as iterated Fréchet derivatives

The iterated coordinate derivative `∂^β ψ` of `Front/Notation.lean` (`multiIndexDerivative`, the
right fold of `coordinateDerivative` over the list `L(β)` in which each `j` is repeated `β j`
times) is the iterated Fréchet derivative `D^{|β|} ψ` evaluated on the unit vectors listed by
`L(β)`, where `|β| = ∑ j, β j` is the length of `L(β)`.
-/

noncomputable section

namespace QSH

/-- The list `L(β)` of coordinate directions of a multi-index `β`: each `j` repeated `β j` times. -/
def multiIndexList {d m : ℕ} (β : Fin d → Fin (m + 1)) : List (Fin d) :=
  (List.finRange d).flatMap fun j => List.replicate (β j).val j

/-- The length of `L(β)` is the order `|β| = ∑ j, β j` of the multi-index. -/
theorem multiIndexList_length {d m : ℕ} (β : Fin d → Fin (m + 1)) :
    (multiIndexList β).length = ∑ j, (β j).val := by
  simp [multiIndexList, List.length_flatMap, Fin.sum_univ_def]

/-- A right fold of coordinate derivatives over a list `L` of directions is the `|L|`-th iterated
Fréchet derivative evaluated on the unit vectors listed by `L`. -/
theorem foldr_coordinateDerivative_eq_iteratedFDeriv {d : ℕ} (L : List (Fin d))
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ L.length ψ) (x : Vec d) :
    L.foldr coordinateDerivative ψ x =
      iteratedFDeriv ℝ L.length ψ x (fun k => unitVector (L.get k)) := by
  induction L generalizing x with
  | nil => simp
  | cons i L ih =>
    have hψ' : ContDiff ℝ L.length ψ := hψ.of_le (by simp)
    have hlt : ((L.length : ℕ) : WithTop ℕ∞) < ((i :: L).length : ℕ) := by
      exact_mod_cast Nat.lt_succ_self L.length
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ L.length ψ) x :=
      (hψ.differentiable_iteratedFDeriv hlt).differentiableAt
    have hfun : L.foldr coordinateDerivative ψ =
        fun y => iteratedFDeriv ℝ L.length ψ y (fun k => unitVector (L.get k)) :=
      funext (ih hψ')
    simp only [List.foldr_cons, List.length_cons]
    rw [iteratedFDeriv_succ_apply_left]
    simp only [coordinateDerivative]
    rw [hfun, fderiv_continuousMultilinear_apply_const_apply hdiff]
    rfl

/-- `∂^β ψ = D^{|β|} ψ (e_{L(β)_0}, …)` for `ψ` of class `C^{|β|}`. -/
theorem multiIndexDerivative_eq_iteratedFDeriv {d m : ℕ} (β : Fin d → Fin (m + 1))
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (multiIndexList β).length ψ) (x : Vec d) :
    multiIndexDerivative β ψ x =
      iteratedFDeriv ℝ (multiIndexList β).length ψ x
        (fun k => unitVector ((multiIndexList β).get k)) :=
  foldr_coordinateDerivative_eq_iteratedFDeriv (multiIndexList β) hψ x

/-- The unit vector `e_i` has norm one for the (sup) norm of `Vec d`. -/
theorem norm_unitVector {d : ℕ} (i : Fin d) : ‖unitVector i‖ = 1 := by
  simp [unitVector, Pi.norm_single]

/-- `|∂^β ψ(x)| ≤ ‖D^{|β|} ψ(x)‖ ∏_k ‖e_{L(β)_k}‖`. -/
theorem abs_multiIndexDerivative_le_mul_prod {d m : ℕ} (β : Fin d → Fin (m + 1))
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (multiIndexList β).length ψ) (x : Vec d) :
    |multiIndexDerivative β ψ x| ≤
      ‖iteratedFDeriv ℝ (multiIndexList β).length ψ x‖ *
        ∏ k, ‖unitVector ((multiIndexList β).get k)‖ := by
  rw [multiIndexDerivative_eq_iteratedFDeriv β hψ x, ← Real.norm_eq_abs]
  exact ContinuousMultilinearMap.le_opNorm _ _

/-- `|∂^β ψ(x)| ≤ ‖D^{|β|} ψ(x)‖`, since every `‖e_i‖ = 1`. -/
theorem abs_multiIndexDerivative_le {d m : ℕ} (β : Fin d → Fin (m + 1))
    {ψ : Vec d → ℝ} (hψ : ContDiff ℝ (multiIndexList β).length ψ) (x : Vec d) :
    |multiIndexDerivative β ψ x| ≤ ‖iteratedFDeriv ℝ (multiIndexList β).length ψ x‖ := by
  simpa [norm_unitVector] using abs_multiIndexDerivative_le_mul_prod β hψ x

end QSH
