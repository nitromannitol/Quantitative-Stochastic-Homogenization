import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Basic.Real.Basic

/-!
# Dimension of bounded-degree polynomial spaces

The monomials of total degree at most `k` in `d` variables are counted by adding a slack
exponent and applying the stars-and-bars formula.
-/

noncomputable section

namespace QSH

private theorem sum_option {d : ℕ} (f : Option (Fin d) →₀ ℕ) :
    f.sum (fun _ n => n) = f none + f.some.sum (fun _ n => n) := by
  exact f.sum_option_index (fun _ n => n) (fun _ => rfl) (fun _ _ _ => rfl)

/-- Exponents of total degree at most `k` correspond to multisets of `k` elements with an
additional slack coordinate. -/
def boundedExponentsEquivSym (d k : ℕ) :
    {f : Fin d →₀ ℕ // f.sum (fun _ n => n) ≤ k} ≃ Sym (Option (Fin d)) k :=
  (show {f : Fin d →₀ ℕ // f.sum (fun _ n => n) ≤ k} ≃
      {f : Option (Fin d) →₀ ℕ // f.sum (fun _ n => n) = k} from
    { toFun := fun f => ⟨f.val.optionElim (k - f.val.sum (fun _ n => n)), by
        rw [sum_option, Finsupp.optionElim_apply_none, Finsupp.some_optionElim]
        exact Nat.sub_add_cancel f.property⟩
      invFun := fun f => ⟨f.val.some, by
        have h := f.property
        rw [sum_option] at h
        omega⟩
      left_inv := fun f => by
        apply Subtype.ext
        exact Finsupp.some_optionElim _ _
      right_inv := fun f => by
        apply Subtype.ext
        have h := f.property
        rw [sum_option] at h
        have hs : k - f.val.some.sum (fun _ n => n) = f.val none := by omega
        change f.val.some.optionElim (k - f.val.some.sum (fun _ n => n)) = f.val
        rw [hs, Finsupp.optionElim_some] }).trans (Sym.equivNatSum _ _).symm

/-- The real vector space of polynomials of total degree at most `k` has dimension
`(d + k).choose k`. -/
theorem finrank_restrictTotalDegree (d k : ℕ) :
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin d) ℝ k) = (d + k).choose k := by
  classical
  change Module.finrank ℝ (MvPolynomial.restrictSupport ℝ
    {f : Fin d →₀ ℕ | f.sum (fun _ n => n) ≤ k}) = _
  rw [Module.finrank_eq_card_basis
    ((MvPolynomial.basisRestrictSupport ℝ
      {f : Fin d →₀ ℕ | f.sum (fun _ n => n) ≤ k}).reindex (boundedExponentsEquivSym d k)),
    Sym.card_sym_eq_choose]
  simp

end QSH
