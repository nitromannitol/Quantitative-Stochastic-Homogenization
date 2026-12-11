import QuantitativeStochasticHomogenization.Ch03.Sec03.WeakRestriction
import QuantitativeStochasticHomogenization.Ch03.Sec03.TestMollification
import QuantitativeStochasticHomogenization.Ch04.Sec01.BaseExponent
import QuantitativeStochasticHomogenization.Ch04.Sec01.Proposition43
import QuantitativeStochasticHomogenization.Ch01.Sec04.FluxAverage

/-!
# Two inputs of the proof of Lemma 3.4

The restriction of a weak divergence to a smaller domain (`HasWeakDivergence.mono'`) and the bound
`|q|² ≤ Λ q·A⁻¹q` for a symmetric `1 ≤ A ≤ Λ` (`euclideanSq_le_mul_dot_inv_mulVec`). They were
proved in `CompactTestFluxBound` and `Lemma44` and are collected here, unchanged, so that
`Lemma34` does not import those files.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-- Restriction of a weak divergence to a smaller domain. -/
theorem HasWeakDivergence.mono' {U V : Set (Vec d)} (hVU : V ⊆ U) {F : Vec d → Vec d}
    {h : Vec d → ℝ} (H : HasWeakDivergence U F h) : HasWeakDivergence V F h := by
  refine ⟨fun i => (H.1 i).mono_set hVU, H.2.1.mono_set hVU, fun ψ hψ => ?_⟩
  have hψU : IsSpatialTest U ψ := ⟨hψ.1, hψ.2.1, hψ.2.2.trans hVU⟩
  have h1 := H.2.2 ψ hψU
  have e : ∀ W : Set (Vec d), tsupport ψ ⊆ W →
      ∫ x in W, dot (F x) (gradient ψ x) = ∫ x, dot (F x) (gradient ψ x) := fun W hW => by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have hx' : x ∉ tsupport ψ := fun h => hx (hW h)
    unfold dot gradient
    exact Finset.sum_eq_zero fun k _ => by
      rw [coordinateDerivative_eq_zero_of_notMem_tsupport hx' k, mul_zero]
  rw [e V hψ.2.2, ← e U hψU.2.2, h1, setIntegral_eq_integral_of_tsupport_subset hψU.2.2,
    setIntegral_eq_integral_of_tsupport_subset hψ.2.2]

/-- `|q|² ≤ Λ q·A⁻¹q` for a symmetric matrix with `1 ≤ A ≤ Λ`. -/
theorem euclideanSq_le_mul_dot_inv_mulVec {A : Mat d} (hA : HomogenizedMatrixBounds A Λ)
    (hsym : A.transpose = A) (hΛ : 0 ≤ Λ) (q : Vec d) :
    euclideanSq q ≤ Λ * dot q (A⁻¹.mulVec q) := by
  have hcoer : ∀ ξ, euclideanSq ξ ≤ dot ξ (A.mulVec ξ) := fun ξ => (hA ξ).1
  have hy : A.mulVec (A⁻¹.mulVec q) = q := mulVec_inv_mulVec (isUnit_det_of_coercive hcoer) q
  have hpsd : ∀ u, 0 ≤ dot u (A.mulVec u) := fun u =>
    (BaseExponent.euclideanSq_nonneg u).trans (hcoer u)
  have hcs := sq_dot_mulVec_le hsym hpsd (A⁻¹.mulVec q) q
  rw [hy] at hcs
  have e1 : dot (A⁻¹.mulVec q) q = dot q (A⁻¹.mulVec q) := by
    rw [dot_eq_dotProduct, dot_eq_dotProduct, dotProduct_comm]
  rw [e1] at hcs
  have hX := (dot_inv_mulVec_nonneg_le hcoer q).1
  have hE : 0 ≤ euclideanSq q := BaseExponent.euclideanSq_nonneg q
  have hup := (hA q).2
  change euclideanSq q ^ 2 ≤ _ at hcs
  rcases hE.eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg hΛ hX
  · have h1 : euclideanSq q * euclideanSq q ≤ euclideanSq q * (Λ * dot q (A⁻¹.mulVec q)) := by
      nlinarith [mul_le_mul_of_nonneg_right hup hX]
    exact le_of_mul_le_mul_left h1 hpos

end QSH
