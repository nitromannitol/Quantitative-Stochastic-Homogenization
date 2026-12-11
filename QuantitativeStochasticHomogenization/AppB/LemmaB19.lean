import QuantitativeStochasticHomogenization.AppB.W2pBasic

/-!
# Lemma B.19: route-independent pieces

Armstrong–Kuusi–Mourrat, Appendix B, Lemma B.19 (Neumann problem in a cube, the `H²` estimate
(B.16)). The proof ends by identifying the given solution `w` of (B.15) with the restriction of
the constructed solution: two weak solutions of the Neumann problem have the same gradient
(`neumann_grad_ae_eq`; testing the difference of the two weak forms with the difference of the
solutions), so the second derivatives of one are second derivatives of the other
(`IsW2p.of_grad_ae_eq`).

The weak form of (B.15) on an open set `U` is `∫_U ∇w·∇φ = ∫_U f φ` for every `φ ∈ H¹(U)`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {U : Set (Vec d)}

/-- **Uniqueness of the gradient for the weak Neumann problem**: if `w₁, w₂ ∈ H¹(U)` both satisfy
`∫_U ∇wᵢ·∇φ = ∫_U f φ` for every `φ ∈ H¹(U)`, then `∇w₁ = ∇w₂` almost everywhere in `U`. -/
theorem neumann_grad_ae_eq {f w₁ w₂ : Vec d → ℝ} {Dw₁ Dw₂ : Vec d → Vec d}
    (h₁ : IsW1p U 2 w₁ Dw₁) (h₂ : IsW1p U 2 w₂ Dw₂)
    (e₁ : ∀ (φ : Vec d → ℝ) (Dφ : Vec d → Vec d), IsW1p U 2 φ Dφ →
      ∫ x in U, dot (Dw₁ x) (Dφ x) = ∫ x in U, f x * φ x)
    (e₂ : ∀ (φ : Vec d → ℝ) (Dφ : Vec d → Vec d), IsW1p U 2 φ Dφ →
      ∫ x in U, dot (Dw₂ x) (Dφ x) = ∫ x in U, f x * φ x) :
    Dw₁ =ᵐ[volume.restrict U] Dw₂ := by
  have hφ := h₁.linearCombination h₂ 1 (-1)
  set Dφ : Vec d → Vec d := fun x => (1 : ℝ) • Dw₁ x + (-1 : ℝ) • Dw₂ x
  have hint : ∀ G : Vec d → Vec d, MemLp G 2 (volume.restrict U) →
      Integrable (fun x => dot (G x) (Dφ x)) (volume.restrict U) := fun G hG =>
    integrable_finsetSum _ fun i _ => (hG.eval i).integrable_mul (hφ.2.1.eval i)
  have hzero : ∫ x in U, dot (Dw₁ x - Dw₂ x) (Dφ x) = 0 := by
    have e : ∀ x, dot (Dw₁ x - Dw₂ x) (Dφ x) = dot (Dw₁ x) (Dφ x) - dot (Dw₂ x) (Dφ x) :=
      fun x => by simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    simp only [e]
    rw [integral_sub (hint _ h₁.2.1) (hint _ h₂.2.1), e₁ _ _ hφ, e₂ _ _ hφ, sub_self]
  have hsq : ∀ x, dot (Dw₁ x - Dw₂ x) (Dφ x) = ∑ i, (Dw₁ x i - Dw₂ x i) ^ 2 := fun x => by
    simp only [dot, Dφ, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hsq] at hzero
  have hnn : 0 ≤ᵐ[volume.restrict U] fun x => ∑ i, (Dw₁ x i - Dw₂ x i) ^ 2 :=
    Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hI : Integrable (fun x => ∑ i, (Dw₁ x i - Dw₂ x i) ^ 2) (volume.restrict U) :=
    (hint _ (h₁.2.1.sub h₂.2.1)).congr (Filter.Eventually.of_forall hsq)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hI).1 hzero] with x hx
  funext i
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (Dw₁ x j - Dw₂ x j)).1 hx i
    (Finset.mem_univ i)
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)

/-- **Second derivatives through an almost-everywhere equal gradient**: if `u ∈ W^{1,p}(U)` has
gradient `Du`, `Du = Dv` almost everywhere in `U`, and each `∂_k v = Dv · k` is in `W^{1,p}(U)`
with gradient `D2u k`, then `u ∈ W^{2,p}(U)` with second derivatives `D2u`. -/
theorem IsW2p.of_grad_ae_eq {p : ℝ≥0∞} {u : Vec d → ℝ} {Du Dv : Vec d → Vec d}
    {D2u : Fin d → Vec d → Vec d} (hu : IsW1p U p u Du) (hDv : Dv =ᵐ[volume.restrict U] Du)
    (h2 : ∀ k : Fin d, IsW1p U p (fun x => Dv x k) (D2u k)) : IsW2p U p u Du D2u :=
  ⟨hu, fun k => (h2 k).congr_ae (hDv.mono fun _ hx => congrFun hx k) Filter.EventuallyEq.rfl⟩

end QSH
