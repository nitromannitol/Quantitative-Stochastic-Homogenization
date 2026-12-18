import QuantitativeStochasticHomogenization.AppB.PropositionB14HigherFractional

/-!
# Proposition B.14 in the one-plus norm

The special case asks for an extension for any W¹,p
input, with a potentially infinite fractional norm. The common map
extends those integer-order inputs as well. On finite fractional inputs
the bound is exactly Definition B.3 at m=1.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace QSH

variable {d : ℕ}

theorem fractionalSobolevNormOn_one_eq (α : ℝ) (p : ℝ≥0∞) (U : Set (Vec d))
    (g : List (Fin d) → Vec d → ℝ) :
    fractionalSobolevNormOn 1 α p U g =
      w1pNorm U p (g []) (fun x i => g [i] x) +
        ∑ i : Fin d, fractionalSeminormOn α p U (g [i]) := by
  rw [fractionalSobolevNormOn,wkpNorm_one]
  congr 1
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ fun w => by
    simp [List.ofFn_succ]

private theorem onePlus_eq_fractionalNorm {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (p : ℝ≥0∞) (g : List (Fin d) → Vec d → ℝ) :
    sobolevOnePlusNorm α p (g []) (fun x i => g [i] x) (fun _ _ => 0) =
      fractionalSobolevNormOn 1 α p univ g := by
  simp [fractionalSobolevNormOn_one_eq,sobolevOnePlusNorm,sobolevSeminorm,
    hα.ne',hα1,w1pNorm,Measure.restrict_univ]

/-- The exact pinned one-plus statement, with the same extension for finite
and infinite fractional input norms. -/
theorem proposition_B_14_onePlus : proposition_B_14_onePlus_statement := by
  intro d hd α p hα hα1 hp hpTop U hUb hU
  let r := p.toReal
  have hr : 1 < r := by rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpTop).2 hp
  have hpr : ENNReal.ofReal r = p := ENNReal.ofReal_toReal hpTop
  obtain ⟨E,C,hEI,hEF⟩ := proposition_B_14_higher_fractional (by omega : 0 < d) 1 hα hα1 hr hUb hU
  rw [hpr] at hEI hEF
  refine ⟨(C:ℝ)+1,E,by positivity,fun u Du hu => ?_⟩
  let g := gradFamily u Du
  have hg : IsWkp U p 1 u g := (isWkp_one_iff).2 ⟨rfl,hu⟩
  have hnorm : fractionalSobolevNormOn 1 α p U g = w1pNorm U p u Du +
      ∑ i : Fin d, fractionalSeminormOn α p U (fun x => Du x i) := by
    rw [fractionalSobolevNormOn_one_eq]
    rfl
  have hExt (G : List (Fin d) → Vec d → ℝ) (hG : IsWkp univ p 1 (E u) G)
      (he : E u =ᵐ[volume.restrict U] u) :
      IsW1p univ p (E u) (fun x i => G [i] x) ∧
        ∀ᵐ x ∂(volume.restrict U), E u x = u x ∧ (fun i => G [i] x) = Du x := by
    have hGU : IsWkp U p 1 (E u) G := SteinLipschitz.restrict_family hG (subset_univ U)
    have hgcomp (i : Fin d) : G [i] =ᵐ[volume.restrict U] g [i] :=
      hGU.ae_eq_family hU.1 hg he [i] (by simp) (by simp)
    refine ⟨(isWkp_one_iff.1 hG).2,?_⟩
    filter_upwards [he,ae_all_iff.2 hgcomp] with x hx hxi
    exact ⟨hx,funext hxi⟩
  by_cases hfin : ∀ w : Fin 1 → Fin d, fractionalSeminormOn α p U (g (List.ofFn w)) < ⊤
  · obtain ⟨G,hG,he,hGb⟩ := hEF u g ⟨hg,hfin⟩
    obtain ⟨hG₁,hge⟩ := hExt G hG.1 he
    refine ⟨fun x i => G [i] x,hG₁,hge,?_⟩
    rw [← hG.1.nil,onePlus_eq_fractionalNorm hα hα1,← hnorm]
    refine hGb.trans ?_
    exact mul_le_mul_left (by rw [ENNReal.ofReal_add (NNReal.zero_le_coe) zero_le_one,
      ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_one]; exact le_self_add) _
  · obtain ⟨G,hG,he⟩ := hEI u g hg
    obtain ⟨hG₁,hge⟩ := hExt G hG he
    refine ⟨fun x i => G [i] x,hG₁,hge,?_⟩
    push Not at hfin
    obtain ⟨w,hw⟩ := hfin
    have htop : fractionalSobolevNormOn 1 α p U g = ⊤ := by
      apply top_unique
      unfold fractionalSobolevNormOn
      exact hw.trans ((Finset.single_le_sum (f := fun w : Fin 1 → Fin d => fractionalSeminormOn α p U (g (List.ofFn w))) (fun _ _ => bot_le) (Finset.mem_univ w)).trans le_add_self)
    rw [← hnorm,htop,ENNReal.mul_top (by positivity)]
    exact le_top

end QSH
