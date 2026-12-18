import QuantitativeStochasticHomogenization.AppB.LinearLpRepresentative
import QuantitativeStochasticHomogenization.AppB.DefinitionB3
import QuantitativeStochasticHomogenization.AppB.PropositionB13Proof

/-!
# The measurable representative step in Propositions B.13 and B.14

The input may be specified on U only up to null sets. Apply a fixed linear
choice of representatives before the fractional chart extension. For (B.3) at
order between zero and one only the empty list of derivatives occurs.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section

namespace QSH
variable {d : ℕ} {U : Set (Vec d)}

/-- The corrected embedding on the domain for inputs that are only a.e.
strongly measurable there. Includes the endpoint q = ∞. -/
theorem proposition_B_13_ae (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U)
    {α β p : ℝ} {q : ℝ≥0∞} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β)
    (hβα : β < α) (hp1 : 1 < p) (hq1 : 1 ≤ q) (hβ : β ≤ α - d * (1 / p - q⁻¹.toReal)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Vec d → ℝ, AEStronglyMeasurable u (volume.restrict U) →
      fractionalSeminormOn β q U u ≤
        ENNReal.ofReal C * fractionalSeminormOn α (ENNReal.ofReal p) U u := by
  obtain ⟨C, hc, H⟩ := proposition_B_13 hU hUb hα0 hα1 hβ0 hβα hp1 hq1 hβ
  refine ⟨C, hc, fun u hu => ?_⟩
  rw [fractionalSeminormOn_congr_restrict hu.ae_eq_mk β q,
    fractionalSeminormOn_congr_restrict hu.ae_eq_mk α (ENNReal.ofReal p)]
  exact H _ hu.measurable_mk

private theorem fractional_norm_zero_order (U : Set (Vec d)) (p : ℝ≥0∞) (α : ℝ)
    (g : List (Fin d) → Vec d → ℝ) :
    fractionalSobolevNormOn 0 α p U g =
      eLpNorm (g []) p (volume.restrict U) + fractionalSeminormOn α p U (g []) := by
  unfold fractionalSobolevNormOn wkpNorm
  rw [zero_add, Finset.sum_range_one]
  simp

/-- Proposition B.14 in the entire range 0 < α < 1, with the norm (B.3).
The same operator works for all input functions and all derivative families. -/
theorem proposition_B_14_fractional (hU : IsLipschitzDomain U) (hb : Bornology.IsBounded U)
    {α p : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 1 < p) :
    ∃ (Ext : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ)) (C : ℝ), 0 < C ∧
      ∀ (u : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ),
        IsWkαp U (ENNReal.ofReal p) 0 α u g →
        ∃ G : List (Fin d) → Vec d → ℝ,
          IsWkαp univ (ENNReal.ofReal p) 0 α (Ext u) G ∧
          Ext u =ᵐ[volume.restrict U] u ∧
          fractionalSobolevNormOn 0 α (ENNReal.ofReal p) univ G ≤
            ENNReal.ofReal C * fractionalSobolevNormOn 0 α (ENNReal.ofReal p) U g := by
  obtain ⟨P, hP⟩ := exists_linear_measurable_representative (volume.restrict U)
  obtain ⟨E, C, hc, hE⟩ :=
    exists_fractionalLinearExtension_of_isLipschitzDomain hU hb hα hα1 hp.le
  refine ⟨E.comp P, C, hc, fun u g hu => ?_⟩
  have hm : MemLp u (ENNReal.ofReal p) (volume.restrict U) :=
    hu.1.nil ▸ hu.1.memLp [] (by simp)
  obtain ⟨hmu, heu⟩ := hP u hm.aestronglyMeasurable
  obtain ⟨_, hev, hbound⟩ := hE (P u) hmu
  rw [eLpNorm_congr_ae heu, fractionalSeminormOn_congr_restrict heu] at hbound
  have hsu : fractionalSeminormOn α (ENNReal.ofReal p) U u < ⊤ := by
    simpa only [List.ofFn_zero, hu.1.nil] using hu.2 (fun i => Fin.elim0 i)
  have hfin := hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨hm.eLpNorm_lt_top, hsu⟩))
  obtain ⟨hlp, hs⟩ := ENNReal.add_lt_top.mp hfin
  have hv : MemLp (E (P u)) (ENNReal.ofReal p) volume := hlp
  refine ⟨fun _ => E (P u), ⟨⟨rfl, fun _ _ => by simpa using hv,
    fun l _ hl => (Nat.not_lt_zero l.length hl).elim⟩, fun _ => hs⟩, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem hU.1.measurableSet, heu] with x hx he
    exact (hev x hx).trans he
  · rw [fractional_norm_zero_order, fractional_norm_zero_order, hu.1.nil, Measure.restrict_univ]
    exact hbound

end QSH
