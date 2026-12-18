import QuantitativeStochasticHomogenization.Ch10.Sec02.Lemma108Physical
import QuantitativeStochasticHomogenization.AppB.DefinitionB1

/-!
# Lemma 10.8 on a bounded Lipschitz domain

For each point of the compact closure of V take an interior cube, apply the
periodic argument on its outer cube, and add the resulting bounds on a finite
subcover. The constants depend only on the domains, dimension and Λ.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace QSH
namespace CaccioppoliResponse

variable {d : ℕ} {Λ : ℝ} {U V : Set (Vec d)}

private theorem reduce_energy {S₁ S₂ : Vec d → Vec d} {a : GeneralCoefficientField d Λ}
    (hS : a.IsResponseField U S₁ S₂) {W Z : Set (Vec d)} (hw : W ⊆ Z) (hz : Z ⊆ U) :
    ∫ x in W, (euclideanSq (S₁ x) + euclideanSq (S₂ x)) ≤
      ∫ x in Z, (euclideanSq (S₁ x) + euclideanSq (S₂ x)) := by
  have hi : IntegrableOn (fun x => euclideanSq (S₁ x) + euclideanSq (S₂ x)) U :=
    (integrable_euclideanSq_of_memLp hS.1.1).add (integrable_euclideanSq_of_memLp hS.2.1.1)
  exact setIntegral_mono_set (hi.mono_set hz) (Eventually.of_forall fun x =>
    add_nonneg (euclideanSq_nonneg _) (euclideanSq_nonneg _)) hw.eventuallyLE

private theorem combine {W Z : Set (Vec d)} (hw : W ⊆ U) (hz : Z ⊆ U) (hm : MeasurableSet Z)
    {K L : ℝ} (hb : EnergyBound Λ U W K) (hc : EnergyBound Λ U Z L) :
    EnergyBound Λ U (W ∪ Z) (K + L) := by
  intro a S₁ S₂ hS N hN h₁ h₂
  have hi : IntegrableOn (fun x => euclideanSq (S₁ x) + euclideanSq (S₂ x)) U :=
    (integrable_euclideanSq_of_memLp hS.1.1).add (integrable_euclideanSq_of_memLp hS.2.1.1)
  have e : W ∪ Z = (W \ Z) ∪ Z := by ext; simp
  rw [e, setIntegral_union disjoint_sdiff_left hm (hi.mono_set (sdiff_subset.trans hw))
    (hi.mono_set hz), add_mul]
  exact add_le_add ((reduce_energy hS sdiff_subset hw).trans (hb _ _ _ hS N hN h₁ h₂))
    (hc _ _ _ hS N hN h₁ h₂)

private theorem compact_energy [NeZero d] (Λ : ℝ) (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hs : closure V ⊆ U) : ∃ K : ℝ, 0 ≤ K ∧ EnergyBound Λ U V K := by
  let p := fun X : Set (Vec d) => ∃ W, X ⊆ W ∧ IsOpen W ∧ W ⊆ U ∧
    ∃ K : ℝ, 0 ≤ K ∧ EnergyBound Λ U W K
  have h : p (closure V) := by
    refine (hb.subset (subset_closure.trans hs)).isCompact_closure.induction_on (p := p) ?_ ?_ ?_ ?_
    · refine ⟨∅, Subset.rfl, isOpen_empty, empty_subset _, 0, le_rfl, ?_⟩
      intro a S₁ S₂ hS N hN h₁ h₂
      simp
    · rintro X Y hxy ⟨W, hy, hw⟩
      exact ⟨W, hxy.trans hy, hw⟩
    · rintro X Y ⟨W, hx, how, hw, K, hk, hK⟩ ⟨Z, hy, hoz, hz, L, hl, hL⟩
      exact ⟨W ∪ Z, union_subset_union hx hy, how.union hoz, union_subset hw hz,
        K + L, add_nonneg hk hl, combine hw hz hoz.measurableSet hK hL⟩
    · intro x hx
      obtain ⟨W, how, hxw, hw⟩ := exists_local_energy Λ ho hb.measure_lt_top.ne x (hs hx)
      exact ⟨W, mem_nhdsWithin_of_mem_nhds (how.mem_nhds hxw), W, Subset.rfl, how, hw⟩
  obtain ⟨W, hw, -, hwu, K, hk, hK⟩ := h
  refine ⟨K, hk, fun a S₁ S₂ hS N hN h₁ h₂ => ?_⟩
  exact (reduce_energy hS (subset_closure.trans hw) hwu).trans (hK _ _ _ hS N hN h₁ h₂)

private theorem vector_hat_finite (hU : volume U ≠ 0) (hut : volume U ≠ ⊤)
    {S : Vec d → Vec d} (hS : MemLp S 2 (volume.restrict U)) :
    vectorHatNegativeSobolevNorm U S ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun i _ => ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hatNegativeSobolevNorm_le_rms hU hut (hS.eval i))

private theorem rms_bound {S T : Vec d → Vec d}
    (hS : MemLp S 2 (volume.restrict V)) (hT : MemLp T 2 (volume.restrict V))
    {K N : ℝ} (hK : 0 ≤ K) (hN : 0 ≤ N)
    (h : ∫ x in V, (euclideanSq (S x) + euclideanSq (T x)) ≤ K * N ^ 2) :
    vectorRms volume V S + vectorRms volume V T ≤ 2 * Real.sqrt ((volume.real V)⁻¹ * K) * N := by
  rw [integral_add (integrable_euclideanSq_of_memLp hS) (integrable_euclideanSq_of_memLp hT)] at h
  have hs : 0 ≤ ∫ x in V, euclideanSq (S x) := integral_nonneg fun _ => euclideanSq_nonneg _
  have ht : 0 ≤ ∫ x in V, euclideanSq (T x) := integral_nonneg fun _ => euclideanSq_nonneg _
  have hb : ∀ F : Vec d → Vec d, (∫ x in V, euclideanSq (F x)) ≤ K * N ^ 2 →
      vectorRms volume V F ≤ Real.sqrt ((volume.real V)⁻¹ * K) * N := by
    intro F hf
    rw [vectorRms, setAverage_eq, smul_eq_mul]
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hf
      (inv_nonneg.mpr measureReal_nonneg))).trans_eq ?_
    rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq hN]
  rw [mul_assoc, two_mul]
  exact add_le_add (hb S (by linarith)) (hb T (by linarith))

/-- The local energy bound implies the normalized estimate on every interior set. -/
theorem estimate [NeZero d] (Λ : ℝ) (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (hne : U.Nonempty) (hs : closure V ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : GeneralCoefficientField d Λ) (S₁ S₂ : Vec d → Vec d),
      a.IsResponseField U S₁ S₂ →
        ENNReal.ofReal (vectorRms volume V S₁ + vectorRms volume V S₂) ≤
          ENNReal.ofReal C *
            (vectorHatNegativeSobolevNorm U S₁ + vectorHatNegativeSobolevNorm U S₂) := by
  obtain ⟨K, hk, hK⟩ := compact_energy Λ ho hb hs
  let C := 2 * Real.sqrt ((volume.real V)⁻¹ * K)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C, hC, fun a S₁ S₂ hS => ?_⟩
  have hu : volume U ≠ 0 := ho.measure_ne_zero volume hne
  have ht : volume U ≠ ⊤ := hb.measure_lt_top.ne
  let M := vectorHatNegativeSobolevNorm U S₁ + vectorHatNegativeSobolevNorm U S₂
  have hm : M ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨vector_hat_finite hu ht hS.1.1, vector_hat_finite hu ht hS.2.1.1⟩
  have he := ENNReal.ofReal_toReal hm
  have h := hK a S₁ S₂ hS M.toReal ENNReal.toReal_nonneg
    (by rw [he]; exact le_self_add)
    (by rw [he]; exact le_add_self)
  have hμ : volume.restrict V ≤ volume.restrict U :=
    Measure.restrict_mono (subset_closure.trans hs) le_rfl
  have hr := rms_bound (hS.1.1.mono_measure hμ) (hS.2.1.1.mono_measure hμ) hk
    ENNReal.toReal_nonneg h
  refine (ENNReal.ofReal_le_ofReal hr).trans_eq ?_
  rw [ENNReal.ofReal_mul hC, he]

end CaccioppoliResponse

/-- **Lemma 10.8** (AKM, pp. 401–403). The intermediate domains are realized
by concentric cubes with nested cutoffs in a finite interior cover. The omitted
estimate (10.33) is filled by the Nečas inequality on each outer cube, using
the local mean of its potential. The periodic decomposition, harmonic estimate
and energy test are applied before summing over the cover. -/
theorem lemma_10_8 {d : ℕ} {U V : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) (hVU : closure V ⊆ U) (Λ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : GeneralCoefficientField d Λ) (S₁ S₂ : Vec d → Vec d),
      a.IsResponseField U S₁ S₂ →
        ENNReal.ofReal (vectorRms volume V S₁ + vectorRms volume V S₂) ≤
          ENNReal.ofReal C *
            (vectorHatNegativeSobolevNorm U S₁ + vectorHatNegativeSobolevNorm U S₂) := by
  by_cases hd : d = 0
  · subst d
    refine ⟨0, le_rfl, fun a S₁ S₂ _ => ?_⟩
    simp [vectorRms, euclideanSq, dot]
  have : NeZero d := ⟨hd⟩
  exact CaccioppoliResponse.estimate Λ hU.1 hUb hU.2.1.nonempty hVU

end QSH
