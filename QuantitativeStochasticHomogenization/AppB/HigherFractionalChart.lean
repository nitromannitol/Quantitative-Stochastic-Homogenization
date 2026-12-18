import QuantitativeStochasticHomogenization.AppB.HigherFractionalSpecial
import QuantitativeStochasticHomogenization.AppB.HigherFractionalFamilyTransfer

/-!
# Higher fractional extension on a Lipschitz chart

The same partition and compactly supported chart pieces as in the integer
extension theorem give the higher fractional extension. Lower derivatives
are estimated using an integer extension, and the localized order-m family
is then extended by the common-order special-domain map.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace QSH.SteinLipschitz
open Wkp

variable {d : ℕ}

/-- A bounded integer extension controls all the lower derivative seminorms
by the full fractional norm. The highest derivative terms are already
included in that norm. -/
theorem exists_allDerivative_fractional_control (hd : 0 < d) (m : ℕ)
    {α p : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 1 < p)
    {U : Set (Vec d)} (hU : IsOpen U) (C : ℝ≥0)
    (hE : ∀ u g, IsWkp U (ENNReal.ofReal p) m u g →
      ∃ v G, IsWkp univ (ENNReal.ofReal p) m v G ∧ u =ᵐ[volume.restrict U] v ∧
        wkpNorm univ (ENNReal.ofReal p) m G ≤ C*wkpNorm U (ENNReal.ofReal p) m g) :
    ∃ M : ℝ≥0, 1 ≤ M ∧ ∀ u g, IsWkαp U (ENNReal.ofReal p) m α u g →
      ∀ l : List (Fin d), l.length ≤ m →
        fractionalSeminormOn α (ENNReal.ofReal p) U (g l) ≤
          M*fractionalSobolevNormOn m α (ENNReal.ofReal p) U g := by
  obtain ⟨D,hD⟩ := exists_lowerDerivative_fractional_bound hd hα hα1 hp m
  let M : ℝ≥0 := max 1 (D*C)
  refine ⟨M,le_max_left _ _,fun u g hu l hl => ?_⟩
  let N := fractionalSobolevNormOn m α (ENNReal.ofReal p) U g
  rcases lt_or_eq_of_le hl with hlt | heq
  · obtain ⟨v,G,hG,he,hGb⟩ := hE u g hu.1
    calc _ ≤ (D : ℝ≥0∞)*wkpNorm univ (ENNReal.ofReal p) m G :=
        hD U u v g G hU hu.1 hG he l hlt
      _ ≤ (D : ℝ≥0∞)*((C : ℝ≥0∞)*wkpNorm U (ENNReal.ofReal p) m g) :=
        mul_le_mul_right hGb _
      _ ≤ _ := by
        rw [← mul_assoc,← ENNReal.coe_mul]
        exact mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_right _ _)) le_self_add
  · subst m
    have h : fractionalSeminormOn α (ENNReal.ofReal p) U (g l) ≤
        ∑ w : Fin l.length → Fin d, fractionalSeminormOn α (ENNReal.ofReal p) U (g (List.ofFn w)) := by
      simpa only [List.ofFn_get] using (Finset.single_le_sum
        (f := fun w : Fin l.length → Fin d => fractionalSeminormOn α (ENNReal.ofReal p)
          U (g (List.ofFn w))) (fun _ _ => bot_le) (Finset.mem_univ l.get))
    exact (h.trans le_add_self).trans (le_mul_of_one_le_left'
      (ENNReal.coe_le_coe.2 (le_max_left _ _)))

/-- A part of the extension, with one fixed linear map for both its integer
membership and its fractional estimate. -/
def FractionalPiece (U : Set (Vec d)) (m : ℕ) (α p : ℝ) (χ : Vec d → ℝ)
    (E : (Vec d → ℝ) →ₗ[ℝ] (Vec d → ℝ)) (C : ℝ≥0) : Prop :=
  (∀ u g, IsWkp U (ENNReal.ofReal p) m u g →
    ∃ G, IsWkp univ (ENNReal.ofReal p) m (E u) G ∧ EqOn (E u) (fun x => u x*χ x) U) ∧
  ∀ u g, IsWkαp U (ENNReal.ofReal p) m α u g → (∀ l, Measurable (g l)) →
    ∃ G, IsWkαp univ (ENNReal.ofReal p) m α (E u) G ∧
      EqOn (E u) (fun x => u x*χ x) U ∧
      fractionalSobolevNormOn m α (ENNReal.ofReal p) univ G ≤
        C*fractionalSobolevNormOn m α (ENNReal.ofReal p) U g

/-- Interior-supported local piece. -/
theorem exists_fractional_interiorPiece (hd : 0 < d) (m : ℕ) {α p : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hp : 1 < p) {U : Set (Vec d)} (hU : IsOpen U)
    (M : ℝ≥0) (hM : 1 ≤ M)
    (hcontrol : ∀ u g, IsWkαp U (ENNReal.ofReal p) m α u g →
      ∀ l : List (Fin d), l.length ≤ m →
        fractionalSeminormOn α (ENNReal.ofReal p) U (g l) ≤
          M*fractionalSobolevNormOn m α (ENNReal.ofReal p) U g)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    ∃ E C, FractionalPiece U m α p χ E C := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.2 hp.le
  have hEq : U ∩ U = (univ : Set (Vec d)) ∩ U := by simp
  obtain ⟨C,hC⟩ := exists_fractionalFamilyTransfer_bound hd m hα hα1 hp
    hU isOpen_univ hU hEq hχ hχc hχU
  refine ⟨localizeLinear U χ,C*M,⟨?_,?_⟩⟩
  · intro u g hu
    have ht := transfer hU.measurableSet MeasurableSet.univ hU hχc.isCompact hχU hEq hq
      (mul_family hu hχ hχc) (fun l _ x hx => leibniz_zero_off_support (g := g) hχ hχc l hx)
    exact ⟨_,ht.1,fun x hx => by
      change U.indicator (fun x => u x*χ x) x = u x*χ x
      exact indicator_of_mem hx _⟩
  · intro u g hu hg
    let N := fractionalSobolevNormOn m α q U g
    have hN : N ≠ ⊤ := fractionalSobolevNormOn_ne_top_of_isWkαp hu
    have hb := hC u g hu.1 ((M : ℝ≥0∞)*N) (ENNReal.mul_ne_top ENNReal.coe_ne_top hN)
      (le_self_add.trans (le_mul_of_one_le_left' (ENNReal.coe_le_coe.2 hM))) (hcontrol u g hu)
    exact ⟨_,hb.1,fun x hx => by
      change U.indicator (fun x => u x*χ x) x = u x*χ x
      exact indicator_of_mem hx _,by
      simpa only [ENNReal.coe_mul,mul_assoc] using hb.2⟩

/-- A graph-chart local piece. The cutoffs and the common-order extension
map are independent of the datum. -/
theorem exists_fractional_chartPiece (H : Depth d) (hd : 0 < d) (m : ℕ) {α p : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hp : 1 < p)
    {U V : Set (Vec d)} (hU : IsOpen U) (hV : IsOpen V)
    (hEq : U ∩ V = H.interior ∩ V)
    (M : ℝ≥0) (hM : 1 ≤ M)
    (hcontrol : ∀ u g, IsWkαp U (ENNReal.ofReal p) m α u g →
      ∀ l : List (Fin d), l.length ≤ m →
        fractionalSeminormOn α (ENNReal.ofReal p) U (g l) ≤
          M*fractionalSobolevNormOn m α (ENNReal.ofReal p) U g)
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hχc : HasCompactSupport χ) (hχV : tsupport χ ⊆ V) :
    ∃ E C, FractionalPiece U m α p χ E C := by
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.2 hp.le
  obtain ⟨η,hη,hηc,hηV,_,hη1⟩ := exists_cutoff_of_isCompact hV hχc.isCompact hχV
  obtain ⟨E,C₁,hEI,hEF⟩ := exists_specialExtension_fractional_supported H hd m hα hα1 hp
    (tsupport χ) hχc.isCompact
  obtain ⟨C₀,hlocal⟩ := exists_fractionalFamilyTransfer_bound hd m hα hα1 hp
    hU H.interior_open hV hEq hχ hχc hχV
  have hId : ∀ u g, IsWkp (univ : Set (Vec d)) q m u g →
      ∃ v G, IsWkp univ q m v G ∧ u =ᵐ[volume.restrict univ] v ∧
        wkpNorm univ q m G ≤ (1 : ℝ≥0∞)*wkpNorm univ q m g :=
    fun u g hu => ⟨u,g,hu,EventuallyEq.refl _ _,by rw [one_mul]⟩
  obtain ⟨M',hM',hcontrol'⟩ := exists_allDerivative_fractional_control hd m hα hα1 hp
    (U := (univ : Set (Vec d))) isOpen_univ 1 (by simpa using hId)
  obtain ⟨C₂,hout⟩ := exists_fractionalFamilyTransfer_bound hd m hα hα1 hp
    (U := (univ : Set (Vec d))) (W := univ) (V := univ)
    isOpen_univ isOpen_univ isOpen_univ rfl hη hηc (subset_univ _)
  let L := (localizeLinear univ η).comp (E.comp (localizeLinear U χ))
  have hR (u : Vec d → ℝ) (he : EqOn (E (U.indicator (fun x => u x*χ x)))
      (U.indicator (fun x => u x*χ x)) H.interior) :
      EqOn (L u) (fun x => u x*χ x) U := by
    intro x hx
    change (univ : Set (Vec d)).indicator
      (fun x => E (U.indicator (fun x => u x*χ x)) x*η x) x = _
    rw [indicator_of_mem (mem_univ _)]
    by_cases hxV : x ∈ V
    · have hxH := (show x ∈ H.interior ∩ V by rw [← hEq]; exact ⟨hx,hxV⟩).1
      rw [he hxH,indicator_of_mem hx]
      by_cases hxK : x ∈ tsupport χ
      · rw [(hη1 x hxK).self_of_nhds,mul_one]
      · simp [image_eq_zero_of_notMem_tsupport hxK]
    · have h₀ : χ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxV (hχV h)
      have h₁ : η x = 0 := image_eq_zero_of_notMem_tsupport fun h => hxV (hηV h)
      change E (U.indicator (fun x => u x*χ x)) x*η x = u x*χ x
      rw [h₀,h₁,mul_zero,mul_zero]
  have hf0 (u : Vec d → ℝ) : ∀ x ∉ tsupport χ, U.indicator (fun x => u x*χ x) x = 0 :=
    fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  refine ⟨L,C₂*M'*C₁*C₀*M,⟨?_,?_⟩⟩
  · intro u g hu
    have hf := (transfer hU.measurableSet H.interior_open.measurableSet hV hχc.isCompact hχV hEq hq
      (mul_family hu hχ hχc) (fun l _ x hx => leibniz_zero_off_support (g := g) hχ hχc l hx)).1
    obtain ⟨G,hG,he⟩ := hEI _ _ hf (hf0 u)
    refine ⟨leibnizFamily G η,?_,hR u he⟩
    simpa [L,localizeLinear,indicator_univ] using mul_family hG hη hηc
  · intro u g hu hg
    let N := fractionalSobolevNormOn m α q U g
    have hN : N ≠ ⊤ := fractionalSobolevNormOn_ne_top_of_isWkαp hu
    have hf := hlocal u g hu.1 ((M : ℝ≥0∞)*N) (ENNReal.mul_ne_top ENNReal.coe_ne_top hN)
      (le_self_add.trans (le_mul_of_one_le_left' (ENNReal.coe_le_coe.2 hM))) (hcontrol u g hu)
    have hfm (l : List (Fin d)) : Measurable (U.indicator (leibnizFamily g χ l)) :=
      (measurable_leibnizFamily hχ hg l).indicator hU.measurableSet
    obtain ⟨G,hG,he,hGb⟩ := hEF _ _ hf.1 hfm (hf0 u)
    let R := fractionalSobolevNormOn m α q univ G
    have hRfin : R ≠ ⊤ := fractionalSobolevNormOn_ne_top_of_isWkαp hG
    have hηF := hout _ _ hG.1 ((M' : ℝ≥0∞)*R) (ENNReal.mul_ne_top ENNReal.coe_ne_top hRfin)
      (le_self_add.trans (le_mul_of_one_le_left' (ENNReal.coe_le_coe.2 hM'))) (hcontrol' _ _ hG)
    refine ⟨fun l => (univ : Set (Vec d)).indicator (leibnizFamily G η l),?_,hR u he,?_⟩
    · exact hηF.1
    · calc _ ≤ (C₂ : ℝ≥0∞)*((M' : ℝ≥0∞)*R) := hηF.2
        _ ≤ (C₂ : ℝ≥0∞)*((M' : ℝ≥0∞)*((C₁ : ℝ≥0∞)*
            fractionalSobolevNormOn m α q H.interior (fun l => U.indicator (leibnizFamily g χ l)))) :=
          mul_le_mul_right (mul_le_mul_right hGb _) _
        _ ≤ (C₂ : ℝ≥0∞)*((M' : ℝ≥0∞)*((C₁ : ℝ≥0∞)*((C₀ : ℝ≥0∞)*((M : ℝ≥0∞)*N)))) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hf.2 _) _) _
        _ = _ := by push_cast; ring

end QSH.SteinLipschitz
