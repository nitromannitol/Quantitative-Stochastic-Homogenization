import QuantitativeStochasticHomogenization.AppB.HigherFractionalNorm
import QuantitativeStochasticHomogenization.AppB.LinearLpRepresentative

/-!
# Lower derivatives in the higher fractional norm

For lower-order derivative components the integer extension already supplies
one additional weak derivative. The ordinary W¹,p translation estimate and
the integrable near/far kernels bound their fractional norms. The pair
density of all the derivative components has exactly the sum of their
Gagliardo integrals as its weighted integral.
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace QSH
open SteinLipschitz

variable {d : ℕ}

/-- The whole-space W¹,p norm controls every strictly intermediate
fractional seminorm. This includes functions specified only almost everywhere. -/
theorem exists_fractionalSeminormOn_univ_le_w1pNorm (hd : 0 < d)
    {α p : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
      IsW1p univ (ENNReal.ofReal p) u g →
      fractionalSeminormOn α (ENNReal.ofReal p) univ u ≤
        C*w1pNorm univ (ENNReal.ofReal p) u g := by
  have hp0 : 0 < p := by linarith
  let q := ENNReal.ofReal p
  obtain ⟨D,hD,hDb⟩ := exists_fractionalSeminorm_le_of_average_increments (d := d)
    hd hα hα1 hp (L := 1) zero_lt_one
  let C' := (ENNReal.ofReal D * (2 : ℝ≥0∞)^p)^p⁻¹
  have hC' : C' ≠ ⊤ := by
    dsimp [C']
    finiteness
  refine ⟨C'.toNNReal,fun u g hu => ?_⟩
  have huM : MemLp u q volume := by simpa using hu.1
  let f := huM.aemeasurable.mk u
  have hf := huM.aemeasurable.measurable_mk
  have he : u =ᵐ[volume] f := huM.aemeasurable.ae_eq_mk
  let B := (2*w1pNorm univ q u g)^p
  have hinc (z : Vec d) : incrementEnergy p f z =
      (eLpNorm (fun x => u (x+z)-u x) q volume)^p := by
    have hz := (measurePreserving_add_right (volume : Measure (Vec d)) z).quasiMeasurePreserving.ae_eq_comp he
    have hdiff : (fun x => u (x+z)-u x) =ᵐ[volume] fun x => f (x+z)-f x := by
      filter_upwards [he,hz] with x hx hzx
      change u (x+z) = f (x+z) at hzx
      rw [hx,hzx]
    rw [eLpNorm_congr_ae hdiff]
    exact lintegral_enorm_rpow_eq_eLpNorm_rpow
      ((hf.comp (measurable_id.add measurable_const)).sub hf).aestronglyMeasurable hp0
  have hsum : ∑ i : Fin d, eLpNorm (fun x => g x i) q volume ≤
      2*w1pNorm univ q u g := by
    simp only [w1pNorm,Measure.restrict_univ,two_mul]
    exact le_trans le_add_self le_self_add
  have hsmall (z : Vec d) (_ : 0 < euclideanNorm z) (_ : euclideanNorm z < 1) :
      incrementEnergy p f z ≤ ENNReal.ofReal (euclideanNorm z^p)*B := by
    have h := (weakTranslationLp hp hu z).trans (mul_le_mul'
      (ENNReal.ofReal_le_ofReal (norm_le_euclideanNorm_lift z)) hsum)
    rw [hinc]
    refine (ENNReal.rpow_le_rpow h hp0.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (zero_le_euclideanNorm _) hp0.le]
  have hlarge (z : Vec d) (_ : 1 ≤ euclideanNorm z) : incrementEnergy p f z ≤ B := by
    have h : eLpNorm u q volume ≤ w1pNorm univ q u g := by
      simp only [w1pNorm,Measure.restrict_univ]
      exact le_self_add
    rw [hinc]
    exact ENNReal.rpow_le_rpow
      ((eLpNorm_translate_sub_le_two (ENNReal.one_le_ofReal.2 hp.le) huM.aestronglyMeasurable z).trans
        (mul_le_mul_right h _)) hp0.le
  have hb := hDb f (fun _ => 0) B hf measurable_const (fun _ => rfl)
    (fun z hz hz1 => by simpa using hsmall z hz hz1) hlarge
  have hb' : fractionalSeminormOn α q univ f ^p ≤ ENNReal.ofReal D*B := by
    simpa using hb
  have heq := fractionalSeminormOn_congr_ae (α := α) (p := ENNReal.ofReal p) (U := (univ : Set (Vec d))) ENNReal.ofReal_ne_top he
  rw [heq,ENNReal.coe_toNNReal hC']
  apply (ENNReal.rpow_le_rpow_iff hp0).1
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
    inv_mul_cancel₀ hp0.ne',ENNReal.rpow_one]
  refine hb'.trans_eq ?_
  dsimp [B,C']
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,mul_assoc]

/-- The full derivative pair density splits exactly into its Gagliardo
integrals. No diagonal convention remains to be reconciled. -/
theorem lintegral_derivativePairDensity_kernel_eq {U : Set (Vec d)} (hU : MeasurableSet U)
    (α p : ℝ) (m : ℕ) (g : List (Fin d) → Vec d → ℝ) (hg : ∀ l, Measurable (g l)) :
    (∫⁻ z : Vec d × Vec d, ENNReal.ofReal (euclideanNorm (z.1-z.2)^(-((d : ℝ)+α*p))) *
        derivativePairDensity U p m g z ∂(volume.prod volume)) =
      ∑ j ∈ Finset.range (m+1), ∑ w : Fin j → Fin d, gagliardoIntegral α p U (g (List.ofFn w)) := by
  let K := fun z : Vec d × Vec d => ENNReal.ofReal (euclideanNorm (z.1-z.2)^(-((d : ℝ)+α*p)))
  let F := fun (l : List (Fin d)) (z : Vec d × Vec d) => ENNReal.ofReal (|g l z.1-g l z.2|^p)
  have hK : Measurable K := ENNReal.measurable_ofReal.comp
    ((euclideanNorm_continuous.measurable.comp (measurable_fst.sub measurable_snd)).pow_const _)
  have hF (l : List (Fin d)) : Measurable (F l) := ENNReal.measurable_ofReal.comp
    ((((hg l).comp measurable_fst).sub ((hg l).comp measurable_snd)).abs.pow_const p)
  change (∫⁻ z, K z * (U ×ˢ U).indicator
    (fun z => ∑ j ∈ Finset.range (m+1), ∑ w : Fin j → Fin d, F (List.ofFn w) z) z
      ∂(volume.prod volume)) = _
  rw [show (fun z => K z * (U ×ˢ U).indicator
      (fun z => ∑ j ∈ Finset.range (m+1), ∑ w : Fin j → Fin d, F (List.ofFn w) z) z) =
      (U ×ˢ U).indicator (fun z => ∑ j ∈ Finset.range (m+1),
        ∑ w : Fin j → Fin d, K z*F (List.ofFn w) z) by
      funext z
      by_cases hz : z ∈ U ×ˢ U <;> simp [hz,Finset.mul_sum],
    lintegral_indicator (hU.prod hU), ← Measure.prod_restrict]
  let H (j : ℕ) (w : Fin j → Fin d) (z : Vec d × Vec d) := K z*F (List.ofFn w) z
  have hH (j : ℕ) (w : Fin j → Fin d) : Measurable (H j w) := hK.mul (hF _)
  change (∫⁻ z, ∑ j ∈ Finset.range (m+1), ∑ w, H j w z
    ∂(volume.restrict U).prod (volume.restrict U)) = _
  rw [lintegral_finsetSum (f := fun j z => ∑ w, H j w z) _
    (fun j _ => Finset.measurable_sum _ fun w _ => hH j w)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [lintegral_finsetSum (f := H j) _ (fun w _ => hH j w)]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [lintegral_prod _ (hH j w).aemeasurable]
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  change ENNReal.ofReal (euclideanNorm (x-y)^(-((d : ℝ)+α*p))) *
    ENNReal.ofReal (|g (List.ofFn w) x-g (List.ofFn w) y|^p) = _
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_euclideanNorm _) _),Real.rpow_neg (zero_le_euclideanNorm _)]
  congr 1
  ring

/-- Given a restriction of a global integer-order family, every lower
derivative's fractional seminorm is controlled by a global integer norm. -/
theorem exists_lowerDerivative_fractional_bound (hd : 0 < d)
    {α p : ℝ} (hα : 0 < α) (hα1 : α < 1) (hp : 1 < p) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ (U : Set (Vec d)) (u v : Vec d → ℝ)
      (g G : List (Fin d) → Vec d → ℝ), IsOpen U →
      IsWkp U (ENNReal.ofReal p) m u g →
      IsWkp univ (ENNReal.ofReal p) m v G →
      u =ᵐ[volume.restrict U] v →
      ∀ l : List (Fin d), l.length < m →
        fractionalSeminormOn α (ENNReal.ofReal p) U (g l) ≤
          C*wkpNorm univ (ENNReal.ofReal p) m G := by
  obtain ⟨C,hC⟩ := exists_fractionalSeminormOn_univ_le_w1pNorm hd hα hα1 hp
  refine ⟨2*C,fun U u v g G hU hu hv he l hl => ?_⟩
  have hv' : IsWkp U (ENNReal.ofReal p) m v G := by
    refine ⟨hv.nil,fun n hn => (hv.memLp n hn).mono_measure ?_,fun n i hn => ?_⟩
    · exact Measure.restrict_mono (subset_univ U) le_rfl
    · exact hasWeakPartialDerivative_mono (subset_univ U) (hv.weak n i hn)
  have heq := hu.ae_eq_family hU hv' he l hl.le hl.le
  rw [fractionalSeminormOn_congr_restrict heq α (ENNReal.ofReal p)]
  refine (fractionalSeminormOn_mono (subset_univ U) _).trans ((hC _ _ (hv.isW1p hl)).trans ?_)
  have h₀ := eLpNorm_family_le_wkpNorm (U := (univ : Set (Vec d))) (p := ENNReal.ofReal p)
    (k := m) G hl.le
  have h₁ : (∑ i : Fin d, eLpNorm (G (i::l)) (ENNReal.ofReal p) (volume.restrict univ)) ≤
      wkpNorm univ (ENNReal.ofReal p) m G := by
    refine (sum_nextDerivative_le_wkpNorm G rfl).trans ?_
    unfold wkpNorm
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => bot_le)
  simp only [w1pNorm,two_mul]
  calc _ ≤ (C : ℝ≥0∞)*(wkpNorm univ (ENNReal.ofReal p) m G +
      wkpNorm univ (ENNReal.ofReal p) m G) := mul_le_mul_right (add_le_add h₀ h₁) _
    _ = _ := by push_cast; ring

end QSH
