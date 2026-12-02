import QuantitativeStochasticHomogenization.AppA.OsNotation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.SubGaussian

/-!
# Maximum of a finite Gaussian family

A finite family of standard Gaussian variables satisfies the maximum estimate in
(5.35), without an independence assumption.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace QSH

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
variable {P : Measure Ω} [IsProbabilityMeasure P]

private theorem subgaussian_maximum (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hsub : ∀ i, HasSubgaussianMGF (X i) 1 P) :
    OsBound P
      (fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => |X i ω|) -
        Real.sqrt (2 * Real.log (2 * Fintype.card ι)))
      2 ((8 : ℝ) ^ (2 : ℝ)⁻¹ * 2) := by
  classical
  let b : ℝ := Real.sqrt (2 * Real.log (2 * Fintype.card ι))
  have hc : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
  have hcpos : (0 : ℝ) < 2 * Fintype.card ι := by positivity
  have hlog : 0 ≤ Real.log (2 * Fintype.card ι) := Real.log_nonneg (by nlinarith)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hb2 : b ^ 2 / 2 = Real.log (2 * Fintype.card ι) := by
    dsimp [b]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hm : Measurable (fun ω => Finset.univ.sup' Finset.univ_nonempty
      (fun i => |X i ω|)) := by
    have heq : (fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => |X i ω|)) =
        Finset.univ.sup' Finset.univ_nonempty (fun i ω => |X i ω|) := by
      funext ω
      exact (Finset.sup'_apply Finset.univ_nonempty (fun i ω => |X i ω|) ω).symm
    rw [heq]
    exact Finset.measurable_sup' Finset.univ_nonempty (fun i _ => (hX i).abs)
  change OsBound P (fun ω => Finset.univ.sup' Finset.univ_nonempty
    (fun i => |X i ω|) - b) 2 _
  refine osBound_of_tail (hm.sub measurable_const) (by norm_num) le_rfl (by norm_num) ?_
  intro t ht
  let u : ℝ := b + 2 * t
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have htail (i : ι) : P {ω | u ≤ |X i ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-u ^ 2 / 2)) := by
    have hp : P {ω | u ≤ X i ω} ≤ ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) := by
      have h := (hsub i).measure_ge_le hu
      simp only [NNReal.coe_one, mul_one] at h
      calc P {ω | u ≤ X i ω} = ENNReal.ofReal (P.real {ω | u ≤ X i ω}) := by
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
        _ ≤ _ := ENNReal.ofReal_le_ofReal h
    have hn : P {ω | u ≤ -X i ω} ≤ ENNReal.ofReal (Real.exp (-u ^ 2 / 2)) := by
      have h := (hsub i).neg.measure_ge_le hu
      simp only [NNReal.coe_one, mul_one, Pi.neg_apply] at h
      calc P {ω | u ≤ -X i ω} = ENNReal.ofReal (P.real {ω | u ≤ -X i ω}) := by
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
        _ ≤ _ := ENNReal.ofReal_le_ofReal h
    calc P {ω | u ≤ |X i ω|} ≤ P ({ω | u ≤ X i ω} ∪ {ω | u ≤ -X i ω}) := by
          apply measure_mono
          intro ω hω
          simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
          rcases le_total 0 (X i ω) with h | h
          · left; simpa [abs_of_nonneg h] using hω
          · right; simpa [abs_of_nonpos h] using hω
      _ ≤ _ := measure_union_le _ _
      _ ≤ _ := add_le_add hp hn
      _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]; congr 1; ring
  have hnum : (2 * Fintype.card ι) * Real.exp (-u ^ 2 / 2) ≤ Real.exp (-t ^ 2) := by
    have hexp : (2 * Fintype.card ι) = Real.exp (Real.log (2 * Fintype.card ι)) :=
      (Real.exp_log hcpos).symm
    rw [hexp, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hbt : 0 ≤ b * t := mul_nonneg hb (by linarith)
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    dsimp [u]
    nlinarith [hb2]
  calc P {ω | t * 2 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i => |X i ω|) - b}
      ≤ P (⋃ i, {ω | u ≤ |X i ω|}) := by
        apply measure_mono
        intro ω hω
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |X i ω|)
        refine Set.mem_iUnion.mpr ⟨i, ?_⟩
        simp only [Set.mem_ofPred_eq] at hω ⊢
        dsimp [u]
        rw [← hi]
        linarith
    _ ≤ ∑ i : ι, P {ω | u ≤ |X i ω|} := measure_iUnion_fintype_le P _
    _ ≤ ∑ _i : ι, ENNReal.ofReal (2 * Real.exp (-u ^ 2 / 2)) :=
      Finset.sum_le_sum (fun i _ => htail i)
    _ = ENNReal.ofReal ((2 * Fintype.card ι) * Real.exp (-u ^ 2 / 2)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (Real.exp (-t ^ 2)) := ENNReal.ofReal_le_ofReal hnum
    _ = ENNReal.ofReal (Real.exp (-(t ^ (2 : ℝ)))) := by rw [Real.rpow_two]

/-- A finite nonempty family of standard Gaussians has a sub-Gaussian shifted maximum. -/
theorem osBound_gaussian_maximum (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal 0 1) P) :
    OsBound P
      (fun ω => Finset.univ.sup' Finset.univ_nonempty (fun i => |X i ω|) -
        Real.sqrt (2 * Real.log (2 * Fintype.card ι)))
      2 ((8 : ℝ) ^ (2 : ℝ)⁻¹ * 2) := by
  apply subgaussian_maximum X hX
  intro i
  constructor
  · intro t
    simpa only [Function.comp_def] using
      (hlaw i).integrable_comp (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t)
  · intro t
    rw [mgf_gaussianReal (hlaw i)]
    simp only [zero_mul, NNReal.coe_one, one_mul, zero_add, le_refl]

end QSH
