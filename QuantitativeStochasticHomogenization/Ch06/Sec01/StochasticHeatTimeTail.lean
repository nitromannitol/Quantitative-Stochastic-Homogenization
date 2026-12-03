import QuantitativeStochasticHomogenization.AppA.OsNotation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Stochastic bounds for time tails

Integrating a measurable family with a uniform stretched-exponential bound
and a power-law time decay preserves the exponent.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

/-- Integrate the estimate with decay (t^{-1-p}) on a positive time tail. -/
theorem osBound_abs_integral_Ioi_of_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ℝ → Ω → ℝ}
    (hF : Measurable (Function.uncurry F)) {q p C a : ℝ}
    (hq : 1 ≤ q) (hp : 0 < p) (hC : 0 < C) (ha : 0 < a)
    (hbound : ∀ t, a ≤ t → OsBound P (fun ω => |F t ω|) q (C * t ^ (-(1 + p)))) :
    (∀ᵐ ω ∂P, IntegrableOn (fun t => F t ω) (Ioi a)) ∧
      OsBound P (fun ω => |∫ t in Ioi a, F t ω|) q (C / p * a ^ (-p)) := by
  let θ : ℝ → ℝ := fun t => C * max a t ^ (-(1 + p))
  let X : ℝ → Ω → ℝ := fun t ω => |F (max a t) ω|
  have hmax : ∀ t ∈ Ioi a, max a t = t := fun t ht => max_eq_right (le_of_lt ht)
  have hθm : Measurable θ := ((measurable_const.max measurable_id).pow_const _).const_mul C
  have hpow : -(1 + p) < -1 := by linarith
  have hθi : IntegrableOn θ (Ioi a) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt hpow ha).const_mul C)
      (fun t ht => by simp only [θ, hmax t ht]) measurableSet_Ioi
  have hscale : (∫ t in Ioi a, θ t) = C / p * a ^ (-p) := by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (show EqOn θ (fun t => C * t ^ (-(1 + p))) (Ioi a) by
        intro t ht
        simp only [θ, hmax t ht]), integral_const_mul, integral_Ioi_rpow_of_lt hpow ha,
      show -(1 + p) + 1 = -p by ring, div_neg, neg_div, neg_neg]
    ring
  have hscale0 : 0 < C / p * a ^ (-p) := by positivity
  obtain ⟨hi, hsum⟩ := osBound_integral (P := P) (μ := volume.restrict (Ioi a))
    (X := X) (θ := θ) hq
    (hF.comp ((measurable_const.max measurable_fst).prodMk measurable_snd)).abs
    (fun _ _ => abs_nonneg _) hθm hθi (by rwa [hscale])
    (fun t => hbound _ (le_max_left _ _))
  rw [hscale] at hsum
  have hI : ∀ᵐ ω ∂P, IntegrableOn (fun t => F t ω) (Ioi a) := by
    filter_upwards [hi] with ω hω
    have habs : IntegrableOn (fun t => |F t ω|) (Ioi a) :=
      IntegrableOn.congr_fun hω (fun t ht => by simp only [X, hmax t ht]) measurableSet_Ioi
    have hfω : Measurable (fun t => F t ω) := hF.comp (measurable_id.prodMk measurable_const)
    have hfm : AEStronglyMeasurable (fun t => F t ω) (volume.restrict (Ioi a)) :=
      hfω.aestronglyMeasurable
    have hn : Integrable (fun t => ‖F t ω‖) (volume.restrict (Ioi a)) := by
      simp only [Real.norm_eq_abs]
      exact habs
    exact (integrable_norm_iff hfm).mp hn
  refine ⟨hI, hsum.of_le ?_ ?_⟩
  · have hFm : Measurable (fun y : Ω × ℝ => F y.2 y.1) := hF.comp measurable_swap
    exact (hFm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi a))).measurable.abs
  · intro ω
    calc
      _ ≤ ∫ t in Ioi a, |F t ω| := abs_integral_le_integral_abs
      _ = _ := setIntegral_congr_fun measurableSet_Ioi
        (fun t ht => by simp only [X, hmax t ht])

end QSH
