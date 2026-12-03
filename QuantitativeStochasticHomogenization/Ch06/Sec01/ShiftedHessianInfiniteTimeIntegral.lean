import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianTestPairing
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Infinite-time integrability of shifted heat Hessians

A positive time shift and a scale pairing bound give an integrable heat Hessian on the
positive time axis.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace QSH

variable {d : ℕ} {f : Vec d → ℝ} {R₀ A κ s : ℝ}

private theorem aestronglyMeasurable_shifted_heatHessianConv {S : Set ℝ}
    (hS : MeasurableSet S) (hs : ∀ t ∈ S, 0 < t + s)
    (hfm : Measurable f) (i j : Fin d) (x : Vec d) :
    AEStronglyMeasurable (fun t => heatHessianConv (t + s) i j f x)
      (volume.restrict S) := by
  have h : StronglyMeasurable (fun t : ℝ =>
      ∫ y, heatHessianKernel (t + s) i j (x - y) * f y) :=
    (stronglyMeasurable_heatHessianKernelConv i j hfm).comp_measurable
      (((measurable_id : Measurable (fun t : ℝ => t)).add measurable_const).prodMk
        measurable_const)
  refine h.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hS] with t ht
  exact (heatHessianConv_eq_kernel (hs t ht) i j f x).symm

/-- A positively shifted heat Hessian is integrable on the positive time axis. -/
theorem HasScalePairingBound.integrableOn_shifted_heatHessianConv
    (hpair : HasScalePairingBound f R₀ A κ) (hR₀ : 0 < R₀) (hA : 0 ≤ A)
    (hκ : 0 < κ) (hfm : Measurable f) (hmom : HasGaussianMoments f)
    (hs : 0 < s) (i j : Fin d) (x : Vec d) :
    IntegrableOn (fun t => heatHessianConv (t + s) i j f x) (Ioi 0) volume := by
  let T : ℝ := max (R₀ ^ 2) (euclideanNorm x ^ 2) + 1
  have hT : 0 < T := by dsimp [T]; positivity
  have hRT : R₀ ^ 2 ≤ T := by dsimp [T]; linarith [le_max_left (R₀ ^ 2) (euclideanNorm x ^ 2)]
  have hxT : euclideanNorm x ^ 2 ≤ T := by dsimp [T]; linarith [le_max_right (R₀ ^ 2) (euclideanNorm x ^ 2)]
  obtain ⟨C, hC, hbound⟩ := exists_heatHessianConv_le d
  have htail : IntegrableOn (fun t => heatHessianConv (t + s) i j f x) (Ioi T) volume := by
    have hmajor : IntegrableOn (fun t : ℝ => C * A * R₀ ^ κ * (t + s) ^ (-(1 + κ / 2)))
        (Ioi T) volume :=
      (integrableOn_add_rpow_Ioi_of_lt (by linarith : -(1 + κ / 2) < -1)
        (by linarith : -s < T)).const_mul _
    refine hmajor.mono' (aestronglyMeasurable_shifted_heatHessianConv measurableSet_Ioi
      (fun t ht => by have ht' : T < t := ht; linarith) hfm i j x) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs]
    have ht' : T < t := ht
    exact hbound hpair hR₀ hA hκ.le hfm hmom i j (t + s) x (by linarith) (by linarith)
  have hwindow : IntegrableOn (fun t => heatHessianConv (t + s) i j f x) (Icc 0 T) volume := by
    have := isFiniteMeasure_restrict_Icc 0 T
    obtain ⟨B, hB⟩ := hmom (2 * (T + s)) (by positivity) (euclideanNorm x)
    refine (integrable_const (windowHessianConst d s (T + s) * B)).mono'
      (aestronglyMeasurable_shifted_heatHessianConv measurableSet_Icc
        (fun t ht => by have := ht.1; linarith) hfm i j x) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs]
    rcases ht with ⟨ht₁, ht₂⟩
    exact abs_heatHessianConv_le_of_bound hs (by constructor <;> linarith) i j hB le_rfl
  exact (integrableOn_union.mpr ⟨hwindow, htail⟩).mono_set (by
    intro t ht
    by_cases h : t ≤ T
    · exact Or.inl ⟨le_of_lt ht, h⟩
    · exact Or.inr (lt_of_not_ge h))

/-- The natural diagonal time windows exhaust the integral of a shifted heat Hessian. -/
theorem HasScalePairingBound.tendsto_integral_shifted_heatHessianConv
    (hpair : HasScalePairingBound f R₀ A κ) (hR₀ : 0 < R₀) (hA : 0 ≤ A)
    (hκ : 0 < κ) (hfm : Measurable f) (hmom : HasGaussianMoments f)
    (hs : 0 < s) (i j : Fin d) (x : Vec d) :
    Tendsto (fun m : ℕ => ∫ t in Icc (((m + 1 : ℕ) : ℝ)⁻¹) ((m + 1 : ℕ) : ℝ),
      heatHessianConv (t + s) i j f x) atTop
      (𝓝 (∫ t in Ioi 0, heatHessianConv (t + s) i j f x)) := by
  let W : ℕ → Set ℝ := fun m => Icc (((m + 1 : ℕ) : ℝ)⁻¹) ((m + 1 : ℕ) : ℝ)
  have hmono : Monotone W := by
    intro n m hnm t ht
    have hcast : ((n + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hnm 1
    exact ⟨(inv_le_inv₀ (by positivity) (by positivity)).2 hcast |>.trans ht.1,
      ht.2.trans hcast⟩
  have hU : (⋃ m, W m) = Ioi 0 := by
    ext t
    constructor
    · intro ht
      obtain ⟨m, hm⟩ := mem_iUnion.mp ht
      exact lt_of_lt_of_le (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)⁻¹) hm.1
    · intro ht
      have ht' : 0 < t := ht
      have hsmall : ∀ᶠ m : ℕ in atTop, (((m + 1 : ℕ) : ℝ)⁻¹) < t := by
        have hlim : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
          simpa only [Nat.cast_add, Nat.cast_one, one_div] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        exact hlim.eventually (Iio_mem_nhds ht')
      have hlarge : ∀ᶠ m : ℕ in atTop, t ≤ ((m + 1 : ℕ) : ℝ) := by
        have hlim : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ)) atTop atTop := by
          simpa only [Nat.cast_add, Nat.cast_one] using
            (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ)))
        exact hlim.eventually (eventually_ge_atTop t)
      obtain ⟨m, hm₁, hm₂⟩ := (hsmall.and hlarge).exists
      exact mem_iUnion.mpr ⟨m, ⟨hm₁.le, hm₂⟩⟩
  have hint := hpair.integrableOn_shifted_heatHessianConv hR₀ hA hκ hfm hmom hs i j x
  have hsub (m : ℕ) : W m ⊆ Ioi 0 := by
    rw [← hU]
    exact subset_iUnion W m
  have hlim := tendsto_integral_of_dominated_convergence
    ((Ioi 0).indicator (fun t => ‖heatHessianConv (t + s) i j f x‖))
    (F := fun m => (W m).indicator (fun t => heatHessianConv (t + s) i j f x))
    (f := (Ioi 0).indicator (fun t => heatHessianConv (t + s) i j f x))
    (fun m => ((hint.mono_set (hsub m)).integrable_indicator measurableSet_Icc).1)
    ((show IntegrableOn (fun t => ‖heatHessianConv (t + s) i j f x‖) (Ioi 0) volume from
      hint.norm).integrable_indicator measurableSet_Ioi)
    (fun m => Eventually.of_forall fun t => by
      rw [norm_indicator_eq_indicator_norm]
      exact indicator_le_indicator_of_subset (hsub m) (fun _ => norm_nonneg _) t)
    (by
      filter_upwards [] with t
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · obtain ⟨m, hm⟩ := mem_iUnion.mp (hU.symm ▸ ht)
        have heq : ∀ᶠ n in atTop, (W n).indicator
            (fun t => heatHessianConv (t + s) i j f x) t =
            (Ioi 0).indicator (fun t => heatHessianConv (t + s) i j f x) t := by
          filter_upwards [eventually_ge_atTop m] with n hn
          rw [indicator_of_mem (hmono hn hm), indicator_of_mem ht]
        exact tendsto_const_nhds.congr' (heq.mono fun _ h => h.symm)
      · have heq : ∀ n, (W n).indicator
            (fun t => heatHessianConv (t + s) i j f x) t = 0 := by
          intro n
          exact indicator_of_notMem (fun hn => ht (hsub n hn)) _
        simp only [heq, indicator_of_notMem ht]
        exact tendsto_const_nhds)
  simpa only [W, integral_indicator measurableSet_Icc, integral_indicator measurableSet_Ioi] using hlim

end QSH
