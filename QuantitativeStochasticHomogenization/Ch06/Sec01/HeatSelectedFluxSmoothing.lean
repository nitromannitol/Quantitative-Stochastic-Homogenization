import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianLocalL2Limit
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianWindowGrowth
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianWindowSemigroup
import QuantitativeStochasticHomogenization.Ch06.Sec01.ShiftedHessianInfiniteTimeIntegral
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxPotentialIdentification

/-!
# Smoothing the heat-selected flux gradient

Polynomial growth lets Gaussian convolution pass through the local L²
truncation limit. The semigroup then shifts the time integral.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem lintegral_enorm_ball_le_of_poly_eLpNorm {f : Vec d → ℝ} (hf : Measurable f)
    (n : ℕ) {D R : ℝ} (hR : 1 ≤ R)
    (hbound : eLpNorm f 2 (volume.restrict (ball 0 R)) ≤
      volume (ball (0 : Vec d) R) ^ (1 / 2 : ℝ) * ENNReal.ofReal (D * R ^ n)) :
    ∫⁻ y in ball 0 R, ‖f y‖ₑ ≤
      ENNReal.ofReal ((volume.real (ball (0 : Vec d) 1) * D) * R ^ (n + d)) := by
  refine (lintegral_enorm_ball_le_of_eLpNorm_le hf hR hbound).trans_eq ?_
  rw [pow_add]
  congr 1
  ring

/-- The smoothed heat-selected flux gradient is the positively shifted Hessian integral. -/
theorem heatConv_fluxGradient_eq_shifted_integral {g : Vec d → Vec d}
    {G : Fin d → Fin d → Vec d → Vec d} (hG : IsHeatSelectedFluxGradient g G)
    (hg : HeatFormulaHypotheses g)
    {U R₀ A κ : ℝ} (hU : 0 ≤ U) (hR₀ : 1 ≤ R₀) (hA : 0 ≤ A) (hκ : 0 < κ)
    (henergy : ∀ k (R : ℝ), 1 ≤ R → eLpNorm (fun y => g y k) 2
      (volume.restrict (ball 0 R)) ≤ volume (ball (0 : Vec d) R) ^ (1 / 2 : ℝ) * ENNReal.ofReal U)
    (hp : ∀ k, HasScalePairingBound (fun y => g y k) R₀ A κ)
    {s : ℝ} (hs : 0 < s) (x : Vec d) (j k l : Fin d) :
    Integrable (fun y => euclideanHeatKernel s (x - y) * G j k y l) ∧
    heatConv s (fun y => G j k y l) x =
      (∫ t in Ioi 0, heatHessianConv (t + s) j l (fun y => g y k) x) -
      ∫ t in Ioi 0, heatHessianConv (t + s) k l (fun y => g y j) x := by
  let n := d + 2
  let v : ℕ → Vec d → ℝ := fun m y => iteratedHeatGradientTruncation g m m j k l y
  let u : Vec d → ℝ := fun y => heatSelectedGradient g j k y l
  have hu : Measurable u := hg.measurable_heatSelectedGradient j k l
  have hv (m : ℕ) : Measurable (v m) := hg.measurable_truncation m m j k l
  have hL (R : ℝ) : Tendsto (fun m => eLpNorm (v m - u) 2 (volume.restrict (ball 0 R)))
      atTop (𝓝 0) := hg.tendsto_eLpNorm_diagonal j k l R
  obtain ⟨Dk, hDk, hDkb⟩ := exists_eLpNorm_heatHessianWindow_poly_bound
    (hg.measurable k) (hg.moments k) (hg.memLp_ball k) hU hR₀ hA hκ (henergy k) (hp k)
  obtain ⟨Dj, hDj, hDjb⟩ := exists_eLpNorm_heatHessianWindow_poly_bound
    (hg.measurable j) (hg.moments j) (hg.memLp_ball j) hU hR₀ hA hκ (henergy j) (hp j)
  have hkb (m : ℕ) (R : ℝ) (hR : 1 ≤ R) : eLpNorm
      (heatHessianTruncation m m j l (fun y => g y k)) 2 (volume.restrict (ball 0 R)) ≤
        volume (ball (0 : Vec d) R) ^ (1 / 2 : ℝ) * ENNReal.ofReal (Dk * R ^ n) :=
    hDkb R hR (natCast_succ_inv_pos m) (natCast_succ_inv_le_one m) (one_le_natCast_succ m) j l
  have hjb (m : ℕ) (R : ℝ) (hR : 1 ≤ R) : eLpNorm
      (heatHessianTruncation m m k l (fun y => g y j)) 2 (volume.restrict (ball 0 R)) ≤
        volume (ball (0 : Vec d) R) ^ (1 / 2 : ℝ) * ENNReal.ofReal (Dj * R ^ n) :=
    hDjb R hR (natCast_succ_inv_pos m) (natCast_succ_inv_le_one m) (one_le_natCast_succ m) k l
  have hbd (m : ℕ) (R : ℝ) (hR : 1 ≤ R) : eLpNorm (v m) 2 (volume.restrict (ball 0 R)) ≤
      volume (ball (0 : Vec d) R) ^ (1 / 2 : ℝ) * ENNReal.ofReal ((Dk + Dj) * R ^ n) := by
    rw [show v m = heatHessianTruncation m m j l (fun y => g y k) -
        heatHessianTruncation m m k l (fun y => g y j) from funext (hg.truncation_eq m m j k l)]
    refine (eLpNorm_sub_le (by norm_num)).trans ((add_le_add (hkb m R hR) (hjb m R hR)).trans_eq ?_)
    rw [← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  have hub (R : ℝ) (hR : 1 ≤ R) : eLpNorm u 2 (volume.restrict (ball 0 R)) ≤
      volume (ball (0 : Vec d) R) ^ (1 / 2 : ℝ) * ENNReal.ofReal ((Dk + Dj) * R ^ n) :=
    eLpNorm_le_of_tendstoInMeasure (Eventually.of_forall fun m => hbd m R hR)
      (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (hL R))
      (fun m => (hv m).aestronglyMeasurable)
  have hleft := tendsto_heatConv_of_local_L2_of_ball_mass hu hv hs
    (show 0 ≤ volume.real (ball (0 : Vec d) 1) * (Dk + Dj) by positivity) x (n + d)
    (fun m R => (hg.memLp_truncation m m j k l R).sub (hg.memLp_heatSelectedGradient j k l R))
    hL (fun R hR => lintegral_enorm_ball_le_of_poly_eLpNorm hu n hR (hub R hR))
    (fun m R hR => lintegral_enorm_ball_le_of_poly_eLpNorm (hv m) n hR (hbd m R hR))
  have hright := ((hp k).tendsto_integral_shifted_heatHessianConv
    (zero_lt_one.trans_le hR₀) hA hκ (hg.measurable k) (hg.moments k) hs j l x).sub
    ((hp j).tendsto_integral_shifted_heatHessianConv
      (zero_lt_one.trans_le hR₀) hA hκ (hg.measurable j) (hg.moments j) hs k l x)
  have hconv (m : ℕ) :
      heatConv s (v m) x =
        (∫ t in Icc (((m + 1 : ℕ) : ℝ)⁻¹) ((m + 1 : ℕ) : ℝ),
          heatHessianConv (t + s) j l (fun y => g y k) x) -
        ∫ t in Icc (((m + 1 : ℕ) : ℝ)⁻¹) ((m + 1 : ℕ) : ℝ),
          heatHessianConv (t + s) k l (fun y => g y j) x := by
    have hai := natCast_succ_inv_pos m
    have hab := natCast_succ_inv_le_natCast_succ m m
    have hki := integrable_heatKernel_mul_of_ball_mass
      (stronglyMeasurable_heatHessianWindow hai j l (hg.measurable k)).measurable
      hs (show 0 ≤ volume.real (ball (0 : Vec d) 1) * Dk by positivity) x (n + d)
      (fun R hR => lintegral_enorm_ball_le_of_poly_eLpNorm
        (stronglyMeasurable_heatHessianWindow hai j l (hg.measurable k)).measurable
        n hR (hkb m R hR))
    have hji := integrable_heatKernel_mul_of_ball_mass
      (stronglyMeasurable_heatHessianWindow hai k l (hg.measurable j)).measurable
      hs (show 0 ≤ volume.real (ball (0 : Vec d) 1) * Dj by positivity) x (n + d)
      (fun R hR => lintegral_enorm_ball_le_of_poly_eLpNorm
        (stronglyMeasurable_heatHessianWindow hai k l (hg.measurable j)).measurable
        n hR (hjb m R hR))
    rw [show v m = heatHessianTruncation m m j l (fun y => g y k) -
        heatHessianTruncation m m k l (fun y => g y j) from funext (hg.truncation_eq m m j k l)]
    unfold heatHessianTruncation
    rw [← heatConv_heatHessianWindow hai hab hs j l (hg.measurable k) (hg.moments k) x,
      ← heatConv_heatHessianWindow hai hab hs k l (hg.measurable j) (hg.moments j) x]
    unfold heatConv
    simpa only [Pi.sub_apply, mul_sub] using integral_sub hki hji
  have hlim := tendsto_nhds_unique hleft
    (hright.congr (fun m => (hconv m).symm))
  have heq : (fun y => euclideanHeatKernel s (x - y) * G j k y l) =ᵐ[volume]
      (fun y => euclideanHeatKernel s (x - y) * u y) := by
    filter_upwards [isHeatSelectedFluxGradient_ae_unique hG hg.isHeatSelectedFluxGradient] with y hy
    rw [hy j k l]
  have huI := integrable_heatKernel_mul_of_ball_mass hu hs
    (show 0 ≤ volume.real (ball (0 : Vec d) 1) * (Dk + Dj) by positivity) x (n + d)
    (fun R hR => lintegral_enorm_ball_le_of_poly_eLpNorm hu n hR (hub R hR))
  exact ⟨huI.congr heq.symm, (integral_congr_ae heq).trans hlim⟩

end QSH
