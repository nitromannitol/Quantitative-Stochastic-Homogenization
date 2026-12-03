import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarPairingSum
import QuantitativeStochasticHomogenization.Ch05.Sec02.WhiteNoiseL2

/-!
# Gaussian law of a finite heat-Haar increment

Finite sums of heat pairings against distinct Gaussian coordinates are centered
Gaussians, with variance given by the sum of squared pairings.
-/

open MeasureTheory ProbabilityTheory Complex
open scoped BigOperators NNReal

noncomputable section

namespace QSH.WhiteNoise

private theorem integral_cexp_embedded_finsum {α ι : Type*} (s : Finset α)
    (e : α ↪ ι) (a : α → ℝ) (r : ℝ) :
    ∫ ω, cexp (I * r * ((∑ p ∈ s, a p * ω (e p) : ℝ) : ℂ)) ∂(gaussSeq ι) =
      cexp (((-(1 / 2 : ℝ)) * r ^ 2 * ∑ p ∈ s, a p ^ 2 : ℝ) : ℂ) := by
  classical
  let c : ι → ℝ := Function.extend e a (fun _ => 0)
  have hc (p : α) : c (e p) = a p := e.injective.extend_apply a _ p
  have h := integral_cexp_finsum (s.image e) c r
  simpa only [Finset.sum_image e.injective.injOn, hc] using h

/-- The finite heat-Haar increment using distinct coordinates on one Gaussian carrier. -/
def heatHaarIncrement {d : ℕ} {ι : Type*} (n : ℤ) (S : Finset (Fin d → ℤ))
    (e : ((Fin d → ℤ) × {m : Fin d → Fin 2 // m ≠ 0}) ↪ ι)
    (t : ℝ) (y : Vec d) (ω : ι → ℝ) : ℝ :=
  ∑ z ∈ S, ∑ m : {m : Fin d → Fin 2 // m ≠ 0},
    (∫ x, dyadicHaar n z m.1 x * euclideanHeatKernel t (x - y) ∂volume) * ω (e (z, m))

/-- The variance of a finite heat-Haar increment. -/
def heatHaarVariance {d : ℕ} (n : ℤ) (S : Finset (Fin d → ℤ))
    (t : ℝ) (y : Vec d) : ℝ≥0 :=
  ⟨∑ z ∈ S, ∑ m : {m : Fin d → Fin 2 // m ≠ 0},
    (∫ x, dyadicHaar n z m.1 x * euclideanHeatKernel t (x - y) ∂volume) ^ 2,
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _⟩

/-- The characteristic function of the finite heat-Haar increment. -/
theorem integral_cexp_heatHaarIncrement {d : ℕ} {ι : Type*} (n : ℤ)
    (S : Finset (Fin d → ℤ))
    (e : ((Fin d → ℤ) × {m : Fin d → Fin 2 // m ≠ 0}) ↪ ι)
    (t : ℝ) (y : Vec d) (r : ℝ) :
    ∫ ω, cexp (I * r * (heatHaarIncrement n S e t y ω : ℂ)) ∂(gaussSeq ι) =
      cexp (((-(1 / 2 : ℝ)) * r ^ 2 * (heatHaarVariance n S t y : ℝ) : ℝ) : ℂ) := by
  classical
  have h := integral_cexp_embedded_finsum (S.product Finset.univ) e
      (fun p => ∫ x, dyadicHaar n p.1 p.2.1 x * euclideanHeatKernel t (x - y) ∂volume) r
  simp only [Finset.product_eq_sprod, Finset.sum_product] at h
  change _ = cexp (((-(1 / 2 : ℝ)) * r ^ 2 *
    (∑ z ∈ S, ∑ m : {m : Fin d → Fin 2 // m ≠ 0},
      (∫ x, dyadicHaar n z m.1 x * euclideanHeatKernel t (x - y) ∂volume) ^ 2) : ℝ) : ℂ)
  simpa only [heatHaarIncrement] using h

/-- The finite heat-Haar increment has centered Gaussian law. -/
theorem map_heatHaarIncrement {d : ℕ} {ι : Type*} (n : ℤ)
    (S : Finset (Fin d → ℤ))
    (e : ((Fin d → ℤ) × {m : Fin d → Fin 2 // m ≠ 0}) ↪ ι)
    (t : ℝ) (y : Vec d) :
    (gaussSeq ι).map (heatHaarIncrement n S e t y) =
      gaussianReal 0 (heatHaarVariance n S t y) := by
  classical
  have hm : Measurable (heatHaarIncrement n S e t y) := by
    unfold heatHaarIncrement
    fun_prop
  apply Measure.ext_of_charFun
  funext r
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop), charFun_gaussianReal]
  calc
    _ = ∫ ω, cexp (I * r * (heatHaarIncrement n S e t y ω : ℂ)) ∂(gaussSeq ι) := by
      apply integral_congr_ae
      filter_upwards with ω
      congr 1
      ring
    _ = _ := by
      rw [integral_cexp_heatHaarIncrement]
      congr 1
      push_cast
      ring

/-- The heat-Haar variance has the spatial Gaussian bound for cells in the unit ball. -/
theorem heatHaarVariance_le {d : ℕ} (n : ℤ) (S : Finset (Fin d → ℤ))
    {t : ℝ} (ht : 0 < t) (hs : (2 : ℝ) ^ (-n) ≤ Real.sqrt t) (y : Vec d)
    (hS : ∀ z ∈ S, ∀ x ∈ dyadicCell n z, ‖x‖ ≤ 1) :
    (∀ z ∈ S, ∀ m : {m : Fin d → Fin 2 // m ≠ 0},
      Integrable (fun x => dyadicHaar n z m.1 x * euclideanHeatKernel t (x - y)) volume) ∧
    (heatHaarVariance n S t y : ℝ) ≤
      ((Finset.univ.filter (fun m : Fin d → Fin 2 => m ≠ 0)).card : ℝ) *
        (heatKernelOscillationConst d * (2 : ℝ) ^ (-n) / Real.sqrt t) ^ 2 *
        (heatKernelCellSumConst d * (4 * Real.pi * (8 * t)) ^ (-(d : ℝ) / 2) *
          ((2 : ℝ) ^ ((d : ℝ) / 2) *
            Real.exp (-(max (‖y‖ - 1) 0) ^ 2 / (64 * t)))) := by
  classical
  obtain ⟨hint, hbound⟩ := sum_sq_integral_dyadicHaar_mul_heatKernel_le n S ht hs y hS
  refine ⟨fun z hz m => hint z hz m.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩), ?_⟩
  change (∑ z ∈ S, ∑ m : {m : Fin d → Fin 2 // m ≠ 0},
    (∫ x, dyadicHaar n z m.1 x * euclideanHeatKernel t (x - y) ∂volume) ^ 2) ≤ _
  simpa only [← Finset.sum_subtype_eq_sum_filter,
    Finset.subtype_univ] using hbound

end QSH.WhiteNoise
