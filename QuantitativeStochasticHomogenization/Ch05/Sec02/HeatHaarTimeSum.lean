import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarEssSup
import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatScaleSum

/-!
# Finite sums of heat-Haar majorants

The dyadic heat-time majorants are combined on the common Gaussian sample.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace QSH.WhiteNoise

/-- The dyadic heat time indexed by `k`. -/
def heatHaarTime (k : ℕ) : ℝ := (2 : ℝ) ^ (-((k : ℝ) + 1))

/-- The weight at the dyadic heat time indexed by `k`. -/
def heatHaarTimeWeight (α : ℝ) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(α * ((k : ℝ) + 1) / 2))

/-- The weighted sum of the actual continuum majorants at dyadic times. -/
def unitCubeHeatHaarTimeMajorantSum (d n : ℕ) (α : ℝ)
    (ω : DyadicHaarGlobalIndex d → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 * n), heatHaarTimeWeight α k *
    unitCubeHeatHaarMeshMajorant d n (heatHaarTime k) ω

/-- The dyadic times in the finite sum lie in the admissible interval. -/
theorem heatHaarTime_mem (n k : ℕ) (hk : k ∈ Finset.range (2 * n)) :
    (2 : ℝ) ^ (-(2 * (n : ℤ))) ≤ heatHaarTime k ∧ heatHaarTime k ≤ 1 := by
  have hkn : k + 1 ≤ 2 * n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  have hkn' : (k : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast hkn
  constructor
  · dsimp [heatHaarTime]
    rw [← Real.rpow_intCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  · apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    exact neg_nonpos.mpr (by positivity)

/-- The finite majorant sum is measurable. -/
theorem measurable_unitCubeHeatHaarTimeMajorantSum (d n : ℕ) (α : ℝ) :
    Measurable (unitCubeHeatHaarTimeMajorantSum d n α) := by
  unfold unitCubeHeatHaarTimeMajorantSum
  exact Finset.measurable_sum _ fun k _ =>
    measurable_const.mul (measurable_unitCubeHeatHaarMeshMajorant d n (heatHaarTime k))

/-- At level zero the time sum is empty. -/
theorem unitCubeHeatHaarTimeMajorantSum_zero (d : ℕ) (α : ℝ)
    (ω : DyadicHaarGlobalIndex d → ℝ) : unitCubeHeatHaarTimeMajorantSum d 0 α ω = 0 := by
  simp [unitCubeHeatHaarTimeMajorantSum]

/-- All dyadic-time essential suprema are controlled simultaneously. -/
theorem eLpNormEssSup_unitCubeHeatHaarIncrement_le_timeMajorants_ae
    {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∀ᵐ ω ∂gaussSeq (DyadicHaarGlobalIndex d),
      ∀ k ∈ Finset.range (2 * n),
        eLpNormEssSup (fun x : Vec d => unitCubeHeatHaarIncrement d n (heatHaarTime k) x ω)
          volume ≤ ENNReal.ofReal (unitCubeHeatHaarMeshMajorant d n (heatHaarTime k) ω) := by
  have h (k : ℕ) : ∀ᵐ ω ∂gaussSeq (DyadicHaarGlobalIndex d),
      k ∈ Finset.range (2 * n) →
        eLpNormEssSup (fun x : Vec d => unitCubeHeatHaarIncrement d n (heatHaarTime k) x ω)
          volume ≤ ENNReal.ofReal (unitCubeHeatHaarMeshMajorant d n (heatHaarTime k) ω) := by
    by_cases hk : k ∈ Finset.range (2 * n)
    · have ht := heatHaarTime_mem n k hk
      filter_upwards [eLpNormEssSup_unitCubeHeatHaarIncrement_le_meshMajorant_ae hd ht.1 ht.2] with ω hω
      exact fun _ => hω
    · exact Filter.Eventually.of_forall fun _ hk' => (hk hk').elim
  filter_upwards [ae_all_iff.mpr h] with ω hω k hk
  exact hω k hk

end QSH.WhiteNoise
