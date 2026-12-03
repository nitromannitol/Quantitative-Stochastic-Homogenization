import QuantitativeStochasticHomogenization.Ch05.Sec02.CanonicalHeatHaar

/-!
# Initial data for unit-cube heat-Haar increments

The finite initial field uses the same Haar representatives and Gaussian coordinates
as the heat-Haar increment.
-/

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace QSH.WhiteNoise

/-- The finite Haar field at one level on the unit cube. -/
def unitCubeHaarInitial (d n : ℕ) (ω : DyadicHaarGlobalIndex d → ℝ) (x : Vec d) : ℝ :=
  ∑ z ∈ unitCubeHaarPositions d n, ∑ m : {m : Fin d → Fin 2 // m ≠ 0},
    ω (unitCubeHaarCoordinate d n (z, m)) * dyadicHaar (n : ℤ) z m.1 x

/-- The finite initial field is integrable. -/
theorem integrable_unitCubeHaarInitial (d n : ℕ) (ω : DyadicHaarGlobalIndex d → ℝ) :
    Integrable (unitCubeHaarInitial d n ω) := by
  classical
  unfold unitCubeHaarInitial
  apply integrable_finsetSum
  intro z hz
  apply integrable_finsetSum
  intro m hm
  have h := integrable_dyadicHaar_mul_lipschitz (n : ℤ) z m.1 0 (fun _ => 1)
    (LipschitzWith.const (1 : ℝ) : LipschitzWith 0 (fun _ : Vec d => (1 : ℝ)))
  simpa only [mul_one] using h.const_mul (ω (unitCubeHaarCoordinate d n (z, m)))

/-- Heat convolution of the finite initial field equals the heat-Haar increment. -/
theorem heat_convolution_unitCubeHaarInitial {d n : ℕ} {t : ℝ} (ht : 0 < t)
    (hs : (2 : ℝ) ^ (-(n : ℤ)) ≤ Real.sqrt t) (y : Vec d)
    (ω : DyadicHaarGlobalIndex d → ℝ) :
    (∫ x, euclideanHeatKernel t (y - x) * unitCubeHaarInitial d n ω x) =
      unitCubeHeatHaarIncrement d n t y ω := by
  classical
  let F (z : Fin d → ℤ) (m : {m : Fin d → Fin 2 // m ≠ 0}) (x : Vec d) :=
    (dyadicHaar (n : ℤ) z m.1 x * euclideanHeatKernel t (x - y)) *
      ω (unitCubeHaarCoordinate d n (z, m))
  have hF (z : Fin d → ℤ) (m : {m : Fin d → Fin 2 // m ≠ 0}) : Integrable (F z m) :=
    (integrable_dyadicHaar_mul_heatKernel (n : ℤ) z m.1 ht hs y).mul_const _
  calc
    _ = ∫ x, ∑ z ∈ unitCubeHaarPositions d n, ∑ m, F z m x := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [unitCubeHaarInitial, Finset.mul_sum, F]
      rw [← neg_sub x y, euclideanHeatKernel_neg]
      apply Finset.sum_congr rfl
      intro z hz
      apply Finset.sum_congr rfl
      intro m hm
      ring
    _ = ∑ z ∈ unitCubeHaarPositions d n, ∑ m, ∫ x, F z m x := by
      rw [integral_finsetSum _ (fun z _ => integrable_finsetSum _ (fun m _ => hF z m))]
      apply Finset.sum_congr rfl
      intro z hz
      rw [integral_finsetSum _ (fun m _ => hF z m)]
    _ = _ := by
      simp only [unitCubeHeatHaarIncrement, heatHaarIncrement, F, integral_mul_const]

end QSH.WhiteNoise
