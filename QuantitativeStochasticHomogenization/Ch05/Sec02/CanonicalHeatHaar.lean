import QuantitativeStochasticHomogenization.Ch05.Sec02.HeatHaarOs
import QuantitativeStochasticHomogenization.Ch05.Sec02.DyadicHaarGaussianCoupling
import QuantitativeStochasticHomogenization.Ch05.Sec02.DyadicGaussianMaximum

/-!
# Heat-Haar increments on the unit cube

The natural-level cells in the unit cube use coordinates from the common
Gaussian Haar family, with disjoint coordinates at distinct levels.
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace QSH.WhiteNoise

/-- The integer position of a finite unit-cube cell. -/
def unitCubeHaarPosition (d n : ℕ) : (Fin d → Fin (2 ^ n)) ↪ (Fin d → ℤ) where
  toFun z i := (z i : ℕ)
  inj' := by
    intro z w h
    funext i
    apply Fin.ext
    have hi : ((z i : ℕ) : ℤ) = ((w i : ℕ) : ℤ) := congrFun h i
    exact_mod_cast hi

/-- The integer positions of all natural-level unit-cube cells. -/
def unitCubeHaarPositions (d n : ℕ) : Finset (Fin d → ℤ) :=
  Finset.univ.map (unitCubeHaarPosition d n)

/-- Every point of a unit-cube dyadic cell lies in the unit sup-norm ball. -/
theorem norm_le_one_of_mem_unitCube_dyadicCell {d n : ℕ}
    (z : Fin d → Fin (2 ^ n)) {x : Fin d → ℝ}
    (hx : x ∈ dyadicCell (n : ℤ) (unitCubeHaarPosition d n z)) : ‖x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  have hi := (mem_dyadicCell_iff.mp hx) i
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hz : ((z i : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    have h : (z i : ℕ) + 1 ≤ 2 ^ n := (z i).isLt
    exact_mod_cast h
  change (2 : ℝ) ^ (-(n : ℤ)) * ((z i : ℕ) : ℝ) ≤ x i ∧
    x i < (2 : ℝ) ^ (-(n : ℤ)) * (((z i : ℕ) : ℝ) + 1) at hi
  simp only [zpow_neg, zpow_natCast] at hi
  rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (mul_nonneg (inv_nonneg.mpr hp.le)
    (Nat.cast_nonneg _)) hi.1)]
  have hupper : ((2 : ℝ) ^ n)⁻¹ * (((z i : ℕ) : ℝ) + 1) ≤ 1 := by
    rw [← div_eq_inv_mul, div_le_one hp]
    exact hz
  exact le_trans hi.2.le hupper

/-- Embed integer cell and nonzero mask indices into the common Gaussian family. -/
def unitCubeHaarCoordinate (d n : ℕ) :
    ((Fin d → ℤ) × {m : Fin d → Fin 2 // m ≠ 0}) ↪ DyadicHaarGlobalIndex d where
  toFun p := Sum.inr (n, p.1, p.2)
  inj' := by
    intro p q h
    have h' := Sum.inr.inj h
    simp only [Prod.mk.injEq, true_and] at h'
    exact Prod.ext h'.1 h'.2

/-- Coordinates belonging to distinct levels are distinct. -/
theorem unitCubeHaarCoordinate_ne_of_ne {d n k : ℕ} (h : n ≠ k)
    (p q : (Fin d → ℤ) × {m : Fin d → Fin 2 // m ≠ 0}) :
    unitCubeHaarCoordinate d n p ≠ unitCubeHaarCoordinate d k q := by
  intro heq
  apply h
  exact congrArg Prod.fst (Sum.inr.inj heq)

/-- The finite heat-Haar increment of the unit cube on the common Gaussian space. -/
def unitCubeHeatHaarIncrement (d n : ℕ) (t : ℝ) (y : Vec d)
    (ω : DyadicHaarGlobalIndex d → ℝ) : ℝ :=
  heatHaarIncrement (n : ℤ) (unitCubeHaarPositions d n) (unitCubeHaarCoordinate d n) t y ω

/-- The heat pairings are integrable and their unit-cube increment satisfies the
spatial quadratic stochastic estimate. -/
theorem integrable_and_osBound_abs_unitCubeHeatHaarIncrement {d n : ℕ} {t : ℝ} (ht : 0 < t)
    (hs : (2 : ℝ) ^ (-(n : ℤ)) ≤ Real.sqrt t) (y : Vec d) :
    (∀ (z : Fin d → Fin (2 ^ n)) (m : {m : Fin d → Fin 2 // m ≠ 0}),
      Integrable (fun x => dyadicHaar (n : ℤ) (unitCubeHaarPosition d n z) m.1 x *
        euclideanHeatKernel t (x - y)) volume) ∧
    OsBound (gaussSeq (DyadicHaarGlobalIndex d))
      (fun ω => |unitCubeHeatHaarIncrement d n t y ω|) 2
      ((8 : ℝ) ^ (2 : ℝ)⁻¹ *
        (2 * Real.sqrt (heatHaarVarianceEnvelope d (n : ℤ) t y))) := by
  have hS : ∀ z ∈ unitCubeHaarPositions d n, ∀ x ∈ dyadicCell (n : ℤ) z, ‖x‖ ≤ 1 := by
    intro z hz x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hz
    exact norm_le_one_of_mem_unitCube_dyadicCell a hx
  constructor
  · intro z m
    apply (heatHaarVariance_le (n : ℤ) (unitCubeHaarPositions d n) ht hs y hS).1
    exact Finset.mem_map.mpr ⟨z, Finset.mem_univ z, rfl⟩
  · exact osBound_abs_heatHaarIncrement (n : ℤ) (unitCubeHaarPositions d n)
      (unitCubeHaarCoordinate d n) ht hs y hS

end QSH.WhiteNoise
