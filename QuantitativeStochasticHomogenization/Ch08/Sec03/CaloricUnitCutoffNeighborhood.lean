import QuantitativeStochasticHomogenization.Ch08.Sec03.CaloricUnitCutoff

/-!
# A common neighborhood for the unit caloric cutoff

The same open neighborhood of every inner center gives uniform time and
spatial separation estimates for the fixed cutoff.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace QSH

open TwoScale

/-- A common neighborhood of the inner space-time cylinder. -/
def caloricUnitCutoffNeighborhood (d : ℕ) : Set (Vec d × ℝ) :=
  ball 0 (9 / 16) ×ˢ Ioo (-(5 / 16 : ℝ)) (1 / 16)

theorem isOpen_caloricUnitCutoffNeighborhood (d : ℕ) :
    IsOpen (caloricUnitCutoffNeighborhood d) := by
  unfold caloricUnitCutoffNeighborhood
  exact (isOpen_lt (continuous_euclideanNorm.comp (continuous_id.sub continuous_const))
    continuous_const).prod isOpen_Ioo

theorem mem_caloricUnitCutoffNeighborhood {d : ℕ} {x : Vec d} {τ : ℝ}
    (hx : x ∈ ball 0 (1 / 2)) (hτ : τ ∈ Icc (-(1 / 4 : ℝ)) 0) :
    (x, τ) ∈ caloricUnitCutoffNeighborhood d := by
  have hx' : euclideanNorm x < 1 / 2 := by
    simpa only [ball, sub_zero, mem_ofPred_eq] using hx
  refine ⟨?_, ?_, ?_⟩
  · change euclideanNorm (x - 0) < 9 / 16
    rw [sub_zero]
    linarith
  · linarith [hτ.1]
  · linarith [hτ.2]

theorem caloricUnitCutoffNeighborhood_mem_nhds {d : ℕ} {x : Vec d} {τ : ℝ}
    (hx : x ∈ ball 0 (1 / 2)) (hτ : τ ∈ Icc (-(1 / 4 : ℝ)) 0) :
    caloricUnitCutoffNeighborhood d ∈ 𝓝 (x, τ) :=
  (isOpen_caloricUnitCutoffNeighborhood d).mem_nhds
    (mem_caloricUnitCutoffNeighborhood hx hτ)

theorem caloricUnitCutoffNeighborhood_time_sub_le_one {d : ℕ} {p : Vec d × ℝ} {s : ℝ}
    (hp : p ∈ caloricUnitCutoffNeighborhood d) (hs : -(7 / 8 : ℝ) ≤ s) :
    p.2 - s ≤ 1 := by
  have ht : p.2 < (1 / 16 : ℝ) := hp.2.2
  linarith

theorem caloricUnitCutoffNeighborhood_one_quarter_le_time_sub
    {d : ℕ} {p : Vec d × ℝ} {s : ℝ}
    (hp : p ∈ caloricUnitCutoffNeighborhood d) (hs : s ≤ -(3 / 4 : ℝ)) :
    (1 / 4 : ℝ) ≤ p.2 - s := by
  have ht : -(5 / 16 : ℝ) < p.2 := hp.2.1
  linarith

theorem caloricUnitCutoffNeighborhood_spatial_gap {d : ℕ} {p : Vec d × ℝ} {y : Vec d}
    (hp : p ∈ caloricUnitCutoffNeighborhood d) (hy : y ∉ ball 0 (5 / 8)) :
    (1 / 16 : ℝ) ≤ euclideanNorm (y - p.1) := by
  have hx : euclideanNorm p.1 < 9 / 16 := by
    simpa only [ball, sub_zero, mem_ofPred_eq] using hp.1
  have hy' : 5 / 8 ≤ euclideanNorm y := by
    simpa only [ball, sub_zero, mem_ofPred_eq, not_lt] using hy
  have htri := euclideanNorm_add_le (y - p.1) p.1
  rw [sub_add_cancel] at htri
  linarith

theorem caloricUnitCutoffNeighborhood_time_sub_le_one_of_mem_tsupport
    {d : ℕ} {p : Vec d × ℝ} {s : ℝ}
    (hp : p ∈ caloricUnitCutoffNeighborhood d) (hs : s ∈ tsupport caloricUnitTimeCutoff) :
    p.2 - s ≤ 1 :=
  caloricUnitCutoffNeighborhood_time_sub_le_one hp
    (tsupport_caloricUnitTimeCutoff_subset hs).1

theorem caloricUnitCutoffNeighborhood_time_derivative_gap
    {d : ℕ} {p : Vec d × ℝ} {s : ℝ}
    (hp : p ∈ caloricUnitCutoffNeighborhood d) (hs : s ≤ p.2)
    (hd : deriv caloricUnitTimeCutoff s ≠ 0) : (1 / 4 : ℝ) ≤ p.2 - s := by
  apply caloricUnitCutoffNeighborhood_one_quarter_le_time_sub hp
  by_contra! h
  have ht : p.2 < (1 / 16 : ℝ) := hp.2.2
  have h₂ : s < (1 / 4 : ℝ) := by linarith
  have he : caloricUnitTimeCutoff =ᶠ[𝓝 s] fun _ : ℝ => 1 := by
    filter_upwards [Ioo_mem_nhds h h₂] with t ht
    exact caloricUnitTimeCutoff_eq_one ht.1.le ht.2.le
  exact hd (by rw [he.deriv_eq, deriv_const])

theorem caloricUnitCutoffNeighborhood_spatial_derivative_gap
    {d : ℕ} {p : Vec d × ℝ} {y : Vec d} (i : Fin d)
    (hp : p ∈ caloricUnitCutoffNeighborhood d)
    (hy : coordinateDerivative i caloricUnitSpatialCutoff y ≠ 0) :
    (1 / 16 : ℝ) ≤ euclideanNorm (y - p.1) :=
  caloricUnitCutoffNeighborhood_spatial_gap hp
    (fun h => hy (coordinateDerivative_caloricUnitSpatialCutoff_eq_zero i h))

theorem caloricUnitCutoffNeighborhood_spatial_second_derivative_gap
    {d : ℕ} {p : Vec d × ℝ} {y : Vec d} (i j : Fin d)
    (hp : p ∈ caloricUnitCutoffNeighborhood d)
    (hy : coordinateDerivative j (coordinateDerivative i caloricUnitSpatialCutoff) y ≠ 0) :
    (1 / 16 : ℝ) ≤ euclideanNorm (y - p.1) :=
  caloricUnitCutoffNeighborhood_spatial_gap hp
    (fun h => hy (coordinateDerivative_coordinateDerivative_caloricUnitSpatialCutoff_eq_zero i j h))

end QSH
