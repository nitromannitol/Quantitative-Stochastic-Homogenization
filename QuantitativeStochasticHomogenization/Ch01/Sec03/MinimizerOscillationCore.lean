import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyTests
import QuantitativeStochasticHomogenization.Ch01.Sec03.SubadditiveLimit
import QuantitativeStochasticHomogenization.Ch01.Sec03.TriadicPartition

/-!
# Subcubes of a triadic cube and glued tests

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 1.3: the facts about the partition of `□_{n+r}` into the subcubes `z + □_n` used in the
proof of (1.35) (`MinimizerOscillation`): inclusions in cubes, integrals over `□_{n+r}` as sums
over the subcubes, the values and gradients of glued tests, and the number and volume of the
subcubes.
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

theorem triadicCube_subset_cube (m : ℕ) : triadicCube d m ⊆ cube 0 ((3 : ℝ) ^ m) := by
  intro x hx i
  have := mem_triadicCube_iff.mp hx i
  simpa using this

theorem partitionCube_subset_cube (n r : ℕ) (k : Fin d → Fin (3 ^ r)) :
    partitionCube n r k ⊆ cube (latticeShift (partitionCenter n r k)) ((3 : ℝ) ^ n) := by
  intro x hx i
  have := mem_partitionCube_iff.mp hx i
  rw [latticeShift_partitionCenter_apply]
  exact this

/-- Splitting an integral over `□_{n+r}` along the partition into the translates of `□_n`. -/
theorem setIntegral_triadicCube_eq_sum (n r : ℕ) {f : Vec d → ℝ}
    (hf : IntegrableOn f (triadicCube d (n + r))) :
    ∫ x in triadicCube d (n + r), f x = ∑ k, ∫ x in partitionCube n r k, f x := by
  have hae : triadicCube d (n + r) =ᵐ[volume] ⋃ k, partitionCube n r k := by
    refine ae_eq_set.mpr ⟨volume_triadicCube_diff_partitionCube n r, ?_⟩
    rw [sdiff_eq_empty.mpr (iUnion_subset (partitionCube_subset n r)), measure_empty]
  rw [setIntegral_congr_set hae, integral_iUnion_fintype
    (fun k => (isOpen_partitionCube n r k).measurableSet) (pairwise_disjoint_partitionCube n r)
    (fun k => hf.mono_set (partitionCube_subset n r k))]

theorem glue_eq_of_mem {n r : ℕ} {w : (Fin d → Fin (3 ^ r)) → Vec d → ℝ}
    (hw : ∀ k, IsSpatialTest (partitionCube n r k) (w k)) {k : Fin d → Fin (3 ^ r)} {x : Vec d}
    (hx : x ∈ partitionCube n r k) : ∑ j, w j x = w k x := by
  rw [Finset.sum_eq_single k]
  · intro j _ hjk
    refine image_eq_zero_of_notMem_tsupport fun hxj => ?_
    exact Set.disjoint_left.mp (pairwise_disjoint_partitionCube n r hjk) ((hw j).2.2 hxj) hx
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem glue_gradient_eq_of_mem {n r : ℕ} {w : (Fin d → Fin (3 ^ r)) → Vec d → ℝ}
    (hw : ∀ k, IsSpatialTest (partitionCube n r k) (w k)) {k : Fin d → Fin (3 ^ r)} {x : Vec d}
    (hx : x ∈ partitionCube n r k) : gradient (fun x => ∑ j, w j x) x = gradient (w k) x := by
  have hwW : ∀ j ∈ (Finset.univ : Finset (Fin d → Fin (3 ^ r))),
      IsSpatialTest (triadicCube d (n + r)) (w j) := fun j _ =>
    ⟨(hw j).1, (hw j).2.1, (hw j).2.2.trans (partitionCube_subset n r j)⟩
  rw [IsSpatialTest.gradient_finsetSum Finset.univ hwW x, Finset.sum_eq_single k]
  · intro j _ hjk
    have hxs : x ∉ tsupport (w j) := fun hxj =>
      Set.disjoint_left.mp (pairwise_disjoint_partitionCube n r hjk) ((hw j).2.2 hxj) hx
    have h0 : fderiv ℝ (w j) x = 0 := fderiv_of_notMem_tsupport ℝ hxs
    funext l
    simp [gradient, coordinateDerivative, h0]
  · intro h
    exact absurd (Finset.mem_univ k) h

theorem card_partitionIndex (r : ℕ) :
    (Fintype.card (Fin d → Fin (3 ^ r)) : ℝ) = ((3 : ℝ) ^ r) ^ d := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rfl

theorem volumeReal_triadicCube_add (n r : ℕ) :
    volume.real (triadicCube d (n + r)) = ((3 : ℝ) ^ r) ^ d * ((3 : ℝ) ^ n) ^ d := by
  rw [volumeReal_triadicCube, pow_add, mul_pow, mul_comm]

end QSH
