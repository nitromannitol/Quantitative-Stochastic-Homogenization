import QuantitativeStochasticHomogenization.Ch11.Sec04.TranslatedGlue
import QuantitativeStochasticHomogenization.Ch11.Sec04.SlopeContinuity
import QuantitativeStochasticHomogenization.Ch02.Sec02.Lemma213

/-!
# Comparison of the patch minimizer with the cell minimizer

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.4, proof of Theorem 11.10, Step 5 (11.90): on a cell `y + Q_j` of the patch
`y + □_{k+2}`, the minimizer of `μ(y + □_{k+2}, q)` is `L²`-close to the minimizer of
`μ(y + Q_j, p)`, up to `|q - p|²` and the deviations of `μ` from `L̄(p)`.

The patch minimizer with slope `q` is compared with the patch minimizer with slope `p`
(Lipschitz dependence on the slope, `Lagrangian.IsMinimizer.average_euclideanSq_sub_le_of_slope`),
which is compared with the cell minimizer by the subadditivity defect
(`Lagrangian.IsMinimizer.setIntegral_euclideanSq_sub_le_translate`).
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

namespace Lagrangian

/-- **Cell comparison (11.90)**: on the cell `y + Q_j` of the patch `y + □_{k+2}`, the minimizer
of `μ(y + □_{k+2}, q)` and the minimizer of `μ(y + Q_j, p)` differ in `L²` by at most
`4Λ |□_{k+2}| |q - p|² + 8 |□_{k+2}| D`, where `D` bounds `|μ - L̄(p)|` on the patch and on all
its cells. -/
theorem IsMinimizer.setIntegral_euclideanSq_sub_le_cell {Λ K : ℝ} {L : Lagrangian d Λ K}
    {P : Measure (Lagrangian d Λ K)} (k : ℕ) (y : Vec d) {p q : Vec d} {D : ℝ}
    (hDsub : ∀ j : Fin d → Fin (3 ^ 2),
      |L.mu {x | x - y ∈ partitionCube k 2 j} p - effLagrangian P p| ≤ D)
    (hDpatch : |L.mu {x | x - y ∈ triadicCube d (k + 2)} p - effLagrangian P p| ≤ D)
    {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hv : L.IsMinimizer {x | x - y ∈ triadicCube d (k + 2)} q v g)
    (j : Fin d → Fin (3 ^ 2)) {v' : Vec d → ℝ} {g' : Vec d → Vec d}
    (hv' : L.IsMinimizer {x | x - y ∈ partitionCube k 2 j} p v' g') :
    ∫ x in {x | x - y ∈ partitionCube k 2 j}, euclideanSq (g x - g' x) ≤
      4 * Λ * volume.real (triadicCube d (k + 2)) * euclideanSq (q - p) +
        8 * volume.real (triadicCube d (k + 2)) * D := by
  set W : Set (Vec d) := {x | x - y ∈ triadicCube d (k + 2)} with hW
  set C : Set (Vec d) := {x | x - y ∈ partitionCube k 2 j} with hC
  have hvolW : volume W = volume (triadicCube d (k + 2)) :=
    (measurePreserving_sub_right volume y).measure_preimage
      (isOpen_triadicCube (d := d) (k + 2)).measurableSet.nullMeasurableSet
  have hvolC : ∀ i : Fin d → Fin (3 ^ 2), volume {x | x - y ∈ partitionCube k 2 i} =
      volume (partitionCube k 2 i) := fun i =>
    (measurePreserving_sub_right volume y).measure_preimage
      (isOpen_partitionCube (d := d) k 2 i).measurableSet.nullMeasurableSet
  have hbdd : ∀ U : Set (Vec d), Bornology.IsBounded U → Bornology.IsBounded {x | x - y ∈ U} :=
    fun U hU => by
      have h := hU.vadd y
      convert h using 1
      ext x
      simp [Set.mem_vadd_set_iff_neg_vadd_mem, sub_eq_neg_add]
  have hWb : Bornology.IsBounded W := hbdd _ (isBounded_triadicCube _)
  have hW0 : volume W ≠ 0 := by rw [hvolW]; exact volume_triadicCube_ne_zero d _
  have hWt : volume W ≠ ⊤ := by rw [hvolW]; exact volume_triadicCube_ne_top d _
  have hCW : C ⊆ W := fun x hx => partitionCube_subset k 2 j hx
  have hCm : MeasurableSet C := (isOpen_partitionCube (d := d) k 2 j).preimage
    (continuous_id.sub continuous_const) |>.measurableSet
  have hWm : MeasurableSet W := (isOpen_triadicCube (d := d) (k + 2)).preimage
    (continuous_id.sub continuous_const) |>.measurableSet
  have hVW : volume.real W = volume.real (triadicCube d (k + 2)) := by
    rw [measureReal_def, measureReal_def, hvolW]
  have hV0 : 0 < volume.real (triadicCube d (k + 2)) := by
    rw [volumeReal_triadicCube_add]
    positivity
  -- minimizers on the patch with slope `p` and on all the cells
  obtain ⟨v'', g'', hv''⟩ := L.exists_isMinimizer hWb hW0 p
  have hex : ∀ i : Fin d → Fin (3 ^ 2), ∃ (w : Vec d → ℝ) (h : Vec d → Vec d),
      L.IsMinimizer {x | x - y ∈ partitionCube k 2 i} p w h := fun i =>
    L.exists_isMinimizer (hbdd _ (isBounded_partitionCube k 2 i))
      (by rw [hvolC]; exact volume_partitionCube_ne_zero k 2 i) p
  choose w h hwh using hex
  have hm : ∀ i, L.IsMinimizer {x | x - y ∈ partitionCube k 2 i} p
      (Function.update w j v' i) (Function.update h j g' i) := fun i => by
    by_cases hi : i = j
    · subst hi
      simpa using hv'
    · simpa [Function.update_of_ne hi] using hwh i
  have hglue := IsMinimizer.setIntegral_euclideanSq_sub_le_translate k 2 y hv'' hm j
  simp only [Function.update_self] at hglue
  -- the deviation of `μ`
  have hsub : subcubeMean 2 (fun z => L.mu {x | x - y ∈ partitionCube k 2 z} p) -
      L.mu {x | x - y ∈ triadicCube d (k + 2)} p ≤ 2 * D := by
    have h1 : subcubeMean 2 (fun z => L.mu {x | x - y ∈ partitionCube k 2 z} p) ≤
        effLagrangian P p + D := by
      have := subcubeMean_le (d := d) 2
        (F := fun z => L.mu {x | x - y ∈ partitionCube k 2 z} p)
        (G := fun _ => effLagrangian P p + D) fun z => by
          have := (abs_le.mp (hDsub z)).2
          linarith
      rwa [subcubeMean_const] at this
    have h2 := (abs_le.mp hDpatch).1
    linarith
  -- the slope part
  have hslope := hv.average_euclideanSq_sub_le_of_slope hWb hW0 hv''
  -- integrability
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.mpr hWt
  have hg : MemLp g 2 (volume.restrict W) := by
    have := hv.1.2.1
    convert this.add (memLp_const q) using 1
    funext x
    simp
  have hg'' : MemLp g'' 2 (volume.restrict W) := by
    have := hv''.1.2.1
    convert this.add (memLp_const p) using 1
    funext x
    simp
  have hCt : volume C ≠ ⊤ := ne_top_of_le_ne_top hWt (measure_mono hCW)
  have hg' : MemLp g' 2 (volume.restrict C) := by
    have : IsFiniteMeasure (volume.restrict C) := isFiniteMeasure_restrict.mpr hCt
    have := hv'.1.2.1
    convert this.add (memLp_const p) using 1
    funext x
    simp
  have hCW' : volume.restrict C ≤ volume.restrict W := Measure.restrict_mono_set _ hCW
  have i1 : Integrable (fun x => euclideanSq (g x - g'' x)) (volume.restrict W) :=
    integrable_euclideanSq_of_memLp (hg.sub hg'')
  have i2 : Integrable (fun x => euclideanSq (g'' x - g' x)) (volume.restrict C) :=
    integrable_euclideanSq_of_memLp ((hg''.mono_measure hCW').sub hg')
  have i3 : Integrable (fun x => euclideanSq (g x - g'' x)) (volume.restrict C) :=
    i1.mono_measure hCW'
  have i4 : Integrable (fun x => euclideanSq (g x - g' x)) (volume.restrict C) :=
    integrable_euclideanSq_of_memLp ((hg.mono_measure hCW').sub hg')
  have hA : ∫ x in C, euclideanSq (g x - g'' x) ≤
      volume.real (triadicCube d (k + 2)) * (2 * Λ * euclideanSq (q - p)) := by
    refine (setIntegral_mono_set i1
      (Filter.Eventually.of_forall fun x => euclideanSq_nonneg _) hCW.eventuallyLE).trans ?_
    have hav : ∫ x in W, euclideanSq (g x - g'' x) =
        volume.real W * ⨍ x in W, euclideanSq (g x - g'' x) := by
      rw [setAverage_eq, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (by rw [hVW]; exact hV0.ne'), one_mul]
    rw [hav, hVW]
    exact mul_le_mul_of_nonneg_left hslope hV0.le
  have hB : ∫ x in C, euclideanSq (g'' x - g' x) ≤
      volume.real (triadicCube d (k + 2)) * (4 * D) := by
    simp only [euclideanSq_sub_comm (g'' _) (g' _)]
    refine hglue.trans ?_
    nlinarith
  calc ∫ x in C, euclideanSq (g x - g' x)
      ≤ ∫ x in C, (2 * euclideanSq (g x - g'' x) + 2 * euclideanSq (g'' x - g' x)) :=
        integral_mono i4 ((i3.const_mul 2).add (i2.const_mul 2)) fun x => by
          have := euclideanSq_sub_le_two (g x - g'' x) (g' x - g'' x)
          have e : g x - g'' x - (g' x - g'' x) = g x - g' x := by abel
          rw [e, euclideanSq_sub_comm (g' x) (g'' x)] at this
          exact this
    _ = 2 * (∫ x in C, euclideanSq (g x - g'' x)) +
          2 * (∫ x in C, euclideanSq (g'' x - g' x)) := by
        have h := integral_add (i3.const_mul 2) (i2.const_mul 2)
        rw [integral_const_mul, integral_const_mul] at h
        exact h
    _ ≤ _ := by nlinarith

end Lagrangian

end QSH
