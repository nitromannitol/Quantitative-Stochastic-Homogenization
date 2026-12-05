import QuantitativeStochasticHomogenization.Ch11.Sec03.MinimizerSubcubes
import QuantitativeStochasticHomogenization.Ch11.Sec04.TranslatedLemma1111

/-!
# Subcube comparison for the minimizers on the translates `y + □ₙ₊ᵣ`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.4, proof of Theorem 11.10, Step 5 (11.90): the minimizer of `μ(y + Q_z, p)` on a
subcube `y + Q_z` of the partition of `y + □ₙ₊ᵣ` into the `3^{dr}` cubes `y + Q_z` is close in `L²`
to the minimizer of `μ(y + □ₙ₊ᵣ, p)`.

The statement `Lagrangian.IsMinimizer.setIntegral_euclideanSq_sub_le_translate` is deduced from
the gluing `Lagrangian.IsMinimizer.exists_gradient_glue` for the translated Lagrangian `T_y L`
(`Lagrangian.IsMinimizer.translate`), the minimizers on the translates being minimizers on the
cubes for `T_y L`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

namespace Lagrangian

/-- **Subcube comparison on the translates `y + □ₙ₊ᵣ`**: the minimizer of `μ(y + Q_z, p)` on a
subcube `y + Q_z` of the partition of `y + □ₙ₊ᵣ` into `3^{dr}` cubes `y + Q_z` is close in `L²`
to the minimizer of `μ(y + □ₙ₊ᵣ, p)`, by twice the subadditivity defect (quadratic response). -/
theorem IsMinimizer.setIntegral_euclideanSq_sub_le_translate {Λ K : ℝ} {L : Lagrangian d Λ K}
    (n r : ℕ) (y : Vec d) {p : Vec d} {v : Vec d → ℝ} {g : Vec d → Vec d}
    (hv : L.IsMinimizer {x | x - y ∈ triadicCube d (n + r)} p v g)
    {v' : (Fin d → Fin (3 ^ r)) → Vec d → ℝ} {g' : (Fin d → Fin (3 ^ r)) → Vec d → Vec d}
    (hm : ∀ z, L.IsMinimizer {x | x - y ∈ partitionCube n r z} p (v' z) (g' z))
    (z : Fin d → Fin (3 ^ r)) :
    ∫ x in {x | x - y ∈ partitionCube n r z}, euclideanSq (g' z x - g x) ≤
      2 * volume.real (triadicCube d (n + r)) *
        (subcubeMean r (fun z => L.mu {x | x - y ∈ partitionCube n r z} p) -
          L.mu {x | x - y ∈ triadicCube d (n + r)} p) := by
  have hWt : volume (triadicCube d (n + r)) ≠ ⊤ := volume_triadicCube_ne_top d (n + r)
  have h1 := Lagrangian.IsMinimizer.translate (isOpen_triadicCube (d := d) (n + r)) hv
  have hm1 : ∀ z, (L.translate y).IsMinimizer (partitionCube n r z) p
      (fun x => v' z (x + y) - dot p y) (fun x => g' z (x + y)) := fun z =>
    Lagrangian.IsMinimizer.translate (isOpen_partitionCube (d := d) n r z) (hm z)
  obtain ⟨h, hhL, hh, hle⟩ := IsMinimizer.exists_gradient_glue n r h1 hm1
  simp only [Lagrangian.mu_translate] at hle
  have hfin : IsFiniteMeasure (volume.restrict (triadicCube d (n + r))) :=
    isFiniteMeasure_restrict.mpr hWt
  have hgL : MemLp (fun x => g (x + y)) 2 (volume.restrict (triadicCube d (n + r))) := by
    have hgp : MemLp (fun x => g (x + y) - p) 2 (volume.restrict (triadicCube d (n + r))) :=
      h1.1.2.1
    convert hgp.add (memLp_const p) using 1
    funext x
    simp
  have hint : Integrable (fun x => euclideanSq (h x - g (x + y)))
      (volume.restrict (triadicCube d (n + r))) :=
    integrable_euclideanSq_of_memLp (hhL.sub hgL)
  have hQW := partitionCube_subset (d := d) n r z
  have hsub : ∫ x in partitionCube n r z, euclideanSq (g' z (x + y) - g (x + y)) ≤
      ∫ x in triadicCube d (n + r), euclideanSq (h x - g (x + y)) := by
    have heq : ∫ x in partitionCube n r z, euclideanSq (g' z (x + y) - g (x + y)) =
        ∫ x in partitionCube n r z, euclideanSq (h x - g (x + y)) :=
      setIntegral_congr_fun (isOpen_partitionCube (d := d) n r z).measurableSet
        fun x hx => by
          rw [hh z x hx]
    rw [heq]
    exact setIntegral_mono_set hint
      (Filter.Eventually.of_forall fun x => BaseExponent.euclideanSq_nonneg _) hQW.eventuallyLE
  have hV0 : 0 < volume.real (triadicCube d (n + r)) := by
    rw [volumeReal_triadicCube_add]
    positivity
  have hV : 0 ≤ volume.real (triadicCube d (n + r)) := hV0.le
  have hav : ∫ x in triadicCube d (n + r), euclideanSq (h x - g (x + y)) =
      volume.real (triadicCube d (n + r)) *
        ⨍ x in triadicCube d (n + r), euclideanSq (h x - g (x + y)) := by
    rw [setAverage_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hV0.ne', one_mul]
  have htr := setIntegral_preimage_sub y (partitionCube n r z)
    (fun u => euclideanSq (g' z (u + y) - g (u + y)))
  simp only [sub_add_cancel] at htr
  rw [htr]
  refine hsub.trans ?_
  rw [hav, mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle hV

end Lagrangian

end QSH
