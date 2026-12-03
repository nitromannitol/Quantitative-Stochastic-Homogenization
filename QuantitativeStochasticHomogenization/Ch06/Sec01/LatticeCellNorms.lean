import QuantitativeStochasticHomogenization.Ch04.Sec03.PeriodicAverages
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianWeightedEnergy

/-!
# Norms on the unit lattice cells

Each half-open unit lattice cell has volume one. The cell integral of a norm
is therefore bounded by the square root of its cell L² energy.
-/

open MeasureTheory Set Filter

noncomputable section

namespace QSH

/-- The native half-open lattice cell is the translate of the centered unit cell. -/
theorem latticeCell_one_eq_translate_unitCell {d : ℕ} (z : LatticeIndex d) :
    latticeCell 1 z = {x : Vec d | x - latticeShift z ∈ unitCell d} := by
  ext x
  simp only [latticeCell, unitCell, mem_ofPred_eq, Set.mem_pi, mem_univ, mem_Ico, true_implies,
    Pi.sub_apply, latticeShift, one_mul]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨hlo, hhi⟩ <;> constructor <;> linarith

/-- Each native unit lattice cell has Lebesgue volume one. -/
theorem volume_latticeCell_one {d : ℕ} (z : LatticeIndex d) :
    volume (latticeCell 1 z) = 1 := by
  have heq : latticeCell 1 z = Set.pi Set.univ (fun i => Set.Ico
      ((z i : ℝ) - 1 / 2) ((z i : ℝ) + 1 / 2)) := by
    ext x
    simp [latticeCell]
  rw [heq, Real.volume_pi_Ico]
  simp only [show ∀ i : Fin d, (z i : ℝ) + 1 / 2 - ((z i : ℝ) - 1 / 2) = 1 by
    intro i
    ring]
  simp

/-- A vector field of finite square energy on a unit cell has integrable norm,
bounded in L¹ by the square root of the energy. -/
theorem integral_euclideanNorm_latticeCell_le {d : ℕ} {g : Vec d → Vec d}
    (hg : Measurable g) (z : LatticeIndex d)
    (henergy : IntegrableOn (fun y => euclideanSq (g y)) (latticeCell 1 z)) :
    IntegrableOn (fun y => euclideanNorm (g y)) (latticeCell 1 z) ∧
      (∫ y in latticeCell 1 z, euclideanNorm (g y)) ≤
        Real.sqrt (∫ y in latticeCell 1 z, euclideanSq (g y)) := by
  let μ : Measure (Vec d) := (volume : Measure (Vec d)).restrict (latticeCell 1 z)
  let f : Vec d → ℝ := fun y => euclideanNorm (g y)
  let : IsProbabilityMeasure μ := ⟨by
    change (volume.restrict (latticeCell 1 z)) Set.univ = 1
    rw [Measure.restrict_apply_univ, volume_latticeCell_one]⟩
  have hf : Measurable f := by
    dsimp only [f, euclideanNorm, euclideanSq, dot]
    fun_prop
  have hf₂ : MemLp f 2 μ := by
    refine (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr ?_
    change Integrable (fun y => f y ^ 2) (volume.restrict (latticeCell 1 z))
    simpa only [IntegrableOn, f, ← euclideanSq_eq_euclideanNorm_sq] using henergy
  refine ⟨hf₂.integrable (by norm_num), ?_⟩
  have hone : MemLp (fun _ : Vec d => (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const _
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun y => euclideanNorm_nonneg' (g y))
    (Eventually.of_forall fun _ => zero_le_one)
    (by simpa only [ENNReal.ofReal_ofNat] using hf₂) hone
  simpa only [f, mul_one, Real.rpow_two, one_pow, integral_const, probReal_univ, one_smul,
    Real.one_rpow, Real.sqrt_eq_rpow, ← euclideanSq_eq_euclideanNorm_sq] using h

end QSH
