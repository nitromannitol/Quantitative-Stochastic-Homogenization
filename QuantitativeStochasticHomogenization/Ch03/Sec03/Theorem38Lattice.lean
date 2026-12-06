import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38Translate
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38IOne
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38IIOne
import QuantitativeStochasticHomogenization.Ch03.Sec03.Theorem38IIIOne
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientSigma

/-!
# Theorem 3.8 for `k = 1` at a lattice centre

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 3.3, Theorem 3.8 for `k = 1`, at the centre `z ∈ ℤ^d`.

The law is invariant under the translations by lattice vectors, so the random scale `X` of
Theorem 3.8 at the origin gives the scale `X ∘ T_z`, which satisfies the same `O_s` bound, at the
centre `z`. The statements `(i)₁`, `(ii)₁` and `(iii)₁` hold on the balls `B_R(z)` for this scale,
with the same exponent and constants. They follow from the statements at the origin applied to the
translated field `T_z a`, by the translation invariance of the solutions and of the harmonic
polynomials.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The normalized `L²` norms of a function on `B_R(v)` and of its translate on `B_R(0)`. -/
private theorem scalarRms_ball_eq_of_comp {v : Vec d} {R : ℝ} {f f' : Vec d → ℝ}
    (h : ∀ y, f (v + y) = f' y) :
    scalarRms volume (ball v R) f = scalarRms volume (ball 0 R) f' := by
  have := scalarRms_translate_ball v R f
  rw [show (fun y => f (v + y)) = f' from funext h] at this
  exact this.symm

private theorem measurePreserving_translate_lattice {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (z : LatticeIndex d) :
    MeasurePreserving (translate (latticeShift z)) P P :=
  ⟨measurable_translateCoefficient _, hP.2.1 z⟩

private theorem comp_neg_add_mem_solutionGrowthSpace {a : CoefficientField d Λ} {v : Vec d}
    {u' : Vec d → ℝ} (h : u' ∈ solutionGrowthSpace (translate v a) 1) :
    (fun y => u' (-v + y)) ∈ solutionGrowthSpace a 1 := by
  refine (comp_add_mem_solutionGrowthSpace_iff a 1 v _).1 ?_
  convert h using 2
  simp

/-- **Theorem 3.8 `(i)₁` at a lattice centre**: the statement of `theorem_3_8_i_one` on the balls
`B_R(z)`, `z ∈ ℤ^d`, above the scale `X ∘ T_z`. -/
theorem theorem_3_8_i_one_lattice (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ z : LatticeIndex d,
      ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
        ∀ u ∈ solutionGrowthSpace a 1, ∃ p ∈ harmonicPolys (homogenizedMatrix P) 1,
          ∀ R : ℝ, X a ≤ R → scalarRms volume (ball (latticeShift z) R) (fun x => u x - p x) ≤
            C * R ^ (-δ) * scalarRms volume (ball (latticeShift z) R) p := by
  obtain ⟨δ, hδ0, hδ1, C, CX, hC, hCX, h⟩ := theorem_3_8_i_one hd hΛ hs hsd
  refine ⟨δ, hδ0, hδ1, C, CX, hC, hCX, fun P hP z => ?_⟩
  obtain ⟨X₀, hX₀, hX1, hae⟩ := h P hP
  have hT := measurePreserving_translate_lattice hP z
  refine ⟨fun a => X₀ (translate (latticeShift z) a), hX₀.comp_measurePreserving hT,
    fun a => hX1 _, ?_⟩
  filter_upwards [hT.quasiMeasurePreserving.ae hae] with a ha u hu
  obtain ⟨p', hp', hbd⟩ := ha _ (comp_add_mem_solutionGrowthSpace hu (latticeShift z))
  refine ⟨fun y => p' (-latticeShift z + y), comp_add_mem_harmonicPolys hp' _, fun R hR => ?_⟩
  have h1 := hbd R hR
  rwa [← scalarRms_ball_eq_of_comp (v := latticeShift z) (f := fun x => u x - p' (-latticeShift z + x))
    (fun y => by simp), ← scalarRms_ball_eq_of_comp (v := latticeShift z)
    (f := fun x => p' (-latticeShift z + x)) (fun y => by simp)] at h1

/-- **Theorem 3.8 `(ii)₁` at a lattice centre**: the statement of `theorem_3_8_ii_one` on the balls
`B_R(z)`, `z ∈ ℤ^d`, above the scale `X ∘ T_z`. -/
theorem theorem_3_8_ii_one_lattice (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ z : LatticeIndex d,
      ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
        ∀ p ∈ harmonicPolys (homogenizedMatrix P) 1, ∃ u ∈ solutionGrowthSpace a 1,
          ∀ R : ℝ, X a ≤ R → scalarRms volume (ball (latticeShift z) R) (fun x => u x - p x) ≤
            C * R ^ (-δ) * scalarRms volume (ball (latticeShift z) R) p := by
  obtain ⟨δ, hδ0, hδ1, C, CX, hC, hCX, h⟩ := theorem_3_8_ii_one hd hΛ hs hsd
  refine ⟨δ, hδ0, hδ1, C, CX, hC, hCX, fun P hP z => ?_⟩
  obtain ⟨X₀, hX₀, hX1, hae⟩ := h P hP
  have hT := measurePreserving_translate_lattice hP z
  refine ⟨fun a => X₀ (translate (latticeShift z) a), hX₀.comp_measurePreserving hT,
    fun a => hX1 _, ?_⟩
  filter_upwards [hT.quasiMeasurePreserving.ae hae] with a ha p hp
  obtain ⟨u', hu', hbd⟩ := ha _ (comp_add_mem_harmonicPolys hp (latticeShift z))
  refine ⟨fun y => u' (-latticeShift z + y), comp_neg_add_mem_solutionGrowthSpace hu',
    fun R hR => ?_⟩
  have h1 := hbd R hR
  rwa [← scalarRms_ball_eq_of_comp (v := latticeShift z) (f := fun x => u' (-latticeShift z + x) - p x)
    (fun y => by simp), ← scalarRms_ball_eq_of_comp (v := latticeShift z) (f := p)
    (fun y => rfl)] at h1

/-- **Theorem 3.8 `(iii)₁` at a lattice centre**: the statement of `theorem_3_8_iii_one` on the
balls `B_r(z) ⊆ B_R(z)`, `z ∈ ℤ^d`, above the scale `X ∘ T_z`. -/
theorem theorem_3_8_iii_one_lattice (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs : 0 < s)
    (hsd : s < d) :
    ∃ C CX : ℝ, 0 ≤ C ∧ 0 < CX ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ z : LatticeIndex d,
      ∃ X : CoefficientField d Λ → ℝ, OsBound P X s CX ∧ (∀ a, 1 ≤ X a) ∧ ∀ᵐ a ∂P,
        ∀ R : ℝ, X a ≤ R → ∀ u, IsSolutionBallAt a (latticeShift z) R u →
          ∃ φ ∈ solutionGrowthSpace a 1, ∀ r : ℝ, X a ≤ r → r ≤ R →
            scalarRms volume (ball (latticeShift z) r) (fun x => u x - φ x) ≤
              C * (r / R) ^ 2 * scalarRms volume (ball (latticeShift z) R) u := by
  obtain ⟨C, CX, hC, hCX, h⟩ := theorem_3_8_iii_one hd hΛ hs hsd
  refine ⟨C, CX, hC, hCX, fun P hP z => ?_⟩
  obtain ⟨X₀, hX₀, hX1, hae⟩ := h P hP
  have hT := measurePreserving_translate_lattice hP z
  refine ⟨fun a => X₀ (translate (latticeShift z) a), hX₀.comp_measurePreserving hT,
    fun a => hX1 _, ?_⟩
  filter_upwards [hT.quasiMeasurePreserving.ae hae] with a ha R hR u hu
  obtain ⟨φ', hφ', hbd⟩ := ha R hR (fun y => u (latticeShift z + y))
    ((isSolutionBall_translate_iff a _ R u).2 hu)
  refine ⟨fun y => φ' (-latticeShift z + y), comp_neg_add_mem_solutionGrowthSpace hφ',
    fun r hr hrR => ?_⟩
  have h1 := hbd r hr hrR
  rwa [← scalarRms_ball_eq_of_comp (v := latticeShift z) (f := fun x => u x - φ' (-latticeShift z + x))
    (fun y => by simp), ← scalarRms_ball_eq_of_comp (v := latticeShift z) (f := u)
    (fun y => rfl)] at h1

end QSH
