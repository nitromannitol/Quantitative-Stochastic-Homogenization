import QuantitativeStochasticHomogenization.Ch11.Sec04.SubcubeDeviation
import QuantitativeStochasticHomogenization.Ch11.Sec04.ScaleDeviation

/-!
# Deviation of `μ` on the lattice translates of a triadic cube

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, Section 11.4, proof of Theorem 11.10.

For `z ∈ ℤᵈ`, the deviation `muDeviation P M (z + □ⱼ) L` of `μ(z + □ⱼ, ·)` from `L̄` on `B_M` is
the deviation on `□ⱼ` of the translated Lagrangian `T_z L`, and translation by `z` preserves the
law. Hence Theorem 11.4 transfers to every lattice translate `z + □ⱼ`, and the deviation is
measurable, nonnegative and bounded by a multiple of `(K + M)²`.

* `exists_osBound_muDeviation_translate`: Theorem 11.4 on every translate `z + □ⱼ`.
* `muDeviation_translate_bounds`: measurability and the deterministic bounds.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

private lemma euclideanNorm_nonneg_translate (x : Vec d) : 0 ≤ euclideanNorm x :=
  Real.sqrt_nonneg _

private lemma muDeviation_translate_eq {Λ K : ℝ} (P : Measure (Lagrangian d Λ K)) (M : ℝ)
    (j : ℕ) (z : LatticeIndex d) (L : Lagrangian d Λ K) :
    muDeviation P M {x | x - latticeShift z ∈ triadicCube d j} L =
      ⨆ p : originBall d M, |(L.translate (latticeShift z)).mu (triadicCube d j) p -
        effLagrangian P p| := by
  simp only [muDeviation, Lagrangian.mu_translate]

/-- The deterministic bounds: `muDeviation` on a lattice translate of `□ⱼ` is nonnegative and at
most `(|Λ| + 1) (K + M)²`, and it is measurable in `L`. -/
theorem muDeviation_translate_bounds [NeZero d] {Λ K : ℝ} (hK : 1 ≤ K)
    {P : Measure (Lagrangian d Λ K)} (hP : LagrangianLawHypotheses P) {M : ℝ} (hM : 1 ≤ M)
    (j : ℕ) (z : LatticeIndex d) :
    Measurable (fun L => muDeviation P M {x | x - latticeShift z ∈ triadicCube d j} L) ∧
      ∀ L, 0 ≤ muDeviation P M {x | x - latticeShift z ∈ triadicCube d j} L ∧
        muDeviation P M {x | x - latticeShift z ∈ triadicCube d j} L ≤
          (|Λ| + 1) * (K + M) ^ 2 := by
  have := hP.1
  simp_rw [muDeviation_translate_eq]
  refine ⟨(measurable_iSup_abs_mu_sub hK hP hM j).comp
    (Lagrangian.measurable_translate (latticeShift z)), fun L => ?_⟩
  set L' := L.translate (latticeShift z) with hL'
  have hT2 : 0 ≤ (K + M) ^ 2 := sq_nonneg _
  have hne : Nonempty (originBall d M) :=
    ⟨⟨0, by
      show euclideanNorm (0 : Vec d) < M
      simp only [euclideanNorm, euclideanSq, dot, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        Real.sqrt_zero]
      linarith⟩⟩
  have hΛ := L.one_le_of_pos (Nat.pos_of_neZero d)
  refine ⟨Real.iSup_nonneg fun p => abs_nonneg _, ciSup_le fun p => ?_⟩
  have hp : K + euclideanNorm p.1 ≤ K + M := by linarith [show euclideanNorm p.1 < M from p.2]
  have h0 : 0 ≤ K + euclideanNorm p.1 := by
    linarith [euclideanNorm_nonneg_translate p.1]
  have hΛ' : Λ + 1 ≤ |Λ| + 1 := by linarith [le_abs_self Λ]
  calc _ ≤ (Λ + 1) * (K + euclideanNorm p.1) ^ 2 :=
        abs_mu_sub_effLagrangian_le_sub hK hP j L' p.1
    _ ≤ (Λ + 1) * (K + M) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hp 2) (by linarith)
    _ ≤ (|Λ| + 1) * (K + M) ^ 2 := mul_le_mul_of_nonneg_right hΛ' hT2

/-- Theorem 11.4 on the lattice translates `z + □ⱼ`, `z ∈ ℤᵈ`, by stationarity. -/
theorem exists_osBound_muDeviation_translate [NeZero d] {Λ : ℝ} :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ ∀ s : ℝ, 0 < s → s < d → ∃ C : ℝ, 0 < C ∧
      ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K), LagrangianLawHypotheses P →
      ∀ M : ℝ, 1 ≤ M → ∀ (j : ℕ) (z : LatticeIndex d),
        OsBound P (fun L =>
          muDeviation P M {x | x - latticeShift z ∈ triadicCube d j} L -
            C * (K + M) ^ 2 * (3 : ℝ) ^ (-((j : ℝ) * α * ((d : ℝ) - s)))) 1
          (C * (K + M) ^ 2 * (3 : ℝ) ^ (-((j : ℝ) * s))) := by
  obtain ⟨α, hα, hα2, h⟩ := theorem_11_4 (Λ := Λ) (d := d)
  refine ⟨α, hα, hα2, fun s hs0 hsd => ?_⟩
  obtain ⟨C, hC, h2⟩ := h s hs0 hsd
  refine ⟨C, hC, fun K hK P hP M hM j z => ?_⟩
  have := hP.1
  have h3 := h2 K hK P hP M hM j
  have hY : Measurable fun L : Lagrangian d Λ K =>
      (⨆ p : originBall d M, |L.mu (triadicCube d j) p - effLagrangian P p|) -
        C * (K + M) ^ 2 * (3 : ℝ) ^ (-((j : ℝ) * α * ((d : ℝ) - s))) :=
    (measurable_iSup_abs_mu_sub hK hP hM j).sub_const _
  have h4 := h3.of_le hY fun L => by
    have : 0 ≤ ⨆ q : originBall d M, |L.muStar (triadicCube d j) q - effLagrangianDual P q| :=
      Real.iSup_nonneg fun q => abs_nonneg _
    have e : C * (3 : ℝ) ^ (-((j : ℝ) * α * ((d : ℝ) - s))) * (K + M) ^ 2 =
        C * (K + M) ^ 2 * (3 : ℝ) ^ (-((j : ℝ) * α * ((d : ℝ) - s))) := by ring
    rw [e]
    linarith
  have h5 := h4.comp_measurePreserving (T := (Lagrangian.translate
    (latticeShift z) : Lagrangian d Λ K → Lagrangian d Λ K))
    ⟨Lagrangian.measurable_translate _, hP.2.1 _⟩
  convert h5 using 3
  simp_rw [muDeviation_translate_eq]

end QSH
