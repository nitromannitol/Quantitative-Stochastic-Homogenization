import QuantitativeStochasticHomogenization.AppE.PropositionE1MixedGradient

/-!
# Proposition E.1 from Lemma E.8

`propositionE1_of`: Proposition E.1 (AKM.txt 30204–30258; the parabolic Green function,
(E.1)–(E.11)) from Lemma E.8 (AKM.txt 30603–30660), following the printed proof (AKM.txt 30754 to
the end of the proof). The printed step is proved; its input `lemmaE8_statement` is open.

ROUTE TABLE (printed step → Lean; inputs):

* Step 1, AKM.txt 30754–30790: `P(t, x, y) := u_y(x, t)`, `u_y` the solution of Lemma E.8 with
  pole `y` (`PropositionE1.green`). The printed duality argument (integrate `∂_s(u v)`) is the
  Cauchy duality `PDE.Ch5NashCauchyDualityProof` for two columns, then the initial traces:
  `IsGreenColumn.symm` gives (E.3), `IsGreenColumn.semigroup` the semigroup property. Inputs:
  `lemmaE8_statement` ((E.27)–(E.30), (E.33)); Lemma E.4 (main).
* "(E.2) is valid, (E.3), (E.4)": `PropositionE1.isParabolicGreenFunction_green` (with the
  continuity of `P` on `(0, ∞) × ℝ^d × ℝ^d` from the semigroup property and (E.30), and a measurable
  gradient representative by mollifier limits, `PropositionE1.repGrad`).
* Step 2, AKM.txt 30791: "(E.7), (E.8), (E.11) are consequences of Lemma E.8":
  (E.7) is (E.30) (`PropositionE1.abs_green_le`); (E.11) is (E.33) for `f 1_{B₁(y)}` and a
  Gaussian tail (`PropositionE1.tendsto_integral_green_mul`); (E.8) is (E.31) integrated over
  `(t - r², t)`, with an average over the centres of balls of radius `r/2` and a shift of the
  Gaussian centre, (E.31) used at `α' = (α + Λ⁻¹)/2` (`PropositionE1.gradY_cylinder_le`).
* Step 2, (E.9): `∇_y∇ₓP(t, x, y) = ∫ ∇ₓP(t/2, x, ξ) ⊗ ∇_yP(t/2, ξ, y) dξ`
  (`PropositionE1.D2`, the semigroup property): its weak-derivative property
  (`PropositionE1.ae_hasWeakGradient_D2`) and its bound by Cauchy–Schwarz in `ξ`, (E.31) at time
  `t/2` and the Gaussian convolution identity (`PropositionE1.D2_cylinder_le`).

The constant `propositionE1Const d Λ C α` is the largest of the three constants, at
`α' = (α + Λ⁻¹)/2`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace PropositionE1

variable {d : ℕ} {Λ : ℝ}

/-- The constant of (E.8) produced by `gradY_cylinder_le` with exponents `α₀ < α`. -/
def CE8 (d : ℕ) (α₀ α Cα : ℝ) : ℝ :=
  2 * Real.sqrt ((3 / 2) ^ d) * (Cα * (3 / 4) ^ (-(d : ℝ) / 2)) *
    Real.exp (9 * (α * α₀ / (α - α₀)) / 16)

/-- The constant of Proposition E.1 at `α`: with `α' = (α + Λ⁻¹)/2`, the largest of `C(α)` ((E.7)),
`2 CE8` ((E.8), two terms) and `CE9` ((E.9)). -/
def propositionE1Const (d : ℕ) (Λ : ℝ) (C : ℝ → ℝ) (α : ℝ) : ℝ :=
  max (C α) (max (2 * CE8 d α ((α + Λ⁻¹) / 2) (C ((α + Λ⁻¹) / 2)))
    (CE9 d α ((α + Λ⁻¹) / 2) (C ((α + Λ⁻¹) / 2))))

private theorem euclideanSq_sub_comm_o (x y : Vec d) :
    euclideanSq (x - y) = euclideanSq (y - x) := by
  unfold euclideanSq dot
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

end PropositionE1

open PropositionE1 in
/-- **Proposition E.1 from Lemma E.8** (AKM.txt 30754 to the end of the proof): the kernel
`P(t, x, y) = u_y(x, t)` of the solutions of Lemma E.8 is the parabolic Green function, with
`∇ₓP = gradX u`, `∇_yP = gradY u`, `∇_y∇ₓP = D2 u` and the constant `propositionE1Const d Λ C`.
Printed step proved; input `lemmaE8_statement` open. -/
theorem propositionE1_of {d : ℕ} {Λ : ℝ} (hE8 : ∀ d Λ, lemmaE8_statement d Λ) :
    propositionE1_statement d Λ := by
  obtain ⟨β, -, C, hC⟩ := lemmaE8_iff.1 (hE8 d Λ)
  refine ⟨propositionE1Const d Λ C, fun a => ?_⟩
  choose u Du hE using hC a
  refine ⟨green u, gradX u, gradY u, isParabolicGreenFunction_green hE,
    ⟨D2 u, ae_hasWeakGradient_D2 hE, ?_⟩, fun f y k hk hf hfk hy =>
      tendsto_integral_green_mul hE hk hf hfk hy⟩
  intro α hα t ht x y
  have hΛ : 0 < Λ⁻¹ := hα.1.trans hα.2
  have h01 : α < (α + Λ⁻¹) / 2 := by linarith [hα.2]
  have hα' : (α + Λ⁻¹) / 2 ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have hC' := (hE x).C_nonneg hα'
  have hCα := (hE x).C_nonneg hα
  set T : ℝ := t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)) with hT
  have hT0 : 0 ≤ T := by positivity
  have hK0 : 0 ≤ CE8 d α ((α + Λ⁻¹) / 2) (C ((α + Λ⁻¹) / 2)) := by unfold CE8; positivity
  refine ⟨?_, ?_, ?_⟩
  · -- (E.7)
    refine (abs_green_le hE hα ht x y).trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hT0
  · -- (E.8)
    intro r hr
    have h1 := gradY_cylinder_le hE hα.1 h01 hα' ht y x hr
    have h2 := gradY_cylinder_le hE hα.1 h01 hα' ht x y hr
    rw [euclideanSq_sub_comm_o y x] at h2
    calc ENNReal.ofReal r *
          (spaceTimeMeanLpNorm (backwardCylinder x t r) 2
              (fun z => euclideanNorm (gradX u z.2 z.1 y)) +
            spaceTimeMeanLpNorm (backwardCylinder y t r) 2
              (fun z => euclideanNorm (gradY u z.2 x z.1)))
        = ENNReal.ofReal r * spaceTimeMeanLpNorm (backwardCylinder x t r) 2
              (fun z => euclideanNorm (gradY u z.2 y z.1)) +
            ENNReal.ofReal r * spaceTimeMeanLpNorm (backwardCylinder y t r) 2
              (fun z => euclideanNorm (gradY u z.2 x z.1)) := mul_add _ _ _
      _ ≤ ENNReal.ofReal (CE8 d α ((α + Λ⁻¹) / 2) (C ((α + Λ⁻¹) / 2)) * T) +
            ENNReal.ofReal (CE8 d α ((α + Λ⁻¹) / 2) (C ((α + Λ⁻¹) / 2)) * T) := by
          refine add_le_add (h1.trans_eq ?_) (h2.trans_eq ?_) <;>
            (rw [hT, CE8]; congr 1; ring)
      _ = ENNReal.ofReal (2 * CE8 d α ((α + Λ⁻¹) / 2) (C ((α + Λ⁻¹) / 2)) * T) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hK0 hT0) (mul_nonneg hK0 hT0)]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (propositionE1Const d Λ C α * t ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * t))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_assoc _ (t ^ _), ← hT]
          exact mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_right _ _)) hT0
  · -- (E.9)
    intro r hr
    refine (D2_cylinder_le hE hα.1 h01 hα' ht x y hr).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc, mul_assoc, ← hT]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hT0

end QSH
