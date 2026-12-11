import QuantitativeStochasticHomogenization.AppE.PropositionE1Gradient
import QuantitativeStochasticHomogenization.AppE.PropositionE1PoleBound

/-!
# Proposition E.1 from Lemma E.8

`propositionE1_of`: Proposition E.1 (AKM.txt 30198–30238; the parabolic Green function,
(E.1)–(E.11)) from Lemma E.8 (AKM.txt 30603–30654), following the printed proof (AKM.txt 30754 to
the end of the proof). The printed step is proved; its input `lemmaE8_statement` is proved by
`lemma_E_8_holds`; see `propositionE1_holds` (`AppE/PropositionE1Holds.lean`).

ROUTE TABLE (printed step → Lean; inputs):

* Step 1, AKM.txt 30754–30799: `P(t, x, y) := u_y(x, t)`, `u_y` the solution of Lemma E.8 with
  pole `y` (`PropositionE1.green`). The printed duality argument (integrate `∂_s(u v)`) is the
  Cauchy duality `PDE.Ch5NashCauchyDualityProof` for two columns, then the initial traces:
  `IsGreenColumn.symm` gives (E.3), `IsGreenColumn.semigroup` the semigroup property. Inputs:
  `lemmaE8_statement` ((E.27)–(E.30), (E.33)); Lemma E.4 (main).
* "(E.2) is valid, (E.3), (E.4)": `PropositionE1.isParabolicGreenFunction_green` (with the
  continuity of `P` on `(0, ∞) × ℝ^d × ℝ^d` from the semigroup property and (E.30), and a measurable
  gradient representative by mollifier limits, `PropositionE1.repGrad`).
* Step 2, AKM.txt 30800–30801: "(E.7), (E.8), (E.11) are consequences of Lemma E.8":
  (E.7) is (E.30) (`PropositionE1.abs_green_le`); (E.11) is (E.33) for `f 1_{B₁(y)}` and a
  Gaussian tail (`PropositionE1.tendsto_integral_green_mul`); (E.8) is (E.31) integrated over
  `(t - r², t)`, with an average over the centres of balls of radius `r/2` and a shift of the
  Gaussian centre, (E.31) used at `α' = (α + Λ⁻¹)/2` (`PropositionE1.gradY_cylinder_le`).
* Step 2, (E.9), AKM.txt 30800–30810: "For the mixed derivatives we first observe that
  `wᵢ := ∂_{yᵢ}P(·, ·, y)` still solves `(∂t − ∇ · a∇)wᵢ = 0`. Therefore, Lemma E.4 yields ...
  On the other hand, by (E.3), `∇yP(t, x, y) = ∇xP(t, y, x)`. Thus, applying E.4 once more, after
  integrating in y, gives (E.9)." `∇_y∇ₓP = PropositionE1.gradYX u`. Filled gap (ruling c60fix-F1 on
  ra-c60 RQ1; not a deviation): the print
  differentiates in the pole without argument; Lemma E.4 is applied to the pole difference
  quotients `wᵢʰ` (`PropositionE1.lintegral_poleQuotGrad_le`), which solve exactly, on the printed
  cylinders, and `h → 0` by weak compactness and lower semicontinuity
  (`PropositionE1.exists_poleLimit`); the inequality is obtained integrated over the pole, the
  form used for (E.9). The `D2` clause: `PropositionE1.ae_hasWeakGradient_gradYX` (slices for a
  countable family of test functions in `y`, `PropositionE1.ae_hasWeakGradient_of_forall_test`).
  The bound: `PropositionE1.gradYX_cylinder_le` (Lemma E.4 twice, `B_r ⊂ B_{3r/2} ⊂ B_{2r}`,
  `(t - r², t) ⊂ (t - 3r²/2, t) ⊂ (t - 2r², t)`, then (E.7) for `s ∈ (t/2, t)`).

The constant `propositionE1Const d Λ C K α` is the largest of the three constants, at
`α' = (α + Λ⁻¹)/2`; `K = K₁ K₂` is the product of the constants of the two applications of
Lemma E.4.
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
`2 CE8` ((E.8), two terms) and `CE9E4` ((E.9), `K` the product of the two constants of
Lemma E.4). -/
def propositionE1Const (d : ℕ) (Λ : ℝ) (C : ℝ → ℝ) (K : ℝ) (α : ℝ) : ℝ :=
  max (C α) (max (2 * CE8 d α ((α + Λ⁻¹) / 2) (C ((α + Λ⁻¹) / 2)))
    (CE9E4 d K α ((α + Λ⁻¹) / 2) (C ((α + Λ⁻¹) / 2))))

private theorem euclideanSq_sub_comm_o (x y : Vec d) :
    euclideanSq (x - y) = euclideanSq (y - x) := by
  unfold euclideanSq dot
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

end PropositionE1

open PropositionE1 in
/-- **Proposition E.1 from Lemma E.8** (AKM.txt 30754 to the end of the proof): the kernel
`P(t, x, y) = u_y(x, t)` of the solutions of Lemma E.8 is the parabolic Green function, with
`∇ₓP = gradX u`, `∇_yP = gradY u`, `∇_y∇ₓP = gradYX u` and the constant
`propositionE1Const d Λ C (K₁ K₂)`. (E.9) by the printed route (Lemma E.4 twice and (E.7)), with
the filled gap c60fix-F1 for the differentiation in the pole. Printed step proved; input
`lemmaE8_statement` proved by `lemma_E_8_holds` (see `propositionE1_holds`). -/
theorem propositionE1_of {d : ℕ} {Λ : ℝ} (hE8 : ∀ d Λ, lemmaE8_statement d Λ) :
    propositionE1_statement d Λ := by
  obtain ⟨β, -, C, hC⟩ := lemmaE8_iff.1 (hE8 d Λ)
  obtain ⟨K₁, hK₁0, hK₁⟩ := lintegral_poleQuotGrad_le (d := d) Λ (ε := 2 / 3) (σ' := 2 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨K₂, hK₂0, hK₂⟩ := lintegral_gradX_le_E4 (d := d) Λ (ε := 1 / 2) (σ' := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨propositionE1Const d Λ C (K₁ * K₂), fun a => ?_⟩
  choose u Du hE using hC a
  refine ⟨green u, gradX u, gradY u, isParabolicGreenFunction_green hE,
    ⟨gradYX u, ae_hasWeakGradient_gradYX hE, ?_⟩, fun f y k hk hf hfk hy =>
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
      _ ≤ ENNReal.ofReal (propositionE1Const d Λ C (K₁ * K₂) α * t ^ (-(d : ℝ) / 2) *
            Real.exp (-α * euclideanSq (x - y) / (4 * t))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_assoc _ (t ^ _), ← hT]
          exact mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_right _ _)) hT0
  · -- (E.9): Lemma E.4 twice, then (E.7)
    intro r hr
    refine (gradYX_cylinder_le hE hK₁0 hK₂0 (hK₁ a u Du hE) (hK₂ a u Du hE) hα.1 h01 hα' ht x y
      hr).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc, mul_assoc, ← hT]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hT0

end QSH
