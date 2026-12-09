import QuantitativeStochasticHomogenization.Ch04.Sec05.Proposition412

/-!
# Lemma 4.23: a weaker form of the fluctuation estimates

Armstrong, Kuusi and Mourrat, *Quantitative Stochastic Homogenization and Large-Scale
Regularity*, Section 4.5, Lemma 4.23: for `s ∈ (1, 2]`, `α ∈ (0, ∞)`, `β ∈ (0, α ∧ d/2)` and
`δ ∈ (0, (α - β)(d - 2β)/(β d))`, `Add(s, α)` and `Loc(s, α, δ)` imply `Fluc(s, β)`.

The statement has the form of `exists_flucEstimateAt_of_add_local` (Proposition 4.12): a bounded
jointly measurable field `J`, local σ-algebras of unit range of dependence, and the constant of
`Fluc(s, β)` chosen before the law. The exponents satisfy the hypothesis `α > β(1 + δ)` of
Proposition 4.12, because `(d - 2β)/d ≤ 1` gives `δ < (α - β)/β`. The hypothesis `α > 0` is not
stated, since it follows from `0 < β < α`.
-/

open MeasureTheory ProbabilityTheory

namespace QSH

variable {d : ℕ}
variable {Ω : Type*} [MeasurableSpace Ω] {F : Set (Vec d) → MeasurableSpace Ω}

/-- ROUTE DEVIATION (rework pending, lc-coord 2026-12-08 route-sweep ruling): in the proof of Lemma
4.23, the printed route (the induction (4.110)-(4.112) with Lemmas A.10 and A.12) is replaced
by: derived from Proposition 4.12 (`exists_flucEstimateAt_of_add_local`); the printed step is
correct.

**Lemma 4.23** with the output constant chosen before the law: for `s ∈ (1, 2]`, `α`,
`β ∈ (0, α ∧ d/2)`, `δ ∈ (0, (α - β)(d - 2β)/(β d))`, a bound `M` and the constants `C_A`, `C_L`
of `Add(s, α)` and `Loc(s, δ, α)`, there is `C_F` such that for every law with local σ-algebras of
unit range of dependence and every jointly measurable field `J` bounded by `M` on the unit balls
of `p, q`, `Add(s, α)` with constant `C_A` and `Loc(s, δ, α)` with constant `C_L` give
`Fluc(s, β)` with constant `C_F`. -/
theorem lemma_4_23 (hmono : Monotone F) (hFle : ∀ U, F U ≤ (inferInstance : MeasurableSpace Ω))
    {M CA CL s α β δ : ℝ} (hCA : 0 < CA) (hCL : 0 < CL) (hs1 : 1 < s) (hs2 : s ≤ 2)
    (hβ0 : 0 < β) (hβα : β < α) (hβd : β < (d : ℝ) / 2) (hδ0 : 0 < δ)
    (hδ : δ < (α - β) * ((d : ℝ) - 2 * β) / (β * d)) :
    ∃ CF : ℝ, 0 < CF ∧ ∀ (P : Measure Ω) [IsProbabilityMeasure P], HasUnitRange P F →
      ∀ J : Ω → Vec d → ℝ → Vec d → Vec d → ℝ,
      (∀ a z r p q, euclideanNorm p < 1 → euclideanNorm q < 1 → |J a z r p q| ≤ M) →
      (∀ r p q, Measurable fun w : Ω × Vec d => J w.1 w.2 r p q) →
      AddEstimateAt P J s α CA → LocFieldEstimateAt P F J s δ α CL →
        FlucEstimateAt P J s β CF := by
  have hd0 : (0 : ℝ) < d := by linarith
  have hd : 1 ≤ d := by exact_mod_cast hd0
  refine exists_flucEstimateAt_of_add_local hd hmono hFle hCA hCL hs1 hs2 hβ0 hβd.le hδ0 ?_
  have hβd2 : 0 < (d : ℝ) - 2 * β := by linarith
  have h1 : (α - β) * ((d : ℝ) - 2 * β) / (β * d) ≤ (α - β) / β := by
    rw [div_le_div_iff₀ (by positivity) hβ0]
    nlinarith [mul_pos (sub_pos.2 hβα) (mul_pos hβ0 hβ0)]
  have h2 : δ < (α - β) / β := hδ.trans_le h1
  rw [lt_div_iff₀ hβ0] at h2
  nlinarith

end QSH
