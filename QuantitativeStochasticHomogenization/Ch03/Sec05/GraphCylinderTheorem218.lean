import QuantitativeStochasticHomogenization.Ch02.Sec03.Theorem218
import QuantitativeStochasticHomogenization.Ch03.Sec05.GraphCylinderTheorem117
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331Hypotheses

/-!
# Theorem 2.18 on the class `G_η`, with `β` and `X` before the domain

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Theorem 2.18 (AKM 4943-4966) on the members of the class `G_η` of graph cylinders of side `a₀`
(`InGraphClass η a₀`, rotated charts) contained in `□₀`, `0 ≤ η ≤ 1/8`. Filled gap (L331-unif):
the proof of Lemma 3.31 applies Theorem 2.18 on the domains `W_t` of the class with one exponent
`β(δ, d, Λ)` and one random variable `X` for all of them (`Theorem218ClassStatement`). The proof
is `theorem_2_18_of_theorem_1_17_class` with Theorem 1.17 on the class
(`TwoScale.theorem_1_17_of_inGraphClass`), whose constants are chosen before the domain; the random
variable `X` of `exists_random_rate` is built from the origin cubes only and does not depend on the
domain.
-/

open MeasureTheory

noncomputable section

namespace QSH

/-- **Theorem 2.18 on the class `G_η`, `β` and `X` before the domain** (Filled gap (L331-unif);
on `G_η` the exponent `β(δ, d, Λ, η)` is chosen before `s` and the domain, the printed order of
AKM 4944; for a general `U` see erratum E-1.62-delta0): one random variable `X` serves every
`W ∈ G_η` of side `a₀` inside `□₀`. -/
theorem theorem218ClassStatement_holds : Theorem218ClassStatement := by
  intro d Λ η b δ hd hΛ hη0 hη8 hb hδ
  obtain ⟨β₁, C₁, hβ₁, hC₁, h117⟩ :=
    TwoScale.theorem_1_17_of_inGraphClass (Λ := Λ) hd hΛ.le hη0 hη8 hb hδ
  obtain ⟨β, hβ, h⟩ := theorem_2_18_of_theorem_1_17_class hd hΛ
    (S := fun W => InGraphClass η b W ∧ W ⊆ triadicCube d 0)
    ⟨β₁, C₁, hβ₁, hC₁, fun W hW => h117 W hW.1 hW.2⟩
  refine ⟨β, hβ, fun s hs hsd => ?_⟩
  obtain ⟨C, hC, h2⟩ := h s hs hsd
  refine ⟨C, hC, fun P hP => ?_⟩
  obtain ⟨X, hX, hX0, hae⟩ := h2 P hP
  exact ⟨X, hX, hX0, by
    filter_upwards [hae] with a ha
    exact fun W hW hW0 => ha W ⟨hW, hW0⟩⟩

end QSH
