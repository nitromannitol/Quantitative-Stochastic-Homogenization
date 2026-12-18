import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma68d

/-!
# Section 6.2: Lemma 6.8

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.2, Lemma 6.8: for `0 < α ≤ β ≤ 1` and `1 ≤ q ≤ p ≤ ∞`,
`‖g - ζ_ε ∗ g‖_{L^q(U)} ≤ C |U|^{1/q - 1/p} ε^α [g]_{W^{α,p}(U + 3ε □₀)}` (6.31) and
`[ζ_ε ∗ g]_{W^{β,p}(U)} ≤ C ε^{α-β} [g]_{W^{α,p}(U + 3ε □₀)}` (6.32).

The first bound is `lemma_6_8_first` (Step 1: Young's inequality on the cubes of the mesh `ε/2`).
The second one (Step 2: the mean value inequality, the gradient bound and the Poincaré inequality on the
centred cubes `x + 3ε □₀`, and the Fubini step) is `exists_eLpNorm_gradient_mollifierConv_le`
for `β = 1`, and for `β < 1` (so `α < 1`) the bound of the fractional seminorms, with `p = ∞` in
`exists_fractionalSeminormOn_top_le` and `p < ∞` in `exists_fractionalSeminormOn_le_of_ne_top`.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace QSH

/-- The second bound (6.32) of Lemma 6.8, with a constant not depending on `q`. -/
private theorem exists_sobolevSeminorm_mollifierConv_le (d : ℕ) (p : ℝ≥0∞) (α β : ℝ) (hd : 0 < d)
    (hp : 1 ≤ p) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (U : Set (Vec d)), IsOpen U → Bornology.IsBounded U → ∀ ε : ℝ, 0 < ε →
      ∀ (g : Vec d → ℝ) (Dg : Vec d → Vec d),
      MemLp g p (volume.restrict (cubeThickening U (3 * ε))) →
      (α = 1 → HasWeakGradient (cubeThickening U (3 * ε)) g Dg) →
        sobolevSeminorm β p U (mollifierConv ε g) (gradient (mollifierConv ε g)) ≤
          ENNReal.ofReal (C * ε ^ (α - β)) *
            sobolevSeminorm α p (cubeThickening U (3 * ε)) g Dg := by
  rcases hβ.eq_or_lt with rfl | hβ1
  · obtain ⟨C, hC, h⟩ := exists_eLpNorm_gradient_mollifierConv_le (d := d) hp hα.le hαβ
    refine ⟨C, hC, fun U hU hUb ε hε g Dg hg hDg => ?_⟩
    rw [sobolevSeminorm_of_one_le le_rfl]
    exact h U hU hUb ε hε g Dg hg hDg
  · have hα1 : α < 1 := hαβ.trans_lt hβ1
    by_cases hpt : p = ⊤
    · subst hpt
      obtain ⟨C, hC, h⟩ := exists_fractionalSeminormOn_top_le (d := d) hα hαβ hβ1
      refine ⟨C, hC, fun U hU hUb ε hε g Dg hg hDg => ?_⟩
      rw [sobolevSeminorm_of_pos_of_lt_one (hα.trans_le hαβ) hβ1,
        sobolevSeminorm_of_pos_of_lt_one hα hα1]
      exact h U hU hUb ε hε g hg
    · obtain ⟨C, hC, h⟩ := exists_fractionalSeminormOn_le_of_ne_top (d := d) hd hp hpt hα hαβ hβ1
      refine ⟨C, hC, fun U hU hUb ε hε g Dg hg hDg => ?_⟩
      rw [sobolevSeminorm_of_pos_of_lt_one (hα.trans_le hαβ) hβ1,
        sobolevSeminorm_of_pos_of_lt_one hα hα1]
      exact h U hU hUb ε hε g hg

/-- Departure from the printed proof (erratum E-h): Step 1 (pp. 254–255) cuts `U` with the mesh `ε/2` into the cubes
`z + (5/2)ε □₀`, since the printed cubes `z + 2ε □₀` do not contain the balls `B_ε(x)`, `x ∈ z + ε □₀`; the
printed bound with Young's inequality and the constant `2` then holds on them.

Departure from the printed proof (erratum E-i): Step 2 (p. 255) takes the near pairs `|x - y| < ε/2` and the centred
cube `x + 3ε □₀ ⊆ U + 3ε □₀`, since the printed cube `x + 2ε □₀` does not contain the balls `B_ε(z)`,
`z ∈ B_ε(x)`; the far pairs are `|x - y| ≥ ε/2`.

Departure from the printed proof (erratum (6.32)): the left side of (6.32) (p. 254) is the seminorm
`[ζ_ε ∗ g]_{W^{β,p}(U)}`; for a nonzero constant `g` the printed norm is positive and the right side is zero.

**Lemma 6.8** (6.31)-(6.32). -/
theorem lemma_6_8 : lemma_6_8_statement := by
  intro d p α β hd hp hα hαβ hβ
  obtain ⟨C1, hC1, h1⟩ := lemma_6_8_first d p α β hd hp hα hαβ hβ
  obtain ⟨C2, hC2, h2⟩ := exists_sobolevSeminorm_mollifierConv_le d p α β hd hp hα hαβ hβ
  refine ⟨max C1 C2, lt_max_of_lt_left hC1, fun q hq hqp U hU hUb ε hε g Dg hg hDg => ⟨?_, ?_⟩⟩
  · refine (h1 q hq hqp U hU hUb ε hε g Dg hg hDg).trans ?_
    gcongr
    exact le_max_left _ _
  · refine (h2 U hU hUb ε hε g Dg hg hDg).trans ?_
    gcongr
    exact le_max_right _ _

end QSH
