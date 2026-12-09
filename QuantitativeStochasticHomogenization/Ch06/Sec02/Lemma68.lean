import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma68d

/-!
# Section 6.2: Lemma 6.8

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.2, Lemma 6.8: for `0 < α ≤ β ≤ 1` and `1 ≤ q ≤ p ≤ ∞`,
`‖g - ζ_ε ∗ g‖_{L^q(U)} ≤ C |U|^{1/q - 1/p} ε^α [g]_{W^{α,p}(U + 3ε □₀)}` (6.31) and
`[ζ_ε ∗ g]_{W^{β,p}(U)} ≤ C ε^{α-β} [g]_{W^{α,p}(U + 3ε □₀)}` (6.32).

The first bound is `lemma_6_8_first`.  The second one is `exists_eLpNorm_gradient_mollifierConv_le`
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

/-- ROUTE DEVIATION (rework pending, lc-coord 2026-12-08T20:37Z): Step 1 by Young's convolution inequality (AKM 15906-15910), Step 2 by the mean value bound for `g∗ζ_ε` and `β = 1` by `∇(g∗ζ_ε) = (g − c)∗∇ζ_ε` (AKM 15935-15946) replaced by a pointwise kernel bound with Hölder, and the Lipschitz bound of the kernel `ζ_ε` with the gradient as a limit; the printed step is correct.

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
