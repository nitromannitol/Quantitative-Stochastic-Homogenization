import QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergyMeasurability
import QuantitativeStochasticHomogenization.Ch02.Sec01.Lemma22

/-!
# Measurability of `J(U, p, q)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 2.2: for a set `U` of positive finite volume, `a ↦ J(U, p, q) = μ(U, p) + μ*(U, q) - p·q`
is measurable (`measurable_dualityDefect`), from the measurability of `μ` and of `μ*`
(`measurable_dualEnergy`). It is used for the expectations `E[J(U, p, q)]` of Section 2.2
(`additivityDefect`, Proposition 2.11).
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

theorem measurable_dualityDefect {U : Set (Vec d)} (hU0 : volume U ≠ 0) (hU : volume U ≠ ⊤)
    (hΛ : 0 ≤ Λ) (p q : Vec d) :
    Measurable fun a : CoefficientField d Λ => dualityDefect a U p q :=
  ((measurable_dirichletEnergy hU hΛ p).add (measurable_dualEnergy hU0 hU hΛ q)).sub_const _

end QSH
