import QuantitativeStochasticHomogenization.AppB.RemarkB12Cube
import QuantitativeStochasticHomogenization.AppB.GraphSlabPoincare

/-!
# Proposition B.11 (ii) and Proposition B.11

No printed proof (pp. 468–469 cite [96]). (ii) is Remark B.12 on cubes (`remark_B_12_cube`)
at fixed `α, p`, with `C = C₀/(d − αp)^{1−1/p}`; Proposition B.11 is (i) (`proposition_B_11_one`)
and (ii).
-/

noncomputable section

namespace QSH

/-- **Proposition B.11 (ii)**: `α ∈ (0, 1)` on a cube, from `remark_B_12_cube`. -/
theorem proposition_B_11_cube : proposition_B_11_cube_statement := by
  intro d z s hs α p hα hα1 hp hpd
  obtain ⟨C₀, hC₀, h⟩ := remark_B_12_cube (d := d) hp
  have hD : 0 < (d : ℝ) - α * p := by have := (lt_div_iff₀ hα).1 hpd; linarith
  exact ⟨C₀ / ((d : ℝ) - α * p) ^ (1 - 1 / p), div_pos hC₀ (Real.rpow_pos_of_pos hD _),
    fun u hu hfin => h z s hs α hα hα1 hpd u hu hfin⟩

/-- **Proposition B.11** as printed: (i) and (ii). -/
theorem proposition_B_11 : proposition_B_11_statement :=
  ⟨proposition_B_11_one, proposition_B_11_cube⟩

end QSH
