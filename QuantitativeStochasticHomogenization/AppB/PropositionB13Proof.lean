import QuantitativeStochasticHomogenization.AppB.LipschitzFracExtension
import QuantitativeStochasticHomogenization.AppB.PropositionB13Domain
import QuantitativeStochasticHomogenization.AppB.PropositionB13Morrey
import QuantitativeStochasticHomogenization.AppB.PropositionB13WholeSpace

/-!
# Proposition B.13 on bounded Lipschitz domains

For `q > p`, subtract a constant using the fractional Poincaré inequality, extend from the
domain, and use the whole-space estimate at finite `q` or the Morrey estimate at `q = ∞`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

/-- **Proposition B.13** (p. 469), on bounded Lipschitz domains as in E-B.13-bdd.
Filled gap (cited result): the domain extension and whole-space estimates implement the route
through the Sobolev embedding and extension theorem cited by the book. -/
theorem proposition_B_13 : proposition_B_13_statement := by
  intro d U hU hUb α β p q hα0 hα1 hβ0 hβα hp1 hq1 hβ
  by_cases hqp : q ≤ ENNReal.ofReal p
  · exact proposition_B_13_of_le_statement hU hUb hα1 hβ0 hβα hq1 hqp
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hwhole : ∃ K : ℝ, 0 < K ∧ ∀ F : Vec d → ℝ, Measurable F →
      fractionalSeminormOn β q univ F ≤ ENNReal.ofReal K *
        (eLpNorm F (ENNReal.ofReal p) volume +
          fractionalSeminormOn α (ENNReal.ofReal p) univ F) := by
    by_cases hqt : q = ⊤
    · subst q
      have hβ' : β ≤ α - d / p := by
        simpa [div_eq_mul_inv] using hβ
      exact proposition_B_13_whole_space_top hβ0 hβα hα1 hp1 hβ'
    · have hpq : p < q.toReal := by
        have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hqt).2 (lt_of_not_ge hqp)
        simpa only [ENNReal.toReal_ofReal hp0.le] using h
      have hβ' : β ≤ α - d * (1 / p - 1 / q.toReal) := by
        simpa only [ENNReal.toReal_inv, one_div] using hβ
      obtain ⟨K, hK, h⟩ := proposition_B_13_whole_space_of_lt
        (d := d) hβ0 hβα hα1 hp1 hpq hβ'
      exact ⟨K, hK, fun F hF => by simpa only [ENNReal.ofReal_toReal hqt] using h F hF⟩
  have hUm := hU.1.measurableSet
  obtain ⟨x, hx⟩ := hU.2.1.nonempty
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU.1 x hx
  have hU0 : volume U ≠ 0 := ((Metric.measure_ball_pos volume x hr).trans_le
    (measure_mono hrU)).ne'
  obtain ⟨P, hP, hPoincare⟩ :=
    exists_eLpNorm_sub_const_le_fractionalSeminormOn hUm hUb hU0 hα0.le hα1 hp0
  obtain ⟨E, C, hC, hExt⟩ := exists_fractionalExtension_of_isLipschitzDomain hU hUb hα0 hα1 hp1.le
  obtain ⟨K, hK, hEmbed⟩ := hwhole
  refine ⟨K * C * (P + 1), by positivity, fun u hu => ?_⟩
  obtain ⟨c, hc⟩ := hPoincare u hu
  let v := fun x => u x - c
  obtain ⟨hEv, hEq, hbound⟩ := hExt v (hu.sub measurable_const)
  calc
    fractionalSeminormOn β q U u = fractionalSeminormOn β q U v :=
      (fractionalSeminormOn_sub_const β q U u c).symm
    _ ≤ fractionalSeminormOn β q univ (E v) :=
      fractionalSeminormOn_le_univ_of_eqOn hUm hEq
    _ ≤ ENNReal.ofReal K * (eLpNorm (E v) (ENNReal.ofReal p) volume +
          fractionalSeminormOn α (ENNReal.ofReal p) univ (E v)) := hEmbed (E v) hEv
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal C *
          (eLpNorm v (ENNReal.ofReal p) (volume.restrict U) +
            fractionalSeminormOn α (ENNReal.ofReal p) U v)) := mul_le_mul' le_rfl hbound
    _ ≤ ENNReal.ofReal (K * C * (P + 1)) * fractionalSeminormOn α (ENNReal.ofReal p) U u := by
      rw [show fractionalSeminormOn α (ENNReal.ofReal p) U v =
          fractionalSeminormOn α (ENNReal.ofReal p) U u from
        fractionalSeminormOn_sub_const α (ENNReal.ofReal p) U u c]
      rw [ENNReal.ofReal_mul (mul_nonneg hK.le hC.le), ENNReal.ofReal_mul hK.le,
        ENNReal.ofReal_add hP.le zero_le_one, ENNReal.ofReal_one]
      simp only [mul_assoc, add_mul, one_mul]
      simpa only [mul_assoc] using mul_le_mul' (le_refl (ENNReal.ofReal K))
        (mul_le_mul' (le_refl (ENNReal.ofReal C))
          (add_le_add hc (le_refl (fractionalSeminormOn α (ENNReal.ofReal p) U u))))

end QSH
