import QuantitativeStochasticHomogenization.Ch06.Sec03.Lemma614StepTwo
import QuantitativeStochasticHomogenization.Ch06.Sec03.LayerGeometry

/-!
# Lemma 6.14 from its Step 1

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 6.3, Lemma 6.14 (6.50).

`lemma_6_14_of_step_one` derives `lemma_6_14_statement` from Step 1 for continuous functions
(`lemma_6_14_step_one_continuous_statement`, the trace bound and the coarea inequality, taken as a
hypothesis). The proof is that of the book, with the choices of the exponents made explicit:

* `exists_volume_thickening_frontier_le_one`: `|∂U + B_r| ≤ C r` for all `r ∈ (0, 1]`;
* `exists_eLpNorm_thickening_frontier_le_mul`: Hölder's inequality `L^p → L^q` on `∂U + B_r`
  with the volume bound, the `r^{1/q - 1/p}` of the first line of Step 1;
* `lemma_6_14_of_step_one`: for `p = ∞` Hölder's inequality alone gives `r^{1/q}`. For `p < ∞`
  and `r` at most the threshold of `exists_eLpNorm_thickening_frontier_le_of_step_one`, the exponent
  there is `β' ∈ (1/p, 1]` with `β' ≥ α` and `β' ≤ 1/q + α - β` (the book's `σ = β' - 1/p`, capped
  so that `β' ≤ 1`, which only improves the power of `r ≤ 1`), and the power of `r` is
  `1/q - 1/p + (α + 1/p - β') ≥ β`; for larger `r` the norm on `∂U + B_1` is bounded by `‖f‖_p`.
-/

open MeasureTheory Set

open scoped ENNReal NNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The layer volume for all `r ≤ 1`**: `|∂U + B_r| ≤ C r` for `r ∈ (0, 1]`. -/
theorem exists_volume_thickening_frontier_le_one [NeZero d] {U : Set (Vec d)}
    (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      volume (Metric.thickening r (frontier U)) ≤ ENNReal.ofReal (C * r) := by
  obtain ⟨r₀, C₀, hr₀, hC₀, h⟩ := exists_volume_thickening_frontier_le hU hUb
  have hfb : Bornology.IsBounded (frontier U) := hUb.closure.subset frontier_subset_closure
  have hfin : volume (Metric.thickening 1 (frontier U)) ≠ ⊤ := hfb.thickening.measure_lt_top.ne
  set V : ℝ := (volume (Metric.thickening 1 (frontier U))).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨C₀ + V / r₀, by positivity, fun r hr hr1 => ?_⟩
  by_cases hrr : r ≤ r₀
  · refine (h r hr hrr).trans (ENNReal.ofReal_le_ofReal ?_)
    have : 0 ≤ V / r₀ * r := by positivity
    nlinarith
  · replace hrr := not_le.1 hrr
    calc volume (Metric.thickening r (frontier U))
        ≤ volume (Metric.thickening 1 (frontier U)) :=
          measure_mono (Metric.thickening_mono hr1 _)
      _ = ENNReal.ofReal V := (ENNReal.ofReal_toReal hfin).symm
      _ ≤ ENNReal.ofReal ((C₀ + V / r₀) * r) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : V ≤ V / r₀ * r := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hr₀]
            exact mul_le_mul_of_nonneg_left hrr.le hV0
          have : 0 ≤ C₀ * r := by positivity
          nlinarith

/-- **Hölder's inequality on the boundary layer**: for `1 ≤ q ≤ p` and a layer volume bound
`|∂U + B_r| ≤ C r`, `‖f‖_{L^q(∂U + B_r)} ≤ (C r)^{1/q - 1/p} ‖f‖_{L^p(∂U + B_r)}`. -/
theorem exists_eLpNorm_thickening_frontier_le_mul {U : Set (Vec d)} {C r : ℝ} {p q : ℝ≥0∞}
    (hq : 1 ≤ q) (hqp : q ≤ p)
    (hvol : volume (Metric.thickening r (frontier U)) ≤ ENNReal.ofReal (C * r))
    (hCr : 0 ≤ C * r) {f : Vec d → ℝ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f q (volume.restrict (Metric.thickening r (frontier U))) ≤
      eLpNorm f p (volume.restrict (Metric.thickening r (frontier U))) *
        ENNReal.ofReal ((C * r) ^ (1 / q.toReal - 1 / p.toReal)) := by
  have hs := one_div_toReal_sub_nonneg hq hqp
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := volume.restrict (Metric.thickening r (frontier U))) hqp
    (hf.mono_measure Measure.restrict_le_self)
  rw [Measure.restrict_apply_univ] at h
  refine h.trans (mul_le_mul' le_rfl ?_)
  rw [← ENNReal.ofReal_rpow_of_nonneg hCr hs]
  exact ENNReal.rpow_le_rpow hvol hs

/-- **Lemma 6.14** (6.50), from Step 1 for continuous functions. -/
theorem lemma_6_14_of_step_one (h1 : lemma_6_14_step_one_continuous_statement) :
    lemma_6_14_statement := by
  intro d U hU hUb α β p q hα hα1 hp hq hqp hβ hβq hβlt
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hfr : frontier U = ∅ :=
      Subsingleton.set_cases (p := fun s : Set (Vec 0) => frontier s = ∅) (by simp) (by simp) U
    refine ⟨1, one_pos, fun f Df _ _ r _ _ => ?_⟩
    rw [hfr, Metric.thickening_empty, Measure.restrict_empty, eLpNorm_measure_zero]
    exact zero_le
  have : NeZero d := ⟨hd.ne'⟩
  have hqt : q ≠ ⊤ := by
    rintro rfl
    simp at hβq
    linarith
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqt
  have hs := one_div_toReal_sub_nonneg hq hqp
  obtain ⟨Cv, hCv, hvol⟩ := exists_volume_thickening_frontier_le_one hU hUb
  -- Hölder on the layer `∂U + B_r`
  have hHolder : ∀ f : Vec d → ℝ, MemLp f p volume → ∀ r : ℝ, 0 < r → r ≤ 1 →
      eLpNorm f q (volume.restrict (Metric.thickening r (frontier U))) ≤
        eLpNorm f p volume * ENNReal.ofReal ((Cv * r) ^ (1 / q.toReal - 1 / p.toReal)) := by
    intro f hf r hr hr1
    exact (exists_eLpNorm_thickening_frontier_le_mul hq hqp (hvol r hr hr1)
      (by positivity) hf.aestronglyMeasurable).trans
        (mul_le_mul' (eLpNorm_mono_measure f Measure.restrict_le_self) le_rfl)
  rcases eq_or_ne p ⊤ with rfl | hpt
  · -- `p = ∞`: Hölder's inequality gives `r^{1/q}`
    have hβs : β ≤ 1 / q.toReal - 1 / (⊤ : ℝ≥0∞).toReal := by simpa using hβq
    refine ⟨Cv ^ (1 / q.toReal - 1 / (⊤ : ℝ≥0∞).toReal), by positivity,
      fun f Df hf _ r hr hr1 => ?_⟩
    refine (hHolder f hf r hr hr1).trans ?_
    rw [mul_comm]
    refine mul_le_mul' ?_ le_self_add
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow hCv.le hr.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hr1 hβs) (by positivity)
  · -- `p < ∞`
    have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hpt
    have hp1 : 1 < p.toReal := by
      simpa using ENNReal.toReal_strict_mono hpt hp
    have h1p : 1 / p.toReal < 1 := (div_lt_one hp0).2 hp1
    have hlt : β < 1 / q.toReal - 1 / p.toReal + α := hβlt
    -- the exponent `β'` of Step 2
    set m : ℝ := min 1 (1 / q.toReal + α - β) with hm
    have hm1 : 1 / p.toReal < m := lt_min h1p (by linarith)
    have hαm : α ≤ m := le_min hα1 (by linarith)
    set β' : ℝ := max α ((1 / p.toReal + m) / 2) with hβ'
    have hβ'α : α ≤ β' := le_max_left _ _
    have hβ'm : β' ≤ m := max_le hαm (by linarith)
    have hβ'1 : β' ≤ 1 := hβ'm.trans (min_le_left _ _)
    have hβ'q : β' ≤ 1 / q.toReal + α - β := hβ'm.trans (min_le_right _ _)
    have hβ'p : 1 / p.toReal < β' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    obtain ⟨t₀, Ce, ht₀, ht₀1, hCe, H⟩ :=
      exists_eLpNorm_thickening_frontier_le_of_step_one h1 hd hU hUb hα hβ'α hβ'1 hp hpt hβ'p
    set s : ℝ := 1 / q.toReal - 1 / p.toReal with hs_def
    have hβe : β ≤ (α + 1 / p.toReal - β') + s := by
      rw [hs_def]
      linarith
    refine ⟨Ce * Cv ^ s + Cv ^ s / t₀ ^ β, by positivity, fun f Df hf hDf r hr hr1 => ?_⟩
    set N : ℝ≥0∞ := eLpNorm f p volume + sobolevSeminorm α p Set.univ f Df with hN
    have hEN : eLpNorm f p volume ≤ N := le_self_add
    by_cases hrt : r ≤ t₀
    · -- small `r`: Step 2
      obtain ⟨-, -⟩ : True ∧ True := ⟨trivial, trivial⟩
      calc eLpNorm f q (volume.restrict (Metric.thickening r (frontier U)))
          ≤ eLpNorm f p (volume.restrict (Metric.thickening r (frontier U))) *
              ENNReal.ofReal ((Cv * r) ^ s) :=
            exists_eLpNorm_thickening_frontier_le_mul hq hqp (hvol r hr hr1) (by positivity)
              hf.aestronglyMeasurable
        _ ≤ ENNReal.ofReal (Ce * r ^ (α + 1 / p.toReal - β')) * N *
              ENNReal.ofReal ((Cv * r) ^ s) :=
            mul_le_mul' (H f Df hf hDf r hr hrt) le_rfl
        _ = ENNReal.ofReal (Ce * Cv ^ s * (r ^ (α + 1 / p.toReal - β') * r ^ s)) * N := by
            rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hCv.le hr.le]
            congr 2
            ring
        _ ≤ ENNReal.ofReal ((Ce * Cv ^ s + Cv ^ s / t₀ ^ β) * r ^ β) * N := by
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            rw [← Real.rpow_add hr]
            have h1 : r ^ ((α + 1 / p.toReal - β') + s) ≤ r ^ β :=
              Real.rpow_le_rpow_of_exponent_ge hr hr1 hβe
            have h2 : 0 ≤ Cv ^ s / t₀ ^ β * r ^ β := by positivity
            nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ Ce * Cv ^ s)]
    · -- large `r`: the norm on `∂U + B_1`
      replace hrt := not_le.1 hrt
      calc eLpNorm f q (volume.restrict (Metric.thickening r (frontier U)))
          ≤ eLpNorm f p volume * ENNReal.ofReal ((Cv * r) ^ s) := hHolder f hf r hr hr1
        _ ≤ N * ENNReal.ofReal (Cv ^ s) := by
            refine mul_le_mul' hEN (ENNReal.ofReal_le_ofReal ?_)
            exact Real.rpow_le_rpow (by positivity) (by nlinarith) hs
        _ ≤ N * ENNReal.ofReal (Cv ^ s / t₀ ^ β * r ^ β) := by
            refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht₀.le hrt.le hβ.le) (by positivity)
        _ ≤ ENNReal.ofReal ((Ce * Cv ^ s + Cv ^ s / t₀ ^ β) * r ^ β) * N := by
            rw [mul_comm]
            refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
            have : 0 ≤ Ce * Cv ^ s * r ^ β := by positivity
            nlinarith

end QSH
