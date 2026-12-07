import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41StationaryCorrector
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Oscillation
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Interpolation
import QuantitativeStochasticHomogenization.Ch06.Sec01.GaussianLatticeCellIntegration
import QuantitativeStochasticHomogenization.Ch06.Sec01.StochasticSeries
import QuantitativeStochasticHomogenization.Ch04.Sec01.J1HeatGram
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma417
import QuantitativeStochasticHomogenization.Ch04.Sec03.PeriodicAverages
import QuantitativeStochasticHomogenization.Ch04.Sec05.GaussianMasses
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarseFluxDefectMeasurability
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarsenedCoefficientEstimatesCorrected
import QuantitativeStochasticHomogenization.Ch01.Sec04.Proposition110
import QuantitativeStochasticHomogenization.Ch03.Sec04.CubeOscillationPairing

/-!
# Theorem 4.1, (4.5): the bound on the unit cell at scale one

The local estimate behind (4.5) in `d ≥ 3` (proof of Theorem 4.1, Step 2, at `R = 1`):
`‖φ_e - (φ_e ∗ Φ_1)(0)‖_{L²(□₀)} ≤ O_{2+δ}(C)`, by (4.131)-(4.134) with no large scales.

* (4.131): Lemma 4.19 at `R = σ = 1` (`lemma_4_19`).
* The first term: (4.133) (`HeatCalculusData.lintegral_first_le`), the bound
  `|∫ Φ_{x,1} ∇φ_e| ≤ O_{2+ε}(C)` at every centre from (3.87)
  (`osBound_integral_heatKernel_corrector_grad`), and Lemma A.4 (`osBound_integral`).
* The small scales: (4.134) (`HeatCalculusData.lintegral_small_le`, `lintegral_expMask_mul_le`),
  `∫ Φ_{x,1} |∇φ_e|² ≤ O_{1+ε/2}(C)` at every centre from (3.87) on the unit lattice cells
  (`exists_corrector_grad_lattice_cell_tail`) and the Gaussian cell weights, and Lemma A.4 at an
  exponent at least one.
* `Ψ_1 ≥ e^{-√d}` on `□₀`.

Then `theorem_4_1_stationaryCorrector` follows from
`theorem_4_1_stationaryCorrector_of_localBound`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- `1 ≤ e^{√d} Ψ_1(x)` on the unit cell `□₀`. -/
theorem one_le_exp_mul_expMask_unitCell {x : Vec d} (hx : x ∈ unitCell d) :
    1 ≤ Real.exp (Real.sqrt d) * expMask d 1 x := by
  have hcoord (i : Fin d) : |x i| ≤ 1 := by
    have hi : x i ∈ Set.Ico (-(1 : ℝ) / 2) (1 / 2) := hx i (Set.mem_univ i)
    exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have h := euclideanNorm_le_sqrt_mul_of_abs_le hcoord
  rw [mul_one] at h
  unfold expMask
  rw [Real.one_rpow, one_mul, div_one, ← Real.exp_add]
  exact Real.one_le_exp (by linarith)

/-- **(4.131)-(4.134) at `R = 1` for a fixed field**: there is `K` such that for every potential
`φ` with measurable weak gradient `g` satisfying the hypotheses of the heat calculus, with
`c = (φ ∗ Φ_1)(0)`, `∫_{□₀} |φ - c|² ≤ K (Y₁ + Y₂)`, where
`Y₁ = ∫∫ Ψ_1(y)|y|²|∇φ ∗ Φ_1(τy)|²` and `Y₂ = ∫ Ψ_1(x) ∫ Φ_{x,1} |g|²`, provided these integrands
are integrable. -/
theorem exists_unitCell_oscillation_le :
    ∃ K : ℝ, 0 < K ∧ ∀ (φ : Vec d → ℝ) (g : Vec d → Vec d),
      HeatCalculusData φ g → Measurable g →
      (∀ x, Integrable (fun y => heatKernel x 1 y * euclideanSq (g y))) →
      Integrable (firstIntegrand 1 g) (firstMeasure d) →
      Integrable (fun x => expMask d 1 x * ∫ y, heatKernel x 1 y * euclideanSq (g y)) →
      ∫ x in unitCell d, (φ x - ∫ y, heatKernel 0 1 y * φ y) ^ 2 ≤
        K * ((∫ p, firstIntegrand 1 g p ∂firstMeasure d) +
          ∫ x, expMask d 1 x * ∫ y, heatKernel x 1 y * euclideanSq (g y)) := by
  obtain ⟨CP, hCP, hL⟩ := lemma_4_19 (d := d)
  set CJ : ℝ := 2 ^ ((d : ℝ) / 2) * Real.exp 2 with hCJ
  set κ : ℝ := expHeatMass d with hκ
  have hCJ0 : 0 < CJ := by positivity
  have hκ0 : 0 < κ := expHeatMass_pos
  have hκi : 0 ≤ κ⁻¹ := (inv_pos.mpr hκ0).le
  set A : ℝ := Real.exp (Real.sqrt d) * CP with hA
  set B : ℝ := CJ * κ⁻¹ with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 ≤ B := mul_nonneg hCJ0.le hκi
  refine ⟨A * (1 + B), mul_pos hA0 (by linarith), ?_⟩
  intro φ g H hgm hZ h1 h2
  set c : ℝ := ∫ y, heatKernel 0 1 y * φ y with hc
  have Hf := H.sub_const c
  set Y₁ : ℝ := ∫ p, firstIntegrand 1 g p ∂firstMeasure d with hY₁
  set Y₂ : ℝ := ∫ x, expMask d 1 x * ∫ y, heatKernel x 1 y * euclideanSq (g y) with hY₂
  have hZ0 : ∀ x, 0 ≤ ∫ y, heatKernel x 1 y * euclideanSq (g y) := fun x =>
    integral_nonneg fun y => mul_nonneg (heatKernel_nonneg x 1 y) (euclideanSq_nonneg _)
  have hF0 : ∀ p, 0 ≤ firstIntegrand 1 g p := fun p => by
    unfold firstIntegrand
    have := (expMask_pos one_pos p.1).le
    positivity
  have hS0 : ∀ x, 0 ≤ expMask d 1 x * ∫ y, heatKernel x 1 y * euclideanSq (g y) := fun x =>
    mul_nonneg (expMask_pos one_pos x).le (hZ0 x)
  have hY₁0 : 0 ≤ Y₁ := integral_nonneg hF0
  have hY₂0 : 0 ≤ Y₂ := integral_nonneg hS0
  -- (4.131): Lemma 4.19 at `R = σ = 1`
  have hL' := hL 1 1 one_pos one_pos le_rfl (fun y => φ y - c) Hf.aestronglyMeasurable
    (Hf.lintegral_expMask_lt_top 1 one_pos)
  rw [show ((1 : ℝ) * 1) ^ 2 = 1 by norm_num] at hL'
  -- the first term
  have hT1 := H.lintegral_first_le hgm one_pos
  rw [one_pow] at hT1
  have hT1' := hT1.trans_eq
    (ofReal_integral_eq_lintegral_ofReal h1 (Eventually.of_forall hF0)).symm
  -- the small scales
  have hGm : Measurable (fun y => euclideanSq (g y)) := by
    unfold euclideanSq dot
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp hgm).mul ((measurable_pi_apply i).comp hgm)
  have hk : ∫⁻ y, ENNReal.ofReal (expMask d 1 y * euclideanSq (g y)) ≤
      ENNReal.ofReal κ⁻¹ * ENNReal.ofReal Y₂ := by
    refine (lintegral_expMask_mul_le le_rfl hGm).trans (mul_le_mul' le_rfl ?_)
    rw [hY₂, ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall hS0)]
    refine lintegral_mono fun x => le_of_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hZ x) (Eventually.of_forall fun y =>
      mul_nonneg (heatKernel_nonneg x 1 y) (euclideanSq_nonneg _)),
      ← ENNReal.ofReal_mul (expMask_pos one_pos x).le]
  have hT2 := (H.lintegral_small_le le_rfl c).trans (mul_le_mul' le_rfl hk)
  -- (4.135) at `R = 1`
  set M : ℝ := CP * Y₁ + CP * (CJ * (κ⁻¹ * Y₂)) with hM
  have hM1 : 0 ≤ CP * Y₁ := mul_nonneg hCP.le hY₁0
  have hM2 : 0 ≤ CP * (CJ * (κ⁻¹ * Y₂)) :=
    mul_nonneg hCP.le (mul_nonneg hCJ0.le (mul_nonneg hκi hY₂0))
  have hM0 : 0 ≤ M := add_nonneg hM1 hM2
  have hΨ : ∫⁻ y, ENNReal.ofReal (expMask d 1 y * (φ y - c) ^ 2) ≤ ENNReal.ofReal M := by
    refine hL'.trans ?_
    rw [hM, ENNReal.ofReal_add hM1 hM2, ENNReal.ofReal_mul hCP.le, ENNReal.ofReal_mul hCP.le,
      ENNReal.ofReal_mul hCJ0.le, ENNReal.ofReal_mul hκi]
    exact add_le_add (mul_le_mul' le_rfl hT1') (mul_le_mul' le_rfl hT2)
  -- `Ψ_1 ≥ e^{-√d}` on `□₀`
  have hU : MeasurableSet (unitCell d) := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hE0 : 0 ≤ Real.exp (Real.sqrt d) := (Real.exp_pos _).le
  have hcell : ∫ x in unitCell d, (φ x - c) ^ 2 ≤ Real.exp (Real.sqrt d) * M := by
    have hm : AEStronglyMeasurable (fun x => (φ x - c) ^ 2) (volume.restrict (unitCell d)) :=
      ((continuous_pow 2).comp_aestronglyMeasurable Hf.aestronglyMeasurable).restrict
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _) hm]
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hE0 hM0) ?_
    calc ∫⁻ x in unitCell d, ENNReal.ofReal ((φ x - c) ^ 2)
        ≤ ∫⁻ x in unitCell d, ENNReal.ofReal
            (Real.exp (Real.sqrt d) * (expMask d 1 x * (φ x - c) ^ 2)) := by
          refine setLIntegral_mono' hU fun x hx => ENNReal.ofReal_le_ofReal ?_
          have h3 := one_le_exp_mul_expMask_unitCell hx
          have h4 := sq_nonneg (φ x - c)
          nlinarith [mul_le_mul_of_nonneg_right h3 h4]
      _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (Real.sqrt d) * (expMask d 1 x * (φ x - c) ^ 2)) :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (Real.exp (Real.sqrt d)) *
            ∫⁻ x, ENNReal.ofReal (expMask d 1 x * (φ x - c) ^ 2) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun x => ?_
          rw [ENNReal.ofReal_mul hE0]
      _ ≤ ENNReal.ofReal (Real.exp (Real.sqrt d)) * ENNReal.ofReal M := by gcongr
      _ = _ := (ENNReal.ofReal_mul hE0).symm
  have hfin : Real.exp (Real.sqrt d) * M ≤ A * (1 + B) * (Y₁ + Y₂) := by
    have key : A * (1 + B) * (Y₁ + Y₂) - Real.exp (Real.sqrt d) * M =
        A * Y₂ + A * B * Y₁ := by
      rw [hM, hA, hB]
      ring
    have := mul_nonneg hA0.le hY₂0
    have := mul_nonneg (mul_nonneg hA0.le hB0) hY₁0
    linarith
  exact hcell.trans hfin

/-- **The local bound at scale one** (proof of Theorem 4.1, Step 2, (4.131)-(4.134) at `R = 1`),
`d ≥ 3`: `‖φ_e - (φ_e ∗ Φ_1)(0)‖_{L²(□₀)} ≤ O_{2+δ}(C)` for every admissible law, every `S` and
every `e ∈ B₁`, with `δ, C` depending only on `(d, Λ)`. -/
theorem theorem_4_1_localBoundAtOne (hd : 3 ≤ d) (hΛ : 1 < Λ) : Theorem41LocalBoundAtOne d Λ := by
  obtain ⟨ε₁, C₁, hε₁, hC₁, hgrad⟩ :=
    osBound_integral_heatKernel_corrector_grad d (by omega) Λ hΛ
  obtain ⟨ε₂, C₂, hε₂, hC₂, htail⟩ := exists_corrector_grad_lattice_cell_tail d (by omega) Λ hΛ
  obtain ⟨K, hK, hdet⟩ := exists_unitCell_oscillation_le (d := d)
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε₁ ∧ δ ≤ ε₂ :=
    ⟨min ε₁ ε₂, lt_min hε₁ hε₂, min_le_left _ _, min_le_right _ _⟩
  have he1 : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hκ₀ : 0 < (2 * Real.exp 1 - 1) ^ (2 + δ)⁻¹ := Real.rpow_pos_of_pos he1 _
  have hSb := gaussianLatticeCellSumBound_pos d
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  refine ⟨δ, Real.sqrt K * ((2 * Real.exp 1 - 1) ^ (2 + δ)⁻¹ * Real.sqrt (oscMass d * C₁ ^ 2)) +
    Real.sqrt K * ((2 * Real.exp 1 - 1) ^ (2 + δ)⁻¹ *
      Real.sqrt (oscMass d * (gaussianLatticeCellSumBound d * C₂ ^ 2))), hδ0,
    add_pos (mul_pos hsK (mul_pos hκ₀ (Real.sqrt_pos.mpr (mul_pos oscMass_pos (pow_pos hC₁ 2)))))
      (mul_pos hsK (mul_pos hκ₀ (Real.sqrt_pos.mpr
        (mul_pos oscMass_pos (mul_pos hSb (pow_pos hC₂ 2)))))), ?_⟩
  intro P hP S e he
  have := hP.1
  set φ := S.corrector e with hφ
  have hgradm : ∀ {α : Type} [MeasurableSpace α] {A : α → CoefficientField d Λ}, Measurable A →
      Measurable (Function.uncurry fun (p : α) (z : Vec d) => φ.grad (A p) z) := fun hA =>
    φ.measurable_grad.comp ((hA.comp measurable_fst).prodMk measurable_snd)
  /- the first term -/
  have hX₁m : Measurable (Function.uncurry fun (p : Vec d × ℝ) (a : CoefficientField d Λ) =>
      firstIntegrand 1 (φ.grad a) p) := by
    have hA : Measurable (fun q : (Vec d × ℝ) × CoefficientField d Λ =>
        ∫ z, heatKernel (q.1.2 • q.1.1 + (1 - q.1.2) • (0 : Vec d)) 1 z • φ.grad q.2 z) :=
      measurable_integral_heatKernel_smul
        (G := fun (q : (Vec d × ℝ) × CoefficientField d Λ) z => φ.grad q.2 z)
        (hgradm measurable_snd)
        (X := fun q : (Vec d × ℝ) × CoefficientField d Λ =>
          q.1.2 • q.1.1 + (1 - q.1.2) • (0 : Vec d))
        (by fun_prop) measurable_const
    have hE : Measurable (fun q : (Vec d × ℝ) × CoefficientField d Λ => expMask d 1 q.1.1) :=
      (continuous_expMask 1).measurable.comp (measurable_fst.comp measurable_fst)
    have hN : Measurable (fun q : (Vec d × ℝ) × CoefficientField d Λ => euclideanNorm q.1.1) :=
      measurable_euclideanNorm.comp (measurable_fst.comp measurable_fst)
    have hAN : Measurable (fun q : (Vec d × ℝ) × CoefficientField d Λ => euclideanNorm
        (∫ z, heatKernel (q.1.2 • q.1.1 + (1 - q.1.2) • (0 : Vec d)) 1 z • φ.grad q.2 z)) :=
      measurable_euclideanNorm.comp hA
    show Measurable fun q : (Vec d × ℝ) × CoefficientField d Λ => expMask d 1 q.1.1 *
      euclideanNorm q.1.1 ^ 2 * euclideanNorm
        (∫ z, heatKernel (q.1.2 • q.1.1 + (1 - q.1.2) • (0 : Vec d)) 1 z • φ.grad q.2 z) ^ 2
    exact (hE.mul (hN.pow_const 2)).mul (hAN.pow_const 2)
  have hX₁ : ∀ p : Vec d × ℝ, OsBound P (fun a => firstIntegrand 1 (φ.grad a) p)
      ((2 + ε₁) / 2) (oscWeight d 1 p.1 * C₁ ^ 2) := by
    intro p
    have h1 := ((hgrad P hP e he.le φ (p.2 • p.1 + (1 - p.2) • (0 : Vec d)) 1
      le_rfl).sq fun a => euclideanNorm_nonneg _).const_mul
      (oscWeight_pos one_pos p.1)
    have hmeas : Measurable (fun a => firstIntegrand 1 (φ.grad a) p) := hX₁m.of_uncurry_left
    refine h1.of_le hmeas fun a => ?_
    have h := expMask_mul_sq_le_oscWeight (d := d) one_pos p.1
    rw [one_pow, one_mul] at h
    exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])
  have hθ₁i : Integrable (fun p : Vec d × ℝ => oscWeight d 1 p.1 * C₁ ^ 2) (firstMeasure d) :=
    ((integrable_oscWeight one_pos).mul_const (C₁ ^ 2)).comp_fst _
  have hθ₁ : ∫ p, oscWeight d 1 p.1 * C₁ ^ 2 ∂firstMeasure d = oscMass d * C₁ ^ 2 := by
    have hν : (volume.restrict (Ioc (0 : ℝ) 1)).real univ = 1 := by
      simp [measureReal_def, Real.volume_Ioc]
    rw [firstMeasure, integral_prod _ hθ₁i]
    simp_rw [integral_const, hν, one_smul]
    rw [integral_mul_const, integral_oscWeight one_pos]
  have hs₁ : 1 ≤ (2 + ε₁) / 2 := by linarith
  obtain ⟨hI₁, hY₁⟩ := osBound_integral (P := P) (μ := firstMeasure d)
    (θ := fun p => oscWeight d 1 p.1 * C₁ ^ 2) hs₁ hX₁m
    (fun p a => by
      unfold firstIntegrand
      have := (expMask_pos one_pos p.1).le
      positivity)
    ((((continuous_oscWeight 1).comp continuous_fst).mul continuous_const).measurable) hθ₁i
    (lt_of_lt_of_eq (mul_pos oscMass_pos (pow_pos hC₁ 2)) hθ₁.symm) hX₁
  rw [hθ₁] at hY₁
  /- the small scales, from (3.87) on the unit lattice cells -/
  obtain ⟨W, hW0, hW, hcell⟩ := htail P hP
  let i₀ : Fin d := ⟨0, by omega⟩
  let ce : ℝ := euclideanNorm e
  have hce0 : 0 ≤ ce := Real.sqrt_nonneg _
  have hce1 : ce ≤ 1 := he.le
  obtain ⟨ê, hê, hdecomp⟩ : ∃ ê : Vec d, euclideanNorm ê = 1 ∧ e = ce • ê := by
    by_cases he0 : e = 0
    · refine ⟨unitVector i₀, ?_, ?_⟩
      · change Real.sqrt (dotProduct (Pi.single i₀ (1 : ℝ)) (Pi.single i₀ 1)) = 1
        rw [single_dotProduct, Pi.single_eq_same, one_mul, Real.sqrt_one]
      · have : ce = 0 := by simp [ce, he0, euclideanNorm, euclideanSq, dot]
        rw [this, zero_smul, he0]
    · have hcpos : 0 < ce := by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 he0
        refine Real.sqrt_pos.2 ?_
        have h : 0 < e i * e i := mul_self_pos.2 hi
        exact lt_of_lt_of_le h (Finset.single_le_sum (f := fun j => e j * e j)
          (fun j _ => mul_self_nonneg (e j)) (Finset.mem_univ i))
      refine ⟨ce⁻¹ • e, ?_, ?_⟩
      · rw [euclideanNorm_smul_abs, abs_of_pos (inv_pos.2 hcpos)]
        exact inv_mul_cancel₀ hcpos.ne'
      · rw [smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
  let ψ := S.linearize.corrector ê
  have hlin : ∀ a y, (S.linearize.corrector e).grad a y = ce • ψ.grad a y := by
    intro a y
    rw [HomogenizationData.linearize_grad, HomogenizationData.linearize_grad, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, show e i = ce * ê i from congrFun hdecomp i]
  have hs₂ : 1 ≤ (2 + ε₂) / 2 := by linarith
  have hEm : Measurable (Function.uncurry fun (q : Vec d × CoefficientField d Λ) (y : Vec d) =>
      euclideanSq (φ.grad q.2 y)) := by
    have h : Measurable (fun w : (Vec d × CoefficientField d Λ) × Vec d => φ.grad w.1.2 w.2) :=
      hgradm (α := Vec d × CoefficientField d Λ) measurable_snd
    show Measurable fun w : (Vec d × CoefficientField d Λ) × Vec d =>
      euclideanSq (φ.grad w.1.2 w.2)
    unfold euclideanSq dot
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp h).mul ((measurable_pi_apply i).comp h)
  have hZm : Measurable (Function.uncurry fun (x : Vec d) (a : CoefficientField d Λ) =>
      ∫ y, heatKernel x 1 y * euclideanSq (φ.grad a y)) :=
    measurable_integral_heatKernel_mul
      (F := fun (q : Vec d × CoefficientField d Λ) y => euclideanSq (φ.grad q.2 y)) hEm
      measurable_fst measurable_const
  have hZ : ∀ x : Vec d, OsBound P (fun a => ∫ y, heatKernel x 1 y * euclideanSq (φ.grad a y))
      ((2 + ε₂) / 2) (gaussianLatticeCellSumBound d * C₂ ^ 2) := by
    intro x
    have hwpos (z : LatticeIndex d) : 0 < gaussianLatticeCellWeight x 1 z := by
      unfold gaussianLatticeCellWeight
      exact mul_pos (gaussianLatticeCellFactor_pos d)
        (heatKernel_pos x (show (0 : ℝ) < 2 * 1 by norm_num) (latticeShift z))
    have hscales : Summable (fun z => gaussianLatticeCellWeight x 1 z * C₂ ^ 2) :=
      (summable_gaussianLatticeCellWeight x one_pos).mul_right _
    have hscalespos : 0 < ∑' z, gaussianLatticeCellWeight x 1 z * C₂ ^ 2 :=
      hscales.tsum_pos (fun z => (mul_pos (hwpos z) (pow_pos hC₂ 2)).le) 0
        (mul_pos (hwpos 0) (pow_pos hC₂ 2))
    have hseries := osBound_tsum_of_summable_scale (P := P)
      (X := fun z a => gaussianLatticeCellWeight x 1 z * W (translate (latticeShift z) a) ^ 2)
      (θ := fun z => gaussianLatticeCellWeight x 1 z * C₂ ^ 2) hs₂
      (fun z a => mul_nonneg (hwpos z).le (sq_nonneg _)) hscales hscalespos
      (fun z => ((hW z).sq fun a => hW0 _).const_mul (hwpos z))
    have hpoint : ∀ᵐ a ∂P,
        Integrable (fun y => heatKernel x 1 y * euclideanSq (ψ.grad a y)) ∧
        (∫ y, heatKernel x 1 y * euclideanSq (ψ.grad a y)) ≤
          ∑' z, gaussianLatticeCellWeight x 1 z * W (translate (latticeShift z) a) ^ 2 := by
      filter_upwards [hseries.1, hcell ê hê ψ] with a ha hc
      have hgm : Measurable (ψ.grad a) :=
        ψ.measurable_grad.comp (measurable_const.prodMk measurable_id)
      have hsqm : Measurable (fun y => euclideanSq (ψ.grad a y)) := by
        unfold euclideanSq dot
        exact Finset.measurable_sum _ fun i _ =>
          ((measurable_pi_apply i).comp hgm).mul ((measurable_pi_apply i).comp hgm)
      refine integrable_heatKernel_mul_and_integral_le_tsum x le_rfl hsqm
        (fun y => euclideanSq_nonneg _) (fun z => W (translate (latticeShift z) a) ^ 2)
        (fun z => sq_nonneg _) (fun z => (hc z).1) (fun z => ?_) ha
      have hI0 : 0 ≤ ∫ y in latticeCell 1 z, euclideanSq (ψ.grad a y) :=
        integral_nonneg fun y => euclideanSq_nonneg _
      rw [← Real.sq_sqrt hI0]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hc z).2 2
    have hfinal : ∀ᵐ a ∂P, (∫ y, heatKernel x 1 y * euclideanSq (φ.grad a y)) ≤
        ∑' z, gaussianLatticeCellWeight x 1 z * W (translate (latticeShift z) a) ^ 2 := by
      filter_upwards [hpoint, Corrector.ae_grad_eq (by omega) hΛ.le hP φ
        (S.linearize.corrector e)] with a ha hgrad'
      refine (integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg
        (heatKernel_nonneg _ _ _) (euclideanSq_nonneg _)) ha.1 ?_).trans ha.2
      filter_upwards [hgrad'] with y hy
      refine mul_le_mul_of_nonneg_left ?_ (heatKernel_nonneg _ _ _)
      rw [hy, hlin, euclideanSq_smul_eq_sq_mul]
      have h1 : ce ^ 2 ≤ 1 := by nlinarith
      exact mul_le_of_le_one_left (euclideanSq_nonneg _) h1
    refine (hseries.2.of_le_ae hZm.of_uncurry_left hfinal).mono_scale ?_
    calc (∑' z, gaussianLatticeCellWeight x 1 z * C₂ ^ 2) =
          (∑' z, gaussianLatticeCellWeight x 1 z) * C₂ ^ 2 := by rw [tsum_mul_right]
      _ ≤ gaussianLatticeCellSumBound d * C₂ ^ 2 :=
          mul_le_mul_of_nonneg_right (tsum_gaussianLatticeCellWeight_le x le_rfl) (sq_nonneg _)
  have hX₂m : Measurable (Function.uncurry fun (x : Vec d) (a : CoefficientField d Λ) =>
      expMask d 1 x * ∫ y, heatKernel x 1 y * euclideanSq (φ.grad a y)) := by
    have hE : Measurable (fun q : Vec d × CoefficientField d Λ => expMask d 1 q.1) :=
      (continuous_expMask 1).measurable.comp measurable_fst
    have hZ' : Measurable (fun q : Vec d × CoefficientField d Λ =>
        ∫ y, heatKernel q.1 1 y * euclideanSq (φ.grad q.2 y)) := hZm
    show Measurable fun q : Vec d × CoefficientField d Λ =>
      expMask d 1 q.1 * ∫ y, heatKernel q.1 1 y * euclideanSq (φ.grad q.2 y)
    exact hE.mul hZ'
  have hX₂ : ∀ x : Vec d, OsBound P (fun a => expMask d 1 x *
      ∫ y, heatKernel x 1 y * euclideanSq (φ.grad a y)) ((2 + ε₂) / 2)
      (oscWeight d 1 x * (gaussianLatticeCellSumBound d * C₂ ^ 2)) := by
    intro x
    refine ((hZ x).const_mul (oscWeight_pos one_pos x)).of_le hX₂m.of_uncurry_left fun a => ?_
    exact mul_le_mul_of_nonneg_right (expMask_le_oscWeight one_pos x)
      (integral_nonneg fun y => mul_nonneg (heatKernel_nonneg x 1 y) (euclideanSq_nonneg _))
  have hθ₂i : Integrable (fun x => oscWeight d 1 x * (gaussianLatticeCellSumBound d * C₂ ^ 2)) :=
    (integrable_oscWeight one_pos).mul_const _
  have hθ₂ : ∫ x, oscWeight d 1 x * (gaussianLatticeCellSumBound d * C₂ ^ 2) =
      oscMass d * (gaussianLatticeCellSumBound d * C₂ ^ 2) := by
    rw [integral_mul_const, integral_oscWeight one_pos]
  obtain ⟨hI₂, hY₂⟩ := osBound_integral (P := P) (μ := (volume : Measure (Vec d)))
    (θ := fun x => oscWeight d 1 x * (gaussianLatticeCellSumBound d * C₂ ^ 2)) hs₂ hX₂m
    (fun x a => mul_nonneg (expMask_pos one_pos x).le (integral_nonneg fun y =>
      mul_nonneg (heatKernel_nonneg x 1 y) (euclideanSq_nonneg _)))
    (((continuous_oscWeight 1).mul continuous_const).measurable) hθ₂i
    (lt_of_lt_of_eq (mul_pos oscMass_pos (mul_pos hSb (pow_pos hC₂ 2))) hθ₂.symm) hX₂
  rw [hθ₂] at hY₂
  /- the square roots -/
  have hY₁0 : ∀ a, 0 ≤ ∫ p, firstIntegrand 1 (φ.grad a) p ∂firstMeasure d := fun a =>
    integral_nonneg fun p => by
      unfold firstIntegrand
      have := (expMask_pos one_pos p.1).le
      positivity
  have hY₂0 : ∀ a, 0 ≤ ∫ x, expMask d 1 x * ∫ y, heatKernel x 1 y * euclideanSq (φ.grad a y) :=
    fun a => integral_nonneg fun x => mul_nonneg (expMask_pos one_pos x).le
      (integral_nonneg fun y => mul_nonneg (heatKernel_nonneg x 1 y) (euclideanSq_nonneg _))
  have hB₁ := hY₁.sqrt_of_nonneg hY₁0
  have hB₂ := hY₂.sqrt_of_nonneg hY₂0
  rw [show 2 * ((2 + ε₁) / 2) = 2 + ε₁ by ring] at hB₁
  rw [show 2 * ((2 + ε₂) / 2) = 2 + ε₂ by ring] at hB₂
  have hB₁' := (hB₁.mono_exponent (s' := 2 + δ) (by linarith) (by linarith)).const_mul hsK
  have hB₂' := (hB₂.mono_exponent (s' := 2 + δ) (by linarith) (by linarith)).const_mul hsK
  have hsum := osBound_add hB₁' hB₂' (by linarith)
  /- every centre: `∫ Φ_{x,1} |∇φ_e|² < ∞` -/
  have hZint : ∀ᵐ a ∂P, ∀ x,
      Integrable (fun y => heatKernel x 1 y * euclideanSq (φ.grad a y)) := by
    filter_upwards [ae_integrable_heatKernel_mul_euclideanSq_correctorColumn (by omega) hΛ hP S,
      ae_corrector_ae_eq_correctedField_l417 (by omega) hΛ hP S S e] with a hW' hcf
    intro x
    have hint : ∀ i : Fin d, Integrable (fun y => heatKernel x 1 y *
        euclideanSq (unitVector i + (S.corrector (unitVector i)).grad a y)) := fun i =>
      hW' i x 1 one_pos
    have hC : Integrable (fun y => heatKernel x 1 y * euclideanSq (e + φ.grad a y)) := by
      refine (integrable_heatKernel_mul_euclideanSq_correctedField S x one_pos hint e).congr ?_
      filter_upwards [hcf] with y hy
      have hy' : e + φ.grad a y = correctedField S a e y := hy
      rw [hy']
    have hK1 : Integrable (fun y => heatKernel x 1 y) := by
      simp only [heatKernel]
      exact (integrable_euclideanHeatKernel (pow_pos one_pos 2)).comp_sub_right x
    have hgm : Measurable (φ.grad a) := φ.measurable_grad.comp measurable_prodMk_left
    have hsqm : Measurable (fun y => euclideanSq (φ.grad a y)) := by
      unfold euclideanSq dot
      exact Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp hgm).mul ((measurable_pi_apply i).comp hgm)
    refine ((hC.const_mul 2).add (hK1.mul_const (2 * euclideanSq e))).mono'
      ((measurable_heatKernel_fixed x 1).mul hsqm).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    have hk := heatKernel_nonneg x 1 y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk (euclideanSq_nonneg _))]
    have h := euclideanSq_sub_le_two_mul_add (e + φ.grad a y) e
    rw [add_sub_cancel_left] at h
    show _ ≤ 2 * (heatKernel x 1 y * euclideanSq (e + φ.grad a y)) +
      heatKernel x 1 y * (2 * euclideanSq e)
    nlinarith [mul_le_mul_of_nonneg_left h hk]
  /- measurability, through the stationary potential -/
  have hGm : Measurable fun p : CoefficientField d Λ × Vec d =>
      φ.stationaryPotential p.1 p.2 := φ.measurable_stationaryPotential
  have hcm : Measurable fun a => ∫ y, heatKernel 0 1 y * φ.stationaryPotential a y :=
    measurable_integral_heatKernel_mul
      (F := fun (a : CoefficientField d Λ) (y : Vec d) => φ.stationaryPotential a y) hGm
      (X := fun _ => (0 : Vec d)) measurable_const measurable_const
  have hTm : Measurable fun a => Real.sqrt (∫ x in unitCell d,
      (φ.stationaryPotential a x - ∫ y, heatKernel 0 1 y * φ.stationaryPotential a y) ^ 2) := by
    have hm : StronglyMeasurable (Function.uncurry fun (a : CoefficientField d Λ) (x : Vec d) =>
        (φ.stationaryPotential a x - ∫ y, heatKernel 0 1 y * φ.stationaryPotential a y) ^ 2) :=
      ((hGm.sub (hcm.comp measurable_fst)).pow_const 2).stronglyMeasurable
    exact Real.continuous_sqrt.measurable.comp
      (hm.integral_prod_right (ν := volume.restrict (unitCell d))).measurable
  have hTT : ∀ᵐ a ∂P, Real.sqrt (∫ x in unitCell d, (φ.potential a x -
      ∫ y, heatKernel 0 1 y * φ.potential a y) ^ 2) = Real.sqrt (∫ x in unitCell d,
      (φ.stationaryPotential a x - ∫ y, heatKernel 0 1 y * φ.stationaryPotential a y) ^ 2) := by
    filter_upwards [φ.ae_stationaryPotential_eq hd hΛ hP he, φ.ae_heatCalculus hΛ.le]
      with a hG hH
    have hK1 : Integrable (fun y : Vec d => heatKernel 0 1 y) := by
      simp only [heatKernel]
      exact (integrable_euclideanHeatKernel (pow_pos one_pos 2)).comp_sub_right (0 : Vec d)
    have hc : ∫ y, heatKernel 0 1 y * φ.stationaryPotential a y =
        (∫ y, heatKernel 0 1 y * φ.potential a y) - φ.largeScaleLimit a := by
      calc ∫ y, heatKernel 0 1 y * φ.stationaryPotential a y
          = ∫ y, (heatKernel 0 1 y * φ.potential a y -
              heatKernel 0 1 y * φ.largeScaleLimit a) :=
            integral_congr_ae (hG.mono fun y hy => by simp only [hy]; ring)
        _ = _ := by
            rw [integral_sub (hH.2.1 0 1 one_pos) (hK1.mul_const _), integral_mul_const,
              integral_heatKernel 0 one_pos, one_mul]
    congr 1
    refine integral_congr_ae (ae_restrict_of_ae (hG.mono fun x hx => ?_))
    simp only [hx, hc]
    ring
  /- (4.131)-(4.135) at `R = 1` -/
  refine (hsum.of_le_ae hTm ?_).aeOsBound_of_ae_eq hTT
  filter_upwards [hTT, φ.ae_heatCalculusData hΛ.le, hI₁, hI₂, hZint] with a hTa Ha h1 h2 hZa
  rw [← hTa]
  have hp := hdet (φ.potential a) (φ.grad a) Ha (φ.measurable_grad.comp measurable_prodMk_left)
    hZa h1 h2
  have h₁ := hY₁0 a
  have h₂ := hY₂0 a
  set Y₁ := ∫ p, firstIntegrand 1 (φ.grad a) p ∂firstMeasure d
  set Y₂ := ∫ x, expMask d 1 x * ∫ y, heatKernel x 1 y * euclideanSq (φ.grad a y)
  calc _ ≤ Real.sqrt (K * (Y₁ + Y₂)) := Real.sqrt_le_sqrt hp
    _ = Real.sqrt K * Real.sqrt (Y₁ + Y₂) := Real.sqrt_mul hK.le _
    _ ≤ Real.sqrt K * (Real.sqrt Y₁ + Real.sqrt Y₂) :=
        mul_le_mul_of_nonneg_left (sqrt_add_le_add_sqrt h₁ h₂) hsK.le
    _ = Real.sqrt K * Real.sqrt Y₁ + Real.sqrt K * Real.sqrt Y₂ := by ring

/-- **Theorem 4.1, (4.5)** and the sentence before it, `d ≥ 3`, every `S`, `e ∈ B₁`: there is a
`ℤ^d`-stationary potential `φ_e` of `∇φ_e` (Definition 3.14, `IsStationaryRandomField`) with
`E[∫_{□₀} φ_e] = 0` and `‖φ_e‖_{L²(□₀)} ≤ O_{2+δ}(C)`, and it is unique among the stationary
potentials with that normalization. From `theorem_4_1_stationaryCorrector_of_localBound` and the
local bound at scale one (`theorem_4_1_localBoundAtOne`). -/
theorem theorem_4_1_stationaryCorrector (hd : 3 ≤ d) (hΛ : 1 < Λ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∃ φ : CoefficientField d Λ → Vec d → ℝ,
        IsStationaryRandomField P φ ∧
        (∀ᵐ a ∂P, HasWeakGradient Set.univ (φ a) ((S.corrector e).grad a)) ∧
        (∀ᵐ a ∂P, IntegrableOn (fun x => φ a x ^ 2) (unitCell d) volume) ∧
        Integrable (fun a => ∫ x in unitCell d, φ a x) P ∧
        (∫ a, ∫ x in unitCell d, φ a x ∂volume ∂P) = 0 ∧
        OsBound P (fun a => Real.sqrt (∫ x in unitCell d, φ a x ^ 2)) (2 + δ) C ∧
        ∀ ψ : CoefficientField d Λ → Vec d → ℝ, IsStationaryRandomField P ψ →
          (∀ᵐ a ∂P, HasWeakGradient Set.univ (ψ a) ((S.corrector e).grad a)) →
          Integrable (fun a => ∫ x in unitCell d, ψ a x) P →
          (∫ a, ∫ x in unitCell d, ψ a x ∂volume ∂P) = 0 →
          ∀ᵐ a ∂P, ψ a =ᵐ[volume] φ a := by
  exact theorem_4_1_stationaryCorrector_of_localBound hd hΛ (theorem_4_1_localBoundAtOne hd hΛ)

end QSH

end
