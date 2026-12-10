import QuantitativeStochasticHomogenization.Ch07.Sec02.Lemma78
import QuantitativeStochasticHomogenization.Ch07.Sec02.GlobalApprox
import QuantitativeStochasticHomogenization.Ch07.Sec02.MaximalMollifiedDomain

/-!
# Section 7.2: the global form of Theorem 7.7

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 7.2, the proof of Lemma 7.15 (Step 2 with `Ũ = U`) and of Theorem 7.7 from it, in the
global form on a bounded Lipschitz domain `U` with `u ∈ H¹₀(U)` (`theorem_7_7_global_statement`,
used in Section 7.3).

Let `ρ > 0` be 2-Lipschitz, with the interior and boundary Lipschitz estimates above `ρ`, and let
`u ∈ H¹₀(U)` solve `-∇·(a∇u) = ∇·F` in `U`. Write `f = lemma715F ρ (1_U u)` and
`G = (M_ρ(1_U|F|²))^{1/2}`.

* `lemma_7_15_global` ((7.37) on `U`): Lemma 7.8 (`lemma_7_8`, with `q = ∞`) applied to `f` and
  `G`, its hypotheses (7.31)-(7.32) being `exists_globalApproximation` and (7.30) being
  `exists_isRelativelyDoubling_of_isLipschitzDomain`, gives
  `‖f‖_{L̲^p(U)} ≤ C (‖G‖_{L̲^p(U)} + ‖f‖_{L̲²(U)})`. Then `‖f‖_{L̲²(U)} ≤ C ‖∇u‖_{L̲²(U)}`
  (`exists_eLpMeanNormOn_lemma715F_indicator_le`), `|G|^p ≤ (M_ρ(1_U|F|²))^{p/2}` and (7.38)
  (`coarsenedMaximalFunction_le_lemma715F`) give
  `‖M_ρ(1_U|∇u|²)‖_{L̲^{p/2}(U)} ≤ C ‖∇u‖²_{L̲²(U)} + C ‖M_ρ(1_U|F|²)‖_{L̲^{p/2}(U)}`. This is the
  pattern of Step 6 of Lemma 7.6 (`lemma_7_6`), with no covering since Lemma 7.8 is global.
* `theorem_7_7_global`: the strong estimate
  `‖M_ρ(1_U|F|²)‖_{L̲^{p/2}(U)} ≤ C ‖ζ_ρ ∗ 1_U|F|²‖_{L̲^{p/2}(U)}`
  (`exists_normalizedLqNorm_coarsenedMaximalFunction_le_of_isLipschitzDomain`), as in the proof of
  `theorem_7_1_maximal` from `lemma_7_6`.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `|√(m)|^p ≤ m^{p/2}` for `m ∈ [0, ∞]` (with `√∞ = 0`). -/
private theorem enorm_sqrt_toReal_rpow_le_tg (m : ℝ≥0∞) {p : ℝ} (hp : 0 ≤ p) :
    ‖Real.sqrt m.toReal‖ₑ ^ p ≤ m ^ (p / 2) := by
  have ht0 := ENNReal.toReal_nonneg (a := m)
  rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp, Real.sqrt_eq_rpow, ← Real.rpow_mul ht0,
    ← ENNReal.ofReal_rpow_of_nonneg ht0 (by linarith : (0 : ℝ) ≤ 1 / 2 * p),
    show 1 / 2 * p = p / 2 by ring]
  exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (by linarith)

private theorem add_mul_le_one_add_mul_tg (a b c : ℝ≥0∞) : a + c * b ≤ (1 + c) * (a + b) :=
  calc a + c * b ≤ (a + b) + c * (a + b) := add_le_add le_self_add (mul_le_mul' le_rfl le_add_self)
    _ = (1 + c) * (a + b) := by ring

/-- **Lemma 7.15, (7.37), in the global form on `U`.** For `d ≥ 1`, `Λ ≥ 1`, `CL > 0`, `p > 2` and
a bounded Lipschitz domain `U` there is `C(d, Λ, CL, p, U)` such that, for `ρ` positive,
2-Lipschitz, above which the interior and boundary Lipschitz estimates hold with constant `CL`,
and for every `u ∈ H¹₀(U)` (gradient `g`) solving `-∇·(a∇u) = ∇·F` in `U`,
`‖M_ρ(1_U|∇u|²)‖_{L̲^{p/2}(U)} ≤ C ‖∇u‖²_{L̲²(U)} + C ‖M_ρ(1_U|F|²)‖_{L̲^{p/2}(U)}`.

Proof: Lemma 7.8 on `U` for `f = lemma715F ρ (1_U u)` and `G = (M_ρ(1_U|F|²))^{1/2}`, with the
approximations of `exists_globalApproximation`; then the `L̲²` bound of `f` and (7.38).

Stated for an open set `U` with Lipschitz boundary (`IsCkAlphaOpenSet 0 1 U`, not necessarily
connected); the form for Lipschitz domains is `lemma_7_15_global`. -/
theorem lemma_7_15_global_of_isLipschitzOpenSet (hd : 1 ≤ d) {Λ CL p : ℝ} (hΛ : 1 ≤ Λ)
    (hCL : 0 < CL) (hp : 2 < p) {U : Set (Vec d)} (hU : IsCkAlphaOpenSet 0 1 U)
    (hne : U.Nonempty) (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (ρ : Vec d → ℝ), (∀ x, 0 < ρ x) →
      (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → LipschitzEstimateAbove a.field ρ CL →
      BoundaryLipschitzEstimateAbove a.field U ρ CL →
      ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d),
      IsDivergenceFormSolution a.field U u g F → H01 U u g →
        normalizedLqNorm U (p / 2) (coarsenedMaximalFunction ρ (indicatorSqNorm U g)) ≤
          ENNReal.ofReal C *
            ((PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (g x))) ^ 2 +
              normalizedLqNorm U (p / 2) (coarsenedMaximalFunction ρ (indicatorSqNorm U F))) := by
  have hUo : IsOpen U := hU.1
  have hUm : MeasurableSet U := hUo.measurableSet
  have hω0 : volume U ≠ 0 := hUo.measure_ne_zero volume hne
  have hωt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  obtain ⟨D, -, hUD⟩ := exists_euclideanNorm_sub_lt_of_isBounded hUb
  obtain ⟨CU, hCU1, hdoub⟩ := exists_isRelativelyDoubling_of_isLipschitzOpenSet hU hUb
  obtain ⟨A, hA1, happrox⟩ := exists_globalApproximation_of_isLipschitzOpenSet hd hΛ hCL hU hUb
    (D := D)
  obtain ⟨δ₀, C₈, hδ₀, hC₈, h78⟩ :=
    lemma_7_8 d p A CU ⊤ hd hp.le ENNReal.ofReal_lt_top hA1 hCU1
  obtain ⟨C₅, hC₅, h738⟩ := coarsenedMaximalFunction_le_lemma715F_of_isLipschitzOpenSet hΛ hU hne
    hUb
  obtain ⟨CF, hCF, hfL2⟩ := exists_eLpMeanNormOn_lemma715F_indicator_le hd (d := d)
  have hp0 : 0 < p := by linarith
  set s : ℝ := p / 2 with hsdef
  have hs1 : 1 ≤ s := by rw [hsdef]; linarith
  have hs0 : 0 < s := by linarith
  have hps : 2 * s = p := by rw [hsdef]; ring
  set c : ℝ := C₈ * (CF + 1) with hc
  set K₅ : ℝ≥0∞ := ENNReal.ofReal C₅ ^ s * 2 ^ (s - 1) with hK₅
  have hK₅t : K₅ ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofNat_ne_top)
  set κ : ℝ≥0∞ := K₅ * (ENNReal.ofReal c ^ p * 2 ^ s + 1) with hκ
  have hκt : κ ≠ ⊤ := ENNReal.mul_ne_top hK₅t (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg hs0.le ENNReal.ofNat_ne_top), ENNReal.one_ne_top⟩)
  set C : ℝ := (κ ^ (1 / s)).toReal + 1 with hC
  have hCpos : 0 < C := by
    have := ENNReal.toReal_nonneg (a := κ ^ (1 / s))
    linarith
  refine ⟨C, hCpos, ?_⟩
  intro a ρ hρpos hρ hLip hBLip u g F hsol hu
  have hcont := continuous_of_lipschitz_two hρ
  set f := lemma715F ρ (U.indicator u) with hfdef
  set X := PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (g x)) with hXdef
  set MF := coarsenedMaximalFunction ρ (indicatorSqNorm U F) with hMF
  set Mg := coarsenedMaximalFunction ρ (indicatorSqNorm U g) with hMg
  set Y := normalizedLqNorm U s MF with hYdef
  set G : Vec d → ℝ := fun y => Real.sqrt (MF y).toReal with hGdef
  have hMFm : Measurable MF := measurable_coarsenedMaximalFunction hcont _
  by_cases hY : Y = ⊤
  · rw [hY, add_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hCpos).ne']
    exact le_top
  have hIY : Y ^ s = (volume U)⁻¹ * ∫⁻ x in U, MF x ^ s := by
    rw [hYdef, normalizedLqNorm, ← ENNReal.rpow_mul, one_div_mul_cancel hs0.ne',
      ENNReal.rpow_one]
  -- `G ∈ L^p(U)` with `‖G‖_{L̲^p(U)} ≤ Y^{1/2}`
  have hGm : Measurable G := Real.continuous_sqrt.measurable.comp hMFm.ennreal_toReal
  have hEG : PDE.eLpMeanNormOn U (ENNReal.ofReal p) G ≤ Y ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_le_rpow_iff hp0, eLpMeanNormOn_rpow_eq hp0 hGm.aestronglyMeasurable,
      ← ENNReal.rpow_mul, show 1 / 2 * p = s by rw [hsdef]; ring, hIY]
    exact mul_le_mul' le_rfl (setLIntegral_mono' hUm fun y _ =>
      enorm_sqrt_toReal_rpow_le_tg (MF y) hp0.le)
  have hGmem : MemLp G (ENNReal.ofReal p) (volume.restrict U) :=
    memLp_of_eLpMeanNormOn_ne_top hω0 hωt
      (ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hY) hEG)
  -- `f ∈ L²(U)`, and Lemma 7.8 on `U`
  have hue : MemLp (U.indicator u) 2 volume := (memLp_indicator_iff_restrict hUm).2 hu.1
  have hfL : MemLp f 2 (volume.restrict U) := memLp_lemma715F hcont hρpos hue hUb
  have hfm : Measurable f := measurable_lemma715F hcont.measurable hρpos hue
  obtain ⟨-, hLp⟩ := h78 δ₀ hδ₀ le_rfl U D hUo hdoub (fun x hx y hy => (hUD x hx y hy).le) f G
    hfL hGmem
    (fun x hx r hr hrD => happrox a ρ hρpos hρ hLip hBLip u g F hsol hu δ₀ hδ₀.le x hx r hr hrD)
  -- `‖f‖_{L̲^p(U)} ≤ Z`
  have hf2 : PDE.eLpMeanNormOn U 2 f ≤ ENNReal.ofReal CF * X :=
    hfL2 ρ U u g hρpos hρ hUo hUb hu
  set Z : ℝ≥0∞ := ENNReal.ofReal c * (X + Y ^ (1 / 2 : ℝ)) with hZ
  have hEf : PDE.eLpMeanNormOn U (ENNReal.ofReal p) f ≤ Z := by
    calc PDE.eLpMeanNormOn U (ENNReal.ofReal p) f
        ≤ ENNReal.ofReal C₈ * (Y ^ (1 / 2 : ℝ) + ENNReal.ofReal CF * X) :=
          hLp.trans (mul_le_mul' le_rfl (add_le_add hEG hf2))
      _ ≤ ENNReal.ofReal C₈ * ((ENNReal.ofReal CF + 1) * (X + Y ^ (1 / 2 : ℝ))) := by
          refine mul_le_mul' le_rfl ?_
          rw [add_comm (Y ^ (1 / 2 : ℝ)), mul_add]
          exact add_le_add (mul_le_mul' le_self_add le_rfl) (le_mul_of_one_le_left' le_add_self)
      _ = Z := by
          rw [hZ, hc, ENNReal.ofReal_mul hC₈.le, ENNReal.ofReal_add hCF.le zero_le_one,
            ENNReal.ofReal_one, mul_assoc]
  have hIf : (volume U)⁻¹ * ∫⁻ x in U, ‖f x‖ₑ ^ p ≤ Z ^ p := by
    rw [← eLpMeanNormOn_rpow_eq hp0 hfm.aestronglyMeasurable]
    exact ENNReal.rpow_le_rpow hEf hp0.le
  -- (7.38) on `U`
  have hpt : ∀ x ∈ U, Mg x ^ s ≤ K₅ * (‖f x‖ₑ ^ p + MF x ^ s) := by
    intro x hx
    have h := h738 a ρ u g F hsol hu x hx (hρpos x)
    have hsq : ENNReal.ofReal (f x ^ 2) ^ s = ‖f x‖ₑ ^ p := by
      rw [Real.enorm_eq_ofReal_abs, ← sq_abs, ENNReal.ofReal_pow (abs_nonneg _),
        ← ENNReal.rpow_two, ← ENNReal.rpow_mul, hps]
    calc Mg x ^ s ≤ (ENNReal.ofReal C₅ * (ENNReal.ofReal (f x ^ 2) + MF x)) ^ s :=
          ENNReal.rpow_le_rpow h hs0.le
      _ = ENNReal.ofReal C₅ ^ s * (ENNReal.ofReal (f x ^ 2) + MF x) ^ s :=
          ENNReal.mul_rpow_of_nonneg _ _ hs0.le
      _ ≤ ENNReal.ofReal C₅ ^ s * (2 ^ (s - 1) * (ENNReal.ofReal (f x ^ 2) ^ s + MF x ^ s)) :=
          mul_le_mul' le_rfl (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hs1)
      _ = K₅ * (‖f x‖ₑ ^ p + MF x ^ s) := by rw [hsq, hK₅, mul_assoc]
  -- `Z^p ≤ c^p 2^s (X² + Y)^s`
  set W : ℝ≥0∞ := X ^ 2 + Y with hW
  have hZp : Z ^ p ≤ ENNReal.ofReal c ^ p * (2 ^ s * W ^ s) := by
    rw [hZ, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    refine mul_le_mul' le_rfl ?_
    have h2 : (X + Y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ≤ 2 * W := by
      refine (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ one_le_two).trans (le_of_eq ?_)
      rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one]
    calc (X + Y ^ (1 / 2 : ℝ)) ^ p = ((X + Y ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ s := by
          rw [← ENNReal.rpow_mul, hps]
      _ ≤ (2 * W) ^ s := ENNReal.rpow_le_rpow h2 hs0.le
      _ = 2 ^ s * W ^ s := ENNReal.mul_rpow_of_nonneg _ _ hs0.le
  have hYW : Y ^ s ≤ W ^ s := ENNReal.rpow_le_rpow le_add_self hs0.le
  -- the integral bound
  have hJ : (volume U)⁻¹ * ∫⁻ x in U, Mg x ^ s ≤ κ * W ^ s := by
    calc (volume U)⁻¹ * ∫⁻ x in U, Mg x ^ s
        ≤ (volume U)⁻¹ * ∫⁻ x in U, K₅ * (‖f x‖ₑ ^ p + MF x ^ s) :=
          mul_le_mul' le_rfl (setLIntegral_mono' hUm hpt)
      _ = K₅ * ((volume U)⁻¹ * (∫⁻ x in U, ‖f x‖ₑ ^ p) +
            (volume U)⁻¹ * ∫⁻ x in U, MF x ^ s) := by
          rw [lintegral_const_mul' _ _ hK₅t,
            lintegral_add_right' _ (hMFm.pow_const s).aemeasurable]
          ring
      _ ≤ K₅ * (ENNReal.ofReal c ^ p * (2 ^ s * W ^ s) + W ^ s) := by
          rw [← hIY]
          exact mul_le_mul' le_rfl (add_le_add (hIf.trans hZp) hYW)
      _ = κ * W ^ s := by rw [hκ]; ring
  -- conclusion
  show normalizedLqNorm U s Mg ≤ ENNReal.ofReal C * W
  unfold normalizedLqNorm
  have hκC : κ ^ (1 / s) ≤ ENNReal.ofReal C :=
    (ENNReal.le_ofReal_iff_toReal_le (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hs0.le) hκt)
      hCpos.le).2 (by rw [hC]; linarith)
  calc ((volume U)⁻¹ * ∫⁻ x in U, Mg x ^ s) ^ (1 / s)
      ≤ (κ * W ^ s) ^ (1 / s) := ENNReal.rpow_le_rpow hJ (one_div_nonneg.2 hs0.le)
    _ = κ ^ (1 / s) * W := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hs0.le), ← ENNReal.rpow_mul,
          mul_one_div_cancel hs0.ne', ENNReal.rpow_one]
    _ ≤ ENNReal.ofReal C * W := mul_le_mul' hκC le_rfl

/-- `lemma_7_15_global_of_isLipschitzOpenSet` for a Lipschitz domain (Definition B.1). -/
theorem lemma_7_15_global (hd : 1 ≤ d) {Λ CL p : ℝ} (hΛ : 1 ≤ Λ) (hCL : 0 < CL) (hp : 2 < p)
    {U : Set (Vec d)} (hU : IsLipschitzDomain U) (hUb : Bornology.IsBounded U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (ρ : Vec d → ℝ), (∀ x, 0 < ρ x) →
      (∀ x y, |ρ x - ρ y| ≤ 2 * euclideanNorm (x - y)) → LipschitzEstimateAbove a.field ρ CL →
      BoundaryLipschitzEstimateAbove a.field U ρ CL →
      ∀ (u : Vec d → ℝ) (g F : Vec d → Vec d),
      IsDivergenceFormSolution a.field U u g F → H01 U u g →
        normalizedLqNorm U (p / 2) (coarsenedMaximalFunction ρ (indicatorSqNorm U g)) ≤
          ENNReal.ofReal C *
            ((PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (g x))) ^ 2 +
              normalizedLqNorm U (p / 2) (coarsenedMaximalFunction ρ (indicatorSqNorm U F))) :=
  lemma_7_15_global_of_isLipschitzOpenSet hd hΛ hCL hp (IsCkAlphaDomain.isCkAlphaOpenSet hU)
      hU.2.1.nonempty hUb

/-- **Theorem 7.7 in the global form on `U`** (`theorem_7_7_global_statement`): for `d ≥ 1`,
`Λ ≥ 1`, `CL > 0`, `p > 2` and a bounded Lipschitz domain `U`,
`‖M_ρ(1_U|∇u|²)‖_{L̲^{p/2}(U)} ≤ C ‖∇u‖²_{L̲²(U)} + C ‖ζ_ρ ∗ 1_U|F|²‖_{L̲^{p/2}(U)}` for every
`u ∈ H¹₀(U)` solving `-∇·(a∇u) = ∇·F` in `U`. Proof: `lemma_7_15_global` and the strong estimate
for `M_ρ(1_U|F|²)` on `U`. -/
theorem theorem_7_7_global : theorem_7_7_global_statement := by
  intro d Λ CL p U hd hΛ hCL hp hU hUb
  obtain ⟨C₁, hC₁, h715⟩ := lemma_7_15_global hd hΛ hCL hp hU hUb
  obtain ⟨CM, hCM, hM⟩ :=
    exists_normalizedLqNorm_coarsenedMaximalFunction_le_of_isLipschitzDomain hU hUb
      (q := p / 2) (by linarith)
  refine ⟨C₁ * (1 + CM), by positivity, ?_⟩
  intro a ρ hρ0 hρL hLip hBLip u g F hsol hu
  set A := (PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (g x))) ^ 2
  set B := normalizedLqNorm U (p / 2)
    (fun x => ENNReal.ofReal (variableMollifierConv ρ (indicatorSqNorm U F) x))
  have hFi : Integrable (indicatorSqNorm U F) := by
    unfold indicatorSqNorm
    exact (integrableOn_euclideanSq_of_coord hsol.2.1).integrable_indicator hU.1.measurableSet
  calc _ ≤ ENNReal.ofReal C₁ * (A + normalizedLqNorm U (p / 2)
          (coarsenedMaximalFunction ρ (indicatorSqNorm U F))) :=
        h715 a ρ hρ0 hρL hLip hBLip u g F hsol hu
    _ ≤ ENNReal.ofReal C₁ * (A + ENNReal.ofReal CM * B) :=
        mul_le_mul' le_rfl (add_le_add le_rfl (hM ρ _ hρ0 hρL (indicatorSqNorm_nonneg U F)
          (fun y hy => Set.indicator_of_notMem hy _) hFi))
    _ ≤ ENNReal.ofReal C₁ * ((1 + ENNReal.ofReal CM) * (A + B)) :=
        mul_le_mul' le_rfl (add_mul_le_one_add_mul_tg A B _)
    _ = ENNReal.ofReal (C₁ * (1 + CM)) * (A + B) := by
        rw [ENNReal.ofReal_mul hC₁.le, ENNReal.ofReal_add zero_le_one hCM.le, ENNReal.ofReal_one,
          mul_assoc]

end QSH
