import QuantitativeStochasticHomogenization.Ch08.Sec05.Lemma819FarLarge

/-!
# Lemma 8.19

Armstrong–Kuusi–Mourrat, Section 8.5, Lemma 8.19, (8.60) (AKM.txt 20338-20603), deterministic
form `lemma_8_19_statement`.

The proof splits (8.60) at the two terms of the minimum `Γ_p[g]`, as printed:
* the `B_{r√s}(y)` branch (Step 3): `lemma819_near` (`p < ∞`) and `lemma819_near_top` (`p = ∞`),
  both terms `|P|` and `t^{1/2} |∇_y P|` (`lemma819_near_all`);
* the `B_{r√t}(x)` branch (Step 4): the `P` term from the Nash–Aronson bound
  (`lemma819_far_green`), and the `∇_y P` term (`lemma819_far_grad_all`): for `t ≤ 4s` as printed
  (`lemma819_far_grad_finite`, `lemma819_far_grad_top`), for `t > 4s` by the fill of erratum 8.19-g
  (`lemma819_far_grad_large_finite`, `lemma819_far_grad_large_top`).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- `((t + s)/ρ)^{d/(2p)} = 1` for `p = ∞` (`∞.toReal = 0`). -/
theorem ofReal_prefactor_top_l819 (d : ℕ) (u : ℝ) :
    ENNReal.ofReal (u ^ ((d : ℝ) / (2 * (∞ : ℝ≥0∞).toReal))) = 1 := by
  simp only [ENNReal.toReal_top, mul_zero, div_zero, Real.rpow_zero, ENNReal.ofReal_one]

theorem ofReal_mul_le_max_l819 {C C' u E : ℝ} (hC : C ≤ C') (hu : 0 ≤ u) (hE : 0 ≤ E) :
    ENNReal.ofReal (C * u * E) ≤ ENNReal.ofReal (C' * u * E) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hu) hE)

/-- `p ≠ ∞`, `p ≥ 2` as a real exponent `pr ≥ 2` with its dual `q = pr/(pr - 1) ≤ 2`. -/
theorem exists_real_exponent_l819 {p : ℝ≥0∞} (hp : 2 ≤ p) (hpt : p ≠ ∞) :
    ∃ pr : ℝ, 0 ≤ pr ∧ ENNReal.ofReal pr = p ∧ 2 ≤ pr ∧
      pr.HolderConjugate (pr / (pr - 1)) ∧ pr / (pr - 1) ≤ 2 := by
  refine ⟨p.toReal, ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hpt, ?_⟩
  have hp2 : 2 ≤ p.toReal := by
    have := ENNReal.toReal_mono hpt hp
    rwa [ENNReal.toReal_ofNat] at this
  refine ⟨hp2, (Real.holderConjugate_iff_eq_conjExponent (by linarith)).2 rfl, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- **The `B_{r√s}(y)` branch of (8.60)**, both terms, every `p ∈ [2, ∞]` (Step 3). -/
theorem lemma819_near_all_of_grad (d : ℕ) (Λ α β α₁ K CL : ℝ) (p : ℝ≥0∞) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hp : 2 ≤ p) (hα : 0 < α) (hαβ : α < β) (hβα₁ : β < α₁) (hK : 0 < K) (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      NashAronsonUpperBound P α₁ K → GreenGradientEnergyBound DxP DyP α₁ K → (∀ x, 1 ≤ X x) →
      (∀ x z, |X x - X z| ≤ euclideanNorm (x - z)) → ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → X y ^ 2 ≤ s → ∀ g : Vec d → ℝ, Measurable g →
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
            (|P t x z| + Real.sqrt t * euclideanNorm (DyP t x z))) ≤
          ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
            (ENNReal.ofReal (((t + s) / t) ^ ((d : ℝ) / (2 * p.toReal))) *
              greenTailLpNorm p (β - α) (Real.sqrt s) y g) := by
  by_cases hpt : p = ∞
  · subst hpt
    obtain ⟨C, hC, h⟩ := lemma819_near_top_of_grad d Λ α β α₁ K CL hd hΛ hα hαβ hβα₁ hK hCL
    refine ⟨C, hC, fun a P DxP DyP X hP hDx hDy hNA hE8 hX1 hXlip hXL x y t s ht hs g hg => ?_⟩
    rw [ofReal_prefactor_top_l819, one_mul]
    exact h a P DxP DyP X hP hDx hDy hNA hE8 hX1 hXlip hXL x y t s ht hs g hg
  · obtain ⟨C, hC, h⟩ := lemma819_near_of_grad d Λ α β α₁ K CL p hd hΛ hp hpt hα hαβ hβα₁ hK hCL
    refine ⟨C, hC, fun a P DxP DyP X hP hDx hDy hNA hE8 hX1 hXlip hXL x y t s ht hs g hg => ?_⟩
    have hs0 : 0 < s := lt_of_lt_of_le (by nlinarith [hX1 y] : (0 : ℝ) < X y ^ 2) hs
    have e : ENNReal.ofReal (C * ((t + s) / t) ^ ((d : ℝ) / (2 * p.toReal)) *
        ((t + s) ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))))) =
        ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
          Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
        ENNReal.ofReal (((t + s) / t) ^ ((d : ℝ) / (2 * p.toReal))) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    refine (h a P DxP DyP X hP hDx hDy hNA hE8 hX1 hXlip hXL x y t s ht hs g hg).trans
      (le_of_eq ?_)
    rw [e, mul_assoc]

/-- `lemma819_near_all_of_grad` under `IsParabolicGreenRegular` (its first two clauses). -/
theorem lemma819_near_all (d : ℕ) (Λ α β α₁ K CL : ℝ) (p : ℝ≥0∞) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hp : 2 ≤ p) (hα : 0 < α) (hαβ : α < β) (hβα₁ : β < α₁) (hK : 0 < K) (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      NashAronsonUpperBound P α₁ K → GreenGradientEnergyBound DxP DyP α₁ K → (∀ x, 1 ≤ X x) →
      (∀ x z, |X x - X z| ≤ euclideanNorm (x - z)) → ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → X y ^ 2 ≤ s → ∀ g : Vec d → ℝ, Measurable g →
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
            (|P t x z| + Real.sqrt t * euclideanNorm (DyP t x z))) ≤
          ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
            (ENNReal.ofReal (((t + s) / t) ^ ((d : ℝ) / (2 * p.toReal))) *
              greenTailLpNorm p (β - α) (Real.sqrt s) y g) := by
  obtain ⟨C, hC, h⟩ := lemma819_near_all_of_grad d Λ α β α₁ K CL p hd hΛ hp hα hαβ hβα₁ hK hCL
  exact ⟨C, hC, fun a P DxP DyP _ X hP hR => h a P DxP DyP X hP hR.1 hR.2.1⟩

/-- **The `∇_y P` term of the `B_{r√t}(x)` branch**, every `p ∈ [2, ∞]` (Step 4): for `t ≤ 4s`
as printed, for `t > 4s` by the fill of erratum 8.19-g. -/
theorem lemma819_far_grad_all_of_grad (d : ℕ) (Λ α β α₁ K CL : ℝ) (p : ℝ≥0∞) (hd : 2 ≤ d)
    (hΛ : 1 ≤ Λ) (hp : 2 ≤ p) (hα : 0 < α) (hαβ : α < β) (hβα₁ : β < α₁) (hK : 0 < K)
    (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      NashAronsonUpperBound P α₁ K → GreenGradientEnergyBound DxP DyP α₁ K → (∀ x, 1 ≤ X x) →
      ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → X y ^ 2 ≤ s → ∀ g : Vec d → ℝ, Measurable g →
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
            (Real.sqrt t * euclideanNorm (DyP t x z))) ≤
          ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
            (ENNReal.ofReal (((t + s) / s) ^ ((d : ℝ) / (2 * p.toReal))) *
              greenTailLpNorm p (β - α) (Real.sqrt t) x g) := by
  by_cases hpt : p = ∞
  · subst hpt
    obtain ⟨C1, hC1, h1⟩ := lemma819_far_grad_top_of_grad (d := d) (Λ := Λ) hd hα hαβ hβα₁ hK
    obtain ⟨C2, hC2, h2⟩ :=
      lemma819_far_grad_large_top_of_grad (d := d) (Λ := Λ) (CL := CL) hd hΛ hα hαβ hβα₁ hK hCL
    refine ⟨max C1 C2, lt_max_of_lt_left hC1,
      fun a P DxP DyP X hP hDx hDy hNA hE8 hX1 hXL x y t s ht hs g hg => ?_⟩
    have hu : 0 ≤ (t + s) ^ (-(d : ℝ) / 2) :=
      Real.rpow_nonneg (by nlinarith [sq_nonneg (X y)]) _
    rw [ofReal_prefactor_top_l819, one_mul]
    unfold greenTailLpNorm
    simp only [↓reduceIte]
    rcases le_or_gt t (4 * s) with hts | hts
    · refine (h1 a P DxP DyP hP hDx hDy hE8 x y t s ht hts g hg).trans
        (mul_le_mul_left (ofReal_mul_le_max_l819 (le_max_left _ _) hu (Real.exp_pos _).le) _)
    · refine (h2 a P DxP DyP X hP hDx hDy hNA hE8 hX1 hXL x y t s hs hts g hg).trans
        (mul_le_mul_left (ofReal_mul_le_max_l819 (le_max_right _ _) hu (Real.exp_pos _).le) _)
  · obtain ⟨pr, hpr0, rfl, hp2, hpq, hq2⟩ := exists_real_exponent_l819 hp hpt
    obtain ⟨C1, hC1, h1⟩ := lemma819_far_grad_finite_of_grad (d := d) (Λ := Λ) hd hα hαβ hβα₁ hK
      hpq hq2
    obtain ⟨C2, hC2, h2⟩ := lemma819_far_grad_large_finite_of_grad (d := d) (Λ := Λ) (CL := CL) hd
      hΛ
      hα hαβ hβα₁ hK hCL hpq hq2
    refine ⟨max C1 C2, lt_max_of_lt_left hC1,
      fun a P DxP DyP X hP hDx hDy hNA hE8 hX1 hXL x y t s ht hs g hg => ?_⟩
    have hu : 0 ≤ (t + s) ^ (-(d : ℝ) / 2) :=
      Real.rpow_nonneg (by nlinarith [sq_nonneg (X y)]) _
    unfold greenTailLpNorm
    simp only [ENNReal.ofReal_ne_top, ↓reduceIte, ENNReal.toReal_ofReal hpr0]
    rcases le_or_gt t (4 * s) with hts | hts
    · refine (h1 a P DxP DyP hP hDx hDy hE8 x y t s ht hts g hg).trans
        (mul_le_mul_left (ofReal_mul_le_max_l819 (le_max_left _ _) hu (Real.exp_pos _).le) _)
    · refine (h2 a P DxP DyP X hP hDx hDy hNA hE8 hX1 hXL x y t s hs hts g hg).trans
        (mul_le_mul_left (ofReal_mul_le_max_l819 (le_max_right _ _) hu (Real.exp_pos _).le) _)

/-- `lemma819_far_grad_all_of_grad` under `IsParabolicGreenRegular` (its first two clauses). -/
theorem lemma819_far_grad_all (d : ℕ) (Λ α β α₁ K CL : ℝ) (p : ℝ≥0∞) (hd : 2 ≤ d)
    (hΛ : 1 ≤ Λ) (hp : 2 ≤ p) (hα : 0 < α) (hαβ : α < β) (hβα₁ : β < α₁) (hK : 0 < K)
    (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      NashAronsonUpperBound P α₁ K → GreenGradientEnergyBound DxP DyP α₁ K → (∀ x, 1 ≤ X x) →
      ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → X y ^ 2 ≤ s → ∀ g : Vec d → ℝ, Measurable g →
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
            (Real.sqrt t * euclideanNorm (DyP t x z))) ≤
          ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
            (ENNReal.ofReal (((t + s) / s) ^ ((d : ℝ) / (2 * p.toReal))) *
              greenTailLpNorm p (β - α) (Real.sqrt t) x g) := by
  obtain ⟨C, hC, h⟩ := lemma819_far_grad_all_of_grad d Λ α β α₁ K CL p hd hΛ hp hα hαβ hβα₁ hK hCL
  exact ⟨C, hC, fun a P DxP DyP _ X hP hR => h a P DxP DyP X hP hR.1 hR.2.1⟩

/-- **The `B_{r√t}(x)` branch of (8.60)**, both terms, every `p ∈ [2, ∞]` (Step 4). -/
theorem lemma819_far_all_of_grad (d : ℕ) (Λ α β α₁ K CL : ℝ) (p : ℝ≥0∞) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hp : 2 ≤ p) (hα : 0 < α) (hαβ : α < β) (hβα₁ : β < α₁) (hK : 0 < K) (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      NashAronsonUpperBound P α₁ K → GreenGradientEnergyBound DxP DyP α₁ K → (∀ x, 1 ≤ X x) →
      ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → X y ^ 2 ≤ s → ∀ g : Vec d → ℝ, Measurable g →
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
            (|P t x z| + Real.sqrt t * euclideanNorm (DyP t x z))) ≤
          ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
            (ENNReal.ofReal (((t + s) / s) ^ ((d : ℝ) / (2 * p.toReal))) *
              greenTailLpNorm p (β - α) (Real.sqrt t) x g) := by
  have hβ : 0 < β := hα.trans hαβ
  have hd0 : 0 < d := by omega
  obtain ⟨C1, hC1, h1⟩ := lemma819_far_green (d := d) (by omega) hp hα hαβ hβα₁.le hK
  obtain ⟨C2, hC2, h2⟩ := lemma819_far_grad_all_of_grad d Λ α β α₁ K CL p hd hΛ hp hα hαβ hβα₁ hK
    hCL
  refine ⟨C1 + C2, by positivity,
    fun a P DxP DyP X hP hDx hDy hNA hE8 hX1 hXL x y t s ht hs g hg => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le (by nlinarith [hX1 y] : (0 : ℝ) < X y ^ 2) hs
  have hPm : AEMeasurable (fun z => P t x z) volume := by
    have h := ((hDy t x ht) ⟨0, hd0⟩).1.aestronglyMeasurable
    rw [Measure.restrict_univ] at h
    exact h.aemeasurable
  have hDm : AEMeasurable (fun z => euclideanNorm (DyP t x z)) volume :=
    continuous_euclideanNorm_fg.measurable.comp_aemeasurable
      (aemeasurable_greenDyP_of_grad hDy x ht)
  have hDterm : AEMeasurable (fun z => ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) *
      |g z| * (Real.sqrt t * euclideanNorm (DyP t x z)))) volume :=
    ((((continuous_euclideanHeatKernel_sub_far (s / β) y).measurable.aemeasurable).mul
      (continuous_abs.measurable.comp hg).aemeasurable).mul
      (aemeasurable_const.mul hDm)).ennreal_ofReal
  have hsplit : ∀ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
      (|P t x z| + Real.sqrt t * euclideanNorm (DyP t x z))) =
      ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| * |P t x z|) +
        ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (Real.sqrt t * euclideanNorm (DyP t x z))) := by
    intro z
    have hΦ := euclideanHeatKernel_nonneg (d := d) (div_pos hs0 hβ).le (y - z)
    have h1 : 0 ≤ euclideanHeatKernel (s / β) (y - z) * |g z| * |P t x z| :=
      mul_nonneg (mul_nonneg hΦ (abs_nonneg _)) (abs_nonneg _)
    have h2 : 0 ≤ euclideanHeatKernel (s / β) (y - z) * |g z| *
        (Real.sqrt t * euclideanNorm (DyP t x z)) :=
      mul_nonneg (mul_nonneg hΦ (abs_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [mul_add, ENNReal.ofReal_add h1 h2]
  set B := ENNReal.ofReal (((t + s) / s) ^ ((d : ℝ) / (2 * p.toReal))) *
    greenTailLpNorm p (β - α) (Real.sqrt t) x g with hB
  set u' := (t + s) ^ (-(d : ℝ) / 2) with hu'
  set E := Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s))) with hE
  have hu'0 : 0 ≤ u' := Real.rpow_nonneg (by linarith) _
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  calc ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
          (|P t x z| + Real.sqrt t * euclideanNorm (DyP t x z)))
      = (∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| * |P t x z|)) +
          ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
            (Real.sqrt t * euclideanNorm (DyP t x z))) := by
        rw [lintegral_congr hsplit]
        exact lintegral_add_right' _ hDterm
    _ ≤ ENNReal.ofReal (C1 * u' * E) * B + ENNReal.ofReal (C2 * u' * E) * B :=
        add_le_add (h1 P hNA x y t s ht hs0 hPm g hg)
          (h2 a P DxP DyP X hP hDx hDy hNA hE8 hX1 hXL x y t s ht hs g hg)
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring

/-- `lemma819_far_all_of_grad` under `IsParabolicGreenRegular` (its first two clauses). -/
theorem lemma819_far_all (d : ℕ) (Λ α β α₁ K CL : ℝ) (p : ℝ≥0∞) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hp : 2 ≤ p) (hα : 0 < α) (hαβ : α < β) (hβα₁ : β < α₁) (hK : 0 < K) (hCL : 0 < CL) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
      NashAronsonUpperBound P α₁ K → GreenGradientEnergyBound DxP DyP α₁ K → (∀ x, 1 ≤ X x) →
      ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → X y ^ 2 ≤ s → ∀ g : Vec d → ℝ, Measurable g →
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
            (|P t x z| + Real.sqrt t * euclideanNorm (DyP t x z))) ≤
          ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
            (ENNReal.ofReal (((t + s) / s) ^ ((d : ℝ) / (2 * p.toReal))) *
              greenTailLpNorm p (β - α) (Real.sqrt t) x g) := by
  obtain ⟨C, hC, h⟩ := lemma819_far_all_of_grad d Λ α β α₁ K CL p hd hΛ hp hα hαβ hβα₁ hK hCL
  exact ⟨C, hC, fun a P DxP DyP _ X hP hR => h a P DxP DyP X hP hR.1 hR.2.1⟩

/-- **Lemma 8.19** (8.60) (AKM 20338-20603): the minimum of the two branches,
`lemma819_near_all` (the term with `B_{r√s}(y)`) and `lemma819_far_all` (the term with
`B_{r√t}(x)`), with `C` the larger constant. The statement is the body of `lemma_8_19_statement`
with the first two clauses of `IsParabolicGreenRegular` (the weak gradients of every slice
`P(t, ·, y)` and `P(t, x, ·)`) in place of it: its third clause (`DDP`) is not used. -/
theorem lemma_8_19_of_grad :
    ∀ (d : ℕ) (Λ α β α₁ K CL : ℝ) (p : ℝ≥0∞), 2 ≤ d → 1 ≤ Λ → 2 ≤ p →
      0 < α → α < β → β < α₁ → 0 < K → 0 < CL →
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      (∀ t x, 0 < t → HasWeakGradient univ (fun y => P t x y) (fun y => DyP t x y)) →
      NashAronsonUpperBound P α₁ K → GreenGradientEnergyBound DxP DyP α₁ K →
      (∀ x, 1 ≤ X x) → (∀ x z, |X x - X z| ≤ euclideanNorm (x - z)) →
      ParabolicLipschitzEstimateAbove a X CL →
      ∀ (x y : Vec d) (t s : ℝ), 0 < t → X y ^ 2 ≤ s → ∀ g : Vec d → ℝ, Measurable g →
        ∫⁻ z, ENNReal.ofReal (euclideanHeatKernel (s / β) (y - z) * |g z| *
            (|P t x z| + Real.sqrt t * euclideanNorm (DyP t x z))) ≤
          ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
              Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) *
            lemma819Gamma p α β t s x y g := by
  intro d Λ α β α₁ K CL p hd hΛ hp hα hαβ hβα₁ hK hCL
  obtain ⟨C1, hC1, h1⟩ := lemma819_near_all_of_grad d Λ α β α₁ K CL p hd hΛ hp hα hαβ hβα₁ hK hCL
  obtain ⟨C2, hC2, h2⟩ := lemma819_far_all_of_grad d Λ α β α₁ K CL p hd hΛ hp hα hαβ hβα₁ hK hCL
  refine ⟨max C1 C2, lt_max_of_lt_left hC1,
    fun a P DxP DyP X hP hDx hDy hNA hE8 hX1 hXlip hXL x y t s ht hs g hg => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le (by nlinarith [hX1 y] : (0 : ℝ) < X y ^ 2) hs
  have hmono : ∀ C : ℝ, C ≤ max C1 C2 →
      ENNReal.ofReal (C * (t + s) ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) ≤
      ENNReal.ofReal (max C1 C2 * (t + s) ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * euclideanSq (x - y)) / (4 * (t + s)))) := fun C hC =>
    ofReal_mul_le_max_l819 hC (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
  unfold lemma819Gamma
  rcases min_cases (ENNReal.ofReal (((t + s) / t) ^ ((d : ℝ) / (2 * p.toReal))) *
      greenTailLpNorm p (β - α) (Real.sqrt s) y g)
    (ENNReal.ofReal (((t + s) / s) ^ ((d : ℝ) / (2 * p.toReal))) *
      greenTailLpNorm p (β - α) (Real.sqrt t) x g) with ⟨hm, -⟩ | ⟨hm, -⟩
  · rw [hm]
    exact (h1 a P DxP DyP X hP hDx hDy hNA hE8 hX1 hXlip hXL x y t s ht hs g hg).trans
      (mul_le_mul_left (hmono C1 (le_max_left _ _)) _)
  · rw [hm]
    exact (h2 a P DxP DyP X hP hDx hDy hNA hE8 hX1 hXL x y t s ht hs g hg).trans
      (mul_le_mul_left (hmono C2 (le_max_right _ _)) _)

/-- **Lemma 8.19** (8.60) (AKM 20338-20603): `lemma_8_19_of_grad` with the first two clauses of
`IsParabolicGreenRegular`. -/
theorem lemma_8_19 : lemma_8_19_statement := by
  intro d Λ α β α₁ K CL p hd hΛ hp hα hαβ hβα₁ hK hCL
  obtain ⟨C, hC, h⟩ := lemma_8_19_of_grad d Λ α β α₁ K CL p hd hΛ hp hα hαβ hβα₁ hK hCL
  exact ⟨C, hC, fun a P DxP DyP _ X hP hR => h a P DxP DyP X hP hR.1 hR.2.1⟩

end QSH
