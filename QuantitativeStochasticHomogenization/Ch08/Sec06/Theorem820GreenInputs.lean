import QuantitativeStochasticHomogenization.Ch08.Sec05.Theorem815Slice
import QuantitativeStochasticHomogenization.Ch08.Sec06.Statements
import QuantitativeStochasticHomogenization.AppE.GreenBoundsOfE1

/-!
# Theorem 8.20: (8.52) and (E.8) in the form of the named input

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 8.6, the inputs of the proof of Theorem 8.20 (AKM 21120-21127) taken from Theorem 8.15
and Proposition E.1.

* `greenGradientDecayAbove_of_lipschitz` ((8.52) in the form `GreenGradientDecayAbove` of
  `Theorem820GreenScaleInputs`): for every Green function `P` whose `x`-gradient `DxP(t, ·, y)` is
  the weak gradient of `P(t, ·, y)` at every time (a hypothesis of `theorem_8_20_statement`), with
  the Nash–Aronson bound (8.47) and the parabolic estimate (8.24) above a scale `X ≥ 1`. The
  8.20 form `‖∇_y P(t, x, ·)‖_{L̲²(B_r(z))}` is written `w ↦ DxP(t, w, x)` (symmetry (E.3)), so it
  is (8.51) at the centre `z` and the pole `x`: `theorem_8_15_first` (AKM 20014-20033, proof
  20097-20131), which uses only the weak `x`-gradient at every time and not the other clauses of
  `IsParabolicGreenRegular`.
* `greenGradientEnergyBound_of_propositionE1` ((E.8) in the form `GreenGradientEnergyBound`): for
  every parabolic Green function, from `propositionE1_statement` through
  `greenBounds_of_propositionE1` (uniqueness), with the `L̲²` norms in `[0, ∞]` of Appendix E turned
  into the root mean squares `vectorRms` (`ofReal_vectorRms_le_spaceTimeMeanLpNorm_two`).
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The root mean square and the normalized `L²` norm in `[0, ∞]` -/

/-- `‖G‖_{L̲²(V)}` as a root mean square is at most the normalized `L²` norm in `[0, ∞]`, with no
integrability hypothesis (if `|G|²` is not integrable on `V` the root mean square is `0`). -/
theorem ofReal_vectorRms_le_spaceTimeMeanLpNorm_two {V : Set (Vec d × ℝ)} (hV0 : volume V ≠ 0)
    (G : Vec d × ℝ → Vec d) :
    ENNReal.ofReal (vectorRms volume V G) ≤
      spaceTimeMeanLpNorm V 2 (fun z => euclideanNorm (G z)) := by
  by_cases hI : Integrable (fun z => euclideanSq (G z)) (volume.restrict V)
  · refine le_of_eq ?_
    unfold spaceTimeMeanLpNorm
    have hsq : ∀ z, euclideanNorm (G z) ^ 2 = euclideanSq (G z) := fun z => by
      rw [euclideanNorm, Real.sq_sqrt (euclideanSq_nonneg' _)]
    have hm : AEStronglyMeasurable (fun z => euclideanNorm (G z)) (volume.restrict V) := by
      have h := hI.aestronglyMeasurable.aemeasurable.sqrt.aestronglyMeasurable
      refine h.congr (ae_of_all _ fun z => ?_)
      simp only [euclideanNorm]
    have hg : MemLp (fun z => euclideanNorm (G z)) 2 (volume.restrict V) :=
      (memLp_two_iff_integrable_sq hm).2 (hI.congr (ae_of_all _ fun z => (hsq z).symm))
    have hint : ∫ z in V, ‖euclideanNorm (G z)‖ ^ (2 : ℝ) = ∫ z in V, euclideanSq (G z) :=
      integral_congr_ae (ae_of_all _ fun z => by
        dsimp only
        rw [Real.norm_of_nonneg (euclideanNorm_nonneg _), Real.rpow_two, hsq])
    rw [(hg.smul_measure (ENNReal.inv_ne_top.2 hV0)).eLpNorm_eq_integral_rpow_norm two_ne_zero
      ENNReal.ofNat_ne_top, integral_smul_measure, ENNReal.toReal_ofNat, hint, vectorRms,
      setAverage_eq, ENNReal.toReal_inv, ← measureReal_def, Real.sqrt_eq_rpow, one_div]
  · have h0 : vectorRms volume V G = 0 := by
      rw [vectorRms, setAverage_eq, integral_undef hI, smul_zero, Real.sqrt_zero]
    rw [h0, ENNReal.ofReal_zero]
    exact zero_le

/-- `|Q_r(t, x)| ≠ 0` for `r > 0`. -/
private theorem volume_backwardCylinder_ne_zero_t820 (x : Vec d) {t r : ℝ} (hr : 0 < r) :
    volume (backwardCylinder x t r) ≠ 0 := by
  rw [backwardCylinder, Measure.volume_eq_prod, Measure.prod_prod]
  refine mul_ne_zero (volume_ball_pos x hr).ne' ?_
  rw [Real.volume_Ioo]
  exact (ENNReal.ofReal_pos.2 (by nlinarith [sq_nonneg r, pow_pos hr 2])).ne'

/-! ## (E.8) in the form `GreenGradientEnergyBound` -/

/-- **(E.8) of Proposition E.1 in the form of the named input of Theorem 8.20**: for every
parabolic Green function `G`, every `α ∈ (0, Λ⁻¹)`, `t > 0`, `x, y` and `r ∈ (0, √t/2]`,
`r (‖∇ₓG(·, ·, y)‖_{L̲²(Q_r(t, x))} + ‖∇_yG(·, x, ·)‖_{L̲²(Q_r(t, y))}) ≤ CE(α) t^{-d/2}
exp(-α|x - y|²/(4t))`, from `propositionE1_statement` (AKM 30198-30237, (E.8)) through the
uniqueness of the Green function (`greenBounds_of_propositionE1`), with `CE(α) = max(C(α), 0)`
for the constant `C(α)` of E.1. -/
theorem greenGradientEnergyBound_of_propositionE1 {Λ : ℝ} (hE1 : propositionE1_statement d Λ) :
    ∃ CE : ℝ → ℝ, (∀ α, 0 ≤ CE α) ∧ ∀ (a : CoefficientField d Λ) (G : ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : ℝ → Vec d → Vec d → Vec d), IsParabolicGreenFunction a G DxG DyG →
      ∀ α : ℝ, 0 < α → α < Λ⁻¹ → GreenGradientEnergyBound DxG DyG α (CE α) := by
  obtain ⟨C, hC⟩ := greenBounds_of_propositionE1 hE1
  refine ⟨fun α => max (C α) 0, fun α => le_max_right _ _,
    fun a G DxG DyG hG α hα hαΛ t x y ht r hr hrt => ?_⟩
  have h8 := (hC a G DxG DyG hG α ⟨hα, hαΛ⟩ t ht x y).2 r ⟨hr, hrt⟩
  set E := t ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (x - y)) / (4 * t)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hEeq : C α * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t)) =
      C α * E := by rw [hE, neg_mul]; ring
  rw [hEeq] at h8
  set A := vectorRms volume (backwardCylinder x t r) (fun z => DxG z.2 z.1 y)
  set B := vectorRms volume (backwardCylinder y t r) (fun z => DyG z.2 x z.1)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hle : ENNReal.ofReal (r * (A + B)) ≤ ENNReal.ofReal (C α * E) := by
    rw [ENNReal.ofReal_mul hr.le, ENNReal.ofReal_add hA hB]
    refine le_trans ?_ h8
    gcongr
    · exact ofReal_vectorRms_le_spaceTimeMeanLpNorm_two
        (volume_backwardCylinder_ne_zero_t820 x hr) _
    · exact ofReal_vectorRms_le_spaceTimeMeanLpNorm_two
        (volume_backwardCylinder_ne_zero_t820 y hr) _
  have hmax : C α * E ≤ max (C α) 0 * E := mul_le_mul_of_nonneg_right (le_max_left _ _) hE0
  have hgoal : r * (A + B) ≤ max (C α) 0 * E := by
    rcases (ENNReal.ofReal_le_ofReal_iff'.1 hle) with h | h
    · exact h.trans hmax
    · exact h.trans (mul_nonneg (le_max_right _ _) hE0)
  calc r * (A + B) ≤ max (C α) 0 * E := hgoal
    _ = max (C α) 0 * t ^ (-(d : ℝ) / 2) *
        Real.exp (-(α * euclideanSq (x - y)) / (4 * t)) := by rw [hE]; ring

/-! ## (8.52) in the form `GreenGradientDecayAbove` -/

/-- **(8.52) in the form of the named input of Theorem 8.20**, from (8.51) at the centre `z` and
the pole `x` (`theorem_8_15_first`, AKM 20014-20033, proof 20097-20131, with erratum 8.5-c as
there): for `d ≥ 2`, `Λ ≥ 1`, the Nash–Aronson constants `CA` and `CL > 0` there are constants
`CG(α) > 0` such that for every Green function `P` whose `x`-gradient is the weak gradient at every
time, with `|P(t, x, y)| ≤ CA(α) t^{-d/2} exp(-α|x - y|²/(4t))` for every `α ∈ (0, Λ⁻¹)` and the
parabolic estimate (8.24) above `X ≥ 1` with constant `CL`, `GreenGradientDecayAbove Λ DxP X CG`
holds. The exponent of (8.47) used for a given `α` is `α₁ = (α + Λ⁻¹)/2`. -/
theorem greenGradientDecayAbove_of_lipschitz {Λ : ℝ} (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) (CA : ℝ → ℝ)
    {CL : ℝ} (hCL : 0 < CL) :
    ∃ CG : ℝ → ℝ, (∀ α, 0 < CG α) ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
      (DxP DyP : ℝ → Vec d → Vec d → Vec d) (X : Vec d → ℝ),
      IsParabolicGreenFunction a P DxP DyP →
      (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
      IsNashAronsonBounded Λ P CA → (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
      GreenGradientDecayAbove Λ DxP X CG := by
  have hΛ0 : 0 < Λ⁻¹ := inv_pos.2 (by linarith)
  have H : ∀ α : ℝ, ∃ C : ℝ, 0 < C ∧ (0 < α → α < Λ⁻¹ →
      ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
        (DxP DyP : ℝ → Vec d → Vec d → Vec d) (X : Vec d → ℝ),
        IsParabolicGreenFunction a P DxP DyP →
        (∀ t y, 0 < t → HasWeakGradient univ (fun x => P t x y) (fun x => DxP t x y)) →
        IsNashAronsonBounded Λ P CA → (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
        (∀ (x y : Vec d) (t : ℝ), 0 < t → X x ≤ Real.sqrt t →
          ∀ r : ℝ, X x ≤ r → r ≤ Real.sqrt t →
            MemLp (fun x' => DxP t x' y) 2 (volume.restrict (ball x r)) ∧
            setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DxP t x' y)) ≤
              ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
                Real.exp (-(α * euclideanSq (x - y)) / (4 * t))))) := by
    intro α
    by_cases hα : 0 < α ∧ α < Λ⁻¹
    · set α₁ := (α + Λ⁻¹) / 2 with hα₁
      have hαα : α < α₁ := by rw [hα₁]; linarith [hα.2]
      have hα₁Λ : α₁ < Λ⁻¹ := by rw [hα₁]; linarith [hα.2]
      have hα₁0 : 0 < α₁ := hα.1.trans hαα
      obtain ⟨C, hC, h⟩ := theorem_8_15_first d Λ α α₁ (max (CA α₁) 1) CL hd hΛ hα.1 hαα
        (lt_of_lt_of_le one_pos (le_max_right _ _)) hCL
      refine ⟨C, hC, fun _ _ a P DxP DyP X hP hRx hNA hX1 hX => h a P DxP DyP X hP hRx ?_ hX1 hX⟩
      intro t x y ht
      refine (hNA α₁ hα₁0 hα₁Λ t ht x y).trans ?_
      unfold gaussianDecay
      have : 0 ≤ t ^ (-(d : ℝ) / 2) * Real.exp (-(α₁ * euclideanSq (x - y)) / (4 * t)) := by
        positivity
      calc CA α₁ * (t ^ (-(d : ℝ) / 2) * Real.exp (-(α₁ * euclideanSq (x - y)) / (4 * t)))
          ≤ max (CA α₁) 1 * (t ^ (-(d : ℝ) / 2) *
              Real.exp (-(α₁ * euclideanSq (x - y)) / (4 * t))) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) this
        _ = _ := by ring
    · exact ⟨1, one_pos, fun h1 h2 => absurd ⟨h1, h2⟩ hα⟩
  choose CG hCG0 hCG using H
  refine ⟨CG, hCG0, fun a P DxP DyP X hP hRx hNA hX1 hX α hα hαΛ t ht x z r hXr hr => ?_⟩
  obtain ⟨h1, h2⟩ := hCG α hα hαΛ a P DxP DyP X hP hRx hNA hX1 hX z x t ht (hXr.trans hr) r hXr hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos ((hX1 z).trans hXr)
  refine ⟨h1, ?_⟩
  rw [setMeanLpNorm_eq_ofReal_vectorRms (volume_ball_pos z hr0).ne' (memLp_pi_iff.1 h1)] at h2
  have hrhs : 0 ≤ CG α * t ^ (-(d : ℝ) / 2 - 1 / 2) *
      Real.exp (-(α * euclideanSq (z - x)) / (4 * t)) :=
    mul_nonneg (mul_nonneg (hCG0 α).le (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le
  refine ((ENNReal.ofReal_le_ofReal_iff hrhs).1 h2).trans (le_of_eq ?_)
  unfold gaussianDecay
  rw [show -(d : ℝ) / 2 - 1 / 2 = -(1 : ℝ) / 2 + -(d : ℝ) / 2 by ring, Real.rpow_add ht]
  ring

end QSH
