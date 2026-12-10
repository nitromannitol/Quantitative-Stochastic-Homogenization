import QuantitativeStochasticHomogenization.Ch08.Sec05.Statements
import QuantitativeStochasticHomogenization.AppA.AlmostSureOsBound
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialBallVolume

/-!
# Section 8.5: (8.54), the random form of (8.51) (Remark 8.18)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 8, Section 8.5: (8.54) in Theorem 8.15 (AKM.txt 20054-20061) and its proof in Remark 8.18
(AKM.txt 20279-20336).

The statement `theorem_8_15_random_statement` needs the random scale `X_{σd/2}` of Theorem 8.7:
(8.24) holds above it at every centre, and `X_{σd/2}(x)^{d/2} ≤ O_σ(C)`. The library has no proof
of Theorem 8.7 (Section 8.3). So this module proves the reduction `theorem_8_15_random_of_scale`,
from three explicit hypotheses, each a `def` with its source:
* `Theorem87Scale`: the random scale of Theorem 8.7 (AKM 20283-20330);
* `Theorem815FirstSecond`: (8.51) and (8.52), word for word the first two conjuncts of
  `theorem_8_15_statement` (the conclusion of `theorem_8_15_first_second`, p30m5);
* `GreenSliceLargeBound`: the deterministic large-radius bound of erratum 8.5-c (ii)
  (`green_slice_large`, p30m5), the crude bound of step 1 of Remark 8.18.

Route (Remark 8.18), at fixed `x, y`, `t ≥ 1`, with `E = t^{-d/2-1/2} exp(-α|x-y|²/(4t))`:
* step 1 (20281-20286), the crude bound: `‖∇ₓP(t, ·, y)‖_{L̲²(B_{√t}(x))} ≤ C₁ E` for every `a`;
* step 3 (20291-20297), `√t ≥ X(x)`: (8.51) at `r = X(x)` gives the bound on `B_{X(x)}(x)`;
* step 2 (20287-20290), `√t ≤ X(x)`: the crude bound on `B_{√t}(x)`, with `√t ≤ X(x)`;
* in both cases a ball `B_R(x)` with `1 ≤ R ≤ X(x)` carries the bound `max(C, C₁) E`, and
  `‖f‖_{L̲²(B_1(x))} ≤ R^{d/2} ‖f‖_{L̲²(B_R(x))}` (`setMeanLpNorm_ball_one_le`). So
  `‖∇ₓP(t, ·, y)‖_{L̲²(B_1(x))} ≤ max(C, C₁) X(x)^{d/2} E` almost surely, and `X(x)^{d/2} ≤ O_σ(C₀)`
  gives (8.54).

The print splits with the indicators `1{√t ≶ X(x)}` and adds two `O_σ` bounds
(`1{√t ≤ X} ≤ O_σ(C t^{-d/4})`). The pointwise bound by `X(x)^{d/2}` in both cases gives the same
conclusion with one `O_σ` bound and no addition (valid for every `σ > 0`). Step 4 of the print
(`1 ≤ t ≤ C(α, Λ)`) is not needed: the crude bound holds for every `t > 0`.

The exponent is `α₁ = (α + Λ⁻¹)/2` and the constant `max(K(α₁), 1)` (Nash–Aronson bounds are
monotone in the constant), as in the docstring of `theorem_8_15_statement`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Pointwise

noncomputable section

namespace QSH

namespace Theorem815Random

variable {d : ℕ}

/-! ## The hypotheses -/

/-- **The random scale of Theorem 8.7** (AKM 20283-20330, the scale `X_{σd/2}` used in Remark 8.18):
for `d ≥ 2`, `Λ ≥ 1` and `σ ∈ (0, 2)` there are `CL, C₀ > 0` such that for every law satisfying
(0.10)-(0.11) there is a jointly measurable `X ≥ 1` above which the parabolic estimate (8.24) holds
at every centre with constant `CL`, for almost every `a`, and with `X(x)^{d/2} ≤ O_σ(C₀)` at every
`x`. This is Theorem 8.7 with Remark 8.14; it is not in the library (Section 8.3). -/
def Theorem87Scale : Prop :=
  ∀ (d : ℕ) (Λ σ : ℝ), 2 ≤ d → 1 ≤ Λ → 0 < σ → σ < 2 →
  ∃ CL C₀ : ℝ, 0 < CL ∧ 0 < C₀ ∧ ∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
    ∃ X : CoefficientField d Λ → Vec d → ℝ, Measurable (Function.uncurry X) ∧
      (∀ a x, 1 ≤ X a x) ∧ (∀ᵐ a ∂Pr, ParabolicLipschitzEstimateAbove a (X a) CL) ∧
      ∀ x, OsBound Pr (fun a => X a x ^ ((d : ℝ) / 2)) σ C₀

/-- **(8.51) and (8.52)**: the first two conjuncts of `theorem_8_15_statement`, word for word, the
conclusion of `theorem_8_15_first_second` (p30m5). -/
def Theorem815FirstSecond : Prop :=
  ∀ (d : ℕ) (Λ α α₁ K CL : ℝ), 2 ≤ d → 1 ≤ Λ → 0 < α → α < α₁ → 0 < K → 0 < CL →
  ∃ C : ℝ, 0 < C ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
    (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d) (X : Vec d → ℝ),
    IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
    NashAronsonUpperBound P α₁ K →
    (∀ x, 1 ≤ X x) → ParabolicLipschitzEstimateAbove a X CL →
    (∀ (x y : Vec d) (t : ℝ), 0 < t → X x ≤ Real.sqrt t →
      ∀ r : ℝ, X x ≤ r → r ≤ Real.sqrt t →
        MemLp (fun x' => DxP t x' y) 2 (volume.restrict (ball x r)) ∧
        setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DxP t x' y)) ≤
          ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * t)))) ∧
    (∀ (x y : Vec d) (t : ℝ), 0 < t → X y ≤ Real.sqrt t →
      ∀ r : ℝ, X y ≤ r → r ≤ Real.sqrt t →
        MemLp (fun y' => DyP t x y') 2 (volume.restrict (ball y r)) ∧
        setMeanLpNorm volume (ball y r) 2 (fun y' => euclideanNorm (DyP t x y')) ≤
          ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2 - 1 / 2) *
            Real.exp (-(α * euclideanSq (x - y)) / (4 * t))))

/-- **The deterministic large-radius bound** (erratum 8.5-c (ii), `green_slice_large`, p30m5), the
crude bound of step 1 of Remark 8.18 (AKM 20281-20286): for `t > 0` and `r ∈ [√t/8, √t]`,
`‖∇ₓP(t, ·, y)‖_{L̲²(B_r(x))} ≤ C₁ t^{-d/2} exp(-α|x-y|²/(4t)) / √t`, with `C₁(α, α₁, K, d, Λ)`.
No scale enters. -/
def GreenSliceLargeBound : Prop :=
  ∀ (d : ℕ) (Λ α α₁ K : ℝ), 2 ≤ d → 1 ≤ Λ → 0 < α → α < α₁ → 0 < K →
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (a : CoefficientField d Λ) (P : ℝ → Vec d → Vec d → ℝ)
    (DxP DyP : ℝ → Vec d → Vec d → Vec d) (DDP : ℝ → Vec d → Vec d → Mat d),
    IsParabolicGreenFunction a P DxP DyP → IsParabolicGreenRegular a P DxP DyP DDP →
    NashAronsonUpperBound P α₁ K →
    ∀ (x y : Vec d) (t : ℝ), 0 < t → ∀ r : ℝ, Real.sqrt t / 8 ≤ r → r ≤ Real.sqrt t →
      MemLp (fun x' => DxP t x' y) 2 (volume.restrict (ball x r)) ∧
      setMeanLpNorm volume (ball x r) 2 (fun x' => euclideanNorm (DxP t x' y)) ≤
        ENNReal.ofReal (C₁ * t ^ (-(d : ℝ) / 2) *
          Real.exp (-(α * euclideanSq (x - y)) / (4 * t)) / Real.sqrt t)

/-! ## Balls -/

theorem euclideanNorm_smul_rand (c : ℝ) (v : Vec d) :
    euclideanNorm (c • v) = |c| * euclideanNorm v := by
  have h : euclideanSq (c • v) = c ^ 2 * euclideanSq v := by
    simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [euclideanNorm, euclideanNorm, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem continuous_euclideanNorm_rand : Continuous (euclideanNorm : Vec d → ℝ) := by
  unfold euclideanNorm euclideanSq dot
  fun_prop

theorem ball_mono_radius (x : Vec d) {r R : ℝ} (h : r ≤ R) : ball x r ⊆ ball x R :=
  fun z hz => show euclideanNorm (z - x) < R from
    lt_of_lt_of_le (show euclideanNorm (z - x) < r from hz) h

/-- `|B_R(x)| = R^d |B_1|`. -/
theorem volume_ball_eq (x : Vec d) {R : ℝ} (hR : 0 < R) :
    volume (ball x R) = ENNReal.ofReal (R ^ d) * volume (ball (0 : Vec d) 1) := by
  have h1 : ball x R = (fun z => z + -x) ⁻¹' ball (0 : Vec d) R := by
    ext z
    show euclideanNorm (z - x) < R ↔ euclideanNorm (z + -x - 0) < R
    rw [sub_zero, ← sub_eq_add_neg]
  have h2 : ball (0 : Vec d) R = R • ball (0 : Vec d) 1 := by
    ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR.ne']
    show euclideanNorm (z - 0) < R ↔ euclideanNorm (R⁻¹ • z - 0) < 1
    rw [sub_zero, sub_zero, euclideanNorm_smul_rand, abs_of_pos (inv_pos.2 hR),
      inv_mul_lt_iff₀ hR, mul_one]
  rw [h1, measure_preimage_add_right, h2, Measure.addHaar_smul, Module.finrank_fin_fun,
    abs_of_pos (pow_pos hR d)]

/-- **The volume comparison**: for `R ≥ 1`,
`‖f‖_{L̲²(B_1(x))} ≤ R^{d/2} ‖f‖_{L̲²(B_R(x))}`, since `|B_R| = R^d |B_1|`. -/
theorem setMeanLpNorm_ball_one_le (f : Vec d → ℝ) (x : Vec d) {R : ℝ} (hR : 1 ≤ R)
    (hf : AEStronglyMeasurable f (volume.restrict (ball x R))) :
    setMeanLpNorm volume (ball x 1) 2 f ≤
      ENNReal.ofReal (R ^ ((d : ℝ) / 2)) * setMeanLpNorm volume (ball x R) 2 f := by
  have hR0 : 0 < R := by linarith
  have hpos := ball_volume_pos_finite d 1 one_pos
  rw [measureReal_def] at hpos
  have hV1 : volume (ball x 1) = volume (ball (0 : Vec d) 1) := by
    rw [volume_ball_eq x one_pos, one_pow, ENNReal.ofReal_one, one_mul]
  have hVR := volume_ball_eq x hR0
  have hc0 : ENNReal.ofReal (R ^ d) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hR0 d)).ne'
  have hct : ENNReal.ofReal (R ^ d) ≠ ⊤ := ENNReal.ofReal_ne_top
  have he : ((1 : ℝ≥0∞) / 2).toReal = 1 / 2 := by
    rw [ENNReal.toReal_div]
    norm_num
  have h1 : ENNReal.ofReal (R ^ ((d : ℝ) / 2)) = ENNReal.ofReal (R ^ d) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hR0.le d) (show (0 : ℝ) ≤ 1 / 2 by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    congr 2
    ring
  have hkey : ENNReal.ofReal (R ^ ((d : ℝ) / 2)) *
      (ENNReal.ofReal (R ^ d) * volume (ball (0 : Vec d) 1))⁻¹ ^ (1 / 2 : ℝ) =
        (volume (ball (0 : Vec d) 1))⁻¹ ^ (1 / 2 : ℝ) := by
    rw [h1, ← ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 1 / 2 by norm_num),
      ENNReal.mul_inv (Or.inl hc0) (Or.inl hct), ← mul_assoc, ENNReal.mul_inv_cancel hc0 hct,
      one_mul]
  have hsub := Measure.restrict_mono_set volume (ball_mono_radius x hR)
  have hf1 : AEStronglyMeasurable f (volume.restrict (ball x 1)) := hf.mono_measure hsub
  have hmono : eLpNorm f 2 (volume.restrict (ball x 1)) ≤
      eLpNorm f 2 (volume.restrict (ball x R)) :=
    eLpNorm_mono_measure f hsub
  unfold setMeanLpNorm
  rw [eLpNorm_smul_measure_of_ne_top (p := 2) (by norm_num) f (hf := hf1),
    eLpNorm_smul_measure_of_ne_top (p := 2) (by norm_num) f (hf := hf), hV1, hVR, he,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, hkey]
  gcongr

/-! ## The deterministic split -/

/-- **Steps 2 and 3 of Remark 8.18, deterministic form.** Let `X ≥ 1`, `t ≥ 1`. Suppose that the
bound `C E` holds on `B_X(x)` when `X ≤ √t` ((8.51) at `r = X`), and that `C₁ E` holds on
`B_{√t}(x)` (the crude bound). Then `‖g‖_{L̲²(B_1(x))} ≤ max(C, C₁) X^{d/2} E`. -/
theorem slice_one_le_of_split {g : Vec d → Vec d} {x : Vec d} {t X C C₁ E : ℝ} (ht : 1 ≤ t)
    (hX : 1 ≤ X) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hsmall : X ≤ Real.sqrt t → MemLp g 2 (volume.restrict (ball x X)) ∧
      setMeanLpNorm volume (ball x X) 2 (fun x' => euclideanNorm (g x')) ≤
        ENNReal.ofReal (C * E))
    (hcrude : MemLp g 2 (volume.restrict (ball x (Real.sqrt t))) ∧
      setMeanLpNorm volume (ball x (Real.sqrt t)) 2 (fun x' => euclideanNorm (g x')) ≤
        ENNReal.ofReal (C₁ * E)) :
    MemLp g 2 (volume.restrict (ball x 1)) ∧
      (setMeanLpNorm volume (ball x 1) 2 (fun x' => euclideanNorm (g x'))).toReal ≤
        max C C₁ * X ^ ((d : ℝ) / 2) * E := by
  obtain ⟨R, hR1, hRX, hmem, hbd⟩ : ∃ R : ℝ, 1 ≤ R ∧ R ≤ X ∧
      MemLp g 2 (volume.restrict (ball x R)) ∧
      setMeanLpNorm volume (ball x R) 2 (fun x' => euclideanNorm (g x')) ≤
        ENNReal.ofReal (max C C₁ * E) := by
    rcases le_total X (Real.sqrt t) with h | h
    · obtain ⟨h1, h2⟩ := hsmall h
      exact ⟨X, hX, le_rfl, h1, h2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hE))⟩
    · exact ⟨Real.sqrt t, Real.one_le_sqrt.2 ht, h, hcrude.1, hcrude.2.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hE))⟩
  refine ⟨hmem.mono_measure (Measure.restrict_mono_set volume (ball_mono_radius x hR1)), ?_⟩
  have h1 := setMeanLpNorm_ball_one_le (fun x' => euclideanNorm (g x')) x hR1
    (continuous_euclideanNorm_rand.comp_aestronglyMeasurable hmem.aestronglyMeasurable)
  have hmax : 0 ≤ max C C₁ := le_max_of_le_left hC
  have hM : 0 ≤ max C C₁ * E := mul_nonneg hmax hE
  have hR0 : 0 ≤ R ^ ((d : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  have hRd : R ^ ((d : ℝ) / 2) ≤ X ^ ((d : ℝ) / 2) :=
    Real.rpow_le_rpow (by linarith) hRX (by positivity)
  have hX0 : 0 ≤ X ^ ((d : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg hmax hX0) hE) ?_
  calc setMeanLpNorm volume (ball x 1) 2 (fun x' => euclideanNorm (g x'))
      ≤ ENNReal.ofReal (R ^ ((d : ℝ) / 2)) *
          setMeanLpNorm volume (ball x R) 2 (fun x' => euclideanNorm (g x')) := h1
    _ ≤ ENNReal.ofReal (R ^ ((d : ℝ) / 2)) * ENNReal.ofReal (max C C₁ * E) := by
        gcongr
    _ = ENNReal.ofReal (R ^ ((d : ℝ) / 2) * (max C C₁ * E)) := (ENNReal.ofReal_mul hR0).symm
    _ ≤ ENNReal.ofReal (max C C₁ * X ^ ((d : ℝ) / 2) * E) :=
        ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_right hRd hM])

/-! ## Auxiliary facts -/

/-- The Nash–Aronson bound is monotone in its constant. -/
theorem nashAronson_mono {P : ℝ → Vec d → Vec d → ℝ} {α K K' : ℝ}
    (h : NashAronsonUpperBound P α K) (hK : K ≤ K') : NashAronsonUpperBound P α K' :=
  fun t x y ht => (h t x y ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg ht.le _)) (Real.exp_pos _).le)

/-- `t^a / √t = t^{a - 1/2}`. -/
theorem rpow_div_sqrt {t : ℝ} (ht : 0 < t) (a : ℝ) : t ^ a / Real.sqrt t = t ^ (a - 1 / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_sub ht]

/-- The normalized norm on `B_1(x)` of `|∇ₓP_a(t, ·, y)|` is measurable in `a`. -/
theorem measurable_setMeanLpNorm {Λ : ℝ} {D : CoefficientField d Λ → Vec d → Vec d}
    (hD : Measurable fun q : CoefficientField d Λ × Vec d => D q.1 q.2) (x : Vec d) :
    Measurable fun a : CoefficientField d Λ =>
      (setMeanLpNorm volume (ball x 1) 2 (fun x' => euclideanNorm (D a x'))).toReal := by
  have hnc : Continuous (euclideanNorm : Vec d → ℝ) := continuous_euclideanNorm_rand
  have h1 : Measurable fun q : CoefficientField d Λ × Vec d =>
      ‖euclideanNorm (D q.1 q.2)‖ₑ ^ (2 : ℝ≥0∞).toReal :=
    ((hnc.measurable.comp hD).enorm).pow_const _
  have h2 := (h1.lintegral_prod_right'
    (ν := (volume (ball x 1))⁻¹ • volume.restrict (ball x 1))).pow_const
      (1 / (2 : ℝ≥0∞).toReal)
  have e : (fun a : CoefficientField d Λ =>
      setMeanLpNorm volume (ball x 1) 2 (fun x' => euclideanNorm (D a x'))) = fun a =>
        (∫⁻ x', ‖euclideanNorm (D a x')‖ₑ ^ (2 : ℝ≥0∞).toReal
          ∂((volume (ball x 1))⁻¹ • volume.restrict (ball x 1))) ^ (1 / (2 : ℝ≥0∞).toReal) := by
    funext a
    have hm : AEStronglyMeasurable (fun x' => euclideanNorm (D a x'))
        ((volume (ball x 1))⁻¹ • volume.restrict (ball x 1)) :=
      (hnc.measurable.comp
        (show Measurable (Function.uncurry D) from hD).of_uncurry_left).aestronglyMeasurable
    rw [setMeanLpNorm, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]
    all_goals first | rfl | exact hm
  have h3 : Measurable fun a : CoefficientField d Λ =>
      setMeanLpNorm volume (ball x 1) 2 (fun x' => euclideanNorm (D a x')) := by
    rw [e]
    exact h2
  exact h3.ennreal_toReal

end Theorem815Random

open Theorem815Random in
/-- **(8.54), the random form of (8.51) (Remark 8.18)**, from the random scale of Theorem 8.7
(`Theorem87Scale`), (8.51)-(8.52) (`Theorem815FirstSecond`, p30m5) and the crude large-radius bound
(`GreenSliceLargeBound`, p30m5). The constant is `max(C, C₁) C₀`: `C` of (8.51) and `C₁` of the
crude bound for `α₁ = (α + Λ⁻¹)/2` and the constant `max(K(α₁), 1)`, and `C₀` of the scale. -/
theorem theorem_8_15_random_of_scale (h87 : Theorem87Scale) (h815 : Theorem815FirstSecond)
    (hlarge : GreenSliceLargeBound) : theorem_8_15_random_statement := by
  intro d Λ σ α K hd hΛ hσ hσ2 hα hαΛ
  have hΛpos : 0 < Λ⁻¹ := inv_pos.2 (by linarith)
  obtain ⟨α₁, hα₁⟩ : ∃ α₁ : ℝ, α₁ = (α + Λ⁻¹) / 2 := ⟨_, rfl⟩
  have hαα₁ : α < α₁ := by rw [hα₁]; linarith
  have hα₁Λ : α₁ < Λ⁻¹ := by rw [hα₁]; linarith
  have hα₁0 : 0 < α₁ := by linarith
  have hK' : 0 < max (K α₁) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨CL, C₀, hCL, hC₀, hscale⟩ := h87 d Λ σ hd hΛ hσ hσ2
  obtain ⟨C, hC, h51⟩ := h815 d Λ α α₁ (max (K α₁) 1) CL hd hΛ hα hαα₁ hK' hCL
  obtain ⟨C₁, hC₁, hcr⟩ := hlarge d Λ α α₁ (max (K α₁) 1) hd hΛ hα hαα₁ hK'
  refine ⟨max C C₁ * C₀, mul_pos (lt_max_of_lt_left hC) hC₀, ?_⟩
  intro Pr hPr P DxP DyP DDP hG hR hNA hmeas x y t ht
  obtain ⟨X, -, hX1, hXL, hXos⟩ := hscale Pr hPr
  have ht0 : 0 < t := by linarith
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = t ^ (-(d : ℝ) / 2 - 1 / 2) *
      Real.exp (-(α * euclideanSq (x - y)) / (4 * t)) := ⟨_, rfl⟩
  have hE0 : 0 < E := by
    rw [hEdef]
    exact mul_pos (Real.rpow_pos_of_pos ht0 _) (Real.exp_pos _)
  have hdet : ∀ᵐ a ∂Pr, MemLp (fun x' => DxP a t x' y) 2 (volume.restrict (ball x 1)) ∧
      (setMeanLpNorm volume (ball x 1) 2 (fun x' => euclideanNorm (DxP a t x' y))).toReal ≤
        max C C₁ * X a x ^ ((d : ℝ) / 2) * E := by
    filter_upwards [hXL] with a hLa
    have hNAa := nashAronson_mono (hNA a α₁ hα₁0 hα₁Λ) (le_max_left (K α₁) 1)
    have h1 := (h51 a (P a) (DxP a) (DyP a) (DDP a) (X a) (hG a) (hR a) hNAa (hX1 a) hLa).1
    have h2 := hcr a (P a) (DxP a) (DyP a) (DDP a) (hG a) (hR a) hNAa x y t ht0 (Real.sqrt t)
      (by have := Real.sqrt_nonneg t; linarith) le_rfl
    refine slice_one_le_of_split ht (hX1 a x) hE0.le hC.le (fun h => ?_) ⟨h2.1, h2.2.trans_eq ?_⟩
    · obtain ⟨hm, hb⟩ := h1 x y t ht0 h (X a x) le_rfl h
      exact ⟨hm, hb.trans_eq (by rw [mul_assoc, hEdef])⟩
    · congr 1
      rw [hEdef, ← rpow_div_sqrt ht0]
      ring
  refine ⟨hdet.mono fun a ha => ha.1, ?_⟩
  have hc : 0 < max C C₁ * E := mul_pos (lt_max_of_lt_left hC) hE0
  have hos := (hXos x).const_mul hc
  have hFm := measurable_setMeanLpNorm (D := fun a x' => DxP a t x' y) (hmeas t y) x
  refine ((hos.aeOsBound_of_ae_eq (Filter.EventuallyEq.refl _ _)).of_le_ae hFm.aemeasurable
    ?_).mono_scale (le_of_eq ?_)
  · filter_upwards [hdet] with a ha
    nlinarith [ha.2]
  · rw [hEdef]
    ring

end QSH
