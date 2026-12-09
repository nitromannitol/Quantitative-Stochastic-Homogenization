import QuantitativeStochasticHomogenization.AppD.HeatSquareDensity
import QuantitativeStochasticHomogenization.AppD.HeatSquareLow
import QuantitativeStochasticHomogenization.AppD.MarcinkiewiczInterpolation

/-!
# Appendix D: Proposition D.2 for `α ∈ ℕ`, Step 4 and the assembly

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, proof of Proposition D.2 for `α ∈ ℕ` (AKM.txt 29316-29680). After the reduction to
`α = 0`, the proof shows (D.8),
`‖(∫_0^∞ t^k |∇^k(Φ(t, ·) ∗ f)|² dt/t)^{1/2}‖_{L^q(ℝ^d)} ≤ C ‖f‖_{L^q(ℝ^d)}`, in four steps: Steps 1-2
give `q ∈ (1, 2]` (`heatSquareFunction_lq_le_of_le_two`), Step 3 gives `q ∈ [4, ∞)`, and Step 4
(AKM.txt 29666-29680) gives `q ∈ [2, 4]` by the Marcinkiewicz interpolation theorem between the
exponents `3/2` and `5`.

This file proves Step 4 (`heatSquareFunction_lq_le_of_interpolation`), as printed: the operator
`T f = (∫_0^∞ t^k |∇^k(Φ(t, ·) ∗ f)|² dt/t)^{1/2}` (`heatSquareOp`) is sublinear
(`heatSquareOp_add_le`) and bounded on `L^{3/2}` and on `L^5`, and
`marcinkiewicz_interpolation_strong` gives the bound on `L^q`. The bound of Step 3 at `q = 5` enters
as a hypothesis in the form of Step 3's result (`SmoothHeatSquareBound`).

Then the assembly (`propositionD2_integer_of_step3`): `q ∈ (1, 2]`, `[2, 4]`, `[4, ∞)`; the extension
from smooth compactly supported `f` to `f ∈ L^q` (`heatSquare_lq_le_of_smooth`) and the reduction to
`α = 0` (`heatSquare_lq_le_of_sobolev`) give the approved statement `propositionD2_integer_statement`.
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **Proposition D.2, (D.3)** (AKM.txt 29121-29130), for `q ∈ (1, ∞)` and `α ∈ ℕ` (approved
statement, draft c09, batch b2). -/
def propositionD2_integer_statement (d : ℕ) : Prop :=
  ∀ (α k : ℕ), α < k → ∀ (q : ℝ), 1 < q →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Vec d → ℝ) (g : List (Fin d) → Vec d → ℝ),
      IsSobolevFamilyLp q α u g →
        (∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (k - α) / t) *
            ENNReal.ofReal (heatGradSq k t u x)) ^ (q / 2)) ^ (1 / q) ≤
          ENNReal.ofReal C * sobolevSeminormLp α q g

/-- (D.8) for smooth compactly supported `f`, at the order `k` and the exponent `q`: the form of
the results of Steps 2 and 3. -/
def SmoothHeatSquareBound (d k : ℕ) (q : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    (∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k / t) *
        ENNReal.ofReal (heatGradSq k t f x)) ^ (q / 2)) ^ (1 / q) ≤
      ENNReal.ofReal C * (∫⁻ x, ‖f x‖ₑ ^ q) ^ (1 / q)

/-! ## The operator `T` of Step 4 -/

/-- The operator `T f(x) = (∫_0^∞ t^k |∇^k(Φ(t, ·) ∗ f)(x)|² dt/t)^{1/2}` of Step 4. -/
def heatSquareOp (k : ℕ) (f : Vec d → ℝ) (x : Vec d) : ℝ≥0∞ :=
  (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k / t) * ENNReal.ofReal (heatGradSq k t f x)) ^ (1 / 2 : ℝ)

/-- `∂^w Φ(t, ·) ∗ (f + g) = ∂^w Φ(t, ·) ∗ f + ∂^w Φ(t, ·) ∗ g` for `f ∈ L^p`, `g ∈ L^r`. -/
theorem kconv_heatKernelDeriv_add {k : ℕ} (w : Fin k → Fin d) {t : ℝ} (ht : 0 < t) {p r : ℝ}
    (hp : 1 ≤ p) (hr : 1 ≤ r) {f g : Vec d → ℝ} (hf : MemLp f (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal r) volume) (x : Vec d) :
    kconv (heatKernelDeriv t (List.ofFn w)) (f + g) x =
      kconv (heatKernelDeriv t (List.ofFn w)) f x + kconv (heatKernelDeriv t (List.ofFn w)) g x := by
  obtain ⟨C, hC0, hC⟩ := abs_heatKernelDeriv_ofFn_le (d := d) w
  have hK : Integrable (fun y => heatKernelDeriv t (List.ofFn w) (x - y)) :=
    (integrable_heatKernelDeriv ht _).comp_sub_left x
  have hKc : Continuous (fun y => heatKernelDeriv t (List.ofFn w) (x - y)) :=
    (continuous_heatKernelDeriv t _).comp (continuous_const.sub continuous_id)
  have hKb : ∀ y, |heatKernelDeriv t (List.ofFn w) (x - y)| ≤
      C * (Real.sqrt (2 * t))⁻¹ ^ k * (4 * Real.pi * (2 * t)) ^ (-(d : ℝ) / 2) := fun y =>
    (hC t ht (x - y)).trans (mul_le_mul_of_nonneg_left
      (euclideanHeatKernel_le_const (by positivity) _) (by positivity))
  rw [kconv_apply, kconv_apply, kconv_apply, ← integral_add
    (integrable_mul_of_bound_of_memLp hp hK hKc hKb hf)
    (integrable_mul_of_bound_of_memLp hr hK hKc hKb hg)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [Pi.add_apply, mul_add]

/-- The triangle inequality for the Euclidean norm, `|a + b| ≤ |a| + |b|`, in coordinates. -/
theorem sqrt_sum_sq_add_le {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    Real.sqrt (∑ i, (a i + b i) ^ 2) ≤ Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2) := by
  have hA : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hB : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs : ∑ i, a i * b i ≤ Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2) := by
    rw [← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have hexp : ∑ i, (a i + b i) ^ 2 = ∑ i, a i ^ 2 + 2 * ∑ i, a i * b i + ∑ i, b i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  calc Real.sqrt (∑ i, (a i + b i) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ i, a i ^ 2) + Real.sqrt (∑ i, b i ^ 2)) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [hexp, add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
        linarith
    _ = _ := Real.sqrt_sq (by positivity)

/-- The pointwise form: `(t^k/t |∇^k Φ(t) ∗ (f + g)|²)^{1/2} ≤ (t^k/t |∇^k Φ(t) ∗ f|²)^{1/2} +
(t^k/t |∇^k Φ(t) ∗ g|²)^{1/2}` for `t > 0`. -/
theorem rpow_half_heatGradSq_add_le (k : ℕ) {t : ℝ} (ht : 0 < t) {p r : ℝ} (hp : 1 ≤ p)
    (hr : 1 ≤ r) {f g : Vec d → ℝ} (hf : MemLp f (ENNReal.ofReal p) volume)
    (hg : MemLp g (ENNReal.ofReal r) volume) (x : Vec d) :
    (ENNReal.ofReal (t ^ k / t) * ENNReal.ofReal (heatGradSq k t (f + g) x)) ^ (1 / 2 : ℝ) ≤
      (ENNReal.ofReal (t ^ k / t) * ENNReal.ofReal (heatGradSq k t f x)) ^ (1 / 2 : ℝ) +
        (ENNReal.ofReal (t ^ k / t) * ENNReal.ofReal (heatGradSq k t g x)) ^ (1 / 2 : ℝ) := by
  have hw : 0 ≤ t ^ k / t := by positivity
  have hconv : ∀ h : Vec d → ℝ, (ENNReal.ofReal (t ^ k / t) *
      ENNReal.ofReal (heatGradSq k t h x)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt (t ^ k / t) * Real.sqrt (heatGradSq k t h x)) := fun h => by
    rw [← ENNReal.ofReal_mul hw, ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg hw (heatGradSq_nonneg _ _ _ _)) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul hw]
  rw [hconv, hconv, hconv, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have hsum : heatGradSq k t (f + g) x = ∑ w : Fin k → Fin d,
      (kconv (heatKernelDeriv t (List.ofFn w)) f x +
        kconv (heatKernelDeriv t (List.ofFn w)) g x) ^ 2 := by
    unfold heatGradSq
    exact Finset.sum_congr rfl fun w _ => by rw [kconv_heatKernelDeriv_add w ht hp hr hf hg x]
  rw [hsum]
  exact sqrt_sum_sq_add_le _ _

/-- **`T` is sublinear** (AKM.txt 29671-29672), `T (f + g) ≤ T f + T g`, for `f ∈ L^p`, `g ∈ L^r`:
the pointwise triangle inequality and Minkowski's inequality in `L²(dt/t)`. -/
theorem heatSquareOp_add_le (k : ℕ) {p r : ℝ} (hp : 1 ≤ p) (hr : 1 ≤ r) {f g : Vec d → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) volume) (hg : MemLp g (ENNReal.ofReal r) volume)
    (x : Vec d) : heatSquareOp k (f + g) x ≤ heatSquareOp k f x + heatSquareOp k g x := by
  set F : (Vec d → ℝ) → ℝ → ℝ≥0∞ := fun h t =>
    (ENNReal.ofReal (t ^ k / t) * ENNReal.ofReal (heatGradSq k t h x)) ^ (1 / 2 : ℝ) with hFdef
  have hsq : ∀ h : Vec d → ℝ, heatSquareOp k h x =
      (∫⁻ t in Ioi 0, F h t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := fun h => by
    unfold heatSquareOp
    congr 1
    refine lintegral_congr fun t => ?_
    rw [hFdef, ← ENNReal.rpow_mul]
    norm_num
  have hFm : ∀ h : Vec d → ℝ, AEStronglyMeasurable h volume →
      AEMeasurable (F h) (volume.restrict (Ioi 0)) := fun h hh =>
    (aemeasurable_heatGradSq_time k k hh x).pow_const _
  rw [hsq, hsq, hsq]
  calc (∫⁻ t in Ioi 0, F (f + g) t ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (∫⁻ t in Ioi 0, (F f + F g) t ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact ENNReal.rpow_le_rpow (rpow_half_heatGradSq_add_le k ht hp hr hf hg x) (by norm_num)
    _ ≤ _ := ENNReal.lintegral_Lp_add_le (hFm f hf.aestronglyMeasurable)
        (hFm g hg.aestronglyMeasurable) one_le_two

theorem measurable_heatSquareOp (k : ℕ) {f : Vec d → ℝ} (hf : AEStronglyMeasurable f volume) :
    Measurable (heatSquareOp k f) :=
  (measurable_lintegral_heatGradSq k k hf).pow_const _

/-- `‖T f‖_{L^q} = (∫ (∫_0^∞ t^k |∇^k(Φ(t, ·) ∗ f)|² dt/t)^{q/2})^{1/q}`. -/
theorem eLpNorm_heatSquareOp_eq (k : ℕ) {q : ℝ} (hq0 : 0 < q) {f : Vec d → ℝ}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (heatSquareOp k f) (ENNReal.ofReal q) volume =
      (∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k / t) *
        ENNReal.ofReal (heatGradSq k t f x)) ^ (q / 2)) ^ (1 / q) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    (measurable_heatSquareOp k hf).aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [enorm_eq_self, heatSquareOp, ← ENNReal.rpow_mul]
  congr 1
  ring

/-- **FILL** (the book's "`T` can be extended", AKM.txt 29680, used here at the endpoints): a bound
of Steps 2-3 for smooth compactly supported `f` holds for every `f ∈ L^q` (density and Fatou,
`heatSquare_lq_le_of_smooth`), in the form `‖T f‖_{L^q} ≤ C ‖f‖_{L^q}`. -/
theorem eLpNorm_heatSquareOp_le {k : ℕ} {q : ℝ} (hq : 1 < q) {C : ℝ}
    (hC : ∀ f : Vec d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k / t) *
          ENNReal.ofReal (heatGradSq k t f x)) ^ (q / 2)) ^ (1 / q) ≤
        ENNReal.ofReal C * (∫⁻ x, ‖f x‖ₑ ^ q) ^ (1 / q))
    (f : Vec d → ℝ) (hf : MemLp f (ENNReal.ofReal q) volume) :
    eLpNorm (heatSquareOp k f) (ENNReal.ofReal q) volume ≤
      ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) volume := by
  have hq0 : 0 < q := by linarith
  rw [eLpNorm_heatSquareOp_eq k hq0 hf.aestronglyMeasurable,
    ← lintegral_enorm_rpow_one_div_eq_eLpNorm hq0 hf.aestronglyMeasurable]
  exact heatSquare_lq_le_of_smooth k hq hC f hf

/-! ## Step 4 -/

/-- **Proposition D.2 for `α ∈ ℕ`, Step 4: (D.8) for `q ∈ [2, 4]`** (AKM.txt 29666-29680). The
operator `T` (`heatSquareOp`) is sublinear (`heatSquareOp_add_le`); by the previous steps it is
bounded on `L^{3/2}` (Step 2, `heatSquareFunction_lq_le_of_le_two`) and on `L^5` (Step 3, the
hypothesis `h5`), with the bounds on all of `L^{3/2}` and `L^5` by the FILL
`eLpNorm_heatSquareOp_le`; the Marcinkiewicz interpolation theorem
(`marcinkiewicz_interpolation_strong`) gives `‖T f‖_{L^q} ≤ C ‖f‖_{L^q}` for `q ∈ [2, 4]`, for
every `f ∈ L^q` ("`T` can be extended to a bounded operator on `L^q`"). -/
theorem heatSquareFunction_lq_le_of_interpolation (k : ℕ) (hk : 1 ≤ k)
    (h5 : SmoothHeatSquareBound d k 5) {q : ℝ} (hq2 : 2 ≤ q) (hq4 : q ≤ 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → ℝ, MemLp f (ENNReal.ofReal q) volume →
      (∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k / t) *
          ENNReal.ofReal (heatGradSq k t f x)) ^ (q / 2)) ^ (1 / q) ≤
        ENNReal.ofReal C * (∫⁻ x, ‖f x‖ₑ ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  obtain ⟨C₀, hC₀0, hC₀⟩ := heatSquareFunction_lq_le_of_le_two (d := d) k hk
    (by norm_num : (1 : ℝ) < 3 / 2) (by norm_num)
  obtain ⟨C₁, hC₁0, hC₁⟩ := h5
  set M := marcinkiewiczConstant (3 / 2) 5 q (ENNReal.ofReal C₀) (ENNReal.ofReal C₁) ^ q⁻¹
    with hMdef
  have hM : M ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hq0.le)
    (marcinkiewiczConstant_ne_top (by norm_num) (by norm_num) ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top)
  refine ⟨M.toReal, ENNReal.toReal_nonneg, fun f hf => ?_⟩
  have h := marcinkiewicz_interpolation_strong (μ := volume) (T := heatSquareOp k)
    (p₀ := 3 / 2) (p₁ := 5) (C₀ := ENNReal.ofReal C₀) (C₁ := ENNReal.ofReal C₁)
    (by norm_num) (by linarith) (by linarith)
    (fun g₀ g₁ hg₀ hg₁ => Eventually.of_forall fun x =>
      heatSquareOp_add_le k (by norm_num) (by norm_num) hg₀ hg₁ x)
    (fun g hg => eLpNorm_heatSquareOp_le (by norm_num) hC₀ g hg)
    (fun g hg => eLpNorm_heatSquareOp_le (by norm_num) hC₁ g hg)
    hf (measurable_heatSquareOp k hf.aestronglyMeasurable).aemeasurable
  rw [eLpNorm_heatSquareOp_eq k hq0 hf.aestronglyMeasurable] at h
  rw [lintegral_enorm_rpow_one_div_eq_eLpNorm hq0 hf.aestronglyMeasurable,
    ENNReal.ofReal_toReal hM]
  exact h

/-! ## Assembly -/

/-- (D.8) for every `f ∈ L^q(ℝ^d)`, `q ∈ (1, ∞)`, `k ≥ 1`: Step 2 for `q ∈ (1, 2]`, Step 4 for
`q ∈ [2, 4]`, Step 3 (the hypothesis `h3`) for `q ∈ [4, ∞)`; for Steps 2 and 3 the extension from
smooth compactly supported `f` (`heatSquare_lq_le_of_smooth`). -/
theorem heatSquareFunction_lq_le_of_step3
    (h3 : ∀ k : ℕ, 1 ≤ k → ∀ q : ℝ, 4 ≤ q → SmoothHeatSquareBound d k q)
    (k : ℕ) (hk : 1 ≤ k) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → ℝ, MemLp f (ENNReal.ofReal q) volume →
      (∫⁻ x, (∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ k / t) *
          ENNReal.ofReal (heatGradSq k t f x)) ^ (q / 2)) ^ (1 / q) ≤
        ENNReal.ofReal C * (∫⁻ x, ‖f x‖ₑ ^ q) ^ (1 / q) := by
  by_cases hq2 : q ≤ 2
  · obtain ⟨C, hC0, hC⟩ := heatSquareFunction_lq_le_of_le_two (d := d) k hk hq hq2
    exact ⟨C, hC0, heatSquare_lq_le_of_smooth k hq hC⟩
  by_cases hq4 : q ≤ 4
  · exact heatSquareFunction_lq_le_of_interpolation k hk (h3 k hk 5 (by norm_num))
      (le_of_lt (not_le.mp hq2)) hq4
  · obtain ⟨C, hC0, hC⟩ := h3 k hk q (le_of_lt (not_le.mp hq4))
    exact ⟨C, hC0, heatSquare_lq_le_of_smooth k hq hC⟩

/-- **Proposition D.2, (D.3), for `α ∈ ℕ`**, from Step 3: (D.8) for `k - α ≥ 1` and every
`q ∈ (1, ∞)` (`heatSquareFunction_lq_le_of_step3`) and the reduction to `α = 0`
(`heatSquare_lq_le_of_sobolev`, AKM.txt 29321: "We may assume without loss of generality that
`α = 0`"), with `C = d^α C(k - α, q, d)`. -/
theorem propositionD2_integer_of_step3
    (h3 : ∀ k : ℕ, 1 ≤ k → ∀ q : ℝ, 4 ≤ q → SmoothHeatSquareBound d k q) :
    propositionD2_integer_statement d := by
  intro α k hαk q hq
  obtain ⟨C, hC0, hC⟩ := heatSquareFunction_lq_le_of_step3 h3 (k - α) (by omega) hq
  exact ⟨(Fintype.card (Fin α → Fin d) : ℝ) * C, by positivity,
    fun u g hS => heatSquare_lq_le_of_sobolev hαk.le hq hC u g hS⟩

end QSH
