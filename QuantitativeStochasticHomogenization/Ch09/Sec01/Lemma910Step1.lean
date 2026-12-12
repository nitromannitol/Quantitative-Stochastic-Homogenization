import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma95Of
import QuantitativeStochasticHomogenization.Ch09.Sec01.QuenchedGreenGradientStatement
import QuantitativeStochasticHomogenization.Ch04.Opening
import QuantitativeStochasticHomogenization.Ch02.Sec03.HomogenizedInverse
import QuantitativeStochasticHomogenization.Ch02.Sec01.Theorem24
import QuantitativeStochasticHomogenization.Ch01.Sec03.Proposition17Ext
import QuantitativeStochasticHomogenization.Ch01.Sec02.TestPoincare
import QuantitativeStochasticHomogenization.AppB.ExtensionH2C11

/-!
# Lemma 9.10, Step 1: the z-localized bound (9.46′)

Armstrong–Kuusi–Mourrat, Lemma 9.10, proof, Step 1, AKM.txt 22604-22703.

ROUTE DEVIATION (erratum L910-S2). The printed representation (AKM.txt 22612-22625)
`∫_{x'+r□₀} (ā − a(y))∇u(t, y)·∇P̄(s, x − y) dy
   = ∫_{x'+r□₀} u(t/2, z) (∫_{ℝ^d} (ā − a(y))∇ₓP(t/2, y, z)·∇P̄(s, x − y) dy) dz`
exchanges the domains of integration: substituting `∇u(t, y) = ∫ u(t/2, z)∇ₓP(t/2, y, z) dz`
keeps the cube on `y`. The estimates that follow (Lemma 9.9 (9.40) and the quenched bound, both
for the inner integral over all of `ℝ^d`, and the `L¹(x'+r□₀)` norm of `Φ` from the outer
integral) prove the z-localized bound

  (9.46′) `∫_{x'+r□₀} u(t/2, z) W(z) dz = O_σ(CKt^{−δ(2−σ)−1−d/4} s^{−1/2} ‖Φ((t+s)/α, ·−x)‖_{L¹(x'+r□₀)})`,
  `W(z) = ∫_{ℝ^d} (ā − a(y))∇ₓP(t/2, y, z)·∇P̄(s, x − y) dy`,

which is what this file proves, by the printed estimates; Step 2 runs on the `z`-side
(check coord-check-L910-S1S2, ruling lc-coord2 10 Dec 02:24Z). The notation slips of the same record:
the indicator of the good event is `1{Y_θ(z) ∨ Y_θ(x) ⩽ t^{1/2}}` (in (9.40) the scale sits at the
second argument of `P`, here `z`), and the time threshold is `t/2 ⩾ Y_θ(z)²`.

The steps, as printed:
* `θ := d(σ + 2)/4`, `α := (2Λ)⁻¹`; Lemma 9.9 with exponent `θ` gives `Y_θ` and (9.40) at time
  `t/2` on the good event (`lemma_9_9_statement`, with `Y ⩾ 0`, repair S1);
* on the good event, (9.44) and Lemma A.4 (`osBound_integral`) give the first bound;
* the quenched bound (route deviation L910-input: `quenchedGreenGradient_9_10_statement` in place
  of Lemma 8.19), `1{bad} ⩽ t^{−θ/(2σ)}(Y_θ(z)^{θ/σ} + Y_θ(x)^{θ/σ})` (and `(2/t)^{θ/(2σ)}` for
  `t < 2`, where Lemma 9.9 does not apply at time `t/2`), `|u(t/2, z)| ⩽ Kt^{−1/2}` and Lemma A.4
  give the second; `δ := min(δ₉ d/4, d/16)` ("after possibly reducing δ").

Measurability: the events of Lemma 9.9 enter only through the jointly measurable event
`{|W(z)| > D(z)}` (`D` the bound (9.40)), which is contained in the bad event for almost every `a`;
`W` is written with `∇_yP(t/2, z, ·)` (`IsParabolicGreenFunction.symm` and the uniqueness of weak
gradients) and the measurable version of the coefficient field, so it is jointly measurable.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## The abstract form of Step 1: two applications of Lemma A.4 -/

/-- **Step 1 of Lemma 9.10, abstract form.** On a set `S` of positive finite measure, let
`U, W` be jointly measurable, `|U(z)| ≤ O_σ(κ₁)` and `|U(z)| ≤ κ₂` almost surely, `|W(z)| ≤ B(z)`
(the quenched bound), and let the event `{|W(z)| > D(z)}` (`D` the bound on the good event)
be almost surely contained in `{E(z) ≥ 1}` with `0 ≤ E(z) ≤ O_σ(κ₃)`. Then, by Lemma A.4 twice,
`|∫_S U W| ≤ O_σ(2·2^{1/σ}(κ₁ ∫_S D + κ₂κ₃ ∫_S B))`. -/
theorem lemma910_step1_core {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Set (Vec d)} (hS0 : 0 < volume S)
    (hS : volume S < ∞) {U W : Vec d → Ω → ℝ} (hU : Measurable (Function.uncurry U))
    (hW : Measurable (Function.uncurry W)) {D B : Vec d → ℝ} (hDm : Measurable D)
    (hBm : Measurable B) (hD0 : ∀ z, 0 < D z) (hB0 : ∀ z, 0 < B z) {cD cB : ℝ}
    (hDc : ∀ z, D z ≤ cD) (hBc : ∀ z, B z ≤ cB) {E : Vec d → Ω → ℝ} {σ κ₁ κ₂ κ₃ : ℝ}
    (hσ : 1 ≤ σ) (hκ₂ : 0 < κ₂) (hUos : ∀ z, OsBound P (fun ω => |U z ω|) σ κ₁)
    (hUle : ∀ z, ∀ᵐ ω ∂P, |U z ω| ≤ κ₂) (hWB : ∀ z ω, |W z ω| ≤ B z)
    (hE : ∀ z, OsBound P (E z) σ κ₃) (hE0 : ∀ z ω, 0 ≤ E z ω)
    (hgood : ∀ z, ∀ᵐ ω ∂P, D z < |W z ω| → 1 ≤ E z ω) :
    OsBound P (fun ω => |∫ z in S, U z ω * W z ω|) σ
      (2 * 2 ^ σ⁻¹ * ((κ₁ * ∫ z in S, D z) + κ₂ * κ₃ * ∫ z in S, B z)) := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS.ne
  have hκ₁ : 0 < κ₁ := (hUos 0).scale_pos
  have hκ₃ : 0 < κ₃ := (hE 0).scale_pos
  -- integrability of the scales on `S`
  have hint : ∀ {F : Vec d → ℝ} {c : ℝ}, Measurable F → (∀ z, 0 < F z) → (∀ z, F z ≤ c) →
      Integrable F (volume.restrict S) ∧ 0 < ∫ z in S, F z := by
    intro F c hFm hF0 hFc
    have hi : Integrable F (volume.restrict S) :=
      Integrable.mono' (integrable_const c) hFm.aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_pos (hF0 z)]; exact hFc z)
    refine ⟨hi, ?_⟩
    rw [integral_pos_iff_support_of_nonneg (fun z => (hF0 z).le) hi]
    have hsupp : Function.support F = univ :=
      eq_univ_of_forall fun z => (hF0 z).ne'
    rw [hsupp, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact hS0
  obtain ⟨hDi, hDpos⟩ := hint hDm hD0 hDc
  obtain ⟨hBi, hBpos⟩ := hint hBm hB0 hBc
  -- the two families of Lemma A.4: the good part and the bad part
  set Xg : Vec d → Ω → ℝ := fun z ω => D z * |U z ω| with hXg
  set Xb : Vec d → Ω → ℝ := fun z ω => |U z ω| * B z * (if D z < |W z ω| then 1 else 0)
    with hXb
  have hXgm : Measurable (Function.uncurry Xg) :=
    (hDm.comp measurable_fst).mul (continuous_abs.measurable.comp hU)
  have hset : MeasurableSet {p : Vec d × Ω | D p.1 < |W p.1 p.2|} :=
    measurableSet_lt (hDm.comp measurable_fst) (continuous_abs.measurable.comp hW)
  have hXbm : Measurable (Function.uncurry Xb) := by
    have hind : Measurable (fun p : Vec d × Ω => if D p.1 < |W p.1 p.2| then (1 : ℝ) else 0) :=
      Measurable.ite hset measurable_const measurable_const
    exact ((continuous_abs.measurable.comp hU).mul (hBm.comp measurable_fst)).mul hind
  have hXg0 : ∀ z ω, 0 ≤ Xg z ω := fun z ω => mul_nonneg (hD0 z).le (abs_nonneg _)
  have hXb0 : ∀ z ω, 0 ≤ Xb z ω := fun z ω => by
    simp only [hXb]
    refine mul_nonneg (mul_nonneg (abs_nonneg _) (hB0 z).le) ?_
    split_ifs <;> norm_num
  have hXgos : ∀ z, OsBound P (Xg z) σ (D z * κ₁) := fun z => (hUos z).const_mul (hD0 z)
  have hXbos : ∀ z, OsBound P (Xb z) σ (κ₂ * B z * κ₃) := by
    intro z
    have h1 := (hE z).const_mul (mul_pos hκ₂ (hB0 z))
    have hm : Measurable (Xb z) := by
      have := hXbm.comp (measurable_const.prodMk measurable_id :
        Measurable fun ω : Ω => ((z, ω) : Vec d × Ω))
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using this
    refine h1.of_le_ae hm ?_
    filter_upwards [hgood z, hUle z] with ω hg hu
    simp only [hXb]
    have hc : 0 ≤ κ₂ * B z := (mul_pos hκ₂ (hB0 z)).le
    split_ifs with h
    · have h1E := hg h
      have hB := (hB0 z).le
      calc |U z ω| * B z * 1 ≤ κ₂ * B z * 1 := by gcongr
        _ ≤ κ₂ * B z * E z ω := by gcongr
    · rw [mul_zero]
      exact mul_nonneg hc (hE0 z ω)
  obtain ⟨hgi, hgos⟩ := osBound_integral (μ := volume.restrict S)
    (θ := fun z => D z * κ₁) hσ hXgm hXg0
    (hDm.mul_const κ₁) (hDi.mul_const κ₁)
    (by rw [integral_mul_const]; exact mul_pos hDpos hκ₁) hXgos
  obtain ⟨hbi, hbos⟩ := osBound_integral (μ := volume.restrict S)
    (θ := fun z => κ₂ * B z * κ₃) hσ hXbm hXb0
    ((hBm.const_mul κ₂).mul_const κ₃) ((hBi.const_mul κ₂).mul_const κ₃)
    (by rw [integral_mul_const, integral_const_mul]; exact mul_pos (mul_pos hκ₂ hBpos) hκ₃)
    hXbos
  have hsum := osBound_add_le_sum hgos hbos
  have e1 : ∫ z in S, D z * κ₁ = κ₁ * ∫ z in S, D z := by rw [integral_mul_const, mul_comm]
  have e2 : ∫ z in S, κ₂ * B z * κ₃ = κ₂ * κ₃ * ∫ z in S, B z := by
    rw [integral_mul_const, integral_const_mul]; ring
  rw [e1, e2] at hsum
  have hmeas : Measurable (fun ω => |∫ z in S, U z ω * W z ω|) :=
    continuous_abs.measurable.comp
      (StronglyMeasurable.integral_prod_left (μ := volume.restrict S)
        (f := fun z ω => U z ω * W z ω) (hU.mul hW).stronglyMeasurable).measurable
  refine hsum.of_le_ae hmeas ?_
  filter_upwards [hgi, hbi] with ω hgω hbω
  have hpt : ∀ z, |U z ω * W z ω| ≤ Xg z ω + Xb z ω := by
    intro z
    rw [abs_mul]
    simp only [hXg, hXb]
    split_ifs with h
    · have h1 : 0 ≤ D z * |U z ω| := mul_nonneg (hD0 z).le (abs_nonneg _)
      linarith [mul_le_mul_of_nonneg_left (hWB z ω) (abs_nonneg (U z ω))]
    · have h1 : 0 ≤ |U z ω| * B z := mul_nonneg (abs_nonneg _) (hB0 z).le
      linarith [mul_le_mul_of_nonneg_left (not_lt.mp h) (abs_nonneg (U z ω))]
  calc |∫ z in S, U z ω * W z ω| ≤ ∫ z in S, |U z ω * W z ω| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := volume.restrict S) (fun z => U z ω * W z ω)
    _ ≤ ∫ z in S, (Xg z ω + Xb z ω) :=
        integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _) (hgω.add hbω)
          (Eventually.of_forall hpt)
    _ = (∫ z in S, Xg z ω) + ∫ z in S, Xb z ω := integral_add hgω hbω

/-! ## Measurability of the two factors -/

/-- The solution (9.2) at a fixed time is jointly measurable in `(x, a)`. -/
theorem measurable_semigroupSolution_uncurry {P : Measure (CoefficientField d Λ)}
    {g : CoefficientField d Λ → Vec d → Vec d} {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsSemigroupDecayData P g G DxG DyG) (τ : ℝ) :
    Measurable (fun p : Vec d × CoefficientField d Λ => semigroupSolution g DyG p.2 τ p.1) := by
  have hg : Measurable (fun p : CoefficientField d Λ × Vec d => g p.1 p.2) := hD.stationary.1
  have h1 : Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d => g q.1.2 q.2) :=
    hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have h2 : Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d =>
      DyG q.1.2 τ q.1.1 q.2) :=
    hD.measurable_gradY.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_const.prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hf : Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d =>
      dot (g q.1.2 q.2) (DyG q.1.2 τ q.1.1 q.2)) := by
    simp only [dot]
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).comp h1).mul ((measurable_pi_apply i).comp h2)
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.neg

/-- `∇ₓP(τ, y, z) = ∇_yP(τ, z, y)` for almost every `y`: the symmetry (E.3) and the uniqueness of
weak gradients. -/
theorem ae_gradX_eq_gradY {P : Measure (CoefficientField d Λ)}
    {g : CoefficientField d Λ → Vec d → Vec d} {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsSemigroupDecayData P g G DxG DyG) (a : CoefficientField d Λ) {τ : ℝ} (hτ : 0 < τ)
    (z : Vec d) : ∀ᵐ y ∂(volume : Measure (Vec d)), DxG a τ y z = DyG a τ z y := by
  have h1 := hD.sliceGradX a τ hτ z
  have h2 : HasWeakGradient univ (fun y => G a τ y z) (DyG a τ z) := by
    have he : (fun y => G a τ y z) = G a τ z := funext fun y => (hD.green a).symm τ hτ y z
    rw [he]
    exact hD.sliceGradY a τ hτ z
  filter_upwards [HasWeakGradient.ae_eq isOpen_univ h1 h2] with y hy
  exact hy (mem_univ y)

/-- The inner integral `W(z)` of Step 1, written with `∇_yP(τ, z, ·)` and the measurable version
of the coefficient field, is jointly measurable in `(z, a)`. -/
theorem measurable_lemma910Inner {P : Measure (CoefficientField d Λ)}
    {g : CoefficientField d Λ → Vec d → Vec d} {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    (hD : IsSemigroupDecayData P g G DxG DyG) (A : Mat d) (τ s : ℝ) (hs : 0 < s) (x : Vec d) :
    Measurable (fun p : Vec d × CoefficientField d Λ =>
      ∫ y, dot ((A - coefficientVersion p.2 y).mulVec (DyG p.2 τ p.1 y))
        (gradient (homogenizedHeatKernel A s) (x - y))) := by
  have hz : Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d => q.1.1) :=
    measurable_fst.comp measurable_fst
  have ha : Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d => q.1.2) :=
    measurable_snd.comp measurable_fst
  have hy : Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d => q.2) := measurable_snd
  have hV : ∀ i j : Fin d, Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d =>
      coefficientVersionEntry i j q.1.2 q.2) := by
    intro i j
    have h1 := (measurable_coefficientVersionEntry (Λ := Λ) i j).comp (ha.prodMk hy)
    simpa only [Function.comp_def] using h1
  have hDy : Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d =>
      DyG q.1.2 τ q.1.1 q.2) := by
    have h1 := hD.measurable_gradY.comp (ha.prodMk ((measurable_const :
      Measurable fun _ : (Vec d × CoefficientField d Λ) × Vec d => τ).prodMk (hz.prodMk hy)))
    simpa only [Function.comp_def] using h1
  have hG : Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d =>
      gradient (homogenizedHeatKernel A s) (x - q.2)) := by
    have h0 := measurable_gradient_homogenizedHeatKernel_comp (τ := fun _ => s)
      continuous_const (fun _ => hs) A
    have hxy : Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d => x - q.2) :=
      measurable_const.sub hy
    have h1 := h0.comp ((measurable_const : Measurable fun _ : (Vec d × CoefficientField d Λ) ×
      Vec d => (0 : ℝ)).prodMk hxy)
    simpa only [Function.comp_def] using h1
  have hF : Measurable (fun q : (Vec d × CoefficientField d Λ) × Vec d =>
      dot ((A - coefficientVersion q.1.2 q.2).mulVec (DyG q.1.2 τ q.1.1 q.2))
        (gradient (homogenizedHeatKernel A s) (x - q.2))) := by
    simp only [dot, Matrix.mulVec, dotProduct, Matrix.sub_apply, coefficientVersion,
      Matrix.of_apply]
    refine Finset.measurable_sum _ fun i _ => Measurable.mul ?_ ((measurable_pi_apply i).comp hG)
    refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ ((measurable_pi_apply j).comp hDy)
    exact measurable_const.sub (hV i j)
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-! ## The Gaussian factor at time `t/2 + s` and the heat kernel at time `(t + s)/α` -/

/-- `(t/2 + s)^{-d/2} exp(-α|w|²/(4(t/2 + s))) ≤ 2^{d/2}(4π/α)^{d/2} Φ((t + s)/α, w)`. -/
theorem gaussian_half_le_heatKernel {α t s : ℝ} (hα : 0 < α) (ht : 0 < t) (hs : 0 ≤ s)
    (w : Vec d) :
    (t / 2 + s) ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq w / (4 * (t / 2 + s))) ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi / α) ^ ((d : ℝ) / 2) *
        euclideanHeatKernel ((t + s) / α) w := by
  have hT : 0 < t / 2 + s := by positivity
  have hT' : 0 < t + s := by positivity
  have he : 0 ≤ euclideanSq w := by
    simp only [euclideanSq, dot]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hc : 0 < 4 * Real.pi / α := by positivity
  have hk : euclideanHeatKernel ((t + s) / α) w =
      (4 * Real.pi / α) ^ (-(d : ℝ) / 2) * (t + s) ^ (-(d : ℝ) / 2) *
        Real.exp (-α * euclideanSq w / (4 * (t + s))) := by
    unfold euclideanHeatKernel
    rw [show 4 * Real.pi * ((t + s) / α) = (4 * Real.pi / α) * (t + s) by ring,
      Real.mul_rpow hc.le hT'.le]
    congr 2
    field_simp
  rw [hk]
  have hpow : (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi / α) ^ ((d : ℝ) / 2) *
      ((4 * Real.pi / α) ^ (-(d : ℝ) / 2) * (t + s) ^ (-(d : ℝ) / 2)) =
      (2 : ℝ) ^ ((d : ℝ) / 2) * (t + s) ^ (-(d : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg hc.le]
    field_simp
  calc (t / 2 + s) ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq w / (4 * (t / 2 + s)))
      ≤ ((2 : ℝ) ^ ((d : ℝ) / 2) * (t + s) ^ (-(d : ℝ) / 2)) *
          Real.exp (-α * euclideanSq w / (4 * (t + s))) := by
        gcongr ?_ * ?_
        · -- `(t/2 + s)^{-d/2} ≤ 2^{d/2}(t + s)^{-d/2}` since `t + s ≤ 2(t/2 + s)`
          have h2 : (t + s) / 2 ≤ t / 2 + s := by linarith
          calc (t / 2 + s) ^ (-(d : ℝ) / 2) ≤ ((t + s) / 2) ^ (-(d : ℝ) / 2) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) h2
                  (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
            _ = (2 : ℝ) ^ ((d : ℝ) / 2) * (t + s) ^ (-(d : ℝ) / 2) := by
                rw [Real.div_rpow hT'.le (by norm_num), neg_div,
                  Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
        · refine Real.exp_le_exp.mpr ?_
          rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    _ = _ := by rw [← hpow]; ring

theorem euclideanSq_sub_comm_l910 (x z : Vec d) : euclideanSq (x - z) = euclideanSq (z - x) := by
  simp only [euclideanSq, dot, Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem measurable_euclideanSq_sub_l910 (x : Vec d) :
    Measurable (fun z : Vec d => euclideanSq (z - x)) := by
  simp only [euclideanSq, dot, Pi.sub_apply]
  exact Finset.measurable_sum _ fun i _ =>
    (((measurable_pi_apply i).sub measurable_const).mul ((measurable_pi_apply i).sub measurable_const))

theorem euclideanSq_nonneg_l910 (w : Vec d) : 0 ≤ euclideanSq w := by
  simp only [euclideanSq, dot]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- **The bad event of Step 1**: if `(2/t)^q (1 + (Y_z²)^q + (Y_x²)^q) < 1` with `1 ≤ t ≤ s`, then
`t/2 ⩾ max(1, Y_z²)` and `s ⩾ max(1, Y_x²)`, so Lemma 9.9 applies at `(t/2, s)`. -/
theorem lemma910_good_of_lt_one {t s q yz yx : ℝ} (ht : 1 ≤ t) (hts : t ≤ s) (hq0 : 0 < q)
    (hE : (2 / t) ^ q * ((1 + (yz ^ 2) ^ q) + (yx ^ 2) ^ q) < 1) :
    max 1 (yz ^ 2) ≤ t / 2 ∧ max 1 (yx ^ 2) ≤ s := by
  have ht0 : 0 < t := by linarith
  have hc : 0 ≤ (2 / t) ^ q := Real.rpow_nonneg (div_nonneg zero_le_two ht0.le) q
  have hz : 0 ≤ (2 / t) ^ q * (yz ^ 2) ^ q := mul_nonneg hc (Real.rpow_nonneg (sq_nonneg _) q)
  have hx : 0 ≤ (2 / t) ^ q * (yx ^ 2) ^ q := mul_nonneg hc (Real.rpow_nonneg (sq_nonneg _) q)
  have hbig : ∀ b : ℝ, 0 ≤ b → 1 < 2 / t * b → 1 ≤ (2 / t) ^ q * b ^ q := fun b hb h => by
    rw [← Real.mul_rpow (div_nonneg zero_le_two ht0.le) hb]
    exact Real.one_le_rpow h.le hq0.le
  have hsplit : (2 / t) ^ q * ((1 + (yz ^ 2) ^ q) + (yx ^ 2) ^ q) =
      (2 / t) ^ q + (2 / t) ^ q * (yz ^ 2) ^ q + (2 / t) ^ q * (yx ^ 2) ^ q := by ring
  rw [hsplit] at hE
  refine ⟨max_le ?_ ?_, max_le (by linarith) ?_⟩
  · by_contra h
    have h' := not_le.mp h
    have h1 := hbig 1 zero_le_one (by rw [mul_one, lt_div_iff₀ ht0]; linarith)
    rw [Real.one_rpow, mul_one] at h1
    linarith
  · by_contra h
    have h' := not_le.mp h
    have h1 := hbig _ (sq_nonneg yz) (by rw [div_mul_eq_mul_div, lt_div_iff₀ ht0]; linarith)
    linarith
  · by_contra h
    have h' := not_le.mp h
    have h1 := hbig _ (sq_nonneg yx) (by rw [div_mul_eq_mul_div, lt_div_iff₀ ht0]; linarith)
    linarith

/-- The Gaussian factor of (9.40) and of the quenched bound at time `t/2`, against the heat
kernel at time `(t + s)/α`: `c (t/2)^p s^{-1/2} (t/2+s)^{-d/2} exp(-α|w|²/(4(t/2+s)))
≤ c 2^{-p} 2^{d/2} (4π/α)^{d/2} t^p s^{-1/2} Φ((t+s)/α, w)`. -/
theorem lemma910_gauss_le {α t s c p : ℝ} (hα : 0 < α) (ht : 0 < t) (hs : 0 < s) (hc : 0 ≤ c)
    (w : Vec d) :
    c * (t / 2) ^ p * s ^ (-(1 / 2 : ℝ)) * (t / 2 + s) ^ (-(d : ℝ) / 2) *
        Real.exp (-α * euclideanSq w / (4 * (t / 2 + s))) ≤
      c * (2 : ℝ) ^ (-p) * ((2 : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi / α) ^ ((d : ℝ) / 2)) *
        t ^ p * s ^ (-(1 / 2 : ℝ)) * euclideanHeatKernel ((t + s) / α) w := by
  have h := gaussian_half_le_heatKernel (d := d) hα ht hs.le w
  rw [half_rpow t p ht.le]
  have hpos : 0 ≤ c * (2 : ℝ) ^ (-p) * t ^ p * s ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg zero_le_two _))
      (Real.rpow_nonneg ht.le _)) (Real.rpow_nonneg hs.le _)
  calc c * ((2 : ℝ) ^ (-p) * t ^ p) * s ^ (-(1 / 2 : ℝ)) * (t / 2 + s) ^ (-(d : ℝ) / 2) *
        Real.exp (-α * euclideanSq w / (4 * (t / 2 + s)))
      = (c * (2 : ℝ) ^ (-p) * t ^ p * s ^ (-(1 / 2 : ℝ))) * ((t / 2 + s) ^ (-(d : ℝ) / 2) *
        Real.exp (-α * euclideanSq w / (4 * (t / 2 + s)))) := by ring
    _ ≤ (c * (2 : ℝ) ^ (-p) * t ^ p * s ^ (-(1 / 2 : ℝ))) *
        ((2 : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi / α) ^ ((d : ℝ) / 2) *
          euclideanHeatKernel ((t + s) / α) w) := mul_le_mul_of_nonneg_left h hpos
    _ = _ := by ring

/-- **The exponents of Step 1**: with `θ = d(σ+2)/4`, `q = θ/(2σ)`, `δ ≤ δ₉ d/4` and `δ ≤ d/16`, the
two scales of Lemma A.4 add up to at most `C K t^{-δ(2-σ)-1-d/4} s^{-1/2} I`. -/
theorem lemma910_scale_le {d σ δ δ9 θ q K t s I A1 A2 S0 ID IB : ℝ} (hd0 : 0 < d)
    (hσ1 : 1 < σ) (hσ2 : σ < 2) (hθ : θ = d * (σ + 2) / 4) (hq : q = θ / (2 * σ))
    (hδ1 : δ ≤ δ9 * d / 4) (hδ2 : δ ≤ d / 16) (hK : 0 ≤ K) (ht : 1 ≤ t) (hs : 0 < s)
    (hI : 0 ≤ I) (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hS0 : 0 ≤ S0)
    (hID : ID ≤ A1 * t ^ (-(δ9 * (d - θ)) - 1 / 2) * s ^ (-(1 / 2 : ℝ)) * I)
    (hIB : IB ≤ A2 * t ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) * I) :
    2 * 2 ^ σ⁻¹ * (K * t ^ (-(1 / 2 : ℝ) - d / 4) * ID +
        K * t ^ (-(1 / 2 : ℝ)) * ((2 / t) ^ q * S0) * IB) ≤
      2 * 2 ^ σ⁻¹ * (A1 + 2 ^ q * S0 * A2) * K * t ^ (-(δ * (2 - σ)) - 1 - d / 4) *
        s ^ (-(1 / 2 : ℝ)) * I := by
  have ht0 : 0 < t := by linarith
  have hσ0 : 0 < σ := by linarith
  have h2σ : 0 < 2 - σ := by linarith
  set e : ℝ := -(δ * (2 - σ)) - 1 - d / 4 with hedef
  have hp1 : t ^ (-(1 / 2 : ℝ) - d / 4) * t ^ (-(δ9 * (d - θ)) - 1 / 2) ≤ t ^ e := by
    rw [← Real.rpow_add ht0]
    refine Real.rpow_le_rpow_of_exponent_le ht ?_
    have hdθ : δ9 * (d - θ) = δ9 * d / 4 * (2 - σ) := by rw [hθ]; ring
    rw [hedef, hdθ]
    nlinarith [mul_le_mul_of_nonneg_right hδ1 h2σ.le]
  have hp2 : t ^ (-(1 / 2 : ℝ)) * t ^ (-q) * t ^ (-(1 / 2 : ℝ)) ≤ t ^ e := by
    rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
    refine Real.rpow_le_rpow_of_exponent_le ht ?_
    have hq' : q = d / 4 + d * (2 - σ) / (8 * σ) := by rw [hq, hθ]; field_simp; ring
    have h16 : d / 16 * (2 - σ) ≤ d * (2 - σ) / (8 * σ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith [mul_pos hd0 h2σ]
    rw [hedef, hq']
    nlinarith [mul_le_mul_of_nonneg_right hδ2 h2σ.le]
  have h2t : (2 / t) ^ q = 2 ^ q * t ^ (-q) := by
    rw [Real.div_rpow (by norm_num) ht0.le, Real.rpow_neg ht0.le, div_eq_mul_inv]
  have hκ : 0 ≤ K * t ^ (-(1 / 2 : ℝ) - d / 4) := mul_nonneg hK (Real.rpow_nonneg ht0.le _)
  have hκ' : 0 ≤ K * t ^ (-(1 / 2 : ℝ)) * ((2 / t) ^ q * S0) :=
    mul_nonneg (mul_nonneg hK (Real.rpow_nonneg ht0.le _))
      (mul_nonneg (Real.rpow_nonneg (div_nonneg zero_le_two ht0.le) _) hS0)
  have h22 : 0 ≤ 2 * (2 : ℝ) ^ σ⁻¹ := mul_nonneg zero_le_two (Real.rpow_nonneg zero_le_two _)
  have hM : 0 ≤ 2 * (2 : ℝ) ^ σ⁻¹ * K * s ^ (-(1 / 2 : ℝ)) * I :=
    mul_nonneg (mul_nonneg (mul_nonneg h22 hK) (Real.rpow_nonneg hs.le _)) hI
  have h2q : 0 ≤ (2 : ℝ) ^ q * S0 * A2 :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) hS0) hA2
  calc 2 * 2 ^ σ⁻¹ * (K * t ^ (-(1 / 2 : ℝ) - d / 4) * ID +
        K * t ^ (-(1 / 2 : ℝ)) * ((2 / t) ^ q * S0) * IB)
      ≤ 2 * 2 ^ σ⁻¹ * (K * t ^ (-(1 / 2 : ℝ) - d / 4) *
          (A1 * t ^ (-(δ9 * (d - θ)) - 1 / 2) * s ^ (-(1 / 2 : ℝ)) * I) +
        K * t ^ (-(1 / 2 : ℝ)) * ((2 / t) ^ q * S0) *
          (A2 * t ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) * I)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hID hκ)
          (mul_le_mul_of_nonneg_left hIB hκ')) h22
    _ = 2 * 2 ^ σ⁻¹ * K * s ^ (-(1 / 2 : ℝ)) * I *
        (A1 * (t ^ (-(1 / 2 : ℝ) - d / 4) * t ^ (-(δ9 * (d - θ)) - 1 / 2)) +
          2 ^ q * S0 * A2 * (t ^ (-(1 / 2 : ℝ)) * t ^ (-q) * t ^ (-(1 / 2 : ℝ)))) := by
        rw [h2t]; ring
    _ ≤ 2 * 2 ^ σ⁻¹ * K * s ^ (-(1 / 2 : ℝ)) * I * (A1 * t ^ e + 2 ^ q * S0 * A2 * t ^ e) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hp1 hA1)
          (mul_le_mul_of_nonneg_left hp2 h2q)) hM
    _ = 2 * 2 ^ σ⁻¹ * (A1 + 2 ^ q * S0 * A2) * K * t ^ e * s ^ (-(1 / 2 : ℝ)) * I := by ring

/-! ## Step 1 -/

/-- ROUTE DEVIATION (erratum L910-S2): the printed representation display of Step 1 (AKM.txt
22612-22625) exchanges the domains of integration (the cube belongs on `y`); the printed estimates
prove the z-localized bound (9.46′), stated here, and Step 2 runs on the `z`-side. Notation slips of
the same record: the good event is `{Y_θ(z) ∨ Y_θ(x) ⩽ t^{1/2}}` (AKM.txt 22640-22650) and the
threshold `t/2 ⩾ Y_θ(z)²`.

**Lemma 9.10, Step 1: the z-localized bound (9.46′)**, AKM.txt 22604-22703.

For `t ⩾ 1`, `s ⩾ t`, `x, x' ∈ ℝ^d`, `r > 0`, under (9.44):
`|∫_{x'+r□₀} u(t/2, z) (∫ (ā − a(y))∇ₓP(t/2, y, z)·∇P̄(s, x − y) dy) dz|
  ≤ O_σ(CKt^{−δ(2−σ)−1−d/4} s^{−1/2} ‖Φ((t+s)/α, ·−x)‖_{L¹(x'+r□₀)})`, with `α = (2Λ)⁻¹`, so
`(t + s)/α = 2Λ(t + s)`. Inputs: Lemma 9.9 (exponent `θ = d(σ+2)/4`, after repair S1) and the
quenched bound (route deviation L910-input), with Lemma A.4 (`osBound_integral`) twice
(`lemma910_step1_core`). -/
theorem lemma_9_10_step1_of (h99 : lemma_9_9_statement)
    (hq : quenchedGreenGradient_9_10_statement) :
    ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → ∃ δ : ℝ, 0 < δ ∧ ∀ σ ∈ Ioo (1 : ℝ) 2, ∃ C : ℝ, 0 < C ∧
      ∀ (P : Measure (CoefficientField d Λ)) (g : CoefficientField d Λ → Vec d → Vec d)
        (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
        (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
        IsSemigroupDecayData P g G DxG DyG →
        ∀ K t : ℝ, 1 ≤ K → 1 ≤ t →
          (∀ x : Vec d,
            (∀ᵐ a ∂P, |semigroupSolution g DyG a (t / 2) x| ≤ K * t ^ (-(1 / 2 : ℝ))) ∧
            AEOsBound P (fun a => |semigroupSolution g DyG a (t / 2) x|) σ
              (K * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4))) →
          ∀ s : ℝ, t ≤ s → ∀ x x' : Vec d, ∀ r : ℝ, 0 < r →
            OsBound P (fun a => |∫ z in cube x' r, semigroupSolution g DyG a (t / 2) z *
                ∫ y, dot ((homogenizedMatrix P - a y).mulVec (DxG a (t / 2) y z))
                  (gradient (homogenizedHeatKernel (homogenizedMatrix P) s) (x - y))|) σ
              (C * K * t ^ (-(δ * (2 - σ)) - 1 - (d : ℝ) / 4) * s ^ (-(1 / 2 : ℝ)) *
                ∫ z in cube x' r, euclideanHeatKernel (2 * Λ * (t + s)) (z - x)) := by
  intro d hd Λ hΛ
  obtain ⟨δ9, hδ9, h99'⟩ := h99 d hd Λ hΛ
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨min (δ9 * d / 4) (d / 16), lt_min (by positivity) (by positivity), ?_⟩
  set δ : ℝ := min (δ9 * d / 4) (d / 16) with hδdef
  rintro σ ⟨hσ1, hσ2⟩
  have hσ0 : 0 < σ := by linarith
  set θ : ℝ := d * (σ + 2) / 4 with hθdef
  set α : ℝ := (2 * Λ)⁻¹ with hαdef
  set q : ℝ := θ / (2 * σ) with hqdef
  have hθ0 : 0 < θ := by positivity
  have hα0 : 0 < α := by positivity
  have hθ : θ ∈ Ioo (0 : ℝ) d := ⟨hθ0, by rw [hθdef]; nlinarith⟩
  have hα : α ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨hα0, inv_strictAnti₀ hΛ0 (by linarith)⟩
  have hq0 : 0 < q := by positivity
  obtain ⟨C9, hC9⟩ := h99' θ hθ α hα
  obtain ⟨Cq, hCq0, hCq⟩ := hq d hd Λ hΛ α hα
  set C9p : ℝ := max C9 1 with hC9pdef
  have hC9p : 0 < C9p := lt_of_lt_of_le one_pos (le_max_right _ _)
  set cΦ : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * (4 * Real.pi / α) ^ ((d : ℝ) / 2) with hcΦ
  have hcΦ0 : 0 < cΦ := by positivity
  set A1 : ℝ := C9p * (2 : ℝ) ^ (-(-(δ9 * (d - θ)) - 1 / 2)) * cΦ with hA1
  set A2 : ℝ := Cq * (2 : ℝ) ^ (-(-(1 / 2 : ℝ))) * cΦ with hA2
  set S0 : ℝ := 2 * 2 ^ σ⁻¹ * (2 * 2 ^ σ⁻¹ * (1 / Real.log 2 ^ σ⁻¹ + (C9p ^ 2) ^ q) +
    (C9p ^ 2) ^ q) with hS0
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hS0pos : 0 < S0 := by positivity
  have hA1pos : 0 < A1 := by positivity
  have hA2pos : 0 < A2 := by positivity
  refine ⟨2 * 2 ^ σ⁻¹ * (A1 + 2 ^ q * S0 * A2), by positivity, ?_⟩
  intro P g G DxG DyG hD K t hK ht h44 s hts x x' r hr
  have : IsProbabilityMeasure P := hD.law.1
  obtain ⟨Y, hY0, hYos, hYae⟩ := hC9 P g G DxG DyG hD
  have hYos' : ∀ z, OsBound P (Y z) θ C9p := fun z => (hYos z).mono_scale (le_max_left _ _)
  set Ab := homogenizedMatrix P with hAb
  have hsymm : Ab.transpose = Ab := homogenizedMatrix_transpose hD.law hΛ0.le
  have hAbd : ∀ ξ, euclideanSq ξ ≤ dot ξ (Ab.mulVec ξ) ∧ dot ξ (Ab.mulVec ξ) ≤ Λ * euclideanSq ξ :=
    fun ξ => ⟨euclideanSq_le_dot_homogenizedMatrix hD.law hΛ0.le ξ,
      (homogenizedMatrix_dot_bounds hD.law hΛ0.le ξ).2⟩
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < s := by linarith
  have hτ : 0 < t / 2 := by positivity
  have hK0 : 0 < K := by linarith
  -- the cube
  set S := cube x' r with hSdef
  have hS0' : 0 < volume S :=
    (isOpen_cube x' r).measure_pos volume
      ⟨x', show ∀ i, |x' i - x' i| < r / 2 from fun i => by rw [sub_self, abs_zero]; linarith⟩
  have hSb : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := x') (r := max (r / 2) 0)).subset fun y hy => ?_
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    intro i
    rw [Real.norm_eq_abs]
    exact (show |y i - x' i| < r / 2 from hy i).le.trans (le_max_left _ _)
  have hS : volume S < ∞ := hSb.measure_lt_top
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hS.ne
  -- the two factors
  set U : Vec d → CoefficientField d Λ → ℝ := fun z a => semigroupSolution g DyG a (t / 2) z
    with hUdef
  set W : Vec d → CoefficientField d Λ → ℝ := fun z a =>
    ∫ y, dot ((Ab - a y).mulVec (DxG a (t / 2) y z))
      (gradient (homogenizedHeatKernel Ab s) (x - y)) with hWdef
  have hUm : Measurable (Function.uncurry U) := measurable_semigroupSolution_uncurry hD (t / 2)
  have hWeq : Function.uncurry W = fun p : Vec d × CoefficientField d Λ =>
      ∫ y, dot ((Ab - coefficientVersion p.2 y).mulVec (DyG p.2 (t / 2) p.1 y))
        (gradient (homogenizedHeatKernel Ab s) (x - y)) := by
    funext p
    refine integral_congr_ae ?_
    filter_upwards [ae_coefficientVersion_eq p.2, ae_gradX_eq_gradY hD p.2 hτ p.1] with y h1 h2
    simp only [h2, h1]
  have hWm : Measurable (Function.uncurry W) := by
    rw [hWeq]; exact measurable_lemma910Inner hD Ab (t / 2) s hs0 x
  -- the bounds `D` (9.40) and `B` (quenched)
  set D : Vec d → ℝ := fun z => C9p * (t / 2) ^ (-(δ9 * (d - θ)) - 1 / 2) * s ^ (-(1 / 2 : ℝ)) *
    (t / 2 + s) ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - z) / (4 * (t / 2 + s)))
    with hDdef
  set B : Vec d → ℝ := fun z => Cq * (t / 2) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) *
    (t / 2 + s) ^ (-(d : ℝ) / 2) * Real.exp (-(α * euclideanSq (z - x)) / (4 * (t / 2 + s)))
    with hBdef
  have hsqm : Measurable (fun z : Vec d => euclideanSq (z - x)) := measurable_euclideanSq_sub_l910 x
  have hDm : Measurable D := by
    have : D = fun z => C9p * (t / 2) ^ (-(δ9 * (d - θ)) - 1 / 2) * s ^ (-(1 / 2 : ℝ)) *
        (t / 2 + s) ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (z - x) / (4 * (t / 2 + s))) := by
      funext z; simp only [hDdef, euclideanSq_sub_comm_l910 x z]
    rw [this]
    exact measurable_const.mul (Real.measurable_exp.comp
      ((measurable_const.mul hsqm).div_const _))
  have hBm : Measurable B :=
    measurable_const.mul (Real.measurable_exp.comp ((measurable_const.mul hsqm).neg.div_const _))
  have hD0 : ∀ z, 0 < D z := fun z => by simp only [hDdef]; positivity
  have hB0 : ∀ z, 0 < B z := fun z => by simp only [hBdef]; positivity
  have hexp1 : ∀ w : Vec d, Real.exp (-α * euclideanSq w / (4 * (t / 2 + s))) ≤ 1 := fun w =>
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα0.le) (euclideanSq_nonneg_l910 w))
      (by positivity))
  have hDc : ∀ z, D z ≤ C9p * (t / 2) ^ (-(δ9 * (d - θ)) - 1 / 2) * s ^ (-(1 / 2 : ℝ)) *
      (t / 2 + s) ^ (-(d : ℝ) / 2) * 1 := fun z => by
    simp only [hDdef]; gcongr; exact hexp1 _
  have hBc : ∀ z, B z ≤ Cq * (t / 2) ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) *
      (t / 2 + s) ^ (-(d : ℝ) / 2) * 1 := fun z => by
    simp only [hBdef]; gcongr; rw [← neg_mul]; exact hexp1 _
  -- (9.44) at every `z`
  have hUos : ∀ z, OsBound P (fun a => |U z a|) σ (K * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) := by
    intro z
    refine (h44 z).2.osBound_of_measurable (continuous_abs.measurable.comp ?_)
    have := hUm.comp (measurable_const.prodMk measurable_id :
      Measurable fun a : CoefficientField d Λ => ((z, a) : Vec d × CoefficientField d Λ))
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using this
  have hUle : ∀ z, ∀ᵐ a ∂P, |U z a| ≤ K * t ^ (-(1 / 2 : ℝ)) := fun z => (h44 z).1
  -- the quenched bound
  have hWB : ∀ z a, |W z a| ≤ B z := by
    intro z a
    have hb := hCq a Ab hsymm hAbd (G a) (DxG a) (DyG a) (hD.green a) (hD.sliceGradX a) (t / 2) s
      hτ (by linarith) x z
    have h1 := norm_integral_le_lintegral_norm (μ := volume) (fun y =>
      dot ((Ab - a y).mulVec (DxG a (t / 2) y z)) (gradient (homogenizedHeatKernel Ab s) (x - y)))
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans (ENNReal.toReal_le_of_le_ofReal (hB0 z).le hb)
  -- the bad event
  set E : Vec d → CoefficientField d Λ → ℝ := fun z a =>
    (2 / t) ^ q * ((1 + (Y z a ^ 2) ^ q) + (Y x a ^ 2) ^ q) with hEdef
  have hYsq : ∀ z, OsBound P (fun a => (Y z a ^ 2) ^ q) σ ((C9p ^ 2) ^ q) := by
    intro z
    have h := ((hYos' z).sq (hY0 z)).rpow (fun a => sq_nonneg _) hq0
    have he : θ / 2 / q = σ := by rw [hqdef]; field_simp
    rwa [he] at h
  have hE : ∀ z, OsBound P (E z) σ ((2 / t) ^ q * S0) := by
    intro z
    have h1 : OsBound P (fun _ : CoefficientField d Λ => (1 : ℝ)) σ (1 / Real.log 2 ^ σ⁻¹) :=
      osBound_of_le_const measurable_const hσ0 one_pos (ae_of_all _ fun _ => le_rfl)
    exact ((osBound_add_le_sum (osBound_add_le_sum h1 (hYsq z)) (hYsq x)).const_mul
      (by positivity : (0 : ℝ) < (2 / t) ^ q))
  have hE0 : ∀ z a, 0 ≤ E z a := fun z a => by simp only [hEdef]; positivity
  have hgood : ∀ z, ∀ᵐ a ∂P, D z < |W z a| → 1 ≤ E z a := by
    intro z
    filter_upwards [hYae] with a ha hlt
    by_contra hE1
    obtain ⟨h1, h2⟩ := lemma910_good_of_lt_one (yz := Y z a) (yx := Y x a) ht hts hq0
      (not_le.mp hE1)
    have h99a := ha x z (t / 2) s h1 h2 (by linarith)
    have hneg : W z a = -∫ y, dot ((a y - Ab).mulVec (DxG a (t / 2) y z))
        (gradient (homogenizedHeatKernel Ab s) (x - y)) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [← neg_sub (a y) Ab, Matrix.neg_mulVec]
      simp only [dot, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    have hle : |W z a| ≤ D z := by
      rw [hneg, abs_neg]
      refine h99a.trans ?_
      have hrest : 0 ≤ (t / 2) ^ (-(δ9 * (d - θ)) - 1 / 2) * s ^ (-(1 / 2 : ℝ)) *
          (t / 2 + s) ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - z) / (4 * (t / 2 + s))) :=
        by positivity
      have := mul_le_mul_of_nonneg_right (le_max_left C9 1) hrest
      simp only [hDdef]
      linarith
    linarith
  -- Lemma A.4 twice
  have hcore := lemma910_step1_core (S := S) (U := U) (W := W) (D := D) (B := B) (E := E)
    hS0' hS hUm hWm hDm hBm hD0 hB0 hDc hBc hσ1.le (by positivity) hUos hUle hWB hE hE0 hgood
  refine hcore.mono_scale ?_
  -- the scales: `Φ((t+s)/α, z − x)` and the exponents
  set Φx : Vec d → ℝ := fun z => euclideanHeatKernel (2 * Λ * (t + s)) (z - x) with hΦx
  have hTα : (t + s) / α = 2 * Λ * (t + s) := by rw [hαdef]; field_simp
  have hΦm : Measurable Φx := by
    have : Φx = fun z => (4 * Real.pi * (2 * Λ * (t + s))) ^ (-(d : ℝ) / 2) *
        Real.exp (-(euclideanSq (z - x)) / (4 * (2 * Λ * (t + s)))) := rfl
    rw [this]
    exact measurable_const.mul (Real.measurable_exp.comp (hsqm.neg.div_const _))
  have hΦ0 : ∀ z, 0 ≤ Φx z := fun z => by
    simp only [hΦx, euclideanHeatKernel]; positivity
  have hΦi : Integrable Φx (volume.restrict S) := by
    refine Integrable.mono' (integrable_const ((4 * Real.pi * (2 * Λ * (t + s))) ^ (-(d : ℝ) / 2)))
      hΦm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hΦ0 z)]
    simp only [hΦx, euclideanHeatKernel]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (euclideanSq_nonneg_l910 _)) (by positivity)
  set I : ℝ := ∫ z in S, Φx z with hIdef
  have hI0 : 0 ≤ I := integral_nonneg hΦ0
  have hDle : ∀ z, D z ≤ A1 * t ^ (-(δ9 * (d - θ)) - 1 / 2) * s ^ (-(1 / 2 : ℝ)) * Φx z := by
    intro z
    have h := lemma910_gauss_le (d := d) (p := -(δ9 * (d - θ)) - 1 / 2) hα0 ht0 hs0 hC9p.le (z - x)
    rw [hTα, ← euclideanSq_sub_comm_l910 x z] at h
    exact h
  have hBle : ∀ z, B z ≤ A2 * t ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) * Φx z := by
    intro z
    have h := lemma910_gauss_le (d := d) (p := -(1 / 2 : ℝ)) hα0 ht0 hs0 hCq0.le (z - x)
    rw [hTα, neg_mul] at h
    exact h
  have hIntD : ∫ z in S, D z ≤ A1 * t ^ (-(δ9 * (d - θ)) - 1 / 2) * s ^ (-(1 / 2 : ℝ)) * I := by
    rw [hIdef, ← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun z => (hD0 z).le)
      (hΦi.const_mul _) (Eventually.of_forall hDle)
  have hIntB : ∫ z in S, B z ≤ A2 * t ^ (-(1 / 2 : ℝ)) * s ^ (-(1 / 2 : ℝ)) * I := by
    rw [hIdef, ← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun z => (hB0 z).le)
      (hΦi.const_mul _) (Eventually.of_forall hBle)
  exact lemma910_scale_le hd0 hσ1 hσ2 hθdef hqdef (min_le_left _ _) (min_le_right _ _) hK0.le ht
    hs0 hI0 hA1pos.le hA2pos.le hS0pos.le hIntD hIntB

end QSH
