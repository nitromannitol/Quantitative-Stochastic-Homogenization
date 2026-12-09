import QuantitativeStochasticHomogenization.Ch09.Sec01.SemigroupRegularity
import QuantitativeStochasticHomogenization.AppA.AlmostSureOsBound
import QuantitativeStochasticHomogenization.Front.Assumptions.MeasurableVersion
import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizationEstimateReduction
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem46Localization

/-!
# Theorem 9.1 from Lemmas 9.2, 9.5, 9.7, 9.8 and 9.10

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 9.1, AKM.txt 22829–22891. The printed proof is written out step by step;
its inputs are open: Lemmas 9.2, 9.5, 9.7, 9.8 and 9.10 (`lemma_9_2_statement`, …) and the
regularity of the solution of (9.1) (`semigroupSolution_regular_statement`, batch b16).

## ROUTE TABLE

| book step (AKM.txt) | Lean | status |
|---|---|---|
| reduction to `σ ∈ (1, 2)` (22829) | `theorem_9_1_of`, `AEOsBound.mono_exponent` | same |
| (9.49) from Lemma 9.5 (22840–22845) | `step48`, `h95` | same |
| (9.50) from Lemma 9.2 (22846–22850) | `abs_le_of_essSup_le`, `step48` | same; the `L^∞` bound at every `x` by continuity (b16) |
| Lemma 9.8 at `t₁ = t`, `t₂ = 2t` (22853–22860) | `step48`, `h98` | same |
| Lemma 9.10 at each `t′ ∈ (t, 2t)` (22861–22866) | `step48`, `h910`, `gradient_heatKernel_comp_sub` | same |
| the `t′`-integral, Lemma A.4 (22861–22866) | `osBound_integral` | same |
| `S(T, K, σ)` for the first term, (9.48) (22867–22875) | `step48` | same |
| Step 2: base from Lemma 9.7, induction on (9.48), Lemma 9.5 (22876–22891) | `theorem_9_1_of` | difference of form: base at `T = 4` |

Difference of form (Step 2): the book starts the induction from `S(1, K₀, 2)` (Lemma 9.7). Step 1
uses `S(T, K, σ)` at `t ∈ [T/2, T]` and Lemma 9.10 at `t′/2 ∈ [t/2, t]`, which need `t ≥ 1` and
`t′/2 ≥ 1` (the range `t ∈ [1, ∞)` of `S`, of Lemma 9.5 and of Lemma 9.8); this holds for `T ≥ 4`.
Lemma 9.7 gives `S(4, K₀, 2)` as it gives `S(1, K₀, 2)`; (9.48) is used for `T ≥ 4`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- A continuous function whose essential supremum of `|f|` is at most `M` satisfies `|f x| ≤ M`
everywhere. -/
theorem abs_le_of_essSup_le {f : Vec d → ℝ} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (h : essSup (fun x => ENNReal.ofReal |f x|) volume ≤ ENNReal.ofReal M) (x : Vec d) :
    |f x| ≤ M := by
  have hae : ∀ᵐ y ∂(volume : Measure (Vec d)), |f y| ≤ M := by
    filter_upwards [ae_le_essSup (f := fun y => ENNReal.ofReal |f y|)] with y hy
    exact (ENNReal.ofReal_le_ofReal_iff hM).1 (hy.trans h)
  have hopen : IsOpen {y : Vec d | M < |f y|} := isOpen_lt continuous_const (continuous_abs.comp hf)
  have hnull : volume {y : Vec d | M < |f y|} = 0 := by
    have h' : ∀ᵐ y ∂(volume : Measure (Vec d)), ¬ (M < |f y|) := hae.mono fun y hy => not_lt.2 hy
    simpa only [not_not] using ae_iff.1 h'
  have hempty := (hopen.measure_eq_zero_iff volume).1 hnull
  by_contra hx
  have : x ∈ {y : Vec d | M < |f y|} := not_le.1 hx
  rw [hempty] at this
  exact this

/-- `P̄(s, ·)` is differentiable. -/
theorem differentiable_homogenizedHeatKernel (A : Mat d) (s : ℝ) :
    Differentiable ℝ (homogenizedHeatKernel A s) := by
  unfold homogenizedHeatKernel dot
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- The chain rule `∇_y[f(x - y)] = -(∇f)(x - y)`. -/
theorem gradient_comp_sub {f : Vec d → ℝ} (x y : Vec d) (hf : DifferentiableAt ℝ f (x - y)) :
    gradient (fun y' => f (x - y')) y = -gradient f (x - y) := by
  have hg : HasFDerivAt (fun y' : Vec d => x - y') (-ContinuousLinearMap.id ℝ (Vec d)) y := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) y).const_sub x
  ext i
  simp only [gradient, coordinateDerivative, Pi.neg_apply]
  show fderiv ℝ (f ∘ fun y' => x - y') y (unitVector i) = _
  rw [(hf.hasFDerivAt.comp y hg).fderiv]
  simp

/-- `|∫ M · ∇_y[P̄(s, x - y)] dy| = |∫ M · (∇P̄(s))(x - y) dy|`: the integrand of Lemma 9.8 and that
of Lemma 9.10 differ by the sign of the chain rule. -/
theorem abs_integral_dot_gradient_comp_sub (A : Mat d) (s : ℝ) (x : Vec d) (M : Vec d → Vec d) :
    |∫ y, dot (M y) (gradient (fun y' => homogenizedHeatKernel A s (x - y')) y)| =
      |∫ y, dot (M y) (gradient (homogenizedHeatKernel A s) (x - y))| := by
  have h : ∀ y, dot (M y) (gradient (fun y' => homogenizedHeatKernel A s (x - y')) y) =
      -dot (M y) (gradient (homogenizedHeatKernel A s) (x - y)) := fun y => by
    rw [gradient_comp_sub x y ((differentiable_homogenizedHeatKernel A s) _)]
    simp [dot, Finset.sum_neg_distrib]
  simp_rw [h]
  rw [integral_neg, abs_neg]

/-- `(t, z) ↦ P̄(t, z)` is continuous on `(0, ∞) × ℝ^d`, along a positive time. -/
theorem continuous_homogenizedHeatKernel_comp {τ : ℝ → ℝ} (hτ : Continuous τ) (hτ0 : ∀ r, 0 < τ r)
    (A : Mat d) : Continuous (fun p : ℝ × Vec d => homogenizedHeatKernel A (τ p.1) p.2) := by
  unfold homogenizedHeatKernel dot
  simp only [Matrix.mulVec, dotProduct]
  have h1 : Continuous fun p : ℝ × Vec d => (4 * Real.pi * τ p.1) ^ (-(d : ℝ) / 2) :=
    (continuous_const.mul (hτ.comp continuous_fst)).rpow_const fun p =>
      Or.inl (mul_pos (by positivity) (hτ0 p.1)).ne'
  have h2 : Continuous fun p : ℝ × Vec d =>
      -(∑ i, p.2 i * ∑ j, A⁻¹ i j * p.2 j) / (4 * τ p.1) :=
    Continuous.div (by fun_prop) (continuous_const.mul (hτ.comp continuous_fst)) fun p => (mul_pos four_pos (hτ0 p.1)).ne'
  exact (h1.mul continuous_const).mul (Real.continuous_exp.comp h2)

/-- `(t, z) ↦ ∇P̄(τ(t), z)` is measurable, along a continuous positive time `τ`. -/
theorem measurable_gradient_homogenizedHeatKernel_comp {τ : ℝ → ℝ} (hτ : Continuous τ)
    (hτ0 : ∀ r, 0 < τ r) (A : Mat d) :
    Measurable (fun p : ℝ × Vec d => gradient (homogenizedHeatKernel A (τ p.1)) p.2) := by
  have hf := measurable_fderiv_with_param ℝ
    (f := fun r z => homogenizedHeatKernel A (τ r) z)
    (continuous_homogenizedHeatKernel_comp hτ hτ0 A)
  refine measurable_pi_iff.mpr fun i => ?_
  exact (ContinuousLinearMap.apply ℝ ℝ (unitVector i)).continuous.measurable.comp hf

/-- The absolute value of the integral of Lemma 9.10, along a continuous time `c` and a continuous
positive frequency `τ'`, is jointly measurable in `(time, a)`: the coefficient field may be
replaced by its jointly measurable version (`coefficientVersion`), equal to it almost everywhere. -/
theorem measurable_abs_lemma910Integral (A : Mat d) {Du : CoefficientField d Λ → ℝ → Vec d → Vec d}
    (hDu : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d => Du p.1 p.2.1 p.2.2))
    {c τ' : ℝ → ℝ} (hc : Continuous c) (hτ' : Continuous τ') (hτ'0 : ∀ r, 0 < τ' r) (x : Vec d) :
    Measurable (fun q : ℝ × CoefficientField d Λ =>
      |∫ y, dot ((A - q.2 y).mulVec (Du q.2 (c q.1) y))
        (gradient (homogenizedHeatKernel A (τ' q.1)) (x - y))|) := by
  have heq : (fun q : ℝ × CoefficientField d Λ =>
      |∫ y, dot ((A - q.2 y).mulVec (Du q.2 (c q.1) y))
        (gradient (homogenizedHeatKernel A (τ' q.1)) (x - y))|) =
      fun q => |∫ y, dot ((A - coefficientVersion q.2 y).mulVec (Du q.2 (c q.1) y))
        (gradient (homogenizedHeatKernel A (τ' q.1)) (x - y))| := by
    funext q
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [ae_coefficientVersion_eq q.2] with y hy
    rw [hy]
  rw [heq]
  have hfst : Measurable (fun p : (ℝ × CoefficientField d Λ) × Vec d => p.1.1) :=
    measurable_fst.comp measurable_fst
  have hsnd : Measurable (fun p : (ℝ × CoefficientField d Λ) × Vec d => p.1.2) :=
    measurable_snd.comp measurable_fst
  have hy : Measurable (fun p : (ℝ × CoefficientField d Λ) × Vec d => p.2) := measurable_snd
  have hV : ∀ i j : Fin d, Measurable (fun p : (ℝ × CoefficientField d Λ) × Vec d =>
      coefficientVersionEntry i j p.1.2 p.2) := by
    intro i j
    have h0 : Measurable (fun p : CoefficientField d Λ × Vec d =>
        coefficientVersionEntry i j p.1 p.2) := measurable_coefficientVersionEntry i j
    have h1 : Measurable (fun p : (ℝ × CoefficientField d Λ) × Vec d =>
        ((p.1.2, p.2) : CoefficientField d Λ × Vec d)) := hsnd.prodMk hy
    have h2 := h0.comp h1
    simpa only [Function.comp_def] using h2
  have hD : Measurable (fun p : (ℝ × CoefficientField d Λ) × Vec d => Du p.1.2 (c p.1.1) p.2) := by
    have h1 : Measurable (fun p : (ℝ × CoefficientField d Λ) × Vec d =>
        ((p.1.2, c p.1.1, p.2) : CoefficientField d Λ × ℝ × Vec d)) :=
      hsnd.prodMk ((hc.measurable.comp hfst).prodMk hy)
    have h2 := hDu.comp h1
    simpa only [Function.comp_def] using h2
  have hG : Measurable (fun p : (ℝ × CoefficientField d Λ) × Vec d =>
      gradient (homogenizedHeatKernel A (τ' p.1.1)) (x - p.2)) := by
    have h1 : Measurable (fun p : (ℝ × CoefficientField d Λ) × Vec d =>
        ((p.1.1, x - p.2) : ℝ × Vec d)) := hfst.prodMk (measurable_const.sub hy)
    have h2 := (measurable_gradient_homogenizedHeatKernel_comp hτ' hτ'0 A).comp h1
    simpa only [Function.comp_def] using h2
  have hF : Measurable (fun p : (ℝ × CoefficientField d Λ) × Vec d =>
      dot ((A - coefficientVersion p.1.2 p.2).mulVec (Du p.1.2 (c p.1.1) p.2))
        (gradient (homogenizedHeatKernel A (τ' p.1.1)) (x - p.2))) := by
    simp only [dot, Matrix.mulVec, dotProduct, Matrix.sub_apply, coefficientVersion,
      Matrix.of_apply]
    refine Finset.measurable_sum _ fun i _ => Measurable.mul ?_ ((measurable_pi_apply i).comp hG)
    refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ ((measurable_pi_apply j).comp hD)
    exact measurable_const.sub (hV i j)
  exact continuous_abs.measurable.comp
    (hF.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-- `(x / 2)^q = 2^{-q} x^q` for `x ≥ 0`. -/
theorem half_rpow (x q : ℝ) (hx : 0 ≤ x) : (x / 2) ^ q = (2 : ℝ) ^ (-q) * x ^ q := by
  rw [Real.div_rpow hx (by norm_num), Real.rpow_neg (by norm_num)]
  ring

/-- **Step 1 of the proof of Theorem 9.1, (9.48)**, AKM.txt 22831–22875: for `T ≥ 4` and `K ≥ 1`,
`S(T, K, σ) ⟹ S(2T, K(1 + C T^{-ε}), σ)` with `ε = δ(2 - σ)` and `C = C₁₀ M 2^ε`. The inputs are
(9.49) (Lemma 9.5), the deterministic bound of (9.50) (Lemma 9.2 at every `x`), Lemma 9.8, Lemma 9.10
and the measurability of the averages of `u` (from Lemma 9.7). `M ≥ 1` dominates the constants of
(9.50) at time `t′/2`. -/
theorem step48 {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P]
    {g : CoefficientField d Λ → Vec d → Vec d}
    {DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}
    {Du : CoefficientField d Λ → ℝ → Vec d → Vec d}
    (hDum : Measurable (fun p : CoefficientField d Λ × ℝ × Vec d => Du p.1 p.2.1 p.2.2))
    {σ δ C2 C5 C10 M : ℝ} (hσ : 1 < σ) (hσ2 : σ < 2) (hδ : 0 < δ) (hC10 : 0 < C10)
    (hM1 : 1 ≤ M) (hM2 : C2 * (2 : ℝ) ^ (1 / 2 : ℝ) ≤ M)
    (hM5 : C5 * (2 : ℝ) ^ ((1 / 2 : ℝ) + (d : ℝ) / 4) ≤ M)
    (h49 : ∀ T K : ℝ, 1 ≤ T → 1 ≤ K → semigroupAverageBound P g DyG T K σ →
      ∀ τ ∈ Icc (1 : ℝ) (2 * T), ∀ x : Vec d,
        AEOsBound P (fun a => |semigroupSolution g DyG a τ x|) σ
          (C5 * K * τ ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)))
    (h50 : ∀ a τ x, 0 < τ → |semigroupSolution g DyG a τ x| ≤ C2 * τ ^ (-(1 / 2 : ℝ)))
    (h98 : ∀ (a : CoefficientField d Λ) (t₁ s t₂ : ℝ), 1 ≤ t₁ → 1 ≤ s → t₁ ≤ t₂ → ∀ x : Vec d,
        ∫ y, semigroupSolution g DyG a t₂ y *
            homogenizedHeatKernel (homogenizedMatrix P) s (x - y) =
          (∫ y, semigroupSolution g DyG a t₁ y *
              homogenizedHeatKernel (homogenizedMatrix P) (s + t₂ - t₁) (x - y)) +
            ∫ t in t₁..t₂, ∫ y, dot ((homogenizedMatrix P - a y).mulVec (Du a t y))
              (gradient
                (fun y' => homogenizedHeatKernel (homogenizedMatrix P) (s + t₂ - t) (x - y')) y))
    (h910 : ∀ K t : ℝ, 1 ≤ K → 1 ≤ t →
        (∀ x : Vec d,
          (∀ᵐ a ∂P, |semigroupSolution g DyG a (t / 2) x| ≤ K * t ^ (-(1 / 2 : ℝ))) ∧
          AEOsBound P (fun a => |semigroupSolution g DyG a (t / 2) x|) σ
            (K * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4))) →
        ∀ s : ℝ, t ≤ s → ∀ x : Vec d,
          AEOsBound P (fun a => |∫ y, dot ((homogenizedMatrix P - a y).mulVec (Du a t y))
              (gradient (homogenizedHeatKernel (homogenizedMatrix P) s) (x - y))|) σ
            (C10 * K * t ^ (-(δ * (2 - σ)) - 1) * s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)))
    (hmeas : ∀ t s : ℝ, 1 ≤ t → t ≤ s → ∀ x : Vec d,
      AEMeasurable (fun a => |∫ y, semigroupSolution g DyG a t y *
        homogenizedHeatKernel (homogenizedMatrix P) s (x - y)|) P)
    (T K : ℝ) (hT : 4 ≤ T) (hK : 1 ≤ K) (hS : semigroupAverageBound P g DyG T K σ) :
    semigroupAverageBound P g DyG (2 * T)
      (K * (1 + C10 * M * (2 : ℝ) ^ (δ * (2 - σ)) * T ^ (-(δ * (2 - σ))))) σ := by
  set ε := δ * (2 - σ) with hεdef
  have hε : 0 < ε := mul_pos hδ (by linarith)
  set q := -(1 / 2 : ℝ) - (d : ℝ) / 4 with hqdef
  have hq : q ≤ 0 := by rw [hqdef]; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hT0 : 0 < T := by linarith
  have hextra : 0 ≤ C10 * M * (2 : ℝ) ^ ε * T ^ (-ε) := by
    have := Real.rpow_nonneg hT0.le (-ε)
    have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ε
    have : 0 ≤ M := by linarith
    positivity
  intro t' ht' s hs x
  have hs1 : 1 ≤ s := ht'.1.trans hs
  have hs0 : 0 < s := by linarith
  by_cases htT : t' ≤ T
  · refine (hS t' ⟨ht'.1, htT⟩ s hs x).mono_scale ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) (by linarith))
      (Real.rpow_nonneg hs0.le q)
  rw [not_le] at htT
  -- `t₁ = t′/2`, `t₂ = t′`
  set t₂ := t' with ht₂
  set t₁ := t' / 2 with ht₁
  have ht₁2 : 2 < t₁ := by rw [ht₁]; linarith
  have ht₁T : t₁ ≤ T := by rw [ht₁]; linarith [ht'.2]
  have ht₁₂ : t₁ ≤ t₂ := by rw [ht₁, ht₂]; linarith
  have ht₂₁ : t₂ - t₁ = t₁ := by rw [ht₁, ht₂]; ring
  -- the first term: `S(T, K, σ)` at `t₁` and the frequency `s + t₂ - t₁ ≥ s`
  have hA1 : AEOsBound P (fun a => |∫ y, semigroupSolution g DyG a t₁ y *
      homogenizedHeatKernel (homogenizedMatrix P) (s + t₂ - t₁) (x - y)|) σ (K * s ^ q) := by
    refine (hS t₁ ⟨by linarith, ht₁T⟩ (s + t₂ - t₁) (by linarith) x).mono_scale ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs0 (by linarith) hq)
      (by linarith)
  -- the second term: Lemma 9.10 at each time `c r ∈ [t₁, t₂]`, and Lemma (homogenizedMatrix P).4
  set c : ℝ → ℝ := fun r => max t₁ (min t₂ r) with hcdef
  have hcc : Continuous c := continuous_const.max (continuous_const.min continuous_id)
  have hc1 : ∀ r, t₁ ≤ c r := fun r => le_max_left _ _
  have hc2 : ∀ r, c r ≤ t₂ := fun r => max_le ht₁₂ (min_le_left _ _)
  have hcid : ∀ r ∈ Ioc t₁ t₂, c r = r := fun r hr => by
    simp only [hcdef, min_eq_right hr.2, max_eq_right hr.1.le]
  set τ' : ℝ → ℝ := fun r => s + t₂ - c r with hτ'def
  have hτ'c : Continuous τ' := continuous_const.sub hcc
  have hτ's : ∀ r, s ≤ τ' r := fun r => by simp only [hτ'def]; linarith [hc2 r]
  have hτ'0 : ∀ r, 0 < τ' r := fun r => lt_of_lt_of_le hs0 (hτ's r)
  set X : ℝ → CoefficientField d Λ → ℝ := fun r a =>
    |∫ y, dot (((homogenizedMatrix P) - a y).mulVec (Du a (c r) y)) (gradient (homogenizedHeatKernel (homogenizedMatrix P) (τ' r)) (x - y))|
    with hXdef
  have hXm : Measurable (Function.uncurry X) :=
    measurable_abs_lemma910Integral (homogenizedMatrix P) hDum hcc hτ'c hτ'0 x
  set MK := M * K with hMK
  have hMK1 : 1 ≤ MK := by rw [hMK]; nlinarith
  set θ : ℝ → ℝ := fun r => C10 * MK * c r ^ (-ε - 1) * τ' r ^ q with hθdef
  have hcpos : ∀ r, 0 < c r := fun r => by linarith [hc1 r]
  have hOs : ∀ r, OsBound P (X r) σ (θ r) := by
    intro r
    have hcr1 : 1 ≤ c r := by linarith [hc1 r]
    have hhyp : ∀ x' : Vec d,
        (∀ᵐ a ∂P, |semigroupSolution g DyG a (c r / 2) x'| ≤ MK * c r ^ (-(1 / 2 : ℝ))) ∧
        AEOsBound P (fun a => |semigroupSolution g DyG a (c r / 2) x'|) σ (MK * c r ^ q) := by
      intro x'
      have hτ0 : 1 ≤ c r / 2 := by linarith [hc1 r]
      have hτT : c r / 2 ≤ 2 * T := by linarith [hc2 r, ht'.2]
      refine ⟨ae_of_all _ fun a => ?_, ?_⟩
      · refine (h50 a (c r / 2) x' (by linarith)).trans ?_
        rw [half_rpow _ _ (hcpos r).le, neg_neg, ← mul_assoc]
        have h0 : 0 ≤ c r ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (hcpos r).le _
        have : C2 * (2 : ℝ) ^ (1 / 2 : ℝ) ≤ MK := hM2.trans (by rw [hMK]; nlinarith)
        exact mul_le_mul_of_nonneg_right (by linarith) h0
      · refine (h49 T K (by linarith) hK hS (c r / 2) ⟨hτ0, hτT⟩ x').mono_scale ?_
        rw [half_rpow _ _ (hcpos r).le]
        have h0 : 0 ≤ c r ^ q := Real.rpow_nonneg (hcpos r).le _
        have h2 : (2 : ℝ) ^ (-q) = (2 : ℝ) ^ ((1 / 2 : ℝ) + (d : ℝ) / 4) := by
          rw [hqdef]; ring_nf
        rw [h2]
        have : C5 * (2 : ℝ) ^ ((1 / 2 : ℝ) + (d : ℝ) / 4) * K ≤ MK := by
          rw [hMK]; exact mul_le_mul_of_nonneg_right hM5 (by linarith)
        calc C5 * K * ((2 : ℝ) ^ ((1 / 2 : ℝ) + (d : ℝ) / 4) * c r ^ q)
            = C5 * (2 : ℝ) ^ ((1 / 2 : ℝ) + (d : ℝ) / 4) * K * c r ^ q := by ring
          _ ≤ MK * c r ^ q := mul_le_mul_of_nonneg_right this h0
    have h := h910 MK (c r) hMK1 hcr1 hhyp (τ' r) (by simp only [hτ'def]; linarith [hc2 r]) x
    refine ⟨hXm.of_uncurry_left, h.2.1, h.2.2.1, ?_⟩
    have hθeq : θ r = C10 * MK * c r ^ (-(δ * (2 - σ)) - 1) * τ' r ^ q := by
      simp only [hθdef, hεdef]
    rw [hθeq]
    exact h.2.2.2
  -- `θ` is bounded by `B` and continuous
  set B : ℝ := C10 * MK * t₁ ^ (-ε - 1) * s ^ q with hBdef
  have hθB : ∀ r, θ r ≤ B := fun r => by
    have h1 : c r ^ (-ε - 1) ≤ t₁ ^ (-ε - 1) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (hc1 r) (by linarith)
    have h2 : τ' r ^ q ≤ s ^ q := Real.rpow_le_rpow_of_nonpos hs0 (hτ's r) hq
    have h3 : 0 ≤ c r ^ (-ε - 1) := Real.rpow_nonneg (hcpos r).le _
    have h4 : 0 ≤ τ' r ^ q := Real.rpow_nonneg (hτ'0 r).le _
    have h5 : 0 ≤ C10 * MK := by positivity
    simp only [hθdef, hBdef]
    calc C10 * MK * c r ^ (-ε - 1) * τ' r ^ q ≤ C10 * MK * t₁ ^ (-ε - 1) * τ' r ^ q := by gcongr
      _ ≤ C10 * MK * t₁ ^ (-ε - 1) * s ^ q := by gcongr
  have hθpos : ∀ r, 0 < θ r := fun r => (hOs r).2.2.1
  have hθc : Continuous θ := by
    refine ((continuous_const.mul (hcc.rpow_const fun r => Or.inl (hcpos r).ne')).mul
      (hτ'c.rpow_const fun r => Or.inl (hτ'0 r).ne'))
  set μ : Measure ℝ := volume.restrict (Ioc t₁ t₂) with hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hθi : Integrable θ μ :=
    Integrable.mono' (integrable_const B) hθc.aestronglyMeasurable
      (ae_of_all _ fun r => by rw [Real.norm_eq_abs, abs_of_pos (hθpos r)]; exact hθB r)
  have hμuniv : μ.real univ = t₂ - t₁ := by
    rw [hμ, measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le ht₁₂]
  have hθint_pos : 0 < ∫ r, θ r ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun r => (hθpos r).le) hθi]
    have hsupp : Function.support θ = univ :=
      eq_univ_of_forall fun r => (hθpos r).ne'
    rw [hsupp, hμ, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]
    exact ENNReal.ofReal_pos.2 (by linarith)
  have hA4 := (osBound_integral (P := P) hσ.le hXm (fun _ _ => abs_nonneg _) hθc.measurable hθi
    hθint_pos hOs).2
  have hθint_le : ∫ r, θ r ∂μ ≤ C10 * M * (2 : ℝ) ^ ε * T ^ (-ε) * K * s ^ q := by
    calc ∫ r, θ r ∂μ ≤ ∫ _r, B ∂μ := integral_mono hθi (integrable_const B) hθB
      _ = B * t₁ := by rw [integral_const, smul_eq_mul, hμuniv, ht₂₁, mul_comm]
      _ = C10 * MK * t₁ ^ (-ε) * s ^ q := by
          rw [hBdef]
          have : t₁ ^ (-ε - 1) * t₁ = t₁ ^ (-ε) := by
            rw [Real.rpow_sub (by linarith), Real.rpow_one]
            field_simp
          rw [← this]
          ring
      _ ≤ C10 * MK * ((2 : ℝ) ^ ε * T ^ (-ε)) * s ^ q := by
          have h1 : t₁ ^ (-ε) ≤ (T / 2) ^ (-ε) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (by rw [ht₁]; linarith) (by linarith)
          have h2 : (T / 2) ^ (-ε) = (2 : ℝ) ^ ε * T ^ (-ε) := by
            rw [half_rpow _ _ hT0.le, neg_neg]
          have h5 : 0 ≤ C10 * MK := by positivity
          have h6 : 0 ≤ s ^ q := Real.rpow_nonneg hs0.le _
          rw [← h2]
          gcongr
      _ = C10 * M * (2 : ℝ) ^ ε * T ^ (-ε) * K * s ^ q := by rw [hMK]; ring
  -- the pointwise decomposition, from Lemma 9.8
  have hpt : ∀ a, |∫ y, semigroupSolution g DyG a t₂ y * homogenizedHeatKernel (homogenizedMatrix P) s (x - y)| ≤
      |∫ y, semigroupSolution g DyG a t₁ y * homogenizedHeatKernel (homogenizedMatrix P) (s + t₂ - t₁) (x - y)| +
        ∫ r, X r a ∂μ := by
    intro a
    rw [h98 a t₁ s t₂ (by linarith) hs1 ht₁₂ x]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [intervalIntegral.integral_of_le ht₁₂]
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    simp only [hXdef, hτ'def, hcid r hr]
    exact abs_integral_dot_gradient_comp_sub (homogenizedMatrix P) (s + t₂ - r) x _
  have hsum := hA1.add (hA4.aeOsBound_of_ae_eq (ae_of_all _ fun _ => rfl)) hσ.le
  refine (AEOsBound.of_le (hmeas t₂ s (by linarith) hs x) hsum (ae_of_all _ hpt)).mono_scale ?_
  have h6 : 0 ≤ s ^ q := Real.rpow_nonneg hs0.le _
  nlinarith [hθint_le]

/-- `S(T, K, σ)` is monotone in `K`. -/
theorem semigroupAverageBound.mono_K {P : Measure (CoefficientField d Λ)}
    {g : CoefficientField d Λ → Vec d → Vec d}
    {DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d} {T K K' σ : ℝ}
    (h : semigroupAverageBound P g DyG T K σ) (hKK : K ≤ K') :
    semigroupAverageBound P g DyG T K' σ := fun t ht s hs x =>
  (h t ht s hs x).mono_scale (mul_le_mul_of_nonneg_right hKK
    (Real.rpow_nonneg (by linarith [ht.1]) _))

/-- `∑_{j < n} r^j ≤ (1 - r)⁻¹` for `0 ≤ r < 1`. -/
theorem geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ (1 - r)⁻¹ := by
  rw [geom_sum_eq hr1.ne n, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 n]) (by linarith)

/-- `(4 · 2^n)^{-ε} = 4^{-ε} (2^{-ε})^n`. -/
theorem four_mul_two_pow_rpow (n : ℕ) (ε : ℝ) :
    ((4 : ℝ) * 2 ^ n) ^ (-ε) = (4 : ℝ) ^ (-ε) * ((2 : ℝ) ^ (-ε)) ^ n := by
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((2 : ℝ) ^ (-ε)) n, ← Real.rpow_mul (by norm_num), mul_comm]

/-- **Theorem 9.1 for `σ ∈ (1, 2)`**, from the inputs: Step 1 (`step48`) and Step 2 of the printed
proof, AKM.txt 22829–22891. -/
theorem theorem_9_1_of_one_lt
    (hreg : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → semigroupSolution_regular_statement d Λ)
    (h92 : lemma_9_2_statement) (h95 : lemma_9_5_statement) (h97 : lemma_9_7_statement)
    (h98 : lemma_9_8_statement) (h910 : lemma_9_10_statement)
    (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 ≤ Λ) (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ < 2) :
    ∃ C : ℝ,
    ∀ (P : Measure (CoefficientField d Λ)) (g : CoefficientField d Λ → Vec d → Vec d)
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsSemigroupDecayData P g G DxG DyG →
      ∀ t : ℝ, 1 ≤ t → ∀ x : Vec d,
        AEOsBound P (fun a => |semigroupSolution g DyG a t x|) σ
          (C * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) := by
  obtain ⟨C2, hC2⟩ := h92 d hd Λ hΛ
  obtain ⟨C5, hC5⟩ := h95 d hd Λ hΛ σ ⟨by linarith, hσ2⟩
  obtain ⟨C7, hC7⟩ := h97 d hd Λ hΛ
  obtain ⟨δ, hδ, hC10'⟩ := h910 d hd Λ hΛ
  obtain ⟨C10, hC10⟩ := hC10' σ ⟨hσ1, hσ2⟩
  set C2p := max C2 0 with hC2p
  set C10p := max C10 1 with hC10p
  have hC10p0 : 0 < C10p := lt_of_lt_of_le one_pos (le_max_right _ _)
  set M := max 1 (max (C2p * (2 : ℝ) ^ (1 / 2 : ℝ)) (C5 * (2 : ℝ) ^ ((1 / 2 : ℝ) + (d : ℝ) / 4)))
    with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : C2p * (2 : ℝ) ^ (1 / 2 : ℝ) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM5 : C5 * (2 : ℝ) ^ ((1 / 2 : ℝ) + (d : ℝ) / 4) ≤ M :=
    (le_max_right _ _).trans (le_max_right _ _)
  set ε := δ * (2 - σ) with hεdef
  have hε : 0 < ε := mul_pos hδ (by linarith)
  set Cst := C10p * M * (2 : ℝ) ^ ε with hCst
  have hCst0 : 0 ≤ Cst := by positivity
  set r := (2 : ℝ) ^ (-ε) with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set E := (2 * Real.exp 1 - 1) ^ σ⁻¹ with hEdef
  have hE0 : 0 ≤ E := by
    have : 0 ≤ 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    positivity
  set K₀ := max 1 (E * (max C7 1 * (4 : ℝ) ^ ((d : ℝ) / 4))) with hK₀
  have hK₀1 : 1 ≤ K₀ := le_max_left _ _
  set L := Cst * (4 : ℝ) ^ (-ε) with hL
  have hL0 : 0 ≤ L := by positivity
  set Kinf := K₀ * Real.exp (L * (1 - r)⁻¹) with hKinf
  have hKinf1 : 1 ≤ Kinf := by
    have : 1 ≤ Real.exp (L * (1 - r)⁻¹) :=
      Real.one_le_exp (mul_nonneg hL0 (inv_nonneg.2 (by linarith)))
    nlinarith
  refine ⟨C5 * Kinf, ?_⟩
  intro P g G DxG DyG hD t ht x
  have : IsProbabilityMeasure P := hD.law.1
  obtain ⟨Du, hDu, hsol, hcont⟩ := hreg d hd Λ hΛ P g G DxG DyG hD
  -- the inputs, at this datum
  have h50 : ∀ a τ x, 0 < τ → |semigroupSolution g DyG a τ x| ≤ C2p * τ ^ (-(1 / 2 : ℝ)) := by
    intro a τ x hτ
    have h0 : 0 ≤ τ ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hτ.le _
    refine abs_le_of_essSup_le (hcont a τ hτ) (by positivity) ?_ x
    exact ((hC2 P g G DxG DyG Du hD hDu hsol a τ hτ).1).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) h0))
  have h49 := hC5 P g G DxG DyG hD
  have h98' := h98 d hd Λ hΛ P g G DxG DyG Du hD hDu
  have h910' : ∀ K t : ℝ, 1 ≤ K → 1 ≤ t →
      (∀ x : Vec d,
        (∀ᵐ a ∂P, |semigroupSolution g DyG a (t / 2) x| ≤ K * t ^ (-(1 / 2 : ℝ))) ∧
        AEOsBound P (fun a => |semigroupSolution g DyG a (t / 2) x|) σ
          (K * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4))) →
      ∀ s : ℝ, t ≤ s → ∀ x : Vec d,
        AEOsBound P (fun a => |∫ y, dot ((homogenizedMatrix P - a y).mulVec (Du a t y))
            (gradient (homogenizedHeatKernel (homogenizedMatrix P) s) (x - y))|) σ
          (C10p * K * t ^ (-(δ * (2 - σ)) - 1) * s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)) := by
    intro K t hK ht hyp s hs x
    refine (hC10 P g G DxG DyG Du hD hDu K t hK ht hyp s hs x).mono_scale ?_
    have h1 : 0 ≤ K * t ^ (-(δ * (2 - σ)) - 1) * s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) := by
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ t) (-(δ * (2 - σ)) - 1)
      have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ s) (-(1 / 2 : ℝ) - (d : ℝ) / 4)
      positivity
    have h2 := mul_le_mul_of_nonneg_right (le_max_left C10 1) h1
    simpa only [mul_assoc] using h2
  have hmeas : ∀ t s : ℝ, 1 ≤ t → t ≤ s → ∀ x : Vec d,
      AEMeasurable (fun a => |∫ y, semigroupSolution g DyG a t y *
        homogenizedHeatKernel (homogenizedMatrix P) s (x - y)|) P :=
    fun t s ht hts x => (hC7 P g G DxG DyG hD t ht s hts x).1
  have hstep := step48 hDu.2 hσ1 hσ2 hδ hC10p0 hM1 hM2 hM5 h49 h50 h98' h910' hmeas
  -- Step 2: the base `S(4, K₀, σ)` from Lemma 9.7
  have hbase : semigroupAverageBound P g DyG 4 K₀ σ := by
    intro τ hτ s hs x
    have h := (hC7 P g G DxG DyG hD τ hτ.1 s hs x).mono_exponent (by linarith) hσ2.le
    refine h.mono_scale ?_
    have hs0 : 0 < s := by linarith [hτ.1]
    have hsq : 0 ≤ s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) := Real.rpow_nonneg hs0.le _
    have hτd : τ ^ ((d : ℝ) / 4) ≤ (4 : ℝ) ^ ((d : ℝ) / 4) :=
      Real.rpow_le_rpow (by linarith [hτ.1]) hτ.2 (by positivity)
    have hτd0 : 0 ≤ τ ^ ((d : ℝ) / 4) := Real.rpow_nonneg (by linarith [hτ.1]) _
    have h7 : C7 * τ ^ ((d : ℝ) / 4) ≤ max C7 1 * (4 : ℝ) ^ ((d : ℝ) / 4) :=
      (mul_le_mul_of_nonneg_right (le_max_left C7 1) hτd0).trans
        (mul_le_mul_of_nonneg_left hτd (by positivity))
    have h8 : E * (C7 * τ ^ ((d : ℝ) / 4)) ≤ K₀ :=
      (mul_le_mul_of_nonneg_left h7 hE0).trans (le_max_right _ _)
    calc E * (C7 * τ ^ ((d : ℝ) / 4) * s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4))
        = E * (C7 * τ ^ ((d : ℝ) / 4)) * s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) := by ring
      _ ≤ K₀ * s ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4) := mul_le_mul_of_nonneg_right h8 hsq
  -- the induction on (9.48)
  have hind : ∀ n : ℕ, ∃ K : ℝ, 1 ≤ K ∧
      K ≤ K₀ * Real.exp (L * ∑ j ∈ Finset.range n, r ^ j) ∧
      semigroupAverageBound P g DyG (4 * 2 ^ n) K σ := by
    intro n
    induction n with
    | zero => exact ⟨K₀, hK₀1, by simp, by simpa using hbase⟩
    | succ n ih =>
      obtain ⟨K, hK1, hKle, hS⟩ := ih
      have hT : 4 ≤ (4 : ℝ) * 2 ^ n := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
      have h := hstep (4 * 2 ^ n) K hT hK1 hS
      have hx0 : 0 ≤ Cst * ((4 : ℝ) * 2 ^ n) ^ (-ε) := by positivity
      refine ⟨K * (1 + Cst * ((4 : ℝ) * 2 ^ n) ^ (-ε)), by nlinarith, ?_, ?_⟩
      · rw [Finset.sum_range_succ, mul_add L, Real.exp_add, ← mul_assoc]
        have hx : Cst * ((4 : ℝ) * 2 ^ n) ^ (-ε) = L * r ^ n := by
          rw [four_mul_two_pow_rpow, hL]; ring
        have h1 : 1 + Cst * ((4 : ℝ) * 2 ^ n) ^ (-ε) ≤ Real.exp (L * r ^ n) := by
          rw [hx, add_comm]; exact Real.add_one_le_exp _
        exact mul_le_mul hKle h1 (by positivity) (by positivity)
      · have heq : (4 : ℝ) * 2 ^ (n + 1) = 2 * (4 * 2 ^ n) := by ring
        rw [heq]
        exact h
  -- conclusion by Lemma 9.5
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt t (by norm_num : (1 : ℝ) < 2)
  obtain ⟨K, hK1, hKle, hS⟩ := hind n
  have hKKinf : K ≤ Kinf := by
    refine hKle.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith))
    exact mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hr0 hr1 n) hL0
  have hT1 : (1 : ℝ) ≤ 4 * 2 ^ n := by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]
  have h := h49 (4 * 2 ^ n) Kinf hT1 hKinf1 (hS.mono_K hKKinf) t
    ⟨ht, by nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)]⟩ x
  simpa only [mul_assoc] using h

/-- **Theorem 9.1 (Optimal decay of the parabolic semigroup)**, AKM.txt 21652–21660, from its
inputs: printed step proved; inputs open (b16: `semigroupSolution_regular_statement`, obligation card
c54; Lemmas 9.2, 9.5, 9.7, 9.8, 9.10). The proof follows AKM.txt 22829–22891 (route table in the
module docstring): reduction to `σ ∈ (1, 2)` (for `σ ≤ 1` by `AEOsBound.mono_exponent`), Step 1
(`step48`), Step 2 (`theorem_9_1_of_one_lt`). -/
theorem theorem_9_1_of
    (hreg : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → semigroupSolution_regular_statement d Λ)
    (h92 : lemma_9_2_statement) (h95 : lemma_9_5_statement) (h97 : lemma_9_7_statement)
    (h98 : lemma_9_8_statement) (h910 : lemma_9_10_statement) : theorem_9_1_statement := by
  intro d hd Λ hΛ σ hσ
  by_cases hσ1 : 1 < σ
  · exact theorem_9_1_of_one_lt hreg h92 h95 h97 h98 h910 d hd Λ hΛ σ hσ1 hσ.2
  · obtain ⟨C, hC⟩ := theorem_9_1_of_one_lt hreg h92 h95 h97 h98 h910 d hd Λ hΛ (3 / 2)
      (by norm_num) (by norm_num)
    refine ⟨(2 * Real.exp 1 - 1) ^ σ⁻¹ * C, fun P g G DxG DyG hD t ht x => ?_⟩
    have : IsProbabilityMeasure P := hD.law.1
    have h := (hC P g G DxG DyG hD t ht x).mono_exponent hσ.1 (by linarith)
    simpa only [mul_assoc] using h

end QSH
