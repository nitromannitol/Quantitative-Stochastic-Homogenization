import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Gradient
import QuantitativeStochasticHomogenization.Ch04.Sec06.RescaledAverages
import QuantitativeStochasticHomogenization.Ch04.Sec01.Proposition43

/-!
# Theorem 5.32, step 2: the deterministic part of the cutoff argument

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 5.32, the reduction (5.137) ⇐ (5.138) (AKM 15041-15055). The book closes it with
"the bound (5.136), and elementary estimates on the convergence of `F ∗ Φ_{r^{η-1}}` to `F` in
`H^γ(ℝ^d)`". Pairing the field `F ∗ Φ_t - F` against the bound (5.136) on a ball needs a cutoff
`χ` (fill). This file proves the two deterministic inputs of that fill:

* the duality of the normalized norms of (0.26) and (0.29):
  `|⨍_U f ψ| ≤ ‖f‖_{H^{-m}(U)} ‖ψ‖_{H^m(U)}` for a test function `ψ` in `U`
  (`abs_setAverage_mul_le_negativeIntegerSobolevNorm`);
* for `χ, G` smooth with compact support and `c ∈ ℝ`, every derivative of
  `x ↦ χ(cx)(Φ(t) ∗ G - G)(cx)` tends to `0` uniformly as `t → 0`
  (`derivsTendstoZeroUniformly_cutoff_heatSmooth_sub`), hence its normalized `H^m(U)` norm tends
  to `0` for `|U| < ∞` (`tendsto_integerSobolevTestNorm_cutoff_heatSmooth_sub`).

The second item uses the product rule for iterated coordinate derivatives in the form of uniform
bounds (`DerivsTendstoZeroUniformly.mul_left`), `∂^β(Φ(t) ∗ G) = Φ(t) ∗ ∂^β G`
(`foldr_coordinateDerivative_heatSmooth`), and the heat kernel as an approximate identity on
smooth compactly supported functions (`eventually_abs_heatSmooth_sub_le`). A vector field `F` is
treated componentwise.
-/

open MeasureTheory Filter
open scoped Topology ENNReal ContDiff Convolution

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ### Duality for the normalized `H^{-m}(U)` norm -/

theorem integerSobolevTestNorm_nonneg (m : ℕ) (U : Set (Vec d)) (ψ : Vec d → ℝ) :
    0 ≤ integerSobolevTestNorm m U ψ := by
  unfold integerSobolevTestNorm
  refine Finset.sum_nonneg fun β _ => ?_
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.sqrt_nonneg _)
  · exact le_rfl

theorem foldr_coordinateDerivative_const_mul {ψ : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (c : ℝ)
    (l : List (Fin d)) :
    l.foldr coordinateDerivative (fun x => c * ψ x) =
      fun x => c * l.foldr coordinateDerivative ψ x := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    exact coordinateDerivative_const_mul (foldr_coordinateDerivative_contDiff hψ l) c j

theorem multiIndexDerivative_const_mul {m : ℕ} {ψ : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (c : ℝ)
    (β : Fin d → Fin (m + 1)) :
    multiIndexDerivative β (fun x => c * ψ x) = fun x => c * multiIndexDerivative β ψ x :=
  foldr_coordinateDerivative_const_mul hψ c _

theorem integerSobolevTestNorm_const_mul {m : ℕ} {U : Set (Vec d)} {ψ : Vec d → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (c : ℝ) :
    integerSobolevTestNorm m U (fun x => c * ψ x) = |c| * integerSobolevTestNorm m U ψ := by
  unfold integerSobolevTestNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  split_ifs
  · rw [multiIndexDerivative_const_mul hψ c β, scalarRms_const_mul]
    ring
  · rw [mul_zero]

theorem setAverage_mul_const_mul (U : Set (Vec d)) (f ψ : Vec d → ℝ) (c : ℝ) :
    (⨍ x in U, f x * (c * ψ x)) = c * ⨍ x in U, f x * ψ x := by
  have e : (fun x => f x * (c * ψ x)) = fun x => c * (f x * ψ x) := by
    funext x
    ring
  rw [e, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, integral_const_mul]
  ring

/-- **Duality for the normalized norms** (fill): for a test function `ψ` in `U` and `f` with
finite `H^{-m}(U)` norm, `|⨍_U f ψ| ≤ ‖f‖_{H^{-m}(U)} ‖ψ‖_{H^m(U)}`. -/
theorem abs_setAverage_mul_le_negativeIntegerSobolevNorm {m : ℕ} {U : Set (Vec d)}
    {f ψ : Vec d → ℝ} (hψ : IsSpatialTest U ψ) (hf : negativeIntegerSobolevNorm m U f ≠ ⊤) :
    |⨍ x in U, f x * ψ x| ≤
      (negativeIntegerSobolevNorm m U f).toReal * integerSobolevTestNorm m U ψ := by
  have hN : 0 ≤ integerSobolevTestNorm m U ψ := integerSobolevTestNorm_nonneg m U ψ
  have hT : 0 ≤ (negativeIntegerSobolevNorm m U f).toReal := ENNReal.toReal_nonneg
  have key : ∀ c : ℝ, 0 < c → c * integerSobolevTestNorm m U ψ ≤ 1 →
      c * |⨍ x in U, f x * ψ x| ≤ (negativeIntegerSobolevNorm m U f).toReal := by
    intro c hc hcN
    have hadm : IsSpatialTest U (fun x => c * ψ x) ∧
        integerSobolevTestNorm m U (fun x => c * ψ x) ≤ 1 := by
      refine ⟨isSpatialTest_const_mul hψ c, ?_⟩
      rw [integerSobolevTestNorm_const_mul hψ.1 c, abs_of_pos hc]
      exact hcN
    have hle := le_iSup (fun ψ' : {ψ' : Vec d → ℝ // IsSpatialTest U ψ' ∧
        integerSobolevTestNorm m U ψ' ≤ 1} =>
        ENNReal.ofReal |⨍ x in U, f x * ψ'.1 x ∂volume|) ⟨_, hadm⟩
    change ENNReal.ofReal |⨍ x in U, f x * (c * ψ x)| ≤ negativeIntegerSobolevNorm m U f at hle
    rw [setAverage_mul_const_mul, abs_mul, abs_of_pos hc] at hle
    exact (ENNReal.ofReal_le_iff_le_toReal hf).mp hle
  rcases hN.lt_or_eq with hN0 | hN0
  · have h := key (integerSobolevTestNorm m U ψ)⁻¹ (inv_pos.mpr hN0)
      (by rw [inv_mul_cancel₀ hN0.ne'])
    calc |⨍ x in U, f x * ψ x|
        = integerSobolevTestNorm m U ψ *
            ((integerSobolevTestNorm m U ψ)⁻¹ * |⨍ x in U, f x * ψ x|) := by
          field_simp
      _ ≤ integerSobolevTestNorm m U ψ * (negativeIntegerSobolevNorm m U f).toReal :=
          mul_le_mul_of_nonneg_left h hN
      _ = _ := mul_comm _ _
  · rw [← hN0, mul_zero]
    by_contra hA'
    have hA : 0 < |⨍ x in U, f x * ψ x| := lt_of_not_ge hA'
    have h := key (((negativeIntegerSobolevNorm m U f).toReal + 1) / |⨍ x in U, f x * ψ x|)
      (div_pos (by linarith) hA) (by rw [← hN0, mul_zero]; exact zero_le_one)
    rw [div_mul_cancel₀ _ hA.ne'] at h
    linarith

/-! ### Iterated coordinate derivatives: sums, dilations -/

theorem foldr_coordinateDerivative_add {f g : Vec d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (l : List (Fin d)) :
    l.foldr coordinateDerivative (fun x => f x + g x) =
      fun x => l.foldr coordinateDerivative f x + l.foldr coordinateDerivative g x := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, ih]
    funext x
    exact TwoScale.coordinateDerivative_add_of_contDiff
      (foldr_coordinateDerivative_contDiff hf l) (foldr_coordinateDerivative_contDiff hg l) j x

theorem foldr_coordinateDerivative_neg (f : Vec d → ℝ) (l : List (Fin d)) :
    l.foldr coordinateDerivative (fun x => -f x) =
      fun x => -l.foldr coordinateDerivative f x := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    exact coordinateDerivative_fun_neg _ j

theorem foldr_coordinateDerivative_sub {f g : Vec d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (l : List (Fin d)) :
    l.foldr coordinateDerivative (fun x => f x - g x) =
      fun x => l.foldr coordinateDerivative f x - l.foldr coordinateDerivative g x := by
  have h := foldr_coordinateDerivative_add hf hg.neg l
  have e : (fun x => f x - g x) = fun x => f x + -g x := by
    funext x
    ring
  rw [e, h, foldr_coordinateDerivative_neg]
  funext x
  simp only [sub_eq_add_neg]

/-- `∂_{j₁} ⋯ ∂_{jₙ} (h(c ·)) = cⁿ (∂_{j₁} ⋯ ∂_{jₙ} h)(c ·)`. -/
theorem foldr_coordinateDerivative_comp_smul {h : Vec d → ℝ} (hh : ContDiff ℝ ∞ h) (c : ℝ)
    (l : List (Fin d)) :
    l.foldr coordinateDerivative (fun x => h (c • x)) =
      fun x => c ^ l.length * l.foldr coordinateDerivative h (c • x) := by
  induction l with
  | nil =>
    funext x
    simp
  | cons j l ih =>
    rw [List.foldr_cons, ih]
    funext y
    rw [TwoScale.coordinateDerivative_const_mul_comp_smul
      ((foldr_coordinateDerivative_contDiff hh l).differentiable (by simp)), List.foldr_cons,
      List.length_cons, pow_succ]
    ring

theorem exists_bound_foldr_coordinateDerivative {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (l : List (Fin d)) :
    ∃ M, 0 ≤ M ∧ ∀ x, |l.foldr coordinateDerivative χ x| ≤ M := by
  obtain ⟨h1, h2⟩ := foldr_coordinateDerivative_smooth hχ hcχ l
  obtain ⟨C, hC⟩ := h1.continuous.bounded_above_of_compact_support h2
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have h := hC x
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

/-! ### Uniform convergence of all derivatives -/

/-- All the iterated coordinate derivatives of `g t` tend to `0` uniformly on `ℝ^d` along `L`. -/
def DerivsTendstoZeroUniformly (L : Filter ℝ) (g : ℝ → Vec d → ℝ) : Prop :=
  ∀ (l : List (Fin d)) (ε : ℝ), 0 < ε →
    ∀ᶠ t in L, ∀ x, |l.foldr coordinateDerivative (g t) x| ≤ ε

/-- The product rule for iterated derivatives, in the form of uniform bounds: the derivatives of
`χ g_t` tend to `0` uniformly when those of `g_t` do and `χ` is smooth with compact support. -/
theorem eventually_abs_foldr_coordinateDerivative_mul_le (l : List (Fin d)) :
    ∀ {L : Filter ℝ} {g : ℝ → Vec d → ℝ}, (∀ᶠ t in L, ContDiff ℝ ∞ (g t)) →
      DerivsTendstoZeroUniformly L g → ∀ {χ : Vec d → ℝ}, ContDiff ℝ ∞ χ →
        HasCompactSupport χ → ∀ ε : ℝ, 0 < ε →
          ∀ᶠ t in L, ∀ x, |l.foldr coordinateDerivative (fun x => χ x * g t x) x| ≤ ε := by
  induction l with
  | nil =>
    intro L g _ hg χ hχ hcχ ε hε
    obtain ⟨M, hM, hχM⟩ := exists_bound_foldr_coordinateDerivative hχ hcχ []
    filter_upwards [hg [] (ε / (M + 1)) (by positivity)] with t ht x
    have h1 : |χ x| ≤ M := hχM x
    have h2 : |g t x| ≤ ε / (M + 1) := ht x
    show |χ x * g t x| ≤ ε
    rw [abs_mul]
    calc |χ x| * |g t x| ≤ M * (ε / (M + 1)) := mul_le_mul h1 h2 (abs_nonneg _) hM
      _ ≤ ε := by
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith
  | cons j l ih =>
    intro L g hgs hg χ hχ hcχ ε hε
    have hgs' : ∀ᶠ t in L, ContDiff ℝ ∞ (coordinateDerivative j (g t)) :=
      hgs.mono fun t ht => contDiff_coordinateDerivative ht j
    have hg' : DerivsTendstoZeroUniformly L (fun t => coordinateDerivative j (g t)) := by
      intro l' ε' hε'
      filter_upwards [hg (l' ++ [j]) ε' hε'] with t ht x
      have h := ht x
      rw [List.foldr_append, List.foldr_cons, List.foldr_nil] at h
      exact h
    have h1 := ih hgs hg (contDiff_coordinateDerivative hχ j)
      (hasCompactSupport_coordinateDerivative hcχ j) (ε / 2) (half_pos hε)
    have h2 := ih hgs' hg' hχ hcχ (ε / 2) (half_pos hε)
    filter_upwards [h1, h2, hgs] with t ht1 ht2 hts x
    have hprod : ContDiff ℝ ∞ (fun x => χ x * g t x) := hχ.mul hts
    have ed : coordinateDerivative j (fun x => χ x * g t x) =
        fun x => coordinateDerivative j χ x * g t x + χ x * coordinateDerivative j (g t) x := by
      funext x
      exact TwoScale.coordinateDerivative_mul_of_contDiff hχ hts j x
    have e : (j :: l).foldr coordinateDerivative (fun x => χ x * g t x) =
        fun x => l.foldr coordinateDerivative (fun x => coordinateDerivative j χ x * g t x) x +
          l.foldr coordinateDerivative (fun x => χ x * coordinateDerivative j (g t) x) x := by
      rw [foldr_coordinateDerivative_perm hprod (List.perm_append_singleton j l).symm,
        List.foldr_append, List.foldr_cons, List.foldr_nil, ed]
      exact foldr_coordinateDerivative_add ((contDiff_coordinateDerivative hχ j).mul hts)
        (hχ.mul (contDiff_coordinateDerivative hts j)) l
    rw [e]
    calc _ ≤ |l.foldr coordinateDerivative (fun x => coordinateDerivative j χ x * g t x) x| +
          |l.foldr coordinateDerivative (fun x => χ x * coordinateDerivative j (g t) x) x| :=
          abs_add_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (ht1 x) (ht2 x)
      _ = ε := add_halves ε

theorem DerivsTendstoZeroUniformly.mul_left {L : Filter ℝ} {g : ℝ → Vec d → ℝ}
    (hg : DerivsTendstoZeroUniformly L g) (hgs : ∀ᶠ t in L, ContDiff ℝ ∞ (g t))
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) :
    DerivsTendstoZeroUniformly L (fun t x => χ x * g t x) := fun l ε hε =>
  eventually_abs_foldr_coordinateDerivative_mul_le l hgs hg hχ hcχ ε hε

theorem DerivsTendstoZeroUniformly.comp_smul {L : Filter ℝ} {g : ℝ → Vec d → ℝ}
    (hg : DerivsTendstoZeroUniformly L g) (hgs : ∀ᶠ t in L, ContDiff ℝ ∞ (g t)) (c : ℝ) :
    DerivsTendstoZeroUniformly L (fun t x => g t (c • x)) := by
  intro l ε hε
  filter_upwards [hg l (ε / (|c| ^ l.length + 1)) (by positivity), hgs] with t ht hts x
  show |l.foldr coordinateDerivative (fun x => g t (c • x)) x| ≤ ε
  rw [foldr_coordinateDerivative_comp_smul hts c l, abs_mul, abs_pow]
  have hc : 0 ≤ |c| ^ l.length := by positivity
  calc |c| ^ l.length * |l.foldr coordinateDerivative (g t) (c • x)|
      ≤ |c| ^ l.length * (ε / (|c| ^ l.length + 1)) := mul_le_mul_of_nonneg_left (ht _) hc
    _ ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith

/-! ### The heat kernel as an approximate identity -/

theorem heatSmooth_apply (t : ℝ) (H : Vec d → ℝ) (x : Vec d) :
    heatSmooth t H x = ∫ y, euclideanHeatKernel t y * H (x - y) := by
  simp only [heatSmooth, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]

theorem contDiff_heatSmooth {t : ℝ} (ht : 0 < t) {G : Vec d → ℝ} (hG : ContDiff ℝ ∞ G)
    (hcG : HasCompactSupport G) : ContDiff ℝ ∞ (heatSmooth t G) :=
  hcG.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
    (integrable_euclideanHeatKernel ht).locallyIntegrable hG

/-- (fill) For `|H| ≤ M` and `H` Lipschitz with constant `Lip`, at every `δ ≥ 0`:
`|Φ(t) ∗ H(x) - H(x)| ≤ Lip δ + 2M 2^{d/2} exp(-δ²/(8t))` (near part and Gaussian tail). -/
theorem abs_heatSmooth_sub_le {t : ℝ} (ht : 0 < t) {H : Vec d → ℝ} (hHc : Continuous H)
    (hcH : HasCompactSupport H) {M Lip : ℝ} (hM : ∀ x, |H x| ≤ M) (hLip : 0 ≤ Lip)
    (hL : ∀ x y, |H x - H y| ≤ Lip * euclideanNorm (x - y)) {δ : ℝ} (hδ : 0 ≤ δ) (x : Vec d) :
    |heatSmooth t H x - H x| ≤
      Lip * δ + 2 * M * (2 ^ ((d : ℝ) / 2) * Real.exp (-(δ ^ 2 / (8 * t)))) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  have hK : Integrable (euclideanHeatKernel (d := d) t) := integrable_euclideanHeatKernel ht
  have hK0 : ∀ y : Vec d, 0 ≤ euclideanHeatKernel t y := euclideanHeatKernel_nonneg ht.le
  have hKc : Continuous (euclideanHeatKernel (d := d) t) :=
    (contDiff_euclideanHeatKernel t).continuous
  set S : Set (Vec d) := {y | δ ≤ euclideanNorm y} with hSdef
  have hS : MeasurableSet S :=
    (isClosed_le continuous_const continuous_euclideanNorm).measurableSet
  have hI1 : Integrable (fun y => euclideanHeatKernel t y * H (x - y)) :=
    integrable_mul_comp_sub_of_compact hKc hHc hcH x
  have hI2 : Integrable (fun y => euclideanHeatKernel t y * H x) := hK.mul_const _
  have e : (fun y => euclideanHeatKernel t y * (H (x - y) - H x)) =
      fun y => euclideanHeatKernel t y * H (x - y) - euclideanHeatKernel t y * H x := by
    funext y
    ring
  have hI : Integrable (fun y => euclideanHeatKernel t y * (H (x - y) - H x)) := by
    rw [e]
    exact hI1.sub hI2
  have hdiff : heatSmooth t H x - H x =
      ∫ y, euclideanHeatKernel t y * (H (x - y) - H x) := by
    rw [heatSmooth_apply, e, integral_sub hI1 hI2, integral_mul_const,
      integral_euclideanHeatKernel ht, one_mul]
  have hpt : ∀ y, |euclideanHeatKernel t y * (H (x - y) - H x)| ≤
      Lip * δ * euclideanHeatKernel t y + 2 * M * S.indicator (euclideanHeatKernel t) y := by
    intro y
    rw [abs_mul, abs_of_nonneg (hK0 y)]
    have hLδ : 0 ≤ Lip * δ * euclideanHeatKernel t y := mul_nonneg (mul_nonneg hLip hδ) (hK0 y)
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      have h2M : |H (x - y) - H x| ≤ 2 * M := by
        have h1 := abs_le.mp (hM (x - y))
        have h2 := abs_le.mp (hM x)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have := mul_le_mul_of_nonneg_left h2M (hK0 y)
      linarith
    · rw [Set.indicator_of_notMem hy, mul_zero, add_zero]
      have hyδ : euclideanNorm y < δ := lt_of_not_ge hy
      have hLy : |H (x - y) - H x| ≤ Lip * δ := by
        have h := hL (x - y) x
        rw [show x - y - x = -y by abel, BaseExponent.euclideanNorm_neg] at h
        exact h.trans (mul_le_mul_of_nonneg_left hyδ.le hLip)
      have := mul_le_mul_of_nonneg_left hLy (hK0 y)
      linarith
  have htail := setIntegral_heatKernel_le_of_far (0 : Vec d) (Real.sqrt_pos.mpr ht) hδ hS
    (fun y hy => by rw [sub_zero]; exact hy)
  simp only [heatKernel, sub_zero] at htail
  rw [Real.sq_sqrt ht.le] at htail
  have hInt1 : Integrable (fun y => Lip * δ * euclideanHeatKernel t y) := hK.const_mul _
  have hInt2 : Integrable (fun y => 2 * M * S.indicator (euclideanHeatKernel t) y) :=
    (hK.indicator hS).const_mul _
  rw [hdiff]
  calc |∫ y, euclideanHeatKernel t y * (H (x - y) - H x)|
      ≤ ∫ y, |euclideanHeatKernel t y * (H (x - y) - H x)| := abs_integral_le_integral_abs
    _ ≤ ∫ y, (Lip * δ * euclideanHeatKernel t y +
          2 * M * S.indicator (euclideanHeatKernel t) y) :=
        integral_mono hI.abs (hInt1.add hInt2) hpt
    _ = Lip * δ + 2 * M * ∫ y in S, euclideanHeatKernel t y := by
        rw [integral_add hInt1 hInt2, integral_const_mul, integral_const_mul,
          integral_euclideanHeatKernel ht, mul_one, integral_indicator hS]
    _ ≤ Lip * δ + 2 * M * (2 ^ ((d : ℝ) / 2) * Real.exp (-(δ ^ 2 / (8 * t)))) := by
        have := mul_le_mul_of_nonneg_left htail (by positivity : (0 : ℝ) ≤ 2 * M)
        linarith

/-- (fill) **The heat kernel is an approximate identity** on smooth compactly supported
functions: `Φ(t) ∗ H → H` uniformly as `t → 0`. -/
theorem eventually_abs_heatSmooth_sub_le {H : Vec d → ℝ} (hH : ContDiff ℝ ∞ H)
    (hcH : HasCompactSupport H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, |heatSmooth t H x - H x| ≤ ε := by
  obtain ⟨M, -, hM⟩ := exists_bound_foldr_coordinateDerivative hH hcH []
  have hB : ∀ i : Fin d, ∃ B, 0 ≤ B ∧ ∀ z, |coordinateDerivative i H z| ≤ B := fun i =>
    exists_bound_foldr_coordinateDerivative hH hcH [i]
  choose B hB0 hB using hB
  have hLip : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => hB0 i
  have hL : ∀ x y, |H x - H y| ≤ (∑ i, B i) * euclideanNorm (x - y) :=
    abs_sub_le_of_forall_coordinateDerivative_le (hH.differentiable (by simp)) hB
  set δ : ℝ := ε / (2 * ((∑ i, B i) + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hLδ : (∑ i, B i) * δ ≤ ε / 2 := by
    rw [hδdef, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have htend : Tendsto
      (fun t : ℝ => 2 * M * (2 ^ ((d : ℝ) / 2) * Real.exp (-(δ ^ 2 / (8 * t)))))
      (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => δ ^ 2 / (8 * t)) (𝓝[>] 0) atTop := by
      have h0 := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop
        (show 0 < δ ^ 2 / 8 by positivity)
      exact Tendsto.congr (fun t => by ring) h0
    have h2 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul
      (2 ^ ((d : ℝ) / 2))).const_mul (2 * M)
    simpa only [mul_zero, Function.comp_def] using h2
  filter_upwards [htend.eventually (eventually_le_nhds (half_pos hε)), self_mem_nhdsWithin]
    with t ht1 ht0 x
  have ht1' : 2 * M * (2 ^ ((d : ℝ) / 2) * Real.exp (-(δ ^ 2 / (8 * t)))) ≤ ε / 2 := ht1
  have := abs_heatSmooth_sub_le ht0 hH.continuous hcH (fun z => hM z) hLip hL hδ.le x
  linarith

theorem eventually_contDiff_heatSmooth_sub {G : Vec d → ℝ} (hG : ContDiff ℝ ∞ G)
    (hcG : HasCompactSupport G) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ContDiff ℝ ∞ (fun x => heatSmooth t G x - G x) :=
  eventually_mem_nhdsWithin.mono fun _ ht => (contDiff_heatSmooth ht hG hcG).sub hG

/-- (fill) Every derivative of `Φ(t) ∗ G - G` tends to `0` uniformly as `t → 0`, by
`∂^β(Φ(t) ∗ G) = Φ(t) ∗ ∂^β G` and the approximate identity. -/
theorem derivsTendstoZeroUniformly_heatSmooth_sub {G : Vec d → ℝ} (hG : ContDiff ℝ ∞ G)
    (hcG : HasCompactSupport G) :
    DerivsTendstoZeroUniformly (𝓝[>] (0 : ℝ)) (fun t x => heatSmooth t G x - G x) := by
  intro l ε hε
  have hs := foldr_coordinateDerivative_smooth hG hcG l
  filter_upwards [eventually_abs_heatSmooth_sub_le hs.1 hs.2 hε, self_mem_nhdsWithin]
    with t ht ht0 x
  show |l.foldr coordinateDerivative (fun x => heatSmooth t G x - G x) x| ≤ ε
  rw [foldr_coordinateDerivative_sub (contDiff_heatSmooth ht0 hG hcG) hG,
    foldr_coordinateDerivative_heatSmooth ht0 hG hcG]
  exact ht x

/-- (fill) **Item (2)**: for `χ, G` smooth with compact support and `c ∈ ℝ`, every derivative of
`x ↦ χ(cx)(Φ(t) ∗ G - G)(cx)` tends to `0` uniformly as `t → 0`. -/
theorem derivsTendstoZeroUniformly_cutoff_heatSmooth_sub {χ G : Vec d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) (hG : ContDiff ℝ ∞ G)
    (hcG : HasCompactSupport G) (c : ℝ) :
    DerivsTendstoZeroUniformly (𝓝[>] (0 : ℝ))
      (fun t x => χ (c • x) * (heatSmooth t G (c • x) - G (c • x))) := by
  have h1 := (derivsTendstoZeroUniformly_heatSmooth_sub hG hcG).mul_left
    (eventually_contDiff_heatSmooth_sub hG hcG) hχ hcχ
  have h1s : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ContDiff ℝ ∞ (fun x => χ x * (heatSmooth t G x - G x)) :=
    (eventually_contDiff_heatSmooth_sub hG hcG).mono fun _ ht => hχ.mul ht
  exact h1.comp_smul h1s c

/-- The derivatives `∂^β` of `x ↦ χ(cx)(Φ(t) ∗ G - G)(cx)` are uniformly at most `ε` for
small `t > 0`. -/
theorem eventually_abs_multiIndexDerivative_cutoff_heatSmooth_sub_le {χ G : Vec d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) (hG : ContDiff ℝ ∞ G)
    (hcG : HasCompactSupport G) (c : ℝ) {m : ℕ} (β : Fin d → Fin (m + 1)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, |multiIndexDerivative β
      (fun x => χ (c • x) * (heatSmooth t G (c • x) - G (c • x))) x| ≤ ε :=
  derivsTendstoZeroUniformly_cutoff_heatSmooth_sub hχ hcχ hG hcG c
    ((List.finRange d).flatMap fun j => List.replicate (β j).val j) ε hε

/-! ### The normalized `H^m(U)` norm -/

theorem scalarRms_le_of_forall_abs_le {U : Set (Vec d)} (hU : volume U ≠ ⊤) {f : Vec d → ℝ}
    {ε : ℝ} (hε : 0 ≤ ε) (hf : ∀ x, |f x| ≤ ε) : scalarRms volume U f ≤ ε := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hU
  have hint : ∫ x in U, f x ^ 2 ≤ ∫ x in U, ε ^ 2 :=
    integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg (f x)) (integrable_const _)
      (Eventually.of_forall fun x => by
        have h := pow_le_pow_left₀ (abs_nonneg (f x)) (hf x) 2
        rwa [sq_abs] at h)
  rw [setIntegral_const, smul_eq_mul] at hint
  show Real.sqrt (⨍ x in U, f x ^ 2) ≤ ε
  rw [setAverage_eq, smul_eq_mul]
  calc Real.sqrt ((volume.real U)⁻¹ * ∫ x in U, f x ^ 2) ≤ Real.sqrt (ε ^ 2) := by
        apply Real.sqrt_le_sqrt
        rcases eq_or_lt_of_le (measureReal_nonneg (μ := volume) (s := U)) with h0 | hpos
        · rw [← h0, inv_zero, zero_mul]
          positivity
        · calc (volume.real U)⁻¹ * ∫ x in U, f x ^ 2
              ≤ (volume.real U)⁻¹ * (volume.real U * ε ^ 2) :=
                mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hpos.le)
            _ = ε ^ 2 := by field_simp
    _ = ε := Real.sqrt_sq hε

/-- Uniform convergence of all derivatives gives convergence of the normalized `H^m(U)` norm,
for `|U| < ∞`. -/
theorem tendsto_integerSobolevTestNorm_of_derivsTendstoZeroUniformly {L : Filter ℝ}
    {g : ℝ → Vec d → ℝ} (hg : DerivsTendstoZeroUniformly L g) (m : ℕ) {U : Set (Vec d)}
    (hU : volume U ≠ ⊤) :
    Tendsto (fun t => integerSobolevTestNorm m U (g t)) L (𝓝 0) := by
  set K : ℝ := ∑ β : Fin d → Fin (m + 1),
    (volume U).toReal ^ ((((∑ j : Fin d, (β j).val : ℕ) : ℝ) - m) / d) with hKdef
  have hK : 0 ≤ K := Finset.sum_nonneg fun β _ => Real.rpow_nonneg ENNReal.toReal_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / (2 * (K + 1)) := by positivity
  have hall : ∀ᶠ t in L, ∀ β : Fin d → Fin (m + 1), ∀ x,
      |multiIndexDerivative β (g t) x| ≤ ε / (2 * (K + 1)) :=
    eventually_all.mpr fun β =>
      hg ((List.finRange d).flatMap fun j => List.replicate (β j).val j) _ hε'
  filter_upwards [hall] with t ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integerSobolevTestNorm_nonneg _ _ _)]
  calc integerSobolevTestNorm m U (g t) ≤ K * (ε / (2 * (K + 1))) := by
        unfold integerSobolevTestNorm
        rw [hKdef, Finset.sum_mul]
        refine Finset.sum_le_sum fun β _ => ?_
        split_ifs
        · exact mul_le_mul_of_nonneg_left (scalarRms_le_of_forall_abs_le hU hε'.le (ht β))
            (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        · exact mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) hε'.le
    _ < ε := by
        rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
        nlinarith

/-- (fill) **Item (2) in the normalized norm**: for `χ, G` smooth with compact support, `c ∈ ℝ`
and `|U| < ∞`, `‖χ(c ·)(Φ(t) ∗ G - G)(c ·)‖_{H^m(U)} → 0` as `t → 0`. -/
theorem tendsto_integerSobolevTestNorm_cutoff_heatSmooth_sub {χ G : Vec d → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) (hG : ContDiff ℝ ∞ G)
    (hcG : HasCompactSupport G) (c : ℝ) (m : ℕ) {U : Set (Vec d)} (hU : volume U ≠ ⊤) :
    Tendsto (fun t => integerSobolevTestNorm m U
      (fun x => χ (c • x) * (heatSmooth t G (c • x) - G (c • x)))) (𝓝[>] 0) (𝓝 0) :=
  tendsto_integerSobolevTestNorm_of_derivsTendstoZeroUniformly
    (derivsTendstoZeroUniformly_cutoff_heatSmooth_sub hχ hcχ hG hcG c) m hU

end QSH
