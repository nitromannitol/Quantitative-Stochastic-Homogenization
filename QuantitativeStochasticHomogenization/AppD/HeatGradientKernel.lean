import QuantitativeStochasticHomogenization.AppD.HeatEnergyIdentity
import QuantitativeStochasticHomogenization.AppD.HeatSemigroupDerivatives
import QuantitativeStochasticHomogenization.AppD.LaplacianExpansion
import QuantitativeStochasticHomogenization.AppD.DerivativeCommutation

/-!
# Appendix D: the derivatives of order `k` of the heat flow of a test function

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, proof of Lemma D.3 (AKM.txt 29179-29197): by the semigroup property of the heat kernel
and Young's inequality for convolutions,
`‖∇^k Φ(t, ·) ∗ u‖_{L²} = ‖∇ Φ(t/2, ·) ∗ ∇^{k-1} Φ(t/2, ·) ∗ u‖_{L²}
  ≤ ‖∇ Φ(t/2, ·)‖_{L¹} ‖∇^{k-1} Φ(t/2, ·) ∗ u‖_{L²} ≤ C t^{-1/2} ‖∇^{k-1} Φ(t/2, ·) ∗ u‖_{L²}`
(`kconv_heatKernelDeriv_cons`, `lintegral_enorm_kconv_heatKernelDeriv_cons_le`), so that the
weighted time integral of order `k` is bounded by that of order `k - 1`
(`lintegral_heatGradSq_succ_le`, with `t = 2s`); "we may therefore restrict to `k = 1`", which is
(D.6) (`lintegral_heatGradSq_one_le`, from the energy identity `lintegral_heatEnergy_le`). By
induction on `k`, `∫_0^∞ t^{k-1} ‖∇^k Φ(t, ·) ∗ ψ‖²_{L²} dt ≤ C ‖ψ‖²_{L²}` for a smooth compactly
supported `ψ` (`lintegral_heatGradSq_le_of_smooth`); the extension to `u ∈ L²` is by density in
`HeatGradientL2`.

Here `heatKernelDeriv t l = ∂_{l₁} ⋯ ∂_{l_m} Φ(t, ·)` and `heatGradSq k t u x` is the squared
Euclidean norm `∑_{w} |(∂_{w₁} ⋯ ∂_{w_k} Φ(t, ·) ∗ u)(x)|²` of the tensor `(∇^k Φ(t, ·) ∗ u)(x)`.
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Convolution

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The derivative `∂_{l₁} ⋯ ∂_{l_m} Φ(t, ·)` of the heat kernel along a list of coordinates. -/
def heatKernelDeriv (t : ℝ) (l : List (Fin d)) : Vec d → ℝ :=
  l.foldr coordinateDerivative (euclideanHeatKernel t)

/-- The squared Euclidean norm `|∇^k Φ(t, ·) ∗ u|²(x) = ∑_{w} |(∂_{w₁} ⋯ ∂_{w_k} Φ(t, ·) ∗ u)(x)|²`
of the tensor of the `k`-th derivatives of the heat kernel convolved with `u`. -/
def heatGradSq (k : ℕ) (t : ℝ) (u : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∑ w : Fin k → Fin d, kconv (heatKernelDeriv t (List.ofFn w)) u x ^ 2

theorem heatGradSq_nonneg (k : ℕ) (t : ℝ) (u : Vec d → ℝ) (x : Vec d) :
    0 ≤ heatGradSq k t u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem ofReal_sq_eq_enorm_sq (a : ℝ) : ENNReal.ofReal (a ^ 2) = ‖a‖ₑ ^ 2 := by
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), ← Real.enorm_eq_ofReal_abs]

theorem ofReal_heatGradSq (k : ℕ) (t : ℝ) (u : Vec d → ℝ) (x : Vec d) :
    ENNReal.ofReal (heatGradSq k t u x) =
      ∑ w : Fin k → Fin d, ‖kconv (heatKernelDeriv t (List.ofFn w)) u x‖ₑ ^ 2 := by
  rw [heatGradSq, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  simp_rw [ofReal_sq_eq_enorm_sq]

theorem contDiff_heatKernelDeriv (t : ℝ) (l : List (Fin d)) :
    ContDiff ℝ ∞ (heatKernelDeriv t l) :=
  foldr_coordinateDerivative_contDiff (contDiff_euclideanHeatKernel t) l

theorem continuous_heatKernelDeriv (t : ℝ) (l : List (Fin d)) :
    Continuous (heatKernelDeriv t l) :=
  (contDiff_heatKernelDeriv t l).continuous

theorem heatKernelDeriv_ofFn_eq {m : ℕ} (t : ℝ) (w : Fin m → Fin d) :
    heatKernelDeriv t (List.ofFn w) =
      multiIndexDerivative (countIndex w) (euclideanHeatKernel (d := d) t) :=
  foldr_coordinateDerivative_eq_multiIndexDerivative (contDiff_euclideanHeatKernel t)
    (countIndex w) (fun i => by simp [countIndex])

theorem integrable_heatKernelDeriv {t : ℝ} (ht : 0 < t) (l : List (Fin d)) :
    Integrable (heatKernelDeriv t l) := by
  rw [← List.ofFn_get l, heatKernelDeriv_ofFn_eq]
  exact integrable_multiIndexDerivative_euclideanHeatKernel ht _

/-- `‖∂_{w₁} ⋯ ∂_{w_m} Φ(t, ·)‖_{L¹} = C_w t^{-m/2}`. -/
theorem lintegral_enorm_heatKernelDeriv {m : ℕ} {t : ℝ} (ht : 0 < t) (w : Fin m → Fin d) :
    ∫⁻ z, ‖heatKernelDeriv t (List.ofFn w) z‖ₑ =
      ENNReal.ofReal ((∏ i, heatDerivConst (countIndex w i).val) * t ^ (-(m : ℝ) / 2)) := by
  rw [heatKernelDeriv_ofFn_eq, ← ofReal_integral_norm_eq_lintegral_enorm
    (integrable_multiIndexDerivative_euclideanHeatKernel ht _)]
  simp_rw [Real.norm_eq_abs]
  rw [integral_abs_multiIndexDerivative_euclideanHeatKernel_eq ht, sum_countIndex]

theorem continuous_kconv_of_hasCompactSupport {K ψ : Vec d → ℝ} (hK : Continuous K)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ) : Continuous (kconv K ψ) :=
  hcψ.continuous_convolution_right _ hK.locallyIntegrable hψ

theorem lintegral_enorm_sq_eq_ofReal_integral {f : Vec d → ℝ} (hf : MemLp f 2 volume) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, f x ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
    (Eventually.of_forall fun x => sq_nonneg (f x))]
  simp_rw [ofReal_sq_eq_enorm_sq]

/-- The change of variables `t = 2 s` on `(0, ∞)`. -/
theorem lintegral_Ioi_comp_half (f : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi 0, f (t / 2) = 2 * ∫⁻ s in Ioi 0, f s := by
  set g : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator f with hg
  have h1 : ∫⁻ t in Ioi 0, f (t / 2) = ∫⁻ t, g ((1 / 2) * t) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    congr 1
    funext t
    simp only [hg, indicator, mem_Ioi]
    by_cases ht : 0 < t
    · have h2 : 0 < 1 / 2 * t := by positivity
      simp only [ht, h2, ↓reduceIte]
      rw [div_eq_inv_mul, one_div]
    · have h2 : ¬ 0 < 1 / 2 * t := fun h => ht (by linarith)
      simp only [ht, h2, ↓reduceIte]
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ (1 / 2 : ℝ) (by norm_num)).toMeasurableEquiv
  have he : ∀ t, e t = (1 / 2) * t := fun t => rfl
  have h2 : ∫⁻ t, g ((1 / 2) * t) = ∫⁻ s, g s ∂(Measure.map e volume) := by
    rw [lintegral_map_equiv]
    simp only [he]
  have hmap : Measure.map e volume = ENNReal.ofReal |(1 / 2 : ℝ)⁻¹| • volume := by
    rw [show (e : ℝ → ℝ) = fun t => (1 / 2) * t from funext he]
    exact Real.map_volume_mul_left (by norm_num)
  rw [h1, h2, hmap, lintegral_smul_measure, lintegral_indicator measurableSet_Ioi]
  norm_num

/-- The weights of the kernel step: `t^{n+1} (c (t/2)^{-1/2})² = 2^{n+1} c² (t/2)^n`. -/
theorem pow_succ_mul_sq_rpow_half {t : ℝ} (ht : 0 < t) (n : ℕ) (c : ℝ) :
    t ^ (n + 1) * (c * (t / 2) ^ (-((1 : ℕ) : ℝ) / 2)) ^ 2 = 2 ^ (n + 1) * c ^ 2 * (t / 2) ^ n := by
  have h2 : 0 < t / 2 := half_pos ht
  have hsq : ((t / 2) ^ (-((1 : ℕ) : ℝ) / 2)) ^ 2 = (t / 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2.le, show -((1 : ℕ) : ℝ) / 2 * ((2 : ℕ) : ℝ) = -1
      by push_cast; ring, Real.rpow_neg_one]
  have h3 : t * (t / 2)⁻¹ = 2 := by rw [inv_div]; exact mul_div_cancel₀ 2 ht.ne'
  have h4 : (t / 2) ^ n * 2 ^ n = t ^ n := by
    rw [← mul_pow, div_mul_cancel₀ t two_ne_zero]
  rw [mul_pow, hsq, pow_succ, ← h4]
  calc (t / 2) ^ n * 2 ^ n * t * (c ^ 2 * (t / 2)⁻¹)
      = (t / 2) ^ n * 2 ^ n * c ^ 2 * (t * (t / 2)⁻¹) := by ring
    _ = 2 ^ (n + 1) * c ^ 2 * (t / 2) ^ n := by rw [h3]; ring

/-- Splitting a word of length `m + 1` into its first letter and the rest. -/
theorem sum_fun_succ {m : ℕ} {M : Type*} [AddCommMonoid M] (f : (Fin (m + 1) → Fin d) → M) :
    ∑ w, f w = ∑ j, ∑ w : Fin m → Fin d, f (Fin.cons j w) := by
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Fin d).sum_comp, Fintype.sum_prod_type]
  rfl

section TestFunction

variable {ψ : Vec d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ)

include hψ hcψ

/-- The derivatives of the heat kernel may be moved onto a test function:
`∂^l Φ(t) ∗ ψ = Φ(t) ∗ ∂^l ψ`, and `(∂^l ∂_j Φ(t)) ∗ ψ = ∂_j Φ(t) ∗ ∂^l ψ`. -/
theorem kconv_foldr_heatKernelDeriv (t : ℝ) (l l' : List (Fin d)) :
    kconv (l.foldr coordinateDerivative (heatKernelDeriv t l')) ψ =
      kconv (heatKernelDeriv t l') (l.reverse.foldr coordinateDerivative ψ) := by
  have h := convolution_foldr_coordinateDerivative hψ hcψ l.reverse (contDiff_heatKernelDeriv t l')
  rw [List.reverse_reverse] at h
  exact h.symm

/-- **The semigroup property as in the book**, one derivative on the first factor and the
others on the second: `∂_j ∂^l Φ(t) ∗ ψ = ∂_j Φ(t/2) ∗ (∂^l Φ(t/2) ∗ ψ)`. -/
theorem kconv_heatKernelDeriv_cons {t : ℝ} (ht : 0 < t) (j : Fin d) (l : List (Fin d))
    (x : Vec d) :
    kconv (heatKernelDeriv t (j :: l)) ψ x =
      ∫ y, heatKernelDeriv (t / 2) [j] (x - y) * kconv (heatKernelDeriv (t / 2) l) ψ y := by
  set χ := l.reverse.foldr coordinateDerivative ψ with hχdef
  have hχs := foldr_coordinateDerivative_smooth hψ hcψ l.reverse
  have hperm : heatKernelDeriv t (j :: l) = l.foldr coordinateDerivative (heatKernelDeriv t [j]) := by
    rw [heatKernelDeriv, heatKernelDeriv, ← List.foldr_append]
    exact foldr_coordinateDerivative_perm (contDiff_euclideanHeatKernel t)
      (List.perm_append_singleton j l).symm
  have h1 : kconv (heatKernelDeriv t (j :: l)) ψ = kconv (heatKernelDeriv t [j]) χ := by
    rw [hperm, kconv_foldr_heatKernelDeriv hψ hcψ]
  have h3 : ∀ y, kconv (heatKernelDeriv (t / 2) l) ψ y =
      ∫ z, χ z * euclideanHeatKernel (t / 2) (y - z) := fun y => by
    have h := kconv_foldr_heatKernelDeriv hψ hcψ (t / 2) l []
    simp only [heatKernelDeriv, List.foldr_nil] at h
    simp only [heatKernelDeriv]
    rw [h, kconv_apply]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  rw [h1, kconv_apply]
  have h2 : ∀ z, heatKernelDeriv t [j] (x - z) =
      ∫ y, heatKernelDeriv (t / 2) [j] (x - y) * euclideanHeatKernel (t / 2) (y - z) := fun z => by
    have h := foldr_euclideanHeatKernel_semigroup (half_pos ht) (half_pos ht) [j] x z
    rwa [add_halves] at h
  simp_rw [h2]
  obtain ⟨CA, -, hCA⟩ := abs_foldr_euclideanHeatKernel_le (d := d) (half_pos ht) [j]
  have hχi : Integrable χ := hχs.1.continuous.integrable_of_hasCompactSupport hχs.2
  have hΦi := integrable_euclideanHeatKernel (d := d) (half_pos ht)
  have hG : Integrable (fun p : Vec d × Vec d => χ p.2 * euclideanHeatKernel (t / 2) (p.1 - p.2))
      (volume.prod volume) := by
    have h := hχi.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hΦi
    simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using h
  have hF : Integrable (fun p : Vec d × Vec d => heatKernelDeriv (t / 2) [j] (x - p.1) *
      (χ p.2 * euclideanHeatKernel (t / 2) (p.1 - p.2))) (volume.prod volume) :=
    hG.bdd_mul ((continuous_heatKernelDeriv _ [j]).comp
      (continuous_const.sub continuous_fst)).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hCA _)
  simp_rw [h3, ← integral_const_mul]
  rw [integral_integral_swap hF]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)

/-- The semigroup property with all derivatives but the first on the first factor and the first
on the test function (the form used in the proof of Proposition D.2, Steps 1-2):
`∂_j ∂^l Φ(t) ∗ ψ = ∂^l Φ(t/2) ∗ (Φ(t/2) ∗ ∂_j ψ)`. -/
theorem kconv_heatKernelDeriv_cons_heatSmooth {t : ℝ} (ht : 0 < t) (j : Fin d) (l : List (Fin d))
    (x : Vec d) :
    kconv (heatKernelDeriv t (j :: l)) ψ x =
      ∫ y, heatKernelDeriv (t / 2) l (x - y) * heatSmooth (t / 2) (coordinateDerivative j ψ) y := by
  have hχ : ContDiff ℝ ∞ (coordinateDerivative j ψ) := contDiff_coordinateDerivative hψ j
  have hcχ := hasCompactSupport_coordinateDerivative hcψ j
  have h1 : kconv (heatKernelDeriv t (j :: l)) ψ =
      kconv (heatKernelDeriv t l) (coordinateDerivative j ψ) := by
    have h := convolution_foldr_coordinateDerivative hψ hcψ [j] (contDiff_heatKernelDeriv t l)
    simp only [List.foldr_cons, List.foldr_nil, List.reverse_singleton] at h
    exact h.symm
  rw [h1, kconv_apply]
  have h2 : ∀ z, heatKernelDeriv t l (x - z) =
      ∫ y, heatKernelDeriv (t / 2) l (x - y) * euclideanHeatKernel (t / 2) (y - z) := fun z => by
    have h := foldr_euclideanHeatKernel_semigroup (half_pos ht) (half_pos ht) l x z
    rwa [add_halves] at h
  simp_rw [h2]
  obtain ⟨CA, -, hCA⟩ := abs_foldr_euclideanHeatKernel_le (d := d) (half_pos ht) l
  have hχi : Integrable (coordinateDerivative j ψ) :=
    hχ.continuous.integrable_of_hasCompactSupport hcχ
  have hΦi := integrable_euclideanHeatKernel (d := d) (half_pos ht)
  have hG : Integrable (fun p : Vec d × Vec d =>
      coordinateDerivative j ψ p.2 * euclideanHeatKernel (t / 2) (p.1 - p.2))
      (volume.prod volume) := by
    have h := hχi.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hΦi
    simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using h
  have hF : Integrable (fun p : Vec d × Vec d => heatKernelDeriv (t / 2) l (x - p.1) *
      (coordinateDerivative j ψ p.2 * euclideanHeatKernel (t / 2) (p.1 - p.2)))
      (volume.prod volume) :=
    hG.bdd_mul ((continuous_heatKernelDeriv _ l).comp
      (continuous_const.sub continuous_fst)).aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hCA _)
  have hrhs : ∀ y, heatSmooth (t / 2) (coordinateDerivative j ψ) y =
      ∫ z, coordinateDerivative j ψ z * euclideanHeatKernel (t / 2) (y - z) := fun y => by
    rw [heatSmooth_eq_kconv, kconv_apply]
    exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  simp_rw [hrhs, ← integral_const_mul]
  rw [integral_integral_swap hF]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun y => by ring)


/-- **Young's inequality for convolutions** in the book's display:
`‖∂_j ∂^l Φ(t) ∗ ψ‖²_{L²} ≤ ‖∂_j Φ(t/2)‖²_{L¹} ‖∂^l Φ(t/2) ∗ ψ‖²_{L²}`. -/
theorem lintegral_enorm_kconv_heatKernelDeriv_cons_le {t : ℝ} (ht : 0 < t) (j : Fin d)
    (l : List (Fin d)) :
    ∫⁻ x, ‖kconv (heatKernelDeriv t (j :: l)) ψ x‖ₑ ^ 2 ≤
      (∫⁻ z, ‖heatKernelDeriv (t / 2) [j] z‖ₑ) ^ 2 *
        ∫⁻ x, ‖kconv (heatKernelDeriv (t / 2) l) ψ x‖ₑ ^ 2 := by
  have hmeas : Measurable (kconv (heatKernelDeriv (t / 2) l) ψ) :=
    (continuous_kconv_of_hasCompactSupport (continuous_heatKernelDeriv _ l) hψ.continuous
      hcψ).measurable
  have hpt : ∀ x, ‖kconv (heatKernelDeriv t (j :: l)) ψ x‖ₑ ^ 2 ≤
      (∫⁻ y, ‖heatKernelDeriv (t / 2) [j] (x - y)‖ₑ *
        ‖kconv (heatKernelDeriv (t / 2) l) ψ y‖ₑ) ^ 2 := by
    intro x
    rw [kconv_heatKernelDeriv_cons hψ hcψ ht j l x]
    gcongr
    refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
    simp_rw [enorm_mul]
  exact (lintegral_mono hpt).trans (lintegral_sq_kernel_le
    (continuous_heatKernelDeriv _ [j]).measurable.enorm hmeas.enorm)

theorem lintegral_ofReal_heatGradSq_eq {k : ℕ} (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (heatGradSq k t ψ x) =
      ∑ w : Fin k → Fin d, ∫⁻ x, ‖kconv (heatKernelDeriv t (List.ofFn w)) ψ x‖ₑ ^ 2 := by
  simp_rw [ofReal_heatGradSq]
  exact lintegral_finsetSum _ fun w _ =>
    ((continuous_kconv_of_hasCompactSupport (continuous_heatKernelDeriv t _) hψ.continuous
      hcψ).measurable.enorm).pow_const 2

/-- **The reduction `k → k - 1`** (AKM.txt, proof of Lemma D.3): by the semigroup property, Young's
inequality and `‖∇Φ(t/2)‖_{L¹} = C t^{-1/2}`,
`∫_0^∞ t^{n+1} ‖∇^{n+2} Φ(t) ∗ ψ‖² dt ≤ C(d) 2^{n+2} ∫_0^∞ s^n ‖∇^{n+1} Φ(s) ∗ ψ‖² ds`
(the time integral after the change of variables `t = 2s`). -/
theorem lintegral_heatGradSq_succ_le (n : ℕ) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (n + 1)) *
        ∫⁻ x, ENNReal.ofReal (heatGradSq (n + 2) t ψ x) ≤
      ENNReal.ofReal (2 ^ (n + 2) *
          ∑ j : Fin d, (∏ i, heatDerivConst (countIndex (fun _ : Fin 1 => j) i).val) ^ 2) *
        ∫⁻ s in Ioi 0, ENNReal.ofReal (s ^ n) *
          ∫⁻ x, ENNReal.ofReal (heatGradSq (n + 1) s ψ x) := by
  set c : Fin d → ℝ := fun j => ∏ i, heatDerivConst (countIndex (fun _ : Fin 1 => j) i).val
    with hc
  have hc0 : ∀ j, 0 ≤ c j := fun j => Finset.prod_nonneg fun i _ => heatDerivConst_nonneg _
  set C1 : ℝ := ∑ j, c j ^ 2 with hC1
  have hC10 : 0 ≤ C1 := by positivity
  set G : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (s ^ n) *
    ∫⁻ x, ENNReal.ofReal (heatGradSq (n + 1) s ψ x) with hG
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ (n + 1)) *
      ∫⁻ x, ENNReal.ofReal (heatGradSq (n + 2) t ψ x) ≤
        ENNReal.ofReal (2 ^ (n + 1) * C1) * G (t / 2) := by
    intro t ht
    have ht : 0 < t := ht
    rw [lintegral_ofReal_heatGradSq_eq hψ hcψ, sum_fun_succ]
    simp only [List.ofFn_cons]
    set S := ∫⁻ x, ENNReal.ofReal (heatGradSq (n + 1) (t / 2) ψ x) with hS
    have hS' : S = ∑ w : Fin (n + 1) → Fin d,
        ∫⁻ x, ‖kconv (heatKernelDeriv (t / 2) (List.ofFn w)) ψ x‖ₑ ^ 2 :=
      lintegral_ofReal_heatGradSq_eq hψ hcψ _
    have hj : ∀ j : Fin d, ∑ w : Fin (n + 1) → Fin d,
        ∫⁻ x, ‖kconv (heatKernelDeriv t (j :: List.ofFn w)) ψ x‖ₑ ^ 2 ≤
          ENNReal.ofReal (c j * (t / 2) ^ (-((1 : ℕ) : ℝ) / 2)) ^ 2 * S := by
      intro j
      rw [hS', Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      have hY := lintegral_enorm_kconv_heatKernelDeriv_cons_le hψ hcψ ht j (List.ofFn w)
      have hL := lintegral_enorm_heatKernelDeriv (half_pos ht) (fun _ : Fin 1 => j)
      simp only [List.ofFn_const, List.replicate_one] at hL
      rwa [hL] at hY
    calc ENNReal.ofReal (t ^ (n + 1)) * ∑ j : Fin d, ∑ w : Fin (n + 1) → Fin d,
          ∫⁻ x, ‖kconv (heatKernelDeriv t (j :: List.ofFn w)) ψ x‖ₑ ^ 2
        ≤ ENNReal.ofReal (t ^ (n + 1)) *
            ∑ j : Fin d, ENNReal.ofReal (c j * (t / 2) ^ (-((1 : ℕ) : ℝ) / 2)) ^ 2 * S := by
          gcongr with j
          exact hj j
      _ = ∑ j : Fin d, ENNReal.ofReal (2 ^ (n + 1) * c j ^ 2) * G (t / 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hcw : 0 ≤ c j * (t / 2) ^ (-((1 : ℕ) : ℝ) / 2) :=
            mul_nonneg (hc0 j) (Real.rpow_nonneg (half_pos ht).le _)
          rw [hG]
          dsimp only
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_pow hcw,
            ← ENNReal.ofReal_mul (by positivity), pow_succ_mul_sq_rpow_half ht,
            ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (2 ^ (n + 1) * C1) * G (t / 2) := by
          rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity), hC1,
            Finset.mul_sum]
  calc ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (n + 1)) *
        ∫⁻ x, ENNReal.ofReal (heatGradSq (n + 2) t ψ x)
      ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (2 ^ (n + 1) * C1) * G (t / 2) :=
        setLIntegral_mono' measurableSet_Ioi hpt
    _ = ENNReal.ofReal (2 ^ (n + 1) * C1) * (2 * ∫⁻ s in Ioi 0, G s) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_Ioi_comp_half G]
    _ = ENNReal.ofReal (2 ^ (n + 2) * C1) * ∫⁻ s in Ioi 0, G s := by
        rw [← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

/-- **(D.6) for a test function**, in the form `∫_0^∞ ‖∇Φ(t) ∗ ψ‖²_{L²} dt ≤ ½ ‖ψ‖²_{L²}`: the
book's last line `∫_0^s ∫ |∇w|² = ∫_0^s ‖∇Φ(t) ∗ u‖²` identifies `∇Φ(t) ∗ ψ` with
`∇w(t) = Φ(t) ∗ ∇ψ`, and the energy identity is `lintegral_heatEnergy_le`. -/
theorem lintegral_heatGradSq_one_le :
    ∫⁻ t in Ioi 0, ∫⁻ x, ENNReal.ofReal (heatGradSq 1 t ψ x) ≤
      ENNReal.ofReal ((∫ x, ψ x ^ 2) / 2) := by
  have hs : IsSmoothCompact ψ := ⟨hψ, hcψ⟩
  have heq : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ x, ENNReal.ofReal (heatGradSq 1 t ψ x) =
      ENNReal.ofReal (heatEnergy t ψ) := by
    intro t ht
    have ht : 0 < t := ht
    rw [lintegral_ofReal_heatGradSq_eq hψ hcψ, sum_fun_succ, heatEnergy,
      ENNReal.ofReal_sum_of_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_unique]
    simp only [List.ofFn_cons, List.ofFn_zero]
    have h := kconv_foldr_heatKernelDeriv hψ hcψ t [j] []
    simp only [heatKernelDeriv, List.foldr_cons, List.foldr_nil, List.reverse_singleton] at h
    simp only [heatKernelDeriv, List.foldr_cons, List.foldr_nil]
    rw [h]
    exact lintegral_enorm_sq_eq_ofReal_integral (memLp_kconv (measurable_euclideanHeatKernel _)
      (lintegral_enorm_euclideanHeatKernel_ne_top ht) (hs.coordinateDerivative j))
  rw [setLIntegral_congr_fun measurableSet_Ioi heq]
  exact lintegral_heatEnergy_le hψ hcψ

end TestFunction

/-- **Lemma D.3 for `α = 0` and a test function**, `k = m + 1 ≥ 1`:
`∫_0^∞ t^m ‖∇^{m+1} Φ(t, ·) ∗ ψ‖²_{L²} dt ≤ C ‖ψ‖²_{L²}`, by induction on `k` as in the book: the
case `k = 1` is (D.6) (`lintegral_heatGradSq_one_le`), and `k → k - 1` is
`lintegral_heatGradSq_succ_le`. The constant depends on `(k, d)`. -/
theorem lintegral_heatGradSq_le_of_smooth (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : Vec d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ m) * ∫⁻ x, ENNReal.ofReal (heatGradSq (m + 1) t ψ x) ≤
        ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (ψ x ^ 2) := by
  induction m with
  | zero =>
    refine ⟨1 / 2, by norm_num, fun ψ hψ hcψ => ?_⟩
    have hs : IsSmoothCompact ψ := ⟨hψ, hcψ⟩
    simp only [pow_zero, ENNReal.ofReal_one, one_mul, zero_add]
    refine (lintegral_heatGradSq_one_le hψ hcψ).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hs.memLp.integrable_sq
      (Eventually.of_forall fun x => sq_nonneg (ψ x)), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  | succ n ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    set C1 : ℝ := ∑ j : Fin d, (∏ i, heatDerivConst (countIndex (fun _ : Fin 1 => j) i).val) ^ 2
    have hC10 : 0 ≤ C1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨2 ^ (n + 2) * C1 * C, by positivity, fun ψ hψ hcψ => ?_⟩
    calc ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ (n + 1)) *
          ∫⁻ x, ENNReal.ofReal (heatGradSq (n + 1 + 1) t ψ x)
        ≤ ENNReal.ofReal (2 ^ (n + 2) * C1) * ∫⁻ s in Ioi 0, ENNReal.ofReal (s ^ n) *
            ∫⁻ x, ENNReal.ofReal (heatGradSq (n + 1) s ψ x) :=
          lintegral_heatGradSq_succ_le hψ hcψ n
      _ ≤ ENNReal.ofReal (2 ^ (n + 2) * C1) * (ENNReal.ofReal C * ∫⁻ x, ENNReal.ofReal (ψ x ^ 2)) := by
          gcongr
          exact hC ψ hψ hcψ
      _ = ENNReal.ofReal (2 ^ (n + 2) * C1 * C) * ∫⁻ x, ENNReal.ofReal (ψ x ^ 2) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

end QSH
