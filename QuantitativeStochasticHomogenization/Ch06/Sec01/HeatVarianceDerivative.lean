import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatVarianceIntegrationByParts

/-!
# Differentiation of the Gaussian heat variance

Time derivatives of Gaussian-weighted squares of heat-smoothed test functions.
-/

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The time derivative of a heat kernel is dominated on a positive time window by a Gaussian. -/
theorem abs_kernelTimeDeriv_le_window {a b s : ℝ} (ha : 0 < a) (hs : s ∈ Icc a b)
    (x : Vec d) :
    |kernelTimeDeriv s x| ≤
      (d : ℝ) * windowHessianConst d a b * euclideanHeatKernel (2 * b) x := by
  have hs0 : 0 < s := ha.trans_le hs.1
  rw [← coordLaplacian_euclideanHeatKernel hs0, coordLaplacian]
  calc
    |∑ j : Fin d, coordinateDerivative j (coordinateDerivative j (euclideanHeatKernel s)) x| ≤
        ∑ j : Fin d, |coordinateDerivative j (coordinateDerivative j (euclideanHeatKernel s)) x| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, windowHessianConst d a b * euclideanHeatKernel (2 * b) x :=
          Finset.sum_le_sum fun j _ => abs_heatHessian_le_window ha hs j j x
    _ = _ := by simp [Finset.sum_const, mul_assoc]

/-- The pointwise derivative of the backward Gaussian weighted heat flow. -/
theorem hasDerivAt_heatKernel_mul_heatSmooth_sq {T t : ℝ} (ht : 0 < t) (htT : t < T)
    (z x : Vec d) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    HasDerivAt (fun τ => euclideanHeatKernel (T - τ) (x - z) * heatSmooth τ ψ x ^ 2)
      (-kernelTimeDeriv (T - t) (x - z) * heatSmooth t ψ x ^ 2 +
        euclideanHeatKernel (T - t) (x - z) *
          (2 * heatSmooth t ψ x * heatSmooth t (coordLaplacian ψ) x)) t := by
  have hK := (hasDerivAt_euclideanHeatKernel_time (sub_pos.mpr htT) (x - z)).comp t
    ((hasDerivAt_const t T).sub (hasDerivAt_id t))
  have hU := (hasDerivAt_heatSmooth ht hψ.1 hψ.2 x).pow 2
  convert hK.mul hU using 1
  · rfl
  · simp only [zero_sub, Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, pow_one,
      Pi.pow_apply, Function.comp_apply]
    ring

/-- Differentiation under the integral for a backward heat kernel and a smooth heat flow. -/
theorem hasDerivAt_integral_heatKernel_mul_heatSmooth_sq {T t : ℝ} (ht : 0 < t) (htT : t < T)
    (z : Vec d) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    HasDerivAt (fun τ => ∫ x, euclideanHeatKernel (T - τ) (x - z) * heatSmooth τ ψ x ^ 2)
      (∫ x, (-kernelTimeDeriv (T - t) (x - z) * heatSmooth t ψ x ^ 2 +
        euclideanHeatKernel (T - t) (x - z) *
          (2 * heatSmooth t ψ x * heatSmooth t (coordLaplacian ψ) x))) t := by
  let a := (T - t) / 2
  let b := 2 * (T - t)
  have ha : 0 < a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hb : 0 < b := ha.trans_le hab
  let c := ((2 * b / a) ^ ((d : ℝ) / 2))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hΔ := contDiff_coordLaplacian hψ.1
  have hcΔ := hasCompactSupport_coordLaplacian hψ.2
  obtain ⟨M, hM⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2
  obtain ⟨N, hN⟩ := hΔ.continuous.bounded_above_of_compact_support hcΔ
  have hM' : ∀ x, |ψ x| ≤ M := fun x => by simpa [Real.norm_eq_abs] using hM x
  have hN' : ∀ x, |coordLaplacian ψ x| ≤ N := fun x => by simpa [Real.norm_eq_abs] using hN x
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM' 0)
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN' 0)
  have hwin : {τ : ℝ | 0 < τ ∧ T - τ ∈ Ioo a b} ∈ 𝓝 t := by
    have hw : Ioo a b ∈ 𝓝 (T - t) := Ioo_mem_nhds (by dsimp [a]; linarith)
      (by dsimp [b]; linarith)
    exact inter_mem (lt_mem_nhds ht) ((continuous_const.sub continuous_id).continuousAt hw)
  have hK : ∀ s ∈ Icc a b, ∀ x : Vec d,
      |euclideanHeatKernel s x| ≤ c * euclideanHeatKernel (2 * b) x := by
    intro s hs x
    have hs0 : 0 < s := ha.trans_le hs.1
    rw [abs_of_nonneg (euclideanHeatKernel_nonneg hs0.le x)]
    calc
      euclideanHeatKernel s x ≤ (2 * b / s) ^ ((d : ℝ) / 2) *
          euclideanHeatKernel (2 * b) x :=
        euclideanHeatKernel_le_mul hs0 (by linarith [hs.2]) x
      _ ≤ c * euclideanHeatKernel (2 * b) x := by
        apply mul_le_mul_of_nonneg_right _ (euclideanHeatKernel_nonneg (by positivity) x)
        exact Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left (by positivity) ha hs.1) (by positivity)
  let C := (d : ℝ) * windowHessianConst d a b * M ^ 2 + c * (2 * M * N)
  have hC : 0 ≤ C := by
    dsimp [C]
    have := windowHessianConst_nonneg (d := d) ha hab
    positivity
  have hG : Integrable (fun x : Vec d => C * euclideanHeatKernel (2 * b) (x - z)) :=
    ((integrable_euclideanHeatKernel (d := d) (by positivity : 0 < 2 * b)).comp_sub_right z).const_mul C
  have hsm : ∀ s (f : Vec d → ℝ), Continuous f → HasCompactSupport f →
      Continuous (heatSmooth s f) := by
    intro s f hf hcf
    exact hcf.continuous_convolution_right _ (continuous_euclideanHeatKernel s).locallyIntegrable hf
  have hmeas : ∀ s, AEStronglyMeasurable
      (fun x => euclideanHeatKernel (T - s) (x - z) * heatSmooth s ψ x ^ 2) volume := by
    intro s
    exact (((continuous_euclideanHeatKernel (T - s)).comp (continuous_id.sub continuous_const)).mul
      ((hsm s ψ hψ.1.continuous hψ.2).pow 2)).aestronglyMeasurable
  have hTi : Continuous (fun x : Vec d => kernelTimeDeriv (T - t) (x - z)) := by
    unfold kernelTimeDeriv
    apply Continuous.mul
    · unfold heatFactor
      fun_prop
    · exact (continuous_euclideanHeatKernel _).comp (continuous_id.sub continuous_const)
  have hdm : AEStronglyMeasurable (fun x : Vec d =>
      -kernelTimeDeriv (T - t) (x - z) * heatSmooth t ψ x ^ 2 +
        euclideanHeatKernel (T - t) (x - z) *
          (2 * heatSmooth t ψ x * heatSmooth t (coordLaplacian ψ) x)) volume := by
    exact ((hTi.neg.mul ((hsm t ψ hψ.1.continuous hψ.2).pow 2)).add
      (((continuous_euclideanHeatKernel (T - t)).comp (continuous_id.sub continuous_const)).mul
        (((hsm t ψ hψ.1.continuous hψ.2).const_mul 2).mul
          (hsm t (coordLaplacian ψ) hΔ.continuous hcΔ)))).aestronglyMeasurable
  have hpos : T - t ∈ Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hInt : Integrable (fun x : Vec d =>
      euclideanHeatKernel (T - t) (x - z) * heatSmooth t ψ x ^ 2) := by
    refine (((integrable_euclideanHeatKernel (d := d) (by positivity : 0 < 2 * b)).comp_sub_right z).const_mul
      (c * M ^ 2)).mono' (hmeas t) ?_
    filter_upwards [] with x
    have hu := abs_heatSmooth_le_of_abs_le ht hM' x
    have hk := hK (T - t) hpos (x - z)
    have hu2 : |heatSmooth t ψ x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
    have hg := euclideanHeatKernel_nonneg (d := d) (t := 2 * b) (by positivity) (x - z)
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      |euclideanHeatKernel (T - t) (x - z)| * |heatSmooth t ψ x| ^ 2 ≤
          (c * euclideanHeatKernel (2 * b) (x - z)) * M ^ 2 := by gcongr
      _ = (c * M ^ 2) * euclideanHeatKernel (2 * b) (x - z) := by ring
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := t)
    (F := fun τ x => euclideanHeatKernel (T - τ) (x - z) * heatSmooth τ ψ x ^ 2)
    (F' := fun τ x => -kernelTimeDeriv (T - τ) (x - z) * heatSmooth τ ψ x ^ 2 +
      euclideanHeatKernel (T - τ) (x - z) *
        (2 * heatSmooth τ ψ x * heatSmooth τ (coordLaplacian ψ) x))
    (bound := fun x => C * euclideanHeatKernel (2 * b) (x - z)) hwin
    (Filter.Eventually.of_forall hmeas) hInt hdm
    (Filter.Eventually.of_forall fun x τ hτ => by
      have hw : T - τ ∈ Icc a b := ⟨hτ.2.1.le, hτ.2.2.le⟩
      have hu := abs_heatSmooth_le_of_abs_le hτ.1 hM' x
      have hv := abs_heatSmooth_le_of_abs_le hτ.1 hN' x
      have hk := hK (T - τ) hw (x - z)
      have hd := abs_kernelTimeDeriv_le_window ha hw (x - z)
      have hg := euclideanHeatKernel_nonneg (d := d) (t := 2 * b) (by positivity) (x - z)
      have hd0 : 0 ≤ (d : ℝ) * windowHessianConst d a b * euclideanHeatKernel (2 * b) (x - z) :=
        (abs_nonneg _).trans hd
      have hu2 : |heatSmooth τ ψ x| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
      rw [Real.norm_eq_abs]
      calc
        |-kernelTimeDeriv (T - τ) (x - z) * heatSmooth τ ψ x ^ 2 +
            euclideanHeatKernel (T - τ) (x - z) *
              (2 * heatSmooth τ ψ x * heatSmooth τ (coordLaplacian ψ) x)| ≤
          |kernelTimeDeriv (T - τ) (x - z)| * |heatSmooth τ ψ x| ^ 2 +
            |euclideanHeatKernel (T - τ) (x - z)| *
              (2 * |heatSmooth τ ψ x| * |heatSmooth τ (coordLaplacian ψ) x|) := by
          have hh := abs_add_le (-kernelTimeDeriv (T - τ) (x - z) * heatSmooth τ ψ x ^ 2)
              (euclideanHeatKernel (T - τ) (x - z) *
                (2 * heatSmooth τ ψ x * heatSmooth τ (coordLaplacian ψ) x))
          rw [abs_mul, abs_neg, abs_pow, abs_mul, abs_mul, abs_mul,
            abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at hh
          exact hh
        _ ≤ ((d : ℝ) * windowHessianConst d a b * euclideanHeatKernel (2 * b) (x - z)) * M ^ 2 +
            (c * euclideanHeatKernel (2 * b) (x - z)) * (2 * M * N) := by gcongr
        _ = C * euclideanHeatKernel (2 * b) (x - z) := by dsimp [C]; ring)
    hG (Filter.Eventually.of_forall fun x τ hτ =>
      hasDerivAt_heatKernel_mul_heatSmooth_sq hτ.1
        (sub_pos.mp (ha.trans hτ.2.1)) z x hψ)
  exact hmain.2

private theorem integrable_heatVariance_weighted_mul {t : ℝ} (ht : 0 < t)
    {f g K : Vec d → ℝ} (hf : IsSmoothCompact f) (hg : IsSmoothCompact g)
    (hK : Continuous K) {C : ℝ} (hC : ∀ x, |K x| ≤ C) :
    Integrable (fun x => K x * (heatSmooth t f x * heatSmooth t g x)) := by
  have h := integrable_kconv_mul (measurable_euclideanHeatKernel t)
    (lintegral_enorm_euclideanHeatKernel_ne_top ht) hf hg
  exact h.bdd_mul hK.aestronglyMeasurable (Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using hC x)

/-- The Gaussian-weighted heat variance decreases at twice the weighted gradient energy. -/
theorem hasDerivAt_integral_heatKernel_heatSmooth_variance {T t : ℝ} (ht : 0 < t) (htT : t < T)
    (z : Vec d) {ψ : Vec d → ℝ} (hψ : IsSmoothCompact ψ) :
    HasDerivAt (fun τ => ∫ x, euclideanHeatKernel (T - τ) (x - z) * heatSmooth τ ψ x ^ 2)
      (-2 * ∑ j : Fin d, ∫ x, heatKernel z (Real.sqrt (T - t)) x *
        heatSmooth t (coordinateDerivative j ψ) x ^ 2) t := by
  let r := Real.sqrt (T - t)
  have hT : 0 < T - t := sub_pos.mpr htT
  have hr : 0 < r := Real.sqrt_pos.mpr hT
  have hr2 : r ^ 2 = T - t := Real.sq_sqrt hT.le
  let K : Vec d → ℝ := heatKernel z r
  let U : Vec d → ℝ := heatSmooth t ψ
  let W : Fin d → Vec d → ℝ := fun j =>
    heatSmooth t (coordinateDerivative j (coordinateDerivative j ψ))
  have hK : ∀ x, K x = euclideanHeatKernel (T - t) (x - z) := by
    intro x
    change euclideanHeatKernel (r ^ 2) (x - z) = _
    rw [hr2]
  have hKd : ∀ j, coordinateDerivative j (coordinateDerivative j K) = fun x =>
      coordinateDerivative j (coordinateDerivative j (euclideanHeatKernel (T - t))) (x - z) := by
    intro j
    change coordinateDerivative j (coordinateDerivative j
      (fun x => euclideanHeatKernel (r ^ 2) (x - z))) = _
    rw [hr2]
    simpa only [List.foldr_cons, List.foldr_nil] using
      (foldr_comp_sub [j, j] (euclideanHeatKernel (d := d) (T - t)) z)
  have hD : ∀ j, IsSmoothCompact (coordinateDerivative j (coordinateDerivative j ψ)) :=
    fun j => (hψ.coordinateDerivative j).coordinateDerivative j
  have hlap : ∀ x, heatSmooth t (coordLaplacian ψ) x = ∑ j, W j x := fun x =>
    heatSmooth_finsetSum Finset.univ (fun j _ => ⟨(hD j).1.continuous, (hD j).2⟩) x
  have hkc : ContDiff ℝ ∞ K := by
    change ContDiff ℝ ∞ (fun x => euclideanHeatKernel (r ^ 2) (x - z))
    exact (contDiff_euclideanHeatKernel _).comp (contDiff_id.sub contDiff_const)
  obtain ⟨C, -, hC⟩ := abs_foldr_euclideanHeatKernel_le (d := d) hT []
  have hKb : ∀ x, |K x| ≤ C := fun x => by rw [hK]; exact hC (x - z)
  have hi₂ : ∀ j, Integrable (fun x => K x * (U x * W j x)) := fun j =>
    integrable_heatVariance_weighted_mul ht hψ (hD j) hkc.continuous hKb
  have hi₁ : ∀ j, Integrable (fun x =>
      coordinateDerivative j (coordinateDerivative j K) x * U x ^ 2) := by
    intro j
    obtain ⟨D, -, hD⟩ := abs_foldr_euclideanHeatKernel_le (d := d) hT [j, j]
    have hcont := (contDiff_coordinateDerivative (contDiff_coordinateDerivative hkc j) j).continuous
    have hbound : ∀ x, |coordinateDerivative j (coordinateDerivative j K) x| ≤ D := by
      intro x
      rw [hKd]
      exact hD (x - z)
    simpa only [sq] using integrable_heatVariance_weighted_mul ht hψ hψ hcont hbound
  have heq : (∫ x, -kernelTimeDeriv (T - t) (x - z) * heatSmooth t ψ x ^ 2 +
      euclideanHeatKernel (T - t) (x - z) *
        (2 * heatSmooth t ψ x * heatSmooth t (coordLaplacian ψ) x)) =
      -(∑ j : Fin d, ((∫ x, coordinateDerivative j (coordinateDerivative j K) x * U x ^ 2) -
        2 * (∫ x, K x * (U x * W j x)))) := by
    have hpoint : ∀ x, -kernelTimeDeriv (T - t) (x - z) * heatSmooth t ψ x ^ 2 +
        euclideanHeatKernel (T - t) (x - z) *
          (2 * heatSmooth t ψ x * heatSmooth t (coordLaplacian ψ) x) =
        ∑ j : Fin d, (-(coordinateDerivative j (coordinateDerivative j K) x * U x ^ 2) +
          2 * (K x * (U x * W j x))) := by
      intro x
      rw [← coordLaplacian_euclideanHeatKernel hT, coordLaplacian, ← hK, hlap]
      change -(∑ j : Fin d, coordinateDerivative j (coordinateDerivative j
        (euclideanHeatKernel (T - t))) (x - z)) * U x ^ 2 +
        K x * (2 * U x * ∑ j, W j x) = _
      simp only [hKd]
      rw [← Finset.sum_neg_distrib, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [hpoint]
    have hsumint : (∫ x, ∑ j : Fin d, (-(coordinateDerivative j (coordinateDerivative j K) x *
        U x ^ 2) + 2 * (K x * (U x * W j x)))) =
        ∑ j : Fin d, ∫ x, (-(coordinateDerivative j (coordinateDerivative j K) x *
          U x ^ 2) + 2 * (K x * (U x * W j x))) := by
      exact integral_finsetSum Finset.univ (fun j _ => (hi₁ j).neg.add ((hi₂ j).const_mul 2))
    rw [hsumint]
    have heach : ∀ j : Fin d,
        (∫ x, (-(coordinateDerivative j (coordinateDerivative j K) x * U x ^ 2) +
          2 * (K x * (U x * W j x)))) =
        -(∫ x, coordinateDerivative j (coordinateDerivative j K) x * U x ^ 2) +
          2 * (∫ x, K x * (U x * W j x)) := by
      intro j
      have hh := integral_add (hi₁ j).neg ((hi₂ j).const_mul 2)
      simpa only [Pi.neg_apply, integral_neg, integral_const_mul] using hh
    simp_rw [heach]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  refine (hasDerivAt_integral_heatKernel_mul_heatSmooth_sq ht htT z hψ).congr_deriv ?_
  rw [heq]
  have hcancel := sum_integral_heatKernel_heatSmooth_variance_cancel ht hr z hψ
  change (∑ j : Fin d, ((∫ x, coordinateDerivative j (coordinateDerivative j K) x * U x ^ 2) -
      2 * (∫ x, K x * (U x * W j x)))) = _ at hcancel
  rw [hcancel]
  ring

end QSH
