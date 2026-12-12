import QuantitativeStochasticHomogenization.Ch09.Sec02.DuhamelRiemann
import QuantitativeStochasticHomogenization.Ch09.Sec01.GreenDuhamel
import QuantitativeStochasticHomogenization.Ch09.Sec01.Lemma910Step2Expect

/-!
# The Duhamel identity b20: the terminal limit (piece D4 of card c80p)

Filled gap: the proof of the Duhamel identity for the two-scale class, named input b20
(`duhamelTwoScale_statement`), behind (9.74) (AKM.txt 23340–23353) and (9.84) (AKM.txt
23676–23693), which the book states without proof.

Step R4 of the plan (tasks/c80.report.md, 'c80p plan'): with continuous potentials `φ_k`,
`∫ W(r, z) P(T − r, x, z) dz → W(T, x)` as `r ↑ T` (`tendsto_class_green_terminal`).
A bump `χ` with `χ = 1` on `B̄₁(x)` splits `W`:
* near part `χ W(T − τ)`: bounded, continuous, and uniformly convergent on `B̄₂(x)` (uniform
  continuity of `W` on `[t₀, T] × B̄₂(x)`); the initial condition (E.2) tested with moving functions
  (`tendsto_integral_mul_of_hasInitialDirac_moving`);
* far part `(1 − χ) W(T − τ)`: by the Gaussian bound (E.7),
  `∫ |(1 − χ) W P(τ, x, ·)| ≤ C τ^{-d/2} e^{-α/(8τ)} → 0`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

namespace Duhamel

open CorrectorRepresentation

variable {d : ℕ} {Λ : ℝ}

/-- `τ^{-d/2} e^{-b/τ} → 0` as `τ ↓ 0`. -/
theorem tendsto_rpow_mul_exp_div_nhdsGT {b : ℝ} (hb : 0 < b) :
    Tendsto (fun τ : ℝ => τ ^ (-(d : ℝ) / 2) * Real.exp (-b / τ)) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d : ℝ) / 2) b hb).comp
    tendsto_inv_nhdsGT_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
  simp only [Function.comp]
  rw [Real.inv_rpow hτ.le, ← Real.rpow_neg hτ.le, div_eq_mul_inv (-b), neg_div]

/-- `W` is continuous on `[t₀, T] × ℝ^d` when the potentials are continuous. -/
theorem _root_.QSH.IsTwoScaleCoefficients.continuousOn_class {t₀ T : ℝ}
    {A A' : ℝ → Vec d → ℝ} {B B' : Fin d → ℝ → Vec d → ℝ}
    (hW : IsTwoScaleCoefficients t₀ T A A' B B') {φ : Fin d → Vec d → ℝ}
    (hφc : ∀ k, Continuous (φ k)) :
    ContinuousOn (fun p : ℝ × Vec d => twoScaleClass A B φ p.1 p.2) (Icc t₀ T ×ˢ univ) := by
  obtain ⟨hA, -, hBc⟩ := hW.continuousOn
  unfold twoScaleClass
  exact hA.add (continuousOn_finsetSum _ fun k _ =>
    (hBc k).1.mul ((hφc k).comp continuous_snd).continuousOn)

/-- **The terminal limit**: `∫ W(r, z) P(T − r, x, z) dz → W(T, x)` as `r ↑ T`. -/
theorem tendsto_class_green_terminal (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    (a : CoefficientField d Λ) {G : ℝ → Vec d → Vec d → ℝ} {DxG D : ℝ → Vec d → Vec d → Vec d}
    (hG : IsParabolicGreenFunction a G DxG D)
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (D t x))
    {φ : Fin d → Vec d → ℝ} {Dφ : Fin d → Vec d → Vec d} (hφ : ClassPotentials φ Dφ)
    (hφc : ∀ k, Continuous (φ k)) {t₀ T : ℝ} {A A' : ℝ → Vec d → ℝ}
    {B B' : Fin d → ℝ → Vec d → ℝ} (hW : IsTwoScaleCoefficients t₀ T A A' B B') (h0T : t₀ < T)
    (x : Vec d) :
    Tendsto (fun r => ∫ z, twoScaleClass A B φ r z * G (T - r) x z) (𝓝[<] T)
      (𝓝 (twoScaleClass A B φ T x)) := by
  obtain ⟨CG, α, hα, hbd⟩ := Lemma914.exists_bounds_gradYVersion hE1 hΛ
  obtain ⟨-, hGa, -⟩ := hbd a G DxG D hG hY
  set τ₀ := T - t₀ with hτ₀
  have hτ₀0 : 0 < τ₀ := by linarith
  set W : ℝ → Vec d → ℝ := twoScaleClass A B φ with hWdef
  have hWc := hW.continuousOn_class hφc
  have hmem : ∀ τ ∈ Ioc 0 τ₀, T - τ ∈ Icc t₀ T := fun τ hτ =>
    ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hWs : ∀ τ ∈ Ioc 0 τ₀, Continuous (W (T - τ)) := fun τ hτ =>
    continuousOn_univ.1 (hWc.comp (continuous_const.prodMk continuous_id).continuousOn
      fun z _ => ⟨hmem τ hτ, mem_univ z⟩)
  -- the bump
  let χ : ContDiffBump x := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ0 : ∀ z, z ∉ Metric.closedBall x 2 → χ z = 0 := fun z hz => by
    by_contra hne
    have hs : z ∈ Function.support χ := hne
    rw [χ.support_eq] at hs
    exact hz (Metric.ball_subset_closedBall hs)
  have hχ1 : ∀ z, χ z ≠ 1 → 1 ≤ euclideanSq (x - z) := fun z hz => by
    have h1 : z ∉ Metric.closedBall x 1 := fun h => hz (χ.one_of_mem_closedBall h)
    rw [Metric.mem_closedBall, not_le, dist_eq_norm] at h1
    have h2 := norm_le_euclideanNorm_l910 (z - x)
    rw [← sq_euclideanNorm, euclideanNorm_sub_comm]
    nlinarith [zero_le_euclideanNorm (z - x)]
  -- the compact set and the bound of `W` on it
  have hK : IsCompact (Icc t₀ T ×ˢ Metric.closedBall x 2) :=
    isCompact_Icc.prod (isCompact_closedBall x 2)
  have hWK : ContinuousOn (fun p : ℝ × Vec d => W p.1 p.2) (Icc t₀ T ×ˢ Metric.closedBall x 2) :=
    hWc.mono (prod_mono subset_rfl (subset_univ _))
  obtain ⟨K, hKb⟩ := hK.exists_bound_of_continuousOn hWK
  have hbdr : ∀ r ∈ Icc t₀ T, ∀ z, |χ z * W r z| ≤ K := fun r hr z => by
    by_cases hz : z ∈ Metric.closedBall x 2
    · rw [abs_mul, abs_of_nonneg χ.nonneg]
      have := hKb (r, z) ⟨hr, hz⟩
      rw [Real.norm_eq_abs] at this
      calc χ z * |W r z| ≤ 1 * |W r z| :=
            mul_le_mul_of_nonneg_right χ.le_one (abs_nonneg _)
        _ ≤ K := by rw [one_mul]; exact this
    · rw [hχ0 z hz, zero_mul, abs_zero]
      exact (norm_nonneg _).trans (hKb (T, x) ⟨⟨h0T.le, le_rfl⟩,
        Metric.mem_closedBall_self zero_le_two⟩)
  have hbd' : ∀ τ ∈ Ioc 0 τ₀, ∀ z, |χ z * W (T - τ) z| ≤ K := fun τ hτ z =>
    hbdr (T - τ) (hmem τ hτ) z
  have hWT : Continuous (W T) :=
    continuousOn_univ.1 (hWc.comp (continuous_const.prodMk continuous_id).continuousOn
      fun z _ => ⟨⟨h0T.le, le_rfl⟩, mem_univ z⟩)
  -- the near part
  have hnear : Tendsto (fun τ => ∫ z, G τ x z * (χ z * W (T - τ) z)) (𝓝[>] 0)
      (𝓝 (χ x * W T x)) := by
    refine tendsto_integral_mul_of_hasInitialDirac_moving (v := fun z => G z.2 x z.1)
      (h := fun τ z => χ z * W (T - τ) z) (h₀ := fun z => χ z * W T z)
      (hG.initial_snd x) (fun t ht y => hG.nonneg t ht x y)
      (fun t ht => continuous_green_slice_cr hG ht x)
      (fun t ht => by
        have h := hG.mass_snd t ht x
        simp_rw [abs_of_nonneg (hG.nonneg t ht x _)] at h
        exact h) (χ.continuous.mul hWT) (K := K) (fun z => ?_) ?_ ?_ ?_
    · exact hbdr T ⟨h0T.le, le_rfl⟩ z
    · filter_upwards [Ioc_mem_nhdsGT hτ₀0] with τ hτ using χ.continuous.mul (hWs τ hτ)
    · filter_upwards [Ioc_mem_nhdsGT hτ₀0] with τ hτ using hbd' τ hτ
    · intro δ hδ
      obtain ⟨ε, hε, hu⟩ := Metric.uniformContinuousOn_iff.1
        (hK.uniformContinuousOn_of_continuous hWK) δ hδ
      filter_upwards [Ioo_mem_nhdsGT (lt_min hτ₀0 hε)] with τ hτ z hz
      have hτ' : τ ∈ Ioc 0 τ₀ := ⟨hτ.1, (hτ.2.trans_le (min_le_left _ _)).le⟩
      have hd : dist (T - τ, z) (T, z) < ε := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _),
          show T - τ - T = -τ by ring, abs_neg, abs_of_pos hτ.1]
        exact hτ.2.trans_le (min_le_right _ _)
      have := hu (T - τ, z) ⟨hmem τ hτ', hz⟩ (T, z) ⟨⟨h0T.le, le_rfl⟩, hz⟩ hd
      rw [Real.dist_eq] at this
      show |χ z * W (T - τ) z - χ z * W T z| ≤ δ
      rw [← mul_sub, abs_mul, abs_of_nonneg χ.nonneg]
      calc χ z * |W (T - τ) z - W T z| ≤ 1 * |W (T - τ) z - W T z| :=
            mul_le_mul_of_nonneg_right χ.le_one (abs_nonneg _)
        _ ≤ δ := by rw [one_mul]; exact this.le
  -- the far part
  obtain ⟨M, hM0, N, hb⟩ := hW.exists_classBound φ Dφ
  have hw0 := classWeight_nonneg N φ Dφ
  have hwm := hφ.aestronglyMeasurable_weight N
  have hww : ∀ γ : ℝ, 0 < γ → Integrable (fun z => Real.exp (-γ * euclideanSq z) *
      classWeight N φ Dφ z ^ 2) := fun γ hγ => hφ.gauss_weight N hγ
  set c : ℝ := α / (8 * τ₀) with hc
  have hc0 : 0 < c := by positivity
  have hIw := integrable_gaussKernel_mul hwm hww hc0 x
  set Iw := ∫ z, Real.exp (-c * euclideanSq (x - z)) * classWeight N φ Dφ z with hIwdef
  have hfar_le : ∀ τ ∈ Ioc 0 τ₀, ∀ z, |(1 - χ z) * W (T - τ) z * G τ x z| ≤
      M * |CG| * (τ ^ (-(d : ℝ) / 2) * Real.exp (-(α / 8) / τ)) *
        (Real.exp (-c * euclideanSq (x - z)) * classWeight N φ Dφ z) := fun τ hτ z => by
    have hτ0 := hτ.1
    have hW' := (hb (T - τ) (hmem τ hτ) z).1
    have h1χ : 0 ≤ 1 - χ z := sub_nonneg.2 χ.le_one
    have h1χ' : 1 - χ z ≤ 1 := by linarith [χ.nonneg (x := z)]
    by_cases h1 : χ z = 1
    · rw [h1, sub_self, zero_mul, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg hM0 (abs_nonneg _))
        (mul_nonneg (Real.rpow_nonneg hτ0.le _) (Real.exp_pos _).le))
        (mul_nonneg (Real.exp_pos _).le (hw0 z))
    · have hS : 1 ≤ euclideanSq (x - z) := hχ1 z h1
      have hG := hGa τ hτ0 x z
      have hexp : -α * euclideanSq (x - z) / (4 * τ) ≤
          -(α / 8) / τ + -c * euclideanSq (x - z) := by
        have hS0 := zero_le_euclideanSq (x - z)
        have e1 : -α * euclideanSq (x - z) / (4 * τ) =
            -(α / 8) * (euclideanSq (x - z) / τ) - (α / 8) * (euclideanSq (x - z) / τ) := by
          field_simp; ring
        have h2 : (α / 8) * (1 / τ) ≤ (α / 8) * (euclideanSq (x - z) / τ) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hS hτ0.le) (by positivity)
        have h3 : c * euclideanSq (x - z) ≤ (α / 8) * (euclideanSq (x - z) / τ) := by
          rw [hc, show α / (8 * τ₀) * euclideanSq (x - z) = (α / 8) * (euclideanSq (x - z) / τ₀)
            by field_simp]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hS0 hτ0 hτ.2)
            (by positivity)
        rw [e1, show -(α / 8) / τ = -((α / 8) * (1 / τ)) by ring]
        linarith
      have hGle : |G τ x z| ≤ |CG| * τ ^ (-(d : ℝ) / 2) *
          (Real.exp (-(α / 8) / τ) * Real.exp (-c * euclideanSq (x - z))) := by
        refine hG.trans ?_
        rw [← Real.exp_add]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _)
          (Real.rpow_nonneg hτ0.le _)) (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le
          (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hτ0.le _))
      rw [abs_mul, abs_mul, abs_of_nonneg h1χ]
      calc (1 - χ z) * |W (T - τ) z| * |G τ x z|
          ≤ 1 * (M * classWeight N φ Dφ z) * (|CG| * τ ^ (-(d : ℝ) / 2) *
              (Real.exp (-(α / 8) / τ) * Real.exp (-c * euclideanSq (x - z)))) :=
            mul_le_mul (mul_le_mul h1χ' hW' (abs_nonneg _) zero_le_one) hGle (abs_nonneg _)
              (mul_nonneg zero_le_one (mul_nonneg hM0 (hw0 z)))
        _ = _ := by ring
  have hfar : Tendsto (fun τ => ∫ z, (1 - χ z) * W (T - τ) z * G τ x z) (𝓝[>] 0) (𝓝 0) := by
    have hlim := ((tendsto_rpow_mul_exp_div_nhdsGT (d := d) (b := α / 8) (by positivity)).const_mul
      (M * |CG|)).mul_const Iw
    simp only [mul_zero, zero_mul] at hlim
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioc_mem_nhdsGT hτ₀0] with τ hτ
    rw [Real.norm_eq_abs]
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ z, |(1 - χ z) * W (T - τ) z * G τ x z|
        ≤ ∫ z, M * |CG| * (τ ^ (-(d : ℝ) / 2) * Real.exp (-(α / 8) / τ)) *
            (Real.exp (-c * euclideanSq (x - z)) * classWeight N φ Dφ z) :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => abs_nonneg _)
            (hIw.const_mul _) (Eventually.of_forall (hfar_le τ hτ))
      _ = _ := by rw [integral_const_mul]
  -- assembling
  have hsum := hnear.add hfar
  rw [add_zero, χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), one_mul]
    at hsum
  have hτmap : Tendsto (fun r => T - r) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun r : ℝ => T - r) (𝓝 T) (𝓝 0) := by
        simpa using ((continuous_const.sub continuous_id).tendsto T (f := fun r : ℝ => T - r))
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r (hr : r < T)
      exact sub_pos.2 hr
  refine (hsum.comp hτmap).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show T - τ₀ < T by linarith)] with r hr
  have hτ : T - r ∈ Ioc 0 τ₀ := ⟨by linarith [hr.2], by linarith [hr.1]⟩
  simp only [Function.comp, sub_sub_cancel]
  have hWr : Integrable (fun z => G (T - r) x z * W r z) := by
    have h := integrable_green_mul_of_gauss hGa hα hτ.1 x (continuous_green_slice_cr hG hτ.1 x)
      (ψ := W r) ((hW.aestronglyMeasurable_slice hφ (by simpa using hmem _ hτ)).1)
      (fun γ hγ => gauss_of_abs_le (hW.aestronglyMeasurable_slice hφ
        (by simpa using hmem _ hτ)).1 (fun z => (hb r (by simpa using hmem _ hτ) z).1) hww hγ)
    exact h
  have hn : Integrable (fun z => G (T - r) x z * (χ z * W r z)) :=
    (integrable_green_mul_of_gauss hGa hα hτ.1 x (continuous_green_slice_cr hG hτ.1 x)
      (ψ := fun z => χ z * W r z)
      (χ.continuous.aestronglyMeasurable.mul
        (hW.aestronglyMeasurable_slice hφ (by simpa using hmem _ hτ)).1)
      (fun γ hγ => gauss_of_abs_le (f := fun z => χ z * W r z)
        (χ.continuous.aestronglyMeasurable.mul
        (hW.aestronglyMeasurable_slice hφ (by simpa using hmem _ hτ)).1)
        (fun z => by
          rw [abs_mul, abs_of_nonneg χ.nonneg]
          calc χ z * |W r z| ≤ 1 * |W r z| := mul_le_mul_of_nonneg_right χ.le_one (abs_nonneg _)
            _ ≤ M * classWeight N φ Dφ z := by
              rw [one_mul]; exact (hb r (by simpa using hmem _ hτ) z).1) hww hγ))
  rw [← integral_add hn (by
    refine (hWr.sub hn).congr (Eventually.of_forall fun z => ?_)
    show G (T - r) x z * W r z - G (T - r) x z * (χ z * W r z) = (1 - χ z) * W r z * G (T - r) x z
    ring)]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    show G (T - r) x z * (χ z * W r z) + (1 - χ z) * W r z * G (T - r) x z =
      W r z * G (T - r) x z
    ring)

end Duhamel

end QSH
