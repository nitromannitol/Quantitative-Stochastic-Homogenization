import QuantitativeStochasticHomogenization.Ch06.Sec03.Lemma614StepTwo
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma68

/-!
# Smoothing the datum for the planar Dirichlet boundary layer

Lemma 6.8 gives approximation and derivative bounds on bounded open sets.
Exhaustion gives the global seminorm bounds needed to smooth the datum at the
boundary-layer scale in (6.63). The microscopic expansion still uses the
mollifier at the microscopic scale.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

private theorem lintegral_eq_iSup_of_cover {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : ℕ → Set X} (hs : ∀ n, MeasurableSet (s n))
    (hmono : Monotone s) (hcover : ⋃ n, s n = univ) {f : X → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) = ⨆ n, ∫⁻ x in s n, f x ∂μ := by
  have he : (fun x => ⨆ n, (s n).indicator f x) = f := by
    funext x
    apply le_antisymm
    · exact iSup_le (fun n => Set.indicator_le_self (s n) f x)
    · have hx : x ∈ ⋃ n, s n := by rw [hcover]; exact mem_univ x
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact le_iSup_of_le n (by rw [indicator_of_mem hn])
  have hm : Monotone (fun n => (s n).indicator f) := fun i j hij x => by
    change (s i).indicator f x ≤ (s j).indicator f x
    by_cases hx : x ∈ s i
    · rw [indicator_of_mem hx, indicator_of_mem (hmono hij hx)]
    · rw [indicator_of_notMem hx]
      exact zero_le
  calc (∫⁻ x, f x ∂μ) = ∫⁻ x, ⨆ n, (s n).indicator f x ∂μ := by rw [he]
    _ = ⨆ n, ∫⁻ x, (s n).indicator f x ∂μ :=
      lintegral_iSup (fun n => hf.indicator (hs n)) hm
    _ = ⨆ n, ∫⁻ x in s n, f x ∂μ := by
      congr 1
      funext n
      exact lintegral_indicator (hs n) f


private theorem eLpNorm_le_of_cover {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : ℕ → Set X} (hs : ∀ n, MeasurableSet (s n))
    (hmono : Monotone s) (hcover : ⋃ n, s n = univ) {f : X → ℝ}
    (hf : Measurable f) {p : ℝ≥0∞} (hp : p ≠ 0) {K : ℝ≥0∞}
    (hK : ∀ n, eLpNorm f p (μ.restrict (s n)) ≤ K) : eLpNorm f p μ ≤ K := by
  by_cases hpt : p = ⊤
  · subst p
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    have h : ∀ n, ∀ᵐ x ∂μ.restrict (s n), ‖f x‖ₑ ≤ K := fun n => by
      have hn := hK n
      rw [eLpNorm_exponent_top hf.aestronglyMeasurable.restrict] at hn
      exact (enorm_ae_le_eLpNormEssSup f (μ.restrict (s n))).mono fun x hx => hx.trans hn
    have h' := (ae_restrict_iUnion_iff s (fun x => ‖f x‖ₑ ≤ K)).2 h
    simpa only [hcover, Measure.restrict_univ] using h'
  · have hp0 := ENNReal.toReal_pos hp hpt
    have ht := one_div_pos.2 hp0
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hpt hf.aestronglyMeasurable]
    -- Bound the integral by the inverse-power of the common norm bound.
    have hk : ∀ n, ∫⁻ x in s n, ‖f x‖ₑ ^ p.toReal ∂μ ≤ K ^ p.toReal := by
      intro n
      have hn := hK n
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hpt hf.aestronglyMeasurable.restrict] at hn
      have h := ENNReal.rpow_le_rpow hn hp0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h
    -- The desired RHS must first be expressed at the same positive root.
    have hle : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ ≤ K ^ p.toReal := by
      rw [lintegral_eq_iSup_of_cover hs hmono hcover (hf.enorm.pow_const _)]
      exact iSup_le hk
    have h := ENNReal.rpow_le_rpow hle ht.le
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h

variable {d : ℕ}

private theorem sobolevSeminorm_smooth_le_of_balls {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    {p : ℝ≥0∞} (hp : p ≠ 0) {g : Vec d → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {K : ℝ≥0∞}
    (hK : ∀ n : ℕ, sobolevSeminorm α p (Metric.ball 0 (n : ℝ)) g (gradient g) ≤ K) :
    sobolevSeminorm α p univ g (gradient g) ≤ K := by
  let s : ℕ → Set (Vec d) := fun n => Metric.ball 0 (n : ℝ)
  have hs : ∀ n, MeasurableSet (s n) := fun _ => Metric.isOpen_ball.measurableSet
  have hm : Monotone s := fun i j hij => Metric.ball_subset_ball (by exact_mod_cast hij)
  have hc : ⋃ n, s n = univ := Metric.iUnion_ball_nat 0
  rcases hα1.eq_or_lt with rfl | hα1'
  · simp only [sobolevSeminorm_of_one_le le_rfl] at hK ⊢
    rw [Measure.restrict_univ]
    have hg' : Continuous (gradient g) := continuous_pi fun i =>
      continuous_coordinateDerivative (hg.of_le (by simp)) i
    exact eLpNorm_le_of_cover hs hm hc (euclideanNorm_continuous.comp hg').measurable hp hK
  · simp only [sobolevSeminorm_of_pos_of_lt_one hα hα1'] at hK ⊢
    let S : ℕ → Set (Vec d × Vec d) := fun n => s n ×ˢ s n
    have hS : ∀ n, MeasurableSet (S n) := fun n => (hs n).prod (hs n)
    have hSm : Monotone S := fun i j hij => Set.prod_mono (hm hij) (hm hij)
    have hSc : ⋃ n, S n = univ := by
      change ⋃ n, s n ×ˢ s n = univ
      rw [Set.iUnion_prod_of_monotone hm hm, hc, univ_prod_univ]
    by_cases hpt : p = ⊤
    · subst p
      simp only [fractionalSeminormOn, Measure.restrict_univ] at hK ⊢
      let F : Vec d × Vec d → ℝ≥0∞ := fun q =>
        ENNReal.ofReal (|g q.1 - g q.2| / euclideanNorm (q.1 - q.2) ^ α)
      have hk : ∀ n, ∀ᵐ q ∂((volume : Measure (Vec d)).prod volume).restrict (S n), F q ≤ K := fun n => by
        have hn := hK n
        change essSup F ((volume.restrict (s n)).prod (volume.restrict (s n))) ≤ K at hn
        rw [Measure.prod_restrict] at hn
        exact (ENNReal.ae_le_essSup F).mono fun q hq => hq.trans hn
      have h := (ae_restrict_iUnion_iff S (fun q => F q ≤ K)).2 hk
      rw [hSc, Measure.restrict_univ] at h
      exact essSup_le_of_ae_le _ h
    · have hp0 := ENNReal.toReal_pos hp hpt
      let F : Vec d × Vec d → ℝ≥0∞ := fun q =>
        ENNReal.ofReal (|g q.1 - g q.2| ^ p.toReal /
          euclideanNorm (q.1 - q.2) ^ ((d : ℝ) + α * p.toReal))
      have hF : Measurable F := ENNReal.measurable_ofReal.comp
        ((((hg.continuous.measurable.comp measurable_fst).sub
          (hg.continuous.measurable.comp measurable_snd)).abs.pow_const _).div
          ((euclideanNorm_continuous.measurable.comp (measurable_fst.sub measurable_snd)).pow_const _))
      simp only [fractionalSeminormOn, ite_eq_right hpt, Measure.restrict_univ] at hK ⊢
      have hk : ∀ n, ENNReal.ofReal (1 - α) *
          (∫⁻ q in S n, F q ∂((volume : Measure (Vec d)).prod volume)) ≤ K ^ p.toReal := by
        intro n
        have h := ENNReal.rpow_le_rpow (hK n) hp0.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h
        change ENNReal.ofReal (1 - α) *
          (∫⁻ q in s n ×ˢ s n, F q ∂((volume : Measure (Vec d)).prod volume)) ≤ K ^ p.toReal
        rw [setLIntegral_prod F hF.aemeasurable]
        exact h
      have hle : ENNReal.ofReal (1 - α) *
          (∫⁻ q, F q ∂((volume : Measure (Vec d)).prod volume)) ≤ K ^ p.toReal := by
        rw [lintegral_eq_iSup_of_cover hS hSm hSc hF, ENNReal.mul_iSup]
        exact iSup_le hk
      rw [← lintegral_prod F hF.aemeasurable]
      have h := ENNReal.rpow_le_rpow hle (one_div_nonneg.2 hp0.le)
      rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at h

/-- The second estimate of Lemma 6.8 on all of space. -/
theorem exists_sobolevSeminorm_mollifierConv_univ_le {α β : ℝ} {p : ℝ≥0∞}
    (hd : 0 < d) (hp : 1 ≤ p) (hα : 0 < α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ (g : Vec d → ℝ) (Dg : Vec d → Vec d),
      MemLp g p volume → (α = 1 → HasWeakGradient univ g Dg) →
      sobolevSeminorm β p univ (mollifierConv ε g) (gradient (mollifierConv ε g)) ≤
        ENNReal.ofReal (C * ε ^ (α - β)) * sobolevSeminorm α p univ g Dg := by
  obtain ⟨C, hC, H⟩ := lemma_6_8 d p α β hd hp hα hαβ hβ
  refine ⟨C, hC, fun ε hε g Dg hg hD => ?_⟩
  apply sobolevSeminorm_smooth_le_of_balls (hα.trans_le hαβ) hβ
    (zero_lt_one.trans_le hp).ne' (contDiff_mollifierConv hε (hg.locallyIntegrable hp))
  intro n
  have h := (H p hp le_rfl (Metric.ball 0 (n : ℝ)) Metric.isOpen_ball Metric.isBounded_ball
    ε hε g Dg (hg.restrict _) (fun ha => (hD ha).mono (subset_univ _))).2
  exact h.trans (mul_le_mul' le_rfl (sobolevSeminorm_mono (subset_univ _) g Dg))

/-- Mollification at a scale `R ≤ 1` retains the original fractional Sobolev norm and has
one full additional weak derivative at a cost `R^(α−1)`. -/
theorem exists_sobolevOnePlusNorm_mollifierConv_bounds {α : ℝ} {p : ℝ≥0∞}
    (hd : 0 < d) (hp : 1 ≤ p) (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ (u : Vec d → ℝ) (Du : Vec d → Vec d) (D2u : Fin d → Vec d → Vec d),
      IsW1p univ p u Du → sobolevOnePlusNorm α p u Du D2u ≠ ⊤ →
      let v := mollifierConv R u
      let Dv := gradient v
      let D2v := fun k => gradient (fun x => Dv x k)
      IsW1p univ p v Dv ∧ (∀ k, IsW1p univ p (fun x => Dv x k) (D2v k)) ∧
        sobolevOnePlusNorm α p v Dv D2v ≤ ENNReal.ofReal C * sobolevOnePlusNorm α p u Du D2u ∧
        sobolevOnePlusNorm 1 p v Dv D2v ≤
          ENNReal.ofReal (C * R ^ (α - 1)) * sobolevOnePlusNorm α p u Du D2u := by
  obtain ⟨Cα, hCα, Hα⟩ := exists_sobolevSeminorm_mollifierConv_univ_le
    hd hp hα le_rfl hα1.le
  obtain ⟨C1, hC1, H1⟩ := exists_sobolevSeminorm_mollifierConv_univ_le
    hd hp hα hα1.le le_rfl
  let C := 1 + Cα + C1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro R hR hR1 u Du D2u hu hN
  dsimp only
  have huLp : MemLp u p volume := by simpa only [Measure.restrict_univ] using hu.1
  have hDuLp : ∀ k, MemLp (fun x => Du x k) p volume := fun k => by
    simpa only [Measure.restrict_univ] using hu.2.1.eval k
  have hcd := contDiff_mollifierConv hR (huLp.locallyIntegrable hp)
  have hDv : ∀ k : Fin d, (fun x => gradient (mollifierConv R u) x k) =
      mollifierConv R (fun x => Du x k) := fun k =>
    coordinateDerivative_mollifierConv_of_hasWeakGradient hR hu.2.2 k
  have hvm : MemLp (mollifierConv R u) p volume :=
    (eLpNorm_mollifierConv_le_of_one_le hR huLp.aestronglyMeasurable hp).trans_lt huLp.eLpNorm_lt_top
  have hDvm : ∀ k, MemLp (fun x => gradient (mollifierConv R u) x k) p volume := fun k => by
    rw [hDv k]
    exact (eLpNorm_mollifierConv_le_of_one_le hR (hDuLp k).aestronglyMeasurable hp).trans_lt
      (hDuLp k).eLpNorm_lt_top
  have hαk : ∀ k, sobolevSeminorm α p univ (fun x => gradient (mollifierConv R u) x k)
      (gradient (fun x => gradient (mollifierConv R u) x k)) ≤
        ENNReal.ofReal Cα * sobolevSeminorm α p univ (fun x => Du x k) (D2u k) := fun k => by
    rw [hDv k]
    simpa only [sub_self, Real.rpow_zero, mul_one] using
      Hα R hR _ _ (hDuLp k) (fun ha => absurd ha hα1.ne)
  have h1k : ∀ k, sobolevSeminorm 1 p univ (fun x => gradient (mollifierConv R u) x k)
      (gradient (fun x => gradient (mollifierConv R u) x k)) ≤
        ENNReal.ofReal (C1 * R ^ (α - 1)) * sobolevSeminorm α p univ (fun x => Du x k) (D2u k) := fun k => by
    rw [hDv k]
    exact H1 R hR _ _ (hDuLp k) (fun ha => absurd ha hα1.ne)
  have hsemi : ∀ k, sobolevSeminorm α p univ (fun x => Du x k) (D2u k) < ⊤ := fun k => by
    have h : sobolevSeminorm α p univ (fun x => Du x k) (D2u k) ≤
        ∑ j : Fin d, sobolevSeminorm α p univ (fun x => Du x j) (D2u j) :=
      Finset.single_le_sum (f := fun j => sobolevSeminorm α p univ
        (fun x => Du x j) (D2u j)) (fun _ _ => zero_le) (Finset.mem_univ k)
    have hsum : (∑ j : Fin d, sobolevSeminorm α p univ (fun x => Du x j) (D2u j)) ≤
        sobolevOnePlusNorm α p u Du D2u := by unfold sobolevOnePlusNorm; exact le_add_self
    exact (h.trans hsum).trans_lt (lt_top_iff_ne_top.2 hN)
  have hcdk : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (fun x => gradient (mollifierConv R u) x k) := fun k => by
    rw [hDv k]
    exact contDiff_mollifierConv hR ((hDuLp k).locallyIntegrable hp)
  have h2m : ∀ k, MemLp (gradient (fun x => gradient (mollifierConv R u) x k)) p volume := by
    intro k
    have hb := (h1k k).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hsemi k))
    rw [sobolevSeminorm_of_one_le le_rfl, Measure.restrict_univ] at hb
    refine memLp_pi_iff.mpr fun j => ?_
    exact (eLpNorm_mono_real
      (continuous_coordinateDerivative ((hcdk k).of_le (by simp)) j).aestronglyMeasurable
      (fun x => by
        rw [Real.norm_eq_abs]
        exact abs_apply_le_euclideanNorm (gradient (fun x => gradient (mollifierConv R u) x k) x) j)).trans_lt hb
  have huNorm := eLpNorm_mollifierConv_le_of_one_le hR huLp.aestronglyMeasurable hp
  have hDuNorm : ∀ k, eLpNorm (fun x => gradient (mollifierConv R u) x k) p volume ≤
      eLpNorm (fun x => Du x k) p volume := fun k => by
    rw [hDv k]
    exact eLpNorm_mollifierConv_le_of_one_le hR (hDuLp k).aestronglyMeasurable hp
  have hCge : 1 ≤ C := by dsimp [C]; linarith
  have hCαle : Cα ≤ C := by dsimp [C]; linarith
  have hC1le : C1 ≤ C := by dsimp [C]; linarith
  have hRpow : 1 ≤ R ^ (α - 1) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hR hR1 (by linarith)
  have hcR : 1 ≤ C * R ^ (α - 1) := le_trans hCge (le_mul_of_one_le_right hC.le hRpow)
  refine ⟨⟨by simpa only [Measure.restrict_univ] using hvm,
    by rw [Measure.restrict_univ]; exact memLp_pi_iff.2 hDvm,
    hasWeakGradient_gradient_of_contDiff hcd univ⟩,
    fun k => ⟨by simpa only [Measure.restrict_univ] using hDvm k,
      by simpa only [Measure.restrict_univ] using h2m k,
      hasWeakGradient_gradient_of_contDiff (hcdk k) univ⟩, ?_, ?_⟩
  · unfold sobolevOnePlusNorm
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (add_le_add (huNorm.trans (le_mul_of_one_le_left' ?_))
      (Finset.sum_le_sum fun k _ => (hDuNorm k).trans (le_mul_of_one_le_left' ?_)))
      (Finset.sum_le_sum fun k _ => (hαk k).trans (mul_le_mul' ?_ le_rfl))
    · exact ENNReal.one_le_ofReal.mpr hCge
    · exact ENNReal.one_le_ofReal.mpr hCge
    · exact ENNReal.ofReal_le_ofReal hCαle
  · unfold sobolevOnePlusNorm
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (add_le_add (huNorm.trans (le_mul_of_one_le_left' ?_))
      (Finset.sum_le_sum fun k _ => (hDuNorm k).trans (le_mul_of_one_le_left' ?_)))
      (Finset.sum_le_sum fun k _ => (h1k k).trans (mul_le_mul' ?_ le_rfl))
    · exact ENNReal.one_le_ofReal.mpr hcR
    · exact ENNReal.one_le_ofReal.mpr hcR
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC1le (by positivity))

end QSH
