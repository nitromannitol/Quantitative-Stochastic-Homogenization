import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Step6
import QuantitativeStochasticHomogenization.Ch06.Sec04.FluxCorrectorCommutatorTerm

/-!
# Proposition 6.2, (6.16): the local flux term of Step 6

The commutator pairing for the flux corrector has weight `(Jā)∇Ψ`
(`p427_flux_term_eq_integral_xi`). This weight is zero wherever every coordinate
derivative of `Ψ` is zero. The annulus in Step 6 of the correction to
Proposition 4.27 therefore localizes the flux term as well.
-/

open MeasureTheory Set Filter
open scoped ContDiff Matrix

noncomputable section

namespace QSH

/-- The joint measurability clause of `p427_step6_sk_term` in the flux-corrector estimates. -/
def P616JointClause {Λ : ℝ} (δ : ℝ)
    (Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ) : Prop :=
  ∀ (abar : Mat 2) (T : ℝ), 0 ≤ T → ∀ (U V : Set (Vec 2)), MeasurableSet U →
    (∀ x ∈ U, ball x (T ^ ((1 + δ) / 2)) ⊆ V) → ∀ i j : Fin 2,
    @Measurable (CoefficientField 2 Λ × Vec 2) ℝ
      (@Prod.instMeasurableSpace _ _ (localSigma V) _) _
      (fun w => U.indicator (fun x => p427LocalS Jδ abar w.1 x T i j) w.2)

/-- Departure from the printed proof (erratum E-4.27-S6): item 9 in the S_e form. The local term
`S_k^S = ∫ (Jā∇Ψ) · S(T, ·)e = Σ_i Σ_j e_j ∫ (Jā∇Ψ)_i S(T, ·)_{ij}`, the image of `p427Sk`
(`−∫ ∇Ψ · S(T, ·)e`) under item 4 in the `S_e` form (`p427_flux_term_eq_integral_xi`:
`Y^S = ∫ Ξ_e · (Jā)∇Ψ`, sign `+`). -/
def p616FluxSk {Λ : ℝ} (Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ)
    (abar : Mat 2) (Ψ : Vec 2 → ℝ) (T : ℝ) (e : Vec 2) (a : CoefficientField 2 Λ) : ℝ :=
  ∑ i, ∑ j, e j * ∫ x, ((planarJ * abar) *ᵥ gradient Ψ x) i * p427LocalS Jδ abar a x T i j

/-- Departure from the printed proof (erratum E-4.27-S6): item 10 in the S_e form. `S_k^S` at the scale
`ρ = r2^k`, time `T_k = (r2^{k−m})^{2/(1+δ)}` (form of `p427StepS`). -/
def p616FluxStepS {Λ : ℝ} (Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ)
    (abar Q : Mat 2) (η : ℝ → ℝ) (b δ : ℝ) (m : ℕ) (e : Vec 2) (r : ℝ) (k : ℕ) :
    CoefficientField 2 Λ → ℝ :=
  p616FluxSk Jδ abar (p427Psi Q (fun v => η (v / (r * 2 ^ k) ^ 2)) ((r * 2 ^ k) ^ 2 * b))
    (p427StepTime δ m (r * 2 ^ k)) e

/-- Departure from the printed proof (erratum E-4.27-S6): item 9 in the S_e form. `S_k^S` is
`F(Ã_k)`-measurable (mirror of `p427_measurable_sk`; `(Jā∇Ψ_k)_i = Σ_l (Jā)_{il} ∂_lΨ_k`
vanishes off `∪_l {∂_lΨ_k ≠ 0}`, the same annulus). -/
theorem p616_measurable_fluxSk :
  ∀ Λ δ : ℝ, 0 < δ → ∀ Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ,
    P616JointClause δ Jδ → ∀ (abar : Mat 2) (e : Vec 2) (η : ℝ → ℝ) (a b : ℝ),
    ContDiff ℝ ∞ η → (∀ v, v < a → η v = 0) → (∀ v, b ≤ v → η v = 0) → ∀ m : ℕ,
    (1 / 8 + (2 ^ m)⁻¹) ^ 2 ≤ a → b ≤ (2 - (2 ^ m)⁻¹) ^ 2 → ∀ Q : Mat 2,
    (∀ v, euclideanNorm (Q⁻¹ *ᵥ v) ≤ euclideanNorm v) → ∀ r : ℝ, 0 < r → ∀ k : ℕ,
      @Measurable (CoefficientField 2 Λ) ℝ (localSigma (p427AdaptedAnnulus Q r k)) _
        (p616FluxStepS Jδ abar Q η b δ m e r k) := by
  intro Λ δ hδ Jδ hJ abar e η a b hη h0 h1 m ham hbm Q hQc r hr k
  set ρ : ℝ := r * 2 ^ k with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have ha : 0 < a := lt_of_lt_of_le (by positivity) ham
  set ηρ : ℝ → ℝ := fun v => η (v / ρ ^ 2) with hηρ
  have hηρs : ContDiff ℝ ∞ ηρ := hη.comp (contDiff_id.div_const _)
  have h0ρ : ∀ v, v < ρ ^ 2 * a → ηρ v = 0 := fun v hv =>
    h0 _ (by rw [div_lt_iff₀ hρ2]; linarith)
  set Ψ := p427Psi Q ηρ (ρ ^ 2 * b) with hΨ
  set T : ℝ := p427StepTime δ m ρ with hT
  have hT0 : 0 ≤ T := Real.rpow_nonneg (by positivity) _
  have hk := contDiff_p427RadialDensity (by positivity : 0 < ρ ^ 2 * a) hηρs h0ρ
  have hχm : ∀ i : Fin 2, Measurable (coordinateDerivative i Ψ) := fun i =>
    (((contDiff_p427Psi Q hk (ρ ^ 2 * b)).fderiv_right (m := ∞) le_rfl).clm_apply
      contDiff_const).continuous.measurable
  -- where `∂_iΨ ≠ 0`, `ρ²a ≤ |Q⁻¹x|² < ρ²b`
  have hsupp : ∀ (i : Fin 2) (x : Vec 2), coordinateDerivative i Ψ x ≠ 0 →
      ρ ^ 2 * a ≤ p427Quad Q x ∧ p427Quad Q x < ρ ^ 2 * b := fun i x hx => by
    rw [hΨ, coordinateDerivative_p427Psi_eq Q (by positivity : 0 < ρ ^ 2 * a) hηρs h0ρ] at hx
    have hc : η (p427Quad Q x / ρ ^ 2) ≠ 0 := left_ne_zero_of_mul hx
    constructor
    · by_contra hlt
      exact hc (h0 _ (by rw [div_lt_iff₀ hρ2]; linarith [not_le.mp hlt]))
    · by_contra hle
      exact hc (h1 _ (by rw [le_div_iff₀ hρ2]; linarith [not_lt.mp hle]))
  have hUV : ∀ i : Fin 2, ∀ x ∈ {x | coordinateDerivative i Ψ x ≠ 0},
      ball x (T ^ ((1 + δ) / 2)) ⊆ p427AdaptedAnnulus Q r k := fun i x hx y hy => by
    rw [hT, p427StepTime_rpow hδ m hρ0.le] at hy
    obtain ⟨hx1, hx2⟩ := hsupp i x hx
    exact mem_adaptedAnnulus_l369 (k := k) (m := m) hQc ham hbm hr hx1 hx2 hy
  let W : Fin 2 → Vec 2 → ℝ := fun i x => ((planarJ * abar) *ᵥ gradient Ψ x) i
  have hWm (i : Fin 2) : Measurable (W i) := by
    change Measurable (fun x => ∑ l, (planarJ * abar) i l * coordinateDerivative l Ψ x)
    exact Finset.measurable_sum _ fun l _ => (hχm l).const_mul _
  have hWloc (i : Fin 2) (x : Vec 2) (hx : x ∈ {x | W i x ≠ 0}) :
      ball x (T ^ ((1 + δ) / 2)) ⊆ p427AdaptedAnnulus Q r k := by
    have hw : ∃ l, coordinateDerivative l Ψ x ≠ 0 := by
      by_contra! hz
      apply hx
      change (∑ l, (planarJ * abar) i l * coordinateDerivative l Ψ x) = 0
      simp [hz]
    obtain ⟨l, hl⟩ := hw
    exact hUV l x hl
  let _ : MeasurableSpace (CoefficientField 2 Λ) := localSigma (p427AdaptedAnnulus Q r k)
  have hij (i j : Fin 2) : Measurable fun a' =>
      ∫ x, W i x * p427LocalS Jδ abar a' x T i j :=
    p427_measurable_integral_mul_of_joint
      (hJ abar T hT0 {x | W i x ≠ 0} _
        ((hWm i) (measurableSet_singleton (0 : ℝ)).compl) (hWloc i) i j)
      (hWm i) (fun x hx => by simpa using hx)
  change Measurable (fun a' : CoefficientField 2 Λ =>
    ∑ i, ∑ j, e j * ∫ x, W i x * p427LocalS Jδ abar a' x T i j)
  exact Finset.measurable_sum Finset.univ fun i _ => Finset.measurable_sum Finset.univ fun j _ =>
    (hij i j).const_mul (e j)


/-- Departure from the printed proof (erratum E-4.27-S6): item 9 in the S_e form, (4.163^ā) at a time `T ≥ 1`
(mirror of `p427_step6_sk_time`): `|S_k^S − Y^S| = O_s(C T^{1/2} ρ⁻¹ + C T^{-(1+3δ/2)/2} ρ)`,
`Y^S = ∫ Ξ_e · (Jā)∇Ψ_ρ`. Step 5 at `(i, l)` (`p427_step5_psi`), the heat symmetry
(`p427_ae_integral_xi_heatSmooth_eq`, `g = ∂_lΨ_ρ`) and Lemma A.4 at `∂_lΨ_ρ` against `(i, j)`
(`p427_step6_integral_sub_index`), summed with `(Jā)_{il}`, `|(Jā)_{il}| ≤ Λ`. -/
theorem p616_step6_fluxSk_time :
  ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 1 ≤ s → s < 2 → ∀ (η : ℝ → ℝ) (a b : ℝ), 0 < a →
    ContDiff ℝ ∞ η → (∀ v, v < a → η v = 0) → (∀ v, b ≤ v → η v = 0) → ∀ K : ℝ,
    ∃ δ C : ℝ, 0 < δ ∧ 1 + 2 * δ ≤ 2 / s ∧ 0 < C ∧
      ∃ Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ, P616JointClause δ Jδ ∧
      ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (H : HomogenizationData P)
        (e : Vec 2), euclideanNorm e ≤ 1 → ∀ (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
        (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
        ∀ ρ : ℝ, 0 < ρ → ∀ T : ℝ, 1 ≤ T →
        AEOsBound P (fun w => |p616FluxSk Jδ H.homogenized
            (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) T e w -
          ∫ x, dot (p427Xi H.doubleHalf w e x) ((planarJ * H.homogenized) *ᵥ
            gradient (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x)|) s
          (C * (T ^ (1 / 2 : ℝ) * ρ⁻¹) + C * (T ^ (-(1 + 3 * δ / 2) / 2) * ρ)) := by
  intro Λ hΛ s hs1 hs2 η a b ha hη h0 h1 K
  obtain ⟨δ, Cp, L, κ, hδ, hδs, hCp, hL, hκ, Jδ, hjoint, hA⟩ :=
    p427_step6_integral_sub_index hΛ hs1 hs2 ha hη h0 h1 K
  obtain ⟨C5, hC5, h5⟩ := p427_step5_psi hΛ (by linarith : 0 < s) hs2 ha hη h0 h1 K
  obtain ⟨L', κ', -, -, hw⟩ := p427_coordinateDerivative_psi_bounds ha hη h0 h1 K
  let C : ℝ := 4 * Λ * C5 + 32 * Λ * Cp * κ ^ 2 * L
  refine ⟨δ, C, hδ, hδs, by dsimp [C]; positivity, Jδ, hjoint, ?_⟩
  intro P hP H e he Q hQ hQ1 hQK hQiK ρ hρ T hT
  have := hP.1
  have hT0 : 0 < T := by linarith
  have hΛ0 : 0 < Λ := by linarith
  have hρ2 : 0 < ρ ^ 2 := by positivity
  let Ψ := p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)
  have hΨ : IsSpatialTest Set.univ Ψ :=
    isSpatialTest_p427Psi hQ (by positivity : 0 < ρ ^ 2 * a)
      (hη.comp (contDiff_id.div_const _))
      (fun v hv => h0 _ (by rw [div_lt_iff₀ hρ2]; linarith))
      (fun v hv => h1 _ (by rw [le_div_iff₀ hρ2]; linarith))
  let D : Fin 2 → Vec 2 → ℝ := fun l => coordinateDerivative l Ψ
  let W := planarJ * H.homogenized
  let X : Fin 2 → Fin 2 → Fin 2 → CoefficientField 2 Λ → ℝ := fun i l j w =>
    ∫ x, D l x * p427XiAvg H.doubleHalf w x (Real.sqrt T) i j
  let S : Fin 2 → Fin 2 → Fin 2 → CoefficientField 2 Λ → ℝ := fun i l j w =>
    ∫ x, D l x * p427LocalS Jδ H.homogenized w x T i j
  let Y : Fin 2 → Fin 2 → CoefficientField 2 Λ → ℝ := fun i l w =>
    ∫ x, p427Xi H.doubleHalf w e x i * D l x
  let Yh : Fin 2 → Fin 2 → CoefficientField 2 Λ → ℝ := fun i l w =>
    ∫ x, p427Xi H.doubleHalf w e x i * heatSmooth T (D l) x
  have hDm (l : Fin 2) : Measurable (D l) := measurable_fderiv_apply_const ℝ _ _
  have hW (i l : Fin 2) : |W i l| ≤ Λ := by
    have h := p427_abs_homogenized_le H.symmetric (H.homogenizedMatrixBounds hΛ0.le) hΛ0.le
    have h0 : W 0 l = H.homogenized 1 l := by
      change (planarJ * H.homogenized) 0 l = _
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      norm_num [planarJ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : W 1 l = -H.homogenized 0 l := by
      change (planarJ * H.homogenized) 1 l = _
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      norm_num [planarJ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
    by_cases hi : i = 0
    · rw [hi, h0]
      exact h 1 l
    · have hi1 : i = 1 := by
        apply Fin.ext
        change i.val = 1
        have hi0 : i.val ≠ 0 := fun he => hi (Fin.ext he)
        have hlt := i.isLt
        omega
      rw [hi1, h1, abs_neg]
      exact h 0 l
  have hId : ∀ᵐ w ∂P, ∀ i l, Yh i l w = ∑ j, e j * X i l j w := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun l => ?_
    obtain ⟨hpt, hsupp, -, -⟩ := hw Q hQ hQ1 hQK hQiK ρ hρ l
    refine p427_ae_integral_xi_heatSmooth_eq hΛ hP H he hT (hDm l) hpt (ρ := κ' * ρ)
      (fun z hz => ?_) i
    have h' : euclideanNorm (z - 0) < κ' * ρ := hsupp z hz
    rw [sub_zero] at h'
    exact (norm_le_euclideanNorm z).trans h'.le
  have htri (w : CoefficientField 2 Λ) (hh : ∀ i l, Yh i l w = ∑ j, e j * X i l j w)
      (i l : Fin 2) :
      |(∑ j, e j * S i l j w) - Y i l w| ≤
        |Y i l w - Yh i l w| + ∑ j, |X i l j w - S i l j w| := by
    calc |(∑ j, e j * S i l j w) - Y i l w|
        ≤ |(∑ j, e j * S i l j w) - Yh i l w| + |Yh i l w - Y i l w| :=
          abs_sub_le _ _ _
      _ = |∑ j, e j * (S i l j w - X i l j w)| + |Y i l w - Yh i l w| := by
          rw [abs_sub_comm (Yh i l w) (Y i l w), hh, ← Finset.sum_sub_distrib]
          simp only [mul_sub]
      _ ≤ _ := by
          rw [add_comm |Y i l w - Yh i l w|]
          refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => ?_)) le_rfl
          rw [abs_mul, abs_sub_comm (X i l j w) (S i l j w)]
          exact mul_le_of_le_one_left (abs_nonneg _) ((abs_apply_le_euclideanNorm e j).trans he)
  let F : CoefficientField 2 Λ → ℝ := fun w =>
    |(∑ i, ∑ l, W i l * ∑ j, e j * S i l j w) - ∑ i, ∑ l, W i l * Y i l w|
  let Z : CoefficientField 2 Λ → ℝ := fun w =>
    Λ * ∑ i, ∑ l, (|Y i l w - Yh i l w| + ∑ j, |X i l j w - S i l j w|)
  have hFZ : ∀ᵐ w ∂P, F w ≤ Z w := by
    filter_upwards [hId] with w hhw
    dsimp [F, Z]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (hW i l) (htri w hhw i l) (abs_nonneg _) hΛ0.le
  have hSm (i l j : Fin 2) : Measurable (S i l j) := by
    have hm := p427_measurable_localS_uncurry (hjoint H.homogenized T hT0.le Set.univ Set.univ
      MeasurableSet.univ (fun _ _ => Set.subset_univ _) i j)
    exact (((hDm l).comp measurable_snd).mul (hm.comp measurable_swap)).stronglyMeasurable
      |>.integral_prod_right' |>.measurable
  have hYm (i l : Fin 2) : Measurable (Y i l) := by
    have hver (w : CoefficientField 2 Λ) : ∀ᵐ x ∂(volume : Measure (Vec 2)),
        p427Xi H.doubleHalf w e x i * D l x =
          2 * p427XiVersion H w ((1 / 2 : ℝ) • e) x i * D l x := by
      filter_upwards [ae_p427XiVersion_eq H w ((1 / 2 : ℝ) • e)] with x hx
      rw [p427Xi_doubleHalf, hx]
      simp only [Pi.smul_apply, smul_eq_mul]
    have heq : Y i l = fun w => ∫ x, 2 * p427XiVersion H w ((1 / 2 : ℝ) • e) x i * D l x :=
      funext fun w => integral_congr_ae (hver w)
    rw [heq]
    exact ((measurable_const.mul (measurable_p427XiVersion H ((1 / 2 : ℝ) • e) i)).mul
      ((hDm l).comp measurable_snd)).stronglyMeasurable |>.integral_prod_right' |>.measurable
  have hFm : Measurable F :=
    ((Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun l _ =>
      (Finset.measurable_sum _ fun j _ => (hSm i l j).const_mul (e j)).const_mul (W i l)).sub
      (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun l _ =>
        (hYm i l).const_mul (W i l))).abs
  have hZ := (aeOsBound_finset_sum Finset.univ Finset.univ_nonempty hs1 fun i _ =>
    aeOsBound_finset_sum Finset.univ Finset.univ_nonempty hs1 fun l _ =>
      (h5 P hP H e he i l T hT Q hQ hQ1 hQK hQiK ρ hρ).add
        (aeOsBound_finset_sum Finset.univ Finset.univ_nonempty hs1 fun j _ =>
          (hA P hP H Q hQ hQ1 hQK hQiK ρ hρ T hT l i j).2) hs1).const_mul hΛ0
  have hF : AEOsBound P F s
      (C * (T ^ (1 / 2 : ℝ) * ρ⁻¹) + C * (T ^ (-(1 + 3 * δ / 2) / 2) * ρ)) := by
    refine (hZ.of_le_ae hFm.aemeasurable hFZ).mono_scale ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have ha0 : 0 ≤ T ^ (1 / 2 : ℝ) * ρ⁻¹ := by positivity
    have hb0 : 0 ≤ T ^ (-(1 + 3 * δ / 2) / 2) * ρ := by positivity
    dsimp [C]
    nlinarith [mul_nonneg (show 0 ≤ 32 * Λ * Cp * κ ^ 2 * L by positivity) ha0,
      mul_nonneg (show 0 ≤ 4 * Λ * C5 by positivity) hb0]
  have hSInt : ∀ᵐ w ∂P, ∀ i l j,
      Integrable (fun x => D l x * p427LocalS Jδ H.homogenized w x T i j) := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun l => ae_all_iff.2 fun j => ?_
    exact (hA P hP H Q hQ hQ1 hQK hQiK ρ hρ T hT l i j).1.mono fun _ h => h.2
  have hYInt : ∀ᵐ w ∂P, ∀ i l,
      Integrable (fun x => p427Xi H.doubleHalf w e x i * D l x) := by
    filter_upwards [(H.doubleHalf.corrector e).weak_gradient, (H.doubleHalf.corrector e).harmonic]
      with w hw hh i l
    have hflux : LocallyIntegrable (fun x =>
        (w.field x *ᵥ (e + (H.doubleHalf.corrector e).grad w x)) i) := by
      have hp := hh.1 i
      rwa [locallyIntegrableOn_univ] at hp
    have hgrad (j : Fin 2) : LocallyIntegrable (fun x => (H.doubleHalf.corrector e).grad w x j) := by
      have hp := (hw j).2.1
      rwa [locallyIntegrableOn_univ] at hp
    have hbar : LocallyIntegrable (fun x =>
        (H.doubleHalf.homogenized *ᵥ (e + (H.doubleHalf.corrector e).grad w x)) i) := by
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
      refine locallyIntegrable_finsetSum Finset.univ fun j _ => ?_
      exact ((locallyIntegrable_const (e j)).add (hgrad j)).smul (H.doubleHalf.homogenized i j)
    apply integrable_mul_coordinateDerivative_l267 _ hΨ
    simp only [p427Xi, Pi.sub_apply]
    exact hflux.sub hbar
  have hEq : (fun w => |p616FluxSk Jδ H.homogenized Ψ T e w -
      ∫ x, dot (p427Xi H.doubleHalf w e x) (W *ᵥ gradient Ψ x)|) =ᵐ[P] F := by
    filter_upwards [hSInt, hYInt] with w hSw hYw
    have hS' : p616FluxSk Jδ H.homogenized Ψ T e w =
        ∑ i, ∑ l, W i l * ∑ j, e j * S i l j w := by
      unfold p616FluxSk
      apply Finset.sum_congr rfl
      intro i _
      calc ∑ j, e j * ∫ x, (W *ᵥ gradient Ψ x) i * p427LocalS Jδ H.homogenized w x T i j
          = ∑ j, ∑ l, W i l * (e j * S i l j w) := by
            apply Finset.sum_congr rfl
            intro j _
            have heq : (fun x => (W *ᵥ gradient Ψ x) i *
                p427LocalS Jδ H.homogenized w x T i j) =
                fun x => ∑ l, W i l * (D l x * p427LocalS Jδ H.homogenized w x T i j) := by
              funext x
              simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc, gradient, D]
            rw [heq, integral_finsetSum _ fun l _ => (hSw i l j).const_mul _, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [integral_const_mul]
            change e j * (W i l * S i l j w) = W i l * (e j * S i l j w)
            ring
        _ = ∑ l, W i l * ∑ j, e j * S i l j w := by
            rw [Finset.sum_comm]
            simp only [Finset.mul_sum]
    have hY' : ∫ x, dot (p427Xi H.doubleHalf w e x) (W *ᵥ gradient Ψ x) =
        ∑ i, ∑ l, W i l * Y i l w := by
      have heq : (fun x => dot (p427Xi H.doubleHalf w e x) (W *ᵥ gradient Ψ x)) =
          fun x => ∑ i, ∑ l, W i l * (p427Xi H.doubleHalf w e x i * D l x) := by
        funext x
        simp only [dot, Matrix.mulVec, dotProduct, Finset.mul_sum, D, gradient]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      rw [heq]
      calc (∫ x, ∑ i, ∑ l, W i l * (p427Xi H.doubleHalf w e x i * D l x)) =
          ∑ i, ∫ x, ∑ l, W i l * (p427Xi H.doubleHalf w e x i * D l x) :=
            integral_finsetSum Finset.univ (f := fun i x => ∑ l, W i l *
              (p427Xi H.doubleHalf w e x i * D l x)) fun i _ =>
                integrable_finsetSum Finset.univ fun l _ => (hYw i l).const_mul _
        _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum Finset.univ (f := fun l x => W i l *
            (p427Xi H.doubleHalf w e x i * D l x)) fun l _ => (hYw i l).const_mul _]
          exact Finset.sum_congr rfl fun l _ => integral_const_mul (W i l)
            (fun x => p427Xi H.doubleHalf w e x i * D l x)
    simp only [F, hS', hY']
  obtain ⟨V, hFV, hV⟩ := hF.exists_osBound
  exact hV.aeOsBound_of_ae_eq (hEq.trans hFV)


/-- Departure from the printed proof (erratum E-4.27-S6): item 9 in the S_e form, (4.163^ā) at `T_k`
(mirror of `p427_step6_sk`): `|S_k^S − Y^S| = O_s(C ρ^{-δ₅})`, `δ₅ = (δ/2)/(1+δ)`. -/
theorem p616_step6_fluxSk :
  ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 1 ≤ s → s < 2 → ∀ (η : ℝ → ℝ) (a b : ℝ), 0 < a →
    ContDiff ℝ ∞ η → (∀ v, v < a → η v = 0) → (∀ v, b ≤ v → η v = 0) → ∀ (K : ℝ) (m : ℕ),
    ∃ δ C : ℝ, 0 < δ ∧ 1 + 2 * δ ≤ 2 / s ∧ 0 < C ∧
      ∃ Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ, P616JointClause δ Jδ ∧
      ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (H : HomogenizationData P)
        (e : Vec 2), euclideanNorm e ≤ 1 → ∀ (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
        (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
        ∀ ρ : ℝ, 2 ^ m ≤ ρ →
        AEOsBound P (fun w => |p616FluxSk Jδ H.homogenized
            (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) (p427StepTime δ m ρ) e w -
          ∫ x, dot (p427Xi H.doubleHalf w e x) ((planarJ * H.homogenized) *ᵥ
            gradient (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x)|) s
          (C * ρ ^ (-(δ / 2) / (1 + δ))) := by
  intro Λ hΛ s hs1 hs2 η a b ha hη h0 h1 K m
  obtain ⟨δ, C, hδ, hδs, hC, Jδ, hjoint, hB⟩ := p616_step6_fluxSk_time Λ hΛ s hs1 hs2 η a b
    ha hη h0 h1 K
  set p : ℝ := (1 + 3 * δ / 2) / (1 + δ) with hp
  refine ⟨δ, C * (1 + ((2 : ℝ) ^ m) ^ p), hδ, hδs, by positivity, Jδ, hjoint, ?_⟩
  intro P hP S e he Q hQ hQ1 hQK hQiK ρ hρm
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have h2m0 : (0 : ℝ) < 2 ^ m := by positivity
  have hρ1 : 1 ≤ ρ := h2m.trans hρm
  have hρ0 : 0 < ρ := by linarith
  have h1d : 0 < 1 + δ := by linarith
  have hu1 : 1 ≤ ρ / 2 ^ m := by rw [le_div_iff₀ h2m0]; linarith
  have huρ : ρ / 2 ^ m ≤ ρ := div_le_self hρ0.le h2m
  have hu0 : 0 ≤ ρ / 2 ^ m := by linarith
  have hT1 : 1 ≤ p427StepTime δ m ρ := Real.one_le_rpow hu1 (by positivity)
  refine (hB P hP S e he Q hQ hQ1 hQK hQiK ρ hρ0 _ hT1).mono_scale ?_
  -- the first term
  have hT2 : p427StepTime δ m ρ ^ (1 / 2 : ℝ) = (ρ / 2 ^ m) ^ (1 / (1 + δ)) := by
    unfold p427StepTime
    rw [← Real.rpow_mul hu0]
    congr 1
    field_simp
  have hq : 1 / (1 + δ) - 1 ≤ -(δ / 2) / (1 + δ) := by
    rw [div_sub_one h1d.ne']
    gcongr
    linarith
  have hA : p427StepTime δ m ρ ^ (1 / 2 : ℝ) * ρ⁻¹ ≤ ρ ^ (-(δ / 2) / (1 + δ)) := by
    rw [hT2]
    calc (ρ / 2 ^ m) ^ (1 / (1 + δ)) * ρ⁻¹ ≤ ρ ^ (1 / (1 + δ)) * ρ⁻¹ :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hu0 huρ (by positivity))
            (by positivity)
      _ = ρ ^ (1 / (1 + δ) - 1) := by rw [Real.rpow_sub_one hρ0.ne', ← div_eq_mul_inv]
      _ ≤ ρ ^ (-(δ / 2) / (1 + δ)) := Real.rpow_le_rpow_of_exponent_le hρ1 hq
  -- the second term
  have hT3 : p427StepTime δ m ρ ^ (-(1 + 3 * δ / 2) / 2) = (ρ / 2 ^ m) ^ (-p) := by
    unfold p427StepTime
    rw [← Real.rpow_mul hu0]
    congr 1
    rw [hp]
    field_simp
  have hpe : -p + 1 = -(δ / 2) / (1 + δ) := by
    rw [hp]
    field_simp
    ring
  have hB2 : p427StepTime δ m ρ ^ (-(1 + 3 * δ / 2) / 2) * ρ =
      ((2 : ℝ) ^ m) ^ p * ρ ^ (-(δ / 2) / (1 + δ)) := by
    rw [hT3, Real.div_rpow hρ0.le h2m0.le, Real.rpow_neg h2m0.le p, div_inv_eq_mul, ← hpe,
      Real.rpow_add_one hρ0.ne']
    ring
  rw [hB2]
  have h2p : 0 ≤ ((2 : ℝ) ^ m) ^ p := Real.rpow_nonneg h2m0.le p
  have hR : 0 ≤ ρ ^ (-(δ / 2) / (1 + δ)) := Real.rpow_nonneg hρ0.le _
  nlinarith [mul_le_mul_of_nonneg_left hA hC.le]

/-- The law clause of (4.163^ā) for `S_e` (conclusion of `p616_step6_fluxSk_term` with constant
`Ck`; hypothesis `hsk` of the three Step 7 lemmas). -/
def P616SkLaw {Λ : ℝ} (s K : ℝ) (η : ℝ → ℝ) (b : ℝ) (m : ℕ) (δ Ck : ℝ)
    (Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ) : Prop :=
  ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (H : HomogenizationData P)
    (e : Vec 2), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ)
    (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
    (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
    ∀ ρ : ℝ, 2 ^ m ≤ ρ →
    AEOsBound P (fun w => |p616FluxSk Jδ H.homogenized
        (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) (p427StepTime δ m ρ) e w -
      ∫ x, p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
        dot (H.homogenized *ᵥ gradient (p427Green Q) x) (S.grad w 0 1 x)|) s
      (Ck * ρ ^ (-(δ / 2) / (1 + δ)))

/-- Departure from the printed proof (erratum E-4.27-S6): items 4 and 9 in the S_e form, (4.163^ā) for the
`k`-th term (mirror of `p427_step6_sk_term`): `Y_k^S = ∫ η_k^ā ā∇G^ā · ∇S_{e,12}` equals
`∫ Ξ_e · (Jā)∇Ψ_k` almost surely (`p427_flux_term_eq_integral_xi` at the data `H.doubleHalf`,
whose `homogenized` is `H.homogenized` by definition), then `p616_step6_fluxSk`. -/
theorem p616_step6_fluxSk_term :
  ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 1 ≤ s → s < 2 → ∀ (η : ℝ → ℝ) (a b : ℝ), 0 < a →
    ContDiff ℝ ∞ η → (∀ v, v < a → η v = 0) → (∀ v, b ≤ v → η v = 0) → ∀ (K : ℝ) (m : ℕ),
    ∃ δ C : ℝ, 0 < δ ∧ 1 + 2 * δ ≤ 2 / s ∧ 0 < C ∧
      ∃ Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ, P616JointClause δ Jδ ∧
      P616SkLaw s K η b m δ C Jδ := by
  intro Λ hΛ s hs1 hs2 η a b ha hη h0 h1 K m
  obtain ⟨δ, C, hδ, hδs, hC, Jδ, hj, h⟩ := p616_step6_fluxSk Λ hΛ s hs1 hs2 η a b ha hη h0 h1 K m
  refine ⟨δ, C, hδ, hδs, hC, Jδ, hj, ?_⟩
  intro P hP H e he φ S Q hQ hQ1 hQK hQiK ρ hρ
  have hρ0 : 0 < ρ := (by positivity : 0 < (2 : ℝ) ^ m).trans_le hρ
  have hρ2 : 0 < ρ ^ 2 := by positivity
  let ηρ : ℝ → ℝ := fun v => η (v / ρ ^ 2)
  have hηρ : ContDiff ℝ ∞ ηρ := hη.comp (contDiff_id.div_const _)
  have h0ρ : ∀ v, v < ρ ^ 2 * a → ηρ v = 0 := fun v hv =>
    h0 _ (by rw [div_lt_iff₀ hρ2]; linarith)
  have h1ρ : ∀ v, ρ ^ 2 * b ≤ v → ηρ v = 0 := fun v hv =>
    h1 _ (by rw [le_div_iff₀ hρ2]; linarith)
  have hY := p427_flux_term_eq_integral_xi hΛ hP H.doubleHalf he S hQ
    (by positivity : 0 < ρ ^ 2 * a) hηρ h0ρ h1ρ
  obtain ⟨V, hV, hos⟩ := (h P hP H e he.le Q hQ hQ1 hQK hQiK ρ hρ).exists_osBound
  refine hos.aeOsBound_of_ae_eq (EventuallyEq.trans ?_ hV)
  filter_upwards [hY] with w hw
  change |p616FluxSk Jδ H.homogenized (p427Psi Q ηρ (ρ ^ 2 * b)) (p427StepTime δ m ρ) e w -
      ∫ x, p427Cutoff Q ηρ x *
        dot (H.homogenized *ᵥ gradient (p427Green Q) x) (S.grad w 0 1 x)| = _
  rw [show H.homogenized = H.doubleHalf.homogenized from rfl, hw]

end QSH
