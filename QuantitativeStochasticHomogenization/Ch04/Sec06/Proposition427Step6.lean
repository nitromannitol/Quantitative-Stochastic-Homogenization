import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Local
import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Sum
import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532ZeroMean

/-!
# Proposition 4.27, Step 6 of the gap erratum: (4.163^ā)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27 (AKM 11642-12095), `d = 2`, Step 6 (AKM 11950-12030), replaced by the
gap erratum E-4.27-S6 (drafts qa-244, §3 items 8-9; conditions N1, N2, N4).

ROUTE DEVIATION (erratum E-4.27-S6): the printed Step 6 compares `S_k` with
`∫ η_k ∇G · ∇φ_e` through (4.165) = (4.140), which fails. The replacement compares
`S_k = −∫ ∇Ψ_k · S(T_k, ·)e` with the commutator form `−∫ ∇Ψ_k · Ξ_e` of the `k`-th term
(item 4), through Step 5 for `Ξ_e` (item 5) and the localized commutator average `S(T, x)` of
items 7-8 (`Proposition427Local.lean`).

Defined and proved here:
* item 8, last two points: `|Φ(T) ∗ Ξ_e(x) − S(T, x)e| = O_s(C T^{-(1+δ₄)/2})` entrywise, with
  `δ₄ = 3δ/2 ≤ δ₃` (`p427_step6_pointwise`);
* item 9, Lemma A.4 over `x`: `(x, a) ↦ 𝕏_{ij}(a, x)` and `(x, a) ↦ S(T, x)_{ij}` are jointly
  measurable (`p427_measurable_xiAvg_uncurry`, `p427_measurable_localS_uncurry`), and
  `|∫ g 𝕏_{ij} − ∫ g S_{ij}| ≤ ∫ |g| |𝕏_{ij} − S_{ij}| = O_s(θ ∫|g|)` with the almost sure
  integrability of `g 𝕏_{ij}` and `g S_{ij}` (`p427_aeOsBound_integral_mul_sub`, Lemma 5.36);
* item 9: the time `T_k = (r2^{k−m})^{2/(1+δ)}` (`p427StepTime`), `S_k = −∫ ∇Ψ_k · S(T_k, ·)e`
  (`p427Sk`), and `S_k` is `F(Ã_k)`-measurable for `ā ≥ I` (`p427_measurable_sk`).

Open (item 9): (4.163^ā), `|S_k − Y_k| = O_s(C (r2^k)^{-δ₅})`.
-/

open MeasureTheory Matrix
open scoped ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-- ROUTE DEVIATION (erratum E-4.27-S6), item 8, last two points (gap §3 item 8): for
`1 ≤ s < 2` there are `δ > 0` with `1 + 2δ ≤ 2/s`, `C` and the localized energies `J₁^{(δ)}`
such that for every law, every `x` and `T ≥ 1`, `S(T, x)` at `ā` (`p427LocalS`) is
`F(B_{T^{(1+δ)/2}}(x))`-measurable and the commutator average `𝕏 = Φ(T) ∗ Ξ(x)` of the
correctors of `S.doubleHalf` satisfies `|𝕏 − S(T, x)|_{ij} = O_s(C T^{-(1+δ₄)/2})`, with
`δ₄ = 3δ/2 = min(δ₃, 3δ/2)` since `δ ≤ δ₃/2`. The proof is the triangle inequality on
`p427_step6_quadratic` (item 7) and `p427_step6_localization` (item 8, at `A = Λ`). Since
`Φ(T) ∗ Ξ_e(x) = 𝕏(x)e` (`p427_ae_xi_doubleHalf_eq_sum`), this is
`|Φ(T) ∗ Ξ_e(x) − S(T, x)e| = O_s(C T^{-(1+δ₄)/2})` for `|e| ≤ 1`. The joint clause of
`p427_step6_localization` is kept. -/
theorem p427_step6_pointwise {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) :
    ∃ δ C : ℝ, 0 < δ ∧ 1 + 2 * δ ≤ 2 / s ∧ 0 < C ∧
      ∃ Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ,
      (∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (S : HomogenizationData P)
        (x : Vec 2) (T : ℝ), 1 ≤ T → ∀ i j : Fin 2,
        @Measurable (CoefficientField 2 Λ) ℝ (localSigma (ball x (T ^ ((1 + δ) / 2))))
          inferInstance (fun a => p427LocalS Jδ S.homogenized a x T i j) ∧
        AEOsBound P (fun a => |p427XiAvg S.doubleHalf a x (Real.sqrt T) i j -
          p427LocalS Jδ S.homogenized a x T i j|) s (C * T ^ (-(1 + 3 * δ / 2) / 2))) ∧
      ∀ (abar : Mat 2) (T : ℝ), 0 ≤ T → ∀ (U V : Set (Vec 2)), MeasurableSet U →
        (∀ x ∈ U, ball x (T ^ ((1 + δ) / 2)) ⊆ V) → ∀ i j : Fin 2,
        @Measurable (CoefficientField 2 Λ × Vec 2) ℝ
          (@Prod.instMeasurableSpace _ _ (localSigma V) _) _
          (fun w => U.indicator (fun x => p427LocalS Jδ abar w.1 x T i j) w.2) := by
  have hs0 : 0 < s := by linarith
  obtain ⟨Cq, δ₃, hCq, hδ₃, hq⟩ := p427_step6_quadratic hΛ hs0 hs2
  have h2s : 1 < 2 / s := by rw [lt_div_iff₀ hs0]; linarith
  set δ : ℝ := min (δ₃ / 2) ((2 / s - 1) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδs : 1 + 2 * δ ≤ 2 / s := by
    have := min_le_right (δ₃ / 2) ((2 / s - 1) / 2)
    linarith
  have hδ3 : 3 * δ / 2 ≤ δ₃ := by
    have := min_le_left (δ₃ / 2) ((2 / s - 1) / 2)
    linarith
  obtain ⟨CL, hCL, Jδ, hL, hLm⟩ := p427_step6_localization hΛ hs1 hs2 hδ0 hδs Λ
  refine ⟨δ, Cq + CL, hδ0, hδs, by positivity, Jδ, fun P hP S x T hT i j => ?_, hLm⟩
  have := hP.1
  have hΛ0 : 0 < Λ := by linarith
  have hA : ∀ k l, |S.homogenized k l| ≤ Λ := p427_abs_homogenized_le S.symmetric
    (S.homogenizedMatrixBounds hΛ0.le) hΛ0.le
  obtain ⟨hm, hloc⟩ := hL P hP S.homogenized hA x T hT i j
  refine ⟨hm, ?_⟩
  have hpow : T ^ (-(1 + δ₃) / 2) ≤ T ^ (-(1 + 3 * δ / 2) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  have hsum := ((hq P hP S x T hT i j).mono_scale
    (mul_le_mul_of_nonneg_left hpow hCq.le)).add hloc hs1
  have hXm : Measurable fun a => p427XiAvg S.doubleHalf a x (Real.sqrt T) i j :=
    measurable_integral_heatKernel_mul_p427Xi S.doubleHalf (unitVector j) x (Real.sqrt T) i
  refine (hsum.of_le_ae (hXm.sub (hm.mono (localSigma_le _) le_rfl)).aemeasurable.abs
    (Filter.Eventually.of_forall fun a => abs_sub_le _ _ _)).mono_scale (le_of_eq ?_)
  ring

/-! ## Item 9: Lemma A.4 over `x` -/

/-- ROUTE DEVIATION (erratum E-4.27-S6), item 9: the commutator average `𝕏_{ij}(a, x)` is jointly
measurable in the centre and the coefficients (the heat average of the jointly measurable version
of `Ξ_{e_j}`, `measurable_integral_heatKernel_mul` with a measurable centre). -/
theorem p427_measurable_xiAvg_uncurry {Λ : ℝ} {P : Measure (CoefficientField d Λ)}
    (S : HomogenizationData P) (r : ℝ) (i j : Fin d) :
    Measurable (Function.uncurry fun (x : Vec d) (a : CoefficientField d Λ) =>
      p427XiAvg S a x r i j) := by
  have hpair : Measurable fun q : (Vec d × CoefficientField d Λ) × Vec d => (q.1.2, q.2) :=
    measurable_fst.snd.prodMk measurable_snd
  have hv := (measurable_p427XiVersion_prod_l267 S (unitVector j) i).comp hpair
  simp only [Function.comp_def] at hv
  have hF : Measurable (Function.uncurry fun (p : Vec d × CoefficientField d Λ) (z : Vec d) =>
      p427XiVersion S p.2 (unitVector j) z i) := by
    simpa only [Function.uncurry_def] using hv
  have h := measurable_integral_heatKernel_mul hF measurable_fst (measurable_const (a := r))
  have e : (Function.uncurry fun (x : Vec d) (a : CoefficientField d Λ) =>
      p427XiAvg S a x r i j) = fun p => ∫ z, heatKernel p.1 r z *
        p427XiVersion S p.2 (unitVector j) z i := by
    funext p
    simp only [Function.uncurry_def, p427XiAvg]
    exact (integral_heatKernel_mul_p427XiVersion S p.2 (unitVector j) p.1 r i).symm
  rw [e]
  exact h

/-- ROUTE DEVIATION (erratum E-4.27-S6), item 9: the joint clause of `p427_step6_localization` at
`U = V = ℝ²` gives the joint measurability of `(x, a) ↦ S(T, x)_{ij}`. -/
theorem p427_measurable_localS_uncurry {Λ : ℝ}
    {Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ} {abar : Mat 2} {T : ℝ}
    {i j : Fin 2}
    (h : @Measurable (CoefficientField 2 Λ × Vec 2) ℝ
      (@Prod.instMeasurableSpace _ _ (localSigma Set.univ) _) _
      (fun w => Set.univ.indicator (fun x => p427LocalS Jδ abar w.1 x T i j) w.2)) :
    Measurable (Function.uncurry fun (x : Vec 2) (a : CoefficientField 2 Λ) =>
      p427LocalS Jδ abar a x T i j) := by
  have hle : @Prod.instMeasurableSpace (CoefficientField 2 Λ) (Vec 2) (localSigma Set.univ) _ ≤
      Prod.instMeasurableSpace :=
    sup_le_sup_right (MeasurableSpace.comap_mono (localSigma_le Set.univ)) _
  have e : (fun w : CoefficientField 2 Λ × Vec 2 =>
      Set.univ.indicator (fun x => p427LocalS Jδ abar w.1 x T i j) w.2) =
      fun w => p427LocalS Jδ abar w.1 w.2 T i j :=
    funext fun w => Set.indicator_of_mem (Set.mem_univ _) _
  rw [e] at h
  have h2 := (h.mono hle le_rfl).comp measurable_swap
  simpa only [Function.uncurry_def, Function.comp_def, Prod.fst_swap, Prod.snd_swap] using h2

/-- ROUTE DEVIATION (erratum E-4.27-S6), item 9: **Lemma A.4 over `x`** (Lemma 5.36 with the
weight `|g|`, `osBound_integral_mul_lemma536`, and its integrability part): if `F`, `H` are
jointly measurable, `|F(x)| = O_s(θ_F)` and `|F(x) − H(x)| = O_s(θ)` for every `x`, `s ≥ 1`,
and `g` is integrable with `∫|g| ≤ M`, then almost surely `gF` and `gH` are integrable, and
`|∫ gF − ∫ gH| ≤ ∫ |g| |F − H| = O_s(θM)`. -/
theorem p427_aeOsBound_integral_mul_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Vec d → ℝ} (hgm : Measurable g) (hgi : Integrable g) {M : ℝ}
    (hM : 0 < M) (hgM : ∫ x, |g x| ≤ M) {F H : Vec d → Ω → ℝ}
    (hFm : Measurable (Function.uncurry F)) (hHm : Measurable (Function.uncurry H))
    {s θ θF : ℝ} (hs : 1 ≤ s) (hθ : 0 < θ) (hθF : 0 < θF)
    (hF : ∀ x, AEOsBound P (fun w => |F x w|) s θF)
    (hFH : ∀ x, AEOsBound P (fun w => |F x w - H x w|) s θ) :
    (∀ᵐ w ∂P, Integrable (fun x => g x * F x w) ∧ Integrable (fun x => g x * H x w)) ∧
      AEOsBound P (fun w => |(∫ x, g x * F x w) - ∫ x, g x * H x w|) s (θ * M) := by
  have hFx : ∀ x, Measurable (F x) := fun _ => hFm.of_uncurry_left
  have hHx : ∀ x, Measurable (H x) := fun _ => hHm.of_uncurry_left
  have hFw : ∀ w, Measurable fun x => F x w := fun _ => hFm.of_uncurry_right
  have hHw : ∀ w, Measurable fun x => H x w := fun _ => hHm.of_uncurry_right
  have hG0 : ∀ x, 0 ≤ |g x| := fun x => abs_nonneg _
  rcases (integral_nonneg (f := fun x => |g x|) (μ := volume) fun x => hG0 x).lt_or_eq
    with hpos | hzero
  · have hX1 : ∀ x, OsBound P (fun w => |F x w|) s θF := fun x => ⟨(hFx x).abs, (hF x).2⟩
    have hX2 : ∀ x, OsBound P (fun w => |F x w - H x w|) s θ := fun x =>
      ⟨((hFx x).sub (hHx x)).abs, (hFH x).2⟩
    have hm1 : Measurable (Function.uncurry fun x w => |F x w|) := hFm.abs
    have hm2 : Measurable (Function.uncurry fun x w => |F x w - H x w|) := (hFm.sub hHm).abs
    have hi1 := osBound_integral_mul_lemma536_integrable hgm.abs hG0 hgi.abs hpos hm1
      (fun _ _ => abs_nonneg _) hθF hX1
    have hi2 := osBound_integral_mul_lemma536_integrable hgm.abs hG0 hgi.abs hpos hm2
      (fun _ _ => abs_nonneg _) hθ hX2
    have hA4 := osBound_integral_mul_lemma536 hgm.abs hG0 hgi.abs hpos hm2
      (fun _ _ => abs_nonneg _) hθ hX2
    have hc : lemmaA4Const s = 1 := by simp [lemmaA4Const, hs]
    rw [hc, one_mul] at hA4
    have hint : ∀ᵐ w ∂P, Integrable (fun x => g x * F x w) ∧
        Integrable (fun x => g x * (F x w - H x w)) := by
      filter_upwards [hi1, hi2] with w h1 h2
      exact ⟨h1.mono' (hgm.mul (hFw w)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_mul]),
        h2.mono' (hgm.mul ((hFw w).sub (hHw w))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_mul])⟩
    have hH' : ∀ w, (fun x => g x * H x w) =
        fun x => g x * F x w - g x * (F x w - H x w) := fun w => funext fun x => by ring
    refine ⟨hint.mono fun w h => ⟨h.1, by rw [hH']; exact h.1.sub h.2⟩, ?_⟩
    have hYF : Measurable fun w => ∫ x, g x * F x w :=
      (((hgm.comp measurable_snd).mul (hFm.comp measurable_swap)).stronglyMeasurable
        |>.integral_prod_right').measurable
    have hYH : Measurable fun w => ∫ x, g x * H x w :=
      (((hgm.comp measurable_snd).mul (hHm.comp measurable_swap)).stronglyMeasurable
        |>.integral_prod_right').measurable
    have hYm : Measurable fun w => |(∫ x, g x * F x w) - ∫ x, g x * H x w| := (hYF.sub hYH).abs
    refine ((hA4.aeOsBound_of_ae_eq (Filter.EventuallyEq.refl _ _)).of_le_ae hYm.aemeasurable
      ?_).mono_scale (mul_le_mul_of_nonneg_left hgM hθ.le)
    filter_upwards [hint] with w h
    rw [hH' w, integral_sub h.1 h.2, sub_sub_cancel]
    refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => abs_mul _ _)
  · have hg0 : g =ᵐ[volume] 0 :=
      ((integral_eq_zero_iff_of_nonneg (f := fun x => |g x|) (fun x => hG0 x)
        hgi.abs).1 hzero.symm).mono
        fun x hx => by simpa using hx
    have hz : ∀ (K : Vec d → Ω → ℝ) (w : Ω), (fun x => g x * K x w) =ᵐ[volume] 0 :=
      fun K w => hg0.mono fun x hx => by simp [hx]
    refine ⟨Filter.Eventually.of_forall fun w =>
      ⟨(integrable_zero _ _ _).congr (hz F w).symm,
        (integrable_zero _ _ _).congr (hz H w).symm⟩, ?_⟩
    refine (osBound_zero (by linarith) (mul_pos hθ hM)).aeOsBound_of_ae_eq
      (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    rw [integral_congr_ae (hz F w), integral_congr_ae (hz H w)]
    simp

/-! ## Item 9: the variables `S_k` and their `F(Ã_k)`-measurability -/

/-- ROUTE DEVIATION (erratum E-4.27-S6), item 9: the time `T_k = (ρ 2^{-m})^{2/(1+δ)}` at the scale
`ρ = r2^k` (the printed `T_k = (r2^{k−3})^{2/(1+ε)}` with `2^{-m}` in place of `2^{-3}`), so that
the range of `S(T_k, x)` is `T_k^{(1+δ)/2} = ρ 2^{-m}` (`p427StepTime_rpow`). -/
def p427StepTime (δ : ℝ) (m : ℕ) (ρ : ℝ) : ℝ := (ρ / 2 ^ m) ^ (2 / (1 + δ))

/-- ROUTE DEVIATION (erratum E-4.27-S6), item 9: `T_k^{(1+δ)/2} = ρ 2^{-m}`. -/
theorem p427StepTime_rpow {δ : ℝ} (hδ : 0 < δ) (m : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    p427StepTime δ m ρ ^ ((1 + δ) / 2) = ρ / 2 ^ m := by
  have h1 : (1 + δ) ≠ 0 := by positivity
  unfold p427StepTime
  rw [← Real.rpow_mul (by positivity), div_mul_div_comm, mul_comm 2 (1 + δ),
    div_self (mul_ne_zero h1 two_ne_zero), Real.rpow_one]

/-- ROUTE DEVIATION (erratum E-4.27-S6), item 9: **`S_k = −∫ ∇Ψ_k · S(T_k, ·)e`** in coordinates,
`−Σ_i Σ_j e_j ∫ ∂_iΨ S(T, ·)_{ij}` (gap §3 item 9). The printed Step 6 has
`S_k = Σ_j ∫ η_k ∂_jG J₁^{(δ₂)}(T_k, x, e, e_j)` instead. -/
def p427Sk {Λ : ℝ} (Jδ : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ) (abar : Mat d)
    (Ψ : Vec d → ℝ) (T : ℝ) (e : Vec d) (a : CoefficientField d Λ) : ℝ :=
  -∑ i, ∑ j, e j * ∫ x, coordinateDerivative i Ψ x * p427LocalS Jδ abar a x T i j

/-- The geometry of item 9: a point at distance `< ρ2^{-m}` from a point `x` with
`ρ²a ≤ |Q⁻¹x|² < ρ²b` lies in `Ã_k` (`ρ = r2^k`), when `|Q⁻¹v| ≤ |v|`,
`(1/8 + 2^{-m})² ≤ a` and `b ≤ (2 − 2^{-m})²`. -/
private theorem mem_adaptedAnnulus_l369 {Q : Mat 2}
    (hQc : ∀ v, euclideanNorm (Q⁻¹ *ᵥ v) ≤ euclideanNorm v) {r a b : ℝ} {k m : ℕ}
    (ham : (1 / 8 + (2 ^ m)⁻¹) ^ 2 ≤ a) (hbm : b ≤ (2 - (2 ^ m)⁻¹) ^ 2) (hr : 0 < r)
    {x y : Vec 2} (hx1 : (r * 2 ^ k) ^ 2 * a ≤ p427Quad Q x)
    (hx2 : p427Quad Q x < (r * 2 ^ k) ^ 2 * b) (hy : euclideanNorm (y - x) < r * 2 ^ k / 2 ^ m) :
    y ∈ p427AdaptedAnnulus Q r k := by
  set ρ : ℝ := r * 2 ^ k with hρ
  have hρ0 : 0 < ρ := by positivity
  set c : ℝ := (2 ^ m)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hy' : euclideanNorm (y - x) < ρ * c := by rw [hc, ← div_eq_mul_inv]; exact hy
  have ha0 : 0 ≤ a := le_trans (by positivity) ham
  have hq0 : 0 ≤ p427Quad Q x := le_trans (by positivity) hx1
  have hn : euclideanNorm (Q⁻¹ *ᵥ x) = Real.sqrt (p427Quad Q x) := rfl
  have hn1 : ρ / 8 + ρ * c ≤ euclideanNorm (Q⁻¹ *ᵥ x) := by
    have e : ρ / 8 + ρ * c = Real.sqrt ((ρ * (1 / 8 + c)) ^ 2) := by
      rw [Real.sqrt_sq (by positivity)]; ring
    rw [hn, e]
    refine Real.sqrt_le_sqrt (le_trans ?_ hx1)
    calc (ρ * (1 / 8 + c)) ^ 2 = (r * 2 ^ k) ^ 2 * (1 / 8 + c) ^ 2 := by rw [hρ]; ring
      _ ≤ (r * 2 ^ k) ^ 2 * a := mul_le_mul_of_nonneg_left ham (by positivity)
  have hn2 : euclideanNorm (Q⁻¹ *ᵥ x) < 2 * ρ - ρ * c := by
    have e : 2 * ρ - ρ * c = Real.sqrt ((ρ * (2 - c)) ^ 2) := by
      rw [Real.sqrt_sq (mul_nonneg hρ0.le (by linarith))]; ring
    rw [hn, e]
    refine Real.sqrt_lt_sqrt hq0 (lt_of_lt_of_le hx2 ?_)
    calc (r * 2 ^ k) ^ 2 * b ≤ (r * 2 ^ k) ^ 2 * (2 - c) ^ 2 :=
          mul_le_mul_of_nonneg_left hbm (by positivity)
      _ = (ρ * (2 - c)) ^ 2 := by rw [hρ]; ring
  have hd : euclideanNorm (Q⁻¹ *ᵥ y - Q⁻¹ *ᵥ x) < ρ * c := by
    rw [← Matrix.mulVec_sub]; exact (hQc _).trans_lt hy'
  have hup := euclideanNorm_sub_le_sub_add (Q⁻¹ *ᵥ y) 0 (Q⁻¹ *ᵥ x)
  have hlo := euclideanNorm_sub_le_sub_add (Q⁻¹ *ᵥ x) 0 (Q⁻¹ *ᵥ y)
  rw [sub_zero, sub_zero] at hup hlo
  rw [euclideanNorm_sub_comm] at hlo
  have h2 : 2 * r * 2 ^ k = 2 * ρ := by rw [hρ]; ring
  show _ ∧ _
  constructor <;> linarith

/-- ROUTE DEVIATION (erratum E-4.27-S6), item 9: **`S_k` is `F(Ã_k)`-measurable** (the printed
"`S_k` is `F(Ã_k)`-measurable", AKM 12020-12024). For the potential `Ψ_k` of a smooth profile
vanishing on `(-∞, a)` and `[b, ∞)` at the scale `ρ = r2^k`, `∂_iΨ_k ≠ 0` only where
`ρ²a ≤ |Q⁻¹x|² < ρ²b`; with `(1/8 + 2^{-m})² ≤ a`, `b ≤ (2 − 2^{-m})²` and `|Q⁻¹v| ≤ |v|`
(`ā ≥ I`), the ball `B_{T_k^{(1+δ)/2}}(x) = B_{ρ2^{-m}}(x)` of such `x` lies in `Ã_k`
(`p427AdaptedAnnulus`). The joint clause of `p427_step6_localization` with `U = {∂_iΨ_k ≠ 0}`,
`V = Ã_k` and `p427_measurable_integral_mul_of_joint` give the claim. -/
theorem p427_measurable_sk {Λ δ : ℝ} (hδ : 0 < δ)
    {Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ}
    (hJ : ∀ (abar : Mat 2) (T : ℝ), 0 ≤ T → ∀ (U V : Set (Vec 2)), MeasurableSet U →
        (∀ x ∈ U, ball x (T ^ ((1 + δ) / 2)) ⊆ V) → ∀ i j : Fin 2,
        @Measurable (CoefficientField 2 Λ × Vec 2) ℝ
          (@Prod.instMeasurableSpace _ _ (localSigma V) _) _
          (fun w => U.indicator (fun x => p427LocalS Jδ abar w.1 x T i j) w.2))
    (abar : Mat 2) (e : Vec 2) {η : ℝ → ℝ} {a b : ℝ} (hη : ContDiff ℝ ∞ η)
    (h0 : ∀ v, v < a → η v = 0) (h1 : ∀ v, b ≤ v → η v = 0) (m : ℕ)
    (ham : (1 / 8 + (2 ^ m)⁻¹) ^ 2 ≤ a) (hbm : b ≤ (2 - (2 ^ m)⁻¹) ^ 2) {Q : Mat 2}
    (hQc : ∀ v, euclideanNorm (Q⁻¹ *ᵥ v) ≤ euclideanNorm v) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    @Measurable (CoefficientField 2 Λ) ℝ (localSigma (p427AdaptedAnnulus Q r k)) _
      (p427Sk Jδ abar (p427Psi Q (fun v => η (v / (r * 2 ^ k) ^ 2)) ((r * 2 ^ k) ^ 2 * b))
        (p427StepTime δ m (r * 2 ^ k)) e) := by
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
  let _ : MeasurableSpace (CoefficientField 2 Λ) := localSigma (p427AdaptedAnnulus Q r k)
  have hij : ∀ i j : Fin 2, Measurable fun a' =>
      ∫ x, coordinateDerivative i Ψ x * p427LocalS Jδ abar a' x T i j := fun i j =>
    p427_measurable_integral_mul_of_joint
      (hJ abar T hT0 {x | coordinateDerivative i Ψ x ≠ 0} _
        ((hχm i) (measurableSet_singleton (0 : ℝ)).compl) (hUV i) i j)
      (hχm i) (fun x hx => by simpa using hx)
  exact (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (hij i j).const_mul (e j)).neg

end QSH
