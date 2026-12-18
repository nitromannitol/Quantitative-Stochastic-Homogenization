import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Local
import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Sum
import QuantitativeStochasticHomogenization.Ch05.Sec05.Theorem532ZeroMean

/-!
# Proposition 4.27, Step 6 of the gap erratum: (4.163^ā)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 4.27 (pp. 181–188), `d = 2`, Step 6 (pp. 186–187), replaced by the
gap erratum E-4.27-S6 (items 8-9).

Departure from the printed proof (erratum E-4.27-S6): the printed Step 6 compares `S_k` with
`∫ η_k ∇G · ∇φ_e` through (4.165) = (4.140), which fails. The replacement compares
`S_k = −∫ ∇Ψ_k · S(T_k, ·)e` with the commutator form `−∫ ∇Ψ_k · Ξ_e` of the `k`-th term
(item 4), through Step 5 for `Ξ_e` (item 5) and the localized commutator average `S(T, x)` of
items 7-8 (`Proposition427Local.lean`).

Defined and proved here:
* item 8, last two points: `|𝕏_{ij} − S(T, x)_{ij}| = O_s(C T^{-(1+δ₄)/2})` entrywise, with
  `δ₄ = 3δ/2 ≤ δ₃` (`p427_step6_pointwise`); the form `|Φ(T) ∗ Ξ_e(x) − S(T, x)e|` follows
  through `Ξ_e = Σ_j e_j Ξ_{e_j}` (`p427_ae_xi_doubleHalf_eq_sum`);
* item 9, Lemma A.4 over `x`: `(x, a) ↦ 𝕏_{ij}(a, x)` and `(x, a) ↦ S(T, x)_{ij}` are jointly
  measurable (`p427_measurable_xiAvg_uncurry`, `p427_measurable_localS_uncurry`), and
  `|∫ g 𝕏_{ij} − ∫ g S_{ij}| ≤ ∫ |g| |𝕏_{ij} − S_{ij}| = O_s(θ ∫|g|)` with the almost sure
  integrability of `g 𝕏_{ij}` and `g S_{ij}` (`p427_aeOsBound_integral_mul_sub`, Lemma A.4
  against `|g| dx`, `osBound_integral_mul_lemma536`);
* item 9: the time `T_k = (r2^{k−m})^{2/(1+δ)}` (`p427StepTime`), `S_k = −∫ ∇Ψ_k · S(T_k, ·)e`
  (`p427Sk`), and `S_k` is `F(Ã_k)`-measurable for `ā ≥ I` (`p427_measurable_sk`);
* item 9, the weight of Lemma A.4: `|∂_iΨ_ρ| ≤ Lρ⁻¹`, `supp ∂_iΨ_ρ ⊆ B_{κρ}` and
  `∫|∂_iΨ_ρ| ≤ 4κ²Lρ` (`p427_coordinateDerivative_psi_bounds`), and Lemma A.4 at this weight:
  `|∫ ∂_iΨ_ρ 𝕏_{ij} − ∫ ∂_iΨ_ρ S(T, ·)_{ij}| = O_s(C T^{-(1+3δ/2)/2} ρ)`
  (`p427_step6_integral_sub`);
* item 9, the heat symmetry: almost surely `∫ Ξ_{e,i} Φ(T) ∗ g = Σ_j e_j ∫ g 𝕏_{ij}(·, √T)`
  (`p427_ae_integral_xi_heatSmooth_eq`);
* item 9, (4.163^ā) at a time `T ≥ 1`: `|S_k − Y_k| = O_s(C T^{1/2} ρ⁻¹ + C T^{-(1+3δ/2)/2} ρ)`
  for `|e| ≤ 1` (`p427_step6_sk_time`);
* item 9, **(4.163^ā)**: at `T = T_k` and every `ρ ≥ 2^m` (`ρ = r2^k`),
  `|S_k − Y_k| = O_s(C ρ^{-δ₅})` with
  `δ₅ = (δ/2)/(1+δ)` (`p427_step6_sk`), and the same for the `k`-th term
  `Y_k = ∫ η_k ā∇G^ā · ∇φ_e` itself (`p427_step6_sk_term`, by `p427_term_eq_neg_integral_xi`).

Step 7's sum of the `S_k` is in `Proposition427Step7.lean`; the assembly is in
`Proposition427.lean`.

Filled gap: for `r < 4` the printed Step 6 at `k = 1` applies (4.160) and (4.165) at
`T₁ = (r/4)^{2/(1+ε)} < 1`, outside `T ⩾ 1`. Here `S₁` is not formed, for every `r`:
`Y₁ = O_s(C)` by (4.154^ā) for `G` (`p427_step2_term`, `ρ = 2r`) enters the `O_s(C)` of (4.167),
and Steps 6-7 run over `k ∈ {2, …, k*}` (`T_k ⩾ 1` there).
-/

open MeasureTheory Matrix
open scoped ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-- Departure from the printed proof (erratum E-4.27-S6), item 8, last two points (gap §3 item 8): for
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

/-- Departure from the printed proof (erratum E-4.27-S6), item 9: the commutator average `𝕏_{ij}(a, x)` is jointly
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

/-- Departure from the printed proof (erratum E-4.27-S6), item 9: the joint clause of `p427_step6_localization` at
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

/-- Departure from the printed proof (erratum E-4.27-S6), item 9: **Lemma A.4 over `x`** (Lemma A.4 against
`|g| dx`, `osBound_integral_mul_lemma536`, and its integrability part): if `F`, `H` are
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

/-- Departure from the printed proof (erratum E-4.27-S6), item 9: the time `T_k = (ρ 2^{-m})^{2/(1+δ)}` at the scale
`ρ = r2^k` (the printed `T_k = (r2^{k−3})^{2/(1+ε)}` with `2^{-m}` in place of `2^{-3}`), so that
the range of `S(T_k, x)` is `T_k^{(1+δ)/2} = ρ 2^{-m}` (`p427StepTime_rpow`). -/
def p427StepTime (δ : ℝ) (m : ℕ) (ρ : ℝ) : ℝ := (ρ / 2 ^ m) ^ (2 / (1 + δ))

/-- Departure from the printed proof (erratum E-4.27-S6), item 9: `T_k^{(1+δ)/2} = ρ 2^{-m}`. -/
theorem p427StepTime_rpow {δ : ℝ} (hδ : 0 < δ) (m : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    p427StepTime δ m ρ ^ ((1 + δ) / 2) = ρ / 2 ^ m := by
  have h1 : (1 + δ) ≠ 0 := by positivity
  unfold p427StepTime
  rw [← Real.rpow_mul (by positivity), div_mul_div_comm, mul_comm 2 (1 + δ),
    div_self (mul_ne_zero h1 two_ne_zero), Real.rpow_one]

/-- Departure from the printed proof (erratum E-4.27-S6), item 9: **`S_k = −∫ ∇Ψ_k · S(T_k, ·)e`** in coordinates,
`−Σ_i Σ_j e_j ∫ ∂_iΨ S(T, ·)_{ij}` (gap §3 item 9). The printed Step 6 has
`S_k = Σ_j ∫ η_k ∂_jG J₁^{(δ₂)}(T_k, x, e, e_j)` instead. -/
def p427Sk {Λ : ℝ} (Jδ : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ) (abar : Mat d)
    (Ψ : Vec d → ℝ) (T : ℝ) (e : Vec d) (a : CoefficientField d Λ) : ℝ :=
  -∑ i, ∑ j, e j * ∫ x, coordinateDerivative i Ψ x * p427LocalS Jδ abar a x T i j

/-- The geometry of item 9: a point at distance `< ρ2^{-m}` from a point `x` with
`ρ²a ≤ |Q⁻¹x|² < ρ²b` lies in `Ã_k` (`ρ = r2^k`), when `|Q⁻¹v| ≤ |v|`,
`(1/8 + 2^{-m})² ≤ a` and `b ≤ (2 − 2^{-m})²`. -/
theorem mem_adaptedAnnulus_l369 {Q : Mat 2}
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

/-- Departure from the printed proof (erratum E-4.27-S6), item 9: **`S_k` is `F(Ã_k)`-measurable** (the printed
"`S_k` is `F(Ã_k)`-measurable", p. 187). For the potential `Ψ_k` of a smooth profile
vanishing on `(-∞, a)` and `[b, ∞)` at the scale `ρ = r2^k`, `∂_iΨ_k ≠ 0` only where
`ρ²a ≤ |Q⁻¹x|² < ρ²b`; with `(1/8 + 2^{-m})² ≤ a`, `b ≤ (2 − 2^{-m})²` and `|Q⁻¹v| ≤ |v|`
(`ā ≥ I`), the ball `B_{T_k^{(1+δ)/2}}(x) = B_{ρ2^{-m}}(x)` of such `x` lies in `Ã_k`
(`p427AdaptedAnnulus`). The joint clause of `p427_step6_localization` with `U = {∂_iΨ_k ≠ 0}`,
`V = Ã_k` and `p427_measurable_integral_mul_of_joint` give the claim. Here `m` need not depend
on `Λ` (the draft's `m(Λ)`), since `ā ≥ I` by the homogenized bounds gives `|Q⁻¹v| ≤ |v|`; for
the printed partition (supports in `[1/4, 4]` up to the overlap) `m ≥ 3` suffices. -/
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

/-! ## Item 9: the weight `∂_iΨ_k` of Lemma A.4 -/

/-- Departure from the printed proof (erratum E-4.27-S6), item 9: the weight `∂_iΨ_ρ` of Lemma A.4, for the
potential `Ψ_ρ` of the profile `η̂(v/ρ²)` (as in `p427_step5_psi`): `|∂_iΨ_ρ| ≤ L ρ⁻¹`
(`Ψ_ρ = |det Q|⁻¹Ψ₁(ρ⁻¹Q⁻¹·)`, `p427Psi_scale_eq`), `∂_iΨ_ρ` vanishes off `B_{κρ}`, and
`∫|∂_iΨ_ρ| ≤ 4κ²L ρ` (the printed `∫_{A_k}|∇G| ≤ C r2^k` of Step 6). -/
theorem p427_coordinateDerivative_psi_bounds {η : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0) (h1 : ∀ v, b ≤ v → η v = 0) (K : ℝ) :
    ∃ L κ : ℝ, 0 < L ∧ 0 < κ ∧ ∀ (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
      (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
      ∀ ρ : ℝ, 0 < ρ → ∀ i : Fin 2,
        (∀ z, |coordinateDerivative i (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) z| ≤
          L * ρ⁻¹) ∧
        (∀ z, coordinateDerivative i (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) z ≠ 0 →
          z ∈ ball (0 : Vec 2) (κ * ρ)) ∧
        Integrable (coordinateDerivative i (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b))) ∧
        ∫ x, |coordinateDerivative i (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x| ≤
          4 * κ ^ 2 * L * ρ := by
  have hT := isSpatialTest_p427Psi (Q := (1 : Mat 2)) (by simp) ha hη h0 h1
  obtain ⟨B, hB⟩ := ((contDiff_infty.mp hT.1 1).continuous_iteratedFDeriv le_rfl
    ).bounded_above_of_compact_support (hT.2.1.iteratedFDeriv 1)
  set κ : ℝ := |K| * Real.sqrt b + 1 with hκ
  have hκ0 : 0 < κ := by positivity
  set L : ℝ := (max B 0 + 1) * (|K| + 1) with hL
  have hL0 : 0 < L := by positivity
  refine ⟨L, κ, hL0, hκ0, ?_⟩
  intro Q hQ hQ1 hQK hQiK ρ hρ i
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hηρs : ContDiff ℝ ∞ fun v => η (v / ρ ^ 2) := hη.comp (contDiff_id.div_const _)
  have h0ρ : ∀ v, v < ρ ^ 2 * a → η (v / ρ ^ 2) = 0 := fun v hv =>
    h0 _ (by rw [div_lt_iff₀ hρ2]; linarith)
  have hΨ := isSpatialTest_p427Psi hQ (by positivity : 0 < ρ ^ 2 * a) hηρs h0ρ
    (fun v (hv : ρ ^ 2 * b ≤ v) => h1 _ (by rw [le_div_iff₀ hρ2]; linarith))
  have hχs : ContDiff ℝ ∞ (coordinateDerivative i
      (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b))) :=
    (hΨ.1.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  have hχc : HasCompactSupport (coordinateDerivative i
      (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b))) :=
    hΨ.2.1.fderiv_apply (𝕜 := ℝ) (unitVector i)
  have hχi : Integrable (coordinateDerivative i
      (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b))) :=
    hχs.continuous.integrable_of_hasCompactSupport hχc
  -- the pointwise bound `|∂_iΨ_ρ| ≤ L ρ⁻¹`
  obtain ⟨A, hA⟩ : ∃ A : Mat 2, A = ρ⁻¹ • Q⁻¹ := ⟨_, rfl⟩
  have he : p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b) =
      fun y => |Q.det|⁻¹ • p427Psi 1 η b (A *ᵥ y) :=
    funext fun y => by rw [p427Psi_scale_eq Q η b hρ y, smul_eq_mul, hA]
  have hg : ContDiff ℝ ∞ fun y => p427Psi 1 η b (A *ᵥ y) :=
    hT.1.comp (p427MulVecCLM A).contDiff
  have hAn : ‖p427MulVecCLM A‖ ≤ ρ⁻¹ * (|K| + 1) := by
    have hs : p427MulVecCLM A = ρ⁻¹ • p427MulVecCLM Q⁻¹ := by
      ext x
      simp [hA, p427MulVecCLM_apply, Matrix.smul_mulVec]
    rw [hs, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left (hQiK.trans ((le_abs_self K).trans (by linarith)))
      (by positivity)
  have hpt : ∀ z, |coordinateDerivative i
      (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) z| ≤ L * ρ⁻¹ := fun z => by
    have hop : |coordinateDerivative i (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) z| ≤
        ‖fderiv ℝ (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) z‖ := by
      have h := (fderiv ℝ (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) z).le_opNorm
        (unitVector i)
      have hu : ‖(unitVector i : Vec 2)‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
        by_cases hji : j = i <;> simp [unitVector, hji]
      rw [← Real.norm_eq_abs]
      exact h.trans (mul_le_of_le_one_right (norm_nonneg _) hu)
    refine hop.trans ?_
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), he, iteratedFDeriv_const_smul_apply'
      (contDiff_infty.mp hg 1).contDiffAt, norm_smul, Real.norm_eq_abs, abs_inv, abs_abs]
    have h3 := norm_iteratedFDeriv_comp_mulVec_le A hT.1 1 z
    rw [pow_one] at h3
    have hBz : ‖iteratedFDeriv ℝ 1 (p427Psi 1 η b) (A *ᵥ z)‖ ≤ max B 0 + 1 :=
      (hB _).trans ((le_max_left _ _).trans (by linarith))
    have hD : |Q.det|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ1
    have hD0 : 0 ≤ |Q.det|⁻¹ := by positivity
    have h4 : ‖iteratedFDeriv ℝ 1 (fun y => p427Psi 1 η b (A *ᵥ y)) z‖ ≤ L * ρ⁻¹ := by
      refine h3.trans ((mul_le_mul hBz hAn (norm_nonneg _) (by positivity)).trans
        (le_of_eq ?_))
      rw [hL]; ring
    calc |Q.det|⁻¹ * ‖iteratedFDeriv ℝ 1 (fun y => p427Psi 1 η b (A *ᵥ y)) z‖
        ≤ 1 * (L * ρ⁻¹) := mul_le_mul hD h4 (norm_nonneg _) zero_le_one
      _ = L * ρ⁻¹ := one_mul _
  -- the support in `B_{κρ}`
  have hsupp : ∀ z, coordinateDerivative i (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) z ≠ 0 →
      z ∈ ball (0 : Vec 2) (κ * ρ) := fun z hz => by
    rw [coordinateDerivative_p427Psi_eq Q (by positivity : 0 < ρ ^ 2 * a) hηρs h0ρ] at hz
    have hc : η (p427Quad Q z / ρ ^ 2) ≠ 0 := left_ne_zero_of_mul hz
    have hzq : p427Quad Q z ≤ ρ ^ 2 * b := by
      by_contra hlt
      exact hc (h1 _ (by rw [le_div_iff₀ hρ2]; linarith [not_le.mp hlt]))
    have hzQ : z = Q *ᵥ (Q⁻¹ *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Q hQ, Matrix.one_mulVec]
    have hn : euclideanNorm (Q⁻¹ *ᵥ z) ≤ ρ * Real.sqrt b := by
      unfold euclideanNorm
      calc Real.sqrt (euclideanSq (Q⁻¹ *ᵥ z)) ≤ Real.sqrt (ρ ^ 2 * b) := Real.sqrt_le_sqrt hzq
        _ = ρ * Real.sqrt b := by rw [Real.sqrt_mul hρ2.le, Real.sqrt_sq hρ.le]
    have hn0 := BaseExponent.euclideanNorm_nonneg (Q⁻¹ *ᵥ z)
    show euclideanNorm (z - 0) < κ * ρ
    rw [sub_zero, hzQ]
    calc euclideanNorm (Q *ᵥ (Q⁻¹ *ᵥ z)) ≤ K * euclideanNorm (Q⁻¹ *ᵥ z) := hQK _
      _ ≤ |K| * (ρ * Real.sqrt b) :=
          (mul_le_mul_of_nonneg_right (le_abs_self K) hn0).trans
            (mul_le_mul_of_nonneg_left hn (abs_nonneg K))
      _ < κ * ρ := by rw [hκ]; nlinarith [Real.sqrt_nonneg b, abs_nonneg K]
  refine ⟨hpt, hsupp, hχi, ?_⟩
  -- `∫|∂_iΨ_ρ| ≤ L ρ⁻¹ |B_{κρ}| ≤ 4κ²L ρ`
  have hvol : volume.real (ball (0 : Vec 2) (κ * ρ)) ≤ 4 * κ ^ 2 * ρ ^ 2 := by
    have hle := measureReal_mono (μ := volume) (ball_subset_closedBall (0 : Vec 2) (κ * ρ))
      measure_closedBall_lt_top.ne
    refine hle.trans (le_of_eq ?_)
    rw [measureReal_def, Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  have hfin : volume (ball (0 : Vec 2) (κ * ρ)) < ⊤ :=
    (measure_mono (ball_subset_closedBall (0 : Vec 2) (κ * ρ))).trans_lt measure_closedBall_lt_top
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0 : Vec 2) (κ * ρ))
    fun z hz => by
      by_contra hne
      exact hz (hsupp z fun h0' => hne (by rw [h0', abs_zero]))]
  have hI := norm_setIntegral_le_of_norm_le_const (f := fun z => |coordinateDerivative i
    (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) z|) hfin
    (fun z _ => by rw [Real.norm_eq_abs, abs_abs]; exact hpt z)
  have hρρ : L * ρ⁻¹ * (4 * κ ^ 2 * ρ ^ 2) = 4 * κ ^ 2 * L * ρ := by field_simp
  calc (∫ z in ball (0 : Vec 2) (κ * ρ), |coordinateDerivative i
        (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) z|)
      ≤ ‖∫ z in ball (0 : Vec 2) (κ * ρ), |coordinateDerivative i
        (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) z|‖ := Real.le_norm_self _
    _ ≤ L * ρ⁻¹ * volume.real (ball (0 : Vec 2) (κ * ρ)) := hI
    _ ≤ L * ρ⁻¹ * (4 * κ ^ 2 * ρ ^ 2) := mul_le_mul_of_nonneg_left hvol (by positivity)
    _ = 4 * κ ^ 2 * L * ρ := hρρ

/-- Departure from the printed proof (erratum E-4.27-S6), item 9, Lemma A.4 at the weight `∂_lΨ_ρ` against the
entry `(i, j)`, the index `l` free (for the weight `(Jā)∇Ψ` of (6.16)): with `δ`, `C` and
`J₁^{(δ)}` of `p427_step6_pointwise` and `L`, `κ` of `p427_coordinateDerivative_psi_bounds`, for
`T ≥ 1` the products `∂_lΨ_ρ 𝕏_{ij}(·, √T)` and `∂_lΨ_ρ S(T, ·)_{ij}` are almost surely integrable
and `|∫ ∂_lΨ_ρ 𝕏_{ij} − ∫ ∂_lΨ_ρ S(T, ·)_{ij}| = O_s(C T^{-(1+3δ/2)/2} · 4κ²Lρ)`
(`p427_aeOsBound_integral_mul_sub`; `|𝕏_{ij}| = 2|Φ ∗ Ξ_{e_j/2}| = O_s(C)` by (4.3),
`p427_xi_heat_large_l267`). `p427_step6_integral_sub` is the case `l = i`. -/
theorem p427_step6_integral_sub_index {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2)
    {η : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0)
    (h1 : ∀ v, b ≤ v → η v = 0) (K : ℝ) :
    ∃ δ C L κ : ℝ, 0 < δ ∧ 1 + 2 * δ ≤ 2 / s ∧ 0 < C ∧ 0 < L ∧ 0 < κ ∧
      ∃ Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ,
      (∀ (abar : Mat 2) (T : ℝ), 0 ≤ T → ∀ (U V : Set (Vec 2)), MeasurableSet U →
        (∀ x ∈ U, ball x (T ^ ((1 + δ) / 2)) ⊆ V) → ∀ i j : Fin 2,
        @Measurable (CoefficientField 2 Λ × Vec 2) ℝ
          (@Prod.instMeasurableSpace _ _ (localSigma V) _) _
          (fun w => U.indicator (fun x => p427LocalS Jδ abar w.1 x T i j) w.2)) ∧
      ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (S : HomogenizationData P)
        (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
        (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
        ∀ ρ : ℝ, 0 < ρ → ∀ T : ℝ, 1 ≤ T → ∀ l i j : Fin 2,
        (∀ᵐ w ∂P,
          Integrable (fun x => coordinateDerivative l
            (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x *
              p427XiAvg S.doubleHalf w x (Real.sqrt T) i j) ∧
          Integrable (fun x => coordinateDerivative l
            (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x *
              p427LocalS Jδ S.homogenized w x T i j)) ∧
        AEOsBound P (fun w => |(∫ x, coordinateDerivative l
            (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x *
              p427XiAvg S.doubleHalf w x (Real.sqrt T) i j) -
          ∫ x, coordinateDerivative l (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x *
            p427LocalS Jδ S.homogenized w x T i j|) s
          (C * T ^ (-(1 + 3 * δ / 2) / 2) * (4 * κ ^ 2 * L * ρ)) := by
  obtain ⟨δ, C, hδ, hδs, hC, Jδ, hpt, hjoint⟩ := p427_step6_pointwise hΛ hs1 hs2
  obtain ⟨Cx, hCx, hXin⟩ :=
    p427_xi_heat_large_l267 (d := 2) le_rfl hΛ (by linarith : (0 : ℝ) < s) hs2
  obtain ⟨L, κ, hL, hκ, hw⟩ := p427_coordinateDerivative_psi_bounds ha hη h0 h1 K
  refine ⟨δ, C, L, κ, hδ, hδs, hC, hL, hκ, Jδ, hjoint, ?_⟩
  intro P hP S Q hQ hQ1 hQK hQiK ρ hρ T hT l i j
  have := hP.1
  obtain ⟨-, -, hgi, hgM⟩ := hw Q hQ hQ1 hQK hQiK ρ hρ l
  have hgm : Measurable (coordinateDerivative l
      (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b))) :=
    measurable_fderiv_apply_const ℝ _ (unitVector l)
  have hr1 : 1 ≤ Real.sqrt T := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hT
  have hr0 : 0 < Real.sqrt T := by linarith
  have hT0 : 0 < T := by linarith
  have hHm : Measurable (Function.uncurry fun (x : Vec 2) (w : CoefficientField 2 Λ) =>
      p427LocalS Jδ S.homogenized w x T i j) :=
    p427_measurable_localS_uncurry (hjoint S.homogenized T hT0.le Set.univ Set.univ
      MeasurableSet.univ (fun _ _ => Set.subset_univ _) i j)
  have hF : ∀ x, AEOsBound P (fun w => |p427XiAvg S.doubleHalf w x (Real.sqrt T) i j|) s
      (2 * (Cx * Real.sqrt T ^ (-((2 : ℕ) : ℝ) / 2))) := fun x => by
    have hpt2 : ∀ w y, heatKernel x (Real.sqrt T) y * p427Xi S.doubleHalf w (unitVector j) y i =
        2 * (heatKernel x (Real.sqrt T) y *
          p427Xi S w ((1 / 2 : ℝ) • unitVector j) y i) := fun w y => by
      rw [p427Xi_doubleHalf]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have e : (fun w => |p427XiAvg S.doubleHalf w x (Real.sqrt T) i j|) = fun w =>
        2 * |∫ y, heatKernel x (Real.sqrt T) y *
          p427Xi S w ((1 / 2 : ℝ) • unitVector j) y i| := by
      funext w
      simp only [p427XiAvg, hpt2, integral_const_mul, abs_mul, abs_two]
    rw [e]
    exact (hXin P hP S _ (euclideanNorm_half_smul_unitVector_lt_one j) i x _ hr1).const_mul
      two_pos
  have hθF : 0 < 2 * (Cx * Real.sqrt T ^ (-((2 : ℕ) : ℝ) / 2)) := by
    have := Real.rpow_pos_of_pos hr0 (-((2 : ℕ) : ℝ) / 2)
    positivity
  have hθ : 0 < C * T ^ (-(1 + 3 * δ / 2) / 2) := by
    have := Real.rpow_pos_of_pos hT0 (-(1 + 3 * δ / 2) / 2)
    positivity
  have hM : 0 < 4 * κ ^ 2 * L * ρ := by positivity
  exact p427_aeOsBound_integral_mul_sub hgm hgi hM hgM
    (p427_measurable_xiAvg_uncurry S.doubleHalf (Real.sqrt T) i j) hHm hs1 hθ hθF hF
    fun x => (hpt P hP S x T hT i j).2

/-- Departure from the printed proof (erratum E-4.27-S6), item 9, Lemma A.4 at the weight `∂_iΨ_ρ`: with `δ`, `C`
and `J₁^{(δ)}` of `p427_step6_pointwise` and `L`, `κ` of `p427_coordinateDerivative_psi_bounds`,
for `T ≥ 1` the products `∂_iΨ_ρ 𝕏_{ij}(·, √T)` and `∂_iΨ_ρ S(T, ·)_{ij}` are almost surely
integrable and `|∫ ∂_iΨ_ρ 𝕏_{ij} − ∫ ∂_iΨ_ρ S(T, ·)_{ij}| = O_s(C T^{-(1+3δ/2)/2} · 4κ²Lρ)`
(`p427_aeOsBound_integral_mul_sub`; `|𝕏_{ij}| = 2|Φ ∗ Ξ_{e_j/2}| = O_s(C)` by (4.3),
`p427_xi_heat_large_l267`). -/
theorem p427_step6_integral_sub {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2)
    {η : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0)
    (h1 : ∀ v, b ≤ v → η v = 0) (K : ℝ) :
    ∃ δ C L κ : ℝ, 0 < δ ∧ 1 + 2 * δ ≤ 2 / s ∧ 0 < C ∧ 0 < L ∧ 0 < κ ∧
      ∃ Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ,
      (∀ (abar : Mat 2) (T : ℝ), 0 ≤ T → ∀ (U V : Set (Vec 2)), MeasurableSet U →
        (∀ x ∈ U, ball x (T ^ ((1 + δ) / 2)) ⊆ V) → ∀ i j : Fin 2,
        @Measurable (CoefficientField 2 Λ × Vec 2) ℝ
          (@Prod.instMeasurableSpace _ _ (localSigma V) _) _
          (fun w => U.indicator (fun x => p427LocalS Jδ abar w.1 x T i j) w.2)) ∧
      ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (S : HomogenizationData P)
        (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
        (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
        ∀ ρ : ℝ, 0 < ρ → ∀ T : ℝ, 1 ≤ T → ∀ i j : Fin 2,
        (∀ᵐ w ∂P,
          Integrable (fun x => coordinateDerivative i
            (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x *
              p427XiAvg S.doubleHalf w x (Real.sqrt T) i j) ∧
          Integrable (fun x => coordinateDerivative i
            (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x *
              p427LocalS Jδ S.homogenized w x T i j)) ∧
        AEOsBound P (fun w => |(∫ x, coordinateDerivative i
            (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x *
              p427XiAvg S.doubleHalf w x (Real.sqrt T) i j) -
          ∫ x, coordinateDerivative i (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x *
            p427LocalS Jδ S.homogenized w x T i j|) s
          (C * T ^ (-(1 + 3 * δ / 2) / 2) * (4 * κ ^ 2 * L * ρ)) := by
  obtain ⟨δ, C, L, κ, hδ, hδs, hC, hL, hκ, Jδ, hjoint, h⟩ :=
    p427_step6_integral_sub_index hΛ hs1 hs2 ha hη h0 h1 K
  exact ⟨δ, C, L, κ, hδ, hδs, hC, hL, hκ, Jδ, hjoint,
    fun P hP S Q hQ hQ1 hQK hQiK ρ hρ T hT i j => h P hP S Q hQ hQ1 hQK hQiK ρ hρ T hT i i j⟩

/-- Departure from the printed proof (erratum E-4.27-S6), item 9: for `|e| ≤ 1`, `T ≥ 1` and a bounded
measurable `g` vanishing off a ball, almost surely
`∫ Ξ_{e,i} Φ(T) ∗ g = Σ_j e_j ∫ g 𝕏_{ij}(·, √T)` (the symmetry of the heat semigroup,
`integral_mul_heatSmooth_comm_l267`, and `Ξ_e = Σ_j e_j Ξ_{e_j}`,
`p427_ae_xi_doubleHalf_eq_sum`). -/
theorem p427_ae_integral_xi_heatSmooth_eq {Λ : ℝ} (hΛ : 1 < Λ)
    {P : Measure (CoefficientField 2 Λ)} (hP : LawHypotheses P) (S : HomogenizationData P)
    {e : Vec 2} (he : euclideanNorm e ≤ 1) {T : ℝ} (hT : 1 ≤ T) {g : Vec 2 → ℝ}
    (hg : Measurable g) {M ρ : ℝ} (hM : ∀ z, |g z| ≤ M) (hsupp : ∀ z, g z ≠ 0 → ‖z‖ ≤ ρ)
    (i : Fin 2) :
    ∀ᵐ w ∂P, ∫ x, p427Xi S.doubleHalf w e x i * heatSmooth T g x =
      ∑ j, e j * ∫ x, g x * p427XiAvg S.doubleHalf w x (Real.sqrt T) i j := by
  have hT0 : 0 < T := by linarith
  have hver : ∀ (f : Vec 2) (w : CoefficientField 2 Λ), ∀ᵐ x ∂(volume : Measure (Vec 2)),
      p427Xi S.doubleHalf w f x i = 2 * p427XiVersion S w ((1 / 2 : ℝ) • f) x i := fun f w => by
    filter_upwards [ae_p427XiVersion_eq S w ((1 / 2 : ℝ) • f)] with x hx
    rw [p427Xi_doubleHalf, hx]
    simp only [Pi.smul_apply, smul_eq_mul]
  have hFm : ∀ (f : Vec 2) (w : CoefficientField 2 Λ),
      AEStronglyMeasurable (fun x => p427Xi S.doubleHalf w f x i) volume := fun f w => by
    have hm : Measurable fun x => 2 * p427XiVersion S w ((1 / 2 : ℝ) • f) x i :=
      measurable_const.mul (measurable_p427XiVersion S ((1 / 2 : ℝ) • f) i).of_uncurry_left
    exact hm.aestronglyMeasurable.congr ((hver f w).mono fun x hx => hx.symm)
  have hint : ∀ f : Vec 2, euclideanNorm f ≤ 1 → ∀ᵐ w ∂P,
      Integrable fun x => p427Xi S.doubleHalf w f x i * Real.exp (-(‖x‖ ^ 2) / (16 * T)) :=
    fun f hf => by
      have hf2 : euclideanNorm ((1 / 2 : ℝ) • f) < 1 := by
        rw [euclideanNorm_smul_eq_abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      filter_upwards [ae_integrable_p427XiVersion_mul_exp_l267 hΛ P hP S _ hf2 i hT] with w hw
      refine (hw.const_mul 2).congr ?_
      filter_upwards [hver f w] with x hx
      rw [hx]
      ring
  filter_upwards [hint e he, ae_all_iff.2 fun j : Fin 2 =>
      hint (unitVector j) (euclideanNorm_unitVector_eq_one j).le,
    p427_ae_xi_doubleHalf_eq_sum le_rfl hΛ hP S e] with w hwe hwj hsum
  have hI : ∀ j : Fin 2, Integrable fun x =>
      e j * (p427Xi S.doubleHalf w (unitVector j) x i * heatSmooth T g x) := fun j =>
    (integrable_mul_heatSmooth_l267 (hFm _ w) (hwj j) hg hM hsupp hT0 le_rfl).const_mul _
  have h1 : ∫ x, p427Xi S.doubleHalf w e x i * heatSmooth T g x =
      ∫ x, ∑ j, e j * (p427Xi S.doubleHalf w (unitVector j) x i * heatSmooth T g x) := by
    refine integral_congr_ae ?_
    filter_upwards [hsum] with x hx
    rw [hx, Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1, integral_finsetSum _ fun j _ => hI j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_mul_heatSmooth_comm_l267 (hFm _ w) (hwj j) hg hM hsupp hT0
    le_rfl]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [p427XiAvg]
  rw [heatSmooth_eq_integral_heatKernel hT0]

/-- Departure from the printed proof (erratum E-4.27-S6), item 9, (4.163^ā) at a time `T ≥ 1`: with `δ` and
`J₁^{(δ)}` of `p427_step6_pointwise`, for `|e| ≤ 1`,
`|S_k − Y_k| = O_s(C T^{1/2} ρ⁻¹ + C T^{-(1+3δ/2)/2} ρ)`, where `S_k = −∫ ∇Ψ_ρ · S(T, ·)e`
(`p427Sk`) and `Y_k = −∫ ∇Ψ_ρ · Ξ_e` is the commutator form of the `k`-th term (item 4). The
two terms are Step 5 (`p427_step5_psi`) and Lemma A.4 (`p427_step6_integral_sub`), joined by
the heat symmetry `p427_ae_integral_xi_heatSmooth_eq`. -/
theorem p427_step6_sk_time {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2)
    {η : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0)
    (h1 : ∀ v, b ≤ v → η v = 0) (K : ℝ) :
    ∃ δ C : ℝ, 0 < δ ∧ 1 + 2 * δ ≤ 2 / s ∧ 0 < C ∧
      ∃ Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ,
      (∀ (abar : Mat 2) (T : ℝ), 0 ≤ T → ∀ (U V : Set (Vec 2)), MeasurableSet U →
        (∀ x ∈ U, ball x (T ^ ((1 + δ) / 2)) ⊆ V) → ∀ i j : Fin 2,
        @Measurable (CoefficientField 2 Λ × Vec 2) ℝ
          (@Prod.instMeasurableSpace _ _ (localSigma V) _) _
          (fun w => U.indicator (fun x => p427LocalS Jδ abar w.1 x T i j) w.2)) ∧
      ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (S : HomogenizationData P)
        (e : Vec 2), euclideanNorm e ≤ 1 → ∀ (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
        (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
        ∀ ρ : ℝ, 0 < ρ → ∀ T : ℝ, 1 ≤ T →
        AEOsBound P (fun w => |p427Sk Jδ S.homogenized
            (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) T e w -
          -∑ i, ∫ x, p427Xi S.doubleHalf w e x i *
            coordinateDerivative i (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x|) s
          (C * (T ^ (1 / 2 : ℝ) * ρ⁻¹) + C * (T ^ (-(1 + 3 * δ / 2) / 2) * ρ)) := by
  obtain ⟨δ, Cp, L, κ, hδ, hδs, hCp, hL, hκ, Jδ, hjoint, hA⟩ :=
    p427_step6_integral_sub hΛ hs1 hs2 ha hη h0 h1 K
  obtain ⟨C5, hC5, h5⟩ := p427_step5_psi hΛ (by linarith : (0 : ℝ) < s) hs2 ha hη h0 h1 K
  obtain ⟨L', κ', -, -, hw⟩ := p427_coordinateDerivative_psi_bounds ha hη h0 h1 K
  set C : ℝ := 2 * C5 + 16 * Cp * κ ^ 2 * L with hC
  refine ⟨δ, C, hδ, hδs, by positivity, Jδ, hjoint, ?_⟩
  intro P hP S e he Q hQ hQ1 hQK hQiK ρ hρ T hT
  have := hP.1
  have hT0 : 0 < T := by linarith
  set Ψ := p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b) with hΨ
  set X : Fin 2 → Fin 2 → CoefficientField 2 Λ → ℝ := fun i j w =>
    ∫ x, coordinateDerivative i Ψ x * p427XiAvg S.doubleHalf w x (Real.sqrt T) i j with hX
  set H : Fin 2 → Fin 2 → CoefficientField 2 Λ → ℝ := fun i j w =>
    ∫ x, coordinateDerivative i Ψ x * p427LocalS Jδ S.homogenized w x T i j with hH
  set Y : Fin 2 → CoefficientField 2 Λ → ℝ := fun i w =>
    ∫ x, p427Xi S.doubleHalf w e x i * coordinateDerivative i Ψ x with hY
  set Yh : Fin 2 → CoefficientField 2 Λ → ℝ := fun i w =>
    ∫ x, p427Xi S.doubleHalf w e x i * heatSmooth T (coordinateDerivative i Ψ) x with hYh
  have hgm : ∀ i : Fin 2, Measurable (coordinateDerivative i Ψ) := fun i =>
    measurable_fderiv_apply_const ℝ _ _
  -- the heat symmetry
  have hid : ∀ᵐ w ∂P, ∀ i, Yh i w = ∑ j, e j * X i j w := by
    refine ae_all_iff.2 fun i => ?_
    obtain ⟨hpt, hsupp, -, -⟩ := hw Q hQ hQ1 hQK hQiK ρ hρ i
    refine p427_ae_integral_xi_heatSmooth_eq hΛ hP S he hT (hgm i) hpt (ρ := κ' * ρ)
      (fun z hz => ?_) i
    have h' : euclideanNorm (z - 0) < κ' * ρ := hsupp z hz
    rw [sub_zero] at h'
    exact (norm_le_euclideanNorm z).trans h'.le
  -- the pointwise domination
  have hle : ∀ᵐ w ∂P, |(-∑ i, ∑ j, e j * H i j w) - -∑ i, Y i w| ≤
      ∑ i, |Y i w - Yh i w| + ∑ i, ∑ j, |X i j w - H i j w| := by
    filter_upwards [hid] with w hw
    have hb : ∀ (j : Fin 2) (B : ℝ), -|B| ≤ e j * B ∧ e j * B ≤ |B| := fun j B => by
      have hej : |e j| ≤ 1 := (abs_apply_le_euclideanNorm e j).trans he
      have h2 : |e j * B| ≤ |B| := by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hej
      exact abs_le.1 h2
    simp only [Fin.sum_univ_two, hw]
    have h00 := hb 0 (X 0 0 w - H 0 0 w)
    have h01 := hb 1 (X 0 1 w - H 0 1 w)
    have h10 := hb 0 (X 1 0 w - H 1 0 w)
    have h11 := hb 1 (X 1 1 w - H 1 1 w)
    have hA0 := abs_le.1 (le_refl |Y 0 w - (e 0 * X 0 0 w + e 1 * X 0 1 w)|)
    have hA1 := abs_le.1 (le_refl |Y 1 w - (e 0 * X 1 0 w + e 1 * X 1 1 w)|)
    rw [abs_le]
    constructor
    · nlinarith [h00.1, h01.1, h10.1, h11.1, hA0.1, hA1.1]
    · nlinarith [h00.2, h01.2, h10.2, h11.2, hA0.2, hA1.2]
  -- the `O_s` bound of the domination
  have hZ : AEOsBound P (fun w => ∑ i, |Y i w - Yh i w| + ∑ i, ∑ j, |X i j w - H i j w|) s
      ((∑ _i : Fin 2, C5 * T ^ (1 / 2 : ℝ) * ρ⁻¹) +
        ∑ _i : Fin 2, ∑ _j : Fin 2, Cp * T ^ (-(1 + 3 * δ / 2) / 2) * (4 * κ ^ 2 * L * ρ)) :=
    (aeOsBound_finset_sum Finset.univ Finset.univ_nonempty hs1 fun i _ =>
      h5 P hP S e he i i T hT Q hQ hQ1 hQK hQiK ρ hρ).add
    (aeOsBound_finset_sum Finset.univ Finset.univ_nonempty hs1 fun i _ =>
      aeOsBound_finset_sum Finset.univ Finset.univ_nonempty hs1 fun j _ =>
        (hA P hP S Q hQ hQ1 hQK hQiK ρ hρ T hT i j).2) hs1
  -- measurability
  have hHm : ∀ i j, Measurable (H i j) := fun i j => by
    have hm := p427_measurable_localS_uncurry (hjoint S.homogenized T hT0.le Set.univ Set.univ
      MeasurableSet.univ (fun _ _ => Set.subset_univ _) i j)
    exact (((hgm i).comp measurable_snd).mul (hm.comp measurable_swap)).stronglyMeasurable
      |>.integral_prod_right' |>.measurable
  have hYm : ∀ i, Measurable (Y i) := fun i => by
    have hver : ∀ w, ∀ᵐ x ∂(volume : Measure (Vec 2)),
        p427Xi S.doubleHalf w e x i * coordinateDerivative i Ψ x =
          2 * p427XiVersion S w ((1 / 2 : ℝ) • e) x i * coordinateDerivative i Ψ x := fun w => by
      filter_upwards [ae_p427XiVersion_eq S w ((1 / 2 : ℝ) • e)] with x hx
      rw [p427Xi_doubleHalf, hx]
      simp only [Pi.smul_apply, smul_eq_mul]
    have e1 : Y i = fun w => ∫ x, 2 * p427XiVersion S w ((1 / 2 : ℝ) • e) x i *
        coordinateDerivative i Ψ x := funext fun w => integral_congr_ae (hver w)
    rw [e1]
    exact ((measurable_const.mul (measurable_p427XiVersion S ((1 / 2 : ℝ) • e) i)).mul
      ((hgm i).comp measurable_snd)).stronglyMeasurable |>.integral_prod_right' |>.measurable
  have hm : Measurable fun w => |(-∑ i, ∑ j, e j * H i j w) - -∑ i, Y i w| := by
    simp only [Fin.sum_univ_two]
    exact ((((((hHm 0 0).const_mul _).add ((hHm 0 1).const_mul _)).add
      (((hHm 1 0).const_mul _).add ((hHm 1 1).const_mul _))).neg).sub
      (((hYm 0).add (hYm 1)).neg)).abs
  refine (hZ.of_le_ae hm.aemeasurable hle).mono_scale ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hX0 : 0 ≤ T ^ (1 / 2 : ℝ) * ρ⁻¹ := by
    have := Real.rpow_nonneg hT0.le (1 / 2 : ℝ)
    positivity
  have hY0 : 0 ≤ T ^ (-(1 + 3 * δ / 2) / 2) * ρ := by
    have := Real.rpow_nonneg hT0.le (-(1 + 3 * δ / 2) / 2)
    positivity
  have hk : 0 ≤ 16 * Cp * κ ^ 2 * L := by positivity
  rw [hC]
  push_cast
  nlinarith [mul_nonneg hk hX0, mul_nonneg hC5.le hY0]

/-- Departure from the printed proof (erratum E-4.27-S6), item 9, **(4.163^ā)**: at the time `T_k` of
`p427StepTime` and every scale `ρ ≥ 2^m` (`ρ = r2^k`), `|S_k − Y_k| = O_s(C ρ^{-δ₅})` with
`δ₅ = (δ/2)/(1+δ)` for `|e| ≤ 1` (`p427_step6_sk_time`: `T_k^{1/2} ρ⁻¹ ≤ ρ^{-δ/(1+δ)}` and
`T_k^{-(1+3δ/2)/2} ρ = 2^{m(1+3δ/2)/(1+δ)} ρ^{-δ₅}`). -/
theorem p427_step6_sk {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2)
    {η : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0)
    (h1 : ∀ v, b ≤ v → η v = 0) (K : ℝ) (m : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 1 + 2 * δ ≤ 2 / s ∧ 0 < C ∧
      ∃ Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ,
      (∀ (abar : Mat 2) (T : ℝ), 0 ≤ T → ∀ (U V : Set (Vec 2)), MeasurableSet U →
        (∀ x ∈ U, ball x (T ^ ((1 + δ) / 2)) ⊆ V) → ∀ i j : Fin 2,
        @Measurable (CoefficientField 2 Λ × Vec 2) ℝ
          (@Prod.instMeasurableSpace _ _ (localSigma V) _) _
          (fun w => U.indicator (fun x => p427LocalS Jδ abar w.1 x T i j) w.2)) ∧
      ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (S : HomogenizationData P)
        (e : Vec 2), euclideanNorm e ≤ 1 → ∀ (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
        (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
        ∀ ρ : ℝ, 2 ^ m ≤ ρ →
        AEOsBound P (fun w => |p427Sk Jδ S.homogenized
            (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) (p427StepTime δ m ρ) e w -
          -∑ i, ∫ x, p427Xi S.doubleHalf w e x i *
            coordinateDerivative i (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x|) s
          (C * ρ ^ (-(δ / 2) / (1 + δ))) := by
  obtain ⟨δ, C, hδ, hδs, hC, Jδ, hjoint, hB⟩ := p427_step6_sk_time hΛ hs1 hs2 ha hη h0 h1 K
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

/-- Departure from the printed proof (erratum E-4.27-S6), item 9, **(4.163^ā)** for the `k`-th term itself: with
`Y_k = ∫ η_k ā∇G^ā · ∇φ_e` (the `k`-th term of (4.159) in the metric of `ā`, for the correctors
of `S.doubleHalf`), `|S_k − Y_k| = O_s(C ρ^{-δ₅})` (`p427_step6_sk`, and the commutator form
`Y_k = −∫ ∇Ψ_k · Ξ_e` almost surely, `p427_term_eq_neg_integral_xi`). -/
theorem p427_step6_sk_term {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2)
    {η : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hη : ContDiff ℝ ∞ η) (h0 : ∀ v, v < a → η v = 0)
    (h1 : ∀ v, b ≤ v → η v = 0) (K : ℝ) (m : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 1 + 2 * δ ≤ 2 / s ∧ 0 < C ∧
      ∃ Jδ : CoefficientField 2 Λ → Vec 2 → ℝ → Vec 2 → Vec 2 → ℝ,
      (∀ (abar : Mat 2) (T : ℝ), 0 ≤ T → ∀ (U V : Set (Vec 2)), MeasurableSet U →
        (∀ x ∈ U, ball x (T ^ ((1 + δ) / 2)) ⊆ V) → ∀ i j : Fin 2,
        @Measurable (CoefficientField 2 Λ × Vec 2) ℝ
          (@Prod.instMeasurableSpace _ _ (localSigma V) _) _
          (fun w => U.indicator (fun x => p427LocalS Jδ abar w.1 x T i j) w.2)) ∧
      ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ (S : HomogenizationData P)
        (e : Vec 2), euclideanNorm e ≤ 1 → ∀ (Q : Mat 2), IsUnit Q.det → 1 ≤ |Q.det| →
        (∀ v, euclideanNorm (Q *ᵥ v) ≤ K * euclideanNorm v) → ‖p427MulVecCLM Q⁻¹‖ ≤ K →
        ∀ ρ : ℝ, 2 ^ m ≤ ρ →
        AEOsBound P (fun w => |p427Sk Jδ S.homogenized
            (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) (p427StepTime δ m ρ) e w -
          ∫ x, p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
            dot (S.homogenized *ᵥ gradient (p427Green Q) x)
              ((S.doubleHalf.corrector e).grad w x)|) s
          (C * ρ ^ (-(δ / 2) / (1 + δ))) := by
  obtain ⟨δ, C, hδ, hδs, hC, Jδ, hjoint, hB⟩ := p427_step6_sk hΛ hs1 hs2 ha hη h0 h1 K m
  obtain ⟨L', κ', hL', -, hw⟩ := p427_coordinateDerivative_psi_bounds ha hη h0 h1 K
  refine ⟨δ, C, hδ, hδs, hC, Jδ, hjoint, ?_⟩
  intro P hP S e he Q hQ hQ1 hQK hQiK ρ hρm
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρm
  have hρ2 : 0 < ρ ^ 2 := by positivity
  obtain ⟨Y, hXY, hY⟩ := (hB P hP S e he Q hQ hQ1 hQK hQiK ρ hρm).exists_osBound
  refine hY.aeOsBound_of_ae_eq (Filter.EventuallyEq.trans ?_ hXY)
  have hηρs : ContDiff ℝ ∞ fun v => η (v / ρ ^ 2) := hη.comp (contDiff_id.div_const _)
  have h0ρ : ∀ v, v < ρ ^ 2 * a → η (v / ρ ^ 2) = 0 := fun v hv =>
    h0 _ (by rw [div_lt_iff₀ hρ2]; linarith)
  have h1ρ : ∀ v, ρ ^ 2 * b ≤ v → η (v / ρ ^ 2) = 0 := fun v hv =>
    h1 _ (by rw [le_div_iff₀ hρ2]; linarith)
  have hterm := p427_term_eq_neg_integral_xi S.doubleHalf e hQ
    (by positivity : 0 < ρ ^ 2 * a) hηρs h0ρ h1ρ
  have he2 : euclideanNorm ((1 / 2 : ℝ) • e) < 1 := by
    rw [euclideanNorm_smul_eq_abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  -- almost surely `Ξ_i ∂_iΨ` is integrable
  have hint : ∀ i : Fin 2, ∀ᵐ w ∂P, Integrable fun x => p427Xi S.doubleHalf w e x i *
      coordinateDerivative i (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x := fun i => by
    obtain ⟨hpt, hsupp, -, -⟩ := hw Q hQ hQ1 hQK hQiK ρ hρ0 i
    filter_upwards [ae_integrable_p427XiVersion_mul_exp_l267 hΛ P hP S _ he2 i le_rfl]
      with w hw'
    have hver : ∀ᵐ x ∂(volume : Measure (Vec 2)),
        p427Xi S.doubleHalf w e x i = 2 * p427XiVersion S w ((1 / 2 : ℝ) • e) x i := by
      filter_upwards [ae_p427XiVersion_eq S w ((1 / 2 : ℝ) • e)] with x hx
      rw [p427Xi_doubleHalf, hx]
      simp only [Pi.smul_apply, smul_eq_mul]
    have hgm : Measurable (coordinateDerivative i
        (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b))) :=
      measurable_fderiv_apply_const ℝ _ _
    have hVm : Measurable fun x => 2 * p427XiVersion S w ((1 / 2 : ℝ) • e) x i *
        coordinateDerivative i (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x :=
      (measurable_const.mul (measurable_p427XiVersion S ((1 / 2 : ℝ) • e) i).of_uncurry_left).mul
        hgm
    have hm : AEStronglyMeasurable (fun x => p427Xi S.doubleHalf w e x i *
        coordinateDerivative i (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x) volume :=
      hVm.aestronglyMeasurable.congr (hver.mono fun x hx => by simp only [hx])
    have hc0 : 0 ≤ L' * ρ⁻¹ * Real.exp ((κ' * ρ) ^ 2 / 16) := by positivity
    refine (hw'.abs.const_mul (2 * (L' * ρ⁻¹ * Real.exp ((κ' * ρ) ^ 2 / 16)))).mono' hm ?_
    filter_upwards [hver] with x hx
    rw [hx, Real.norm_eq_abs]
    have hE : 0 < Real.exp (-(‖x‖ ^ 2) / (16 * 1)) := Real.exp_pos _
    have hχ : |coordinateDerivative i (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x| ≤
        L' * ρ⁻¹ * Real.exp ((κ' * ρ) ^ 2 / 16) * Real.exp (-(‖x‖ ^ 2) / (16 * 1)) := by
      by_cases hz : coordinateDerivative i (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x = 0
      · rw [hz, abs_zero]
        positivity
      · have h' : euclideanNorm (x - 0) < κ' * ρ := hsupp x hz
        rw [sub_zero] at h'
        have hxR : ‖x‖ < κ' * ρ := (norm_le_euclideanNorm x).trans_lt h'
        have hx0 : 0 ≤ ‖x‖ := norm_nonneg x
        have h1e : 1 ≤ Real.exp ((κ' * ρ) ^ 2 / 16) * Real.exp (-(‖x‖ ^ 2) / (16 * 1)) := by
          rw [← Real.exp_add]
          exact Real.one_le_exp (by nlinarith)
        calc |coordinateDerivative i (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x|
            ≤ L' * ρ⁻¹ := hpt x
          _ = L' * ρ⁻¹ * 1 := (mul_one _).symm
          _ ≤ L' * ρ⁻¹ * (Real.exp ((κ' * ρ) ^ 2 / 16) * Real.exp (-(‖x‖ ^ 2) / (16 * 1))) :=
              mul_le_mul_of_nonneg_left h1e (by positivity)
          _ = L' * ρ⁻¹ * Real.exp ((κ' * ρ) ^ 2 / 16) * Real.exp (-(‖x‖ ^ 2) / (16 * 1)) := by
              ring
    simp only [abs_mul, abs_two, abs_of_pos hE]
    have hV := abs_nonneg (p427XiVersion S w ((1 / 2 : ℝ) • e) x i)
    nlinarith [mul_le_mul_of_nonneg_left hχ hV]
  -- the identity
  filter_upwards [hterm, hint 0, hint 1] with w hwt hi0 hi1
  have hwt' : (∫ x, p427Cutoff Q (fun v => η (v / ρ ^ 2)) x *
      dot (S.homogenized *ᵥ gradient (p427Green Q) x) ((S.doubleHalf.corrector e).grad w x)) =
      -∫ x, dot (p427Xi S.doubleHalf w e x)
        (gradient (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x) := hwt
  have hsplit : (∫ x, dot (p427Xi S.doubleHalf w e x)
      (gradient (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x)) =
      ∑ i, ∫ x, p427Xi S.doubleHalf w e x i *
        coordinateDerivative i (p427Psi Q (fun v => η (v / ρ ^ 2)) (ρ ^ 2 * b)) x := by
    rw [← integral_finsetSum _ fun i _ => by fin_cases i; exacts [hi0, hi1]]
    rfl
  show _ = _
  rw [hwt', hsplit]

end QSH
