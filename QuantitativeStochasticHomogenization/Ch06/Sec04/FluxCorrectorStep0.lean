import QuantitativeStochasticHomogenization.Ch06.Sec04.FluxCorrectorCommutatorTerm
import QuantitativeStochasticHomogenization.Ch04.Sec06.Proposition427Change
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevCorrector
import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevRescaled
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorGrowth

/-!
# (6.16) of Proposition 6.2, `d = 2`: Step 0 and the Step 2 field bound for `S_e`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 6.2, (6.16) (p. 250): "mirroring the proof of (4.7), in particular
the analysis in Sect. 4.7", with `S_e` in place of `φ_e`, under the gap erratum E-4.27-S6 as
extended to (6.16). The two places where the mirrored proof of Proposition 4.27 sees the random
field through (4.149) are written here for `s = S_{e,12}`, with (4.149) for `∇S_{e,12}`
(`fluxCorrectorRescaled_holds`) in place of (4.149) for `∇φ_e`:

* Step 0 of E-4.27-S6, the change of Gaussian at the scale `r` (`p616_flux_step0`, mirror of
  `p427_step0`): `(s ∗ Φ^ā_r)(0) − (s ∗ Φ_r)(0) = ∫ W · ∇s` and `|∫ W · ∇s| ≤ O_s(C)`;
* Step 2 for a general test field (`p616_step2_field`, mirror of `p427_step2_field`):
  `|∫ g · ∇s| = O_s(C₀ L³ N)` for every field `g` with components in `C_c^∞(B_L)` and
  `‖g_j‖_{H²(B_L)} ≤ N`.

Since (4.149) for `∇S_{e,12}` holds for every `φ` and `S : FluxCorrector φ`, these lemmas hold
for every `φ, S` (no transfer between data as in `p427_step0_forall`), and Step 0 needs no
homogenization datum. The heat calculus of `s` is `FluxCorrector.ae_heatCalculusData`.
-/

open MeasureTheory Set Filter
open scoped ContDiff Matrix

noncomputable section

namespace QSH

private theorem p616_abs_entry_le_one {U : Mat 2} (hU : U.transpose * U = 1) (i j : Fin 2) :
    |U i j| ≤ 1 := by
  have h := congrFun (congrFun hU j) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
  have hle : U i j * U i j ≤ 1 := h ▸ Finset.single_le_sum
    (f := fun k => U k j * U k j) (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
  nlinarith [abs_nonneg (U i j), abs_mul_abs_self (U i j)]

private theorem p616_summable_succ_pow_mul_exp (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ n * Real.exp (-(k : ℝ) / c)) := by
  have h := Real.summable_pow_mul_exp_neg_nat_mul n (inv_pos.mpr hc)
  have h1 := (summable_nat_add_iff 1).mpr h
  refine (h1.mul_left (Real.exp c⁻¹)).congr fun k => ?_
  push_cast
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- Departure from the printed proof (erratum E-4.27-S6): Step 0, the covariance field
W in place of V₁ (as in `p427_step0`, for (6.16)). **Step 0 for `S_{e,12}`** (`d = 2`): for
`s ∈ (0, 2)` there is `C(s, Λ)` such that for every law, `|e| = 1`, every `φ` and
`S : FluxCorrector φ`, every orthonormal `U` and `1 ≤ λ_k ≤ Λ` (the frame of `ā`,
`Q = Uᵀ diag(√λ)`) and every `r ≥ 1`, almost surely
`(S_{12} ∗ Φ^ā_r)(0) − (S_{12} ∗ Φ_r)(0) = ∫ W · ∇S_{12}` and `|∫ W · ∇S_{12}| ≤ X`,
`X ≤ O_s(C)`. Proof of `p427_step0` with `∇S_{e,12}` for `∇φ_e`: the identity
`p427_integral_covGaussian_sub_eq` (heat calculus of `S_{12}`,
`FluxCorrector.ae_heatCalculusData`); Fubini back to the covariance parameter
(`p427_integral_dot_covField_eq`); for each `u` the dyadic pieces and (4.149) for `∇S_{e,12}`
(`fluxCorrectorRescaled_holds`, `m = 2`) at `L_k = 4(k+1)r` (`p427_abs_integral_covGrad_le`);
the scales `r² · L_k³ · r^{-5} e^{-k/(2Λ)}` do not depend on `r`, and Lemma A.4 on `ℕ`
(`osBound_tsum_nat`) sums them. -/
theorem p616_flux_step0 (Λ s : ℝ) (hΛ : 1 < Λ) (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ e : Vec 2, euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ),
      ∀ (U : Mat 2) (lam : Fin 2 → ℝ), U.transpose * U = 1 → (∀ k, 1 ≤ lam k ∧ lam k ≤ Λ) →
      ∀ r : ℝ, 1 ≤ r →
        ∃ X : CoefficientField 2 Λ → ℝ, OsBound P X s C ∧ ∀ᵐ a ∂P,
          (∫ y, p427AdaptedHeatKernel (p427FrameRoot U lam) (r ^ 2) (0 - y) *
              S.potential a y 0 1) - ∫ y, heatKernel 0 r y * S.potential a y 0 1 =
            ∫ y, dot (p427CovField U lam r y) (S.grad a 0 1 y) ∧
          |∫ y, dot (p427CovField U lam r y) (S.grad a 0 1 y)| ≤ X a := by
  have hΛ1 : 1 ≤ Λ := hΛ.le
  have hΛ0 : 0 < Λ := one_pos.trans hΛ
  have hΛm : 0 < Λ - 1 := by linarith
  obtain ⟨C₀, hC₀, h149⟩ := fluxCorrectorRescaled_holds Λ s hΛ hs0 hs2
  obtain ⟨χ, A, hA, hcut, hpiece⟩ := p427_exists_covGrad_piece_bounds 2 2
  set c₂ : ℝ := (2 * (2 : ℝ) ^ s⁻¹) ^ 2 with hc₂
  set θ : ℕ → ℝ := fun k => c₂ * (128 * (Λ - 1) * A * C₀) *
    (((k : ℝ) + 1) ^ 3 * Real.exp (-(k : ℝ) / (2 * Λ))) with hθ
  have hθ0 : ∀ k, 0 < θ k := fun k => by positivity
  have hθs : Summable θ :=
    (p616_summable_succ_pow_mul_exp 3 (by positivity : (0 : ℝ) < 2 * Λ)).mul_left _
  refine ⟨averageConstant s * ∑' k, θ k, mul_pos (one_pos.trans_le (one_le_averageConstant s))
    (hθs.tsum_pos (fun k => (hθ0 k).le) 0 (hθ0 0)), fun P hP => ?_⟩
  have : IsProbabilityMeasure P := hP.1
  refine fun e he φ S U lam hU hlam r hr => ?_
  have hr0 : 0 < r := one_pos.trans_le hr
  have hL1 : ∀ k : ℕ, 1 ≤ 4 * (((k : ℝ) + 1) * r) := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  choose Z hZm hZos hZae using fun (k : ℕ) (j : Fin 2) => h149 P hP e he φ S _ (hL1 k) j
  set T : ℕ → ℝ := fun k => A * r⁻¹ ^ (2 + 1 + 2) * Real.exp (-(k : ℝ) / (2 * Λ)) with hT
  have hT0 : ∀ k, 0 < T k := fun k => by positivity
  set c : ℝ := 2 * (r ^ 2 * (Λ - 1)) with hc
  have hc0 : 0 < c := by positivity
  set Y : ℕ → CoefficientField 2 Λ → ℝ := fun k a => ∑ j, (c * T k) * max (Z k j a) 0 with hY
  have hY0 : ∀ k a, 0 ≤ Y k a := fun k a =>
    Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (le_max_right _ _)
  have hYos : ∀ k, OsBound P (Y k) s (θ k) := by
    intro k
    have hpow : (4 * (((k : ℝ) + 1) * r)) ^ (((2 : ℕ) : ℝ) / 2 + ((2 : ℕ) : ℝ)) =
        (4 * (((k : ℝ) + 1) * r)) ^ 3 := by
      rw [show ((2 : ℕ) : ℝ) / 2 + ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hj : ∀ j ∈ (Finset.univ : Finset (Fin 2)), OsBound P
        (fun a => (c * T k) * max (Z k j a) 0) s
        ((c * T k) * (C₀ * (4 * (((k : ℝ) + 1) * r)) ^ 3)) := fun j _ => by
      have h := (hZos k j).max_zero.const_mul (by positivity : 0 < c * T k)
      rwa [hpow] at h
    refine (osBound_finset_sum_of_pos Finset.univ hs0 (by positivity) hj).mono_scale
      (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin]
    simp only [hθ, hT, hc, hc₂]
    rw [inv_pow]
    field_simp
    ring
  obtain ⟨hsumae, hXos⟩ := osBound_tsum_nat hY0 hθs hYos
  refine ⟨fun a => ∑' k, Y k a, hXos, ?_⟩
  have hZall : ∀ᵐ a ∂P, ∀ (k : ℕ) (j : Fin 2) (f : Vec 2 → ℝ),
      IsSpatialTest (originBall 2 (4 * (((k : ℝ) + 1) * r))) f →
      |∫ x, f x * S.grad a 0 1 x j| ≤
        Z k j a * integerSobolevTestNorm 2 (originBall 2 (4 * (((k : ℝ) + 1) * r))) f := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    exact hZae k
  filter_upwards [hZall, FluxCorrector.ae_heatCalculusData le_rfl hΛ1 hP he S, hsumae]
    with a hZa hHall hsum
  have hH := hHall 0 1
  have hφ : GaussianIntegrable (fun y => S.potential a y 0 1) :=
    ⟨hH.aestronglyMeasurable, fun t ht x => hH.integrable_abs ht x⟩
  have hg : ∀ k, GaussianIntegrable (fun y => S.grad a 0 1 y k) := fun k =>
    ⟨hH.aestronglyMeasurable_grad k, fun t ht x => hH.integrable_grad t ht x k⟩
  refine ⟨p427_integral_covGaussian_sub_eq hU hΛ1 hlam hr0 hH.weak_gradient hφ hg, ?_⟩
  rw [p427_integral_dot_covField_eq hU hΛ1 hlam hr0 hg]
  set Sj : Fin 2 → ℝ := fun j => ∑' k, max (Z k j a) 0 * T k with hSj
  have hsj : ∀ j, Summable (fun k => max (Z k j a) 0 * T k) := fun j =>
    (hsum.div_const c).of_nonneg_of_le (fun k => mul_nonneg (le_max_right _ _) (hT0 k).le)
      fun k => by
        rw [le_div_iff₀ hc0]
        calc max (Z k j a) 0 * T k * c = (c * T k) * max (Z k j a) 0 := by ring
          _ ≤ Y k a := Finset.single_le_sum (f := fun j' => (c * T k) * max (Z k j' a) 0)
              (fun j' _ => mul_nonneg (by positivity) (le_max_right _ _)) (Finset.mem_univ j)
  have hkey : ∀ u ∈ Icc (0 : ℝ) 1, ∀ m j,
      |∫ y, p427CovGrad U lam r u m y * S.grad a 0 1 y j| ≤ Sj j :=
    fun u hu m j => p427_abs_integral_covGrad_le hcut hpiece hU hΛ1 hlam hr0 (hg j) hA.le
      (fun k => Z k j a) (fun k f hf => hZa k j f hf) (hsj j) hu m
  have hYeq : ∑' k, Y k a = c * ∑ j, Sj j := by
    have hYk : ∀ k, Y k a = ∑ j, c * (max (Z k j a) 0 * T k) := fun k =>
      Finset.sum_congr rfl fun j _ => by ring
    rw [tsum_congr hYk, Summable.tsum_finsetSum fun j _ => (hsj j).mul_left c, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => tsum_mul_left
  have hF : ∀ u ∈ Ioc (0 : ℝ) 1, ‖∑ m, p427CovBeta lam r m *
      ∫ y, p427CovGrad U lam r u m y * ∑ j, U m j * S.grad a 0 1 y j‖ ≤
      c * ∑ j, Sj j := by
    intro u hu
    have hu' := Ioc_subset_Icc_self hu
    have hint : ∀ m j, Integrable
        (fun y => p427CovGrad U lam r u m y * S.grad a 0 1 y j) := fun m j => by
      obtain ⟨BK, hBK⟩ := p427_exists_abs_covGrad_le hU hΛ1 hlam hr0 m
      exact ((hg j).integrable_mul (contDiff_rotKernel U _ _ 0).continuous.aestronglyMeasurable
        (by positivity : (0 : ℝ) < 2 * (Λ * r ^ 2)) (hBK u hu')).congr
        (Eventually.of_forall fun y => mul_comm _ _)
    have hsplit : ∀ m, ∫ y, p427CovGrad U lam r u m y * ∑ j, U m j * S.grad a 0 1 y j =
        ∑ j, U m j * ∫ y, p427CovGrad U lam r u m y * S.grad a 0 1 y j := by
      intro m
      rw [show (∫ y, p427CovGrad U lam r u m y * ∑ j, U m j * S.grad a 0 1 y j) =
          ∫ y, ∑ j, U m j * (p427CovGrad U lam r u m y * S.grad a 0 1 y j) from
        integral_congr_ae (Eventually.of_forall fun y => by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring),
        integral_finsetSum _ fun j _ => (hint m j).const_mul _]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    have hbeta : ∀ m, |p427CovBeta lam r m| ≤ r ^ 2 * (Λ - 1) := fun m => by
      rw [p427CovBeta, abs_of_nonneg (mul_nonneg (sq_nonneg r)
        (sub_nonneg.mpr (hlam m).1))]
      exact mul_le_mul_of_nonneg_left (by linarith [(hlam m).2]) (sq_nonneg r)
    have hSj0 : ∀ j, 0 ≤ Sj j := fun j =>
      tsum_nonneg fun k => mul_nonneg (le_max_right _ _) (hT0 k).le
    rw [Real.norm_eq_abs]
    calc |∑ m, p427CovBeta lam r m *
          ∫ y, p427CovGrad U lam r u m y * ∑ j, U m j * S.grad a 0 1 y j|
        ≤ ∑ m : Fin 2, |p427CovBeta lam r m| * ∑ j, Sj j := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
          rw [abs_mul, hsplit m]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => ?_)) (abs_nonneg _)
          rw [abs_mul]
          calc |U m j| * |∫ y, p427CovGrad U lam r u m y * S.grad a 0 1 y j|
              ≤ 1 * Sj j := mul_le_mul (p616_abs_entry_le_one hU m j) (hkey u hu' m j)
                (abs_nonneg _) zero_le_one
            _ = Sj j := one_mul _
      _ ≤ ∑ m : Fin 2, r ^ 2 * (Λ - 1) * ∑ j, Sj j := Finset.sum_le_sum fun m _ =>
          mul_le_mul_of_nonneg_right (hbeta m) (Finset.sum_nonneg fun j _ => hSj0 j)
      _ = c * ∑ j, Sj j := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hc]
          simp only [nsmul_eq_mul]
          push_cast
          ring
  have hvol : volume.real (Ioc (0 : ℝ) 1) = 1 := by
    rw [measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
  have hmain := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hF
  rw [hvol, mul_one, Real.norm_eq_abs] at hmain
  rw [hYeq]
  exact hmain

/-- Departure from the printed proof (erratum E-4.27-S6), items 2-3 (as in `p427_step2_field`, for (6.16)):
**Step 2 for a general test field against `∇S_{e,12}`** ("By (4.149) it suffices to check" the
`H²` bound, p. 183, at the scale `L` of the support). For `s ∈ (0, 2)` there is
`C₀(s, Λ)` such that for every law, `|e| = 1`, every `φ` and `S : FluxCorrector φ`, `L ≥ 1` and
every field `g` whose components are test functions in `B_L` with `‖g_j‖_{H²(B_L)} ≤ N`,
`|∫ g · ∇S_{12}| = O_s(C₀ L³ N)`: (4.149) for `∇S_{e,12}` at `L` (`m = 2`,
`fluxCorrectorRescaled_holds`), one random factor per component (the argument of
`p427_abs_sum_integral_le_of_rescaled`). (4.149) for `∇S_{e,12}` holds for every `φ, S`, so no
transfer between data is needed. -/
theorem p616_step2_field {Λ : ℝ} (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ e : Vec 2, euclideanNorm e = 1 → ∀ (φ : Corrector P e) (S : FluxCorrector φ),
      ∀ L : ℝ, 1 ≤ L → ∀ g : Vec 2 → Vec 2,
        (∀ j, IsSpatialTest (originBall 2 L) (fun x => g x j)) → ∀ N : ℝ, 0 < N →
        (∀ j, integerSobolevTestNorm 2 (originBall 2 L) (fun x => g x j) ≤ N) →
          AEOsBound P (fun w => |∫ x, ∑ j, g x j * S.grad w 0 1 x j|) s (C₀ * L ^ 3 * N) := by
  obtain ⟨C₀, hC₀, h149⟩ := fluxCorrectorRescaled_holds Λ s hΛ hs0 hs2
  set c₂ : ℝ := (2 * (2 : ℝ) ^ s⁻¹) ^ 2 with hc₂
  refine ⟨c₂ * C₀, by positivity, ?_⟩
  intro P hP e he φ S L hL g hg N hN hnorm
  have : IsProbabilityMeasure P := hP.1
  choose Z hZm hZos hZae using fun j : Fin 2 => h149 P hP e he φ S L hL j
  set X : CoefficientField 2 Λ → ℝ := fun w => ∑ j, N * max (Z j w) 0 with hX
  have hXos : OsBound P X s (c₂ * C₀ * L ^ 3 * N) := by
    have hpow : L ^ (((2 : ℕ) : ℝ) / 2 + ((2 : ℕ) : ℝ)) = L ^ 3 := by
      rw [show ((2 : ℕ) : ℝ) / 2 + ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hj : ∀ j ∈ (Finset.univ : Finset (Fin 2)), OsBound P
        (fun w => N * max (Z j w) 0) s (N * (C₀ * L ^ 3)) := fun j _ => by
      have h := (hZos j).max_zero.const_mul hN
      rwa [hpow] at h
    have h := osBound_finset_sum_of_pos Finset.univ hs0 (by positivity) hj
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.mono_scale (le_of_eq (by rw [hc₂]; ring))
  have hle : ∀ᵐ w ∂P, |∫ x, ∑ j, g x j * S.grad w 0 1 x j| ≤ X w := by
    filter_upwards [ae_all_iff.mpr hZae, S.weak_gradient] with w hZw hwg
    have hint : ∀ j, Integrable fun x => g x j * S.grad w 0 1 x j := fun j => by
      have hloc : LocallyIntegrable fun x => S.grad w 0 1 x j := by
        have := (hwg 0 1 j).2.1
        rwa [locallyIntegrableOn_univ] at this
      refine (hloc.integrable_smul_right_of_hasCompactSupport (hg j).1.continuous
        (hg j).2.1).congr (Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul]
      ring
    rw [integral_finsetSum _ fun j _ => hint j]
    calc |∑ j, ∫ x, g x j * S.grad w 0 1 x j|
        ≤ ∑ j, |∫ x, g x j * S.grad w 0 1 x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, N * max (Z j w) 0 := Finset.sum_le_sum fun j _ => by
          have h1 := hZw j (fun x => g x j) (hg j)
          have hT := integerSobolevTestNorm_nonneg' (m := 2) (originBall 2 L) (fun x => g x j)
          calc |∫ x, g x j * S.grad w 0 1 x j|
              ≤ Z j w * integerSobolevTestNorm 2 (originBall 2 L) (fun x => g x j) := h1
            _ ≤ max (Z j w) 0 * integerSobolevTestNorm 2 (originBall 2 L) (fun x => g x j) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) hT
            _ ≤ max (Z j w) 0 * N := mul_le_mul_of_nonneg_left (hnorm j) (le_max_right _ _)
            _ = N * max (Z j w) 0 := mul_comm _ _
      _ = X w := rfl
  have hYm : Measurable fun w => |∫ x, ∑ j, g x j * S.grad w 0 1 x j| := by
    have hF : Measurable fun p : CoefficientField 2 Λ × Vec 2 =>
        ∑ j, g p.2 j * S.grad p.1 0 1 p.2 j :=
      Finset.measurable_sum _ fun j _ =>
        ((hg j).1.continuous.measurable.comp measurable_snd).mul
          ((measurable_pi_apply j).comp (S.measurable_grad 0 1))
    exact (hF.stronglyMeasurable.integral_prod_right').measurable.abs
  exact (hXos.aeOsBound_of_ae_eq EventuallyEq.rfl).of_le_ae hYm.aemeasurable hle

end QSH
