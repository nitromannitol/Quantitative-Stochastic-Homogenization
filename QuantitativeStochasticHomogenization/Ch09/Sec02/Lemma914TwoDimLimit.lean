import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma914TwoDimIdentity
import QuantitativeStochasticHomogenization.Ch09.Sec01.CorrectorRepresentationStatement

/-!
# Lemma 9.14, `d = 2`: the estimate (9.69)

AKM.txt 23202–23206 and 23239–23256:

"we will show that, for every x ∈ Rd, and s, s' ∈ [1, ∞),
(φe ∗ P̄(s', ·) − φe ∗ P̄(s, ·))(x) = ∫_{1+s'}^{1+s} u_e(t, x) dt + Oσ(C). (9.69)"

"Therefore, by Theorem 9.1 and Lemma A.4, we have, for every x ∈ Rd, s, s' ∈ (0, ∞) and
T > s ∨ s', ∫_1^T (u_e(t, ·) ∗ (P̄(s', ·) − P̄(s, ·)))(x) dt
= ∫_1^T (u_e(t + s', x) − u_e(t + s, x)) dt + Oσ(C) = ∫_{1+s'}^{1+s} u_e(t, x) dt
+ Oσ(C(1 + (s' − s)T^{−1})). We also have by (9.8) that
|∫_0^1 (u_e(t, ·) ∗ (P̄(s', ·) − P̄(s, ·)))(x) dt| ⩽ C. By sending T → ∞ and using (9.3), we
obtain that (9.69)."

AKM.txt loses the bars and primes; the bounds `∫_{1+s'}^{1+s}` are read with the change of variables
`t ↦ t + s` of the second display (`∫_1^T u(t + s') − u(t + s) dt = ∫_{1+s'}^{1+s} u + ∫_{T+s}^{T+s'} u`).

| book step | Lean | status |
|---|---|---|
| `∫ u(t)∗P̄(r) = u(t + r) + O_σ(Ct^{−δ(2−σ)−1})`, `t ≥ 1` (23215–23237) | `estimate_identity_9_69` | printed step proved; inputs open |
| `∫_1^T`: change of variables, pieces (23239–23249) | `abs_le_pieces_9_69` | proved |
| Lemma A.4 on the errors `∫_1^T |E|` (23239–23250) | `aeOsBound_err_9_69` | proved |
| the tail `∫_{T+s}^{T+s'} u = O_σ(C(s' − s)T^{−1})` by Theorem 9.1 and Lemma A.4 (23239–23249) | `aeOsBound_tail_9_69` | proved; Theorem 9.1 open input |
| `|∫_0^1 …| ≤ C` by (9.8) (23251–23254) | `abs_le_pieces_9_69`, `exists_abs_semigroupSolution_le` | proved from E.1 |
| the sum | `bound_9_69_finite` | printed step proved; inputs open |
| `T → ∞` and (9.3) | `aeOsBound_abs_of_tendsto`, `hb23` | proved; b23 open input |
| (9.69) | `estimate_9_69_of` | printed step proved; inputs open (E.1, 9.1, 9.6, b23) |

The split is at `1` and (9.69) reads `∫_{1+s'}^{1+s}`, as printed. Filled gaps: (1) the identity
of `estimate_identity_9_69` uses Lemma 9.6 at time `t/2`, which needs `t ≥ 2`; for `t ∈ [1, 2)` its
error is bounded by (9.8) (`abs_err969_le`, `Lemma914TwoDimIdentity.lean`). (2) "Sending `T → ∞`" in an `O_σ` bound:
Fatou's lemma on `E[exp((|X_T|/θ_T)^σ)] ≤ 2` (`aeOsBound_abs_of_tendsto`). (3) `u_e` here is the
solution with the datum `Λ⁻¹a(·)e_k` (`momentSolution`, the datum of (9.68) normalized to
`|·| ≤ 1` as Theorem 9.1 requires), i.e. `e = Λ⁻¹e_k`; it agrees with b23's `u_e` for `t > 0`
(`semigroupSolution_b23_eq`).
-/

open MeasureTheory Set Filter
open scoped Topology ENNReal Interval

noncomputable section

namespace QSH

namespace Lemma914

open SemigroupRegularity GreenGradientVersion

variable {d : ℕ} {Λ : ℝ}

/-! ## Sending `T → ∞` in an `O_σ` bound -/

/-- **The limit of `O_σ` bounds** (Fatou): if `X_n → Z` almost surely and `|X_n| ≤ O_σ(θ_n)` with
`θ_n → θ > 0`, then `|Z| ≤ O_σ(θ)`. The fixed-scale case is `osBound_abs_of_tendsto`
(`Ch09/Sec02/Lemma97Steps.lean`).

Filled gap: "By sending T → ∞" (AKM.txt 23256) in an `O_σ` bound whose scale depends on `T`
(Fatou's lemma on `E[exp((|X_T|/θ_T)^σ)] ≤ 2`). -/
theorem aeOsBound_abs_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {Z : Ω → ℝ} {σ θ : ℝ} {θn : ℕ → ℝ}
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω)))
    (hX : ∀ n, AEOsBound P (fun ω => |X n ω|) σ (θn n)) (hθ : Tendsto θn atTop (𝓝 θ))
    (hθ0 : 0 < θ) : AEOsBound P (fun ω => |Z ω|) σ θ := by
  have hσ : 0 < σ := (hX 0).2.1
  have hlim' : ∀ᵐ ω ∂P, Tendsto (fun n => |X n ω|) atTop (𝓝 |Z ω|) :=
    hlim.mono fun ω h => h.abs
  refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hX n).1) hlim', hσ, hθ0, ?_⟩
  have hFm : ∀ n, AEMeasurable (fun ω =>
      ENNReal.ofReal (Real.exp (((θn n)⁻¹ * max |X n ω| 0) ^ σ))) P := fun n =>
    ENNReal.measurable_ofReal.comp_aemeasurable (Real.measurable_exp.comp_aemeasurable
      ((((hX n).1.max aemeasurable_const).const_mul _).pow_const σ))
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n =>
      ENNReal.ofReal (Real.exp (((θn n)⁻¹ * max |X n ω| 0) ^ σ))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp ((θ⁻¹ * max |Z ω| 0) ^ σ)))) := by
    filter_upwards [hlim'] with ω hω
    refine (ENNReal.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp ?_)
    exact ((hθ.inv₀ hθ0.ne').mul (hω.max tendsto_const_nhds)).rpow_const (Or.inr hσ.le)
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp ((θ⁻¹ * max |Z ω| 0) ^ σ)) ∂P
      = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (Real.exp (((θn n)⁻¹ * max |X n ω| 0) ^ σ)))
          atTop ∂P := lintegral_congr_ae (hconv.mono fun ω h => h.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (Real.exp (((θn n)⁻¹ * max |X n ω| 0) ^ σ)) ∂P)
          atTop := lintegral_liminf_le' hFm
    _ ≤ 2 := liminf_le_of_frequently_le' (Frequently.of_forall fun n => (hX n).2.2.2)

/-! ## The finite-`T` bound -/

section Finite

variable {P : Measure (CoefficientField d Λ)} {g : CoefficientField d Λ → Vec d → Vec d}
  {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
  {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d}

/-- A bounded measurable function is interval integrable. -/
theorem intervalIntegrable_of_abs_le {f : ℝ → ℝ} {lo hi M : ℝ} (hf : Measurable f)
    (hb : ∀ t ∈ Ι lo hi, |f t| ≤ M) : IntervalIntegrable f volume lo hi :=
  (intervalIntegrable_const (c := M)).mono_fun' hf.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t ht => by
      beta_reduce; rw [Real.norm_eq_abs]; exact hb t ht))

/-- **The pieces of `∫_0^T`**, AKM.txt 23239–23254, for one coefficient field: with
`V(t) = (u(t, ·) ∗ (P̄(s', ·) − P̄(s, ·)))(x)`,
`∫_0^T V − ∫_{1+s'}^{1+s} u(t, x) dt = ∫_0^1 V + ∫_{T+s}^{T+s'} u(t, x) dt + ∫_1^T (E(s') − E(s))`
(change of variables `t ↦ t + s`), and each piece is bounded by its absolute value; `∫_0^1 V`
by (9.8). -/
theorem abs_le_pieces_9_69 (hD : IsSemigroupDecayData P g G DxG DyG) (hΛ : 1 ≤ Λ) {Cu : ℝ}
    (hCu : 0 < Cu)
    (hUb : ∀ a t, 0 < t → ∀ y, |semigroupSolution g DyG a t y| ≤ Cu / Real.sqrt t)
    (x : Vec d) {s s' : ℝ} (hs : 0 < s) (hss : s < s') {T : ℝ} (hT : 2 < T)
    (a : CoefficientField d Λ) :
    |(∫ t in (0 : ℝ)..T, ∫ y, semigroupSolution g DyG a t y *
        (homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
          homogenizedHeatKernel (homogenizedMatrix P) s (x - y))) -
        ∫ t in (1 + s')..(1 + s), semigroupSolution g DyG a t x| ≤
      (∫ t in (0 : ℝ)..1, 2 * Cu * t ^ (-(1 / 2 : ℝ))) +
        ((∫ t in Ioc (T + s) (T + s'), |semigroupSolution g DyG a (max t 1) x|) +
          ((∫ t in Ioc 1 T, |err969 g DyG (homogenizedMatrix P) x s' a (max t 1)|) +
            ∫ t in Ioc 1 T, |err969 g DyG (homogenizedMatrix P) x s a (max t 1)|)) := by
  obtain ⟨hsymm, hA⟩ := Estimate970.homogenizedMatrix_symm_bounds hD.law hΛ
  have hs' : 0 < s' := by linarith
  have hT2 : (1 : ℝ) ≤ T := by linarith
  have hJ := measurable_semigroupSolution_joint hD
  have hut1 : Measurable (fun t => semigroupSolution g DyG a t x) :=
    hJ.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hum : ∀ t, Measurable (fun y => semigroupSolution g DyG a t y) := fun t =>
    hJ.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hkc : ∀ r, Continuous (homogenizedHeatKernel (homogenizedMatrix P) r) := fun r =>
    (contDiff_homogenizedHeatKernel _ r).continuous
  have hkI : ∀ r, 0 < r → Integrable (fun y => homogenizedHeatKernel (homogenizedMatrix P) r (x - y)) :=
    fun r hr => integrable_homogenizedHeatKernel_sub hsymm hA hr x
  have hk1 : ∀ r, 0 < r → ∫ y, homogenizedHeatKernel (homogenizedMatrix P) r (x - y) = 1 :=
    fun r hr => integral_homogenizedHeatKernel_sub hsymm hA hr x
  have hk0 : ∀ r, 0 < r → ∀ y, 0 ≤ homogenizedHeatKernel (homogenizedMatrix P) r (x - y) :=
    fun r hr y => (homogenizedHeatKernel_pos_of hsymm hA hr _).le
  have hI : ∀ r, 0 < r → ∀ t, 0 < t → Integrable (fun y => semigroupSolution g DyG a t y *
      homogenizedHeatKernel (homogenizedMatrix P) r (x - y)) := fun r hr t ht =>
    (hkI r hr).bdd_mul (hum t).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hUb a t ht y)
  -- `|∫ u(t) P̄(r)| ≤ C t^{-1/2}` ((9.8))
  have hWb : ∀ r, 0 < r → ∀ t, 0 < t → |∫ y, semigroupSolution g DyG a t y *
      homogenizedHeatKernel (homogenizedMatrix P) r (x - y)| ≤ Cu / Real.sqrt t := fun r hr t ht => by
    calc _ ≤ ∫ y, |semigroupSolution g DyG a t y *
          homogenizedHeatKernel (homogenizedMatrix P) r (x - y)| := abs_integral_le_integral_abs
      _ ≤ ∫ y, Cu / Real.sqrt t * homogenizedHeatKernel (homogenizedMatrix P) r (x - y) :=
          integral_mono (hI r hr t ht).abs ((hkI r hr).const_mul _) fun y => by
            rw [abs_mul, abs_of_nonneg (hk0 r hr y)]
            exact mul_le_mul_of_nonneg_right (hUb a t ht y) (hk0 r hr y)
      _ = Cu / Real.sqrt t := by rw [integral_const_mul, hk1 r hr, mul_one]
  have hsq : ∀ t : ℝ, 1 ≤ t → Cu / Real.sqrt t ≤ Cu := fun t ht =>
    div_le_self hCu.le (by rw [Real.one_le_sqrt]; exact ht)
  -- `V(t) = E(s') − E(s) + u(t + s') − u(t + s)`
  have hV : ∀ t, 0 < t → (∫ y, semigroupSolution g DyG a t y *
      (homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
        homogenizedHeatKernel (homogenizedMatrix P) s (x - y))) =
      (err969 g DyG (homogenizedMatrix P) x s' a t + semigroupSolution g DyG a (t + s') x) -
        (err969 g DyG (homogenizedMatrix P) x s a t + semigroupSolution g DyG a (t + s) x) :=
    fun t ht => by
    unfold err969
    have e : (fun y => semigroupSolution g DyG a t y *
        (homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
          homogenizedHeatKernel (homogenizedMatrix P) s (x - y))) = fun y =>
        semigroupSolution g DyG a t y * homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
          semigroupSolution g DyG a t y * homogenizedHeatKernel (homogenizedMatrix P) s (x - y) := by
      funext y; ring
    rw [e, integral_sub (hI s' hs' t ht) (hI s hs t ht)]
    ring
  set V : ℝ → ℝ := fun t => ∫ y, semigroupSolution g DyG a t y *
      (homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
        homogenizedHeatKernel (homogenizedMatrix P) s (x - y)) with hVdef
  have hVm : Measurable V := by
    have hF : Measurable (fun q : ℝ × Vec d =>
        semigroupSolution g DyG a q.1 q.2 * (homogenizedHeatKernel (homogenizedMatrix P) s' (x - q.2) -
          homogenizedHeatKernel (homogenizedMatrix P) s (x - q.2))) :=
      (hJ.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))).mul
        (((hkc s').measurable.comp (measurable_const.sub measurable_snd)).sub
          ((hkc s).measurable.comp (measurable_const.sub measurable_snd)))
    exact (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable
  have hVb : ∀ t, 0 < t → |V t| ≤ 2 * Cu * t ^ (-(1 / 2 : ℝ)) := fun t ht => by
    have e : Cu / Real.sqrt t = Cu * t ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_neg ht.le, div_eq_mul_inv]
    have h1 := hWb s' hs' t ht
    have h2 := hWb s hs t ht
    rw [e] at h1 h2
    have e2 : V t = (∫ y, semigroupSolution g DyG a t y *
          homogenizedHeatKernel (homogenizedMatrix P) s' (x - y)) -
        ∫ y, semigroupSolution g DyG a t y * homogenizedHeatKernel (homogenizedMatrix P) s (x - y) := by
      rw [hVdef]
      beta_reduce
      rw [← integral_sub (hI s' hs' t ht) (hI s hs t ht)]
      congr 1; funext y; ring
    rw [e2]
    calc _ ≤ |∫ y, semigroupSolution g DyG a t y *
            homogenizedHeatKernel (homogenizedMatrix P) s' (x - y)| +
          |∫ y, semigroupSolution g DyG a t y *
            homogenizedHeatKernel (homogenizedMatrix P) s (x - y)| := abs_sub _ _
      _ ≤ _ := by linarith
  have hEm : ∀ r, Measurable (fun t => err969 g DyG (homogenizedMatrix P) x r a t) := fun r =>
    (measurable_err969 hD _ x r).comp (measurable_const.prodMk measurable_id)
  have hEb : ∀ r, 0 < r → ∀ t, 1 ≤ t → |err969 g DyG (homogenizedMatrix P) x r a t| ≤ 2 * Cu :=
    fun r hr t ht => by
    have h1 := (hWb r hr t (by linarith)).trans (hsq t ht)
    have h2 := (hUb a (t + r) (by linarith) x).trans (hsq (t + r) (by linarith))
    unfold err969
    calc _ ≤ _ := abs_sub _ _
      _ ≤ 2 * Cu := by linarith
  have hI2 : ∀ t ∈ Ι (1 : ℝ) T, 1 ≤ t := fun t ht => by
    rw [uIoc_of_le hT2] at ht; linarith [ht.1]
  have hu1 : ∀ lo hi : ℝ, 1 ≤ lo → 1 ≤ hi →
      IntervalIntegrable (fun t => semigroupSolution g DyG a t x) volume lo hi :=
    fun lo hi hlo hhi => intervalIntegrable_of_abs_le hut1 fun t ht => by
      have h1 : 1 ≤ t := by
        rcases ht with ⟨h1, _⟩
        exact (le_min hlo hhi).trans h1.le
      exact (hUb a t (by linarith) x).trans (hsq t h1)
  have hrp : IntervalIntegrable (fun t : ℝ => 2 * Cu * t ^ (-(1 / 2 : ℝ))) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
  have hV02 : IntervalIntegrable V volume 0 1 :=
    hrp.mono_fun' hVm.aestronglyMeasurable ((ae_restrict_iff' measurableSet_uIoc).2
      (Eventually.of_forall fun t ht => by
        beta_reduce
        rw [Real.norm_eq_abs]
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact hVb t ht.1))
  have hV2T : IntervalIntegrable V volume 1 T := intervalIntegrable_of_abs_le (M := 2 * Cu) hVm
    fun t ht => by
      have h1 := hI2 t ht
      have := hVb t (by linarith)
      have h3 : t ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
      nlinarith
  have hEi : ∀ r, 0 < r → IntervalIntegrable (fun t => err969 g DyG (homogenizedMatrix P) x r a t)
      volume 1 T := fun r hr =>
    intervalIntegrable_of_abs_le (hEm r) fun t ht => hEb r hr t (hI2 t ht)
  have hush : ∀ r, 0 < r →
      IntervalIntegrable (fun t => semigroupSolution g DyG a (t + r) x) volume 1 T := fun r hr =>
    intervalIntegrable_of_abs_le (hut1.comp (measurable_id.add_const r)) fun t ht =>
      (hUb a (t + r) (by linarith [hI2 t ht]) x).trans (hsq (t + r) (by linarith [hI2 t ht]))
  have hsplit : (∫ t in (1 : ℝ)..T, V t) =
      ((∫ t in (1 : ℝ)..T, semigroupSolution g DyG a (t + s') x) -
        ∫ t in (1 : ℝ)..T, semigroupSolution g DyG a (t + s) x) +
      ((∫ t in (1 : ℝ)..T, err969 g DyG (homogenizedMatrix P) x s' a t) -
        ∫ t in (1 : ℝ)..T, err969 g DyG (homogenizedMatrix P) x s a t) := by
    rw [← intervalIntegral.integral_sub (hush s' hs') (hush s hs),
      ← intervalIntegral.integral_sub (hEi s' hs') (hEi s hs),
      ← intervalIntegral.integral_add ((hush s' hs').sub (hush s hs))
        ((hEi s' hs').sub (hEi s hs))]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT2] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    show V t = _
    rw [hVdef]
    beta_reduce
    rw [hV t ht0]
    ring
  have hcv : ∀ r, (∫ t in (1 : ℝ)..T, semigroupSolution g DyG a (t + r) x) =
      ∫ t in (1 + r)..(T + r), semigroupSolution g DyG a t x := fun r =>
    intervalIntegral.integral_comp_add_right (fun t => semigroupSolution g DyG a t x) r
  have hadd : (∫ t in (1 + s')..(T + s'), semigroupSolution g DyG a t x) =
      (∫ t in (1 + s')..(1 + s), semigroupSolution g DyG a t x) +
        (∫ t in (1 + s)..(T + s), semigroupSolution g DyG a t x) +
        ∫ t in (T + s)..(T + s'), semigroupSolution g DyG a t x := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hu1 _ _ (by linarith) (by linarith)) (hu1 _ _ (by linarith) (by linarith)),
      intervalIntegral.integral_add_adjacent_intervals
        (hu1 _ _ (by linarith) (by linarith)) (hu1 _ _ (by linarith) (by linarith))]
  have hid : (∫ t in (0 : ℝ)..T, V t) - ∫ t in (1 + s')..(1 + s), semigroupSolution g DyG a t x =
      (∫ t in (0 : ℝ)..1, V t) + (∫ t in (T + s)..(T + s'), semigroupSolution g DyG a t x) +
        ((∫ t in (1 : ℝ)..T, err969 g DyG (homogenizedMatrix P) x s' a t) -
          ∫ t in (1 : ℝ)..T, err969 g DyG (homogenizedMatrix P) x s a t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hV02 hV2T, hsplit, hcv, hcv, hadd]
    ring
  show |(∫ t in (0 : ℝ)..T, V t) - ∫ t in (1 + s')..(1 + s), semigroupSolution g DyG a t x| ≤ _
  rw [hid]
  have b0 : |∫ t in (0 : ℝ)..1, V t| ≤ ∫ t in (0 : ℝ)..1, 2 * Cu * t ^ (-(1 / 2 : ℝ)) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1)
      (Eventually.of_forall fun t (ht : t ∈ Ioc (0 : ℝ) 1) => by
        rw [Real.norm_eq_abs]; exact hVb t ht.1) hrp
    rwa [Real.norm_eq_abs] at h
  have b1 : |∫ t in (T + s)..(T + s'), semigroupSolution g DyG a t x| ≤
      ∫ t in Ioc (T + s) (T + s'), |semigroupSolution g DyG a (max t 1) x| := by
    refine (intervalIntegral.abs_integral_le_integral_abs (by linarith)).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [max_eq_left (by linarith [ht.1])]
  have b2 : ∀ r, |∫ t in (1 : ℝ)..T, err969 g DyG (homogenizedMatrix P) x r a t| ≤
      ∫ t in Ioc 1 T, |err969 g DyG (homogenizedMatrix P) x r a (max t 1)| := fun r => by
    refine (intervalIntegral.abs_integral_le_integral_abs hT2).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_of_le hT2]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [max_eq_left ht.1.le]
  have h3 := (abs_sub _ _).trans (add_le_add (b2 s') (b2 s))
  calc _ ≤ |(∫ t in (0 : ℝ)..1, V t) + (∫ t in (T + s)..(T + s'), semigroupSolution g DyG a t x)|
        + |((∫ t in (1 : ℝ)..T, err969 g DyG (homogenizedMatrix P) x s' a t) -
          ∫ t in (1 : ℝ)..T, err969 g DyG (homogenizedMatrix P) x s a t)| := abs_add_le _ _
    _ ≤ _ := add_le_add ((abs_add_le _ _).trans (add_le_add b0 b1)) h3
    _ = _ := by ring

/-- **The tail `∫_{T+s}^{T+s'} u(t, x) dt` by Theorem 9.1 and Lemma A.4**, AKM.txt 23243–23246:
`O_σ(C(s' − s)T^{−1/2−d/4})` (`T^{−1}` at `d = 2`). -/
theorem aeOsBound_tail_9_69 (hD : IsSemigroupDecayData P g G DxG DyG) {σ : ℝ} (hσ0 : 0 < σ)
    {C91 : ℝ} (hC91 : ∀ t : ℝ, 1 ≤ t → ∀ x : Vec d, AEOsBound P
      (fun a => |semigroupSolution g DyG a t x|) σ (C91 * t ^ (-(1 / 2 : ℝ) - (d : ℝ) / 4)))
    (x : Vec d) {s s' T : ℝ} (hs : 0 < s) (hss : s < s') (hT : 2 < T) :
    AEOsBound P (fun a => ∫ t in Ioc (T + s) (T + s'), |semigroupSolution g DyG a (max t 1) x|) σ
      (lemmaA4Const σ * ((|C91| + 1) * (s' - s) * T ^ (-((1 : ℝ) / 2 + (d : ℝ) / 4)))) := by
  have : IsProbabilityMeasure P := hD.law.1
  have hT0 : 0 < T := by linarith
  set γ : ℝ := (1 : ℝ) / 2 + (d : ℝ) / 4 with hγdef
  have hγ : 0 < γ := by rw [hγdef]; positivity
  have hJ := measurable_semigroupSolution_joint hD
  have hut : Measurable (fun p : CoefficientField d Λ × ℝ => semigroupSolution g DyG p.1 p.2 x) :=
    hJ.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  set θ : ℝ → ℝ := fun t => (|C91| + 1) * max t 1 ^ (-γ) with hθdef
  have hθc : Continuous θ := continuous_const.mul ((continuous_id.max continuous_const).rpow_const
    fun t => Or.inl (lt_of_lt_of_le one_pos (le_max_right t 1)).ne')
  have hθpos : ∀ t, 0 < θ t := fun t =>
    mul_pos (by positivity) (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_right t 1)) _)
  have hXm : Measurable (Function.uncurry fun (t : ℝ) (a : CoefficientField d Λ) =>
      |semigroupSolution g DyG a (max t 1) x|) :=
    continuous_abs.measurable.comp
      (hut.comp (measurable_snd.prodMk (measurable_fst.max measurable_const)))
  have hXos : ∀ t, OsBound P (fun a => |semigroupSolution g DyG a (max t 1) x|) σ (θ t) :=
    fun t => by
      have h := (hC91 (max t 1) (le_max_right t 1) x).mono_scale
        (mul_le_mul_of_nonneg_right ((le_abs_self C91).trans (le_add_of_nonneg_right zero_le_one))
          (Real.rpow_nonneg (by linarith [le_max_right t 1]) _))
      rw [show -(1 / 2 : ℝ) - (d : ℝ) / 4 = -γ by rw [hγdef]; ring] at h
      exact h.osBound_of_measurable (continuous_abs.measurable.comp
        (hut.comp (measurable_id.prodMk measurable_const)))
  have hTs : T + s < T + s' := by linarith
  have hθint : ∫ t in Ioc (T + s) (T + s'), θ t ≤ (|C91| + 1) * (s' - s) * T ^ (-γ) := by
    rw [← intervalIntegral.integral_of_le hTs.le]
    calc ∫ t in (T + s)..(T + s'), θ t ≤ ∫ t in (T + s)..(T + s'), (|C91| + 1) * T ^ (-γ) :=
          intervalIntegral.integral_mono_on hTs.le (hθc.intervalIntegrable _ _)
            intervalIntegrable_const fun t ht => by
              simp only [hθdef]
              have h1 : 1 ≤ t := by linarith [ht.1]
              rw [max_eq_left h1]
              exact mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hT0 (by linarith [ht.1]) (by linarith))
                (by positivity)
      _ = (|C91| + 1) * (s' - s) * T ^ (-γ) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hθpos' : 0 < ∫ t in Ioc (T + s) (T + s'), θ t := by
    rw [← intervalIntegral.integral_of_le hTs.le]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hθc.intervalIntegrable _ _)
      (fun t _ => hθpos t) hTs
  have h := (osBound_integral_lemmaA4 (P := P) (μ := volume.restrict (Ioc (T + s) (T + s'))) hXm
    (fun _ _ => abs_nonneg _) hθc.measurable
    (hθc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hθpos' hXos).2
  exact (h.aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl)).mono_scale
    (mul_le_mul_of_nonneg_left hθint (by linarith [one_le_lemmaA4Const hσ0]))

/-- **The errors `∫_1^T |E(t)| dt` by Lemma A.4**, AKM.txt 23239–23250 ("by Theorem 9.1 and
Lemma A.4"): if `|E(t)| ≤ O_σ(C t^{−β})` for `t ≥ 1` with `β > 1`, then
`∫_1^T |E| ≤ O_σ(C')` uniformly in `T`. -/
theorem aeOsBound_err_9_69 (hD : IsSemigroupDecayData P g G DxG DyG) {σ : ℝ} (hσ0 : 0 < σ)
    (x : Vec d) (r : ℝ) {C1 β : ℝ} (hC1 : 0 < C1) (hβ : 1 < β)
    (hid : ∀ t : ℝ, 1 ≤ t → AEOsBound P
      (fun a => |err969 g DyG (homogenizedMatrix P) x r a t|) σ (C1 * t ^ (-β)))
    {T : ℝ} (hT : 1 < T) :
    AEOsBound P (fun a => ∫ t in Ioc 1 T, |err969 g DyG (homogenizedMatrix P) x r a (max t 1)|) σ
      (lemmaA4Const σ * (C1 * (β - 1)⁻¹ + 1)) := by
  have : IsProbabilityMeasure P := hD.law.1
  have hEm := measurable_err969 hD (homogenizedMatrix P) x r
  set θ : ℝ → ℝ := fun t => C1 * max t 1 ^ (-β) with hθdef
  have hθc : Continuous θ := continuous_const.mul ((continuous_id.max continuous_const).rpow_const
    fun t => Or.inl (lt_of_lt_of_le one_pos (le_max_right t 1)).ne')
  have hθpos : ∀ t, 0 < θ t := fun t =>
    mul_pos hC1 (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_right t 1)) _)
  have hXm : Measurable (Function.uncurry fun (t : ℝ) (a : CoefficientField d Λ) =>
      |err969 g DyG (homogenizedMatrix P) x r a (max t 1)|) :=
    continuous_abs.measurable.comp
      (hEm.comp (measurable_snd.prodMk (measurable_fst.max measurable_const)))
  have hXos : ∀ t, OsBound P (fun a => |err969 g DyG (homogenizedMatrix P) x r a (max t 1)|) σ
      (θ t) := fun t =>
    (hid (max t 1) (le_max_right t 1)).osBound_of_measurable (continuous_abs.measurable.comp
      (hEm.comp (measurable_id.prodMk measurable_const)))
  have hθint : ∫ t in Ioc 1 T, θ t ≤ C1 * (β - 1)⁻¹ := by
    have e1 : ∫ t in Ioc 1 T, θ t = C1 * ∫ t in Ioc 1 T, t ^ (-β) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      simp only [hθdef, max_eq_left ht.1.le]
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ hC1.le
    have h := integral_Ioc_rpow_le (e := -β) (by linarith) hT
    rwa [show -(-β + 1) = β - 1 by ring] at h
  have hθpos' : 0 < ∫ t in Ioc 1 T, θ t := by
    rw [← intervalIntegral.integral_of_le hT.le]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (hθc.intervalIntegrable _ _)
      (fun t _ => hθpos t) hT
  have h := (osBound_integral_lemmaA4 (P := P) (μ := volume.restrict (Ioc 1 T)) hXm
    (fun _ _ => abs_nonneg _) hθc.measurable
    (hθc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hθpos' hXos).2
  exact (h.aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl)).mono_scale
    (mul_le_mul_of_nonneg_left (by linarith) (by linarith [one_le_lemmaA4Const hσ0]))

end Finite

/-- **The finite-`T` form of (9.69)**, AKM.txt 23239–23254: for `0 < s < s'` and `T > 2`,
`∫_0^T (u(t, ·) ∗ (P̄(s', ·) − P̄(s, ·)))(x) dt − ∫_{1+s'}^{1+s} u(t, x) dt
 = O_σ(A + B(s' − s)T^{−1/2−d/4})`, for every datum `g` of Section 9.1. Printed step proved;
inputs open (Proposition E.1, Theorem 9.1, Lemma 9.6). -/
theorem bound_9_69_finite (hE1 : propositionE1_statement d Λ) (h91 : theorem_9_1_statement)
    (h96 : lemma_9_6_statement) (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 2) :
    ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧
      ∀ (P : Measure (CoefficientField d Λ)) (g : CoefficientField d Λ → Vec d → Vec d)
        (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
        (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
        IsSemigroupDecayData P g G DxG DyG → ∀ (x : Vec d) (s s' : ℝ), 0 < s → s < s' →
        ∀ T : ℝ, 2 < T →
          AEOsBound P (fun a => |(∫ t in (0 : ℝ)..T, ∫ y, semigroupSolution g DyG a t y *
              (homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
                homogenizedHeatKernel (homogenizedMatrix P) s (x - y))) -
              ∫ t in (1 + s')..(1 + s), semigroupSolution g DyG a t x|) σ
            (A + B * (s' - s) * T ^ (-((1 : ℝ) / 2 + (d : ℝ) / 4))) := by
  obtain ⟨δ, hδ, hid⟩ := estimate_identity_9_69 hE1 h91 h96 hd hΛ
  obtain ⟨C1, hC1, hid'⟩ := hid σ hσ
  obtain ⟨C91, hC91⟩ := h91 d hd Λ hΛ σ hσ
  obtain ⟨Cu, hCu, hUb⟩ := exists_abs_semigroupSolution_le hE1 hΛ
  have hσ0 : 0 < σ := hσ.1
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hβ1 : 1 < δ * (2 - σ) + ((1 : ℝ) / 2 + (d : ℝ) / 4) := by
    have : 0 < δ * (2 - σ) := mul_pos hδ (by linarith [hσ.2])
    linarith
  have hL1 : 1 ≤ lemmaA4Const σ := one_le_lemmaA4Const hσ0
  have hF1 : 1 ≤ 2 * (2 : ℝ) ^ σ⁻¹ := by
    have : 1 ≤ (2 : ℝ) ^ σ⁻¹ := Real.one_le_rpow (by norm_num) (inv_nonneg.2 hσ0.le)
    linarith
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ, F = 2 * (2 : ℝ) ^ σ⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 ≤ ∫ t in (0 : ℝ)..1, 2 * Cu * t ^ (-(1 / 2 : ℝ)) :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht =>
      mul_nonneg (by positivity) (Real.rpow_nonneg ht.1 _)
  obtain ⟨c0, hc0def⟩ : ∃ c0 : ℝ, c0 = ∫ t in (0 : ℝ)..1, 2 * Cu * t ^ (-(1 / 2 : ℝ)) := ⟨_, rfl⟩
  rw [← hc0def] at hc0
  obtain ⟨A0, hA0def⟩ : ∃ A0 : ℝ, A0 = (c0 + 1) / Real.log 2 ^ σ⁻¹ := ⟨_, rfl⟩
  have hA0 : 0 < A0 := by
    rw [hA0def]; exact div_pos (by linarith) (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _)
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = δ * (2 - σ) + ((1 : ℝ) / 2 + (d : ℝ) / 4) := ⟨_, rfl⟩
  rw [← hβdef] at hβ1
  obtain ⟨Ce, hCedef⟩ : ∃ Ce : ℝ, Ce = lemmaA4Const σ * (C1 * (β - 1)⁻¹ + 1) := ⟨_, rfl⟩
  have hCe : 0 < Ce := by
    have : 0 ≤ C1 * (β - 1)⁻¹ := mul_nonneg hC1.le (inv_nonneg.2 (by linarith))
    rw [hCedef]; nlinarith
  have hF1' : 1 ≤ F := by rw [hFdef]; exact hF1
  refine ⟨F ^ 3 * A0 + (F ^ 2 + F) * Ce, F ^ 3 * lemmaA4Const σ * (|C91| + 1), by positivity,
    by positivity, fun P g G DxG DyG hD x s s' hs hss T hT => ?_⟩
  have : IsProbabilityMeasure P := hD.law.1
  have hs' : 0 < s' := by linarith
  have hconst : AEOsBound P (fun _ => c0 + 1) σ A0 := by
    rw [hA0def]
    exact (osBound_of_le_const measurable_const hσ0 (by linarith : (0 : ℝ) < c0 + 1)
      (Eventually.of_forall fun _ => le_rfl)).aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl)
  have htail := aeOsBound_tail_9_69 hD hσ0 (fun t ht x => hC91 P g G DxG DyG hD t ht x) x hs hss hT
  have hidr : ∀ r, 0 < r → ∀ t : ℝ, 1 ≤ t → AEOsBound P
      (fun a => |err969 g DyG (homogenizedMatrix P) x r a t|) σ (C1 * t ^ (-β)) := fun r hr t ht => by
    have h := hid' P g G DxG DyG hD t ht r hr x
    rw [show -(δ * (2 - σ)) - 1 / 2 - (d : ℝ) / 4 = -β by rw [hβdef]; ring] at h
    exact h
  have herr : ∀ r, 0 < r → AEOsBound P (fun a => ∫ t in Ioc 1 T,
      |err969 g DyG (homogenizedMatrix P) x r a (max t 1)|) σ Ce := fun r hr => by
    rw [hCedef]; exact aeOsBound_err_9_69 hD hσ0 x r hC1 hβ1 (hidr r hr) (by linarith)
  have hsum := ((hconst.add_le_sum htail).add_le_sum (herr s' hs')).add_le_sum (herr s hs)
  have hJ := measurable_semigroupSolution_joint hD
  have hut : Measurable (fun p : CoefficientField d Λ × ℝ => semigroupSolution g DyG p.1 p.2 x) :=
    hJ.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  have hII : ∀ f : CoefficientField d Λ × ℝ → ℝ, Measurable f → ∀ lo hi : ℝ,
      Measurable (fun a => ∫ t in lo..hi, f (a, t)) := fun f hf lo hi => by
    have h1 := (hf.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc lo hi))).measurable
    have h2 := (hf.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc hi lo))).measurable
    exact h1.sub h2
  have hF : Measurable (fun p : CoefficientField d Λ × ℝ => ∫ y, semigroupSolution g DyG p.1 p.2 y *
      (homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
        homogenizedHeatKernel (homogenizedMatrix P) s (x - y))) := by
    have hkc : ∀ r, Continuous (homogenizedHeatKernel (homogenizedMatrix P) r) := fun r =>
      (contDiff_homogenizedHeatKernel _ r).continuous
    have hF' : Measurable (fun q : (CoefficientField d Λ × ℝ) × Vec d =>
        semigroupSolution g DyG q.1.1 q.1.2 q.2 *
          (homogenizedHeatKernel (homogenizedMatrix P) s' (x - q.2) -
            homogenizedHeatKernel (homogenizedMatrix P) s (x - q.2))) :=
      (hJ.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).mul
        (((hkc s').measurable.comp (measurable_const.sub measurable_snd)).sub
          ((hkc s).measurable.comp (measurable_const.sub measurable_snd)))
    exact (hF'.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (Vec d)))).measurable
  have hYm : AEMeasurable (fun a => |(∫ t in (0 : ℝ)..T, ∫ y, semigroupSolution g DyG a t y *
      (homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
        homogenizedHeatKernel (homogenizedMatrix P) s (x - y))) -
      ∫ t in (1 + s')..(1 + s), semigroupSolution g DyG a t x|) P :=
    (continuous_abs.measurable.comp ((hII _ hF 0 T).sub (hII _ hut (1 + s') (1 + s)))).aemeasurable
  refine (hsum.of_le_ae hYm (Eventually.of_forall fun a =>
    (abs_le_pieces_9_69 hD hΛ hCu (fun a t ht y => hUb P g G DxG DyG hD a t ht y) x hs hss hT
      a).trans ?_)).mono_scale ?_
  · rw [← hc0def]
    linarith
  · apply le_of_eq
    rw [← hFdef]
    ring

/-! ## D0: bounded times -/

/-- **(9.65) on a bounded time range, from (9.63)**: the step "|m(1, x)| ⩽ C" of the case `d = 2`
(AKM.txt 23214; for `d > 2`, the term `|m(1, y)|` at 23196), in the form `t ∈ [1, T₀]`:
`|m(t, y)| ≤ C t^{1/2}` deterministically by (9.63), so `|m(t, y)| ≤ O_σ(C log^{1/2}(1 + t))` for
`1 ≤ t ≤ T₀`.

Filled gap: the print uses the bound at `t = 1` only; the Lean form covers `[1, T₀]`. -/
theorem estimate_9_65_bounded_time (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ) {σ : ℝ}
    (hσ : 0 < σ) {T₀ : ℝ} (hT₀ : 1 ≤ T₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG → ∀ t : ℝ, 1 ≤ t → t ≤ T₀ → ∀ y : Vec d,
        AEOsBound P (fun a => euclideanNorm (greenFirstMoment (G a) t y)) σ
          (C * Real.log (1 + t) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C0, hC0⟩ := estimate_9_63_of hE1 hΛ
  set c : ℝ := |C0| * T₀ ^ (1 / 2 : ℝ) + 1 with hcdef
  have hc : 0 < c := by rw [hcdef]; positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A : ℝ := c / Real.log 2 ^ σ⁻¹ with hAdef
  have hApos : 0 < A := div_pos hc (Real.rpow_pos_of_pos hl2 _)
  have hl2h : 0 < Real.log 2 ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hl2 _
  refine ⟨A / Real.log 2 ^ (1 / 2 : ℝ), div_pos hApos hl2h, fun P G DxG DyG hD t ht htT y => ?_⟩
  have : IsProbabilityMeasure P := hD.law.1
  have hconst : AEOsBound P (fun _ => c) σ A :=
    (osBound_of_le_const measurable_const hσ hc
      (Eventually.of_forall fun _ => le_rfl)).aeOsBound_of_ae_eq (Eventually.of_forall fun _ => rfl)
  have hmm : Measurable (fun a => euclideanNorm (greenFirstMoment (G a) t y)) :=
    continuous_euclideanNorm_vec.measurable.comp
      (measurable_greenFirstMoment hD.family.measurable_green t y)
  refine (hconst.of_le_ae hmm.aemeasurable (Eventually.of_forall fun a => ?_)).mono_scale ?_
  · have h := (hC0 G DxG DyG hD.family a t (by linarith) y).2
    have h0 : 0 ≤ t * euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) t) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h1 : t ^ (1 / 2 : ℝ) ≤ T₀ ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by linarith) htT (by norm_num)
    have h2 : C0 * t ^ (1 / 2 : ℝ) ≤ |C0| * T₀ ^ (1 / 2 : ℝ) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C0) (Real.rpow_nonneg (by linarith) _)).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
    show euclideanNorm (greenFirstMoment (G a) t y) ≤ c
    rw [hcdef]
    linarith
  · have hlog : Real.log 2 ^ (1 / 2 : ℝ) ≤ Real.log (1 + t) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hl2.le (Real.log_le_log two_pos (by linarith)) (by norm_num)
    calc A = A / Real.log 2 ^ (1 / 2 : ℝ) * Real.log 2 ^ (1 / 2 : ℝ) := by field_simp
      _ ≤ A / Real.log 2 ^ (1 / 2 : ℝ) * Real.log (1 + t) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left hlog (div_pos hApos hl2h).le


/-! ## (9.69): `T → ∞` with (9.3) (named input b23) -/

/-- b23's `u_e` for `e = Λ⁻¹e_k` (datum `a(·)e`, gradient `DyG`) is `momentSolution` (datum
`Λ⁻¹a(·)e_k` at the Lebesgue points of `a`, the measurable version of `∇_yP`) at every `t > 0`.

Filled gap: the identification of the solution `u_e` of (9.4) used with (9.3) (b23) with the
solution `momentSolution` of (9.68) to which Theorem 9.1 is applied, `e = Λ⁻¹e_k` (the datum of
(9.68) normalized to `|·| ≤ 1`). -/
theorem semigroupSolution_b23_eq {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d} (hF : IsGreenFamily G DxG DyG)
    (a : CoefficientField d Λ) (k : Fin d) {t : ℝ} (ht : 0 < t) (y : Vec d) :
    semigroupSolution (fun a y => (a y).mulVec (Λ⁻¹ • unitVector k)) DyG a t y =
      momentSolution G k a t y := by
  unfold momentSolution semigroupSolution
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [momentDatum_ae_eq a k, gradYVersion_ae_eq (hF.sliceGradY a) ht y] with z h1 h2
  rw [h1, h2]
  simp only [colField, Matrix.mulVec_smul]

/-- Linearity of (9.2) in the datum: for `e = (cΛ⁻¹)e_k`, b23's `u_e` is `c` times
`momentSolution` at every `t > 0`.

Filled gap: the identification of the solution `u_e` of (9.4) used with (9.3) (b23) with the
solution `momentSolution` of (9.68) to which Theorem 9.1 is applied, here for `e = (cΛ⁻¹)e_k` (in
Lemma 9.14 for `d = 2`, `c = 1/2`, so that `e ∈ B₁` for every `Λ ≥ 1`). -/
theorem semigroupSolution_b23_smul_eq {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d} (hF : IsGreenFamily G DxG DyG)
    (a : CoefficientField d Λ) (k : Fin d) (c : ℝ) {t : ℝ} (ht : 0 < t) (y : Vec d) :
    semigroupSolution (fun a y => (a y).mulVec ((c * Λ⁻¹) • unitVector k)) DyG a t y =
      c * momentSolution G k a t y := by
  rw [← semigroupSolution_b23_eq hF a k ht y]
  unfold semigroupSolution
  rw [mul_neg, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [mul_smul, Matrix.mulVec_smul, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **(9.69)**, AKM.txt 23202–23256: for `0 < s < s'` and every `x`,
`(φ_e ∗ P̄(s', ·) − φ_e ∗ P̄(s, ·))(x) − ∫_{1+s'}^{1+s} u_e(t, x) dt = O_σ(C)`, with `e = Λ⁻¹e_k`
and `u_e = momentSolution G k` (so that `∂ₜm·e_k = Λ u_e`, `deriv_greenMoment_eq`), for any
corrector `φ_e` (its additive constant cancels). Printed step proved; inputs open (Proposition
E.1, Theorem 9.1, Lemma 9.6, b23).

Filled gaps: "sending T → ∞" in an `O_σ` bound by Fatou's lemma (`aeOsBound_abs_of_tendsto`, along
`T = n + 3`); `e = Λ⁻¹e_k` and b23's `u_e` identified with `momentSolution`
(`semigroupSolution_b23_eq`); the identity for `t ∈ [1, 2)` by (9.8) (`estimate_identity_9_69`). -/
theorem estimate_9_69_of (hE1 : propositionE1_statement d Λ) (h91 : theorem_9_1_statement)
    (h96 : lemma_9_6_statement) (hb23 : correctorRepresentation_9_3_statement d Λ)
    (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG → ∀ (k : Fin d) (φ : Corrector P (Λ⁻¹ • unitVector k))
        (x : Vec d) (s s' : ℝ), 0 < s → s < s' →
        AEOsBound P (fun a => |(∫ y, φ.potential a y *
            (homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
              homogenizedHeatKernel (homogenizedMatrix P) s (x - y))) -
            ∫ t in (1 + s')..(1 + s), momentSolution G k a t x|) σ C := by
  obtain ⟨A, B, hA, hB, hfin⟩ := bound_9_69_finite hE1 h91 h96 hd hΛ hσ
  refine ⟨A, hA, fun P G DxG DyG hD k φ x s s' hs hss => ?_⟩
  have hD' := isSemigroupDecayData_moment (by linarith) hD k
  have hseq : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hγ : 0 < (1 : ℝ) / 2 + (d : ℝ) / 4 := by positivity
  refine aeOsBound_abs_of_tendsto (X := fun (n : ℕ) a =>
      (∫ t in (0 : ℝ)..((n : ℝ) + 3), ∫ y, momentSolution G k a t y *
        (homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
          homogenizedHeatKernel (homogenizedMatrix P) s (x - y))) -
        ∫ t in (1 + s')..(1 + s), momentSolution G k a t x)
    (θn := fun n : ℕ => A + B * (s' - s) * ((n : ℝ) + 3) ^ (-((1 : ℝ) / 2 + (d : ℝ) / 4)))
    ?_ (fun n => ?_) ?_ hA
  · have h := hb23 hd hΛ P G DxG DyG hD (Λ⁻¹ • unitVector k) φ
    filter_upwards [h] with a ha
    obtain ⟨-, -, hT⟩ := ha x s s' hs (by linarith)
    refine Tendsto.sub_const ((hT.comp hseq).congr' (Eventually.of_forall fun n => ?_)) _
    show (∫ t in (0 : ℝ)..((n : ℝ) + 3), ∫ y,
        semigroupSolution (fun a y => (a y).mulVec (Λ⁻¹ • unitVector k)) DyG a t y *
          (homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
            homogenizedHeatKernel (homogenizedMatrix P) s (x - y))) =
      ∫ t in (0 : ℝ)..((n : ℝ) + 3), ∫ y, momentSolution G k a t y *
        (homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
          homogenizedHeatKernel (homogenizedMatrix P) s (x - y))
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    have hn : (0 : ℝ) ≤ (n : ℝ) + 3 := by positivity
    rw [uIoc_of_le hn] at ht
    have ht0 : 0 < t := ht.1
    congr 1
    funext y
    rw [semigroupSolution_b23_eq hD.family a k ht0 y]
  · have hn : (2 : ℝ) < (n : ℝ) + 3 := by
      have := n.cast_nonneg (α := ℝ)
      linarith
    exact hfin P _ G DxG _ hD' x s s' hs hss ((n : ℝ) + 3) hn
  · have h0 := (tendsto_rpow_neg_atTop hγ).comp hseq
    have h1 := (tendsto_const_nhds (x := A)).add ((tendsto_const_nhds (x := B * (s' - s))).mul h0)
    rw [mul_zero, add_zero] at h1
    exact h1

/-- **(9.69) for `e = (cΛ⁻¹)e_k`, `0 < c ≤ 1`** (the normalization R1 of Lemma 9.14 for `d = 2`
takes `c = 1/2`, so that `e ∈ B₁` for every `Λ ≥ 1`): for `0 < s < s'` and every `x`,
`(φ_e ∗ P̄(s', ·) − φ_e ∗ P̄(s, ·))(x) − c ∫_{1+s'}^{1+s} u(t, x) dt = O_σ(C)` with
`u = momentSolution G k`, for any corrector `φ_e`. Printed step proved; inputs open (Proposition
E.1, Theorem 9.1, Lemma 9.6, b23).

Filled gaps: "sending T → ∞" in an `O_σ` bound by Fatou's lemma (`aeOsBound_abs_of_tendsto`, along
`T = n + 3`); `e = (cΛ⁻¹)e_k` and b23's `u_e = c·momentSolution` by linearity of (9.2) in the datum
(`semigroupSolution_b23_smul_eq`); the identity for `t ∈ [1, 2)` by (9.8)
(`estimate_identity_9_69`). -/
theorem estimate_9_69_smul_of (hE1 : propositionE1_statement d Λ) (h91 : theorem_9_1_statement)
    (h96 : lemma_9_6_statement) (hb23 : correctorRepresentation_9_3_statement d Λ)
    (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Measure (CoefficientField d Λ))
      (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFunctionData P G DxG DyG → ∀ (k : Fin d) (c : ℝ), 0 < c → c ≤ 1 →
        ∀ (φ : Corrector P ((c * Λ⁻¹) • unitVector k)) (x : Vec d) (s s' : ℝ), 0 < s → s < s' →
        AEOsBound P (fun a => |(∫ y, φ.potential a y *
            (homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
              homogenizedHeatKernel (homogenizedMatrix P) s (x - y))) -
            c * ∫ t in (1 + s')..(1 + s), momentSolution G k a t x|) σ C := by
  obtain ⟨A, B, hA, hB, hfin⟩ := bound_9_69_finite hE1 h91 h96 hd hΛ hσ
  refine ⟨A, hA, fun P G DxG DyG hD k c hc0 hc1 φ x s s' hs hss => ?_⟩
  have hD' := isSemigroupDecayData_moment (by linarith) hD k
  have hseq : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hγ : 0 < (1 : ℝ) / 2 + (d : ℝ) / 4 := by positivity
  set K : Vec d → ℝ := fun y => homogenizedHeatKernel (homogenizedMatrix P) s' (x - y) -
    homogenizedHeatKernel (homogenizedMatrix P) s (x - y) with hK
  have hX : ∀ (T : ℝ), 0 ≤ T → ∀ a, (∫ t in (0 : ℝ)..T, ∫ y,
      semigroupSolution (fun a y => (a y).mulVec ((c * Λ⁻¹) • unitVector k)) DyG a t y * K y) =
      c * ∫ t in (0 : ℝ)..T, ∫ y, momentSolution G k a t y * K y := by
    intro T hT a
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [uIoc_of_le hT] at ht
    rw [← integral_const_mul]
    congr 1
    funext y
    rw [semigroupSolution_b23_smul_eq hD.family a k c ht.1 y, mul_assoc]
  have hlimA : Tendsto (fun n : ℕ => c * (A + B * (s' - s) *
      ((n : ℝ) + 3) ^ (-((1 : ℝ) / 2 + (d : ℝ) / 4)))) atTop (𝓝 (c * A)) := by
    have h0 := (tendsto_rpow_neg_atTop hγ).comp hseq
    have h1 := (tendsto_const_nhds (x := A)).add ((tendsto_const_nhds (x := B * (s' - s))).mul h0)
    rw [mul_zero, add_zero] at h1
    exact h1.const_mul c
  refine (aeOsBound_abs_of_tendsto (X := fun (n : ℕ) a =>
      (∫ t in (0 : ℝ)..((n : ℝ) + 3), ∫ y,
        semigroupSolution (fun a y => (a y).mulVec ((c * Λ⁻¹) • unitVector k)) DyG a t y * K y) -
        c * ∫ t in (1 + s')..(1 + s), momentSolution G k a t x)
    (θn := fun n : ℕ => c * (A + B * (s' - s) * ((n : ℝ) + 3) ^ (-((1 : ℝ) / 2 + (d : ℝ) / 4))))
    ?_ (fun n => ?_) hlimA (mul_pos hc0 hA)).mono_scale ?_
  · have h := hb23 hd hΛ P G DxG DyG hD ((c * Λ⁻¹) • unitVector k) φ
    filter_upwards [h] with a ha
    obtain ⟨-, -, hT⟩ := ha x s s' hs (by linarith)
    exact (hT.comp hseq).sub_const _
  · have hn : (2 : ℝ) < (n : ℝ) + 3 := by
      have := n.cast_nonneg (α := ℝ)
      linarith
    have h := (hfin P _ G DxG _ hD' x s s' hs hss ((n : ℝ) + 3) hn).const_mul hc0
    have he : (fun a => |(∫ t in (0 : ℝ)..((n : ℝ) + 3), ∫ y,
        semigroupSolution (fun a y => (a y).mulVec ((c * Λ⁻¹) • unitVector k)) DyG a t y * K y) -
        c * ∫ t in (1 + s')..(1 + s), momentSolution G k a t x|) =
        fun a => c * |(∫ t in (0 : ℝ)..((n : ℝ) + 3), ∫ y, momentSolution G k a t y * K y) -
          ∫ t in (1 + s')..(1 + s), momentSolution G k a t x| := by
      funext a
      rw [hX _ (by positivity) a, ← mul_sub, abs_mul, abs_of_pos hc0]
    rw [he]
    exact h
  · exact mul_le_of_le_one_left hA.le hc1

end Lemma914

end QSH
