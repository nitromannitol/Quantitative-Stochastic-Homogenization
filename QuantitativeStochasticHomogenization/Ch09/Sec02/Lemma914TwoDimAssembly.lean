import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma914TwoDimLimit
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma914TwoDimKernel
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma914Bound
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma915Two
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma918Bridges
import QuantitativeStochasticHomogenization.Ch04.Sec06.Remark428Statement
import QuantitativeStochasticHomogenization.Ch03.Sec03.HarmonicApproximationData
import QuantitativeStochasticHomogenization.Ch09.Sec02.MeasurableCorrectorsProof

/-!
# Lemma 9.14 for `d = 2`: (9.65) from (9.69), (4.7) and Remark 4.28

Armstrong–Kuusi–Mourrat, AKM.txt 23207–23214:

"Once we prove (9.69), we may apply (4.7) and Remark 4.28 obtain that, in dimension d = 2, for
every x ∈ Rd and s′ ⩾ s ⩾ 1, ∫_{1+s′}^{1+s} u_e(t, x) dt = O_σ(C log^{1/2}(2 + s′/s)). As
u_e(t, x) = ∂_t m(t, x) · e and |m(1, x)| ⩽ C, this gives us (9.65) in the case d = 2."

(The extraction loses the primes, the `Φ`s and the integral signs; restored as above.)

| book step (AKM.txt) | Lean | status |
|---|---|---|
| 23207–23212: Remark 4.28 at `f = P̄(1, ·)` (with `P̄(r², ·) = f_r`) | `comparison_of_remark428`, `homogenizedHeatKernel_sq_eq` | printed step proved; input b23b open |
| 23207–23212: (4.7) at the centre `x` between the scales `1` and `√s′` | `Lemma915.scale_centre_two` (scales `1 → 2` by (4.148)'s argument with (4.2), `2 → √s′` by (4.147), qa-269 form, by the stationarity transfer; filled gap 5) | proved from team A's (4.147), open |
| 23207–23212: the display `∫_{1+s′}^{1+s} u_e = O_σ(C log^{1/2}(2 + s′/s))`, used at `s = 1` | `exists_corrector_bound`, `estimate_9_69_smul_of` | printed step proved; inputs open |
| 23213–23214: "As u_e = ∂_t m · e and \|m(1, x)\| ⩽ C, this gives us (9.65) in the case d = 2" | `abs_greenMoment_coord_le`, `estimate_9_65_two_of` | printed step proved; inputs open |
| Lemma 9.14 | `lemma_9_14_of` (`d > 2`: `lemma_9_14_three_le_of`) | printed steps proved; inputs open (E.1, Theorem 9.1, Lemma 9.6, b23, b23b, (4.147)) |

Filled gaps:
1. Uniformity in the law (ruling D5-unif): the print applies Remark 4.28 to `f = P̄(1, ·)`, the kernel
   of `ā`, which depends on the law, with a constant independent of the law. (4.169) is used in its
   bounded-class form (b23b), and `P̄_A(1, ·)` lies in the class with one `M(2, Λ)` for every
   `1 ≤ A ≤ Λ` (`homogenizedHeatKernel_one_class_le`, `Lemma914TwoDimKernel.lean`).
2. R1: `e = (2Λ)⁻¹e_k`, so that `e ∈ B₁` for every `Λ ≥ 1`. b23's `u_e` is `½·momentSolution`
   (`semigroupSolution_b23_smul_eq`), the same identification as in `semigroupSolution_b23_eq`.
3. The print uses the display at `s = 1` only. `∫₁² u_e` and `|m(1, x)| ⩽ C` are folded into
   `|m(2, x)| ⩽ C√2` by (9.63). For `t ≤ 3`, (9.63) is used directly (`estimate_9_65_bounded_time`).
4. `Λ = 1`: every coefficient field is the identity and `0` is a corrector (`QSH.zeroCorrectorOne`,
   `MeasurableCorrectorsProof.lean`).
   The corrector term then vanishes and neither (4.7) nor Remark 4.28 is used.
5. (4.7) below its printed range: (4.7) is printed for `r ∈ [2, ∞)` (AKM.txt 8281–8291), and the
   print applies it at `r = √s′ ≥ 1` (here between the scales `1` and `√(t − 1)`).
   `Lemma915.scale_centre_two` goes from scale `1` to `2` by the argument of (4.148) with (4.2)
   (AKM.txt 11650–11689; `aeOsBound_abs_heatAverage_sub_log`), and from `2` to `√(t − 1)` by
   (4.147). The same tools; the fill is marked in `Lemma915Two`'s route table.
-/

open MeasureTheory Set Filter
open scoped Topology Matrix Interval

noncomputable section

namespace QSH

namespace Lemma914

open SemigroupRegularity GreenGradientVersion

/-! ## `P̄(r², ·) = f_r` for `f = P̄(1, ·)` in `d = 2` -/

/-- **The parabolic scaling of `P̄` in `d = 2`**: `P̄(r², w) = r^{−2} P̄(1, w/r)`, i.e.
`P̄(r², ·) = f_r` with `f = P̄(1, ·)` and `f_r(x) = r^{−2} f(x/r)` as in Remark 4.28. -/
theorem homogenizedHeatKernel_sq_eq (A : Mat 2) {r : ℝ} (hr : 0 < r) (w : Vec 2) :
    homogenizedHeatKernel A (r ^ 2) w = r ^ (-2 : ℝ) * homogenizedHeatKernel A 1 (r⁻¹ • w) := by
  unfold homogenizedHeatKernel
  have e1 : (-((2 : ℕ) : ℝ) / 2) = -1 := by norm_num
  have hr2 : (0 : ℝ) < r ^ 2 := by positivity
  have e2 : dot (r⁻¹ • w) (A⁻¹ *ᵥ (r⁻¹ • w)) = (r ^ 2)⁻¹ * dot w (A⁻¹ *ᵥ w) := by
    simp only [Matrix.mulVec_smul, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have e3 : -dot w (A⁻¹ *ᵥ w) / (4 * r ^ 2) = -((r ^ 2)⁻¹ * dot w (A⁻¹ *ᵥ w)) / (4 * 1) := by
    field_simp
  have e4 : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
    rw [Real.rpow_neg hr.le, Real.rpow_two]
  simp only [Nat.cast_ofNat] at e1 ⊢
  rw [e1, Real.rpow_neg_one, Real.rpow_neg_one, e2, e3, e4, mul_one, mul_inv]
  ring

/-! ## The comparison step: Remark 4.28 at `f = P̄(1, ·)`, uniformly in `ā` -/

/-- **Remark 4.28 at `f = P̄(1, ·)`** (AKM.txt 23207–23212): for `s ∈ (0, 2)` there is `C`, chosen
before the law, such that for the correctors `φ_e` of homogenization data, `e ∈ B₁`, `r ≥ 1` and
every `x`, `|(φ_e ∗ Φ_r)(x) − (φ_e ∗ P̄(r², ·))(x)| ≤ O_s(C)`. From `remark_4_28_statement` (b23b,
bounded-class form) and `P̄(r², ·) = f_r` (`homogenizedHeatKernel_sq_eq`).

Filled gap: the print applies Remark 4.28 to `f = P̄(1, ·)`, which depends on the law through `ā`,
with a constant independent of the law; `P̄_A(1, ·)` lies in the bounded class with one
`M(2, Λ)` for every `1 ≤ A ≤ Λ` (`homogenizedHeatKernel_one_class_le`), and the hypotheses
`H²`, `∫ f = 1`, (A1), (A2) hold (`isSobolevFamily_homogenizedHeatKernel_one`,
`integral_homogenizedHeatKernel`, …). -/
theorem comparison_of_remark428 (h428 : remark_4_28_statement) {Λ : ℝ} (hΛ : 1 ≤ Λ) {s : ℝ}
    (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
      ∀ r : ℝ, 1 ≤ r → ∀ x : Vec 2,
        (∀ᵐ a ∂P, Integrable (fun z => heatKernel x r z * (S.corrector e).potential a z) volume ∧
          Integrable (fun z => homogenizedHeatKernel (homogenizedMatrix P) (r ^ 2) (x - z) *
            (S.corrector e).potential a z) volume) ∧
        AEOsBound P (fun a => |(∫ z, heatKernel x r z * (S.corrector e).potential a z) -
            ∫ z, homogenizedHeatKernel (homogenizedMatrix P) (r ^ 2) (x - z) *
              (S.corrector e).potential a z|) s C := by
  obtain ⟨M, hM⟩ := homogenizedHeatKernel_one_class_le (d := 2) (by linarith : (0 : ℝ) < Λ)
  obtain ⟨C, hC, h⟩ := h428 Λ hΛ M s hs0 hs2
  refine ⟨C, hC, fun P hP S e he r hr x => ?_⟩
  obtain ⟨hsymm, hA⟩ := Estimate970.homogenizedMatrix_symm_bounds hP hΛ
  have hΛ0 : (0 : ℝ) < Λ := by linarith
  have hres := h (homogenizedHeatKernel (homogenizedMatrix P) 1)
    (fun l => l.foldr coordinateDerivative (homogenizedHeatKernel (homogenizedMatrix P) 1))
    (isSobolevFamily_homogenizedHeatKernel_one hsymm hA hΛ0)
    (integral_homogenizedHeatKernel hsymm hA one_pos)
    (fun i => integrable_coordinateDerivative_homogenizedHeatKernel_one hsymm hA hΛ0 i)
    (integrable_euclideanNorm_mul_homogenizedHeatKernel_one hsymm hA hΛ0)
    (hM _ hsymm hA) P hP S e he r hr x
  have hr0 : 0 < r := by linarith
  have hsc : ∀ z : Vec 2, r ^ (-2 : ℝ) *
      homogenizedHeatKernel (homogenizedMatrix P) 1 (r⁻¹ • (x - z)) =
      homogenizedHeatKernel (homogenizedMatrix P) (r ^ 2) (x - z) := fun z =>
    (homogenizedHeatKernel_sq_eq _ hr0 _).symm
  simp only [hsc] at hres
  exact hres

/-! ## The bound on `φ_e ∗ (P̄(t − 1, ·) − P̄(1, ·))` -/

theorem euclideanNorm_half_inv_smul_unitVector_lt {Λ : ℝ} (hΛ : 1 ≤ Λ) (k : Fin 2) :
    euclideanNorm (((1 : ℝ) / 2 * Λ⁻¹) • unitVector k : Vec 2) < 1 := by
  have hsm : euclideanSq (((1 : ℝ) / 2 * Λ⁻¹) • unitVector k : Vec 2) =
      ((1 : ℝ) / 2 * Λ⁻¹) ^ 2 * euclideanSq (unitVector k : Vec 2) := by
    simp only [euclideanSq, dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hu : euclideanSq (unitVector k : Vec 2) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  have hΛ0 : 0 < Λ := by linarith
  have hc : (1 : ℝ) / 2 * Λ⁻¹ ≤ 1 / 2 := by
    have : Λ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΛ
    nlinarith [inv_pos.2 hΛ0]
  unfold euclideanNorm
  rw [hsm, hu, mul_one, Real.sqrt_sq (by positivity)]
  linarith

/-- **The corrector term of (9.69) at `s = 1`, `s′ = t − 1`**: for `e = (2Λ)⁻¹e_k` (R1) a corrector
`φ_e` and, for `t > 3`, a random variable `W ≥ |(φ_e ∗ (P̄(t − 1, ·) − P̄(1, ·)))(y)|` with
`W ≤ O_σ(K(log^{1/2} t + 1))`. For `Λ > 1`: Remark 4.28 at `r = √(t − 1)` and `r = 1`
(`comparison_of_remark428`) and (4.7) at the centre `y` between the scales `1` and `√(t − 1)`
(`Lemma915.scale_centre_two`, from (4.147), team A's Proposition 4.27, at a general centre by the
stationarity transfer). For `Λ = 1`: the zero corrector, `W = 0`.

Filled gaps: `Λ = 1` is not separated in the print; the corrector is `0` there
(`QSH.zeroCorrectorOne`, `MeasurableCorrectorsProof.lean`). R1: `e = (2Λ)⁻¹e_k ∈ B₁`, which is
where `B₁` is needed (`euclideanNorm_half_inv_smul_unitVector_lt`). (4.7) below its printed range
`r ≥ 2` (AKM.txt 8281–8291): `Lemma915.scale_centre_two` goes from scale `1` to `2` by the argument
of (4.148) with (4.2) (AKM.txt 11650–11689) and from `2` to `√(t − 1)` by (4.147). -/
theorem exists_corrector_bound (h428 : remark_4_28_statement) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (h427 : 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r))))
    {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P → ∀ k : Fin 2,
      ∃ φ : Corrector P (((1 : ℝ) / 2 * Λ⁻¹) • unitVector k), ∀ (y : Vec 2) (t : ℝ), 3 < t →
        ∃ W : CoefficientField 2 Λ → ℝ,
          AEOsBound P W σ (K * (Real.sqrt (Real.log t) + 1)) ∧
          ∀ᵐ a ∂P, |∫ z, φ.potential a z *
              (homogenizedHeatKernel (homogenizedMatrix P) (t - 1) (y - z) -
                homogenizedHeatKernel (homogenizedMatrix P) 1 (y - z))| ≤ W a := by
  have hσ0 := hσ.1
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases hΛ.eq_or_lt with h1 | hΛ1
  · subst h1
    refine ⟨1 / Real.log 2 ^ σ⁻¹, by positivity, fun P hP k =>
      ⟨QSH.zeroCorrectorOne P _, fun y t ht => ⟨fun _ => 0, ?_, ?_⟩⟩⟩
    · have := hP.1
      have h0 := (osBound_of_le_const (P := P) (X := fun _ => (0 : ℝ)) measurable_const hσ0
        one_pos (Eventually.of_forall fun _ => zero_le_one)).aeOsBound_of_ae_eq
          (Eventually.of_forall fun _ => rfl)
      refine h0.mono_scale ?_
      have hL : 1 ≤ Real.sqrt (Real.log t) + 1 := by linarith [Real.sqrt_nonneg (Real.log t)]
      exact le_mul_of_one_le_right (by positivity) hL
    · exact Eventually.of_forall fun a => by simp [QSH.zeroCorrectorOne]
  obtain ⟨Cc, hCc, hc⟩ := comparison_of_remark428 h428 hΛ hσ.1 hσ.2
  obtain ⟨Cm, hCm, hm⟩ := Lemma915.scale_centre_two hΛ1 (h427 hΛ1) (le_max_right σ 1)
    (max_lt hσ.2 (by norm_num))
  set κ : ℝ := 2 * (2 : ℝ) ^ σ⁻¹ with hκ
  set E : ℝ := (2 * Real.exp 1 - 1) ^ σ⁻¹ with hE
  have he1 : 0 < 2 * Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hE0 : 0 < E := Real.rpow_pos_of_pos he1 _
  have hκ0 : 0 < κ := by positivity
  refine ⟨κ * (κ * (Cc + E * Cm) + Cc), by positivity, fun P hP k => ?_⟩
  have := hP.1
  obtain ⟨S⟩ := homogenizationDataExists 2 le_rfl Λ hΛ1 P hP
  have he := euclideanNorm_half_inv_smul_unitVector_lt hΛ k
  refine ⟨S.corrector _, fun y t ht => ?_⟩
  set ρ := Real.sqrt (t - 1) with hρ
  have hρ1 : 1 ≤ ρ := by
    have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ t - 1 by linarith)
    rwa [Real.sqrt_one] at h
  have hρsq : ρ ^ 2 = t - 1 := Real.sq_sqrt (by linarith)
  have h2 := hc P hP S _ he ρ hρ1 y
  have h4 := hc P hP S _ he 1 le_rfl y
  have h3 := (hm P hP _ he (S.corrector _) y y ρ hρ1).mono_exponent hσ0 (le_max_left σ 1)
  refine ⟨_, ((h2.2.add_le_sum h3).add_le_sum h4.2).mono_scale ?_, ?_⟩
  · have hz : euclideanNorm (y - y) = 0 := by simp [euclideanNorm, euclideanSq, dot]
    rw [hz, zero_div, add_zero, mul_one, hρsq, show 1 + (t - 1) = t by ring]
    set L := Real.sqrt (Real.log t) + 1
    have hL : 1 ≤ L := by linarith [Real.sqrt_nonneg (Real.log t)]
    have hCl : Cc ≤ Cc * L := le_mul_of_one_le_right hCc.le hL
    calc κ * (κ * (Cc + E * (Cm * L)) + Cc) ≤ κ * (κ * (Cc * L + E * (Cm * L)) + Cc * L) := by
          gcongr
      _ = κ * (κ * (Cc + E * Cm) + Cc) * L := by ring
  · filter_upwards [h2.1, h4.1] with a ha2 ha4
    rw [hρsq] at ha2
    rw [one_pow] at ha4
    rw [hρsq, one_pow]
    have hsplit : (∫ z, (S.corrector (((1 : ℝ) / 2 * Λ⁻¹) • unitVector k)).potential a z *
        (homogenizedHeatKernel (homogenizedMatrix P) (t - 1) (y - z) -
          homogenizedHeatKernel (homogenizedMatrix P) 1 (y - z))) =
        (∫ z, homogenizedHeatKernel (homogenizedMatrix P) (t - 1) (y - z) *
          (S.corrector (((1 : ℝ) / 2 * Λ⁻¹) • unitVector k)).potential a z) -
        ∫ z, homogenizedHeatKernel (homogenizedMatrix P) 1 (y - z) *
          (S.corrector (((1 : ℝ) / 2 * Λ⁻¹) • unitVector k)).potential a z := by
      rw [← integral_sub ha2.2 ha4.2]
      congr 1
      funext z
      ring
    rw [hsplit]
    set A' := ∫ z, heatKernel y ρ z *
      (S.corrector (((1 : ℝ) / 2 * Λ⁻¹) • unitVector k)).potential a z
    set A1 := ∫ z, heatKernel y 1 z *
      (S.corrector (((1 : ℝ) / 2 * Λ⁻¹) • unitVector k)).potential a z
    set B' := ∫ z, homogenizedHeatKernel (homogenizedMatrix P) (t - 1) (y - z) *
      (S.corrector (((1 : ℝ) / 2 * Λ⁻¹) • unitVector k)).potential a z
    set B1 := ∫ z, homogenizedHeatKernel (homogenizedMatrix P) 1 (y - z) *
      (S.corrector (((1 : ℝ) / 2 * Λ⁻¹) • unitVector k)).potential a z
    have i1 := le_abs_self (A' - B')
    have i2 := neg_abs_le (A' - B')
    have i3 := le_abs_self (A1 - A')
    have i4 := neg_abs_le (A1 - A')
    have i5 := le_abs_self (A1 - B1)
    have i6 := neg_abs_le (A1 - B1)
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ## (9.65) for `d = 2` -/

/-- **The deterministic part**: for `t > 2`, `m_k(t) = m_k(2) + Λ∫₂ᵗ u_k`, `|m(2)| ≤ C₀√2` by
(9.63), and `|∫₂ᵗ u_k| ≤ 2(|B − ½∫_{1+(t−1)}^{1+1} u_k| + |B|)` for every `B`. -/
theorem abs_greenMoment_coord_le {d : ℕ} {Λ : ℝ} (hE1 : propositionE1_statement d Λ)
    (hΛ : 1 ≤ Λ) {C0 : ℝ}
    (hC0 : ∀ (G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ)
      (DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d),
      IsGreenFamily G DxG DyG → ∀ a, ∀ t : ℝ, 0 < t → ∀ y : Vec d,
        DifferentiableAt ℝ (fun τ => greenFirstMoment (G a) τ y) t ∧
        euclideanNorm (greenFirstMoment (G a) t y) +
            t * euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) t) ≤
          C0 * t ^ (1 / 2 : ℝ))
    {G : CoefficientField d Λ → ℝ → Vec d → Vec d → ℝ}
    {DxG DyG : CoefficientField d Λ → ℝ → Vec d → Vec d → Vec d} (hF : IsGreenFamily G DxG DyG)
    (a : CoefficientField d Λ) {t : ℝ} (ht : 2 < t) (y : Vec d) (k : Fin d) (B : ℝ) :
    |greenFirstMoment (G a) t y k| ≤ |C0| * 2 ^ (1 / 2 : ℝ) + 2 * Λ *
      (|B - 1 / 2 * ∫ τ in (1 + (t - 1))..(1 + 1), momentSolution G k a τ y| + |B|) := by
  have hΛ0 : 0 < Λ := by linarith
  have e1 := greenMoment_coord_sub_eq hE1 hΛ hF a two_pos ht y k
  rw [integral_const_mul] at e1
  set I := ∫ s in Ioc 2 t, momentSolution G k a s y with hI
  set J := ∫ τ in (1 + (t - 1))..(1 + 1), momentSolution G k a τ y with hJ
  have eJ : J = -I := by
    rw [hJ, show 1 + (t - 1) = t by ring, show (1 : ℝ) + 1 = 2 by norm_num,
      intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht.le]
  have h2 := (hC0 G DxG DyG hF a 2 two_pos y).2
  have hcoord : |greenFirstMoment (G a) 2 y k| ≤ euclideanNorm (greenFirstMoment (G a) 2 y) :=
    Real.abs_le_sqrt (sq_apply_le_euclideanSq_hk _ k)
  have hd0 : 0 ≤ 2 * euclideanNorm (deriv (fun τ => greenFirstMoment (G a) τ y) 2) :=
    mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have hC : C0 * 2 ^ (1 / 2 : ℝ) ≤ |C0| * 2 ^ (1 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hm2 : |greenFirstMoment (G a) 2 y k| ≤ |C0| * 2 ^ (1 / 2 : ℝ) := by linarith
  have hJb : |J| ≤ 2 * (|B - 1 / 2 * J| + |B|) := by
    have h := abs_add_le (1 / 2 * J - B) B
    rw [sub_add_cancel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sub_comm] at h
    linarith
  have e2 : greenFirstMoment (G a) t y k = greenFirstMoment (G a) 2 y k + Λ * I := by linarith
  have h3 := abs_add_le (greenFirstMoment (G a) 2 y k) (Λ * I)
  rw [abs_mul, abs_of_pos hΛ0, ← e2] at h3
  have hIJ : |I| = |J| := by rw [eJ, abs_neg]
  rw [hIJ] at h3
  have h4 := mul_le_mul_of_nonneg_left hJb hΛ0.le
  linarith

/-- **(9.65) for `d = 2`**, AKM.txt 23207–23214: for `σ ∈ (0, 2)` there is `C` such that
`|m(t, y)| ≤ O_σ(C log^{1/2}(1 + t))` for `t ≥ 1`. For `t ≤ 3`, (9.63)
(`estimate_9_65_bounded_time`); for `t > 3`, `m_k(t) = m_k(2) + Λ∫₂ᵗ ∂ₜm_k/Λ`, (9.69) at `s = 1`,
`s′ = t − 1` for `e = (2Λ)⁻¹e_k` (`estimate_9_69_smul_of`) and the corrector term by (4.7) and
Remark 4.28 (`exists_corrector_bound`). Printed step proved; inputs open (Proposition E.1,
Theorem 9.1, Lemma 9.6, b23, b23b, Proposition 4.27).

Filled gaps: the print uses the display at `s = 1` only, with `∫₁² u` and `|m(1, x)| ≤ C` folded
into `|m(2, x)| ≤ C√2` (9.63); `e = (2Λ)⁻¹e_k` (R1), so that `e ∈ B₁` for every `Λ ≥ 1`, with
`u_e = ½·momentSolution` (`semigroupSolution_b23_smul_eq`); Remark 4.28 at `f = P̄(1, ·)` uniformly
in `ā` (`comparison_of_remark428`); `Λ = 1` by the zero corrector. -/
theorem estimate_9_65_two_of {Λ : ℝ} (hE1 : propositionE1_statement 2 Λ)
    (h91 : theorem_9_1_statement) (h96 : lemma_9_6_statement)
    (hb23 : correctorRepresentation_9_3_statement 2 Λ) (h428 : remark_4_28_statement)
    (h427 : 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r))))
    (hΛ : 1 ≤ Λ) {σ : ℝ} (hσ : σ ∈ Ioo (0 : ℝ) 2) :
    ∃ C : ℝ, ∀ (P : Measure (CoefficientField 2 Λ))
      (G : CoefficientField 2 Λ → ℝ → Vec 2 → Vec 2 → ℝ)
      (DxG DyG : CoefficientField 2 Λ → ℝ → Vec 2 → Vec 2 → Vec 2),
      IsGreenFunctionData P G DxG DyG → ∀ t : ℝ, 1 ≤ t → ∀ y : Vec 2,
        AEOsBound P (fun a => euclideanNorm (greenFirstMoment (G a) t y)) σ
          (C * dimLog 2 (1 + t)) := by
  have hσ0 := hσ.1
  obtain ⟨C0, hC0⟩ := estimate_9_63_of hE1 hΛ
  obtain ⟨C₁, hC₁, h69⟩ := estimate_9_69_smul_of hE1 h91 h96 hb23 le_rfl hΛ hσ
  obtain ⟨K, hK, hW⟩ := exists_corrector_bound h428 hΛ h427 hσ
  obtain ⟨C3, hC3, hbt⟩ := estimate_9_65_bounded_time hE1 hΛ hσ0 (T₀ := 3) (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hΛ0 : 0 < Λ := by linarith
  set κ : ℝ := 2 * (2 : ℝ) ^ σ⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  set c0 : ℝ := |C0| * 2 ^ (1 / 2 : ℝ) + 1 with hc0
  have hc0pos : 0 < c0 := by positivity
  set A : ℝ := c0 / Real.log 2 ^ σ⁻¹ with hA
  have hA0 : 0 < A := by positivity
  set Kk : ℝ := κ * (A + 2 * Λ * (κ * (C₁ + K))) with hKk
  have hKk0 : 0 < Kk := by positivity
  have hl4 : 0 < Real.sqrt (Real.log 4) := Real.sqrt_pos.2 (Real.log_pos (by norm_num))
  refine ⟨max C3 (κ ^ 2 * Kk * (1 + 1 / Real.sqrt (Real.log 4))),
    fun P G DxG DyG hD t ht y => ?_⟩
  have := hD.law.1
  have hdl : dimLog 2 (1 + t) = Real.log (1 + t) ^ (1 / 2 : ℝ) := by simp [dimLog]
  rw [hdl]
  have hlg0 : 0 ≤ Real.log (1 + t) ^ (1 / 2 : ℝ) := Real.rpow_nonneg
    (Real.log_nonneg (by linarith)) _
  rcases le_or_gt t 3 with ht3 | ht3
  · exact (hbt P G DxG DyG hD t ht ht3 y).mono_scale
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlg0)
  set L := Real.sqrt (Real.log t) + 1 with hLdef
  have hL1 : 1 ≤ L := by linarith [Real.sqrt_nonneg (Real.log t)]
  have hmk : ∀ k : Fin 2, AEOsBound P (fun a => |greenFirstMoment (G a) t y k|) σ (Kk * L) := by
    intro k
    obtain ⟨φ, hφ⟩ := hW P hD.law k
    obtain ⟨W, hWos, hWle⟩ := hφ y t ht3
    have hX1 := h69 P G DxG DyG hD k (1 / 2) (by norm_num) (by norm_num) φ y 1 (t - 1) one_pos
      (by linarith)
    have hconst : AEOsBound P (fun _ => c0) σ A :=
      (osBound_of_le_const measurable_const hσ0 hc0pos
        (Eventually.of_forall fun _ => le_rfl)).aeOsBound_of_ae_eq
          (Eventually.of_forall fun _ => rfl)
    have hsum := hconst.add_le_sum
      ((hX1.add_le_sum hWos).const_mul (by positivity : (0 : ℝ) < 2 * Λ))
    have hm : AEMeasurable (fun a => |greenFirstMoment (G a) t y k|) P :=
      (continuous_abs.measurable.comp ((measurable_pi_apply k).comp
        (measurable_greenFirstMoment hD.family.measurable_green t y))).aemeasurable
    refine (hsum.of_le_ae hm ?_).mono_scale ?_
    · filter_upwards [hWle] with a ha
      have h := abs_greenMoment_coord_le hE1 hΛ hC0 hD.family a (by linarith : (2 : ℝ) < t) y k
        (∫ z, φ.potential a z * (homogenizedHeatKernel (homogenizedMatrix P) (t - 1) (y - z) -
          homogenizedHeatKernel (homogenizedMatrix P) 1 (y - z)))
      have h2 := mul_le_mul_of_nonneg_left (add_le_add_left ha
        |(∫ z, φ.potential a z * (homogenizedHeatKernel (homogenizedMatrix P) (t - 1) (y - z) -
          homogenizedHeatKernel (homogenizedMatrix P) 1 (y - z))) -
          1 / 2 * ∫ τ in (1 + (t - 1))..(1 + 1), momentSolution G k a τ y|)
        (by positivity : (0 : ℝ) ≤ 2 * Λ)
      show |greenFirstMoment (G a) t y k| ≤ c0 + 2 * Λ * (_ + W a)
      linarith
    · have hAl : A ≤ A * L := le_mul_of_one_le_right hA0.le hL1
      have hCl : C₁ ≤ C₁ * L := le_mul_of_one_le_right hC₁.le hL1
      calc κ * (A + 2 * Λ * (κ * (C₁ + K * L))) ≤ κ * (A * L + 2 * Λ * (κ * (C₁ * L + K * L))) := by
            gcongr
        _ = Kk * L := by rw [hKk]; ring
  have hsum := aeOsBound_finset_sum_of_pos Finset.univ hσ0 (by positivity : 0 < Kk * L)
    fun k _ => hmk k
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hmn : AEMeasurable (fun a => euclideanNorm (greenFirstMoment (G a) t y)) P :=
    (continuous_euclideanNorm_vec.measurable.comp
      (measurable_greenFirstMoment hD.family.measurable_green t y)).aemeasurable
  refine (hsum.of_le_ae hmn (Eventually.of_forall fun a =>
    PDE.vecEuclideanNorm_le_sum_abs _)).mono_scale ?_
  set lg := Real.log (1 + t) ^ (1 / 2 : ℝ) with hlg
  have hlt : Real.sqrt (Real.log t) ≤ lg := by
    rw [hlg, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (Real.log_le_log (by linarith) (by linarith))
  have h4 : Real.sqrt (Real.log 4) ≤ lg := by
    rw [hlg, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by linarith))
  have hL : L ≤ (1 + 1 / Real.sqrt (Real.log 4)) * lg := by
    have h1 : 1 ≤ lg / Real.sqrt (Real.log 4) := (one_le_div hl4).2 h4
    have e : (1 + 1 / Real.sqrt (Real.log 4)) * lg = lg + lg / Real.sqrt (Real.log 4) := by ring
    rw [e, hLdef]
    linarith
  calc (2 * 2 ^ σ⁻¹) ^ 2 * (Kk * L) = κ ^ 2 * Kk * L := by rw [hκ]; ring
    _ ≤ κ ^ 2 * Kk * ((1 + 1 / Real.sqrt (Real.log 4)) * lg) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
    _ = κ ^ 2 * Kk * (1 + 1 / Real.sqrt (Real.log 4)) * lg := by ring
    _ ≤ max C3 (κ ^ 2 * Kk * (1 + 1 / Real.sqrt (Real.log 4))) * lg :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hlg0

/-! ## Lemma 9.14 -/

/-- **Lemma 9.14** (AKM.txt 23129–23256): `d > 2` from `lemma_9_14_three_le_of`; `d = 2` from
(9.63), (9.64) and `estimate_9_65_two_of`. Printed steps proved; inputs open:
* `hE1`: Proposition E.1 (`propositionE1_statement`);
* `h91`: Theorem 9.1 (`theorem_9_1_statement`);
* `h96`: Lemma 9.6 (`lemma_9_6_statement`);
* `hb23`: (9.3) in the form of b23 (`correctorRepresentation_9_3_statement`), the limit `T → ∞`
  in probability (restatement b23r), used in (9.69) along an almost surely convergent subsequence;
* `h428`: Remark 4.28 in its bounded-class form, b23b (`remark_4_28_statement`);
* `h427`: (4.147) of Proposition 4.27 in the form of team A's statement qa-269, as in
  `lemma_9_15_of`. -/
theorem lemma_9_14_of
    (hE1 : ∀ d : ℕ, 2 ≤ d → ∀ Λ : ℝ, 1 ≤ Λ → propositionE1_statement d Λ)
    (h91 : theorem_9_1_statement) (h96 : lemma_9_6_statement)
    (hb23 : ∀ Λ : ℝ, correctorRepresentation_9_3_statement 2 Λ)
    (h428 : remark_4_28_statement)
    (h427 : ∀ Λ : ℝ, 1 < Λ → ∀ s : ℝ, 0 < s → s < 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField 2 Λ), LawHypotheses P →
        ∀ S : HomogenizationData P, ∀ e : Vec 2, euclideanNorm e < 1 →
        ∀ (r R : ℝ), 2 ≤ r → 2 * r ≤ R →
          (∀ᵐ a ∂P, Integrable (fun z => heatKernel 0 r z * (S.corrector e).potential a z)
              volume ∧
            Integrable (fun z => heatKernel 0 R z * (S.corrector e).potential a z) volume) ∧
          AEOsBound P (fun a => |(∫ z, heatKernel 0 r z * (S.corrector e).potential a z) -
              ∫ z, heatKernel 0 R z * (S.corrector e).potential a z|)
            s (C * Real.sqrt (Real.log (R / r)))) :
    lemma_9_14_statement := by
  intro d hd Λ hΛ
  rcases hd.eq_or_lt with h2 | h3
  · subst h2
    have hE := hE1 2 le_rfl Λ hΛ
    refine ⟨estimate_9_63_of hE hΛ, fun σ hσ => ?_⟩
    obtain ⟨C4, h4⟩ := estimate_9_64_of hE h91 le_rfl hΛ hσ
    obtain ⟨C5, h5⟩ := estimate_9_65_two_of hE h91 h96 (hb23 Λ) h428 (h427 Λ) hΛ hσ
    refine ⟨max C4 C5, fun P G DxG DyG hD t ht y => ⟨?_, ?_⟩⟩
    · exact (h4 P G DxG DyG hD t ht y).mono_scale (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by linarith) _))
    · have hdl : 0 ≤ dimLog 2 (1 + t) := by
        simp only [dimLog, lt_irrefl, ite_false]
        exact Real.rpow_nonneg (Real.log_nonneg (by linarith)) _
      exact (h5 P G DxG DyG hD t ht y).mono_scale
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hdl)
  · exact lemma_9_14_three_le_of (hE1 d hd Λ hΛ) h91 h3 hΛ

end Lemma914

end QSH
