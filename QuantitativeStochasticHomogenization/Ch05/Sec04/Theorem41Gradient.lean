import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Inputs
import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Polarization
import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenProved
import QuantitativeStochasticHomogenization.Ch05.Sec03.CoarseFluxDefectMeasurability
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma417
import QuantitativeStochasticHomogenization.Ch04.Opening.Theorem41

/-!
# Theorem 4.1, (4.2) and (4.3)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Theorem 4.1, (4.2)–(4.3), and Step 1 of its proof. Fix `s ∈ (0, 2)`, `e ∈ B₁`, `x ∈ ℝ^d`,
`r ≥ 1`, and let `v = v(·, Φ_{x,r}, −e, 0)` be a maximizer of `J₁(Φ_{x,r}, −e, 0)`
(`exists_maximizer_family_l425`); write `G = e + ∇φ_e`. Since `∫ Φ_{x,r} = 1`,

* `|∫ Φ_{x,r} (G − ∇v)| ≤ ‖G − ∇v‖_{L²(Φ_{x,r})}`
  (`euclideanNorm_integral_heatKernel_smul_le_sqrt`), and the right side is `O_s(C r^{-d/2})`
  by (4.128) (`maximizer_distance_corrector_l41`);
* `q · (∫ Φ_{x,r} ∇v − e)` is a sum of three differences `J₁ − (½ p·āp + ½ q·ā⁻¹q − p·q)`
  ((4.130) with the signs of (4.16), `IsJ1Maximizer.dot_integral_grad_sub_eq`), each
  `O_s(C r^{-d/2})` by (4.127) (`J1Heat_sub_homogenizedJ1`); at `q = ½ e_k` all the slopes lie
  in `B₁`.

So `∫ Φ_{x,r} ∇φ_e = ∫ Φ_{x,r} (G − ∇v) + (∫ Φ_{x,r} ∇v − e) = O_s(C r^{-d/2})`: this is (4.2)
(`theorem_4_1_gradient`). The flux (4.3) (`theorem_4_1_flux`) is the same argument with (4.129)
(`IsJ1Maximizer.dot_integral_flux_sub_eq`) at `p = ½ e_k`, the slope `p − e = 2 · ½(p − e)`
brought back to `B₁` by the homogeneity of `J₁` (`J1Structure.J1_smul_smul`), and `|a ξ| ≤ Λ|ξ|`.
The constant is chosen before the law and holds for every homogenization datum `S`, as in
(4.127)–(4.128). Finally (4.2) at `s = 1` gives the frozen statement E1
(`averagedCorrectorGradient_of_theorem_4_1_gradient`).
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Sums of `O_s` bounds at every exponent, almost surely -/

section Os

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The triangle inequality at every exponent, for almost surely measurable variables. -/
theorem AEOsBound.add_le_sum {X Y : Ω → ℝ} {s θ₁ θ₂ : ℝ} (hX : AEOsBound P X s θ₁)
    (hY : AEOsBound P Y s θ₂) :
    AEOsBound P (fun ω => X ω + Y ω) s (2 * (2 : ℝ) ^ s⁻¹ * (θ₁ + θ₂)) := by
  obtain ⟨X', hXX', hX'⟩ := hX.exists_osBound
  obtain ⟨Y', hYY', hY'⟩ := hY.exists_osBound
  refine (osBound_add_le_sum hX' hY').aeOsBound_of_ae_eq ?_
  filter_upwards [hXX', hYY'] with ω h1 h2
  rw [h1, h2]

/-- Finite sums at every exponent, for almost surely measurable variables:
`∑_{i∈I} Xᵢ ≤ O_s((2·2^{1/s})^{|I|} θ)`. -/
theorem aeOsBound_finset_sum_of_pos [IsProbabilityMeasure P] {ι : Type*} (I : Finset ι)
    {X : ι → Ω → ℝ} {s θ : ℝ} (hs : 0 < s) (hθ : 0 < θ) (h : ∀ i ∈ I, AEOsBound P (X i) s θ) :
    AEOsBound P (fun ω => ∑ i ∈ I, X i ω) s ((2 * (2 : ℝ) ^ s⁻¹) ^ I.card * θ) := by
  classical
  have hY : ∀ i, ∃ Y : Ω → ℝ, i ∈ I → X i =ᵐ[P] Y ∧ OsBound P Y s θ := fun i => by
    by_cases hi : i ∈ I
    · obtain ⟨Y, h1, h2⟩ := (h i hi).exists_osBound
      exact ⟨Y, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose Y hY using hY
  have hsum := osBound_finset_sum_of_pos I hs hθ fun i hi => (hY i hi).2
  refine hsum.aeOsBound_of_ae_eq ?_
  have hae : ∀ᵐ ω ∂P, ∀ i ∈ I, X i ω = Y i ω :=
    (Filter.eventually_all_finset I).mpr fun i hi => (hY i hi).1
  filter_upwards [hae] with ω hω
  exact Finset.sum_congr rfl hω

end Os

/-! ## Deterministic facts -/

section Deterministic

/-- **Jensen in `L²(Φ_{x,r})`** (`∫ Φ_{x,r} = 1`): `|∫ Φ_{x,r} F| ≤ ‖F‖_{L²(Φ_{x,r})}`. -/
theorem euclideanNorm_integral_heatKernel_smul_le_sqrt (x : Vec d) {r : ℝ} (hr : 0 < r)
    {F : Vec d → Vec d} (hF : AEMeasurable F volume)
    (hF2 : Integrable (fun y => heatKernel x r y * euclideanNorm (F y) ^ 2)) :
    euclideanNorm (∫ y, heatKernel x r y • F y) ≤
      Real.sqrt (∫ y, heatKernel x r y * euclideanNorm (F y) ^ 2) := by
  simp only [BaseExponent.euclideanNorm_sq] at hF2 ⊢
  exact Real.sqrt_le_sqrt (euclideanSq_maskIntegral_le (heatKernel_nonneg x r)
    (integrable_heatKernel x hr) (integral_heatKernel x hr).le hF hF2)

/-- `‖f − g‖²_{L²(Φ)} < ∞` when `‖f‖²_{L²(Φ)}, ‖g‖²_{L²(Φ)} < ∞`. -/
theorem integrable_heatKernel_mul_euclideanNorm_sub_sq (x : Vec d) (r : ℝ)
    {f g : Vec d → Vec d} (hf : AEMeasurable f volume) (hg : AEMeasurable g volume)
    (hf2 : Integrable (fun y => heatKernel x r y * euclideanSq (f y)))
    (hg2 : Integrable (fun y => heatKernel x r y * euclideanSq (g y))) :
    Integrable (fun y => heatKernel x r y * euclideanNorm (f y - g y) ^ 2) := by
  have hfg := hf.sub hg
  refine Integrable.mono' ((hf2.const_mul 2).add (hg2.const_mul 2))
    (((measurable_heatKernel x r).aemeasurable.mul
      (aemeasurable_dot hfg hfg)).aestronglyMeasurable.congr
      (Eventually.of_forall fun y => by simp only [BaseExponent.euclideanNorm_sq]; rfl))
    (Eventually.of_forall fun y => ?_)
  have hk := heatKernel_nonneg x r y
  have h1 := BaseExponent.euclideanNorm_sub_le (f y) (g y)
  have h0 := BaseExponent.euclideanNorm_nonneg (f y - g y)
  have hf0 := BaseExponent.euclideanNorm_nonneg (f y)
  have hg0 := BaseExponent.euclideanNorm_nonneg (g y)
  have h2 : euclideanNorm (f y - g y) ^ 2 ≤
      2 * euclideanNorm (f y) ^ 2 + 2 * euclideanNorm (g y) ^ 2 := by
    nlinarith [sq_nonneg (euclideanNorm (f y) - euclideanNorm (g y))]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk (sq_nonneg _))]
  simp only [Pi.add_apply, ← BaseExponent.euclideanNorm_sq]
  nlinarith [mul_le_mul_of_nonneg_left h2 hk]

theorem euclideanNorm_half_smul_unitVector_lt_one (k : Fin d) :
    euclideanNorm ((1 / 2 : ℝ) • unitVector k) < 1 := by
  rw [euclideanNorm_smul_abs, euclideanNorm_unitVector_eq_one]
  norm_num

theorem euclideanNorm_half_smul_sub_lt_one {e : Vec d} (he : euclideanNorm e < 1) (k : Fin d) :
    euclideanNorm ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • unitVector k - e)) < 1 := by
  rw [euclideanNorm_smul_abs]
  have h := BaseExponent.euclideanNorm_sub_le ((1 / 2 : ℝ) • unitVector k) e
  rw [euclideanNorm_smul_abs, euclideanNorm_unitVector_eq_one] at h
  norm_num at h ⊢
  linarith

theorem euclideanNorm_zero_lt_one : euclideanNorm (0 : Vec d) < 1 := by
  simp [euclideanNorm, euclideanSq, dot]

end Deterministic

/-! ## Step 1, pathwise -/

section Pathwise

variable {P : Measure (CoefficientField d Λ)} {S : HomogenizationData P}
  {a : CoefficientField d Λ} {x : Vec d} {r : ℝ} {e : Vec d} {v : HarmonicA1 a}

/-- **(4.130), componentwise**: at a maximizer of `J₁(Φ_{x,r}, −e, 0)`, the `k`-th component of
`∫ Φ_{x,r} ∇v − e` is at most twice the three differences `J₁ − h` at `q = ½ e_k`. -/
theorem IsJ1Maximizer.abs_integral_grad_sub_apply_le
    (hv : IsJ1Maximizer a (heatKernel x r) (-e) 0 v) (hS : J1Structure S a)
    (hΨ : J1Mask S a (heatKernel x r)) (k : Fin d) :
    |((∫ y, heatKernel x r y • v.grad y) - e) k| ≤
      2 * (|J1Heat a x r (-e) ((1 / 2 : ℝ) • unitVector k) -
          homogenizedJ1 S.homogenized (-e) ((1 / 2 : ℝ) • unitVector k)| +
        |J1Heat a x r (-e) 0 - homogenizedJ1 S.homogenized (-e) 0| +
        |J1Heat a x r 0 ((1 / 2 : ℝ) • unitVector k) -
          homogenizedJ1 S.homogenized 0 ((1 / 2 : ℝ) • unitVector k)|) := by
  have h := hv.dot_integral_grad_sub_eq hS hΨ ((1 / 2 : ℝ) • unitVector k)
  have hk : dot ((1 / 2 : ℝ) • unitVector k) ((∫ y, heatKernel x r y • v.grad y) - e) =
      (1 / 2 : ℝ) * ((∫ y, heatKernel x r y • v.grad y) - e) k := by
    rw [← dot_unitVector_left k ((∫ y, heatKernel x r y • v.grad y) - e)]
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [hk] at h
  simp only [J1Heat]
  set A := J1 a (heatKernel x r) (-e) ((1 / 2 : ℝ) • unitVector k) -
    homogenizedJ1 S.homogenized (-e) ((1 / 2 : ℝ) • unitVector k)
  set B := J1 a (heatKernel x r) (-e) 0 - homogenizedJ1 S.homogenized (-e) 0
  set C := J1 a (heatKernel x r) 0 ((1 / 2 : ℝ) • unitVector k) -
    homogenizedJ1 S.homogenized 0 ((1 / 2 : ℝ) • unitVector k)
  rw [abs_le]
  constructor <;> linarith [le_abs_self A, neg_abs_le A, le_abs_self B, neg_abs_le B,
    le_abs_self C, neg_abs_le C]

/-- **(4.129), componentwise**: at a maximizer of `J₁(Φ_{x,r}, −e, 0)`, the `k`-th component of
`∫ Φ_{x,r} a∇v − āe` is at most `8` times the three differences `J₁ − h` at `p = ½ e_k`, the
slope `p − e = 2 · ½(p − e)` being brought back by the homogeneity of `J₁` and `h`. -/
theorem IsJ1Maximizer.abs_integral_flux_sub_apply_le
    (hv : IsJ1Maximizer a (heatKernel x r) (-e) 0 v) (hS : J1Structure S a)
    (hΨ : J1Mask S a (heatKernel x r)) (k : Fin d) :
    |((∫ y, heatKernel x r y • (a y).mulVec (v.grad y)) - S.homogenized.mulVec e) k| ≤
      8 * (|J1Heat a x r ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • unitVector k - e)) 0 -
          homogenizedJ1 S.homogenized ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • unitVector k - e)) 0| +
        |J1Heat a x r (-e) 0 - homogenizedJ1 S.homogenized (-e) 0| +
        |J1Heat a x r ((1 / 2 : ℝ) • unitVector k) 0 -
          homogenizedJ1 S.homogenized ((1 / 2 : ℝ) • unitVector k) 0|) := by
  set p : Vec d := (1 / 2 : ℝ) • unitVector k with hp
  set u : Vec d := (1 / 2 : ℝ) • (p - e) with hu
  have h := hv.dot_integral_flux_sub_eq hS hΨ p
  have hk : dot p ((∫ y, heatKernel x r y • (a y).mulVec (v.grad y)) - S.homogenized.mulVec e) =
      (1 / 2 : ℝ) *
        ((∫ y, heatKernel x r y • (a y).mulVec (v.grad y)) - S.homogenized.mulVec e) k := by
    rw [← dot_unitVector_left k
      ((∫ y, heatKernel x r y • (a y).mulVec (v.grad y)) - S.homogenized.mulVec e), hp]
    simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have h2u : p - e = (2 : ℝ) • u := by
    rw [hu, smul_smul]
    norm_num
  have hJ : J1 a (heatKernel x r) (p - e) 0 = 4 * J1 a (heatKernel x r) u 0 := by
    have := hS.J1_smul_smul hΨ 2 u 0
    rw [smul_zero] at this
    rw [h2u, this]
    norm_num
  have hH : homogenizedJ1 S.homogenized (p - e) 0 = 4 * homogenizedJ1 S.homogenized u 0 := by
    rw [h2u]
    simp only [homogenizedJ1, BaseExponent.dot_eq_dotProduct, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, Matrix.mulVec_zero, dotProduct_zero]
    ring
  rw [hk, hJ, hH] at h
  simp only [J1Heat]
  set A := J1 a (heatKernel x r) u 0 - homogenizedJ1 S.homogenized u 0
  set B := J1 a (heatKernel x r) (-e) 0 - homogenizedJ1 S.homogenized (-e) 0
  set C := J1 a (heatKernel x r) p 0 - homogenizedJ1 S.homogenized p 0
  rw [abs_le]
  constructor <;> linarith [le_abs_self A, neg_abs_le A, le_abs_self B, neg_abs_le B,
    le_abs_self C, neg_abs_le C, abs_nonneg A, abs_nonneg B, abs_nonneg C]

end Pathwise

/-! ## The good event -/

section Good

variable {P : Measure (CoefficientField d Λ)}

/-- **`|a ξ| ≤ Λ |ξ|` in `L²(Φ_{x,r})`**, after Jensen: `|∫ Φ_{x,r} a w| ≤ Λ ‖w‖_{L²(Φ_{x,r})}`. -/
theorem euclideanNorm_integral_heatKernel_smul_mulVec_le (a : CoefficientField d Λ) (hΛ : 0 ≤ Λ)
    (x : Vec d) {r : ℝ} (hr : 0 < r) {w : Vec d → Vec d} (hw : AEMeasurable w volume)
    (hw2 : Integrable (fun y => heatKernel x r y * euclideanNorm (w y) ^ 2)) :
    euclideanNorm (∫ y, heatKernel x r y • (a y).mulVec (w y)) ≤
      Λ * Real.sqrt (∫ y, heatKernel x r y * euclideanNorm (w y) ^ 2) := by
  have hw2' : Integrable (fun y => heatKernel x r y * euclideanSq (w y)) := by
    simpa only [BaseExponent.euclideanNorm_sq] using hw2
  have hA2 := integrable_mask_mul_euclideanSq_mulVec a (heatKernel_nonneg x r)
    (integrable_heatKernel x hr) hw hw2'
  refine (euclideanNorm_integral_heatKernel_smul_le_sqrt x hr (aemeasurable_mulVec a hw)
    (by simpa only [BaseExponent.euclideanNorm_sq] using hA2)).trans ?_
  simp only [BaseExponent.euclideanNorm_sq]
  calc Real.sqrt (∫ y, heatKernel x r y * euclideanSq ((a y).mulVec (w y)))
      ≤ Real.sqrt (∫ y, Λ ^ 2 * (heatKernel x r y * euclideanSq (w y))) := by
        refine Real.sqrt_le_sqrt (integral_mono hA2 (hw2'.const_mul _) fun y => ?_)
        have := mul_le_mul_of_nonneg_left (euclideanSq_mulVec_le a y (w y))
          (heatKernel_nonneg x r y)
        exact le_of_le_of_eq this (by ring)
    _ = Λ * Real.sqrt (∫ y, heatKernel x r y * euclideanSq (w y)) := by
        rw [integral_const_mul, Real.sqrt_mul (sq_nonneg Λ), Real.sqrt_sq hΛ]

/-- **The good event of Step 1**: almost surely, `G = e + ∇φ_e` is measurable with
`‖G‖_{L²(Φ_{x,r})} < ∞`, `Φ_{x,r} ∇φ_e` and `Φ_{x,r} a G` are integrable, and
`∫ Φ_{x,r} a G = ∑ eᵢ ∫ Φ_{x,r} ã (eᵢ + ∇φ_{eᵢ})` (a measurable function of `a`). -/
theorem ae_corrector_good_t41 (hd : 2 ≤ d) (hΛ : 1 < Λ) (hP : LawHypotheses P)
    (S : HomogenizationData P) (e x : Vec d) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ a ∂P, AEMeasurable (fun y => e + (S.corrector e).grad a y) volume ∧
      Integrable (fun y => heatKernel x r y * euclideanSq (e + (S.corrector e).grad a y)) ∧
      Integrable (fun y => heatKernel x r y • (S.corrector e).grad a y) ∧
      Integrable (fun y => heatKernel x r y • (a y).mulVec (e + (S.corrector e).grad a y)) ∧
      (∫ y, heatKernel x r y • (a y).mulVec (e + (S.corrector e).grad a y)) =
        ∑ i, e i • columnFlux S x r a i := by
  filter_upwards [ae_integrable_heatKernel_mul_euclideanSq_correctorColumn hd hΛ hP S,
    ae_corrector_ae_eq_correctedField_l417 hd hΛ hP S S e] with a hW hG
  have hint : ∀ i : Fin d, Integrable (fun y => heatKernel x r y *
      euclideanSq (unitVector i + (S.corrector (unitVector i)).grad a y)) := fun i => hW i x r hr
  have hm : AEMeasurable (fun y => e + (S.corrector e).grad a y) volume :=
    (measurable_const.add
      ((S.corrector e).measurable_grad.comp measurable_prodMk_left)).aemeasurable
  have hG2 : Integrable (fun y => heatKernel x r y *
      euclideanSq (e + (S.corrector e).grad a y)) := by
    refine (integrable_heatKernel_mul_euclideanSq_correctedField S x hr hint e).congr ?_
    filter_upwards [hG] with y hy
    rw [← hy]
  have hGi := integrable_mask_smul (heatKernel_nonneg x r) (integrable_heatKernel x hr) hm hG2
  have hei : Integrable (fun y => heatKernel x r y • e) := (integrable_heatKernel x hr).smul_const e
  refine ⟨hm, hG2, (hGi.sub hei).congr (Eventually.of_forall fun y => ?_),
    integrable_mask_smul (heatKernel_nonneg x r) (integrable_heatKernel x hr)
      (aemeasurable_mulVec a hm) (integrable_mask_mul_euclideanSq_mulVec a (heatKernel_nonneg x r)
        (integrable_heatKernel x hr) hm hG2), ?_⟩
  · simp only [Pi.sub_apply, smul_add, add_sub_cancel_left]
  · rw [← integral_heatKernel_smul_flux_correctedField S x hr hint e]
    refine integral_congr_ae ?_
    filter_upwards [hG] with y hy
    rw [← hy]

end Good

/-! ## (4.2)-(4.3) -/

/-- **Theorem 4.1, (4.2)**, `s ∈ (0, 2)`, every `S`: `|∫ Φ_{x,r} ∇φ_e| ≤ O_s(C r^{-d/2})` for
`e ∈ B₁`, `x ∈ ℝ^d`, `r ≥ 1`. -/
theorem theorem_4_1_gradient (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ (x : Vec d) (r : ℝ), 1 ≤ r →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y • (S.corrector e).grad a y) volume) ∧
        AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y • (S.corrector e).grad a y))
          s (C * r ^ (-(d : ℝ) / 2)) := by
  obtain ⟨C₁, hC₁, hJ⟩ := J1Heat_sub_homogenizedJ1 hd hΛ hs0 hs2
  obtain ⟨C₂, hC₂, hV⟩ := maximizer_distance_corrector_l41 hd hΛ hs0 hs2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨2 * (2 : ℝ) ^ s⁻¹ * (C₂ + 2 * d * ((2 * (2 : ℝ) ^ s⁻¹) ^ d *
      (2 * (2 : ℝ) ^ s⁻¹ * (2 * (2 : ℝ) ^ s⁻¹ * (C₁ + C₁) + C₁)))), by positivity,
    fun P hP S e he x r hr => ?_⟩
  have := hP.1
  have hr0 : 0 < r := by linarith
  obtain ⟨v, hv⟩ := exists_maximizer_family_l425 hd hΛ hP S x hr0 (-e) 0
  refine ⟨(ae_corrector_good_t41 hd hΛ hP S e x hr0).mono fun a ha => ha.2.2.1, ?_⟩
  have hρ : 0 < r ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos hr0 _
  have hneg : euclideanNorm (-e) < 1 := by rwa [BaseExponent.euclideanNorm_neg]
  have hT : ∀ k ∈ (Finset.univ : Finset (Fin d)), AEOsBound P (fun a =>
      |J1Heat a x r (-e) ((1 / 2 : ℝ) • unitVector k) -
          homogenizedJ1 S.homogenized (-e) ((1 / 2 : ℝ) • unitVector k)| +
        |J1Heat a x r (-e) 0 - homogenizedJ1 S.homogenized (-e) 0| +
        |J1Heat a x r 0 ((1 / 2 : ℝ) • unitVector k) -
          homogenizedJ1 S.homogenized 0 ((1 / 2 : ℝ) • unitVector k)|) s
      (2 * (2 : ℝ) ^ s⁻¹ * (2 * (2 : ℝ) ^ s⁻¹ * (C₁ * r ^ (-(d : ℝ) / 2) +
        C₁ * r ^ (-(d : ℝ) / 2)) + C₁ * r ^ (-(d : ℝ) / 2))) := fun k _ =>
    ((hJ P hP S x r hr _ _ hneg (euclideanNorm_half_smul_unitVector_lt_one k)).add_le_sum
      (hJ P hP S x r hr _ _ hneg euclideanNorm_zero_lt_one)).add_le_sum
      (hJ P hP S x r hr _ _ euclideanNorm_zero_lt_one (euclideanNorm_half_smul_unitVector_lt_one k))
  have hsum := aeOsBound_finset_sum_of_pos Finset.univ hs0 (by positivity) hT
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hY := (hV P hP S e he x r hr v hv).add_le_sum
    (hsum.const_mul (by positivity : (0 : ℝ) < 2 * d))
  refine (hY.mono_scale (le_of_eq (by ring))).of_le_ae
    (measurable_euclideanNorm_integral_heatKernel_grad (S.corrector e) x r).aemeasurable ?_
  filter_upwards [hv, ae_j1Structure hd hΛ hP S, ae_j1Mask_heatKernel hd hΛ hP S,
    ae_corrector_good_t41 hd hΛ hP S e x hr0] with a hva hS hM hI
  obtain ⟨hGm, hG2, hφ, -, -⟩ := hI
  have hΨ := hM x r hr0
  have hvi := hva.integrable_mask_smul_grad hS hΨ
  have hei : Integrable (fun y => heatKernel x r y • e) :=
    (integrable_heatKernel x hr0).smul_const e
  have h1 : (∫ y, heatKernel x r y • ((v a).grad y - (e + (S.corrector e).grad a y))) =
      (∫ y, heatKernel x r y • (v a).grad y) -
        (e + ∫ y, heatKernel x r y • (S.corrector e).grad a y) := by
    have hsum : Integrable (fun y => heatKernel x r y • e +
        heatKernel x r y • (S.corrector e).grad a y) := hei.add hφ
    simp_rw [smul_sub, smul_add]
    rw [integral_sub hvi hsum, integral_add hei hφ, integral_smul_const,
      integral_heatKernel x hr0, one_smul]
  have hsplit : (∫ y, heatKernel x r y • (S.corrector e).grad a y) =
      ((∫ y, heatKernel x r y • (v a).grad y) - e) -
        ∫ y, heatKernel x r y • ((v a).grad y - (e + (S.corrector e).grad a y)) := by
    rw [h1]
    abel
  have hJen : euclideanNorm
      (∫ y, heatKernel x r y • ((v a).grad y - (e + (S.corrector e).grad a y))) ≤
      Real.sqrt (∫ y, heatKernel x r y *
        euclideanNorm ((v a).grad y - (e + (S.corrector e).grad a y)) ^ 2) :=
    euclideanNorm_integral_heatKernel_smul_le_sqrt x hr0
    ((v a).aemeasurable_grad.sub hGm) (integrable_heatKernel_mul_euclideanNorm_sub_sq x r
      (v a).aemeasurable_grad hGm ((v a).integrable_heatKernel_mul_euclideanSq_grad hΛ.le x hr0)
      hG2)
  set T₀ := ∑ k : Fin d, (|J1Heat a x r (-e) ((1 / 2 : ℝ) • unitVector k) -
          homogenizedJ1 S.homogenized (-e) ((1 / 2 : ℝ) • unitVector k)| +
        |J1Heat a x r (-e) 0 - homogenizedJ1 S.homogenized (-e) 0| +
        |J1Heat a x r 0 ((1 / 2 : ℝ) • unitVector k) -
          homogenizedJ1 S.homogenized 0 ((1 / 2 : ℝ) • unitVector k)|) with hT₀
  have hcomp : euclideanNorm ((∫ y, heatKernel x r y • (v a).grad y) - e) ≤ d * (2 * T₀) := by
    refine euclideanNorm_le_natCast_mul_of_abs_le
      (mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ => by positivity)) fun k => ?_
    refine (hva.abs_integral_grad_sub_apply_le hS hΨ k).trans
      (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    exact Finset.single_le_sum (f := fun k : Fin d =>
      |J1Heat a x r (-e) ((1 / 2 : ℝ) • unitVector k) -
          homogenizedJ1 S.homogenized (-e) ((1 / 2 : ℝ) • unitVector k)| +
        |J1Heat a x r (-e) 0 - homogenizedJ1 S.homogenized (-e) 0| +
        |J1Heat a x r 0 ((1 / 2 : ℝ) • unitVector k) -
          homogenizedJ1 S.homogenized 0 ((1 / 2 : ℝ) • unitVector k)|)
      (fun j _ => by positivity) (Finset.mem_univ k)
  have htri := BaseExponent.euclideanNorm_sub_le
    ((∫ y, heatKernel x r y • (v a).grad y) - e)
    (∫ y, heatKernel x r y • ((v a).grad y - (e + (S.corrector e).grad a y)))
  rw [← hsplit] at htri
  have hd2 : (d : ℝ) * (2 * T₀) = 2 * d * T₀ := by ring
  show _ ≤ _ + 2 * d * T₀
  linarith

/-- **Theorem 4.1, (4.3)**, `s ∈ (0, 2)`, every `S`:
`|∫ Φ_{x,r} (a(e + ∇φ_e) − āe)| ≤ O_s(C r^{-d/2})`. -/
theorem theorem_4_1_flux (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ (x : Vec d) (r : ℝ), 1 ≤ r →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y •
          ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e)) volume) ∧
        AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y •
            ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e)))
          s (C * r ^ (-(d : ℝ) / 2)) := by
  obtain ⟨C₁, hC₁, hJ⟩ := J1Heat_sub_homogenizedJ1 hd hΛ hs0 hs2
  obtain ⟨C₂, hC₂, hV⟩ := maximizer_distance_corrector_l41 hd hΛ hs0 hs2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hΛ0 : 0 < Λ := by linarith
  refine ⟨2 * (2 : ℝ) ^ s⁻¹ * (Λ * C₂ + 8 * d * ((2 * (2 : ℝ) ^ s⁻¹) ^ d *
      (2 * (2 : ℝ) ^ s⁻¹ * (2 * (2 : ℝ) ^ s⁻¹ * (C₁ + C₁) + C₁)))), by positivity,
    fun P hP S e he x r hr => ?_⟩
  have := hP.1
  have hr0 : 0 < r := by linarith
  obtain ⟨v, hv⟩ := exists_maximizer_family_l425 hd hΛ hP S x hr0 (-e) 0
  have hAe : Integrable (fun y => heatKernel x r y • S.homogenized.mulVec e) :=
    (integrable_heatKernel x hr0).smul_const _
  have hF : ∀ a : CoefficientField d Λ,
      Integrable (fun y => heatKernel x r y • (a y).mulVec (e + (S.corrector e).grad a y)) →
      Integrable (fun y => heatKernel x r y •
        ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e)) ∧
      (∫ y, heatKernel x r y •
        ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e)) =
        (∫ y, heatKernel x r y • (a y).mulVec (e + (S.corrector e).grad a y)) -
          S.homogenized.mulVec e := fun a hFi => by
    simp_rw [smul_sub]
    refine ⟨hFi.sub hAe, ?_⟩
    rw [integral_sub hFi hAe, integral_smul_const, integral_heatKernel x hr0, one_smul]
  refine ⟨(ae_corrector_good_t41 hd hΛ hP S e x hr0).mono fun a ha => (hF a ha.2.2.2.1).1, ?_⟩
  have hρ : 0 < r ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos hr0 _
  have hneg : euclideanNorm (-e) < 1 := by rwa [BaseExponent.euclideanNorm_neg]
  have hT : ∀ k ∈ (Finset.univ : Finset (Fin d)), AEOsBound P (fun a =>
      |J1Heat a x r ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • unitVector k - e)) 0 -
          homogenizedJ1 S.homogenized ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • unitVector k - e)) 0| +
        |J1Heat a x r (-e) 0 - homogenizedJ1 S.homogenized (-e) 0| +
        |J1Heat a x r ((1 / 2 : ℝ) • unitVector k) 0 -
          homogenizedJ1 S.homogenized ((1 / 2 : ℝ) • unitVector k) 0|) s
      (2 * (2 : ℝ) ^ s⁻¹ * (2 * (2 : ℝ) ^ s⁻¹ * (C₁ * r ^ (-(d : ℝ) / 2) +
        C₁ * r ^ (-(d : ℝ) / 2)) + C₁ * r ^ (-(d : ℝ) / 2))) := fun k _ =>
    ((hJ P hP S x r hr _ _ (euclideanNorm_half_smul_sub_lt_one he k)
      euclideanNorm_zero_lt_one).add_le_sum
      (hJ P hP S x r hr _ _ hneg euclideanNorm_zero_lt_one)).add_le_sum
      (hJ P hP S x r hr _ _ (euclideanNorm_half_smul_unitVector_lt_one k) euclideanNorm_zero_lt_one)
  have hsum := aeOsBound_finset_sum_of_pos Finset.univ hs0 (by positivity) hT
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hY := ((hV P hP S e he x r hr v hv).const_mul hΛ0).add_le_sum
    (hsum.const_mul (by positivity : (0 : ℝ) < 8 * d))
  have hmeas : AEMeasurable (fun a : CoefficientField d Λ => euclideanNorm (∫ y, heatKernel x r y •
      ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e))) P := by
    have hmc : Measurable (fun a : CoefficientField d Λ =>
        euclideanNorm ((∑ i, e i • columnFlux S x r a i) - S.homogenized.mulVec e)) := by
      refine continuous_euclideanNorm'.measurable.comp (Measurable.sub_const ?_ _)
      exact Finset.measurable_fun_sum _ fun i _ =>
        (measurable_columnFlux S x r i).const_smul (e i)
    refine hmc.aemeasurable.congr ?_
    filter_upwards [ae_corrector_good_t41 hd hΛ hP S e x hr0] with a ha
    rw [(hF a ha.2.2.2.1).2, ha.2.2.2.2]
  refine (hY.mono_scale (le_of_eq (by ring))).of_le_ae hmeas ?_
  filter_upwards [hv, ae_j1Structure hd hΛ hP S, ae_j1Mask_heatKernel hd hΛ hP S,
    ae_corrector_good_t41 hd hΛ hP S e x hr0] with a hva hS hM hI
  obtain ⟨hGm, hG2, -, hFi, -⟩ := hI
  have hΨ := hM x r hr0
  have hvf := hva.integrable_mask_smul_flux hS hΨ
  have h1 : (∫ y, heatKernel x r y • (a y).mulVec ((v a).grad y - (e + (S.corrector e).grad a y))) =
      (∫ y, heatKernel x r y • (a y).mulVec ((v a).grad y)) -
        ∫ y, heatKernel x r y • (a y).mulVec (e + (S.corrector e).grad a y) := by
    simp_rw [Matrix.mulVec_sub, smul_sub]
    rw [integral_sub hvf hFi]
  have hsplit : (∫ y, heatKernel x r y •
      ((a y).mulVec (e + (S.corrector e).grad a y) - S.homogenized.mulVec e)) =
      ((∫ y, heatKernel x r y • (a y).mulVec ((v a).grad y)) - S.homogenized.mulVec e) -
        ∫ y, heatKernel x r y • (a y).mulVec ((v a).grad y - (e + (S.corrector e).grad a y)) := by
    rw [(hF a hFi).2, h1]
    abel
  have hJen : euclideanNorm (∫ y, heatKernel x r y •
      (a y).mulVec ((v a).grad y - (e + (S.corrector e).grad a y))) ≤
      Λ * Real.sqrt (∫ y, heatKernel x r y *
        euclideanNorm ((v a).grad y - (e + (S.corrector e).grad a y)) ^ 2) :=
    euclideanNorm_integral_heatKernel_smul_mulVec_le a hΛ0.le x hr0
    ((v a).aemeasurable_grad.sub hGm) (integrable_heatKernel_mul_euclideanNorm_sub_sq x r
      (v a).aemeasurable_grad hGm ((v a).integrable_heatKernel_mul_euclideanSq_grad hΛ.le x hr0)
      hG2)
  set T₀ := ∑ k : Fin d,
    (|J1Heat a x r ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • unitVector k - e)) 0 -
          homogenizedJ1 S.homogenized ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • unitVector k - e)) 0| +
        |J1Heat a x r (-e) 0 - homogenizedJ1 S.homogenized (-e) 0| +
        |J1Heat a x r ((1 / 2 : ℝ) • unitVector k) 0 -
          homogenizedJ1 S.homogenized ((1 / 2 : ℝ) • unitVector k) 0|) with hT₀
  have hcomp : euclideanNorm ((∫ y, heatKernel x r y • (a y).mulVec ((v a).grad y)) -
      S.homogenized.mulVec e) ≤ d * (8 * T₀) := by
    refine euclideanNorm_le_natCast_mul_of_abs_le
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => by positivity)) fun k => ?_
    refine (hva.abs_integral_flux_sub_apply_le hS hΨ k).trans
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact Finset.single_le_sum (f := fun k : Fin d =>
      |J1Heat a x r ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • unitVector k - e)) 0 -
          homogenizedJ1 S.homogenized ((1 / 2 : ℝ) • ((1 / 2 : ℝ) • unitVector k - e)) 0| +
        |J1Heat a x r (-e) 0 - homogenizedJ1 S.homogenized (-e) 0| +
        |J1Heat a x r ((1 / 2 : ℝ) • unitVector k) 0 -
          homogenizedJ1 S.homogenized ((1 / 2 : ℝ) • unitVector k) 0|)
      (fun j _ => by positivity) (Finset.mem_univ k)
  have htri := BaseExponent.euclideanNorm_sub_le
    ((∫ y, heatKernel x r y • (a y).mulVec ((v a).grad y)) - S.homogenized.mulVec e)
    (∫ y, heatKernel x r y • (a y).mulVec ((v a).grad y - (e + (S.corrector e).grad a y)))
  rw [← hsplit] at htri
  have hd8 : (d : ℝ) * (8 * T₀) = 8 * d * T₀ := by ring
  show _ ≤ _ + 8 * d * T₀
  linarith

/-- **(4.2) at `s = 1` implies the frozen E1** (`QSH.Frozen.averagedCorrectorGradient`). -/
theorem averagedCorrectorGradient_of_theorem_4_1_gradient
    (h : ∀ (d : ℕ), 2 ≤ d → ∀ Λ : ℝ, 1 < Λ → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ (x : Vec d) (r : ℝ), 1 ≤ r →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y • (S.corrector e).grad a y) volume) ∧
        AEOsBound P (fun a => euclideanNorm (∫ y, heatKernel x r y • (S.corrector e).grad a y))
          1 (C * r ^ (-(d : ℝ) / 2))) :
    QSH.Frozen.averagedCorrectorGradient := by
  intro d hd Λ hΛ
  obtain ⟨C, hC, hP⟩ := h d hd Λ hΛ
  refine ⟨C, hC, fun P hPl => ?_⟩
  obtain ⟨C₁, μ₁, CE, Ck, _, _, hG⟩ := uniformGaussianInputs_holds hd hΛ
  obtain ⟨S, -⟩ := hG P hPl
  refine ⟨S, fun e he z r hr => ?_⟩
  obtain ⟨hi, hb⟩ := hP P hPl S e he z r hr
  exact ⟨hi, hb.osBound_of_measurable (measurable_euclideanNorm_integral_heatKernel_grad _ z r)⟩

end QSH

end
