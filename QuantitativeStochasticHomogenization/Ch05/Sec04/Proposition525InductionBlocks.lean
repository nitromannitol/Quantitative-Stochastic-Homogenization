import QuantitativeStochasticHomogenization.Ch05.Sec04.TrimmedBlocks
import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenProved
import QuantitativeStochasticHomogenization.Ch05.Sec04.Proposition525Induction

/-!
# Proposition 5.25: the blocks of the localized energy

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Proposition 5.25, (5.105)-(5.106) and (5.113).

* `centeredJ1 P W t p q a x = J₁^{(δ)}(a, x, t, p, q) - E[J₁^{(δ)}(·, x, t, p, q)]` is the centered
  localized energy `J̄₁^{(δ)}` of (5.86);
* `comboIntegral P W t c p q S = ∑_k c_k ∫_S J̄₁^{(δ)}(·, t, p_k, q_k)` is the integral over `S` of
  a finite combination as in (5.105), with `|c_k| ≤ 1` and `|p_k|, |q_k| < 1` in the statements;
* `comboBlock P W η c p q r z = r^{-d/2} ∫_{□_r(z)} J̄₁^{(δ)}(·, r^η)` is the block of (5.106).

The integrals are bounded, measurable (for the field near `S`) and centered; on a frame
`□_R(z) \ S` with `□_{R - R^β}(z) ⊆ S`, the normalized integral is a small centered error by
Lemma 5.29 (ii) (`osBound_comboIntegral_frame`), which gives (5.113).
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ δ γ α σ θ C₀ : ℝ}

/-- **The centered localized energy** `J̄₁^{(δ)}(a, x, t, p, q)` of (5.86). -/
def centeredJ1 (P : Measure (CoefficientField d Λ)) (W : LocalizedFamily d Λ δ γ α σ θ C₀)
    (t : ℝ) (p q : Vec d) (a : CoefficientField d Λ) (x : Vec d) : ℝ :=
  familyJ1 W a x t p q - ∫ a', familyJ1 W a' x t p q ∂P

/-- **The integral of the combination (5.105)** over `S`:
`∑_k c_k ∫_S J̄₁^{(δ)}(·, t, p_k, q_k)`. -/
def comboIntegral (P : Measure (CoefficientField d Λ)) (W : LocalizedFamily d Λ δ γ α σ θ C₀)
    (t : ℝ) {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d) (S : Set (Vec d))
    (a : CoefficientField d Λ) : ℝ :=
  ∑ k, c k * ∫ x in S, centeredJ1 P W t (p k) (q k) a x

/-- **The block of (5.106)**: `r^{-d/2} ∫_{□_r(z)} J̄₁^{(δ)}(·, r^η)` for the combination. -/
def comboBlock (P : Measure (CoefficientField d Λ)) (W : LocalizedFamily d Λ δ γ α σ θ C₀)
    (η : ℝ) {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d) (r : ℝ) (z : Vec d)
    (a : CoefficientField d Λ) : ℝ :=
  r ^ (-(d : ℝ) / 2) * comboIntegral P W (r ^ η) c p q (cube z r) a

section Basic

variable (hΛ : 0 ≤ Λ) (hσ : 0 < σ) (hθ : 0 < θ) (hC₀ : 0 < C₀)
  (W : LocalizedFamily d Λ δ γ α σ θ C₀)
include hΛ hσ hθ hC₀

/-- The localized energy is jointly measurable in the field and the center. -/
theorem measurable_familyJ1_prod (t : ℝ) (p q : Vec d) :
    Measurable fun w : CoefficientField d Λ × Vec d => familyJ1 W w.1 w.2 t p q := by
  have h := measurable_indicator_familyJ1 hΛ hσ hθ hC₀ W t p q MeasurableSet.univ
    (V := Set.univ) (fun _ _ _ _ => trivial)
  simp only [Set.indicator_univ] at h
  exact measurable_prod_of_le (localSigma_le_measurableSpace _) h

theorem measurable_familyJ1_uncurry (t : ℝ) (p q : Vec d) :
    Measurable (Function.uncurry fun (a : CoefficientField d Λ) (x : Vec d) =>
      familyJ1 W a x t p q) :=
  measurable_familyJ1_prod hΛ hσ hθ hC₀ W t p q

/-- `J̄₁^{(δ)}` is jointly measurable in the field and the center. -/
private theorem measurable_centeredJ1 (P : Measure (CoefficientField d Λ)) [SFinite P] (t : ℝ)
    (p q : Vec d) :
    Measurable (Function.uncurry fun (a : CoefficientField d Λ) (x : Vec d) =>
      centeredJ1 P W t p q a x) :=
  (measurable_familyJ1_prod hΛ hσ hθ hC₀ W t p q).sub
    ((measurable_integral_familyJ1 hΛ hσ hθ hC₀ W t p q P).comp measurable_snd)

/-- **Locality**: `∫_S J̄₁^{(δ)}(·, t, p, q)` is measurable for the field on the
`t^{1+δ}`-neighbourhood of `S`. -/
theorem measurable_setIntegral_centeredJ1_localSigma (P : Measure (CoefficientField d Λ))
    [SFinite P] (t : ℝ) (p q : Vec d) {S : Set (Vec d)} (hS : MeasurableSet S) :
    Measurable[localSigma (euclideanThickening (localizationOuterRadius δ t) S)]
      (fun a => ∫ x in S, centeredJ1 P W t p q a x) := by
  have h := measurable_setIntegral_familyJ1_localSigma hΛ hσ hθ hC₀ W t p q hS
    (f := fun _ => 1) measurable_const (measurable_integral_familyJ1 hΛ hσ hθ hC₀ W t p q P)
  simpa only [one_mul, centeredJ1] using h

/-- **Locality of the combination.** -/
theorem measurable_comboIntegral_localSigma (P : Measure (CoefficientField d Λ)) [SFinite P]
    (t : ℝ) {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d) {S : Set (Vec d)}
    (hS : MeasurableSet S) :
    Measurable[localSigma (euclideanThickening (localizationOuterRadius δ t) S)]
      (comboIntegral P W t c p q S) := by
  unfold comboIntegral
  exact Finset.measurable_sum _ fun k _ =>
    (measurable_setIntegral_centeredJ1_localSigma hΛ hσ hθ hC₀ W P t (p k) (q k) hS).const_mul _

theorem measurable_comboIntegral (P : Measure (CoefficientField d Λ)) [SFinite P]
    (t : ℝ) {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d) {S : Set (Vec d)}
    (hS : MeasurableSet S) : Measurable (comboIntegral P W t c p q S) :=
  (measurable_comboIntegral_localSigma hΛ hσ hθ hC₀ W P t c p q hS).mono
    (localSigma_le_measurableSpace _) le_rfl

omit hσ hθ hC₀ in
/-- `|J̄₁^{(δ)}| ≤ 2 · (sup of |J₁^{(δ)}|)`. -/
private theorem abs_centeredJ1_le (P : Measure (CoefficientField d Λ)) [IsProbabilityMeasure P]
    (t : ℝ) (p q : Vec d) (a : CoefficientField d Λ) (x : Vec d) :
    |centeredJ1 P W t p q a x| ≤ linearCoefficient d Λ p q ^ 2 := by
  have h1 := abs_familyJ1_le hΛ W a x t p q
  have h2 : |∫ a', familyJ1 W a' x t p q ∂P| ≤ linearCoefficient d Λ p q ^ 2 / 2 := by
    have h := norm_integral_le_of_norm_le_const (μ := P)
      (f := fun a' => familyJ1 W a' x t p q) (C := linearCoefficient d Λ p q ^ 2 / 2)
      (Eventually.of_forall fun a' => by
        rw [Real.norm_eq_abs]
        exact abs_familyJ1_le hΛ W a' x t p q)
    simpa using h
  unfold centeredJ1
  calc |familyJ1 W a x t p q - ∫ a', familyJ1 W a' x t p q ∂P|
      ≤ |familyJ1 W a x t p q| + |∫ a', familyJ1 W a' x t p q ∂P| := abs_sub _ _
    _ ≤ linearCoefficient d Λ p q ^ 2 := by linarith

/-- **`J̄₁^{(δ)}` is centered**: `E[J̄₁^{(δ)}(·, x, t, p, q)] = 0`. -/
private theorem integral_centeredJ1 (P : Measure (CoefficientField d Λ)) [IsProbabilityMeasure P]
    (t : ℝ) (p q : Vec d) (x : Vec d) : ∫ a, centeredJ1 P W t p q a x ∂P = 0 := by
  have hm : Measurable fun a => familyJ1 W a x t p q :=
    (measurable_familyJ1_uncurry hΛ hσ hθ hC₀ W t p q).of_uncurry_right
  have hint : Integrable (fun a => familyJ1 W a x t p q) P :=
    Integrable.of_bound hm.aestronglyMeasurable (linearCoefficient d Λ p q ^ 2 / 2)
      (Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs]
        exact abs_familyJ1_le hΛ W a x t p q)
  unfold centeredJ1
  rw [integral_sub hint (integrable_const _)]
  simp

/-- **The integral of `J̄₁^{(δ)}` over a set of finite measure is centered.** -/
private theorem integral_setIntegral_centeredJ1 (P : Measure (CoefficientField d Λ))
    [IsProbabilityMeasure P] (t : ℝ) (p q : Vec d) {S : Set (Vec d)} (hS : volume S < ⊤) :
    ∫ a, (∫ x in S, centeredJ1 P W t p q a x) ∂P = 0 := by
  have : IsFiniteMeasure ((volume : Measure (Vec d)).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hS⟩
  have hint : Integrable (Function.uncurry fun a x => centeredJ1 P W t p q a x)
      (P.prod (volume.restrict S)) :=
    Integrable.of_bound (measurable_centeredJ1 hΛ hσ hθ hC₀ W P t p q).aestronglyMeasurable
      (linearCoefficient d Λ p q ^ 2) (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs]
        exact abs_centeredJ1_le hΛ W P t p q w.1 w.2)
  rw [integral_integral_swap hint]
  simp [integral_centeredJ1 hΛ hσ hθ hC₀ W P t p q]

/-- The integral `∫_S J̄₁^{(δ)}` over a set of finite measure is integrable in the field. -/
theorem integrable_setIntegral_centeredJ1 (P : Measure (CoefficientField d Λ))
    [IsProbabilityMeasure P] (t : ℝ) (p q : Vec d) {S : Set (Vec d)} (hSm : MeasurableSet S)
    (hS : volume S < ⊤) : Integrable (fun a => ∫ x in S, centeredJ1 P W t p q a x) P :=
  Integrable.of_bound
    ((measurable_setIntegral_centeredJ1_localSigma hΛ hσ hθ hC₀ W P t p q hSm).mono
      (localSigma_le_measurableSpace _) le_rfl).aestronglyMeasurable
    (linearCoefficient d Λ p q ^ 2 * volume.real S)
    (Eventually.of_forall fun a => norm_setIntegral_le_of_norm_le_const hS fun x _ => by
      rw [Real.norm_eq_abs]
      exact abs_centeredJ1_le hΛ W P t p q a x)

/-- **The combination is centered.** -/
theorem integral_comboIntegral (P : Measure (CoefficientField d Λ)) [IsProbabilityMeasure P]
    (t : ℝ) {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d) {S : Set (Vec d)}
    (hSm : MeasurableSet S) (hS : volume S < ⊤) : ∫ a, comboIntegral P W t c p q S a ∂P = 0 := by
  unfold comboIntegral
  rw [integral_finsetSum _ fun k _ =>
    (integrable_setIntegral_centeredJ1 hΛ hσ hθ hC₀ W P t (p k) (q k) hSm hS).const_mul (c k)]
  simp [integral_const_mul, integral_setIntegral_centeredJ1 hΛ hσ hθ hC₀ W P t _ _ hS]

/-- The integral of `J̄₁^{(δ)}` over a set of finite measure is integrable in the center. -/
theorem integrableOn_centeredJ1 (P : Measure (CoefficientField d Λ)) [IsProbabilityMeasure P]
    (t : ℝ) (p q : Vec d) (a : CoefficientField d Λ) {S : Set (Vec d)} (hS : volume S < ⊤) :
    IntegrableOn (centeredJ1 P W t p q a) S :=
  IntegrableOn.of_bound hS
    (measurable_centeredJ1 hΛ hσ hθ hC₀ W P t p q).of_uncurry_left.aestronglyMeasurable _
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact abs_centeredJ1_le hΛ W P t p q a x)

/-- **Additivity of the combination**: for `S' ⊆ S` of finite measure,
`∫_S = ∫_{S'} + ∫_{S \ S'}`. -/
theorem comboIntegral_eq_add_diff (P : Measure (CoefficientField d Λ)) [IsProbabilityMeasure P]
    (t : ℝ) {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d) {S S' : Set (Vec d)}
    (hSm : MeasurableSet S) (hS' : MeasurableSet S') (hSS : S' ⊆ S) (hS : volume S < ⊤)
    (a : CoefficientField d Λ) :
    comboIntegral P W t c p q S a =
      comboIntegral P W t c p q S' a + comboIntegral P W t c p q (S \ S') a := by
  unfold comboIntegral
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_add]
  congr 1
  have h := integrableOn_centeredJ1 hΛ hσ hθ hC₀ W P t (p k) (q k) a hS
  rw [← setIntegral_union Set.disjoint_sdiff_right (hSm.diff hS') (h.mono_set hSS)
    (h.mono_set Set.sdiff_subset), Set.union_sdiff_cancel hSS]

end Basic

/-- **A small centered error** from a bound on the absolute value. -/
theorem SmallCentered.of_abs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {s θ : ℝ} (h : OsBound P (fun ω => |X ω|) s θ) (hX : Measurable X) (h0 : ∫ ω, X ω ∂P = 0) :
    SmallCentered P X s θ :=
  ⟨h.of_le hX fun _ => le_abs_self _, h.of_le hX.neg fun _ => neg_le_abs _, h0⟩

private lemma osBound_const_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s θ : ℝ} (hs : 0 < s) (hθ : 0 < θ) :
    OsBound P (fun _ => 0) s θ := by
  refine ⟨measurable_const, hs, hθ, ?_⟩
  simp only [max_self, mul_zero, Real.zero_rpow hs.ne', Real.exp_zero, ENNReal.ofReal_one,
    lintegral_const, measure_univ, mul_one]
  norm_num

/-- **A combination with coefficients in `[-1, 1]`** of `n` variables with `|Y_k| ≤ O_s(θ)` is
`O_s((n + 1)θ)` in absolute value (`s ≥ 1`). -/
theorem osBound_abs_sum_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {c : Fin n → ℝ} {Y : Fin n → Ω → ℝ} {s θ : ℝ} (hs : 1 ≤ s)
    (hθ : 0 < θ) (hc : ∀ k, |c k| ≤ 1) (hY : ∀ k, OsBound P (fun ω => |Y k ω|) s θ)
    {X : Ω → ℝ} (hX : Measurable X) (hXY : ∀ ω, X ω = ∑ k, c k * Y k ω) :
    OsBound P (fun ω => |X ω|) s ((n + 1) * θ) := by
  have hXa : Measurable fun ω => |X ω| := continuous_abs.measurable.comp hX
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (osBound_const_zero (P := P) (by linarith) (by positivity)).of_le hXa fun ω => ?_
    simp [hXY ω]
  · have hS := osBound_finset_sum (P := P) Finset.univ
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) hs (fun k _ => hY k)
    refine (hS.of_le hXa fun ω => ?_).mono_scale ?_
    · rw [hXY ω]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hc k)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith

/-- `R^{d/2} (C R^{-d/2 - x}) = C R^{-x}`. -/
private lemma rpow_half_mul_rpow {R : ℝ} (hR : 0 < R) (C x : ℝ) :
    R ^ ((d : ℝ) / 2) * (C * R ^ (-(d : ℝ) / 2 - x)) = C * R ^ (-x) := by
  rw [show -(d : ℝ) / 2 - x = -((d : ℝ) / 2) + -x by ring, Real.rpow_add hR,
    Real.rpow_neg hR.le ((d : ℝ) / 2), mul_left_comm,
    mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hR _).ne']

/-- The integral of `J̄₁^{(δ)}` over the frame `□_R(z) \ S` is `R^d` times the block of (5.90)
with the weight `1_{□_R(z) \ S}`. -/
private theorem setIntegral_diff_eq_centeredBlock (P : Measure (CoefficientField d Λ))
    (W : LocalizedFamily d Λ δ γ α σ θ C₀) (t : ℝ) (p q : Vec d) (a : CoefficientField d Λ)
    (z : Vec d) {R : ℝ} (hR : 0 < R) {S : Set (Vec d)} (hS : MeasurableSet S) :
    ∫ x in cube z R \ S, centeredJ1 P W t p q a x = R ^ (d : ℝ) *
      centeredBlock P (familyJ1 W) a z R t ((cube z R \ S).indicator fun _ => 1) p q := by
  unfold centeredBlock
  rw [← mul_assoc, ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero, one_mul]
  have e : ∀ x, (cube z R \ S).indicator (fun _ => (1 : ℝ)) x *
      (familyJ1 W a x t p q - ∫ a', familyJ1 W a' x t p q ∂P) =
      (cube z R \ S).indicator (centeredJ1 P W t p q a) x := by
    intro x
    by_cases hx : x ∈ cube z R \ S <;> simp [hx, centeredJ1]
  simp_rw [e]
  rw [setIntegral_indicator ((measurableSet_cube z R).diff hS),
    Set.inter_eq_right.mpr Set.sdiff_subset]

/-- **Lemma 5.29 (ii) for the combination, (5.113)**: for `β ∈ [0, 1]` and
`R^{βη} ≤ t ≤ R^{β/(1+δ)}`, the normalized integral `R^{-d/2} ∫_{□_R(z) \ S}` of the combination
over a frame of width at most `R^β` is a small centered error `O_s((n + 1) C R^{-(1-β)/2})`. -/
theorem exists_smallCentered_comboIntegral_frame {s η : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hw : BlockWindow d s δ γ η) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {C' : ℝ}
    (hc : LocalizationConstants d δ γ α σ θ C₀ C') :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, IsLocalization P s δ γ α σ θ C₀ C' W →
      ∀ {n : ℕ} (c : Fin n → ℝ) (p q : Fin n → Vec d), (∀ k, |c k| ≤ 1) →
      (∀ k, euclideanNorm (p k) < 1) → (∀ k, euclideanNorm (q k) < 1) →
      ∀ R t : ℝ, 1 ≤ R → 2 ≤ t → R ^ (β * η) ≤ t → t ≤ R ^ (β / (1 + δ)) →
      ∀ (z : Vec d) (S : Set (Vec d)), MeasurableSet S → cube z (R - R ^ β) ⊆ S →
      SmallCentered P (fun a => R ^ (-(d : ℝ) / 2) * comboIntegral P W t c p q (cube z R \ S) a)
        s ((n + 1) * C * R ^ (-((1 - β) / 2))) := by
  obtain ⟨C, hC, hB⟩ := blockBoundary_holds d hd Λ s δ γ η hΛ hw β hβ0 hβ1 α σ θ C₀ C' hc
  refine ⟨C, hC, fun P hP W hW n c p q hc1 hp hq R t hR ht ht1 ht2 z S hS hS1 => ?_⟩
  have := hP.1
  obtain ⟨-, -, -, hσ', -, hθ', -, hC₀', -⟩ := hc
  have hs1 : 1 < s := hw.1
  have hΛ0 : 0 ≤ Λ := by linarith
  have hR0 : 0 < R := by linarith
  have hSd : MeasurableSet (cube z R \ S) := (measurableSet_cube z R).diff hS
  set f : Vec d → ℝ := (cube z R \ S).indicator fun _ => 1 with hfdef
  have hf : Measurable f := measurable_const.indicator hSd
  have hf1 : ∀ x, |f x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ cube z R \ S <;> simp [hfdef, hx]
  have hfs : Function.support f ⊆ cube z R \ cube z (R - R ^ β) := by
    intro x hx
    have hx' : x ∈ cube z R \ S := by
      by_contra h
      exact hx (by simp [hfdef, h])
    exact ⟨hx'.1, fun h => hx'.2 (hS1 h)⟩
  have hk : ∀ k, OsBound P (fun a => |R ^ ((d : ℝ) / 2) *
      centeredBlock P (familyJ1 W) a z R t f (p k) (q k)|) s (C * R ^ (-((1 - β) / 2))) := by
    intro k
    have h := (hB P hP W hW R t hR ht ht1 ht2 z (p k) (q k) (hp k) (hq k) f hf hf1 hfs).const_mul
      (Real.rpow_pos_of_pos hR0 ((d : ℝ) / 2))
    rw [rpow_half_mul_rpow hR0] at h
    simpa only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hR0 ((d : ℝ) / 2))] using h
  have hsum : ∀ a, R ^ (-(d : ℝ) / 2) * comboIntegral P W t c p q (cube z R \ S) a =
      ∑ k, c k * (R ^ ((d : ℝ) / 2) * centeredBlock P (familyJ1 W) a z R t f (p k) (q k)) := by
    intro a
    unfold comboIntegral
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [setIntegral_diff_eq_centeredBlock P W t (p k) (q k) a z hR0 hS]
    have e : R ^ (-(d : ℝ) / 2) * R ^ (d : ℝ) = R ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_add hR0]
      congr 1
      ring
    rw [← e]
    ring
  have hXm : Measurable fun a => R ^ (-(d : ℝ) / 2) * comboIntegral P W t c p q (cube z R \ S) a :=
    (measurable_comboIntegral hΛ0 hσ' hθ' hC₀' W P t c p q hSd).const_mul _
  refine SmallCentered.of_abs ?_ hXm ?_
  · have h := osBound_abs_sum_mul (P := P) hs1.le (by positivity) hc1 hk hXm hsum
    simpa only [mul_assoc] using h
  · rw [integral_const_mul, integral_comboIntegral hΛ0 hσ' hθ' hC₀' W P t c p q hSd
      ((measure_mono Set.sdiff_subset).trans_lt (volume_cube_lt_top z R)), mul_zero]

end QSH
