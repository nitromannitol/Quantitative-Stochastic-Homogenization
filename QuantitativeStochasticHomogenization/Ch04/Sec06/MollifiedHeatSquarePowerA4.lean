import QuantitativeStochasticHomogenization.Ch04.Sec06.NegativeSobolevTimeIntegrals

/-!
# Section 4.6: Lemma A.4 for the (D.26) square function at `p ≥ 2`

Armstrong–Kuusi–Mourrat, proof of Theorem 4.24, (4.125), the case `α ∈ ℕ` (AKM 11461-11521);
piece P6a of the plan qa-t424w. The large times of (D.26) are
`∫ Ψ(x) (∫_{ε²}^1 t^α |(f_ε ∗ Φ(t))(x)|² dt/t)^{p/2} dx`, `Ψ(x) = exp(-|x|)`, and the book bounds
them by Lemma A.4 in `t`, the power `p/2`, and Lemma A.4 in `x` (AKM 11486-11521). Main has the
case `p = 2` only (`exists_osBound_lintegral_weighted_sq`).

* `osBound_setIntegral_weighted_sq` (Lemma A.4 in `t`): if `|X(t)| ≤ O_σ(K(t))` for `t ∈ T` and
  `w > 0` on `T`, then `w |X|²` is a.s. integrable on `T` and
  `∫_T w |X|² ≤ O_{σ/2}(C_{σ/2} ∫_T w K²)`.
* `exists_osBound_heatSquarePower`: if `|X(x, t)| ≤ O_σ(K(t))` for every `x` and `t ∈ T`, then
  `∫ Ψ(x) (∫_T w(t) |X(x, t)|² dt)^{p/2} dx ≤ O_{σ/p}(C_{σ/p} ∫ Ψ · (C_{σ/2} ∫_T w K²)^{p/2})`:
  Lemma A.4 in `t` at every `x`, then `OsBound.rpow` with `p/2`, then Lemma A.4 in `x`. The
  inner integrals are a.s. finite for a.e. `x` (Fubini on the exceptional set, `ae_ae_comm`),
  which turns the Bochner integrals of Lemma A.4 into the lower Lebesgue integrals of (D.26).
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Lemma A.4 in time for a weighted square**: if `|X(t)| ≤ O_σ(K(t))` for every `t ∈ T`,
`w > 0` on `T` and `w K²` is integrable on `T`, then `w |X|²` is a.s. integrable on `T` and
`∫_T w |X|² ≤ O_{σ/2}(C_{σ/2} ∫_T w K²)` (`osBound_integral_lemmaA4` on `volume.restrict T`). -/
theorem osBound_setIntegral_weighted_sq [IsProbabilityMeasure P] {T : Set ℝ}
    (hT : MeasurableSet T) (hTv : 0 < volume T) {σ : ℝ} (hσ : 0 < σ) {X : Ω → ℝ → ℝ}
    (hXm : Measurable (Function.uncurry X)) {w K : ℝ → ℝ} (hwm : Measurable w)
    (hw0 : ∀ t ∈ T, 0 < w t) (hKm : Measurable K)
    (hKi : IntegrableOn (fun t => w t * K t ^ (2 : ℝ)) T)
    (hX : ∀ t ∈ T, OsBound P (fun a => |X a t|) σ (K t)) :
    (∀ᵐ a ∂P, IntegrableOn (fun t => w t * |X a t| ^ (2 : ℝ)) T) ∧
      OsBound P (fun a => ∫ t in T, w t * |X a t| ^ (2 : ℝ)) (σ / 2)
        (lemmaA4Const (σ / 2) * ∫ t in T, w t * K t ^ (2 : ℝ)) := by
  classical
  set Y : ℝ → Ω → ℝ := fun t a => if t ∈ T then w t * |X a t| ^ (2 : ℝ) else 0 with hY
  set v : ℝ → ℝ := fun t => if t ∈ T then w t * K t ^ (2 : ℝ) else 1 with hv
  have hYm : Measurable (Function.uncurry Y) := by
    change Measurable (fun r : ℝ × Ω => if r.1 ∈ T then w r.1 * |X r.2 r.1| ^ (2 : ℝ) else 0)
    refine Measurable.ite (measurable_fst hT) ?_ measurable_const
    exact (hwm.comp measurable_fst).mul ((hXm.comp measurable_swap).abs.pow_const _)
  have hY0 : ∀ t a, 0 ≤ Y t a := fun t a => by
    simp only [hY]
    split_ifs with h
    · exact mul_nonneg (hw0 t h).le (Real.rpow_nonneg (abs_nonneg _) _)
    · exact le_rfl
  have hvm : Measurable v := Measurable.ite hT (hwm.mul (hKm.pow_const _)) measurable_const
  have hvi : Integrable v (volume.restrict T) :=
    hKi.congr_fun (fun t ht => by simp only [hv, ht, ↓reduceIte]) hT
  have hvT : ∫ t in T, v t = ∫ t in T, w t * K t ^ (2 : ℝ) :=
    setIntegral_congr_fun hT fun t ht => by simp only [hv, ht, ↓reduceIte]
  have hpos : ∀ t ∈ T, 0 < w t * K t ^ (2 : ℝ) := fun t ht =>
    mul_pos (hw0 t ht) (Real.rpow_pos_of_pos (hX t ht).scale_pos _)
  have hIpos : 0 < ∫ t in T, w t * K t ^ (2 : ℝ) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hKi).2 ?_
    · filter_upwards [ae_restrict_mem hT] with t ht using (hpos t ht).le
    · have hsub : T ⊆ Function.support (fun t => w t * K t ^ (2 : ℝ)) ∩ T :=
        fun t ht => ⟨(hpos t ht).ne', ht⟩
      exact hTv.trans_le (measure_mono hsub)
  have hYos : ∀ t, OsBound P (Y t) (σ / 2) (v t) := by
    intro t
    by_cases ht : t ∈ T
    · have h2 := (hX t ht).rpow (fun a => abs_nonneg _) two_pos
      convert h2.const_mul (hw0 t ht) using 1
      · funext a
        simp only [hY, ht, ↓reduceIte]
      · simp only [hv, ht, ↓reduceIte]
    · have e1 : Y t = fun _ => 0 := by
        funext a
        simp only [hY, ht, ↓reduceIte]
      rw [e1]
      refine osBound_zero (div_pos hσ two_pos) ?_
      simp only [hv, ht, ↓reduceIte]
      exact one_pos
  obtain ⟨hint, hZ⟩ := osBound_integral_lemmaA4 (P := P) (μ := volume.restrict T) hYm hY0 hvm
    hvi (by rw [hvT]; exact hIpos) hYos
  have hYT : ∀ a, ∫ t in T, Y t a = ∫ t in T, w t * |X a t| ^ (2 : ℝ) := fun a =>
    setIntegral_congr_fun hT fun t ht => by simp only [hY, ht, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · filter_upwards [hint] with a ha
    exact IntegrableOn.congr_fun ha (fun t ht => by simp only [hY, ht, ↓reduceIte]) hT
  · rw [hvT] at hZ
    simpa only [hYT] using hZ

/-- **Lemma A.4 for the (D.26) square function** (AKM 11486-11521): if `|X(x, t)| ≤ O_σ(K(t))`
for every `x` and every `t ∈ T`, `w > 0` on `T` and `w K²` is integrable on `T`, then a.s.
`∫ exp(-|x|) (∫_T w(t) |X(x, t)|² dt)^{p/2} dx ≤ Z` with
`Z ≤ O_{σ/p}(C_{σ/p} ∫ exp(-|x|) dx · (C_{σ/2} ∫_T w K²)^{p/2})`. -/
theorem exists_osBound_heatSquarePower [IsProbabilityMeasure P] {T : Set ℝ}
    (hT : MeasurableSet T) (hTv : 0 < volume T) {σ p : ℝ} (hσ : 0 < σ) (hp : 0 < p)
    {X : Ω → Vec d → ℝ → ℝ} (hXm : Measurable (fun q : Ω × (Vec d × ℝ) => X q.1 q.2.1 q.2.2))
    {w K : ℝ → ℝ} (hwm : Measurable w) (hw0 : ∀ t ∈ T, 0 < w t) (hKm : Measurable K)
    (hKi : IntegrableOn (fun t => w t * K t ^ (2 : ℝ)) T)
    (hX : ∀ x, ∀ t ∈ T, OsBound P (fun a => |X a x t|) σ (K t)) :
    ∃ Z : Ω → ℝ, Measurable Z ∧ (∀ a, 0 ≤ Z a) ∧
      OsBound P Z (σ / p) (lemmaA4Const (σ / p) * expWeightMass d *
        (lemmaA4Const (σ / 2) * ∫ t in T, w t * K t ^ (2 : ℝ)) ^ (p / 2)) ∧
      ∀ᵐ a ∂P, ∫⁻ x, ENNReal.ofReal (Real.exp (-euclideanNorm x)) *
          (∫⁻ t in T, ENNReal.ofReal (w t * |X a x t| ^ (2 : ℝ))) ^ (p / 2) ≤
        ENNReal.ofReal (Z a) := by
  set L := lemmaA4Const (σ / 2) * ∫ t in T, w t * K t ^ (2 : ℝ) with hL
  -- the inner time integral, jointly measurable in `(x, a)`
  set S : Vec d → Ω → ℝ := fun x a => ∫ t in T, w t * |X a x t| ^ (2 : ℝ) with hS
  have hXx : ∀ x, Measurable (Function.uncurry fun a t => X a x t) := fun x =>
    hXm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hFm : Measurable (fun r : (Vec d × Ω) × ℝ => w r.2 * |X r.1.2 r.1.1 r.2| ^ (2 : ℝ)) :=
    (hwm.comp measurable_snd).mul ((hXm.comp ((measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).abs.pow_const _)
  have hSm : Measurable (Function.uncurry S) :=
    (StronglyMeasurable.integral_prod_right' (ν := volume.restrict T)
      hFm.stronglyMeasurable).measurable
  have hS0 : ∀ x a, 0 ≤ S x a := fun x a =>
    setIntegral_nonneg hT fun t ht =>
      mul_nonneg (hw0 t ht).le (Real.rpow_nonneg (abs_nonneg _) _)
  -- Lemma A.4 in `t` at every `x`
  have h1 : ∀ x, (∀ᵐ a ∂P, IntegrableOn (fun t => w t * |X a x t| ^ (2 : ℝ)) T) ∧
      OsBound P (S x) (σ / 2) L := fun x =>
    osBound_setIntegral_weighted_sq hT hTv hσ (hXx x) hwm hw0 hKm hKi (hX x)
  have hLpos : 0 < L := (h1 0).2.scale_pos
  -- the power `p/2`, then Lemma A.4 in `x`
  set Y : Vec d → Ω → ℝ := fun x a => Real.exp (-euclideanNorm x) * S x a ^ (p / 2) with hY
  set θ : Vec d → ℝ := fun x => Real.exp (-euclideanNorm x) * L ^ (p / 2) with hθ
  have hYm : Measurable (Function.uncurry Y) :=
    (measurable_expWeight.comp measurable_fst).mul (hSm.pow_const _)
  have hY0 : ∀ x a, 0 ≤ Y x a := fun x a =>
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hS0 x a) _)
  have hθm : Measurable θ := measurable_expWeight.mul_const _
  have hθi : Integrable θ := integrable_expWeight.mul_const _
  have hθint : ∫ x, θ x = expWeightMass d * L ^ (p / 2) := integral_mul_const _ _
  have hθpos : 0 < ∫ x, θ x := by
    rw [hθint]
    exact mul_pos expWeightMass_pos (Real.rpow_pos_of_pos hLpos _)
  have hYos : ∀ x, OsBound P (Y x) (σ / p) (θ x) := by
    intro x
    have h2 := (h1 x).2.rpow (hS0 x) (half_pos hp)
    rw [div_div_div_cancel_right₀ two_ne_zero] at h2
    exact h2.const_mul (Real.exp_pos _)
  obtain ⟨hint, hZ⟩ := osBound_integral_lemmaA4 (P := P) (μ := (volume : Measure (Vec d)))
    hYm hY0 hθm hθi hθpos hYos
  refine ⟨fun a => ∫ x, Y x a, hZ.1, fun a => integral_nonneg fun x => hY0 x a, ?_, ?_⟩
  · rw [hθint, ← mul_assoc] at hZ
    exact hZ
  -- a.s., the inner integrals are finite for a.e. `x` (Fubini on the exceptional set)
  have hfin : ∀ᵐ a ∂P, ∀ᵐ x, ∫⁻ t in T, ENNReal.ofReal (w t * |X a x t| ^ (2 : ℝ)) < ∞ := by
    have hm : Measurable (fun q : Vec d × Ω =>
        ∫⁻ t in T, ENNReal.ofReal (w t * |X q.2 q.1 t| ^ (2 : ℝ))) :=
      Measurable.lintegral_prod_right' (ν := volume.restrict T) hFm.ennreal_ofReal
    refine (Measure.ae_ae_comm (μ := (volume : Measure (Vec d))) (ν := P)
      (p := fun x a => ∫⁻ t in T, ENNReal.ofReal (w t * |X a x t| ^ (2 : ℝ)) < ∞)
      (measurableSet_lt hm measurable_const)).1 (Eventually.of_forall fun x => ?_)
    filter_upwards [(h1 x).1] with a ha using ha.lintegral_lt_top
  filter_upwards [hint, hfin] with a ha hfa
  rw [ofReal_integral_eq_lintegral_ofReal ha (Eventually.of_forall fun x => hY0 x a)]
  refine le_of_eq (lintegral_congr_ae ?_)
  filter_upwards [hfa] with x hx
  have hnn : 0 ≤ᵐ[volume.restrict T] fun t => w t * |X a x t| ^ (2 : ℝ) := by
    filter_upwards [ae_restrict_mem hT] with t ht
    exact mul_nonneg (hw0 t ht).le (Real.rpow_nonneg (abs_nonneg _) _)
  have hmeas : AEStronglyMeasurable (fun t => w t * |X a x t| ^ (2 : ℝ)) (volume.restrict T) :=
    (hwm.mul ((hXm.comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))).abs.pow_const _)).aestronglyMeasurable
  have hSx : ∫⁻ t in T, ENNReal.ofReal (w t * |X a x t| ^ (2 : ℝ)) = ENNReal.ofReal (S x a) := by
    simp only [hS]
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, ENNReal.ofReal_toReal hx.ne]
  simp only [hY]
  rw [hSx, ENNReal.ofReal_rpow_of_nonneg (hS0 x a) (half_pos hp).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]

end QSH
