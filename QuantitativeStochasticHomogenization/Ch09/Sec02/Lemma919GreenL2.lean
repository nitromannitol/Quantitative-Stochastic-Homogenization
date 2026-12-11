import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma919FluxWeighted
import QuantitativeStochasticHomogenization.Ch09.Sec02.Lemma914Moment

/-!
# Lemma 9.19, Step 1: `∇_zP(r, x, ·) ∈ L²(ℝ^d)` for almost every time

Armstrong–Kuusi–Mourrat, proof of Lemma 9.19, Step 1, AKM.txt 23766-23771. In (9.87) the
gradient `∇_zP(t + s − t′, x, ·)` is paired with the gradients of the correctors and with the flux
correctors, which are only square integrable against Gaussians; the pairing needs
`∇_zP(t + s − t′, x, ·) ∈ L²(ℝ^d)`. The book uses this without comment.

Filled gap (c95i): from (E.8) (`HasGradYCylinderBound`), the square of `|∇_yP(·, x, ·)|` on a
backward cylinder `Q_r(t, y)`, `r = √t/2`, is at most `|Q_r| r^{-2} C² t^{-d} exp(-2α|x − y|²/(4t))`
(`lintegral_sq_cylinder_le`); the average over the centers `y` (`lintegral_average_balls`) gives
`∫_{3t/4}^{t} ∫_{ℝ^d} |∇_yP(s, x, y)|² dy ds < ∞` (`lintegral_sq_gradY_slab_lt_top`), hence, by
Tonelli and a countable cover of `(0, ∞)` by such slabs, `∇_yP(s, x, ·) ∈ L²(ℝ^d)` for almost
every `s > 0` (`ae_lintegral_sq_gradY_lt_top`, `ae_memLp_gradY_of_E1`).
-/

open MeasureTheory Set Filter

open scoped ENNReal

noncomputable section

namespace QSH

namespace Lemma919

variable {d : ℕ}

open SemigroupRegularity GreenGradientVersion

/-- `|Q_r(t, y)| = r^{d+2} |B₁|`. -/
theorem volume_backwardCylinder_eq_919 (y : Vec d) (t : ℝ) {r : ℝ} (hr : 0 < r) :
    volume (backwardCylinder y t r) =
      ENNReal.ofReal (r ^ (d + 2)) * volume (PDE.euclideanBall (0 : Vec d) 1) := by
  rw [backwardCylinder, Measure.volume_eq_prod, Measure.prod_prod, ball_eq_euclideanBall y hr,
    PDE.volume_euclideanBall_eq_unit_mul_of_pos y hr, Real.volume_Ioo, sub_sub_cancel, pow_add,
    ENNReal.ofReal_mul (by positivity)]
  ring

/-- **(E.8) squared**: `r² ∫_{Q_r(t, y)} |∇_yP(s, x, y')|² ≤ |Q_r| (C t^{-d/2} e^{-α|x−y|²/(4t)})²`. -/
theorem lintegral_sq_cylinder_le {DyG : ℝ → Vec d → Vec d → Vec d} {C α : ℝ}
    (hB : HasGradYCylinderBound DyG C α)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2))
    {t : ℝ} (ht : 0 < t) (x y : Vec d) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) (Real.sqrt t / 2)) :
    ENNReal.ofReal r ^ 2 * ∫⁻ z in backwardCylinder y t r,
        ENNReal.ofReal (euclideanNorm (DyG z.2 x z.1)) ^ 2 ≤
      volume (backwardCylinder y t r) *
        ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t))) ^ 2 := by
  have hr0 : 0 < r := hr.1
  set Q := backwardCylinder y t r with hQdef
  set f : Vec d × ℝ → ℝ := fun z => euclideanNorm (DyG z.2 x z.1) with hf
  have hfm : Measurable f :=
    PDE.continuous_vecEuclideanNorm.measurable.comp
      (hm.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst)))
  have hQ := volume_backwardCylinder_eq_919 y t hr0
  have hω0 : volume (PDE.euclideanBall (0 : Vec d) 1) ≠ 0 :=
    (PDE.volume_euclideanBall_pos 0 one_pos).ne'
  have hωtop : volume (PDE.euclideanBall (0 : Vec d) 1) ≠ ⊤ :=
    PDE.volume_euclideanBall_ne_top 0 zero_le_one
  have hQ0 : volume Q ≠ 0 := by
    rw [hQ]; exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hω0
  have hQtop : volume Q ≠ ⊤ := by
    rw [hQ]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hωtop
  set μ : Measure (Vec d × ℝ) := (volume Q)⁻¹ • volume.restrict Q with hμ
  have hB' : ENNReal.ofReal r * eLpNorm f 2 μ ≤
      ENNReal.ofReal (C * t ^ (-(d : ℝ) / 2) * Real.exp (-α * euclideanSq (x - y) / (4 * t))) :=
    hB t ht x y r hr
  have hpow : eLpNorm f 2 μ ^ 2 = (volume Q)⁻¹ * ∫⁻ z in Q, ENNReal.ofReal (f z) ^ 2 := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := 2) two_ne_zero
      hfm.aestronglyMeasurable
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h
    rw [h, hμ, lintegral_smul_measure, smul_eq_mul]
    congr 1
    refine lintegral_congr fun z => ?_
    rw [Real.enorm_eq_ofReal (by simp only [hf]; exact Real.sqrt_nonneg _)]
  have hint : ∫⁻ z in Q, ENNReal.ofReal (f z) ^ 2 = volume Q * eLpNorm f 2 μ ^ 2 := by
    rw [hpow, ← mul_assoc, ENNReal.mul_inv_cancel hQ0 hQtop, one_mul]
  calc ENNReal.ofReal r ^ 2 * ∫⁻ z in Q, ENNReal.ofReal (f z) ^ 2
      = volume Q * (ENNReal.ofReal r * eLpNorm f 2 μ) ^ 2 := by rw [hint, mul_pow]; ring
    _ ≤ _ := by gcongr

/-- **`∫_{3t/4}^{t} ∫ |∇_yP(s, x, y)|² dy ds < ∞`**: (E.8) squared and averaged over the centers
of the cylinders `Q_{√t/2}(t, y)`. -/
theorem lintegral_sq_gradY_slab_lt_top {DyG : ℝ → Vec d → Vec d → Vec d} {C α : ℝ}
    (hB : HasGradYCylinderBound DyG C α)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2))
    (hC : 0 ≤ C) (hα : 0 < α) {t : ℝ} (ht : 0 < t) (x : Vec d) :
    ∫⁻ z in univ ×ˢ Ioo (t - (Real.sqrt t / 2) ^ 2) t,
        ENNReal.ofReal (euclideanNorm (DyG z.2 x z.1)) ^ 2 < ⊤ := by
  have hr0 : 0 < Real.sqrt t / 2 := by positivity
  have hFm : Measurable fun z : Vec d × ℝ =>
      ENNReal.ofReal (euclideanNorm (DyG z.2 x z.1)) ^ 2 :=
    (ENNReal.measurable_ofReal.comp (PDE.continuous_vecEuclideanNorm.measurable.comp
      (hm.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))))).pow_const 2
  have havg := lintegral_average_balls hr0 measurableSet_Ioo hFm
    (S := Ioo (t - (Real.sqrt t / 2) ^ 2) t)
  have hωtop : volume (PDE.euclideanBall (0 : Vec d) 1) ≠ ⊤ :=
    PDE.volume_euclideanBall_ne_top 0 zero_le_one
  have hloc : ∀ y : Vec d, ENNReal.ofReal (Real.sqrt t / 2) ^ 2 *
      ∫⁻ z in ball y (Real.sqrt t / 2) ×ˢ Ioo (t - (Real.sqrt t / 2) ^ 2) t,
        ENNReal.ofReal (euclideanNorm (DyG z.2 x z.1)) ^ 2 ≤
      ENNReal.ofReal ((Real.sqrt t / 2) ^ (d + 2)) * volume (PDE.euclideanBall (0 : Vec d) 1) *
        (ENNReal.ofReal ((C * t ^ (-(d : ℝ) / 2)) ^ 2) *
          ENNReal.ofReal (Real.exp (-(2 * α) * euclideanSq (x - y) / (4 * t)))) := by
    intro y
    refine (lintegral_sq_cylinder_le hB hm ht x y ⟨hr0, le_rfl⟩).trans (le_of_eq ?_)
    rw [volume_backwardCylinder_eq_919 y t hr0, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 2
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have hgauss : ∫⁻ y : Vec d,
      ENNReal.ofReal (Real.exp (-(2 * α) * euclideanSq (x - y) / (4 * t))) < ⊤ := by
    have e : (fun y : Vec d =>
        ENNReal.ofReal (Real.exp (-(2 * α) * euclideanSq (x - y) / (4 * t)))) =
        fun y => ENNReal.ofReal (Real.exp (-(2 * α) * euclideanSq (y - x) / (4 * t))) := by
      funext y; rw [euclideanSq_sub_comm]
    rw [e, lintegral_exp_neg_euclideanSq_sub (by positivity : 0 < 2 * α) ht x]
    exact ENNReal.ofReal_lt_top
  have htot : ENNReal.ofReal (Real.sqrt t / 2) ^ 2 * (volume (ball (0 : Vec d) (Real.sqrt t / 2)) *
      ∫⁻ z in univ ×ˢ Ioo (t - (Real.sqrt t / 2) ^ 2) t,
        ENNReal.ofReal (euclideanNorm (DyG z.2 x z.1)) ^ 2) < ⊤ := by
    rw [← havg, ← lintegral_const_mul' _ _ (by finiteness)]
    refine (lintegral_mono hloc).trans_lt ?_
    rw [lintegral_const_mul' _ _ (by finiteness), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top (by finiteness) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgauss)
  have hne : ENNReal.ofReal (Real.sqrt t / 2) ^ 2 * volume (ball (0 : Vec d) (Real.sqrt t / 2)) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.2 hr0).ne') ?_
    rw [ball_eq_euclideanBall 0 hr0]
    exact (PDE.volume_euclideanBall_pos 0 hr0).ne'
  rw [← mul_assoc] at htot
  by_contra h
  rw [not_lt, top_le_iff] at h
  rw [h, ENNReal.mul_top hne] at htot
  exact lt_irrefl _ htot

/-- **`∫ |∇_yP(s, x, ·)|² < ∞` for almost every `s > 0`**: Tonelli on the slabs
`ℝ^d × (3q/4, q)`, `q` rational, which cover `(0, ∞)`. -/
theorem ae_lintegral_sq_gradY_lt_top {DyG : ℝ → Vec d → Vec d → Vec d} {C α : ℝ}
    (hB : HasGradYCylinderBound DyG C α)
    (hm : Measurable (fun p : ℝ × Vec d × Vec d => DyG p.1 p.2.1 p.2.2))
    (hC : 0 ≤ C) (hα : 0 < α) (x : Vec d) :
    ∀ᵐ s ∂(volume : Measure ℝ), 0 < s →
      ∫⁻ z, ENNReal.ofReal (euclideanNorm (DyG s x z)) ^ 2 < ⊤ := by
  have hFm : Measurable fun z : Vec d × ℝ =>
      ENNReal.ofReal (euclideanNorm (DyG z.2 x z.1)) ^ 2 :=
    (ENNReal.measurable_ofReal.comp (PDE.continuous_vecEuclideanNorm.measurable.comp
      (hm.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))))).pow_const 2
  have key : ∀ q : ℚ, ∀ᵐ s ∂(volume : Measure ℝ), 0 < (q : ℝ) →
      s ∈ Ioo ((q : ℝ) - (Real.sqrt (q : ℝ) / 2) ^ 2) (q : ℝ) →
      ∫⁻ z, ENNReal.ofReal (euclideanNorm (DyG s x z)) ^ 2 < ⊤ := by
    intro q
    by_cases hq : 0 < (q : ℝ)
    · have h := lintegral_sq_gradY_slab_lt_top hB hm hC hα hq x
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
        lintegral_prod_symm _ hFm.aemeasurable] at h
      have h2 := ae_lt_top' (hFm.lintegral_prod_left' (μ := volume)).aemeasurable h.ne
      rw [ae_restrict_iff' measurableSet_Ioo] at h2
      filter_upwards [h2] with s hs _ hsS
      simpa using hs hsS
    · exact Eventually.of_forall fun s h => (hq h).elim
  filter_upwards [ae_all_iff.2 key] with s hs hs0
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s < 4 * s / 3 by linarith)
  refine hs q (by linarith) ⟨?_, hq1⟩
  rw [div_pow, Real.sq_sqrt (by linarith)]
  linarith

/-- **`∇_yP(s, x, ·) ∈ L²(ℝ^d)` for almost every `s > 0`**, for every parabolic Green function,
from Proposition E.1 ((E.8), through `greenBounds_of_propositionE1`) and the jointly measurable
version of `∇_yP` (`exists_measurable_gradY`). -/
theorem ae_memLp_gradY_of_E1 {Λ : ℝ} (hE1 : propositionE1_statement d Λ) (hΛ : 1 ≤ Λ)
    {a : CoefficientField d Λ} {G : ℝ → Vec d → Vec d → ℝ} {DxG DyG : ℝ → Vec d → Vec d → Vec d}
    (hG : IsParabolicGreenFunction a G DxG DyG)
    (hY : ∀ t : ℝ, 0 < t → ∀ x : Vec d, HasWeakGradient univ (G t x) (DyG t x)) (x : Vec d) :
    ∀ᵐ s ∂(volume : Measure ℝ), 0 < s → ∀ i, MemLp (fun z => DyG s x z i) 2 volume := by
  obtain ⟨Cf, hCf⟩ := greenBounds_of_propositionE1 hE1
  set α : ℝ := (2 * Λ)⁻¹ with hαdef
  have hα : α ∈ Ioo (0 : ℝ) Λ⁻¹ := ⟨by positivity, by
    rw [hαdef]; exact inv_strictAnti₀ (by positivity) (by linarith)⟩
  obtain ⟨D, hGD, -, hmD, hDeq⟩ := exists_measurable_gradY hG hY
  have hb := hCf a G DxG D hGD α hα
  have hB : HasGradYCylinderBound D (Cf α) α := fun t ht x y r hr =>
    le_trans (by gcongr; exact le_add_self) ((hb t ht x y).2 r hr)
  have hC : 0 ≤ Cf α := by
    have h := (hb 1 one_pos 0 0).1
    simp only [sub_self, Real.one_rpow, mul_one] at h
    have e : euclideanSq (0 : Vec d) = 0 := by simp [euclideanSq, dot]
    rw [e, mul_zero, zero_div, Real.exp_zero, mul_one] at h
    exact (abs_nonneg _).trans h
  filter_upwards [ae_lintegral_sq_gradY_lt_top hB hmD hC hα.1 x] with s hs hs0 i
  have hfin := hs hs0
  have hDm : Measurable fun z => D s x z :=
    hmD.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hnm : Measurable fun z => euclideanNorm (D s x z) ^ 2 :=
    (PDE.continuous_vecEuclideanNorm.measurable.comp hDm).pow_const 2
  have hdom : Integrable fun z => euclideanNorm (D s x z) ^ 2 := by
    refine ⟨hnm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg _)]
    refine lt_of_eq_of_lt (lintegral_congr fun z => ?_) hfin
    exact ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2
  have hmi : AEStronglyMeasurable (fun z => DyG s x z i) volume :=
    (locallyIntegrableOn_univ.1 ((hY s hs0 x) i).2.1).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hmi).2 (hdom.mono' (hmi.pow 2) ?_)
  filter_upwards [hDeq s hs0 x] with z hz
  rw [← hz, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_component_le_euclideanNorm _ i) 2

end Lemma919

end QSH
