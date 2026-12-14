import QuantitativeStochasticHomogenization.Ch05.Sec04.Theorem41Inputs

/-!
# Theorem 4.1, (4.4): the energy density of the corrector, for `s ∈ (0, 1)`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
proof of Theorem 4.1, Step 1: "The above identities, (4.127), (4.128) and the triangle inequality
now give the desired bounds (4.2), (4.3) and (4.4). For the latter we also use the upper bound
(4.15)."

Notation: `Φ = Φ_{x,r}`, `G = e + ∇φ_e`, `v` the maximizer of `J₁(Φ, −e, 0)`, `δ = ∇v − G`.
By (4.14), `J₁(Φ, −e, 0) = ½ ∫ Φ ∇v·a∇v`, and with `∫ Φ = 1`

`½ ∫ Φ G·aG − ½ e·āe = (J₁(Φ, −e, 0) − ½ e·āe) − (J₁(Φ, −e, 0) − ½ ∫ Φ G·aG)`.

The first bracket is (4.127) at `(p, q) = (−e, 0)`, where `½ p·āp + ½ q·ā⁻¹q − p·q = ½ e·āe`
(`J1Heat_sub_homogenizedJ1`). The second is the linear term `∫ Φ δ·a∇v` (small by (4.128)) and the
quadratic term `½ ∫ Φ δ·aδ` (`O_{s/2}(C r^{-d})`, hence `O_s(C r^{-d/2})` for `s < 1` by (4.128) at
`2s < 2`) of `lemma_4_25_energy` (the book's Step 1 with (4.14), (4.15), (4.19)) at
`p = −e`, `q = 0`, `α = d/2`, where `G_ξ = G` since `ξ = −p + ā⁻¹q = e`. As in `lemma_4_25_energy`,
the argument stops at `s < 1` (the quadratic term is only `O_{s/2}`), and the constant `C(s, d, Λ)`
is chosen before the law and the homogenization datum.

The integrability of `Φ G·aG` is the energy bound of the Gaussian masks (`J1Mask`): `G` is, almost
surely and up to a null set, the gradient of an element of `A₁` of slope `e`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- The corrected field of slope `(−e, 0)` is `e + ∇φ_e`. -/
theorem lemma425Field_neg_zero_l41 {P : Measure (CoefficientField d Λ)} (S : HomogenizationData P)
    (e : Vec d) (a : CoefficientField d Λ) (y : Vec d) :
    lemma425Field S (-e) 0 a y = e + (S.corrector e).grad a y := by
  have hslope : homogenizedSlope S.homogenized (-e) 0 = e := by
    simp [homogenizedSlope]
  simp only [lemma425Field]
  rw [hslope]

/-- The homogenized energy `½ p·āp + ½ q·ā⁻¹q − p·q` at `(−e, 0)` is `½ e·āe`. -/
theorem homogenizedJ1_neg_zero_l41 (A : Mat d) (e : Vec d) :
    homogenizedJ1 A (-e) 0 = (1 / 2 : ℝ) * dot e (A.mulVec e) := by
  simp [homogenizedJ1, dot, Matrix.mulVec_neg]

/-- **Theorem 4.1, (4.4)**, for `s ∈ (0, 1)` (the book's argument; see the header), every `S`:
`|∫ Φ_{x,r} (½(e + ∇φ_e)·a(e + ∇φ_e) − ½ e·āe)| ≤ O_s(C r^{-d/2})`.

STATEMENT ERRATUM (E-4.4-s): (4.4) is proved for s ∈ (0, 1). For s ∈ [1, 2) the printed step
(the triangle inequality with (4.128)) bounds the nonnegative quadratic term `½∫Φ_r δ·aδ` only as
`O_{s/2}(Cr^{−d})`, s/2 < 1 (ERRATUM E-4.4-s / E-4.138-s). Not shown false. Slightly larger s is
reachable in d ⩾ 3 through (4.5); not pursued (no consumer). -/
theorem theorem_4_1_energy (hd : 2 ≤ d) (hΛ : 1 < Λ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ S : HomogenizationData P, ∀ e : Vec d, euclideanNorm e < 1 →
      ∀ (x : Vec d) (r : ℝ), 1 ≤ r →
        (∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y *
          dot (e + (S.corrector e).grad a y)
            ((a y).mulVec (e + (S.corrector e).grad a y))) volume) ∧
        AEOsBound P (fun a => |∫ y, heatKernel x r y *
            ((1 / 2 : ℝ) * dot (e + (S.corrector e).grad a y)
                ((a y).mulVec (e + (S.corrector e).grad a y)) -
              (1 / 2 : ℝ) * dot e (S.homogenized.mulVec e))|)
          s (C * r ^ (-(d : ℝ) / 2)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C₁, hC₁, h1⟩ := J1Heat_sub_homogenizedJ1 hd hΛ hs0 (by linarith : s < 2)
  obtain ⟨C₂, hC₂, h2⟩ := lemma_4_25_energy hd hΛ (α := (d : ℝ) / 2) (by linarith) le_rfl hs0 hs1
  have hc : 0 < (2 : ℝ) ^ s⁻¹ := Real.rpow_pos_of_pos two_pos _
  refine ⟨2 * (2 : ℝ) ^ s⁻¹ * (C₁ + C₂), by positivity,
    fun P hP S e he x r hr => ?_⟩
  have := hP.1
  have hr0 : 0 < r := by linarith
  have hΛ0 : 0 ≤ Λ := by linarith
  have hp : euclideanNorm (-e) < 1 := by rwa [BaseExponent.euclideanNorm_neg]
  have h0 : euclideanNorm (0 : Vec d) < 1 := by
    simp [euclideanNorm, euclideanSq, dot]
  have hF := lemma425Field_neg_zero_l41 S e
  -- almost surely: the field is `∇w` for `w ∈ A₁`, so the energy density is integrable
  have hint : ∀ᵐ a ∂P, Integrable (heatKernel x r) ∧
      Integrable (fun y => heatKernel x r y *
        dot (lemma425Field S (-e) 0 a y) ((a y).mulVec (lemma425Field S (-e) 0 a y))) volume ∧
      ∫ y, heatKernel x r y = 1 := by
    filter_upwards [ae_j1Structure hd hΛ hP S, ae_j1Mask_heatKernel hd hΛ hP S,
      ae_exists_harmonicA1_lemma425Field_l425 hd hΛ hP S (-e) 0] with a hS hM hw
    obtain ⟨w, hw⟩ := hw
    obtain ⟨c, hc⟩ := hS.liouville w
    have hg : ∀ᵐ y ∂(volume : Measure (Vec d)), lemma425Field S (-e) 0 a y =
        correctedAffineGrad S a c y := by
      filter_upwards [hw, hc] with y h1 h2
      rw [h1, h2]
    exact ⟨(hM x r hr0).integrable, ((hM x r hr0).integral_grad_dot_eq hg hg).1,
      (hM x r hr0).integral_eq_one⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [hint] with a ha
    simpa only [hF] using ha.2.1
  · set c0 : ℝ := (1 / 2 : ℝ) * dot e (S.homogenized.mulVec e) with hc0
    have hA := h1 P hP S x r hr (-e) 0 hp h0
    have hB := (h2 P hP S x r hr (-e) 0 hp h0).2
    rw [homogenizedJ1_neg_zero_l41] at hA
    rw [neg_div] at hA ⊢
    have hmax := (hA.max_l425 hB).const_mul two_pos
    -- the pathwise identity: the density average is the difference of the two brackets
    have key : ∀ᵐ a ∂P, |∫ y, heatKernel x r y *
        ((1 / 2 : ℝ) * dot (e + (S.corrector e).grad a y)
            ((a y).mulVec (e + (S.corrector e).grad a y)) - c0)| =
        |(J1Heat a x r (-e) 0 - c0) - (J1Heat a x r (-e) 0 - (1 / 2 : ℝ) * ∫ y, heatKernel x r y *
          dot (lemma425Field S (-e) 0 a y) ((a y).mulVec (lemma425Field S (-e) 0 a y)))| := by
      filter_upwards [hint] with a ha
      obtain ⟨hK, hi, hK1⟩ := ha
      have hi' : Integrable (fun y => heatKernel x r y * ((1 / 2 : ℝ) *
          dot (lemma425Field S (-e) 0 a y)
            ((a y).mulVec (lemma425Field S (-e) 0 a y)))) volume := by
        simpa only [mul_left_comm _ (1 / 2 : ℝ)] using hi.const_mul (1 / 2 : ℝ)
      have hk' : Integrable (fun y => heatKernel x r y * c0) volume := hK.mul_const c0
      have hsplit : (∫ y, heatKernel x r y * ((1 / 2 : ℝ) *
          dot (lemma425Field S (-e) 0 a y) ((a y).mulVec (lemma425Field S (-e) 0 a y)) - c0)) =
          (1 / 2 : ℝ) * (∫ y, heatKernel x r y *
            dot (lemma425Field S (-e) 0 a y) ((a y).mulVec (lemma425Field S (-e) 0 a y))) - c0 := by
        have h1' : (∫ y, heatKernel x r y * ((1 / 2 : ℝ) *
            dot (lemma425Field S (-e) 0 a y) ((a y).mulVec (lemma425Field S (-e) 0 a y)) - c0)) =
            (∫ y, heatKernel x r y * ((1 / 2 : ℝ) *
              dot (lemma425Field S (-e) 0 a y) ((a y).mulVec (lemma425Field S (-e) 0 a y)))) -
              ∫ y, heatKernel x r y * c0 := by
          rw [← integral_sub hi' hk']
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          simp only [mul_sub]
        have h2' : (∫ y, heatKernel x r y * ((1 / 2 : ℝ) *
            dot (lemma425Field S (-e) 0 a y) ((a y).mulVec (lemma425Field S (-e) 0 a y)))) =
            (1 / 2 : ℝ) * ∫ y, heatKernel x r y *
              dot (lemma425Field S (-e) 0 a y) ((a y).mulVec (lemma425Field S (-e) 0 a y)) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          simp only
          ring
        have h3' : (∫ y, heatKernel x r y * c0) = c0 := by
          rw [integral_mul_const, hK1, one_mul]
        rw [h1', h2', h3']
      simp only [hF] at hsplit ⊢
      rw [hsplit]
      congr 1
      ring
    have hm : AEMeasurable (fun a => |∫ y, heatKernel x r y *
        ((1 / 2 : ℝ) * dot (e + (S.corrector e).grad a y)
            ((a y).mulVec (e + (S.corrector e).grad a y)) - c0)|) P := by
      have hJ := (aestronglyMeasurable_J1Heat hΛ0 P x r hr0 (-e) 0).aemeasurable
      have hI := (measurable_integral_lemma425Field_l425 S x r (-e) 0 (fun g h => dot g h)
        (by unfold dot; fun_prop)).const_mul (1 / 2 : ℝ)
      exact (((hJ.sub_const c0).sub (hJ.sub hI.aemeasurable)).abs).congr
        (key.mono fun a ha => ha.symm)
    refine (hmax.of_le_ae hm ?_).mono_scale ?_
    · filter_upwards [key] with a ha
      rw [ha]
      refine (abs_sub _ _).trans ?_
      have e1 := le_max_left |J1Heat a x r (-e) 0 - c0|
        |J1Heat a x r (-e) 0 - (1 / 2 : ℝ) * ∫ y, heatKernel x r y *
          dot (lemma425Field S (-e) 0 a y) ((a y).mulVec (lemma425Field S (-e) 0 a y))|
      have e2 := le_max_right |J1Heat a x r (-e) 0 - c0|
        |J1Heat a x r (-e) 0 - (1 / 2 : ℝ) * ∫ y, heatKernel x r y *
          dot (lemma425Field S (-e) 0 a y) ((a y).mulVec (lemma425Field S (-e) 0 a y))|
      linarith
    · have hρ : 0 ≤ r ^ (-((d : ℝ) / 2)) := Real.rpow_nonneg hr0.le _
      have hmx : max (C₁ * r ^ (-((d : ℝ) / 2))) (C₂ * r ^ (-((d : ℝ) / 2))) ≤
          (C₁ + C₂) * r ^ (-((d : ℝ) / 2)) :=
        max_le (by nlinarith [mul_nonneg hC₂.le hρ]) (by nlinarith [mul_nonneg hC₁.le hρ])
      have := mul_le_mul_of_nonneg_left hmx hc.le
      nlinarith

end QSH

end
