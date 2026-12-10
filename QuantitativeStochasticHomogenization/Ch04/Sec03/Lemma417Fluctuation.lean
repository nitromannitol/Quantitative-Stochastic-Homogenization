import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma417Measurable
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma416
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413
import QuantitativeStochasticHomogenization.Ch04.Sec03.TrialGapCore
import QuantitativeStochasticHomogenization.Ch04.Sec03.HeatIdentityDeterministic
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorMeasurability
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Corrector

/-!
# Lemma 4.17, Step 2: the fluctuation (4.63) of the averaged gradient of the maximizer

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 4.3, proof of Lemma 4.17, Step 2. With
`L_{x,r}(p, q) := E[∫ Φ_{x,r} ∇v(·, Φ_{x,r}, p, q)]`, (4.63) states
`|∫ Φ_{x,r} ∇v(·, Φ_{x,r}, p, q) − L_{x,r}(p, q)| ≤ O_s(C r^{-α})` for `p, q ∈ B₁`, under `Fluc(s, α)`;
moreover `|L_{x,r}(p, q)| ≤ C`.

* `IsJ1Maximizer.integral_heatKernel_smul_grad_eq`: by the polarization (4.16) with `p' = 0` and
  `q' = eᵢ`, `eᵢ·∫ Φ_{x,r} ∇v(p, q) = J₁(p, q + eᵢ) − J₁(p, q) − J₁(0, eᵢ)`, and by the homogeneity
  `J₁(t p, t q) = t² J₁(p, q)` with `t = ½` this is
  `4 (J₁(p/2, (q + eᵢ)/2) − J₁(p/2, q/2) − J₁(0, eᵢ/2))`, the `i`-th entry of `polarizationVector`;
  all three pairs of slopes lie in `B₁`.
* `lemma_4_17_fluctuation`: (4.63) and `|L_{x,r}(p, q)| ≤ K`. Almost surely the averaged gradient
  is the polarization vector of a bounded jointly measurable version `J` of `J₁`, whose fluctuation
  is controlled by `Fluc(s, α)` as in the proof of (4.38) (`polarizationVector_fluctuation`); the
  version is bounded by `|Λ| + 1` on `B₁ × B₁`, which bounds the expectation. The constants depend
  only on `s`, `d`, `Λ` and the constant of `Fluc(s, α)`, and are chosen before the law; the
  argument uses no sign condition on `α`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

section Polarization

variable {P : Measure (CoefficientField d Λ)} {S : HomogenizationData P}
  {a : CoefficientField d Λ}

/-- **(4.16) with `p' = 0`, `q' = eᵢ`, at the slopes `(p/2, q/2)`**: the averaged gradient of a
maximizer of `J₁(Φ_{x,r}, p, q)` is integrable and equals the polarization vector
`4 (J₁(p/2, (q + eᵢ)/2) − J₁(p/2, q/2) − J₁(0, eᵢ/2))`. -/
theorem IsJ1Maximizer.integral_heatKernel_smul_grad_eq {x : Vec d} {r : ℝ} {p q : Vec d}
    {v : HarmonicA1 a} (hv : IsJ1Maximizer a (heatKernel x r) p q v) (hS : J1Structure S a)
    (hΨ : J1Mask S a (heatKernel x r)) :
    Integrable (fun y => heatKernel x r y • v.grad y) ∧
      (∫ y, heatKernel x r y • v.grad y) = polarizationVector a x r p q := by
  have key : ∀ i : Fin d, Integrable (fun y => heatKernel x r y * v.grad y i) ∧
      ∫ y, heatKernel x r y * v.grad y i =
        J1 a (heatKernel x r) p (q + unitVector i) - J1 a (heatKernel x r) p q -
          J1 a (heatKernel x r) 0 (unitVector i) := by
    intro i
    obtain ⟨hi, he⟩ := hv.J1_add_add hS hΨ 0 (unitVector i)
    have hpt : (fun y => heatKernel x r y * dot (-(a y).mulVec 0 + unitVector i) (v.grad y)) =
        fun y => heatKernel x r y * v.grad y i := by
      funext y
      simp [dot, unitVector, Pi.single_apply]
    rw [hpt] at hi he
    rw [add_zero] at he
    exact ⟨hi, by linarith⟩
  have hint : Integrable (fun y => heatKernel x r y • v.grad y) :=
    Integrable.of_eval fun i => by simpa only [Pi.smul_apply, smul_eq_mul] using (key i).1
  refine ⟨hint, funext fun i => ?_⟩
  rw [eval_integral (fun j => hint.eval j) i]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [(key i).2]
  have h1 := hS.J1_smul_smul hΨ (1 / 2) p (q + unitVector i)
  have h2 := hS.J1_smul_smul hΨ (1 / 2) p q
  have h3 := hS.J1_smul_smul hΨ (1 / 2) 0 (unitVector i)
  rw [smul_zero] at h3
  simp only [polarizationVector, J1Heat]
  rw [h1, h2, h3]
  ring

end Polarization

/-- **Lemma 4.17, (4.63)**: under `Fluc(s, α)` with constant `C_F`, for every `x`, `r ≥ 1`,
`p, q ∈ B₁` and every family `v` of maximizers `v(·, Φ_{x,r}, p, q)`, the average
`∫ Φ_{x,r} ∇v` is integrable, its expectation `L_{x,r}(p, q)` satisfies `|L_{x,r}(p, q)| ≤ K`, and
`|∫ Φ_{x,r} ∇v − L_{x,r}(p, q)| = O_s(C r^{-α})`; `C` and `K` are chosen before the law. -/
theorem lemma_4_17_fluctuation (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) {s α CF : ℝ} (hs0 : 0 < s)
    (hCF : 0 < CF) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧ ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
        ∀ (x : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d, euclideanNorm p < 1 → euclideanNorm q < 1 →
          ∀ v : (a : CoefficientField d Λ) → HarmonicA1 a,
            (∀ᵐ a ∂P, IsJ1Maximizer a (heatKernel x r) p q (v a)) →
            Integrable (fun a => ∫ y, heatKernel x r y • (v a).grad y) P ∧
            euclideanNorm (∫ a, (∫ y, heatKernel x r y • (v a).grad y) ∂P) ≤ K ∧
            AEOsBound P (fun a => euclideanNorm ((∫ y, heatKernel x r y • (v a).grad y) -
              ∫ a', (∫ y, heatKernel x r y • (v a').grad y) ∂P)) s (C * r ^ (-α)) := by
  refine ⟨Real.sqrt ((2 * (2 : ℝ) ^ (s / 2)⁻¹) ^ d * 16) * ((2 * (2 : ℝ) ^ s⁻¹) ^ 2 * CF),
    d * (12 * (|Λ| + 1)) + 1, ?_, by positivity, ?_⟩
  · have hA : 0 < (2 * (2 : ℝ) ^ (s / 2)⁻¹) ^ d * 16 := by positivity
    exact mul_pos (Real.sqrt_pos.mpr hA) (by positivity)
  intro P hP J hJ hF x r hr p q hp hq v hv
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨S⟩ := homogenizationDataExists d hd Λ hΛ P hP
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  -- almost surely, the averaged gradient is the polarization vector of the version
  have hae : ∀ᵐ a ∂P, Integrable (fun y => heatKernel x r y • (v a).grad y) ∧
      (∫ y, heatKernel x r y • (v a).grad y) = polarizationVectorOf J a x r p q := by
    filter_upwards [ae_j1Structure hd hΛ hP S, ae_j1Mask_heatKernel hd hΛ hP S, hv, hJ.2.2]
      with a hS hM hva hJa
    obtain ⟨h1, h2⟩ := hva.integral_heatKernel_smul_grad_eq hS (hM x r hr0)
    exact ⟨h1, by rw [h2, polarizationVectorOf_eq hJa]⟩
  -- the three pairs of slopes lie in `B₁`
  have hhalf : ∀ w : Vec d, euclideanNorm w < 2 → euclideanNorm ((1 / 2 : ℝ) • w) < 1 := by
    intro w hw
    rw [euclideanNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hp' : euclideanNorm ((1 / 2 : ℝ) • p) < 1 := hhalf p (by linarith)
  have hq' : euclideanNorm ((1 / 2 : ℝ) • q) < 1 := hhalf q (by linarith)
  have hqe : ∀ i, euclideanNorm ((1 / 2 : ℝ) • (q + unitVector i)) < 1 := fun i =>
    hhalf _ (lt_of_le_of_lt (euclideanNorm_add_le _ _) (by rw [euclideanNorm_unitVector]; linarith))
  have he : ∀ i, euclideanNorm ((1 / 2 : ℝ) • (unitVector i : Vec d)) < 1 := fun i =>
    hhalf _ (by rw [euclideanNorm_unitVector]; norm_num)
  have h0 : euclideanNorm (0 : Vec d) < 1 := by simp [euclideanNorm, euclideanSq, dot]
  -- the entries of the polarization vector are integrable and bounded
  have hVi : ∀ i, Integrable (fun a => polarizationVectorOf J a x r p q i) P := fun i => by
    simp only [polarizationVectorOf]
    exact (((hF x r hr _ _ hp' (hqe i)).1.sub (hF x r hr _ _ hp' hq').1).sub
      (hF x r hr _ _ h0 (he i)).1).const_mul 4
  have hVb : ∀ a i, |polarizationVectorOf J a x r p q i| ≤ 12 * (|Λ| + 1) := by
    intro a i
    have b1 := hJ.2.1 a x r _ _ hp' (hqe i)
    have b2 := hJ.2.1 a x r _ _ hp' hq'
    have b3 := hJ.2.1 a x r _ _ h0 (he i)
    simp only [polarizationVectorOf]
    rw [abs_le] at b1 b2 b3 ⊢
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
  have hVint : Integrable (fun a => polarizationVectorOf J a x r p q) P := Integrable.of_eval hVi
  have hFint : Integrable (fun a => ∫ y, heatKernel x r y • (v a).grad y) P :=
    hVint.congr (hae.mono fun a ha => ha.2.symm)
  have hmean : (∫ a, (∫ y, heatKernel x r y • (v a).grad y) ∂P) =
      fun i => ∫ a, polarizationVectorOf J a x r p q i ∂P := by
    rw [integral_congr_ae (hae.mono fun a ha => ha.2)]
    funext i
    exact eval_integral hVi i
  refine ⟨hFint, ?_, ?_⟩
  · -- the bound on `L_{x,r}(p, q)`
    rw [hmean]
    have hK : ∀ i, |∫ a, polarizationVectorOf J a x r p q i ∂P| ≤ 12 * (|Λ| + 1) := by
      intro i
      have h := norm_integral_le_of_norm_le_const (μ := P)
        (f := fun a => polarizationVectorOf J a x r p q i) (C := 12 * (|Λ| + 1))
        (Filter.Eventually.of_forall fun a => by rw [Real.norm_eq_abs]; exact hVb a i)
      simpa [Real.norm_eq_abs] using h
    calc euclideanNorm (fun i => ∫ a, polarizationVectorOf J a x r p q i ∂P)
        ≤ ∑ i, |∫ a, polarizationVectorOf J a x r p q i ∂P| := euclideanNorm_le_sum_abs _
      _ ≤ ∑ _i : Fin d, 12 * (|Λ| + 1) := Finset.sum_le_sum fun i _ => hK i
      _ = d * (12 * (|Λ| + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ d * (12 * (|Λ| + 1)) + 1 := by linarith
  · -- (4.63), from `Fluc(s, α)` as in the proof of (4.38)
    have hpol := (polarizationVector_fluctuation J hs0 hCF hJ.measurable_slice hF x hr hp hq).1
    have hnorm := (osBound_euclideanNorm_of_sq hpol).1
    refine (hnorm.mono_scale (le_of_eq ?_)).aeOsBound_congr ?_
    · have hA : 0 ≤ (2 * (2 : ℝ) ^ (s / 2)⁻¹) ^ d * 16 := by positivity
      have hB : 0 ≤ (2 * (2 : ℝ) ^ s⁻¹) ^ 2 * CF * r ^ (-α) := by positivity
      rw [← Real.sqrt_eq_rpow,
        show (2 * (2 : ℝ) ^ (s / 2)⁻¹) ^ d * (16 * ((2 * (2 : ℝ) ^ s⁻¹) ^ 2 * (CF * r ^ (-α))) ^ 2)
          = ((2 * (2 : ℝ) ^ (s / 2)⁻¹) ^ d * 16) * ((2 * (2 : ℝ) ^ s⁻¹) ^ 2 * CF * r ^ (-α)) ^ 2
          by ring,
        Real.sqrt_mul hA, Real.sqrt_sq hB]
      ring
    · filter_upwards [hae] with a ha
      rw [hmean, ha.2]

end QSH

end
