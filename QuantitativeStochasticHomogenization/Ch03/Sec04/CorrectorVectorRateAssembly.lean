import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorVectorRates
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorHatComparison
import QuantitativeStochasticHomogenization.Ch03.Sec04.AffineDirichletHatRate

/-!
# Corrector vector rate assembly

The affine and comparison estimates give common hatted rates.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- Combine half-ball affine rates with an RMS comparison rate. -/
theorem corrector_vector_hat_rate {d : ℕ} {Λ r A B δ ε : ℝ}
    (hd : 0 < d) (hΛ : 0 ≤ Λ) (hr : 1 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (a : CoefficientField d Λ) (e : Vec d) (H : Mat d) (g G : Vec d → Vec d)
    (hg : MemLp g 2 (volume.restrict (ball 0 (r / 2))))
    (hG : AEStronglyMeasurable G (volume.restrict (ball 0 (r / 2))))
    (hi : Integrable (fun x => euclideanSq (g x - (e + G x)))
      (volume.restrict (ball 0 (r / 2))))
    (hy : vectorRms volume (ball 0 (r / 2)) (fun x => g x - (e + G x)) ≤
      B * r ^ (-ε))
    (hgrad : vectorHatNegativeSobolevNorm (ball 0 (r / 2)) (fun x => g x - e) ≤
      ENNReal.ofReal (A * r ^ (1 - δ)))
    (hflux : vectorHatNegativeSobolevNorm (ball 0 (r / 2))
      (fun x => (a x).mulVec (g x) - H.mulVec e) ≤
      ENNReal.ofReal (A * r ^ (1 - δ))) :
    let C := (d : ℝ) * (volume.real (ball (0 : Vec d) 1)) ^ ((1 : ℝ) / d)
    let T := A + C * (1 + Λ) * B
    vectorHatNegativeSobolevNorm (ball 0 (r / 2)) G ≤
      ENNReal.ofReal (T * r ^ (1 - min δ ε)) ∧
    vectorHatNegativeSobolevNorm (ball 0 (r / 2))
      (fun x => (a x).mulVec (e + G x) - H.mulVec e) ≤
      ENNReal.ofReal (T * r ^ (1 - min δ ε)) := by
  dsimp only
  let C := (d : ℝ) * (volume.real (ball (0 : Vec d) 1)) ^ ((1 : ℝ) / d)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hp₁ : r ^ (1 - δ) ≤ r ^ (1 - min δ ε) :=
    Real.rpow_le_rpow_of_exponent_le hr (by linarith [min_le_left δ ε])
  have hp₂ : r ^ (1 - ε) ≤ r ^ (1 - min δ ε) :=
    Real.rpow_le_rpow_of_exponent_le hr (by linarith [min_le_right δ ε])
  have heq : r * r ^ (-ε) = r ^ (1 - ε) := by
    rw [show 1 - ε = 1 + -ε by ring, Real.rpow_add hr0, Real.rpow_one]
  have hcommon (L : ℝ) (hL : 0 ≤ L) (hL' : L ≤ 1 + Λ) :
      A * r ^ (1 - δ) + C * (r / 2) * (L * (B * r ^ (-ε))) ≤
        (A + C * (1 + Λ) * B) * r ^ (1 - min δ ε) := by
    have hterm : C * (r / 2) * (L * (B * r ^ (-ε))) ≤
        C * (1 + Λ) * B * r ^ (1 - min δ ε) := by
      have hcoeff : C * L * B / 2 ≤ C * (1 + Λ) * B := by
        have : C * L * B ≤ C * (1 + Λ) * B := by gcongr
        nlinarith [mul_nonneg (mul_nonneg hC hL) hB]
      calc
        _ = (C * L * B / 2) * r ^ (1 - ε) := by rw [← heq]; ring
        _ ≤ (C * (1 + Λ) * B) * r ^ (1 - ε) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left hp₂ (by positivity)
    have := mul_le_mul_of_nonneg_left hp₁ hA
    nlinarith
  obtain ⟨h₁, h₂⟩ := corrector_hat_comparison hd hΛ hr0 a e H g G hg hG hi hy
  constructor
  · refine h₁.trans ?_
    refine (add_le_add hgrad le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ A * r ^ (1 - δ)) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    convert hcommon 1 zero_le_one (by linarith) using 1; ring
  · refine h₂.trans ?_
    refine (add_le_add hflux le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ A * r ^ (1 - δ)) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hcommon Λ hΛ (by linarith))

/-- The selected corrector and its flux obey hatted vector rates on one common scale. -/
theorem lemma_3_17_corrector_vector_rates (d : ℕ) (hd : 2 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ s : ℝ, 0 < s → s < d →
      ∃ C Cs : ℝ, 0 < C ∧ 0 < Cs ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ S : HomogenizationData P,
      ∃ R : CoefficientField d K → ℝ, Measurable R ∧ OsBound P R s Cs ∧
        ∀ᵐ a ∂P, 1 ≤ R a ∧ ∀ r : ℝ, R a ≤ r →
          ∀ e : Vec d, euclideanNorm e = 1 →
          vectorHatNegativeSobolevNorm (ball 0 (r / 2))
            ((S.linearize.corrector e).grad a) ≤
              ENNReal.ofReal (C * r ^ (1 - γ * ((d : ℝ) - s))) ∧
          vectorHatNegativeSobolevNorm (ball 0 (r / 2))
            (fun x => (a x).mulVec (e + (S.linearize.corrector e).grad a x) -
              (homogenizedMatrix P).mulVec e) ≤
              ENNReal.ofReal (C * r ^ (1 - γ * ((d : ℝ) - s))) := by
  obtain ⟨α₁, hα₁, hphysical⟩ := affine_dirichlet_physical_scale (d := d) hd hK
  obtain ⟨α₂, β, hα₂, hβ, hcomparison⟩ := lemma_3_17_dirichlet_comparison d hd K hK
  obtain ⟨p, B, -, hθ, hB, hhalf⟩ := affine_dirichlet_deviations_hat_rate hd hK
  let θ := 1 / 2 - 1 / p
  let γ := min (θ * α₁ / 4) (min (α₂ / 2) β)
  have hγ : 0 < γ := by dsimp [γ, θ]; positivity
  refine ⟨γ, hγ, fun s hs hsd => ?_⟩
  obtain ⟨C₁, Cs₁, hC₁, hCs₁, hphysical⟩ := hphysical s hs hsd
  obtain ⟨C₂, Cs₂, hC₂, hCs₂, hcomparison⟩ := hcomparison s hs hsd
  let D := (d : ℝ) * (volume.real (ball (0 : Vec d) 1)) ^ ((1 : ℝ) / d)
  let C := B * (1 + 2 * Real.sqrt C₁) + D * (1 + K) * C₂ + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, (2 : ℝ) ^ s⁻¹ * max Cs₁ Cs₂, hC, by positivity, fun P hP S => ?_⟩
  obtain ⟨R₁, hR₁, hR₁one, hphysical⟩ := hphysical P hP
  obtain ⟨R₂, -, hR₂, hcomparison⟩ := hcomparison P hP S
  let R := fun a => max (R₁ a) (R₂ a)
  have hR : OsBound P R s ((2 : ℝ) ^ s⁻¹ * max Cs₁ Cs₂) := osBound_max hR₁ hR₂
  refine ⟨R, hR.1, hR, ?_⟩
  filter_upwards [hphysical, hcomparison, S.linearize_weak_data] with a ha hb hc
  have hRone : 1 ≤ R a := (hR₁one a).trans (le_max_left _ _)
  refine ⟨hRone, fun r hr e he => ?_⟩
  have hr1 : 1 ≤ r := hRone.trans hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  obtain ⟨⟨u, g, hu, hdiv⟩, hcomp⟩ := hb.2 r ((le_max_right _ _).trans hr) e he
  obtain ⟨hi, hy⟩ := hcomp u g hu hdiv
  have hfull := ha r ((le_max_left _ _).trans hr) e he u g hu hdiv
  have hgfull : vectorHatNegativeSobolevNorm (ball 0 r) (fun x => g x - e) ^ 2 ≤
      ENNReal.ofReal ((2 * r) ^ 2) * ENNReal.ofReal (C₁ * (2 * r) ^ (-(α₁ * ((d : ℝ) - s)))) :=
    (le_add_self.trans le_self_add |>.trans le_self_add).trans hfull
  have hffull : vectorHatNegativeSobolevNorm (ball 0 r)
      (fun x => (a x).mulVec (g x) - (homogenizedMatrix P).mulVec e) ^ 2 ≤
      ENNReal.ofReal ((2 * r) ^ 2) * ENNReal.ofReal (C₁ * (2 * r) ^ (-(α₁ * ((d : ℝ) - s)))) :=
    (le_add_self.trans le_self_add).trans hfull
  have hds : 0 < (d : ℝ) - s := by linarith
  have hfgrad := hat_rate_of_sq_le hr1 hC₁.le (mul_nonneg hα₁.le hds.le) _ hgfull
  have hfflux := hat_rate_of_sq_le hr1 hC₁.le (mul_nonneg hα₁.le hds.le) _ hffull
  have hsym := homogenizedMatrix_transpose hP (by linarith : 0 ≤ K)
  have hbd : HomogenizedMatrixBounds (homogenizedMatrix P) K := fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hP (by linarith) ξ,
      (homogenizedMatrix_dot_bounds hP (by linarith) ξ).2⟩
  obtain ⟨hgrad, hflux⟩ := hhalf (α₁ * ((d : ℝ) - s) / 2) r (2 * Real.sqrt C₁)
    (by positivity) hr1 (by positivity) a e he (homogenizedMatrix P) hsym hbd u g hu hdiv hfgrad hfflux
  have hγ₁ : γ * ((d : ℝ) - s) ≤ θ * (α₁ * ((d : ℝ) - s) / 2) / 2 := by
    have h := mul_le_mul_of_nonneg_right (min_le_left (θ * α₁ / 4) (min (α₂ / 2) β)) hds.le
    dsimp [γ]
    nlinarith
  have hγ₂ : γ * ((d : ℝ) - s) ≤
      min (α₂ * ((d : ℝ) - s) / 2) (β * ((d : ℝ) - s)) := by
    apply le_min
    · have h := mul_le_mul_of_nonneg_right
        ((min_le_right (θ * α₁ / 4) (min (α₂ / 2) β)).trans (min_le_left _ _)) hds.le
      dsimp [γ]
      nlinarith
    · exact mul_le_mul_of_nonneg_right
        ((min_le_right (θ * α₁ / 4) (min (α₂ / 2) β)).trans (min_le_right _ _)) hds.le
  have hp₁ : r ^ (1 - θ * (α₁ * ((d : ℝ) - s) / 2) / 2) ≤
      r ^ (1 - γ * ((d : ℝ) - s)) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have hp₂ : r ^ (-min (α₂ * ((d : ℝ) - s) / 2) (β * ((d : ℝ) - s))) ≤
      r ^ (-γ * ((d : ℝ) - s)) :=
    Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
  have hy' := hy.trans (mul_le_mul_of_nonneg_left hp₂ hC₂.le)
  have hgrad' := hgrad.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp₁ (by positivity)))
  have hflux' := hflux.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp₁ (by positivity)))
  have hsub : ball (0 : Vec d) (r / 2) ⊆ ball 0 r := by
    intro x hx
    change euclideanNorm (x - 0) < r / 2 at hx
    change euclideanNorm (x - 0) < r
    linarith
  have hg := ((affine_dirichlet_memLp_gradient hr0 e u g hu).2.1).mono_measure
    (Measure.restrict_mono hsub le_rfl)
  have hG := ((hc e).2.1 (r / 2) (by positivity)).2.aestronglyMeasurable
  obtain ⟨hresult₁, hresult₂⟩ := corrector_vector_hat_rate (δ := γ * ((d : ℝ) - s))
    (ε := γ * ((d : ℝ) - s)) (by omega) (by linarith : 0 ≤ K)
    hr1 (by positivity : 0 ≤ B * (1 + 2 * Real.sqrt C₁)) hC₂.le
    a e (homogenizedMatrix P) g ((S.linearize.corrector e).grad a) hg hG hi (by simpa only [neg_mul] using hy') hgrad' hflux'
  have hcoeff : B * (1 + 2 * Real.sqrt C₁) + D * (1 + K) * C₂ ≤ C := by dsimp [C]; linarith
  have hfinal : ENNReal.ofReal ((B * (1 + 2 * Real.sqrt C₁) + D * (1 + K) * C₂) *
      r ^ (1 - min (γ * ((d : ℝ) - s)) (γ * ((d : ℝ) - s)))) ≤
      ENNReal.ofReal (C * r ^ (1 - γ * ((d : ℝ) - s))) := by
    simp only [min_self]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcoeff (by positivity))
  exact ⟨hresult₁.trans hfinal, hresult₂.trans hfinal⟩

end QSH
