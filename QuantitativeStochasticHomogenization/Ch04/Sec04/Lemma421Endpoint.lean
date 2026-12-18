import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizedBasisWiden
import QuantitativeStochasticHomogenization.Ch04.Sec04.Lemma421PrintedStatement
import QuantitativeStochasticHomogenization.Ch05.Sec04.Lemma422
import QuantitativeStochasticHomogenization.Ch04.Sec01.UnitEllipticityEnergy

/-!
# Lemmas 4.21 and 4.22 at unit ellipticity

The image law at upper bound two is a point mass. It has a bounded joint
heat-energy version with zero fluctuation. The identical harmonic classes
and optimization problems permit the selected unit-coefficient basis to
be used at the image point. The strict-range estimates then pull back to
the original coefficient space.
-/

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace QSH
open Theorem815RandomScale
variable {d : ℕ} {Λ : ℝ}

/-- The unit coefficient field. -/
private def unitField (d : ℕ) : CoefficientField d 1 :=
  constantCoefficientField 1 Matrix.transpose_one
    (fun e => by simp [euclideanSq]) (fun e => by simp [euclideanSq])

private theorem unitField_widen_eq (a : CoefficientField d 1) :
    coefficientFieldWiden (by norm_num : (1 : ℝ) ≤ 2) a =
      coefficientFieldWiden (by norm_num : (1 : ℝ) ≤ 2) (unitField d) := by
  rw [a.eq_of_unit_ellipticity (unitField d)]

/-- The image law at upper bound two satisfies every fluctuation rate. -/
private theorem flucLaw_map_unit (hd : 2 ≤ d)
    {P : Measure (CoefficientField d 1)} (hP : LawHypotheses P) {s α C : ℝ}
    (hs : 0 < s) (hC : 0 < C) :
    FlucLaw s α C (P.map (coefficientFieldWiden (by norm_num : (1 : ℝ) ≤ 2))) := by
  have := hP.1
  let T := coefficientFieldWiden (d := d) (by norm_num : (1 : ℝ) ≤ 2)
  let P' := P.map T
  have hP' : LawHypotheses P' := lawHypotheses_map_widen _ hP
  have := hP'.1
  have hjoint := (uniformGaussianInputs_holds hd (by norm_num : (1 : ℝ) < 2)).hasJointHeatVersion
    hd (by norm_num : (1 : ℝ) < 2) P' hP'
  obtain ⟨J, hJ⟩ := hjoint.exists_isBoundedJointVersion (by omega)
  have heT : T = fun _ => T (unitField d) := funext unitField_widen_eq
  have heP : P' = Measure.dirac (T (unitField d)) := by
    dsimp only [P']
    rw [heT, Measure.map_const, measure_univ, one_smul]
  refine ⟨hP', J, hJ, fun z r hr p q hp hq => ?_⟩
  let F : CoefficientField d 2 → ℝ := fun a => J a z r p q
  have hpar : Measurable (fun a : CoefficientField d 2 => (a, (z,r,p,q))) :=
    measurable_id.prodMk measurable_const
  have hFm : Measurable F := hJ.1.comp hpar
  have hF : F =ᵐ[P'] fun _ => F (T (unitField d)) := by
    rw [heP]
    exact (ae_dirac_iff (measurableSet_eq_fun hFm measurable_const)).2 rfl
  have hI : Integrable F P' := (integrable_const _).congr hF.symm
  change Integrable F P' ∧ OsBound P' (fun a => |F a - ∫ b, F b ∂P'|) s (C * r ^ (-α))
  refine ⟨hI, ?_⟩
  have hr0 : 0 < r := by linarith
  have h0 : OsBound P' (fun _ => 0) s (C * r ^ (-α)) := by
    refine ⟨measurable_const, hs, by positivity, ?_⟩
    simp [Real.zero_rpow hs.ne']
  refine h0.of_le_ae (hFm.sub measurable_const).abs ?_
  rw [integral_congr_ae hF, integral_const, probReal_univ, one_smul]
  filter_upwards [hF] with a ha
  rw [ha, sub_self, abs_zero]

/-- At widened unit fields, keep the selected coordinate minimizers from the
original family. Other fields use any existing localized family. -/
private def widenUnitLocalizedFamily {δ γ α σ θ C₀ : ℝ}
    (W : LocalizedFamily d 1 δ γ α σ θ C₀)
    (W' : LocalizedFamily d 2 δ γ α σ θ C₀) : LocalizedFamily d 2 δ γ α σ θ C₀ :=
  fun b z r hr => by
    classical
    let a₀ := unitField d
    let b₀ := coefficientFieldWiden (by norm_num : (1 : ℝ) ≤ 2) a₀
    let Wb := (W a₀ z r hr).transport (a := a₀) (b := b₀) (fun _ => rfl)
    exact if h : b = b₀ then h.symm ▸ Wb else W' b z r hr

private theorem localizationDistance491_widenUnit {δ γ α σ θ C₀ : ℝ}
    (W : LocalizedFamily d 1 δ γ α σ θ C₀)
    (W' : LocalizedFamily d 2 δ γ α σ θ C₀)
    (a : CoefficientField d 1) (r : ℝ) (hr : 2 ≤ r) :
    localizationDistance491
      (widenUnitLocalizedFamily W W' (coefficientFieldWiden (by norm_num : (1 : ℝ) ≤ 2) a) 0 r hr) r =
      localizationDistance491 (W a 0 r hr) r := by
  rw [a.eq_of_unit_ellipticity (unitField d)]
  simpa [widenUnitLocalizedFamily] using
    (localizationDistance491_transport (a := unitField d)
      (b := coefficientFieldWiden (by norm_num : (1 : ℝ) ≤ 2) (unitField d))
      (fun _ => rfl) (W (unitField d) 0 r hr) r)

private theorem localizedJ1_widenUnit {δ γ α σ θ C₀ : ℝ}
    (W : LocalizedFamily d 1 δ γ α σ θ C₀)
    (W' : LocalizedFamily d 2 δ γ α σ θ C₀)
    (a : CoefficientField d 1) (z : Vec d) (r : ℝ) (hr : 2 ≤ r) (p q : Vec d) :
    localizedJ1
      (widenUnitLocalizedFamily W W' (coefficientFieldWiden (by norm_num : (1 : ℝ) ≤ 2) a) z r hr) r p q =
      localizedJ1 (W a z r hr) r p q := by
  rw [a.eq_of_unit_ellipticity (unitField d)]
  simpa [widenUnitLocalizedFamily] using
    (localizedJ1_transport (a := unitField d)
      (b := coefficientFieldWiden (by norm_num : (1 : ℝ) ≤ 2) (unitField d))
      (fun _ => rfl) (W (unitField d) z r hr) r p q)

/-- Lemma 4.21 with the weak ellipticity bound and the full bootstrap range. -/
theorem lemma_4_21_ext_of_one_le (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 ≤ Λ) (δ s α γ : ℝ)
    (hδ : 0 < δ) (hs : 0 < s) (hs2 : s < 2) (hα : 0 < α) (hαs : α < (d : ℝ) / s)
    (hγ : 0 < γ) (hγ1 : γ < α * (1 + δ) + δ) (hγ2 : γ < (d : ℝ) / s) :
    ∃ σ θ C₀ : ℝ, 0 < σ ∧ σ ≤ 1 / 2 ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < C₀ ∧
      ∀ CF : ℝ, 0 < CF → ∃ C : ℝ, 0 < C ∧
        ∀ P : Measure (CoefficientField d Λ), FlucLaw s α CF P →
        ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, ∀ (r : ℝ) (hr : 2 ≤ r),
          ∃ Y : CoefficientField d Λ → ℝ, OsBound P Y s (C * r ^ (-γ)) ∧
            ∀ᵐ a ∂P, localizationDistance491 (W a 0 r hr) r ≤ ENNReal.ofReal (Y a) := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    obtain ⟨σ, θ, C₀, hσ, hσ1, hθ, hθ1, hC₀, hstrict⟩ :=
      lemma_4_21_ext d hd 2 (by norm_num) δ s α γ hδ hs hs2 hα hαs hγ hγ1 hγ2
    refine ⟨σ, θ, C₀, hσ, hσ1, hθ, hθ1, hC₀, fun CF hCF => ?_⟩
    obtain ⟨C, hC, hP⟩ := hstrict CF hCF
    refine ⟨C, hC, fun P hLaw W r hr => ?_⟩
    let T := coefficientFieldWiden (d := d) (by norm_num : (1 : ℝ) ≤ 2)
    let W₀ := Classical.choice (nonempty_localizedFamily d 2 δ γ α hσ hθ hC₀.le)
    let W' := widenUnitLocalizedFamily W W₀
    obtain ⟨Y, hY, hYa⟩ := hP _ (flucLaw_map_unit hd hLaw.1 hs hCF) W' r hr
    have hm := measurable_coefficientFieldWiden (d := d) (by norm_num : (1 : ℝ) ≤ 2)
    refine ⟨fun a => Y (T a), osBound_comp_of_map hm hY, ?_⟩
    filter_upwards [ae_of_ae_map hm.aemeasurable hYa] with a ha
    exact (localizationDistance491_widenUnit W W₀ a r hr).symm.le.trans ha
  · exact lemma_4_21_ext d hd Λ hΛ δ s α γ hδ hs hs2 hα hαs hγ hγ1 hγ2

/-- Lemma 4.22, including the unit coefficient law. -/
theorem lemma_4_22_of_one_le (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) {s α δ γ : ℝ} (hs0 : 0 < s)
    (hs2 : s < 2) (hα : 0 < α) (hαd : α ≤ (d : ℝ) / 2) (hδ : 0 < δ) (hγ : 0 < γ)
    (hαγ : γ < α * (1 + δ) + δ) (hγs : s * γ < d) :
    ∃ σ θ C₀ : ℝ, 0 < σ ∧ σ ≤ 1 / 2 ∧ 0 < θ ∧ θ ≤ 1 / 2 ∧ 0 < C₀ ∧
      ∀ CF : ℝ, 0 < CF → ∃ C : ℝ, 0 < C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
      ∀ J, IsBoundedJointVersion P J → FlucEstimateAt P J s α CF →
      ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, ∀ (z : Vec d) (r : ℝ) (hr : 2 ≤ r) (p q : Vec d),
        euclideanNorm p < 1 → euclideanNorm q < 1 →
        AEOsBound P (fun a => |J1Heat a z r p q - localizedJ1 (W a z r hr) r p q|) s
          (C * r ^ (-γ)) := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    obtain ⟨σ, θ, C₀, hσ, hσ1, hθ, hθ1, hC₀, hstrict⟩ :=
      lemma_4_22 hd (by norm_num : (1 : ℝ) < 2) hs0 hs2 hα hαd hδ hγ hαγ hγs
    refine ⟨σ, θ, C₀, hσ, hσ1, hθ, hθ1, hC₀, fun CF hCF => ?_⟩
    obtain ⟨C, hC, hP⟩ := hstrict CF hCF
    refine ⟨C, hC, fun P hLaw J hJ hF W z r hr p q hp hq => ?_⟩
    let T := coefficientFieldWiden (d := d) (by norm_num : (1 : ℝ) ≤ 2)
    let W₀ := Classical.choice (nonempty_localizedFamily d 2 δ γ α hσ hθ hC₀.le)
    let W' := widenUnitLocalizedFamily W W₀
    obtain ⟨hLaw', J', hJ', hF'⟩ := flucLaw_map_unit hd hLaw hs0 hCF
    obtain ⟨Y, hYeq, hY⟩ := (hP _ hLaw' J' hJ' hF' W' z r hr p q hp hq).exists_osBound
    have hm := measurable_coefficientFieldWiden (d := d) (by norm_num : (1 : ℝ) ≤ 2)
    refine (osBound_comp_of_map hm hY).aeOsBound_of_ae_eq ?_
    filter_upwards [ae_of_ae_map hm.aemeasurable hYeq] with a ha
    change |J1Heat (T a) z r p q - localizedJ1 (W' (T a) z r hr) r p q| = Y (T a) at ha
    rwa [J1Heat_transport (a := a) (b := T a) (fun _ => rfl),
      localizedJ1_widenUnit W W₀ a z r hr p q] at ha
  · exact lemma_4_22 hd hΛ hs0 hs2 hα hαd hδ hγ hαγ hγs

end QSH
