import QuantitativeStochasticHomogenization.Ch04.Sec04.LocalizedBasisWiden
import QuantitativeStochasticHomogenization.Ch04.Sec01.UnitEllipticityEnergy
import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenProved

/-!
# The selected localized family at unit ellipticity

The localized-family statement (5.85) specifies the actual selected
coordinate minimizers. Transporting a strict-ellipticity family's
minimizers under a field-preserving widening gives the same energies
under the original law, including at the unit endpoint.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace QSH
open Theorem815RandomScale
variable {d : ℕ}

/-- E6, (5.85), with the weak ellipticity bound and the original selected
family, structural constants, and local measurability requirement. -/
theorem localizedEnergy_of_one_le :
    ∀ (d : ℕ), 2 ≤ d → ∀ Λ s δ γ : ℝ,
      1 ≤ Λ → 1 < s → s < 2 → 0 < δ →
      (d : ℝ) / 2 * (1 + δ) < γ →
      γ < min ((d : ℝ) / s) ((d : ℝ) / 2 * (1 + δ) + δ) →
      ∃ α σ θ C₀ C : ℝ, LocalizationConstants d δ γ α σ θ C₀ C ∧
        ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∃ W : LocalizedFamily d Λ δ γ α σ θ C₀, IsLocalization P s δ γ α σ θ C₀ C W := by
  intro d hd Λ s δ γ hΛ hs hs2 hδ hγ hγ'
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    obtain ⟨α,σ,θ,C₀,C,hC,H⟩ := localizedEnergy_holds d hd 2 s δ γ
      (by norm_num) hs hs2 hδ hγ hγ'
    refine ⟨α,σ,θ,C₀,C,hC,fun P hP => ?_⟩
    let T := coefficientFieldWiden (d := d) (by norm_num : (1 : ℝ) ≤ 2)
    have hm : Measurable T := measurable_coefficientFieldWiden _
    obtain ⟨W,hW⟩ := H (P.map T) (lawHypotheses_map_widen _ hP)
    let W₀ : LocalizedFamily d 1 δ γ α σ θ C₀ := fun a z r hr =>
      (W (T a) z r hr).transport (a := T a) (b := a) (fun _ => rfl)
    refine ⟨W₀,fun z r hr p q hp hq => ?_⟩
    have h := hW z r hr p q hp hq
    have hT : @Measurable (CoefficientField d 1) (CoefficientField d 2)
        (localSigma (ball z (localizationOuterRadius δ r)))
        (localSigma (ball z (localizationOuterRadius δ r))) T :=
      fun _ hA => measurableSet_localSigma_preimage_widen _ _ hA
    have hJ (a : CoefficientField d 1) :
        localizedJ1 (W₀ a z r hr) r p q = localizedJ1 (W (T a) z r hr) r p q :=
      localizedJ1_transport (a := T a) (b := a) (fun _ => rfl) (W (T a) z r hr) r p q
    refine ⟨?_,?_⟩
    · convert h.1.comp hT using 1
      funext a
      exact hJ a
    · obtain ⟨Y,hYeq,hY⟩ := h.2.exists_osBound
      refine (osBound_comp_of_map hm hY).aeOsBound_of_ae_eq ?_
      filter_upwards [ae_of_ae_map hm.aemeasurable hYeq] with a ha
      change |J1Heat (T a) z r p q-localizedJ1 (W (T a) z r hr) r p q| = Y (T a) at ha
      rwa [J1Heat_transport (a := a) (b := T a) (fun _ => rfl), ← hJ a] at ha
  · exact localizedEnergy_holds d hd Λ s δ γ hΛ hs hs2 hδ hγ hγ'

/-- The measurable localization in Theorem 4.6 (iv), including unit
ellipticity, with the joint locality condition used in Proposition 4.27. -/
theorem uniformLocalizationJ1Full_measurable_of_one_le (d : ℕ) (hd : 2 ≤ d) (Λ s δ ε : ℝ)
    (hΛ : 1 ≤ Λ) (hs0 : 0 < s) (hs2 : s < 2) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ Jδ : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ,
      (∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∀ (z : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
          euclideanNorm p < 1 → euclideanNorm q < 1 →
          @Measurable (CoefficientField d Λ) ℝ (localSigma (ball z (r ^ (1 + δ))))
            inferInstance (fun a => Jδ a z r p q) ∧
          AEOsBound P (fun a => |J1Heat a z r p q - Jδ a z r p q|) s
            (C * r ^ (-(min ((d : ℝ) / s) ((d : ℝ) / 2 * (1 + δ) + δ) - ε)))) ∧
      ∀ (r : ℝ) (p q : Vec d) (U V : Set (Vec d)), MeasurableSet U →
        (∀ x ∈ U, ball x (r ^ (1 + δ)) ⊆ V) →
        @Measurable (CoefficientField d Λ × Vec d) ℝ
          (@Prod.instMeasurableSpace _ _ (localSigma V) _) _
          (fun w => U.indicator (fun x => Jδ w.1 x r p q) w.2) := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1,one_pos,fun _ _ _ p q => homogenizedJ1 1 p q,?_,?_⟩
    · intro P hP z r hr p q hp hq
      have := hP.1
      refine ⟨measurable_const,aeOsBound_zero_of_forall (fun a => ?_) hs0 (by positivity)⟩
      rw [J1Heat_eq_homogenized_of_unit_ellipticity hd hP a z (by linarith),sub_self,abs_zero]
    · intro r p q U V hU _
      exact (measurable_const.indicator hU).comp measurable_snd
  · exact uniformLocalizationJ1Full_holds_measurable d hd Λ s δ ε hΛ hs0 hs2 hδ hε

/-- The corner-restricted statement used by older consumers follows by
restriction from the full weak-ellipticity theorem. -/
theorem uniformLocalizationJ1_of_one_le (d : ℕ) (hd : 2 ≤ d) (Λ s δ ε : ℝ)
    (hΛ : 1 ≤ Λ) (hs0 : 0 < s) (hs2 : s < 2) (hδ : 0 < δ) (hε : 0 < ε)
    (_ : ¬ (s ≤ 1 ∧ (d : ℝ) ≤ min ((d : ℝ) / s) ((d : ℝ) / 2 * (1 + δ) + δ) - ε)) :
    ∃ C : ℝ, 0 < C ∧ ∃ Jδ : CoefficientField d Λ → Vec d → ℝ → Vec d → Vec d → ℝ,
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
        ∀ (z : Vec d) (r : ℝ), 1 ≤ r → ∀ p q : Vec d,
          euclideanNorm p < 1 → euclideanNorm q < 1 →
          @Measurable (CoefficientField d Λ) ℝ (localSigma (ball z (r ^ (1 + δ))))
            inferInstance (fun a => Jδ a z r p q) ∧
          AEOsBound P (fun a => |J1Heat a z r p q - Jδ a z r p q|) s
            (C * r ^ (-(min ((d : ℝ) / s) ((d : ℝ) / 2 * (1 + δ) + δ) - ε))) :=
  uniformLocalizationJ1Full_of_one_le d hd Λ s δ ε hΛ hs0 hs2 hδ hε

end QSH
