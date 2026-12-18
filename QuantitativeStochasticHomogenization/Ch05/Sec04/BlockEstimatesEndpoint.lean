import QuantitativeStochasticHomogenization.Ch05.Sec04.FrozenProved
import QuantitativeStochasticHomogenization.Ch04.Sec01.UnitEllipticityEnergy

/-!
# Block estimates of Lemma 5.29 at all allowed ellipticities

Every function of the coefficient field is constant at unit ellipticity.
Thus the centered block vanishes for every localized family, with no need to
select new minimizers. The strict part retains the frozen proof and its
uniform constants, including the change-of-scale gain chosen before Λ.
-/

open MeasureTheory Filter
noncomputable section
namespace QSH

theorem centeredBlock_eq_zero_of_unit_ellipticity {d : ℕ} {P : Measure (CoefficientField d 1)}
    [IsProbabilityMeasure P] (J : CoefficientField d 1 → Vec d → ℝ → Vec d → Vec d → ℝ)
    (a : CoefficientField d 1) (z : Vec d) (R r : ℝ) (f : Vec d → ℝ) (p q : Vec d) :
    centeredBlock P J a z R r f p q = 0 := by
  unfold centeredBlock
  have he (x : Vec d) : J a x r p q - ∫ b, J b x r p q ∂P = 0 := by
    rw [integral_eq_apply_of_unit_ellipticity _ a, sub_self]
  simp only [he, mul_zero, integral_zero]

def blockCLTOfOneLe : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s δ γ η : ℝ, 1 ≤ Λ → BlockWindow d s δ γ η →
    ∀ α σ θ C₀ C' : ℝ, LocalizationConstants d δ γ α σ θ C₀ C' →
    ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, IsLocalization P s δ γ α σ θ C₀ C' W →
      ∀ (R r : ℝ), 1 ≤ R → 2 ≤ r → R ^ η ≤ r → r ≤ R →
      ∀ (z p q : Vec d), euclideanNorm p < 1 → euclideanNorm q < 1 →
      ∀ f : Vec d → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
      OsBound P (fun a => |centeredBlock P (familyJ1 W) a z R r f p q|) s (C * R ^ (-(d : ℝ) / 2))

theorem blockCLT_of_one_le : blockCLTOfOneLe := by
  intro d hd Λ s δ γ η hΛ hw α σ θ C₀ C' hc
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1, one_pos, fun P hP W _ R r hR _ _ _ z p q _ _ f _ _ => ?_⟩
    have := hP.1
    have hs : 0 < s := lt_trans zero_lt_one hw.1
    simpa only [centeredBlock_eq_zero_of_unit_ellipticity, abs_zero] using
      (osBound_zero (P := P) hs (by positivity : 0 < 1 * R ^ (-(d : ℝ) / 2)))
  · exact blockCLT_holds d hd Λ s δ γ η hΛ hw α σ θ C₀ C' hc

def blockBoundaryOfOneLe : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ Λ s δ γ η : ℝ, 1 ≤ Λ → BlockWindow d s δ γ η →
    ∀ β : ℝ, 0 ≤ β → β ≤ 1 →
    ∀ α σ θ C₀ C' : ℝ, LocalizationConstants d δ γ α σ θ C₀ C' →
    ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, IsLocalization P s δ γ α σ θ C₀ C' W →
      ∀ (R r : ℝ), 1 ≤ R → 2 ≤ r → R ^ (β * η) ≤ r → r ≤ R ^ (β / (1 + δ)) →
      ∀ (z p q : Vec d), euclideanNorm p < 1 → euclideanNorm q < 1 →
      ∀ f : Vec d → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
        Function.support f ⊆ cube z R \ cube z (R - R ^ β) →
      OsBound P (fun a => |centeredBlock P (familyJ1 W) a z R r f p q|)
        s (C * R ^ (-(d : ℝ) / 2 - (1 - β) / 2))

theorem blockBoundary_of_one_le : blockBoundaryOfOneLe := by
  intro d hd Λ s δ γ η hΛ hw β hβ0 hβ1 α σ θ C₀ C' hc
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1, one_pos, fun P hP W _ R r hR _ _ _ z p q _ _ f _ _ _ => ?_⟩
    have := hP.1
    have hs : 0 < s := lt_trans zero_lt_one hw.1
    simpa only [centeredBlock_eq_zero_of_unit_ellipticity, abs_zero] using
      (osBound_zero (P := P) hs (by positivity :
        0 < 1 * R ^ (-(d : ℝ) / 2 - (1 - β) / 2)))
  · exact blockBoundary_holds d hd Λ s δ γ η hΛ hw β hβ0 hβ1 α σ θ C₀ C' hc

def blockChangeOfOneLe : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ s δ γ η : ℝ, BlockWindow d s δ γ η →
    ∀ β : ℝ, η ≤ β → β < 1 →
    ∃ ε : ℝ, 0 < ε ∧
    ∀ Λ : ℝ, 1 ≤ Λ →
    ∀ α σ θ C₀ C' : ℝ, LocalizationConstants d δ γ α σ θ C₀ C' →
    ∃ C : ℝ, 0 < C ∧
    ∀ P : Measure (CoefficientField d Λ), LawHypotheses P →
    ∀ W : LocalizedFamily d Λ δ γ α σ θ C₀, IsLocalization P s δ γ α σ θ C₀ C' W →
      ∀ (R r : ℝ), 1 ≤ R → 2 ≤ R ^ η → R ^ η ≤ r → r ≤ R ^ β →
      ∀ (z p q : Vec d), euclideanNorm p < 1 → euclideanNorm q < 1 →
      OsBound P (fun a => |centeredBlock P (familyJ1 W) a z R r (fun _ => 1) p q -
          centeredBlock P (familyJ1 W) a z R (R ^ η) (fun _ => 1) p q|)
        s (C * R ^ (-(d : ℝ) / 2 - ε))

theorem blockChange_of_one_le : blockChangeOfOneLe := by
  intro d hd s δ γ η hw β hηβ hβ1
  obtain ⟨ε, hε, H⟩ := blockChange_holds d hd s δ γ η hw β hηβ hβ1
  refine ⟨ε, hε, fun Λ hΛ α σ θ C₀ C' hc => ?_⟩
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1, one_pos, fun P hP W _ R r hR _ _ _ z p q _ _ => ?_⟩
    have := hP.1
    have hs : 0 < s := lt_trans zero_lt_one hw.1
    simpa only [centeredBlock_eq_zero_of_unit_ellipticity, sub_self, abs_zero] using
      (osBound_zero (P := P) hs (by positivity :
        0 < 1 * R ^ (-(d : ℝ) / 2 - ε)))
  · exact H Λ hΛ α σ θ C₀ C' hc

end QSH
