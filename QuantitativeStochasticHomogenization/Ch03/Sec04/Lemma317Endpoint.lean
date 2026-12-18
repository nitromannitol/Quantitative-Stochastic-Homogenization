import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317
import QuantitativeStochasticHomogenization.Ch04.Sec01.UnitEllipticityEnergy
import QuantitativeStochasticHomogenization.Ch04.Sec04.TranslatedCorrectorBounds

/-!
# Lemma 3.17 at unit ellipticity

For the identity coefficient field the harmonic approximation is the same
solution restricted to the smaller ball, the first-order Liouville estimate
follows from the affine polynomial characterization, and the corrector
oscillation, gradient, flux and energy error vanish. Since the coefficient
space has one element the corrector properties hold for every coefficient
field and all directions on the same event.
-/

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace QSH
variable {d : ℕ}

/-- At unit ellipticity the corrector potential is constant and its gradient
is zero almost everywhere at every coefficient field. -/
theorem Corrector.const_and_zero_at_unit_ellipticity (hd : 2 ≤ d)
    {P : Measure (CoefficientField d 1)} [IsProbabilityMeasure P] {e : Vec d}
    (φ : Corrector P e) (a : CoefficientField d 1) :
    (φ.grad a =ᵐ[volume] fun _ => 0) ∧ ∃ c : ℝ, φ.potential a =ᵐ[volume] fun _ => c := by
  have hev : ∀ᵐ b ∂P, (φ.grad b =ᵐ[volume] fun _ => 0) ∧
      HasWeakGradient univ (φ.potential b) (φ.grad b) :=
    (φ.ae_grad_eq_zero_of_unit_ellipticity hd).and φ.weak_gradient
  obtain ⟨b, hb⟩ := hev.exists
  have ha : a = b := a.eq_of_unit_ellipticity b
  rw [← ha] at hb
  obtain ⟨hz, hw⟩ := hb
  obtain ⟨c, hc⟩ := exists_ae_eq_comp_sub_add_const (by omega) hw (hasWeakGradient_const 0) 0 hz
  exact ⟨hz, c, hc.mono fun x hx => by simpa only [zero_add] using hx⟩

/-- A whole-space almost everywhere zero vector field has zero normalized
dual norm on every domain. -/
theorem vectorHatNegativeSobolevNorm_eq_zero_of_ae {F : Vec d → Vec d} (U : Set (Vec d))
    (hF : F =ᵐ[volume] fun _ => 0) : vectorHatNegativeSobolevNorm U F = 0 := by
  unfold vectorHatNegativeSobolevNorm
  apply Finset.sum_eq_zero
  intro j _
  apply le_antisymm ?_ bot_le
  unfold hatNegativeSobolevNorm
  refine iSup_le fun v => ?_
  have he : (fun x => F x j * v.1.1 x) =ᵐ[volume.restrict U] fun _ => (0 : ℝ) :=
    ae_restrict_of_ae (hF.mono fun x hx => by simp [hx])
  rw [average_congr he, average_zero, abs_zero, ENNReal.ofReal_zero]
  exact le_rfl

/-- The endpoint scalar dual norm vanishes for an almost everywhere zero function. -/
theorem negativeSobolevOneEndpointNorm_eq_zero_of_ae {F : Vec d → ℝ} (U : Set (Vec d))
    (hF : F =ᵐ[volume] fun _ => 0) : negativeSobolevOneEndpointNorm U F = 0 := by
  apply le_antisymm ?_ bot_le
  unfold negativeSobolevOneEndpointNorm
  refine iSup_le fun v => ?_
  have he : (fun x => F x * v.1 x) =ᵐ[volume.restrict U] fun _ => (0 : ℝ) :=
    ae_restrict_of_ae (hF.mono fun x hx => by simp [hx])
  rw [average_congr he, average_zero, abs_zero, ENNReal.ofReal_zero]
  exact le_rfl

/-- Lemma 3.17, including unit ellipticity. -/
theorem lemma_3_17_of_one_le (d : ℕ) (hd : 2 ≤ d) (Λ : ℝ) (hΛ : 1 ≤ Λ) :
    ∃ β C ε D α : ℝ, 0 < β ∧ 0 < C ∧ 0 < ε ∧ 0 < D ∧ 0 < α ∧ ∀ s : ℝ, 0 < s → s < d →
      ∃ δ A Cα Cs : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 ≤ A ∧ 0 < Cα ∧ 0 < Cs ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∃ X Y : CoefficientField d Λ → ℝ, OsBound P X s Cs ∧ (∀ a, 1 ≤ X a) ∧
        OsBound P Y (2 + ε) D ∧ ∀ᵐ a ∂P,
          (∀ u ∈ solutionGrowthSpace a 1, ∃ p ∈ harmonicPolys (homogenizedMatrix P) 1,
            ∀ R : ℝ, X a ≤ R → scalarRms volume (ball 0 R) (fun x => u x - p x) ≤
              A * R ^ (-δ) * scalarRms volume (ball 0 R) p) ∧
          (∀ R : ℝ, X a ≤ R → ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
            MemLp u 2 (volume.restrict (ball 0 R)) →
            (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 R))) →
            HasWeakGradient (ball 0 R) u g →
            HasWeakDivergence (ball 0 R) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
            ∃ (uh : Vec d → ℝ) (gh : Vec d → Vec d),
              MemLp uh 2 (volume.restrict (ball 0 (R / 2))) ∧
              (∀ i, MemLp (fun x => gh x i) 2 (volume.restrict (ball 0 (R / 2)))) ∧
              HasWeakGradient (ball 0 (R / 2)) uh gh ∧
              HasWeakDivergence (ball 0 (R / 2)) (fun x => (homogenizedMatrix P).mulVec (gh x))
                (fun _ => 0) ∧
              scalarRms volume (ball 0 (R / 2)) (fun x => u x - uh x) ≤
                Cα * R ^ (-(α * ((d : ℝ) - s))) *
                  scalarRms volume (ball 0 R) (fun x => u x - ⨍ y in ball 0 R, u y)) ∧
          (∀ r : ℝ, X a ≤ r → ∀ e : Vec d, euclideanNorm e = 1 →
            ENNReal.ofReal (Real.sqrt (ballOscillation ((S.linearize.corrector e).potential a) r)) +
              vectorHatNegativeSobolevNorm (ball 0 r) ((S.linearize.corrector e).grad a) +
              vectorHatNegativeSobolevNorm (ball 0 r)
                (fun x => (a x).mulVec (e + (S.linearize.corrector e).grad a x) -
                  (homogenizedMatrix P).mulVec e) +
              negativeSobolevOneEndpointNorm (ball 0 r) (fun x =>
                (1 / 2 : ℝ) * dot (e + (S.linearize.corrector e).grad a x)
                    ((a x).mulVec (e + (S.linearize.corrector e).grad a x)) -
                  (1 / 2 : ℝ) * dot e ((homogenizedMatrix P).mulVec e)) ≤
              ENNReal.ofReal (C * r ^ (1 - β * ((d : ℝ) - s))) ∧
            Real.sqrt (⨍ x in ball 0 r, euclideanSq ((S.linearize.corrector e).grad a x)) ≤ C) ∧
          ∀ e : Vec d, euclideanNorm e = 1 →
            vectorRms volume (ball 0 1) ((S.linearize.corrector e).grad a) ≤ Y a := by
  rcases hΛ.eq_or_lt with hΛ | hΛ
  · subst Λ
    refine ⟨1, 1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos, one_pos, fun s hs hsd => ?_⟩
    refine ⟨1/2, 0, 1, 1 / Real.log 2 ^ s⁻¹, by norm_num, le_rfl, le_rfl, one_pos,
      by positivity, fun P hP S => ?_⟩
    have := hP.1
    have hhom : homogenizedMatrix P = 1 :=
      (p321_homogenized_eq_homogenizedMatrix hP zero_le_one S).symm.trans
        S.homogenized_eq_one_of_unit_ellipticity
    refine ⟨fun _ => 1, fun _ => 0,
      osBound_of_le_const measurable_const hs one_pos (Eventually.of_forall fun _ => le_rfl),
      fun _ => le_rfl, ?_, Eventually.of_forall fun a => ?_⟩
    · refine ⟨measurable_const, by norm_num, one_pos, ?_⟩
      norm_num [Real.zero_rpow (by norm_num : (2+1 : ℝ) ≠ 0)]
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro u hu
        have hg : u ∈ growthHarmonicSpace (1 : Mat d) 1 := by
          simpa only [solutionGrowthSpace, growthHarmonicSpace, Set.mem_ofPred_eq,
            IsL2HarmonicOn, a.eq_one_of_unit_ellipticity] using hu
        have hb : HomogenizedMatrixBounds (1 : Mat d) 1 := by intro ξ; simp [euclideanSq]
        obtain ⟨p, hp, he⟩ := exists_harmonicPoly_ae_of_growth hd (by norm_num : (1 : ℝ) ≤ 1)
          1 (A := (1 : Mat d)) (by simp) hb hg
        refine ⟨p, hhom ▸ hp, fun R hR => ?_⟩
        have he0 : (fun x => u x - p x) =ᵐ[volume.restrict (ball 0 R)] fun _ => (0 : ℝ) :=
          ae_restrict_of_ae (he.mono fun x hx => by simp only [hx, sub_self])
        rw [scalarRms_congr_ae he0]
        simp [scalarRms]
      · intro R hR u g hu hg hw hdiv
        have hsub : ball (0 : Vec d) (R/2) ⊆ ball 0 R := ball_zero_subset_ball_zero (by linarith)
        refine ⟨u, g, hu.mono_measure (Measure.restrict_mono hsub le_rfl),
          fun i => (hg i).mono_measure (Measure.restrict_mono hsub le_rfl), hw.mono hsub, ?_, ?_⟩
        · simpa only [hhom, a.eq_one_of_unit_ellipticity] using
            (HasWeakDivergence.mono' hsub hdiv)
        · have he : (fun x => u x-u x) = fun _ => (0 : ℝ) := funext fun x => sub_self (u x)
          have hzero (U : Set (Vec d)) : scalarRms volume U (fun _ => (0 : ℝ)) = 0 := by
            simp [scalarRms]
          rw [he, hzero]
          have hR0 : 0 ≤ R := (show 0 ≤ (1 : ℝ) from zero_le_one).trans hR
          unfold scalarRms
          positivity
      · intro r hr e _
        have hr0 : 0 < r := by linarith
        obtain ⟨hz, c, hc⟩ := (S.linearize.corrector e).const_and_zero_at_unit_ellipticity hd a
        have ho : ballOscillation ((S.linearize.corrector e).potential a) r = 0 := by
          have he : ∀ᵐ x ∂volume, (S.linearize.corrector e).potential a x = (0 : ℝ) + c :=
            hc.mono fun x hx => by simpa only [zero_add] using hx
          rw [ballOscillation_eq_of_ae_eq_add_const hr0 he (integrable_zero _ _ _)]
          simp [ballOscillation]
        have hflux : (fun x => (a x).mulVec (e + (S.linearize.corrector e).grad a x) -
            (homogenizedMatrix P).mulVec e) =ᵐ[volume] fun _ => 0 :=
          hz.mono fun x hx => by simp [hx, a.eq_one_of_unit_ellipticity, hhom]
        have hE : (fun x => (1 / 2 : ℝ) * dot (e + (S.linearize.corrector e).grad a x)
            ((a x).mulVec (e + (S.linearize.corrector e).grad a x)) -
            (1 / 2 : ℝ) * dot e ((homogenizedMatrix P).mulVec e)) =ᵐ[volume] fun _ => 0 :=
          hz.mono fun x hx => by simp [hx, a.eq_one_of_unit_ellipticity, hhom]
        have hsq : (fun x => euclideanSq ((S.linearize.corrector e).grad a x)) =ᵐ[volume.restrict (ball 0 r)]
            fun _ => 0 := ae_restrict_of_ae (hz.mono fun x hx => by simp [hx, euclideanSq, dot])
        rw [ho, vectorHatNegativeSobolevNorm_eq_zero_of_ae _ hz,
          vectorHatNegativeSobolevNorm_eq_zero_of_ae _ hflux, negativeSobolevOneEndpointNorm_eq_zero_of_ae _ hE,
          average_congr hsq, average_zero]
        simp
      · intro e _
        obtain ⟨hz, -⟩ := (S.linearize.corrector e).const_and_zero_at_unit_ellipticity hd a
        have hsq : (fun x => euclideanSq ((S.linearize.corrector e).grad a x)) =ᵐ[volume.restrict (ball 0 1)]
            fun _ => 0 := ae_restrict_of_ae (hz.mono fun x hx => by simp [hx, euclideanSq, dot])
        rw [vectorRms, average_congr hsq, average_zero, Real.sqrt_zero]
  · exact lemma_3_17 d hd Λ hΛ

end QSH
