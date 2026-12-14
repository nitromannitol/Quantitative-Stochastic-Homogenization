import QuantitativeStochasticHomogenization.Ch06.Sec01.HighContrastEnergyBounds
import QuantitativeStochasticHomogenization.AppC.InteriorMeyers
import QuantitativeStochasticHomogenization.Ch03.Sec04.EuclideanNormToLp
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import QuantitativeStochasticHomogenization.Ch03.Sec03.QuarterExcessStepReduction
import QuantitativeStochasticHomogenization.Ch04.Sec04.CompactTestFluxBound
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317AllCorrectors

/-!
# Local gradient energy of correctors

An interior Meyers estimate transfers large-scale corrector energy bounds to all balls
of radius at least one, with a stretched exponential random majorant.
-/

open MeasureTheory Set
open scoped ENNReal Pointwise

noncomputable section

namespace QSH

private theorem ball_restrict {d : ℕ} {ρ r p : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ r) (hp : 2 ≤ p)
    (f : Vec d → ℝ) :
    PDE.eLpMeanNormOn (ball 0 ρ) 2 f ≤
      ENNReal.ofReal ((r / ρ) ^ ((d : ℝ) / p)) *
        PDE.eLpMeanNormOn (ball 0 r) (ENNReal.ofReal p) f := by
  have hr0 : 0 < r := lt_of_lt_of_le hρ hr
  have hp0 : 0 < p := by linarith
  have h10 : volume (ball (0 : Vec d) ρ) ≠ 0 :=
    (volume_ball_pos 0 hρ).ne'
  have h1t : volume (ball (0 : Vec d) ρ) ≠ ⊤ := (volume_ball_lt_top 0 ρ).ne
  have hrt : volume (ball (0 : Vec d) r) ≠ ⊤ := (volume_ball_lt_top 0 r).ne
  have hsub : ball (0 : Vec d) ρ ⊆ ball 0 r := fun _ hx => lt_of_lt_of_le hx hr
  have hvol : volume (ball (0 : Vec d) r) =
      ENNReal.ofReal ((r / ρ) ^ d) * volume (ball (0 : Vec d) ρ) := by
    conv_lhs => rw [show r = (r / ρ) * ρ by field_simp [ne_of_gt hρ]]
    exact volume_ball_mul 0 (by positivity) hρ
  have hratio : volume (ball (0 : Vec d) r) / volume (ball (0 : Vec d) ρ) = ENNReal.ofReal ((r / ρ) ^ d) := by
    rw [hvol, div_eq_mul_inv, mul_assoc, ENNReal.mul_inv_cancel h10 h1t, mul_one]
  have hrestrict : PDE.eLpMeanNormOn (ball (0 : Vec d) ρ) (ENNReal.ofReal p) f ≤
      (volume (ball (0 : Vec d) r) / volume (ball (0 : Vec d) ρ)) ^
        (1 / ENNReal.ofReal p).toReal *
          PDE.eLpMeanNormOn (ball 0 r) (ENNReal.ofReal p) f := by
    rw [PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn h1t.lt_top,
      PDE.eLpMeanNormOn_eq_volume_inv_rpow_mul_eLpNormOn hrt.lt_top, ← mul_assoc,
      ← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
    have hrvol : volume (ball (0 : Vec d) r) ≠ 0 :=
      fun h => h10 (measure_mono_null hsub h)
    have e : volume (ball (0 : Vec d) r) / volume (ball (0 : Vec d) ρ) *
        (volume (ball (0 : Vec d) r))⁻¹ = (volume (ball (0 : Vec d) ρ))⁻¹ := by
      rw [div_eq_mul_inv, mul_comm (volume (ball (0 : Vec d) r)), mul_assoc,
        ENNReal.mul_inv_cancel hrvol hrt, mul_one]
    rw [e]
    exact mul_le_mul_right (eLpNorm_mono_measure f (Measure.restrict_mono hsub le_rfl)) _
  have hfactor : (volume (ball (0 : Vec d) r) / volume (ball (0 : Vec d) ρ)) ^
      (1 / ENNReal.ofReal p).toReal = ENNReal.ofReal ((r / ρ) ^ ((d : ℝ) / p)) := by
    rw [hratio, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (pow_nonneg (by positivity) _) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ r / ρ)]
    congr 1
    ring_nf
  have : IsProbabilityMeasure (PDE.normalizedVolumeOn (ball (0 : Vec d) ρ)) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (pos_iff_ne_zero.mpr h10)
      h1t.lt_top
  have hmono : PDE.eLpMeanNormOn (ball (0 : Vec d) ρ) 2 f ≤
      PDE.eLpMeanNormOn (ball 0 ρ) (ENNReal.ofReal p) f := by
    apply eLpNorm_le_eLpNorm_of_exponent_le
    simpa only [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hp
  exact hmono.trans (by simpa only [hfactor] using hrestrict)

private theorem ball_gradient_meyers {d : ℕ} (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (ρ r : ℝ), 0 < ρ → ρ ≤ r →
      ∀ (a : CoefficientField d Λ) (u : Vec d → ℝ) (g : Vec d → Vec d),
      MemLp u 2 (volume.restrict (ball 0 (2 * r))) →
      (∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 (2 * r)))) →
      HasWeakGradient (ball 0 (2 * r)) u g →
      HasWeakDivergence (ball 0 (2 * r)) (fun x => (a x).mulVec (g x)) (fun _ => 0) →
      vectorRms volume (ball 0 ρ) g ≤
        C * (r / ρ) ^ ((d : ℝ) / (2 + δ)) * vectorRms volume (ball 0 (2 * r)) g := by
  obtain ⟨δ, C, hδ, _, hC, hM⟩ := theorem_C_1_divergence hd hΛ
  refine ⟨δ, C + 1, hδ, by linarith, ?_⟩
  intro ρ r hρ hr a u g hu hg hw hdiv
  have hr0 : 0 < r := lt_of_lt_of_le hρ hr
  have hsub : ball (0 : Vec d) ρ ⊆ ball 0 (2 * r) := fun x hx => by
    have hx' : euclideanNorm (x - (0 : Vec d)) < ρ := hx
    change euclideanNorm (x - (0 : Vec d)) < 2 * r
    linarith
  have hg1 : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict (ball 0 ρ)) := fun i =>
    (hg i).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hzero : PDE.eLpMeanNormOn (ball (0 : Vec d) (2 * r))
      (ENNReal.ofReal (2 + δ)) (fun _ => euclideanNorm (0 : Vec d)) = 0 := by
    simp [PDE.eLpMeanNormOn, euclideanNorm, euclideanSq, dot]
  have hdiv' : HasWeakDivergence (ball 0 (2 * r))
      (fun x => (a x).mulVec (g x) + (0 : Vec d)) (fun _ => 0) := by
    simpa only [add_zero] using hdiv
  have hm := hM (3 + δ) (2 * r) (by linarith) (by positivity) a u g
    (fun _ => 0) hu hg hw (fun _ => MemLp.zero) hdiv'
  have hm' : PDE.eLpMeanNormOn (ball (0 : Vec d) r) (ENNReal.ofReal (2 + δ))
      (fun x => euclideanNorm (g x)) ≤
      ENNReal.ofReal C * PDE.eLpMeanNormOn (ball 0 (2 * r)) 2
        (fun x => euclideanNorm (g x)) := by
    simpa only [show (2 * r) / 2 = r by ring,
      min_eq_left (show 2 + δ ≤ 3 + δ by linarith), hzero, add_zero] using hm
  have hrestrict := ball_restrict hρ hr (show 2 ≤ 2 + δ by linarith)
    (fun x => euclideanNorm (g x))
  have hmain := hrestrict.trans (mul_le_mul_right hm' _)
  rw [eLpMeanNormOn_two_euclideanNorm_eq (volume_ball_ne_zero' 0 hρ) hg1,
    eLpMeanNormOn_two_euclideanNorm_eq (volume_ball_ne_zero' 0 (by positivity)) hg] at hmain
  have hC' : ENNReal.ofReal C ≤ ENNReal.ofReal (C + 1) :=
    ENNReal.ofReal_le_ofReal (by linarith)
  have hmain' : ENNReal.ofReal (vectorRms volume (ball (0 : Vec d) ρ) g) ≤
      ENNReal.ofReal ((r / ρ) ^ ((d : ℝ) / (2 + δ))) *
        (ENNReal.ofReal (C + 1) * ENNReal.ofReal (vectorRms volume (ball 0 (2 * r)) g)) :=
    hmain.trans (mul_le_mul_right (mul_le_mul_left hC' _) _)
  have hRg : 0 ≤ vectorRms volume (ball (0 : Vec d) (2 * r)) g := Real.sqrt_nonneg _
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C + 1),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmain'
  nlinarith


private theorem vectorRms_add_le_of_memLp {d : ℕ} {U : Set (Vec d)} (hU : volume U ≠ 0)
    {f g : Vec d → Vec d} (hf : MemLp f 2 (volume.restrict U))
    (hg : MemLp g 2 (volume.restrict U)) :
    vectorRms volume U (fun x => f x + g x) ≤ vectorRms volume U f + vectorRms volume U g := by
  have hm₀ := (memLp_euclideanNorm_of_coord (fun i => (hf.add hg).eval i)).aestronglyMeasurable
  have hm := hm₀.smul_measure (volume U)⁻¹
  have h : PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm ((f + g) x)) ≤
      PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (f x)) +
        PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (g x)) := by
    change eLpNorm (fun x => euclideanNorm (f x + g x)) 2 (PDE.normalizedVolumeOn U) ≤
      eLpNorm (fun x => euclideanNorm (f x)) 2 (PDE.normalizedVolumeOn U) +
        eLpNorm (fun x => euclideanNorm (g x)) 2 (PDE.normalizedVolumeOn U)
    exact (eLpNorm_mono_real (g := fun x => euclideanNorm (f x) + euclideanNorm (g x)) hm (fun x => by
      have hn : 0 ≤ euclideanNorm ((f + g) x) := Real.sqrt_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hn]
      exact euclideanNorm_add_le _ _)).trans (eLpNorm_add_le one_le_two)
  have hf₀ : 0 ≤ vectorRms volume U f := Real.sqrt_nonneg _
  have hg₀ : 0 ≤ vectorRms volume U g := Real.sqrt_nonneg _
  rw [eLpMeanNormOn_two_euclideanNorm_eq hU (fun i => (hf.add hg).eval i),
    eLpMeanNormOn_two_euclideanNorm_eq hU (fun i => hf.eval i),
    eLpMeanNormOn_two_euclideanNorm_eq hU (fun i => hg.eval i),
    ← ENNReal.ofReal_add hf₀ hg₀,
    ENNReal.ofReal_le_ofReal_iff (add_nonneg hf₀ hg₀)] at h
  exact h


/-- A common stretched-exponential majorant controls every radius at least one, almost surely
for each given unit slope and corrector. -/
theorem exists_corrector_gradient_all_radii_bound (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (hK : 1 < K) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∃ Y : CoefficientField d K → ℝ, OsBound P Y (2 + ε) C ∧
        ∀ e : Vec d, euclideanNorm e = 1 → ∀ φ : Corrector P e,
          ∀ᵐ a ∂P, ∀ ρ : ℝ, 1 ≤ ρ →
            vectorRms volume (ball 0 ρ) (φ.grad a) ≤ Y a := by
  obtain ⟨δ, M, hδ, hM, hMeyers⟩ := ball_gradient_meyers hd hK.le
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let q := (d : ℝ) / (2 + δ)
  let s := q * (2 + δ / 2)
  have hq : 0 < q := div_pos hdpos (by linarith)
  have hs : 0 < s := mul_pos hq (by linarith)
  have hsd : s < d := by
    dsimp only [s, q]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < 2 + δ)]
    nlinarith [mul_pos hdpos hδ]
  have hsdiv : s / q = 2 + δ / 2 := (div_eq_iff hq.ne').2 (by unfold s; ring)
  obtain ⟨β, C₀, hβ, hC₀, hc⟩ := exists_corrector_bounds d hd K hK
  obtain ⟨Cs, hCs, hc⟩ := hc s hs hsd
  let D := M * 2 ^ q * (1 + C₀) + C₀ + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨δ / 2, D * Cs ^ q, by positivity, by positivity, ?_⟩
  intro P hP
  obtain ⟨X, hXm, hX, hX1, hgood⟩ := hc P hP
  refine ⟨fun a => D * X a ^ q, ?_, ?_⟩
  · rw [← hsdiv]
    exact (hX.rpow (fun a => (zero_le_one : (0 : ℝ) ≤ 1).trans (hX1 a)) hq).const_mul hD
  intro e he φ
  filter_upwards [hgood e he φ, φ.locally_square_integrable, φ.weak_gradient, φ.harmonic]
    with a ha hloc hweak hdiv
  intro ρ hρ
  have hpow : 1 ≤ X a ^ q := Real.one_le_rpow (hX1 a) hq.le
  by_cases hlarge : 2 * X a ≤ ρ
  · have hbound := (ha ρ (le_trans (by nlinarith [hX1 a]) hlarge)).2
    have hD₀ : C₀ ≤ D := by
      have ht : 0 ≤ M * 2 ^ q * (1 + C₀) := by positivity
      dsimp only [D]
      linarith
    exact hbound.trans (le_trans hD₀ (by nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hpow)]))
  let r := 2 * X a
  have hr : 2 ≤ r := by dsimp [r]; nlinarith [hX1 a]
  have hr0 : 0 < r := by linarith
  have hX2r : X a ≤ 2 * r := by dsimp [r]; nlinarith [hX1 a]
  let V := ball (0 : Vec d) (2 * r)
  let G := fun x => e + φ.grad a x
  have hV : 0 < 2 * r := by positivity
  have hv2 : volume V ≠ 0 := volume_ball_ne_zero' 0 hV
  have hv1 : volume (ball (0 : Vec d) ρ) ≠ 0 := volume_ball_ne_zero' 0 (by linarith)
  have hloc2 := hloc (2 * r) hV
  have hg2 : MemLp G 2 (volume.restrict V) := (memLp_const e).add hloc2.2
  have hw2 : HasWeakGradient V (fun x => dot e x + φ.potential a x) G :=
    hasWeakGradient_add (hasWeakGradient_mono (Set.subset_univ V) (hasWeakGradient_dot e))
      (hasWeakGradient_mono (Set.subset_univ V) hweak)
  have hdiv2 : HasWeakDivergence V (fun x => (a x).mulVec (G x)) (fun _ => 0) :=
    hdiv.mono' (Set.subset_univ V)
  have hφ2 : vectorRms volume V (φ.grad a) ≤ C₀ := (ha (2 * r) hX2r).2
  have hconst : ∀ (ρ : ℝ), 0 < ρ → ∀ v : Vec d,
      vectorRms volume (ball (0 : Vec d) ρ) (fun _ => v) = euclideanNorm v := by
    intro ρ hρ v
    rw [vectorRms, setAverage_const (volume_ball_ne_zero' 0 hρ) (volume_ball_ne_top' 0 ρ)]
    rfl
  have hG2 : vectorRms volume V G ≤ 1 + C₀ := by
    have hh := vectorRms_add_le_of_memLp hv2 (memLp_const e) hloc2.2
    rw [hconst (2 * r) hV e, he] at hh
    exact hh.trans (add_le_add (le_refl 1) hφ2)
  have hρr : ρ ≤ r := by dsimp [r]; linarith
  have hG1 := hMeyers ρ r (by linarith) hρr a (fun x => dot e x + φ.potential a x) G
    ((memLp_dot_ball e (2 * r)).add hloc2.1) (fun i => hg2.eval i) hw2 hdiv2
  have hsmall : ball (0 : Vec d) ρ ⊆ V := by
    intro x hx
    change euclideanNorm (x - 0) < ρ at hx
    change euclideanNorm (x - 0) < 2 * r
    linarith
  have hg1 := hg2.mono_measure (Measure.restrict_mono hsmall le_rfl)
  have hminus := vectorRms_add_le_of_memLp hv1 hg1 (memLp_const (-e))
  have hnormneg : euclideanNorm (-e) = 1 := by
    rw [← neg_one_smul ℝ e, euclideanNorm_smul_abs]
    simpa only [abs_neg, abs_one, one_mul] using he
  rw [hconst ρ (by linarith) (-e), hnormneg] at hminus
  have heq : (fun x => G x + -e) = φ.grad a := by
    funext x
    dsimp [G]
    abel
  rw [heq] at hminus
  have hratio : r / ρ ≤ 2 * X a := by
    rw [div_le_iff₀ (show 0 < ρ by linarith)]
    dsimp [r]
    nlinarith [hX1 a]
  have hratio0 : 0 ≤ r / ρ := by positivity
  have hfactor : (r / ρ) ^ q ≤ 2 ^ q * X a ^ q := by
    calc
      (r / ρ) ^ q ≤ (2 * X a) ^ q := Real.rpow_le_rpow hratio0 hratio hq.le
      _ = 2 ^ q * X a ^ q := Real.mul_rpow (by norm_num) (by linarith [hX1 a])
  refine hminus.trans ((add_le_add hG1 (le_refl 1)).trans ?_)
  have hmono := mul_le_mul_of_nonneg_left hG2 (by positivity : 0 ≤ M * (r / ρ) ^ q)
  have hfac := mul_le_mul_of_nonneg_left hfactor (by positivity : 0 ≤ M)
  have hCnonneg : 0 ≤ 1 + C₀ := by linarith
  have hfac' := mul_le_mul_of_nonneg_right hfac hCnonneg
  dsimp only [D]
  nlinarith [mul_nonneg hC₀.le (sub_nonneg.mpr hpow)]

/-- The local gradient of each unit-slope corrector has a common stretched-exponential
majorant, chosen before the slope and corrector. -/
theorem exists_local_corrector_gradient_bound (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (hK : 1 < K) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∃ Y : CoefficientField d K → ℝ, OsBound P Y (2 + ε) C ∧
        ∀ e : Vec d, euclideanNorm e = 1 → ∀ φ : Corrector P e,
          ∀ᵐ a ∂P, vectorRms volume (ball 0 2) (φ.grad a) ≤ Y a := by
  obtain ⟨ε, C, hε, hC, h⟩ := exists_corrector_gradient_all_radii_bound d hd K hK
  refine ⟨ε, C, hε, hC, ?_⟩
  intro P hP
  obtain ⟨Y, hY, h⟩ := h P hP
  refine ⟨Y, hY, ?_⟩
  intro e he φ
  filter_upwards [h e he φ] with a ha
  exact ha 2 (by norm_num)

end QSH
