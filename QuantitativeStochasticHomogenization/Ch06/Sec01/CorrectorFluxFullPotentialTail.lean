import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxShortPotentialTail
import QuantitativeStochasticHomogenization.Ch06.Sec01.CorrectorFluxFullHeatPotential
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatPotentialEstimate

/-!
# Local tails of the full heat potential

The short and long time estimates combine to control the unnormalized heat potential.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- The full heat integral splits into its short and long time parts almost everywhere. -/
theorem Corrector.ae_full_heat_integral_split {d : ℕ} (hd : 3 ≤ d)
    {K : ℝ} (hK : 1 < K) {P : Measure (CoefficientField d K)} (hP : LawHypotheses P)
    {e : Vec d} (he : euclideanNorm e = 1) (φ : Corrector P e) (r : ℝ) (i k : Fin d) :
    ∀ᵐ a ∂P, ∀ᵐ x ∂(volume.restrict (ball (0 : Vec d) r)),
      (∫ t in Ioi (0 : ℝ), heatGradConv t i (fun y => representativeFlux φ a y k) x) =
        (∫ t in Ioc (0 : ℝ) 2, heatGradConv t i (fun y => representativeFlux φ a y k) x) +
        ∫ t in Ioi (2 : ℝ), heatGradConv t i (fun y => representativeFlux φ a y k) x := by
  have hu : Ioc (0 : ℝ) 2 ∪ Ioi 2 = Ioi 0 := by
    ext t
    constructor
    · rintro (ht | ht)
      · exact ht.1
      · exact lt_trans (by norm_num : (0 : ℝ) < 2) ht
    · intro ht
      by_cases h : t ≤ 2
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr (lt_of_not_ge h)
  have hdis : Disjoint (Ioc (0 : ℝ) 2) (Ioi 2) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ => not_lt_of_ge h₁.2 h₂
  filter_upwards [φ.ae_integrable_prod_heatGradConv hd hK hP he] with a ha
  filter_upwards [(ha r i k).prod_right_ae] with x hx
  have hshort := IntegrableOn.mono_set hx (show Ioc (0 : ℝ) 2 ⊆ Ioi 0 from fun _ ht => ht.1)
  have hlong := IntegrableOn.mono_set hx (show Ioi (2 : ℝ) ⊆ Ioi 0 from fun _ ht =>
    lt_trans (by norm_num : (0 : ℝ) < 2) ht)
  rw [← hu]
  exact setIntegral_union hdis measurableSet_Ioi hshort hlong

/-- Each entry of the raw full heat potential has an almost surely finite local
square integral and a superquadratic tail for its spatial L² norm. -/
theorem exists_corrector_flux_full_time_potential_bound (d : ℕ) (hd : 3 ≤ d)
    (K : ℝ) (hK : 1 < K) :
    ∃ s C : ℝ, 2 < s ∧ 0 < C ∧
      ∀ (P : Measure (CoefficientField d K)), LawHypotheses P →
      ∀ (e : Vec d), euclideanNorm e = 1 → ∀ (φ : Corrector P e) (i j : Fin d),
        (∀ᵐ a ∂P, IntegrableOn (fun x => (φ.fluxHeatPotential a x i j) ^ 2)
          (ball (0 : Vec d) (2 + Real.sqrt d)) volume) ∧
        OsBound P (fun a => Real.sqrt (∫ x in ball (0 : Vec d) (2 + Real.sqrt d),
          (φ.fluxHeatPotential a x i j) ^ 2)) s C := by
  obtain ⟨ε, C₁, hε, hC₁, hs⟩ :=
    exists_corrector_flux_short_time_potential_bound d (by omega) K hK
  obtain ⟨u, C₂, hu, hC₂, hl⟩ :=
    exists_corrector_flux_large_time_potential_l2_bound d hd K hK
  let r : ℝ := 2 + Real.sqrt d
  let μ : Measure (Vec d) := volume.restrict (ball 0 r)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (volume_ball_zero_lt_top (d := d) _).ne
  have hμ : 0 < μ.real univ := by
    change 0 < (volume.restrict (ball (0 : Vec d) r)).real univ
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (volume_ball_zero_pos (d := d) (by dsimp [r]; positivity)).ne'
      (volume_ball_zero_lt_top (d := d) _).ne
  let s := min (2 + ε) u
  have hs₂ : 2 < s := lt_min (by linarith) hu
  have hs₀ : 0 < s := by linarith
  let κ := (2 * Real.exp 1 - 1) ^ s⁻¹
  have hκ : 0 < κ := by
    dsimp [κ]
    apply Real.rpow_pos_of_pos
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  let A := κ * C₁
  let B := κ * (Real.sqrt (μ.real univ) * (C₂ * (2 : ℝ) ^ (1 / 2 - 3 * (d : ℝ) / 16)))
  have hA : 0 < A := mul_pos hκ hC₁
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨s, (A + B) + (A + B), hs₂, by positivity, ?_⟩
  intro P hP e he φ i j
  let : IsProbabilityMeasure P := hP.1
  let S (i k : Fin d) (a : CoefficientField d K) (x : Vec d) :=
    ∫ t in Ioc (0 : ℝ) 2, heatGradConv t i (fun y => representativeFlux φ a y k) x
  let L (i k : Fin d) (a : CoefficientField d K) (x : Vec d) :=
    ∫ t in Ioi (2 : ℝ), heatGradConv t i (fun y => representativeFlux φ a y k) x
  have hSm (i k : Fin d) : Measurable (fun p : CoefficientField d K × Vec d => S i k p.1 p.2) :=
    measurable_corrector_flux_short_time φ i k
  have hLm (i k : Fin d) : Measurable (fun p : CoefficientField d K × Vec d => L i k p.1 p.2) := by
    have hm := (measurable_representativeFlux_heatGradConv φ i k).comp
      ((measurable_swap.comp measurable_fst).prodMk measurable_snd)
    exact (hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (2 : ℝ)))).measurable
  have hS (i k : Fin d) :
      (∀ᵐ a ∂P, MemLp (S i k a) 2 μ) ∧
      OsBound P (fun a => l2Ball r (S i k a)) s A := by
    obtain ⟨hi, hb⟩ := hs P hP e he φ i k
    constructor
    · filter_upwards [hi] with a ha
      apply (memLp_two_iff_integrable_sq ?_).mpr ha
      exact ((hSm i k).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · simpa only [l2Ball, sq_abs, S, r, A, κ] using hb.mono_exponent hs₀ (min_le_left _ _)
  have hL (i k : Fin d) :
      (∀ᵐ a ∂P, MemLp (L i k a) 2 μ) ∧
      OsBound P (fun a => l2Ball r (L i k a)) s B := by
    obtain ⟨_, hi, hb⟩ := hl P hP e he φ i k 2 le_rfl μ hμ
    constructor
    · filter_upwards [hi] with a ha
      apply (memLp_two_iff_integrable_sq ?_).mpr ha
      exact ((hLm i k).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    · simpa only [l2Ball, sq_abs, L, r, μ, B, κ] using hb.mono_exponent hs₀ (min_le_right _ _)
  have hN : Measurable (fun a => Real.sqrt (∫ x in ball (0 : Vec d) r,
      (φ.fluxHeatPotential a x i j) ^ 2)) := by
    have hm' : @Measurable (CoefficientField d K × Vec d) (Fin d → Fin d → ℝ) _
        MeasurableSpace.pi (fun p => φ.fluxHeatPotential p.1 p.2) := by
      rw [(Pi.borelSpace (X := fun _ : Fin d => Fin d → ℝ)).measurable_eq]
      exact φ.measurable_fluxHeatPotential
    have hm : Measurable (fun p : CoefficientField d K × Vec d => φ.fluxHeatPotential p.1 p.2 i j) :=
      measurable_pi_iff.mp (measurable_pi_iff.mp hm' i) j
    exact ((hm.pow_const 2).stronglyMeasurable.integral_prod_right' (ν := μ)).measurable.sqrt
  have hgood : ∀ᵐ a ∂P,
      IntegrableOn (fun x => (φ.fluxHeatPotential a x i j) ^ 2) (ball 0 r) volume ∧
      Real.sqrt (∫ x in ball 0 r, (φ.fluxHeatPotential a x i j) ^ 2) ≤
        (l2Ball r (S i j a) + l2Ball r (L i j a)) +
        (l2Ball r (S j i a) + l2Ball r (L j i a)) := by
    filter_upwards [(hS i j).1, (hL i j).1, (hS j i).1, (hL j i).1,
      φ.ae_full_heat_integral_split hd hK hP he r i j,
      φ.ae_full_heat_integral_split hd hK hP he r j i] with a h₁ h₂ h₃ h₄ h₅ h₆
    have hsplit : (fun x => φ.fluxHeatPotential a x i j) =ᵐ[μ]
        ((S i j a + L i j a) - (S j i a + L j i a)) := by
      filter_upwards [h₅, h₆] with x hx hy
      simp only [Corrector.fluxHeatPotential, Pi.add_apply, Pi.sub_apply, S, L]
      rw [hx, hy]
    have hleft := h₁.add h₂
    have hright := h₃.add h₄
    have hmem := (memLp_congr_ae hsplit).mpr (hleft.sub hright)
    constructor
    · exact hmem.integrable_sq
    · have heq : l2Ball r (fun x => φ.fluxHeatPotential a x i j) =
          l2Ball r ((S i j a + L i j a) - (S j i a + L j i a)) := by
        unfold l2Ball
        exact congrArg Real.sqrt (integral_congr_ae (hsplit.mono fun _ hx => congrArg (fun z : ℝ => |z| ^ 2) hx))
      have hb := (l2Ball_sub_le hleft hright).trans
        (add_le_add (l2Ball_add_le h₁ h₂) (l2Ball_add_le h₃ h₄))
      rw [← heq] at hb
      simpa only [l2Ball, sq_abs] using hb
  constructor
  · exact hgood.mono fun _ h => h.1
  · have hb := osBound_add (osBound_add (hS i j).2 (hL i j).2 (by linarith))
      (osBound_add (hS j i).2 (hL j i).2 (by linarith)) (by linarith)
    exact hb.of_le_ae hN (hgood.mono fun _ h => h.2)

end QSH
