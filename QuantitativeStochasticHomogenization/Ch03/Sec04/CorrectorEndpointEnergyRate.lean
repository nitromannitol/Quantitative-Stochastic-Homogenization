import QuantitativeStochasticHomogenization.Ch03.Sec04.EndpointEnergyFourRadius
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorEnergyL1
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma317OscillationGradient
import QuantitativeStochasticHomogenization.Ch01.Sec05.Theorem117

/-!
# Endpoint corrector energy rate

The energy component of the first-order corrector estimate follows from
endpoint interpolation on a common random scale.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

/-- The selected corrector energies satisfy the endpoint estimate in (3.85). -/
theorem corrector_energy_endpoint_rate_scale (d : ℕ) (hd : 2 ≤ d)
    (Λ : ℝ) (hΛ : 1 < Λ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ s : ℝ, 0 < s → s < d →
      ∃ C Cs : ℝ, 0 < C ∧ 0 < Cs ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ S : HomogenizationData P,
      ∃ R : CoefficientField d Λ → ℝ, Measurable R ∧ OsBound P R s Cs ∧
        ∀ᵐ a ∂P, 1 ≤ R a ∧ ∀ r : ℝ, R a ≤ r → ∀ e : Vec d, euclideanNorm e = 1 →
          negativeSobolevOneEndpointNorm (ball 0 r) (fun x =>
            (1 / 2 : ℝ) * dot (e + (S.linearize.corrector e).grad a x)
                ((a x).mulVec (e + (S.linearize.corrector e).grad a x)) -
              (1 / 2 : ℝ) * dot e ((homogenizedMatrix P).mulVec e)) ≤
            ENNReal.ofReal (C * r ^ (1 - γ * ((d : ℝ) - s))) := by
  obtain ⟨η, hη, henergy⟩ := corrector_energy_rate_scale d hd Λ hΛ
  obtain ⟨β, T, hβ, hT, hgrad⟩ := lemma_3_17_oscillation_gradient d hd Λ hΛ
  let M : ℝ := Λ / 2 * ((1 + T) ^ 2 + 1)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨η / 2, by positivity, fun s hs hsd => ?_⟩
  obtain ⟨C, Cs₁, hC, hCs₁, henergy⟩ := henergy s hs hsd
  obtain ⟨Cs₂, hCs₂, hgrad⟩ := hgrad s hs hsd
  let D : ℝ := endpointInterpolationConstant d * (M / 2 + 32 * C)
  have hD : 0 ≤ D := by
    dsimp [D, endpointInterpolationConstant]
    have := endpointSmoothingConstant_nonneg d
    positivity
  refine ⟨D + 1, (2 : ℝ) ^ s⁻¹ * max Cs₁ Cs₂, by positivity, by positivity,
    fun P hP S => ?_⟩
  obtain ⟨R₁, _, hR₁, henergy⟩ := henergy P hP S
  obtain ⟨R₂, _, hR₂, hgrad⟩ := hgrad P hP S
  let R := fun a => max (R₁ a) (R₂ a)
  have hR : OsBound P R s ((2 : ℝ) ^ s⁻¹ * max Cs₁ Cs₂) := osBound_max hR₁ hR₂
  refine ⟨R, hR.1, hR, ?_⟩
  filter_upwards [henergy, hgrad, S.linearize_weak_data] with a ha hb hc
  have hRone : 1 ≤ R a := ha.1.trans (le_max_left _ _)
  refine ⟨hRone, fun r hr e he => ?_⟩
  have hr1 : 1 ≤ r := hRone.trans hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  let U := ball (0 : Vec d) (2 * r)
  let g := (S.linearize.corrector e).grad a
  let G := fun x => e + g x
  let f := fun x => (1 / 2 : ℝ) * dot (G x) ((a x).mulVec (G x)) -
    (1 / 2 : ℝ) * dot e ((homogenizedMatrix P).mulVec e)
  have hU0 : volume U ≠ 0 := volume_ball_ne_zero' 0 (by positivity)
  have hUt : volume U ≠ ⊤ := volume_ball_ne_top' 0 _
  let : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hg : MemLp g 2 (volume.restrict U) := ((hc e).2.1 (2 * r) (by positivity)).2
  have hG : MemLp G 2 (volume.restrict U) := (memLp_const e).add hg
  have hf : IntegrableOn f U volume :=
    ((integrable_dot_mulVec a U hG).const_mul _).sub (integrableOn_const hUt)
  have hgrad' : vectorRms volume U g ≤ T := by
    exact (hb.2 e he (2 * r) ((le_max_right _ _).trans (by linarith))).2
  have htriangle := TwoScale.vectorRms_le_sub_add hU0 hUt
    (fun i => hG.eval i) (fun i => hg.eval i)
  have hconst : vectorRms volume U (fun _ : Vec d => e) = 1 := by
    rw [vectorRms, setAverage_const hU0 hUt]
    exact he
  have hdiff : (fun x => G x - g x) = fun _ => e := by
    funext x
    dsimp [G]
    abel
  rw [hdiff, hconst] at htriangle
  have hGbound : vectorRms volume U G ≤ 1 + T := by linarith
  have hLreal := corrector_energy_l1_le hP hΛ.le a (by positivity : 0 < 2 * r) e he G hG
  have hLreal' : (PDE.eLpMeanNormOn U 1 f).toReal ≤ M := by
    have hnonneg : 0 ≤ vectorRms volume U G := Real.sqrt_nonneg _
    dsimp [M]
    nlinarith [sq_nonneg (1 + T - vectorRms volume U G),
      mul_nonneg (by linarith : 0 ≤ Λ / 2)
        (show 0 ≤ (1 + T) ^ 2 - vectorRms volume U G ^ 2 by nlinarith)]
  have hfin := eLpMeanNormOn_ne_top_of_memLp hU0 hUt (memLp_one_iff_integrable.mpr hf)
  have hL : PDE.eLpMeanNormOn U 1 f ≤ ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hLreal'
  have hN := ha.2 (4 * r) ((le_max_left _ _).trans (by linarith)) e he
  have h := negativeSobolevOneEndpointNorm_le_four_radius_rate (show 0 < d by omega)
    hr1 (show 0 ≤ η * ((d : ℝ) - s) by positivity) hM hC.le hf hL hN
  have hpow : 0 ≤ r ^ (1 - η / 2 * ((d : ℝ) - s)) := Real.rpow_nonneg hr0.le _
  have hexp : 1 - η * ((d : ℝ) - s) / 2 = 1 - η / 2 * ((d : ℝ) - s) := by ring
  rw [hexp] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (by dsimp [D] at *; nlinarith))

end QSH
