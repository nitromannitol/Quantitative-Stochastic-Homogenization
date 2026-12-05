import QuantitativeStochasticHomogenization.Ch11.Sec04.FluxMeyers
import QuantitativeStochasticHomogenization.Ch11.Sec04.Lemma1112Meyers
import QuantitativeStochasticHomogenization.Ch11.Sec04.SlopeContinuity
import QuantitativeStochasticHomogenization.Ch11.Sec04.LagrangianRescale

/-!
# The a priori bound for the two-scale comparison

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 11, proof of Theorem 11.10: the reduction to small `ε`.

Let `uᵋ` solve `-∇·D_pL(∇uᵋ, ·/ε) = 0` and `u` solve `-∇·D L̄(∇u) = 0` in a Lipschitz domain
`U ⊆ □₀`, both with the boundary datum `f`, where `‖∇f‖_{L̲^{2+δ}(U)} ≤ M`. The global Meyers
estimates give `‖∇uᵋ‖_{L̲²(U)} ≤ C (K + M)` and `‖∇u‖_{L̲²(U)} ≤ C M`. The fluxes grow linearly,
`|D_pL(p, x)| ≤ K + Λ |p|` and `|D L̄(p)| ≤ Λ² (|p| + 2K)`, so their `L̲²(U)` norms are bounded
too. Since `|U| ≤ 1`, the `Ĥ⁻¹(U)` norm is at most `d` times the `L̲²(U)` norm.

* `exists_twoScale_apriori_le`: the `Ĥ⁻¹(U)` norms of `∇uᵋ - ∇u` and of
  `D_pL(∇uᵋ, ·/ε) - D L̄(∇u)` are at most `C (K + M)`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem euclideanNorm_sub_le_add_norm (x y : Vec d) :
    euclideanNorm (x - y) ≤ euclideanNorm x + euclideanNorm y := by
  have h := euclideanNorm_add_le x ((-1 : ℝ) • y)
  rw [euclideanNorm_smul_abs, abs_neg, abs_one, one_mul] at h
  have e : x + (-1 : ℝ) • y = x - y := by
    funext l
    simp [sub_eq_add_neg]
  rwa [e] at h

/-- A vector field with a pointwise bound `|G| ≤ c₀ + c₁ |H₁| + c₂ |H₂|` by square integrable
fields is square integrable, and its normalized `L²(U)` norm obeys the same bound. -/
private theorem memLp_and_vectorRms_le {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hUt : volume U ≠ ⊤) {G H₁ H₂ : Vec d → Vec d} {c₀ c₁ c₂ : ℝ} (hc₀ : 0 ≤ c₀)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hG : AEStronglyMeasurable G (volume.restrict U))
    (h₁ : MemLp H₁ 2 (volume.restrict U)) (h₂ : MemLp H₂ 2 (volume.restrict U))
    (hb : ∀ᵐ x ∂(volume.restrict U),
      euclideanNorm (G x) ≤ c₀ + c₁ * euclideanNorm (H₁ x) + c₂ * euclideanNorm (H₂ x)) :
    MemLp G 2 (volume.restrict U) ∧
      vectorRms volume U G ≤ c₀ + c₁ * vectorRms volume U H₁ + c₂ * vectorRms volume U H₂ := by
  have hn₁ : MemLp (fun x => euclideanNorm (H₁ x)) 2 (volume.restrict U) :=
    memLp_euclideanNorm_of_coord fun i => h₁.eval i
  have hn₂ : MemLp (fun x => euclideanNorm (H₂ x)) 2 (volume.restrict U) :=
    memLp_euclideanNorm_of_coord fun i => h₂.eval i
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hS : MemLp (fun x => c₀ + c₁ * euclideanNorm (H₁ x) + c₂ * euclideanNorm (H₂ x)) 2
      (volume.restrict U) := ((memLp_const c₀).add (hn₁.const_mul c₁)).add (hn₂.const_mul c₂)
  have hGL : MemLp G 2 (volume.restrict U) := by
    refine memLp_pi_iff.mpr fun i => hS.mono' ((continuous_apply i).comp_aestronglyMeasurable hG) ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_coord_le_euclideanNorm (G x) i).trans hx
  refine ⟨hGL, ?_⟩
  have hnG : MemLp (fun x => euclideanNorm (G x)) 2 (volume.restrict U) :=
    memLp_euclideanNorm_of_coord fun i => hGL.eval i
  have hprob : IsProbabilityMeasure (PDE.normalizedVolumeOn U) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (pos_iff_ne_zero.2 hU0)
      (lt_top_iff_ne_top.2 hUt)
  have hb' : ∀ᵐ x ∂(PDE.normalizedVolumeOn U),
      ‖euclideanNorm (G x)‖ ≤ c₀ + c₁ * euclideanNorm (H₁ x) + c₂ * euclideanNorm (H₂ x) := by
    have := Measure.ae_smul_measure (c := (volume U)⁻¹) hb
    filter_upwards [this] with x hx
    rw [norm_euclideanNorm]
    exact hx
  have hm₁ : AEStronglyMeasurable (fun x => euclideanNorm (H₁ x)) (PDE.normalizedVolumeOn U) :=
    hn₁.aestronglyMeasurable.smul_measure _
  have hm₂ : AEStronglyMeasurable (fun x => euclideanNorm (H₂ x)) (PDE.normalizedVolumeOn U) :=
    hn₂.aestronglyMeasurable.smul_measure _
  have hmG : AEStronglyMeasurable (fun x => euclideanNorm (G x)) (PDE.normalizedVolumeOn U) :=
    hnG.aestronglyMeasurable.smul_measure _
  have e : (fun x => c₀ + c₁ * euclideanNorm (H₁ x) + c₂ * euclideanNorm (H₂ x)) =
      ((fun _ => c₀) + c₁ • fun x => euclideanNorm (H₁ x)) +
        c₂ • fun x => euclideanNorm (H₂ x) := by
    funext x
    simp
  have hkey : PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (G x)) ≤
      ENNReal.ofReal c₀ + ENNReal.ofReal c₁ *
        PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (H₁ x)) +
        ENNReal.ofReal c₂ * PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (H₂ x)) := by
    unfold PDE.eLpMeanNormOn
    refine (eLpNorm_mono_ae_real hmG hb').trans ?_
    rw [e]
    refine (eLpNorm_add_le one_le_two).trans (add_le_add ((eLpNorm_add_le one_le_two).trans ?_) ?_)
    · rw [eLpNorm_const _ two_ne_zero (NeZero.ne _), eLpNorm_const_smul]
      simp [Real.enorm_eq_ofReal hc₀, Real.enorm_eq_ofReal hc₁]
    · rw [eLpNorm_const_smul]
      simp [Real.enorm_eq_ofReal hc₂]
  have e₀ := eLpMeanNormOn_two_euclideanNorm_eq hU0 fun i => hGL.eval i
  have e₁ := eLpMeanNormOn_two_euclideanNorm_eq hU0 fun i => h₁.eval i
  have e₂ := eLpMeanNormOn_two_euclideanNorm_eq hU0 fun i => h₂.eval i
  have r₁ : 0 ≤ vectorRms volume U H₁ := Real.sqrt_nonneg _
  have r₂ : 0 ≤ vectorRms volume U H₂ := Real.sqrt_nonneg _
  have hs : 0 ≤ c₀ + c₁ * vectorRms volume U H₁ + c₂ * vectorRms volume U H₂ := by positivity
  rw [e₀, e₁, e₂, ← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_mul hc₂,
    ← ENNReal.ofReal_add hc₀ (mul_nonneg hc₁ r₁),
    ← ENNReal.ofReal_add (add_nonneg hc₀ (mul_nonneg hc₁ r₁)) (mul_nonneg hc₂ r₂)] at hkey
  exact (ENNReal.ofReal_le_ofReal_iff hs).1 hkey

/-- **The a priori bound** (proof of Theorem 11.10, the reduction to small `ε`): under the
hypotheses of Theorem 11.10, the `Ĥ⁻¹(U)` norms of `∇uᵋ - ∇u` and of
`D_pL(∇uᵋ, ·/ε) - D L̄(∇u)` are at most `C (K + M)`, by the energy (Meyers) estimates for `uᵋ`
and `u` and the growth of the fluxes. -/
theorem exists_twoScale_apriori_le (hd : 2 ≤ d) {Λ δ : ℝ} (hδ : 0 < δ) :
    ∀ U : Set (Vec d), IsLipschitzDomain U → U ⊆ triadicCube d 0 →
      ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 1 ≤ K → ∀ P : Measure (Lagrangian d Λ K),
      LagrangianLawHypotheses P → ∀ M : ℝ, 1 ≤ M → ∀ (L : Lagrangian d Λ K) (ε : ℝ), 0 < ε →
      ∀ (f : Vec d → ℝ) (F : Vec d → Vec d), IsW1p U (ENNReal.ofReal (2 + δ)) f F →
      PDE.eLpMeanNormOn U (ENNReal.ofReal (2 + δ)) (fun x => euclideanNorm (F x)) ≤
        ENNReal.ofReal M →
      ∀ (uε u : Vec d → ℝ) (gε g : Vec d → Vec d),
      H01 U (fun x => uε x - f x) (fun x => gε x - F x) →
      HasWeakDivergence U (fun x => L.flux (gε x) (ε⁻¹ • x)) (fun _ => 0) →
      H01 U (fun x => u x - f x) (fun x => g x - F x) →
      HasWeakDivergence U (fun x => effFlux P (g x)) (fun _ => 0) →
      vectorHatNegativeSobolevNorm U (fun x => gε x - g x) +
          vectorHatNegativeSobolevNorm U
            (fun x => L.flux (gε x) (ε⁻¹ • x) - effFlux P (g x)) ≤
        ENNReal.ofReal (C * (K + M)) := by
  intro U hU hUsub
  have : NeZero d := ⟨by omega⟩
  have hUb : Bornology.IsBounded U := (isBounded_triadicCube 0).subset hUsub
  have hU0 : volume U ≠ 0 := (hU.1.measure_pos volume hU.2.1.nonempty).ne'
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hV : (volume U).toReal ^ ((1 : ℝ) / d) ≤ 1 := by
    refine Real.rpow_le_one ENNReal.toReal_nonneg ?_ (by positivity)
    have hc : (volume (triadicCube d 0)).toReal = 1 := by
      rw [← measureReal_def, volumeReal_triadicCube]
      simp
    exact (ENNReal.toReal_mono (volume_triadicCube_ne_top d 0) (measure_mono hUsub)).trans hc.le
  obtain ⟨δ₁, C₁, hδ₁, hC₁, hHet⟩ := exists_meyers_flux (d := d) (Λ := Λ) hd U hU hUb
  obtain ⟨δ₂, C₂, hδ₂, hC₂, hHom⟩ := lemma_11_12_meyers (d := d) (Λ := Λ) hd U hU hUb
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine ⟨d * (C₁ + C₂ + 1 + 2 * Λ ^ 2 + |Λ| * C₁ + Λ ^ 2 * C₂), by positivity, ?_⟩
  intro K hK P hP M hM L ε hε f F hF hFM uε u gε g hu₁ hdiv₁ hu₂ hdiv₂
  have hεi : ε⁻¹ ≠ 0 := inv_ne_zero hε.ne'
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hprob : IsProbabilityMeasure (PDE.normalizedVolumeOn U) :=
    PDE.isProbabilityMeasure_normalizedVolumeOn_of_pos_of_lt_top (pos_iff_ne_zero.2 hU0)
      (lt_top_iff_ne_top.2 hUt)
  -- square integrability of the data
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hFL : MemLp F 2 (volume.restrict U) := hF.2.1.mono_exponent h2le
  have hfL : MemLp f 2 (volume.restrict U) := hF.1.mono_exponent h2le
  have hgεL : MemLp gε 2 (volume.restrict U) := by
    convert hu₁.2.1.add hFL using 1
    funext x
    simp
  have hgL : MemLp g 2 (volume.restrict U) := by
    convert hu₂.2.1.add hFL using 1
    funext x
    simp
  -- the Meyers estimates with exponent `2`
  have h2 : ENNReal.ofReal (2 + 0 : ℝ) = 2 := by simp
  have hF0 : IsW1p U (ENNReal.ofReal (2 + 0)) f F := by
    rw [h2]
    exact ⟨hfL, hFL, hF.2.2⟩
  have hmeyHet := hHet K hK L ε hε 0 le_rfl hδ₁.le f F hF0 uε gε hu₁ hdiv₁
  have hmeyHom := hHom K hK P hP 0 le_rfl hδ₂.le f F hF0 u g hu₂ hdiv₂
  rw [h2] at hmeyHet hmeyHom
  have eF := eLpMeanNormOn_two_euclideanNorm_eq hU0 fun i => hFL.eval i
  have eg := eLpMeanNormOn_two_euclideanNorm_eq hU0 fun i => hgL.eval i
  have egε := eLpMeanNormOn_two_euclideanNorm_eq hU0 fun i => hgεL.eval i
  have hFn : PDE.eLpMeanNormOn U 2 (fun x => euclideanNorm (F x)) ≤ ENNReal.ofReal M :=
    (eLpNorm_le_eLpNorm_of_exponent_le (μ := PDE.normalizedVolumeOn U) h2le).trans hFM
  rw [eF] at hFn
  have hrF : vectorRms volume U F ≤ M := (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 hFn
  have hrF0 : 0 ≤ vectorRms volume U F := Real.sqrt_nonneg _
  have ha : vectorRms volume U gε ≤ C₁ * (K + M) := by
    rw [egε, eF, ← ENNReal.ofReal_add (by linarith) hrF0,
      ← ENNReal.ofReal_mul hC₁.le] at hmeyHet
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmeyHet
    nlinarith
  have hb : vectorRms volume U g ≤ C₂ * M := by
    rw [eg, eF, ← ENNReal.ofReal_mul hC₂.le] at hmeyHom
    have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hmeyHom
    nlinarith
  have ha0 : 0 ≤ vectorRms volume U gε := Real.sqrt_nonneg _
  have hb0 : 0 ≤ vectorRms volume U g := Real.sqrt_nonneg _
  -- the difference of the gradients
  obtain ⟨hD₁, hr₁⟩ := memLp_and_vectorRms_le hU0 hUt (G := fun x => gε x - g x)
    (c₀ := 0) (c₁ := 1) (c₂ := 1) le_rfl zero_le_one zero_le_one
    (hgεL.aestronglyMeasurable.sub hgL.aestronglyMeasurable) hgεL hgL
    (Eventually.of_forall fun x => by simpa using euclideanNorm_sub_le_add_norm (gε x) (g x))
  -- the difference of the fluxes
  have hcont : Continuous (effFlux P) := continuous_gradient_effLagrangian hK hP
  set L' : Lagrangian d Λ K := L.rescale ε⁻¹ hεi with hL'
  have hfm : AEStronglyMeasurable (fun x => L.flux (gε x) (ε⁻¹ • x)) (volume.restrict U) :=
    (L'.measurable_flux.comp_aemeasurable
      (hgεL.aemeasurable.prodMk aemeasurable_id)).aestronglyMeasurable
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨hD₂, hr₂⟩ := memLp_and_vectorRms_le hU0 hUt
    (G := fun x => L.flux (gε x) (ε⁻¹ • x) - effFlux P (g x))
    (c₀ := K + 2 * Λ ^ 2 * K) (c₁ := |Λ|) (c₂ := Λ ^ 2) (by positivity) (abs_nonneg Λ)
    (sq_nonneg Λ) (hfm.sub (hcont.comp_aestronglyMeasurable hgL.aestronglyMeasurable))
    hgεL hgL (by
      filter_upwards [ae_restrict_of_ae L'.ae_euclideanNorm_flux_le] with x hx
      have h1 := hx (gε x)
      have h2 := euclideanNorm_gradient_effLagrangian_le hK hP (g x)
      have h3 := euclideanNorm_sub_le_add_norm (L.flux (gε x) (ε⁻¹ • x)) (effFlux P (g x))
      have h4 : Λ * euclideanNorm (gε x) ≤ |Λ| * euclideanNorm (gε x) :=
        mul_le_mul_of_nonneg_right (le_abs_self Λ) (euclideanNorm_nonneg _)
      change euclideanNorm (L.flux (gε x) (ε⁻¹ • x)) ≤ _ at h1
      change euclideanNorm (effFlux P (g x)) ≤ _ at h2
      nlinarith)
  -- the conclusion
  have hH₁ := vectorHatNegativeSobolevNorm_le_rms hU0 hUt hD₁
  have hH₂ := vectorHatNegativeSobolevNorm_le_rms hU0 hUt hD₂
  have hr₁0 : 0 ≤ vectorRms volume U (fun x => gε x - g x) := Real.sqrt_nonneg _
  have hr₂0 : 0 ≤ vectorRms volume U
      (fun x => L.flux (gε x) (ε⁻¹ • x) - effFlux P (g x)) := Real.sqrt_nonneg _
  have hVd : 0 ≤ (d : ℝ) * (volume U).toReal ^ ((1 : ℝ) / d) := by positivity
  have hVd1 : (d : ℝ) * (volume U).toReal ^ ((1 : ℝ) / d) ≤ d := by nlinarith
  refine (add_le_add hH₁ hH₂).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hS : 0 ≤ K + M := by linarith
  have e1 : (d : ℝ) * (volume U).toReal ^ ((1 : ℝ) / d) *
      vectorRms volume U (fun x => gε x - g x) ≤ d * vectorRms volume U (fun x => gε x - g x) :=
    mul_le_mul_of_nonneg_right hVd1 hr₁0
  have e2 : (d : ℝ) * (volume U).toReal ^ ((1 : ℝ) / d) *
      vectorRms volume U (fun x => L.flux (gε x) (ε⁻¹ • x) - effFlux P (g x)) ≤
        d * vectorRms volume U (fun x => L.flux (gε x) (ε⁻¹ • x) - effFlux P (g x)) :=
    mul_le_mul_of_nonneg_right hVd1 hr₂0
  have f1 : 1 * vectorRms volume U gε ≤ C₁ * (K + M) := by linarith
  have f2 : |Λ| * vectorRms volume U gε ≤ |Λ| * (C₁ * (K + M)) :=
    mul_le_mul_of_nonneg_left ha (abs_nonneg Λ)
  have f3 : Λ ^ 2 * vectorRms volume U g ≤ Λ ^ 2 * (C₂ * M) :=
    mul_le_mul_of_nonneg_left hb (sq_nonneg Λ)
  have f4 : C₂ * M ≤ C₂ * (K + M) := mul_le_mul_of_nonneg_left (by linarith) hC₂.le
  have f5 : Λ ^ 2 * (C₂ * M) ≤ Λ ^ 2 * (C₂ * (K + M)) :=
    mul_le_mul_of_nonneg_left f4 (sq_nonneg Λ)
  have f6 : K + 2 * Λ ^ 2 * K ≤ (1 + 2 * Λ ^ 2) * (K + M) := by nlinarith [sq_nonneg Λ]
  have hsum : vectorRms volume U (fun x => gε x - g x) +
      vectorRms volume U (fun x => L.flux (gε x) (ε⁻¹ • x) - effFlux P (g x)) ≤
        (C₁ + C₂ + 1 + 2 * Λ ^ 2 + |Λ| * C₁ + Λ ^ 2 * C₂) * (K + M) := by
    nlinarith
  calc _ ≤ (d : ℝ) * (vectorRms volume U (fun x => gε x - g x) +
      vectorRms volume U (fun x => L.flux (gε x) (ε⁻¹ • x) - effFlux P (g x))) := by linarith
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum hd0.le

end QSH
