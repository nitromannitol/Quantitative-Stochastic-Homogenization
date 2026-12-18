import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem326Uniform
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientWiden
import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem326UniformCharts
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma329Large
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma331Final
import QuantitativeStochasticHomogenization.Ch03.Sec01.BallScaling
import QuantitativeStochasticHomogenization.Ch02.Sec02.DualEnergyTranslation

/-!
# Theorem 3.26 with one constant at every boundary point: the proof

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Theorem 3.26 (pp. 106–107) and its proof from Lemmas 3.29, 3.31 and 3.32 (pp. 108–114); the
use at every boundary point with one constant in the proof of Lemma 7.15, Step 2
(p. 293).

The route is the printed one, with the quantifiers moved: every constant is chosen from the chart
numbers `(L, H, r, δ)` at `0` (`BoundaryChartDataAt`) and the numbers of the domain
(`GlobalDomainData`: `D`, `|U|`, the Sobolev-Poincaré constant), before the domain.

* `lemma_3_29_uniform`, `lemma_3_31_uniform`, `lemma_3_32_uniform`: Lemmas 3.29, 3.31, 3.32 with
  the constants from the numbers (`Lemma329.upToFlat_uniform`,
  `Lemma329.lemma_3_29_of_upTo_uniform`, `boundaryMeyers_uniform`,
  `lemma_3_31_of_class_uniform`, `Lemma332.lemma_3_32_real_all_uniform`).
* `theorem_3_26_of_data`: Theorem 3.26 with the constant from the numbers
  (`theorem_3_26_of_bounds`; the volume ratio `|W| / |B_{T₀} ∩ W| ≤ V / |B_{T₀/8}|` by the
  boundary density, `exists_hasBoundaryDensity_ball_inter_uniform`).
* `theorem326ConclusionAt_of_widen`: `Λ = 1` from `Λ = 2`, using the common coefficient widening.
* `globalDomainData_preimage_add`, `exists_globalDomainData`: the numbers of the translates.
* `theorem_3_26_uniform : theorem_3_26_uniform_statement`.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Matrix Pointwise

noncomputable section

namespace QSH

open Theorem815RandomScale

variable {d : ℕ}

/-! ## Lemmas 3.29, 3.31 and 3.32 with the constants from the numbers -/

/-- **Lemma 3.29, uniform form**: `C` from the chart numbers `(L, H, r, δ)` and the numbers
`(D, Csp)` of the domain (`R₀`, `C₀` of `Lemma329.upToFlat_uniform`, then
`Lemma329.lemma_3_29_of_upTo_uniform`). -/
theorem lemma_3_29_uniform (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 ≤ Λ) {γ : ℝ≥0} (hγ : 0 < γ)
    {L H r δ D V Csp : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H) (hr : 0 < r) (hδ : 0 < δ) (hD : 0 < D)
    (hCsp : 0 < Csp) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : Set (Vec d), IsCkAlphaDomain 1 γ W → Bornology.IsBounded W →
      (0 : Vec d) ∈ frontier W → BoundaryChartDataAt W γ L H r δ → GlobalDomainData W D V Csp →
      Lemma329ConclusionAt d Λ γ W C := by
  obtain ⟨R₀, C₀, hR₀, hC₀, hflat⟩ := Lemma329.upToFlat_uniform hd hΛ hγ hL hH hr hδ
  obtain ⟨C, hC, h⟩ := Lemma329.lemma_3_29_of_upTo_uniform (Λ := Λ) hd hγ hL hδ hD hCsp hR₀ hC₀
  exact ⟨C, hC, fun W hW hWb h0 hch hglob => h W hW.1 hWb h0 hch.2 hglob.1 hglob.2.2
    (Lemma329.upTo_of_upToFlat (hflat W hW.1 hWb h0 hch))⟩

/-- **Lemma 3.31, uniform form**: `α` before `s`, `γ` and the numbers; `C`, `T` from the chart
numbers `(L, H, r)` (`boundaryMeyers_uniform`, `lemma_3_31_of_class_uniform`, Theorem 2.18 on
the class `G_η`). -/
theorem lemma_3_31_uniform (hd : 2 ≤ d) {Λ : ℝ} (hΛ : 1 < Λ) :
    ∃ α : ℝ, 0 < α ∧ ∀ {s : ℝ} {γ : ℝ≥0}, 0 < s → s < d → 0 < γ →
      ∀ {L H r : ℝ}, 0 ≤ L → 0 ≤ H → 0 < r →
      ∃ C T : ℝ, 0 < C ∧ 0 < T ∧ ∀ W : Set (Vec d), IsCkAlphaDomain 1 γ W →
        (0 : Vec d) ∈ frontier W → C1HolderChartAt W γ L H r →
        Lemma331ConclusionAt d Λ α s W C T := by
  obtain ⟨δ, hδ, hM⟩ := boundaryMeyers_uniform hd hΛ
  obtain ⟨α, hα, h⟩ := lemma_3_31_of_class_uniform theorem218ClassStatement_holds hd hΛ hδ
  refine ⟨α, hα, fun {s γ} hs hsd hγ {L H r} hL hH hr => ?_⟩
  obtain ⟨CM, TM, hCM, hTM, hMe⟩ := hM hγ hL hH hr
  obtain ⟨C, T, hC, hT, hall⟩ := h hs hsd hγ hL hH hr hCM hTM
  exact ⟨C, T, hC, hT, fun W hW h0 hch => hall W hW.1 h0 hch (hMe W hW h0 hch)⟩

/-- The conclusion of Lemma 3.31 at a smaller scale. -/
theorem Lemma331ConclusionAt.mono_T {Λ α s C T T' : ℝ} {W : Set (Vec d)}
    (h : Lemma331ConclusionAt d Λ α s W C T) (hT : T' ≤ T) :
    Lemma331ConclusionAt d Λ α s W C T' := fun P hP =>
  let ⟨X, h1, h2, h3⟩ := h P hP
  ⟨X, h1, h2, h3.mono fun _ ha ε hε hε1 R hR hRT => ha ε hε hε1 R hR (hRT.trans hT)⟩

/-- **Lemma 3.32, uniform form**: with the conclusion of Lemma 3.29 for `W` at the constant `C₂`,
`C` from `C₂`, the Lipschitz chart `(L, δ)` and the numbers `(D, Csp)` of the domain
(`Lemma332.lemma_3_32_real_all_uniform`; L-H01 is `H01_of_vanishesOnFrontierWithin`). -/
theorem lemma_3_32_uniform (hd : 2 ≤ d) {Λ α K : ℝ} (hΛ : 1 ≤ Λ) (hα : 0 < α) (hK : 1 ≤ K)
    {γ : ℝ≥0} (hγ : 0 < γ) {L δ D V Csp C₂ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    (hD : 0 < D) (hCsp : 0 < Csp) (hC₂ : 0 ≤ C₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W : Set (Vec d), IsCkAlphaDomain 1 γ W → Bornology.IsBounded W →
      (0 : Vec d) ∈ frontier W → LipschitzChartAt W L δ → GlobalDomainData W D V Csp →
      Lemma329ConclusionAt d Λ γ W C₂ → Lemma332ConclusionAt d Λ α K γ W C := by
  obtain ⟨C, hC, hmain⟩ :=
    Lemma332.lemma_3_32_real_all_uniform hd hΛ hα hK hγ hC₂ hL hδ hD hCsp
  refine ⟨C + 1, by linarith, fun W hW hWb h0 hLip hglob h29 => ?_⟩
  have hH01 : Lemma332.ZeroExtensionH01 W := fun _ _ _ hV hUV hu hv =>
    LipschitzDirichlet.H01_of_vanishesOnFrontierWithin (isLipschitzDomain_of_isCkAlphaDomain_one hW)
      hWb hV hUV (by rwa [inter_eq_right.2 (subset_closure.trans hUV)]) hv
  intro A hsym hA X ε R hX hε hε1 hR2 g hg u hu hyp r hr1 hr2
  have hR : 0 < R := by nlinarith
  exact Lemma332.ennreal_of_real hC hK hε hX hR hg
    (fun S H hS0 hH0 hSb hHb hyp' => hmain W hW.1 hWb h0 hLip hglob.1 hglob.2.2 hH01 h29 A hsym
      hA X ε R hX hε hε1 hR2 g hg S H hS0 hH0 hSb hHb u hu hyp') hyp r hr1 hr2

/-! ## Theorem 3.26 with the constant from the numbers -/

/-- **Theorem 3.26, uniform form**: for the chart numbers `(L, H, r, δ)` and the numbers
`(D, V, Csp)` there is `C` such that the conclusion of Theorem 3.26 holds at `0` for every bounded
`C^{1,γ}` domain `W` with these numbers (`theorem_3_26_of_bounds` with `(C₁, T₁)` of
`lemma_3_31_uniform`, `T₀ = min T₁ T_D`, `C₂` of `lemma_3_32_uniform` and `lemma_3_29_uniform`,
the constant of `Lemma332.exists_scalarRms_sub_zero_le_uniform`, the cube `□_{2D}`, and
`|W| / |B_{T₀} ∩ W| ≤ V / |B_{T₀/8}|`). -/
theorem theorem_3_26_of_data (hd : 2 ≤ d) {Λ s : ℝ} (hΛ : 1 < Λ) (hs : 0 < s) (hsd : s < d)
    {γ : ℝ≥0} (hγ : 0 < γ) {L H r δ D V Csp : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hr : 0 < r) (hδ : 0 < δ) (hD : 0 < D) (hCsp : 0 < Csp) :
    ∃ C : ℝ, 0 < C ∧ ∀ W : Set (Vec d), IsCkAlphaDomain 1 γ W → Bornology.IsBounded W →
      (0 : Vec d) ∈ frontier W → BoundaryChartDataAt W γ L H r δ → GlobalDomainData W D V Csp →
      Theorem326ConclusionAt d Λ s γ W C := by
  obtain ⟨α, hα, h31⟩ := lemma_3_31_uniform hd hΛ
  obtain ⟨C₁, T₁, hC₁, hT₁, h31W⟩ := h31 hs hsd hγ hL hH hr
  obtain ⟨TD, hTD, hdens⟩ := exists_hasBoundaryDensity_ball_inter_uniform d hγ (L := L) hH hr
  have hT₀ : 0 < min T₁ TD := lt_min hT₁ hTD
  obtain ⟨C₂', hC₂', h29⟩ := lemma_3_29_uniform (V := V) hd hΛ.le hγ hL hH hr hδ hD hCsp
  have hds : 0 < (d : ℝ) - s := sub_pos.2 hsd
  obtain ⟨C₂, hC₂, h32⟩ := lemma_3_32_uniform (V := V) hd hΛ.le (lt_min (mul_pos hα hds) one_pos)
    (le_max_right C₁ 1) hγ hL hδ hD hCsp hC₂'
  obtain ⟨CG, -, hosc⟩ := Lemma332.exists_scalarRms_sub_zero_le_uniform hd hL hδ hD hCsp
  obtain ⟨C, hC, h⟩ := theorem_3_26_of_bounds (s := s) (γ := γ) (α := α) (L := CG)
    (Vr := V / volume.real (ball (0 : Vec d) (min T₁ TD / 8))) hd hΛ hC₁ hT₀ hC₂
    (by positivity : (0 : ℝ) < 2 * D) hD
  refine ⟨C, hC, fun W hW hWb h0 hch hglob => ?_⟩
  have hB : 0 < volume.real (ball (0 : Vec d) (min T₁ TD / 8)) :=
    ENNReal.toReal_pos (volume_ball_ne_zero' 0 (by positivity)) (volume_ball_ne_top' 0 _)
  have hvol : volRatio326 W (min T₁ TD) ≤ V / volume.real (ball (0 : Vec d) (min T₁ TD / 8)) :=
    div_le_div₀ (measureReal_nonneg.trans hglob.2.1) hglob.2.1 hB
      (hdens W hW.1 h0 hch.1 _ hT₀ (min_le_right _ _)).2
  have hclD : closure W ⊆ ball 0 D := fun x hx => by
    show euclideanNorm (x - 0) < D
    rw [sub_zero]
    exact hglob.1 x hx
  exact h W hW hWb h0 ((h31W W hW h0 hch.1).mono_T (min_le_left _ _))
    (h32 W hW hWb h0 hch.2 hglob (h29 W hW hWb h0 hch hglob))
    (hosc W hW.1 hWb h0 hch.2 hglob.1 hglob.2.2)
    (Lemma332.subset_cube_of_closure_subset_ball hglob.1) hclD hvol

/-! ## Widening the ellipticity bound -/

/-- `Λ = 1` from `Λ = 2`: a law on the fields with `Λ = 1` is carried to the fields with `Λ = 2`
(the same matrix fields), and the random variable for `Λ = 2` is pulled back; (3.114) for a field
does not depend on the ellipticity bound in its type. -/
theorem theorem326ConclusionAt_of_widen {s : ℝ} {γ : ℝ≥0} {W : Set (Vec d)} {C : ℝ}
    (h : Theorem326ConclusionAt d 2 s γ W C) : Theorem326ConclusionAt d 1 s γ W C := by
  intro P hP
  have hw : (1 : ℝ) ≤ 2 := one_le_two
  have hm := measurable_coefficientFieldWiden (d := d) hw
  obtain ⟨X, hX, hX1, hae⟩ := h _ (lawHypotheses_map_widen hw hP)
  exact ⟨fun a => X (coefficientFieldWiden hw a), osBound_comp_of_map hm hX,
    fun a => hX1 _, ae_of_ae_map hm.aemeasurable hae⟩

/-! ## The numbers of the translates -/

/-- **The numbers of a translate** `U − z`, `z ∈ Ū`: `D` doubles, `|U|` and the
Sobolev-Poincaré constant are invariant (`H1.comp_sub_of_isOpen`, `eLpMeanNormOn_comp_add` and the
change of variables of the mean). -/
theorem globalDomainData_preimage_add {U : Set (Vec d)} (hUo : IsOpen U) {D V Csp : ℝ}
    (h : GlobalDomainData U D V Csp) {z : Vec d} (hz : z ∈ closure U) :
    GlobalDomainData ((· + z) ⁻¹' U) (2 * D) V Csp := by
  obtain ⟨hD, hV, hSP⟩ := h
  have hc : ⇑(Homeomorph.addRight z) = fun x => x + z := rfl
  have hvol : volume ((· + z) ⁻¹' U) = volume U := measure_preimage_add_right volume z U
  refine ⟨fun x hx => ?_, by rwa [Measure.real, hvol], fun u G hu => ?_⟩
  · have hxz : x + z ∈ closure U := by
      have e := (Homeomorph.addRight z).preimage_closure U
      rw [hc] at e
      rw [← e] at hx
      exact hx
    have h1 := euclideanNorm_add_le (x + z) (-z)
    have h2 : euclideanNorm (-z) = euclideanNorm z := by
      unfold euclideanNorm euclideanSq dot
      simp
    rw [add_neg_cancel_right, h2] at h1
    linarith [hD _ hxz, hD _ hz]
  have hWo : IsOpen ((· + z) ⁻¹' U) := hUo.preimage (continuous_id.add continuous_const)
  have hset : {x : Vec d | x - z ∈ (· + z) ⁻¹' U} = U := by
    ext x
    simp
  have hU' : H1 U (fun x => u (x - z)) (fun x => G (x - z)) := by
    have h' := H1.comp_sub_of_isOpen z hWo hu
    rwa [hset] at h'
  have hint : ∫ x in (· + z) ⁻¹' U, u x = ∫ y in U, u (y - z) := by
    have h' := (measurePreserving_add_right volume z).setIntegral_preimage_emb
      (MeasurableEquiv.addRight z).measurableEmbedding (fun y => u (y - z)) U
    simp only [add_sub_cancel_right] at h'
    exact h'
  have havg : PDE.integralAverage ((· + z) ⁻¹' U) u =
      PDE.integralAverage U fun y => u (y - z) := by
    simp only [PDE.integralAverage, hvol, hint]
  have hnorm : ∀ {μ : Measure (Vec d)} {F : Vec d → Vec d}, AEStronglyMeasurable F μ →
      AEStronglyMeasurable (fun x => euclideanNorm (F x)) μ := fun hF =>
    Lemma332.continuous_euclideanNorm'.comp_aestronglyMeasurable hF
  have e1 := eLpMeanNormOn_comp_add z hUo.measurableSet
    (ENNReal.ofReal (PDE.sobolevConjugate d (2 * d / (d + 2))))
    (f := fun y => u (y - z) - PDE.integralAverage U fun y => u (y - z))
    ((hU'.1.aestronglyMeasurable.sub aestronglyMeasurable_const).smul_measure _)
  have e2 := eLpMeanNormOn_comp_add z hUo.measurableSet 2
    (f := fun y => euclideanNorm (G (y - z))) ((hnorm hU'.2.1.aestronglyMeasurable).smul_measure _)
  simp only [add_sub_cancel_right] at e1 e2
  show PDE.eLpMeanNormOn ((· + z) ⁻¹' U) _ (fun x => u x - PDE.integralAverage ((· + z) ⁻¹' U) u)
    ≤ _
  rw [havg, e1, e2]
  exact hSP _ _ hU'

/-- **The numbers of a bounded Lipschitz domain** (`Lemma332.exists_closure_subset_ball`,
`Lemma332.exists_sobolevPoincare_two_star`). -/
theorem exists_globalDomainData (hd : 2 ≤ d) {U : Set (Vec d)} (hU : IsLipschitzDomain U)
    (hUb : Bornology.IsBounded U) :
    ∃ D V Csp : ℝ, 0 < D ∧ 0 < Csp ∧ GlobalDomainData U D V Csp := by
  obtain ⟨D, hD, hDU⟩ := Lemma332.exists_closure_subset_ball hUb
  obtain ⟨Csp, hCsp, hSP⟩ := Lemma332.exists_sobolevPoincare_two_star hd hU hUb
  exact ⟨D, volume.real U, Csp, hD, hCsp, hDU, le_rfl, hSP⟩

/-! ## Theorem 3.26 with one constant at every boundary point -/

/-- **Theorem 3.26 with one constant at every boundary point** (`theorem_3_26_uniform_statement`):
`theorem_3_26_of_data` with the chart numbers of the finite chart cover
(`exists_boundaryChartDataAt_uniform`) and the numbers of the domain (`exists_globalDomainData`),
applied to the translates `U − z`; `Λ = 1` by widening (`theorem326ConclusionAt_of_widen`).

Filled gap: the print states Theorem 3.26 at one boundary point, with C(s, γ, U, d, Λ) taken from
the C^{1,γ} chart there (Definition B.1 is pointwise); the proof of Lemma 7.15 (p. 293)
uses it at every boundary point with one constant. For bounded U a finite chart cover gives chart
numbers (L, H, r, δ) valid at every z ∈ ∂U, and every constant of the printed proof depends on U
only through these and (D, |U|, C_sp). -/
theorem theorem_3_26_uniform : theorem_3_26_uniform_statement := by
  intro d Λ hd hΛ s γ U hs hsd hγ _ hU hUb
  obtain ⟨L, H, r, δ, hL, hH, hr, hδ, hch⟩ := exists_boundaryChartDataAt_uniform hU hUb
  obtain ⟨D, V, Csp, hD, hCsp, hglob⟩ :=
    exists_globalDomainData hd (isLipschitzDomain_of_isCkAlphaDomain_one hU) hUb
  have key : ∀ Λ' : ℝ, 1 < Λ' → ∃ C : ℝ, 0 < C ∧
      ∀ z ∈ frontier U, Theorem326ConclusionAt d Λ' s γ ((· + z) ⁻¹' U) C := by
    intro Λ' hΛ'
    obtain ⟨C, hC, hall⟩ := theorem_3_26_of_data (V := V) hd hΛ' hs hsd hγ hL hH hr hδ
      (by positivity : (0 : ℝ) < 2 * D) hCsp
    exact ⟨C, hC, fun z hz => hall _ (isCkAlphaDomain_one_preimage_add hU z)
      (isBounded_preimage_add hUb z) (zero_mem_frontier_preimage_add hz) (hch z hz)
      (globalDomainData_preimage_add hU.1 hglob (frontier_subset_closure hz))⟩
  rcases hΛ.lt_or_eq with hΛ1 | hΛ1
  · exact key Λ hΛ1
  · subst hΛ1
    obtain ⟨C, hC, hall⟩ := key 2 one_lt_two
    exact ⟨C, hC, fun z hz => theorem326ConclusionAt_of_widen (hall z hz)⟩

end QSH
