import QuantitativeStochasticHomogenization.Ch08.Sec05.Theorem815Random
import QuantitativeStochasticHomogenization.Ch08.Sec02.Theorem83Proved
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820LipschitzScale
import QuantitativeStochasticHomogenization.Ch08.Sec06.Theorem820Random
import QuantitativeStochasticHomogenization.Ch03.Sec04.CoefficientSigma

/-!
# Section 8.5: the random scale of (8.54)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 8: the scale `X_{σd/2}` used in Remark 8.18 (AKM 20279-20332) is the scale of Remark 8.14
(AKM 19935-20010), built from the scale of Theorem 8.7 (AKM 19483-19499) at the lattice points.
This module proves the hypothesis `Theorem815Random.Theorem87Scale` (`theorem87Scale_holds`):
* `1 < Λ` (`theorem87Scale_of_one_lt`): Theorem 8.7 (`theorem_8_7`) at every centre above the
  lattice supremum `latticeSupScale Y` (`exists_lattice_parabolicLipschitzEstimateAbove`), and
  Remark 8.14 (`remark_8_14`) for its finiteness and its `O_σ` bound, with the power rule for
  `X^{d/2}` (`osBound_theorem820Scale`). Filled gap: the statement wants a real scale `≥ 1`
  everywhere, jointly measurable, with an `OsBound` (not only almost surely); the scale is
  `max 1 (latticeSupScale Y x)`, which equals `latticeSupScale Y x` where the supremum is finite,
  so almost surely.
* `Λ = 1`: Filled gap (the print does not single it out; `theorem_8_7_statement` is stated for
  `1 < Λ`): the fields with `Λ = 1` are fields with `Λ = 2` (`coefficientFieldWiden`, same matrix
  field); the law is carried over (`lawHypotheses_map_widen`), the scale for `Λ = 2` is pulled back,
  and (8.24) for a field does not depend on the ellipticity bound in its type.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace QSH

namespace Theorem815RandomScale

variable {d : ℕ}

/-! ## Widening the ellipticity bound -/

/-- A field with ellipticity bound `Λ` is a field with bound `Λ' ≥ Λ` (the same matrix field). -/
def coefficientFieldWiden {Λ Λ' : ℝ} (h : Λ ≤ Λ') (a : CoefficientField d Λ) :
    CoefficientField d Λ' where
  field := a.field
  locally_integrable := a.locally_integrable
  symmetric := a.symmetric
  elliptic := fun x ξ => ⟨(a.elliptic x ξ).1, (a.elliptic x ξ).2.trans
    (mul_le_mul_of_nonneg_right h
      (by unfold euclideanSq dot; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _))⟩

/-- The widening is measurable: it does not change the test integrals generating the σ-algebra. -/
theorem measurable_coefficientFieldWiden {Λ Λ' : ℝ} (h : Λ ≤ Λ') :
    Measurable (coefficientFieldWiden (d := d) h) := by
  rw [measurable_iff_comap_le]
  show MeasurableSpace.comap (coefficientFieldWiden h)
      (⨆ u : SmoothCompactTest d, ⨆ i : Fin d, ⨆ j : Fin d, MeasurableSpace.comap
        (fun a : CoefficientField d Λ' => testIntegral a u i j) inferInstance) ≤
    ⨆ u : SmoothCompactTest d, ⨆ i : Fin d, ⨆ j : Fin d, MeasurableSpace.comap
        (fun a : CoefficientField d Λ => testIntegral a u i j) inferInstance
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  exact le_rfl

/-- The preimage of a set of `F(U)` under the widening is in `F(U)`. -/
theorem measurableSet_localSigma_preimage_widen {Λ Λ' : ℝ} (h : Λ ≤ Λ') (U : Set (Vec d))
    {t : Set (CoefficientField d Λ')} (ht : MeasurableSet[localSigma U] t) :
    MeasurableSet[localSigma U] (coefficientFieldWiden h ⁻¹' t) := by
  have hle : MeasurableSpace.comap (coefficientFieldWiden (d := d) h)
      (localSigma (Λ := Λ') U) ≤ localSigma (Λ := Λ) U := by
    unfold localSigma
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    exact le_rfl
  exact hle _ ⟨t, ht, rfl⟩

/-- `F(U)` is coarser than the σ-algebra of the coefficient fields. -/
theorem localSigma_le_widen {Λ : ℝ} (U : Set (Vec d)) :
    localSigma (Λ := Λ) U ≤ (inferInstance : MeasurableSpace (CoefficientField d Λ)) :=
  iSup_le fun u => iSup_le fun i => iSup_le fun j =>
    le_iSup_of_le u.1 (le_iSup_of_le i (le_iSup_of_le j le_rfl))

/-- **Filled gap (the case `Λ = 1`)**: the image law of a law satisfying (0.10)-(0.11) under the
widening satisfies (0.10)-(0.11): the widening commutes with the translations and pulls `F(U)`
back into `F(U)`. -/
theorem lawHypotheses_map_widen {Λ Λ' : ℝ} (h : Λ ≤ Λ') {Pr : Measure (CoefficientField d Λ)}
    (hPr : LawHypotheses Pr) : LawHypotheses (Pr.map (coefficientFieldWiden h)) := by
  have hm := measurable_coefficientFieldWiden (d := d) h
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hPr.1, fun z => ?_,
    fun U W hU hW hsep => ?_⟩
  · have hc : translate (latticeShift z) ∘ coefficientFieldWiden h =
        coefficientFieldWiden h ∘ translate (latticeShift z) := rfl
    rw [Measure.map_map (measurable_translateCoefficient _) hm, hc,
      ← Measure.map_map hm (measurable_translateCoefficient _), hPr.2.1 z]
  · have hI := (Indep_iff _ _ _).1 (hPr.2.2 U W hU hW hsep)
    refine (Indep_iff _ _ _).2 fun t1 t2 ht1 ht2 => ?_
    have hs1 := localSigma_le_widen U t1 ht1
    have hs2 := localSigma_le_widen W t2 ht2
    rw [Measure.map_apply hm (hs1.inter hs2), Measure.map_apply hm hs1, Measure.map_apply hm hs2,
      preimage_inter]
    exact hI _ _ (measurableSet_localSigma_preimage_widen h U ht1)
      (measurableSet_localSigma_preimage_widen h W ht2)

/-- An `O_s` bound under an image law gives the bound of the composition. -/
theorem osBound_comp_of_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {T : Ω → Ω'} (hT : Measurable T) {P : Measure Ω} {X : Ω' → ℝ} {s θ : ℝ}
    (h : OsBound (P.map T) X s θ) : OsBound P (fun ω => X (T ω)) s θ := by
  obtain ⟨hX, hs, hθ, hint⟩ := h
  refine ⟨hX.comp hT, hs, hθ, ?_⟩
  rwa [lintegral_map (f := fun ω' => ENNReal.ofReal (Real.exp ((θ⁻¹ * max (X ω') 0) ^ s)))
    (ENNReal.measurable_ofReal.comp (measurable_osIntegrand hX s θ)) hT] at hint

/-! ## The scale -/

/-- **The scale of (8.54) for `1 < Λ`** (Remark 8.14 with Theorem 8.7, AKM 19935-20010): with
`σ' = σd/2 ∈ (0, d)`, the lattice family `Y ≥ 1` of Theorem 8.7 scales, `Y(z) ≤ O_{(σ'+d)/2}(C₁)`,
and `X(x) = max 1 (latticeSupScale Y x)`. Filled gap: the `max 1` makes `X` real, `≥ 1` and
jointly measurable everywhere; it equals the scale of Remark 8.14 almost surely, so (8.24) holds
above it and `X^{d/2} = X_{σ'}^{d/2} ≤ O_σ(C₀)` (power rule, `osBound_theorem820Scale`). -/
theorem theorem87Scale_of_one_lt {Λ σ : ℝ} (hd : 2 ≤ d) (hΛ : 1 < Λ) (hσ : 0 < σ)
    (hσ2 : σ < 2) :
    ∃ CL C₀ : ℝ, 0 < CL ∧ 0 < C₀ ∧ ∀ Pr : Measure (CoefficientField d Λ), LawHypotheses Pr →
      ∃ X : CoefficientField d Λ → Vec d → ℝ, Measurable (Function.uncurry X) ∧
        (∀ a x, 1 ≤ X a x) ∧ (∀ᵐ a ∂Pr, ParabolicLipschitzEstimateAbove a (X a) CL) ∧
        ∀ x, OsBound Pr (fun a => X a x ^ ((d : ℝ) / 2)) σ C₀ := by
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hσ'0 : 0 < σ * d / 2 := by positivity
  have hσ'd : σ * d / 2 < d := by nlinarith
  have hs0 : 0 < (σ * d / 2 + d) / 2 := by positivity
  have hsd : (σ * d / 2 + d) / 2 < d := by linarith
  obtain ⟨C₁, C', hC₁, hC', hlat⟩ :=
    exists_lattice_parabolicLipschitzEstimateAbove theorem_8_7 hd hΛ hs0 hsd
  obtain ⟨Cr, -, hrem⟩ := remark_8_14 d (σ * d / 2) C₁ (by omega) hσ'0 hσ'd hC₁
  obtain ⟨C₂, hC₂, hpow⟩ := osBound_theorem820Scale (d := d) (σ := σ) (σ' := σ * d / 2)
    (C₀ := C₁) (p := (d : ℝ) / 2) (by omega) hσ hσ'0 hσ'd hC₁ (by linarith) (le_of_eq (by ring))
  refine ⟨C', C₂, hC', hC₂, fun Pr hPr => ?_⟩
  obtain ⟨Y, hY1, hYos, hYae⟩ := hlat Pr hPr
  obtain ⟨hbdd, -, -, -, -⟩ := hrem Pr hPr.1 Y (fun a z => zero_le_one.trans (hY1 a z)) hYos
  have hL : Measurable fun q : Vec d × CoefficientField d Λ => latticeSupScale (Y q.2) q.1 :=
    measurable_latticeSupScale fun z => (hYos z).1
  have hX : Measurable fun p : CoefficientField d Λ × Vec d =>
      max 1 (latticeSupScale (Y p.1) p.2) :=
    measurable_const.max (hL.comp measurable_swap)
  have heq : ∀ a, BddAbove (range fun z => 2 * d * Y a z - euclideanNorm (latticeShift z)) →
      ∀ x, max 1 (latticeSupScale (Y a) x) = latticeSupScale (Y a) x := fun a h x =>
    max_eq_right (one_le_latticeSupScale (by omega) h (hY1 a) x)
  refine ⟨fun a x => max 1 (latticeSupScale (Y a) x), hX, fun a x => le_max_left _ _, ?_,
    fun x => ?_⟩
  · filter_upwards [hYae, hbdd] with a h1 h2
    have he : (fun x => max 1 (latticeSupScale (Y a) x)) = latticeSupScale (Y a) :=
      funext (heq a h2)
    rw [he]
    exact h1 h2
  · have hm : Measurable fun a => max 1 (latticeSupScale (Y a) x) ^ ((d : ℝ) / 2) :=
      (hX.comp (measurable_id.prodMk measurable_const)).pow_const _
    refine (hpow Pr hPr.1 Y hY1 hYos x).of_le_ae hm ?_
    filter_upwards [hbdd] with a h2
    rw [heq a h2 x]
    exact le_rfl

end Theorem815RandomScale

open Theorem815RandomScale in
/-- **The random scale of (8.54)**: `Theorem815Random.Theorem87Scale` holds. For `1 < Λ` it is
`theorem87Scale_of_one_lt`. Filled gap, `Λ = 1`: the law is carried to fields with `Λ = 2`
(`lawHypotheses_map_widen`), the scale of `theorem87Scale_of_one_lt` at `Λ = 2` is pulled back,
and (8.24) for `a` is (8.24) for the same field read with `Λ = 2`. -/
theorem theorem87Scale_holds : Theorem815Random.Theorem87Scale := by
  intro d Λ σ hd hΛ hσ hσ2
  rcases hΛ.lt_or_eq with hΛ1 | hΛ1
  · exact theorem87Scale_of_one_lt hd hΛ1 hσ hσ2
  subst hΛ1
  have h12 : (1 : ℝ) ≤ 2 := one_le_two
  obtain ⟨CL, C₀, hCL, hC₀, h⟩ := theorem87Scale_of_one_lt (Λ := 2) hd one_lt_two hσ hσ2
  refine ⟨CL, C₀, hCL, hC₀, fun Pr hPr => ?_⟩
  have hm := measurable_coefficientFieldWiden (d := d) h12
  obtain ⟨X, hXm, hX1, hXL, hXos⟩ := h _ (lawHypotheses_map_widen h12 hPr)
  refine ⟨fun a x => X (coefficientFieldWiden h12 a) x, hXm.comp (hm.prodMap measurable_id),
    fun a x => hX1 _ x, (ae_of_ae_map hm.aemeasurable hXL).mono fun a ha => ha,
    fun x => osBound_comp_of_map hm (hXos x)⟩

end QSH
