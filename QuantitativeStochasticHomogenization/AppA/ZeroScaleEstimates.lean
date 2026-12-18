import QuantitativeStochasticHomogenization.AppA.OsNotation

/-!
# Zero output scales in Lemmas A.4, A.7, A.10, and A.12

The stochastic bound predicates use positive scales. At a zero output
scale, the estimates in the book assert an exact zero quantity. The
following forms include those cases without changing the predicates.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

namespace QSH

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem sigmaFinite_of_integrable_pos {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {θ : E → ℝ} (hi : Integrable θ μ) (hpos : ∀ x, 0 < θ x) : SigmaFinite μ := by
  let S : ℕ → Set E := fun n => {x | 1 / ((n : ℝ) + 1) ≤ θ x}
  refine Measure.sigmaFinite_of_countable (Set.countable_range S) ?_ ?_
  · rintro _ ⟨n, rfl⟩
    exact hi.measure_ge_lt_top (by positivity : 0 < 1 / ((n : ℝ) + 1))
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (hpos x)
    exact ⟨S n, ⟨n, rfl⟩, hn.le⟩

private theorem measure_eq_zero_of_integral_eq_zero_of_pos {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {θ : E → ℝ} (hi : Integrable θ μ) (hpos : ∀ x, 0 < θ x)
    (hz : ∫ x, θ x ∂μ = 0) : μ = 0 := by
  have he := (integral_eq_zero_iff_of_nonneg (fun x => (hpos x).le) hi).mp hz
  have hf : ∀ᵐ x ∂μ, False := he.mono fun x hx => (ne_of_gt (hpos x)) hx
  simpa [ae_iff, Measure.measure_univ_eq_zero] using hf

/-- Lemma A.4 for `s ≥ 1`, including a zero integral of the scale. -/
theorem osBound_integral_of_nonneg_scale [SFinite P] {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {X : E → Ω → ℝ} {θ : E → ℝ} {s : ℝ} (hs : 1 ≤ s)
    (hXm : Measurable (Function.uncurry X)) (hX0 : ∀ x ω, 0 ≤ X x ω)
    (hθm : Measurable θ) (hθi : Integrable θ μ)
    (hX : ∀ x, OsBound P (X x) s (θ x)) :
    (∀ᵐ ω ∂P, Integrable (fun x => X x ω) μ) ∧
      (OsBound P (fun ω => ∫ x, X x ω ∂μ) s (∫ x, θ x ∂μ) ∨
        (∫ x, θ x ∂μ) = 0 ∧ μ = 0 ∧ ∀ ω, ∫ x, X x ω ∂μ = 0) := by
  have hpos : ∀ x, 0 < θ x := fun x => (hX x).2.2.1
  have hθ : 0 ≤ ∫ x, θ x ∂μ := integral_nonneg fun x => (hpos x).le
  rcases hθ.eq_or_lt with hz | hp
  · have hμ := measure_eq_zero_of_integral_eq_zero_of_pos hθi hpos hz.symm
    refine ⟨Eventually.of_forall fun ω => hμ.symm ▸ integrable_zero_measure, Or.inr ⟨hz.symm, hμ, ?_⟩⟩
    subst μ
    simp
  · have : SigmaFinite μ := sigmaFinite_of_integrable_pos hθi hpos
    obtain ⟨hi, hb⟩ := osBound_integral hs hXm hX0 hθm hθi hp hX
    exact ⟨hi, Or.inl hb⟩

/-- Lemma A.4 for `s < 1`, including a zero integral of the scale. -/
theorem osBound_integral_of_lt_one_nonneg_scale [IsProbabilityMeasure P] {E : Type*}
    [MeasurableSpace E] {μ : Measure E} {X : E → Ω → ℝ} {θ : E → ℝ} {s : ℝ}
    (hs1 : s < 1) (hXm : Measurable (Function.uncurry X)) (hX0 : ∀ x ω, 0 ≤ X x ω)
    (hθm : Measurable θ) (hθi : Integrable θ μ)
    (hX : ∀ x, OsBound P (X x) s (θ x)) :
    (∀ᵐ ω ∂P, Integrable (fun x => X x ω) μ) ∧
      (OsBound P (fun ω => ∫ x, X x ω ∂μ) s
        ((1 + (1 - s) / (s * Real.log 2)) ^ s⁻¹ * ∫ x, θ x ∂μ) ∨
        (1 + (1 - s) / (s * Real.log 2)) ^ s⁻¹ * (∫ x, θ x ∂μ) = 0 ∧
          μ = 0 ∧ ∀ ω, ∫ x, X x ω ∂μ = 0) := by
  have hpos : ∀ x, 0 < θ x := fun x => (hX x).2.2.1
  have hθ : 0 ≤ ∫ x, θ x ∂μ := integral_nonneg fun x => (hpos x).le
  rcases hθ.eq_or_lt with hz | hp
  · have hμ := measure_eq_zero_of_integral_eq_zero_of_pos hθi hpos hz.symm
    refine ⟨Eventually.of_forall fun ω => hμ.symm ▸ integrable_zero_measure,
      Or.inr ⟨by rw [← hz, mul_zero], hμ, ?_⟩⟩
    subst μ
    simp
  · have : SigmaFinite μ := sigmaFinite_of_integrable_pos hθi hpos
    obtain ⟨hi, hb⟩ := osBound_integral_of_lt_one hs1 hXm hX0 hθm hθi hp hX
    exact ⟨hi, Or.inl hb⟩

/-- Lemma A.7 for `K ≥ 0`; at `K = 0` the residual vanishes pointwise. -/
theorem osBound_triadicCube_sub_two_integral_of_nonneg [IsProbabilityMeasure P] {d : ℕ}
    {F : Set (Vec d) → MeasurableSpace Ω} (hF : HasUnitRange P F) (hmono : Monotone F)
    (hFle : ∀ U, F U ≤ (inferInstance : MeasurableSpace Ω)) {ρ : Set (Vec d) → Ω → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hmeas : ∀ (c : Vec d) (R : ℝ), Measurable[F (cube c R)] (ρ (cube c R)))
    (hbd : ∀ (c : Vec d) (R : ℝ) (ω : Ω), 0 ≤ ρ (cube c R) ω ∧ ρ (cube c R) ω ≤ K)
    (hstat : ∀ (z : LatticeIndex d) (c : Vec d) (R : ℝ),
      IdentDistrib (ρ (cube (c + latticeShift z) R)) (ρ (cube c R)) P P)
    (hsub : ∀ (c : Vec d) (N k : ℕ) (ω : Ω), ρ (cube c ((3 : ℝ) ^ (N + k))) ω ≤
      ((3 : ℝ) ^ (k * d))⁻¹ * ∑ j : Fin d → Fin (3 ^ k),
        ρ (cube (c + (3 : ℝ) ^ N • triadicOffset k j) ((3 : ℝ) ^ N)) ω)
    (m n : ℕ) :
    OsBound P (fun ω => ρ (triadicCube d (n + m + 1)) ω -
      2 * ∫ ω', ρ (triadicCube d n) ω' ∂P) 1 (K / 3 ^ (m * d)) ∨
      K / 3 ^ (m * d) = 0 ∧ ∀ ω, ρ (triadicCube d (n + m + 1)) ω -
        2 * ∫ ω', ρ (triadicCube d n) ω' ∂P = 0 := by
  rcases hK.eq_or_lt with hz | hp
  · subst K
    have hzero (c : Vec d) (R : ℝ) (ω : Ω) : ρ (cube c R) ω = 0 :=
      le_antisymm (hbd c R ω).2 (hbd c R ω).1
    right
    simp [triadicCube_eq_cube, hzero]
  · exact Or.inl (osBound_triadicCube_sub_two_integral hF hmono hFle hp hmeas hbd hstat hsub m n)

/-- Lemma A.10 including a zero integral of the scale. -/
theorem centeredOsBound_integral_of_nonneg_scale [SFinite P] {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {X : E → Ω → ℝ} {θ : E → ℝ} {s : ℝ}
    (hXm : Measurable (Function.uncurry X)) (hθm : Measurable θ) (hθi : Integrable θ μ)
    (hX : ∀ x, CenteredOsBound P (X x) s (θ x)) :
    (∀ᵐ ω ∂P, Integrable (fun x => X x ω) μ) ∧
      (CenteredOsBound P (fun ω => ∫ x, X x ω ∂μ) s (∫ x, θ x ∂μ) ∨
        (∫ x, θ x ∂μ) = 0 ∧ μ = 0 ∧ ∀ ω, ∫ x, X x ω ∂μ = 0) := by
  have hpos : ∀ x, 0 < θ x := fun x => (hX x).2.2.2.1
  have hθ : 0 ≤ ∫ x, θ x ∂μ := integral_nonneg fun x => (hpos x).le
  rcases hθ.eq_or_lt with hz | hp
  · have hμ := measure_eq_zero_of_integral_eq_zero_of_pos hθi hpos hz.symm
    refine ⟨Eventually.of_forall fun ω => hμ.symm ▸ integrable_zero_measure, Or.inr ⟨hz.symm, hμ, ?_⟩⟩
    subst μ
    simp
  · have : SigmaFinite μ := sigmaFinite_of_integrable_pos hθi hpos
    obtain ⟨hi, hb⟩ := centeredOsBound_integral_of_scale hXm hθm hθi hp hX
    exact ⟨hi, Or.inl hb⟩

/-- Lemma A.12 for every finite index set, including the empty sum. -/
theorem centeredOsBound_sum_of_measurable_cube_allow_empty [IsProbabilityMeasure P] {d : ℕ}
    {F : Set (Vec d) → MeasurableSpace Ω} (hF : HasUnitRange P F) (hmono : Monotone F)
    {R : ℝ} (hR : 1 ≤ R) (I : Finset (LatticeIndex d))
    {X : LatticeIndex d → Ω → ℝ} {s : ℝ} {θ : LatticeIndex d → ℝ}
    (hXloc : ∀ k ∈ I, Measurable[F (cube (R • latticeShift k) (2 * R))] (X k))
    (hX : ∀ k ∈ I, CenteredOsBound P (X k) s (θ k)) :
    CenteredOsBound P (fun ω => ∑ k ∈ I, X k ω) s
      (Real.sqrt (2 * 4 ^ d) * Real.sqrt (∑ k ∈ I, θ k ^ 2)) ∨
      Real.sqrt (2 * 4 ^ d) * Real.sqrt (∑ k ∈ I, θ k ^ 2) = 0 ∧
        ∀ ω, ∑ k ∈ I, X k ω = 0 := by
  by_cases hI : I.Nonempty
  · exact Or.inl (centeredOsBound_sum_of_measurable_cube hF hmono hR I hI hXloc hX)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
    right
    simp

/-- Lemma A.12 for coefficient fields, including the empty sum. -/
theorem centeredOsBound_sum_of_localSigma_cube_allow_empty {d : ℕ} {Λ : ℝ}
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) {R : ℝ} (hR : 1 ≤ R)
    (I : Finset (LatticeIndex d)) {X : LatticeIndex d → CoefficientField d Λ → ℝ}
    {s : ℝ} {θ : LatticeIndex d → ℝ}
    (hXloc : ∀ k ∈ I, Measurable[localSigma (cube (R • latticeShift k) (2 * R))] (X k))
    (hX : ∀ k ∈ I, CenteredOsBound P (X k) s (θ k)) :
    CenteredOsBound P (fun a => ∑ k ∈ I, X k a) s
      (Real.sqrt (2 * 4 ^ d) * Real.sqrt (∑ k ∈ I, θ k ^ 2)) ∨
      Real.sqrt (2 * 4 ^ d) * Real.sqrt (∑ k ∈ I, θ k ^ 2) = 0 ∧
        ∀ a, ∑ k ∈ I, X k a = 0 :=
  haveI := hP.1
  centeredOsBound_sum_of_measurable_cube_allow_empty hP.hasUnitRange monotone_localSigma hR I hXloc hX

end QSH
