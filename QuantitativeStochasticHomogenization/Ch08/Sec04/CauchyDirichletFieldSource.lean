import QuantitativeStochasticHomogenization.Ch08.Sec04.Theorem812Assembly
import QuantitativeStochasticHomogenization.Ch08.Sec03.CauchyDirichletExistence
import QuantitativeStochasticHomogenization.Ch08.Sec03.InteriorParabolicCaccioppoli
import QuantitativeStochasticHomogenization.Ch08.Sec01.SliceGradientEstimate
import QuantitativeStochasticHomogenization.AppE.CauchyDirichletSource
import QuantitativeStochasticHomogenization.Ch08.Sec03.Theorem87Assembled

/-!
# The Cauchy–Dirichlet problem with zero data and a source, for the field `a(R ·)`

Armstrong–Kuusi–Mourrat, Section 8.4, Theorem 8.12. The parabolic (3.52) (AKM.txt 6058-6062 with
cylinders) presupposes the solution of the Cauchy–Dirichlet problem; its existence, the named
input `cauchy_dirichlet_zero_source_field_statement`, is Lions' theorem with a source on a domain
of Appendix E (`CauchyDirichlet.exists_domain_parH1_solution_source`), with zero initial value.
Filled gap: no printed proof.

* `cauchy_dirichlet_zero_source_field`: `cauchy_dirichlet_zero_source_field_statement`. The
  source `F ∈ L²(U × (t₀, t₁))` is extended by zero to the slab `ℝ^d × [t₀, t₁]`, the solution
  of Appendix E on `U × [t₀, t₁]` with zero initial value is in `H¹_par,⊔`
  (`isParabolicDirichletZero_of_icc`), and it is restricted to `U × (t₀, t₁)`;
* `cauchy_dirichlet_existence_field_holds`, `cauchy_dirichlet_existence_holds`: existence for the
  Cauchy–Dirichlet problem with a coefficient field and with a constant matrix;
* `theorem_8_12_per_k_of_8_7_8_3`: Theorem 8.12 for every `k`, from Theorem 8.7 and Theorem 8.3
  (random form) only;
* `exists_domain_parH1_solution_source_holds`: the named input `exists_domain_parH1_solution_source`
  of Section 8.3 (Lions' theorem with a source on `U`), by the same extension by zero of the
  source; hence `theorem_8_7_of_theorem_8_3_only` and `remark_8_8_of_theorem_8_3_only`, from
  Theorem 8.3 (random form) only, and `theorem_8_12_per_k_of_8_3`, Theorem 8.12 for every `k`
  from Theorem 8.3 (random form) only.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The extension by zero of `F ∈ L²(U × [s, T])^d` is in `L²` of the slab `ℝ^d × [s, T]`. -/
theorem isSlabFlux_indicator {U : Set (Vec d)} (hU : MeasurableSet U) {s T : ℝ}
    {F : Vec d × ℝ → Vec d}
    (hF : ∀ i : Fin d, MemLp (fun z => F z i) 2 (volume.restrict (U ×ˢ Icc s T))) :
    CauchyDirichlet.IsSlabFlux s T ((U ×ˢ Icc s T).indicator F) := by
  intro i
  have hm : MeasurableSet (U ×ˢ Icc s T) := hU.prod measurableSet_Icc
  have hcomp : (fun z => (U ×ˢ Icc s T).indicator F z i) =
      (U ×ˢ Icc s T).indicator (fun z => F z i) := funext fun z => by
    by_cases hz : z ∈ U ×ˢ Icc s T <;> simp [hz]
  rw [hcomp, memLp_indicator_iff_restrict hm, PDE.Parabolic.Lions.slabMeasure,
    Measure.restrict_restrict hm, prod_inter_prod, inter_univ, inter_self]
  exact hF i

/-- **The Cauchy–Dirichlet problem with zero data and a source, for the field `a(R ·)`**
(`cauchy_dirichlet_zero_source_field_statement`; filled gap, the print presupposes the solution,
AKM.txt 6058-6062): Lions' theorem with a source on `U` (`exists_domain_parH1_solution_source`)
for the coefficient field `a(R ·)`, the zero initial value and the source `F` extended by zero,
restricted from `[t₀, t₁]` to `(t₀, t₁)`. -/
theorem cauchy_dirichlet_zero_source_field : cauchy_dirichlet_zero_source_field_statement := by
  intro d Λ _ U hU hUb t₀ t₁ ht a R hR F hF
  have hμ : volume.restrict (U ×ˢ Ioo t₀ t₁) = volume.restrict (U ×ˢ Icc t₀ t₁) :=
    Measure.restrict_congr_set (prod_Ioo_ae_eq_prod_Icc U t₀ t₁)
  have hm : MeasurableSet (U ×ˢ Icc t₀ t₁) := hU.measurableSet.prod measurableSet_Icc
  have hA : (fun z : Vec d × ℝ => (dilateCoefficientField 0 hR a) z.1) =
      fun z => a (R • z.1) := funext fun z => by
    show a.field (0 + R • z.1) = a.field (R • z.1)
    rw [zero_add]
  have hpc : PDE.IsParabolicCoeff 1 (max Λ 1) (fun z : Vec d × ℝ => a (R • z.1)) univ
      (Icc t₀ t₁) := by
    rw [← hA]
    exact isParabolicCoeff_coefficientField _ _ _
  obtain ⟨w, hinit, hH01, hflux⟩ := CauchyDirichlet.exists_domain_parH1_solution_source hU
    hUb.measure_lt_top.ne ht hpc 0 MemLp.zero
    (isSlabFlux_indicator hU.measurableSet fun i => hμ ▸ hF i)
  let w' : PDE.ParH1Function U (Ioo t₀ t₁) :=
    PDE.Parabolic.NashLower.restrictParH1 subset_rfl Ioo_subset_Icc_self w
  have hinit0 : ∀ φ : Vec d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, w.toFun (x, t₀) * φ x = 0 := fun φ h1 h2 h3 => by
    rw [hinit φ ⟨h1, h2, h3⟩]
    simp
  refine ⟨w', isParabolicDirichletZero_of_icc hU ht w hH01 hinit0, fun φ => ?_⟩
  have hint : interior (Ioo t₀ t₁) = interior (Icc t₀ t₁) := by
    rw [interior_Ioo, interior_Icc]
  let ψ : PDE.ParTestFunction U (interior (Icc t₀ t₁)) :=
    ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, hint ▸ φ.tsupport_subset⟩
  obtain ⟨hI, he⟩ := hflux ψ
  have heq : EqOn (fun z => -(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
      PDE.vecDot (PDE.matVecMul (a (R • z.1)) (w.grad z) + (U ×ˢ Icc t₀ t₁).indicator F z)
        (PDE.parSpaceGrad φ.toFun z))
      (fun z => -(w'.toFun z * PDE.parTimeDeriv φ.toFun z) +
        dot ((a (R • z.1)).mulVec (w'.grad z) + F z) (PDE.parSpaceGrad φ.toFun z))
      (U ×ˢ Icc t₀ t₁) := fun z hz => by
    simp only
    rw [indicator_of_mem hz, vecDot_matVecMul_eq]
    rfl
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, hμ]
    exact hI.congr_fun heq hm
  · rw [hμ, ← setIntegral_congr_fun hm heq]
    exact he

/-- **Existence for the Cauchy–Dirichlet problem with a coefficient field**
(`cauchy_dirichlet_existence_field_statement`): `cauchy_dirichlet_existence_field_of_zero_source`
with `cauchy_dirichlet_zero_source_field`. -/
theorem cauchy_dirichlet_existence_field_holds : cauchy_dirichlet_existence_field_statement :=
  cauchy_dirichlet_existence_field_of_zero_source cauchy_dirichlet_zero_source_field

/-- **Existence for the Cauchy–Dirichlet problem with a constant matrix**
(`cauchy_dirichlet_existence_statement`, plan row T8): the case of a constant field,
`cauchy_dirichlet_existence_of_field`. -/
theorem cauchy_dirichlet_existence_holds : cauchy_dirichlet_existence_statement :=
  cauchy_dirichlet_existence_of_field cauchy_dirichlet_existence_field_holds

/-- **Theorem 8.12 for every `k`, per-`k` form** (AKM.txt 19785-19815; plan D1): `(i)_k`, `(ii)_k`
and `(iii)_k` for every `k`, from Theorem 8.7 and Theorem 8.3 (random form) only:
`theorem_8_12_per_k_conditional` with `cauchy_dirichlet_zero_source_field`. -/
theorem theorem_8_12_per_k_of_8_7_8_3 (h87 : theorem_8_7_statement)
    (h83 : theorem_8_3_random_statement) {Λ s : ℝ} (k : ℕ) :
    parabolicStatementI d Λ s k ∧ parabolicStatementII d Λ s k ∧
      parabolicStatementIII d Λ s k :=
  theorem_8_12_per_k_conditional h87 h83 cauchy_dirichlet_zero_source_field k

/-- **The Cauchy–Dirichlet problem on `U` with a source** (the named input
`exists_domain_parH1_solution_source` of Section 8.3; filled gap, the print presupposes the
solution): team C's `CauchyDirichlet.exists_domain_parH1_solution_source` with the source `F`
extended by zero to the slab (`isSlabFlux_indicator`); the two sources agree on `U × [s, T]`. -/
theorem exists_domain_parH1_solution_source_holds (d : ℕ) :
    exists_domain_parH1_solution_source d := by
  intro U hU hUf lam Lam s T A hsT hA f hf F hF
  have hm : MeasurableSet (U ×ˢ Icc s T) := hU.measurableSet.prod measurableSet_Icc
  obtain ⟨w, hinit, hH01, hflux⟩ := CauchyDirichlet.exists_domain_parH1_solution_source hU hUf
    hsT hA f hf (isSlabFlux_indicator hU.measurableSet hF)
  refine ⟨w, fun ψ h1 h2 h3 => hinit ψ ⟨h1, h2, h3⟩, hH01, fun φ => ?_⟩
  obtain ⟨hI, he⟩ := hflux φ
  have heq : EqOn (fun z => -(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
      PDE.vecDot (PDE.matVecMul (A z) (w.grad z) + (U ×ˢ Icc s T).indicator F z)
        (PDE.parSpaceGrad φ.toFun z))
      (fun z => -(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
        PDE.vecDot (PDE.matVecMul (A z) (w.grad z) + F z) (PDE.parSpaceGrad φ.toFun z))
      (U ×ˢ Icc s T) := fun z hz => by
    simp only
    rw [indicator_of_mem hz]
  exact ⟨hI.congr_fun heq hm, (setIntegral_congr_fun hm heq).symm.trans he⟩

/-- **Theorem 8.7 from Theorem 8.3 (random form) only**: `theorem_8_7_of_theorem_8_3` with
`exists_domain_parH1_solution_source_holds`. -/
theorem theorem_8_7_of_theorem_8_3_only (h83 : theorem_8_3_random_statement) :
    theorem_8_7_statement :=
  theorem_8_7_of_theorem_8_3 h83 exists_domain_parH1_solution_source_holds

/-- **Remark 8.8 from Theorem 8.3 (random form) only**: `remark_8_8_of_theorem_8_3` with
`exists_domain_parH1_solution_source_holds`. -/
theorem remark_8_8_of_theorem_8_3_only (h83 : theorem_8_3_random_statement) :
    remark_8_8_statement :=
  remark_8_8_of_theorem_8_3 h83 exists_domain_parH1_solution_source_holds

/-- **Theorem 8.12 for every `k`, per-`k` form, from Theorem 8.3 (random form) only**
(AKM.txt 19785-19815): `theorem_8_12_per_k_of_8_7_8_3` with `theorem_8_7_of_theorem_8_3_only`. -/
theorem theorem_8_12_per_k_of_8_3 (h83 : theorem_8_3_random_statement) {Λ s : ℝ} (k : ℕ) :
    parabolicStatementI d Λ s k ∧ parabolicStatementII d Λ s k ∧
      parabolicStatementIII d Λ s k :=
  theorem_8_12_per_k_of_8_7_8_3 (theorem_8_7_of_theorem_8_3_only h83) h83 k

end QSH
