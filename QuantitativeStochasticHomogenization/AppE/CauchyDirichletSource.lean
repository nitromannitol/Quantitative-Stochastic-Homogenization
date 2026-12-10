import QuantitativeStochasticHomogenization.AppE.CauchyDirichletTrace

/-!
# The Cauchy–Dirichlet problem on `U` with a source term

Library fill (no book step): the Cauchy–Dirichlet problem `∂ₜw = ∇·(A∇w + H)` in `U × (s, T)`,
`w(·, t) ∈ H¹₀(U)`, `w(·, s) = f`, for a source `H ∈ L²((s, T) × ℝ^d)^d` (`IsSlabFlux s T H`).
The Lions pair with a source (`exists_domain_lions_pair_source`) satisfies the weak identity with
the flux `A∇u + H` (`DomainRepresentsSource.fluxIdentity`), and the chain of
`AppE/CauchyDirichletPairing.lean` … `AppE/CauchyDirichletAssembly.lean`, stated for a flux
field, gives the energy function (`exists_domain_parH1_solution_of_flux`).

* `exists_domain_parH1_solution_source`: the energy function, with the initial value in the weak
  sense and `∫ -w ∂ₜφ + (A∇w + H)·∇φ = 0` for the tests of `U × (s, T)`;
* `exists_domain_parH1_solution_source_initial`: in addition `w(·, s) = f` almost everywhere in
  `U`.

For `H = 0` these are `exists_domain_parH1_solution` and `exists_domain_parH1_solution_initial`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH.CauchyDirichlet

open PDE.Parabolic.Lions
open PDE (ParCoeffField IsParabolicCoeff)

variable {d : ℕ}

/-- **The solution of the Cauchy–Dirichlet problem on `U` with a source, as an energy function**
(library fill, no book step): for `U` open of finite measure, `f ∈ L²` and `H ∈ L²` on the slab,
there is `w ∈ H¹_par(U × [s, T])` with
* `∫ w(·, s) ψ = ∫ f ψ` for every `C¹` test `ψ` of `U`;
* `w(·, t) ∈ H¹₀(U)` with gradient `∇w(·, t)` for almost every `t ∈ [s, T]`;
* `∫ -w ∂ₜφ + (A∇w + H)·∇φ = 0` for the tests `φ` of `U × (s, T)`, that is
  `∫ -w ∂ₜφ + A∇w·∇φ = -∫ H·∇φ`. -/
theorem exists_domain_parH1_solution_source {U : Set (Vec d)} (hU : IsOpen U)
    (hUf : volume U ≠ ⊤) {lam Lam s T : ℝ} {A : ParCoeffField d} (hsT : s < T)
    (ha : IsParabolicCoeff lam Lam A univ (Icc s T)) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) {H : Vec d × ℝ → Vec d}
    (hH : IsSlabFlux s T H) :
    ∃ w : PDE.ParH1Function U (Icc s T),
      (∀ ψ : Vec d → ℝ, IsDomainTest U ψ → ∫ x, w.toFun (x, s) * ψ x = ∫ x, f x * ψ x) ∧
      (∀ᵐ t ∂(volume.restrict (Icc s T)),
        H01 U (PDE.parSlice w.toFun t) (PDE.parSlice w.grad t)) ∧
      ∀ φ : PDE.ParTestFunction U (interior (Icc s T)),
        IntegrableOn (fun z => -(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
          PDE.vecDot (PDE.matVecMul (A z) (w.grad z) + H z) (PDE.parSpaceGrad φ.toFun z))
          (U ×ˢ Icc s T) ∧
        ∫ z in U ×ˢ Icc s T, (-(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
          PDE.vecDot (PDE.matVecMul (A z) (w.grad z) + H z)
            (PDE.parSpaceGrad φ.toFun z)) = 0 := by
  obtain ⟨u, u₀, hdom, hrep⟩ := exists_domain_lions_pair_source U hsT ha f hf hH
  have hQ : IsSlabFlux s T (fun z => PDE.matVecMul (A z) (cauchyEnergyGradient u z) + H z) :=
    fun i => (isSlabFlux_energyFlux ha u i).add (hH i)
  obtain ⟨w, hgrad, h1, h2, h3⟩ :=
    exists_domain_parH1_solution_of_flux hU hUf hsT f hf u hdom hQ hrep.fluxIdentity
  refine ⟨w, h1, h2, fun φ => ?_⟩
  rw [hgrad]
  exact h3 φ

/-- **The solution with a source and its initial value** (library fill):
`exists_domain_parH1_solution_source`, with `w(·, s) = f` almost everywhere in `U`. -/
theorem exists_domain_parH1_solution_source_initial {U : Set (Vec d)} (hU : IsOpen U)
    (hUf : volume U ≠ ⊤) {lam Lam s T : ℝ} {A : ParCoeffField d} (hsT : s < T)
    (ha : IsParabolicCoeff lam Lam A univ (Icc s T)) (f : Vec d → ℝ)
    (hf : MemLp f 2 (volume : Measure (Vec d))) {H : Vec d × ℝ → Vec d}
    (hH : IsSlabFlux s T H) :
    ∃ w : PDE.ParH1Function U (Icc s T),
      (fun x => w.toFun (x, s)) =ᵐ[volume.restrict U] f ∧
      (∀ᵐ t ∂(volume.restrict (Icc s T)),
        H01 U (PDE.parSlice w.toFun t) (PDE.parSlice w.grad t)) ∧
      ∀ φ : PDE.ParTestFunction U (interior (Icc s T)),
        IntegrableOn (fun z => -(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
          PDE.vecDot (PDE.matVecMul (A z) (w.grad z) + H z) (PDE.parSpaceGrad φ.toFun z))
          (U ×ˢ Icc s T) ∧
        ∫ z in U ×ˢ Icc s T, (-(w.toFun z * PDE.parTimeDeriv φ.toFun z) +
          PDE.vecDot (PDE.matVecMul (A z) (w.grad z) + H z)
            (PDE.parSpaceGrad φ.toFun z)) = 0 := by
  obtain ⟨w, hinit, hH01, heq⟩ := exists_domain_parH1_solution_source hU hUf hsT ha f hf hH
  refine ⟨w, ?_, hH01, heq⟩
  have hs : s ∈ Icc s T := ⟨le_rfl, hsT.le⟩
  refine ae_eq_of_integral_mul_eq hU (fun K hK hKU => ?_) (fun K hK _ => ?_) hinit
  · have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact (w.sliceL2loc s hs K hK hKU).integrable (by norm_num)
  · have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    exact (hf.restrict K).integrable (by norm_num)

end QSH.CauchyDirichlet
