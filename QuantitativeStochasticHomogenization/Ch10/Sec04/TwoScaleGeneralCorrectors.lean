import QuantitativeStochasticHomogenization.Ch01.Sec05.CorrectorScaling
import QuantitativeStochasticHomogenization.Ch10.Sec04.TwoScaleGeneralIdentity

/-!
# The rescaled correctors for a general field

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 1.5, (1.55)–(1.56), as used in Section 10.4: the correctors are not minimizers of a
Dirichlet problem but arbitrary pairs `(φ, Dφ) ∈ H¹(□_m)` whose flux `a(e + Dφ)` is weakly
divergence free in `□_m`, for `a : GeneralCoefficientField d Λ`.

* `h1_rescaledCorrector_general`: `ε φ(·/ε) ∈ H¹(V)` with gradient `Dφ(·/ε)`, for `(φ, Dφ) ∈ H¹(□_m)`
  (the original `h1_rescaledCorrector` assumes `H¹₀(□_m)` and uses only its `H¹` part; the field
  does not occur).
* `hasWeakDivergence_rescaledCorrector_general`: the rescaled flux `a(·/ε)(e + Dφ(·/ε))` is weakly
  divergence free in `V`, from the weak divergence of the flux in `□_m` (the original takes it from
  `IsDirichletMinimizer`); the `L²` membership of the flux follows from `|a(x)ξ| ≤ Λ|ξ|`.
-/

open MeasureTheory Filter Set

noncomputable section

namespace QSH

namespace TwoScale

variable {d : ℕ} {Λ : ℝ}

/-- **The rescaled corrector is in `H¹`**: if `(φ, Dφ) ∈ H¹(□_m)` and `x ↦ x/ε` maps the
measurable set `V` of finite measure into `□_m`, then `ε φ(·/ε) ∈ H¹(V)` with gradient `Dφ(·/ε)`. -/
theorem h1_rescaledCorrector_general {m : ℕ} {φ : Vec d → ℝ} {Dφ : Vec d → Vec d}
    (hφ : H1 (triadicCube d m) φ Dφ) {ε : ℝ} (hε : 0 < ε) {V : Set (Vec d)}
    (hVm : MeasurableSet V) (hVt : volume V ≠ ⊤) (hV : ∀ x ∈ V, ε⁻¹ • x ∈ triadicCube d m) :
    MemLp (fun x => ε * φ (ε⁻¹ • x)) 2 (volume.restrict V) ∧
      (∀ i, MemLp (fun x => Dφ (ε⁻¹ • x) i) 2 (volume.restrict V)) ∧
      HasWeakGradient V (fun x => ε * φ (ε⁻¹ • x)) (fun x => Dφ (ε⁻¹ • x)) := by
  have hεi : ε⁻¹ ≠ 0 := inv_ne_zero hε.ne'
  have hV' : ∀ x ∈ V, ε⁻¹ • x + 0 ∈ triadicCube d m := fun x hx => by
    rw [add_zero]; exact hV x hx
  have hmeas : MeasurableSet (triadicCube d m) := (isOpen_triadicCube m).measurableSet
  have h1 : MemLp (fun x => φ (ε⁻¹ • x + 0)) 2 (volume.restrict V) :=
    MemLp.comp_smul_add_restrict hmeas hVm hεi 0 hV' hφ.1
  have h2 : ∀ i, MemLp (fun x => Dφ (ε⁻¹ • x + 0) i) 2 (volume.restrict V) := fun i =>
    MemLp.comp_smul_add_restrict (f := fun x => Dφ x i) hmeas hVm hεi 0 hV' (hφ.2.1.eval i)
  simp only [add_zero] at h1 h2
  have hw := hasWeakGradientOn_comp_smul_add (inv_pos.2 hε) 0 hV' hφ.2.2
  simp only [add_zero, inv_inv] at hw
  have := isFiniteMeasure_restrict.mpr hVt
  exact ⟨h1.const_mul ε, h2, hasWeakGradient_of_hasWeakGradientOn' hw
    (IntegrableOn.locallyIntegrableOn ((h1.const_mul ε).integrable one_le_two))
    fun i => IntegrableOn.locallyIntegrableOn ((h2 i).integrable one_le_two)⟩

/-- **The rescaled flux is weakly divergence free**, for a general field: if `(φ, Dφ) ∈ H¹(□_m)`,
the flux `a(e + Dφ)` is weakly divergence free in `□_m` and `x ↦ x/ε` maps `V` into `□_m`, then
`a(·/ε)(e + Dφ(·/ε))` is weakly divergence free in `V`. -/
theorem hasWeakDivergence_rescaledCorrector_general {a : GeneralCoefficientField d Λ} {m : ℕ}
    {e : Vec d} {φ : Vec d → ℝ} {Dφ : Vec d → Vec d} (hφ : H1 (triadicCube d m) φ Dφ)
    (hsol : HasWeakDivergence (triadicCube d m) (fun x => (a x).mulVec (e + Dφ x)) (fun _ => 0))
    {ε : ℝ} (hε : 0 < ε) {V : Set (Vec d)} (hVm : MeasurableSet V) (hVt : volume V ≠ ⊤)
    (hV : ∀ x ∈ V, ε⁻¹ • x ∈ triadicCube d m) :
    HasWeakDivergence V (fun x => (a (ε⁻¹ • x)).mulVec (e + Dφ (ε⁻¹ • x))) (fun _ => 0) := by
  have hεi : ε⁻¹ ≠ 0 := inv_ne_zero hε.ne'
  have hV' : ∀ x ∈ V, ε⁻¹ • x + 0 ∈ triadicCube d m := fun x hx => by
    rw [add_zero]; exact hV x hx
  have hmeas : MeasurableSet (triadicCube d m) := (isOpen_triadicCube m).measurableSet
  have : IsFiniteMeasure (volume.restrict (triadicCube d m)) :=
    isFiniteMeasure_restrict.mpr (volume_triadicCube_ne_top d m)
  have hDe : MemLp (fun x => e + Dφ x) 2 (volume.restrict (triadicCube d m)) :=
    (memLp_const e).add hφ.2.1
  have hF : ∀ i, MemLp (fun x => (a (ε⁻¹ • x + 0)).mulVec (e + Dφ (ε⁻¹ • x + 0)) i) 2
      (volume.restrict V) := fun i =>
    MemLp.comp_smul_add_restrict (f := fun x => (a x).mulVec (e + Dφ x) i) hmeas hVm hεi 0 hV'
      (memLp_generalCoefficient_mulVec_apply a hDe i)
  have := isFiniteMeasure_restrict.mpr hVt
  have h := hasWeakDivergence_comp_smul_add (inv_pos.2 hε) 0 hV' hsol fun i =>
    IntegrableOn.locallyIntegrableOn ((hF i).integrable one_le_two)
  simpa only [add_zero] using h

end TwoScale

end QSH
