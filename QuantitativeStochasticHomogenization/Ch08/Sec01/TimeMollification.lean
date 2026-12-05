import QuantitativeStochasticHomogenization.Ch08.Sec01.Lemma81

/-!
# Backward time mollification and weak time derivatives

Definitions used for Lemma 8.2 of Armstrong–Kuusi–Mourrat (the `L²` gradient estimate in time
slices). The book's proof uses that the time derivative of a solution is again in `H¹_par`, which
it obtains from difference quotients in time; here the same is obtained from a backward
mollification in time:

* `timeMollify κ f`, the backward convolution in time `(κ ⋆ₜ f)(x, t) = ∫ κ(s) f(x, t - s) ds`,
  and `timeMollifyVec`, its componentwise version for vector fields;
* `IsTimeMollifier ρ₀`: `ρ₀` is of class `C²`, nonnegative, supported in `[0, 1]`, of integral one;
  `timeMollifierScale ρ₀ ε` is the kernel `ε⁻¹ ρ₀(s / ε)`;
* `IsWeakTimeDerivative U I u v`: `v` is the weak time derivative of `u` in `U × I`.
-/

open MeasureTheory Set

noncomputable section

namespace QSH

variable {d : ℕ}

/-- The backward convolution in time `(κ ⋆ₜ f)(x, t) = ∫ κ(s) f(x, t - s) ds` of a space-time
function. For a kernel supported in `[0, ε]` it only uses times in `[t - ε, t]`. -/
def timeMollify (κ : ℝ → ℝ) (f : Vec d × ℝ → ℝ) : Vec d × ℝ → ℝ :=
  fun z => ∫ s, κ s * f (z.1, z.2 - s)

/-- The backward convolution in time of a vector field, componentwise. -/
def timeMollifyVec (κ : ℝ → ℝ) (G : Vec d × ℝ → Vec d) : Vec d × ℝ → Vec d :=
  fun z i => timeMollify κ (fun w => G w i) z

/-- `v` is the weak time derivative of `u` in `U × I`: `∫ v ψ = -∫ u ∂ₜψ` for every `C¹` test
function `ψ` with compact support in `U × (I₋, I₊)`. -/
def IsWeakTimeDerivative (U : Set (Vec d)) (I : Set ℝ) (u v : PDE.ParH1Function U I) : Prop :=
  ∀ ψ : PDE.ParTestFunction U (interior I),
    ∫ z in U ×ˢ I, v.toFun z * ψ.toFun z =
      -∫ z in U ×ˢ I, u.toFun z * PDE.parTimeDeriv ψ.toFun z

/-- A smooth nonnegative time kernel of integral one, supported in `[0, 1]`. -/
def IsTimeMollifier (ρ₀ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 ρ₀ ∧ (∀ s, 0 ≤ ρ₀ s) ∧ tsupport ρ₀ ⊆ Icc 0 1 ∧ ∫ s, ρ₀ s = 1

/-- The kernel `ε⁻¹ ρ₀(s / ε)` of integral one supported in `[0, ε]`. -/
def timeMollifierScale (ρ₀ : ℝ → ℝ) (ε : ℝ) : ℝ → ℝ :=
  fun s => ε⁻¹ * ρ₀ (s / ε)

end QSH
