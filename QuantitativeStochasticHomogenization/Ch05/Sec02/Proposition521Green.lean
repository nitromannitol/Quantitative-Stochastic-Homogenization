import QuantitativeStochasticHomogenization.Ch05.Sec02.ConstantCoefficientGreen

/-!
# Proposition 5.21, Step 3: Green's representation at every order

Armstrong–Kuusi–Mourrat, proof of Proposition 5.21, Step 3 (AKM 13462-13470): "By Green's
representation formula, for each `k ∈ ℕ`, there exists a constant `C` depending only on `k`, `d`
and our choice for the function `χ` such that, for every `z ∈ ℝ^d \ B₃` and `t ∈ (0, 1]`,
`|∇^k(u_{x,t} − u_{y,t})(z)| ≤ C|z|^{−(d+k)} ‖χ[Φ(t, · − x) − Φ(t, · − y)]‖_{L¹}`."

The library has the orders `0`, `1`, `2` of the potential `u = constantCoefficientPotential ā f`
(`exists_abs_constantCoefficientPotential_le` and the two after it). This file gives every order,
by induction on the list `l` of coordinate directions:

* `isHomogeneousKernel_foldr`: the derivatives of a homogeneous kernel are homogeneous;
* `foldr_coordinateDerivative_constantCoefficientPotential_eq`: away from the support of `f`,
  `∂^l u(x) = Σᵢ ∫ fᵢ(y) ∂^l ∂ᵢΓ_ā(x − y) dy`;
* `exists_abs_foldr_constantCoefficientPotential_le`: `|∂^l u(x)| ≤ C |x|^{1−d−|l|} ‖f‖₁` for
  `|x| ≥ 2R` when `f` vanishes outside `{|y| ≤ R}`; with `|l| = k + 1` this is the display above
  for the `k`-th derivatives of `∇u` (the `L¹` norm being that of the difference of the two data,
  supported in `B₂`).
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH.WhiteNoise

variable {d : ℕ}

/-- The iterated coordinate derivatives of a kernel homogeneous of degree `α` are homogeneous of
degree `α − |l|`. -/
theorem isHomogeneousKernel_foldr {K : Vec d → ℝ} {α : ℝ} (hK : IsHomogeneousKernel K α)
    (l : List (Fin d)) :
    IsHomogeneousKernel (l.foldr coordinateDerivative K) (α - l.length) := by
  induction l with
  | nil => simpa using hK
  | cons k l ih =>
    have e : α - ((k :: l).length : ℝ) = α - l.length - 1 := by
      rw [List.length_cons]; push_cast; ring
    rw [e]
    exact ih.coordinateDerivative k

/-- A coordinate derivative at `x` only depends on the function near `x`. -/
theorem coordinateDerivative_congr_of_eventuallyEq {f g : Vec d → ℝ} {x : Vec d}
    (h : f =ᶠ[𝓝 x] g) (k : Fin d) : coordinateDerivative k f x = coordinateDerivative k g x := by
  simp only [coordinateDerivative, h.fderiv_eq]

section Green

variable {a : Mat d} (hd : 0 < d) (hsym : a.IsSymm)
  (ha : ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ (a.mulVec ξ))
include hd hsym ha

/-- **Green's representation at every order**: for `|x| > R` and `f` vanishing outside
`{|y| ≤ R}`, `∂^l u(x) = Σᵢ ∫ fᵢ(y) (∂^l ∂ᵢΓ_ā)(x − y) dy`. -/
theorem foldr_coordinateDerivative_constantCoefficientPotential_eq {f : Vec d → Vec d}
    (hf : Continuous f) (hfc : HasCompactSupport f) {R : ℝ}
    (hfR : ∀ y, f y ≠ 0 → euclideanNorm y ≤ R) (l : List (Fin d)) {x : Vec d}
    (hx : R < euclideanNorm x) :
    l.foldr coordinateDerivative (constantCoefficientPotential a f) x =
      kernelPotential (fun i => l.foldr coordinateDerivative (greenGradientKernel a i)) f x := by
  induction l generalizing x with
  | nil => exact constantCoefficientPotential_eq_kernelPotential hd hsym ha hf hfc hfR hx
  | cons k l ih =>
    have hev : l.foldr coordinateDerivative (constantCoefficientPotential a f) =ᶠ[𝓝 x]
        kernelPotential (fun i => l.foldr coordinateDerivative (greenGradientKernel a i)) f := by
      filter_upwards [(isOpen_lt continuous_const continuous_euclideanNorm_on_vec).mem_nhds hx]
        with x' hx' using ih hx'
    simp only [List.foldr_cons]
    rw [coordinateDerivative_congr_of_eventuallyEq hev k]
    have hα : (1 : ℝ) - d - l.length ≤ 1 := by
      have : (0 : ℝ) ≤ d + l.length := by positivity
      linarith
    exact coordinateDerivative_kernelPotential
      (fun i => isHomogeneousKernel_foldr (isHomogeneousKernel_greenGradientKernel hd hsym ha i) l)
      hα hf hfc hfR hx k

/-- **Decay of the derivatives of `u` at every order** (AKM 13462-13470, "for each `k ∈ ℕ`"):
`|∂^l u(x)| ≤ C |x|^{1−d−|l|} ‖f‖₁` for `|x| ≥ 2R` when `f` vanishes outside `{|y| ≤ R}`, with
`C = C(l, d, ā)`. -/
theorem exists_abs_foldr_constantCoefficientPotential_le (l : List (Fin d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : Vec d → Vec d, Continuous f → HasCompactSupport f →
      ∀ R : ℝ, 0 < R → (∀ y, f y ≠ 0 → euclideanNorm y ≤ R) → ∀ x : Vec d,
        2 * R ≤ euclideanNorm x →
          |l.foldr coordinateDerivative (constantCoefficientPotential a f) x| ≤
            C * euclideanNorm x ^ ((1 : ℝ) - d - l.length) * ∫ y, euclideanNorm (f y) := by
  have hα : (1 : ℝ) - d - l.length ≤ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    linarith
  obtain ⟨C, hC0, hC⟩ := exists_abs_kernelPotential_le
    (fun i => isHomogeneousKernel_foldr (isHomogeneousKernel_greenGradientKernel hd hsym ha i) l)
    hα
  refine ⟨C, hC0, fun f hf hfc R hR hfR x hx => ?_⟩
  rw [foldr_coordinateDerivative_constantCoefficientPotential_eq hd hsym ha hf hfc hfR l
    (by linarith)]
  exact hC f hf hfc R hR hfR x hx

end Green

end QSH.WhiteNoise
