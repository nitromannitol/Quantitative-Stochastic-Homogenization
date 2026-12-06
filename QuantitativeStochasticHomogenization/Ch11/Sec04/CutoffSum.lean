import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffTestIdentity
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffOpenSet
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleSteps
import QuantitativeStochasticHomogenization.Ch01.Sec05.TwoScaleIdentity
import QuantitativeStochasticHomogenization.Ch02.Sec01.DualEnergy

/-!
# Finite sums of cutoff products in `H¹₀`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.3, Theorem 11.10, Step 4: the two-scale expansion `w = u + Σₙ θₙ φₙ`, with `θₙ` smooth
cutoffs with compact support in `Qₙ ∩ V` and `φₙ ∈ H¹(Qₙ)` for bounded open convex `Qₙ`, lies in
`H¹(V)` with the product-rule gradient, and `w - u ∈ H¹₀(V)`.

* `H01.finsetSum_cutoff_mul`: the finite sum of the cutoff products is in `H¹₀(V)`.
* `H1.add_finsetSum_cutoff_mul`: the two-scale expansion is in `H¹(V)` and differs from `u` by
  an element of `H¹₀(V)`.
-/

open MeasureTheory Filter Set Metric
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## The two-scale expansion -/

/-- A finite sum of products `θₙ φₙ` of smooth cutoffs with compact support in `Qₙ ∩ V` and
`φₙ ∈ H¹(Qₙ)`, `Qₙ` bounded open convex, lies in `H¹₀(V)` with the product-rule gradient. -/
theorem H01.finsetSum_cutoff_mul {V : Set (Vec d)} (hV : IsOpen V) {ι : Type*} (S : Finset ι)
    {Q : ι → Set (Vec d)} (hQ : ∀ n ∈ S, PDE.IsOpenBoundedConvexDomain (Q n))
    {θ : ι → Vec d → ℝ} (hθ : ∀ n ∈ S, ContDiff ℝ (⊤ : ℕ∞) (θ n))
    (hθc : ∀ n ∈ S, HasCompactSupport (θ n)) (hθQ : ∀ n ∈ S, tsupport (θ n) ⊆ Q n ∩ V)
    {φ : ι → Vec d → ℝ} {Dφ : ι → Vec d → Vec d} (hφ : ∀ n ∈ S, H1 (Q n) (φ n) (Dφ n)) :
    H01 V (fun x => ∑ n ∈ S, θ n x * φ n x)
      (fun x => ∑ n ∈ S, (θ n x • Dφ n x + φ n x • gradient (θ n) x)) := by
  refine TwoScale.H01.finsetSum S fun n hn => ?_
  have h := h01_cutoff_mul (hQ n hn) (hφ n hn).1 (fun i => MemLp.eval (hφ n hn).2.1 i)
    (hφ n hn).2.2 (hθ n hn) (hθc n hn) ((hθQ n hn).trans inter_subset_left)
  refine H01.of_forall_notMem_eq_zero (hQ n hn).1 hV (hθc n hn).isCompact
    ((hθQ n hn).trans inter_subset_left) ((hθQ n hn).trans inter_subset_right) (fun x hx => ?_)
    (fun x hx => ?_) h
  · exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _
  · rw [image_eq_zero_of_notMem_tsupport hx, gradient_eq_zero_of_notMem_tsupport' hx]
    simp

/-- **The two-scale expansion is in `H¹`**: `w = u + Σₙ θₙ φₙ` lies in `H¹(V)` with the
product-rule gradient, and `w - u ∈ H¹₀(V)`. -/
theorem H1.add_finsetSum_cutoff_mul {V : Set (Vec d)} (hV : IsOpen V) {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hu : H1 V u g) {ι : Type*} (S : Finset ι)
    {Q : ι → Set (Vec d)} (hQ : ∀ n ∈ S, PDE.IsOpenBoundedConvexDomain (Q n))
    {θ : ι → Vec d → ℝ} (hθ : ∀ n ∈ S, ContDiff ℝ (⊤ : ℕ∞) (θ n))
    (hθc : ∀ n ∈ S, HasCompactSupport (θ n)) (hθQ : ∀ n ∈ S, tsupport (θ n) ⊆ Q n ∩ V)
    {φ : ι → Vec d → ℝ} {Dφ : ι → Vec d → Vec d} (hφ : ∀ n ∈ S, H1 (Q n) (φ n) (Dφ n)) :
    H1 V (fun x => u x + ∑ n ∈ S, θ n x * φ n x)
      (fun x => g x + ∑ n ∈ S, (θ n x • Dφ n x + φ n x • gradient (θ n) x)) ∧
    H01 V (fun x => (u x + ∑ n ∈ S, θ n x * φ n x) - u x)
      (fun x => (g x + ∑ n ∈ S, (θ n x • Dφ n x + φ n x • gradient (θ n) x)) - g x) := by
  have hs := H01.finsetSum_cutoff_mul hV S hQ hθ hθc hθQ hφ
  exact ⟨hu.add hs.h1, hs.congr (fun x => by ring) (fun x => by abel)⟩

end QSH
