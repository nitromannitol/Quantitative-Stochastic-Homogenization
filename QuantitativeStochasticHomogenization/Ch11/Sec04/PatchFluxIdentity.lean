import QuantitativeStochasticHomogenization.Ch11.Sec02.Minimizer
import QuantitativeStochasticHomogenization.Ch03.Sec04.CutoffTestIdentity
import QuantitativeStochasticHomogenization.Ch01.Sec04.DivCurlIdentity

/-!
# The patch identity of (11.95)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.4, proof of Theorem 11.10, Step 7, (11.95).

* `Lagrangian.IsMinimizer.integral_cutoff_mul_flux_sub_dot_eq`: for a minimizer `(v, g)` of
  `μ(Q, p)`, the flux `D_pL(g, ·)` is divergence free in `Q`, so the derivative of a test function
  `θ χ` with `θ` a smooth cutoff supported in `Q` and `χ ∈ H¹(Q)` moves onto the cutoff:
  `∫_Q θ (D_pL(g, ·) - c) · ∇χ = -∫_Q χ (D_pL(g, ·) - c) · ∇θ` for every constant vector `c`.
  The cutoff product `θ χ` lies in `H¹₀(Q)`, so it is a test function in the first variation of the
  minimizer, and the constant `c` is absorbed because gradients of `H¹₀(Q)` functions have
  zero mean.
-/

open MeasureTheory Filter

noncomputable section

namespace QSH

variable {d : ℕ}

namespace Lagrangian

/-- **The patch identity of (11.95)**: for a minimizer `(v, g)` of `μ(Q, p)`, a smooth cutoff `θ`
with compact support in `Q`, `χ ∈ H¹(Q)` and any constant vector `c`,
`∫_Q θ (D_pL(g, ·) - c) · ∇χ = -∫_Q χ (D_pL(g, ·) - c) · ∇θ`. -/
theorem IsMinimizer.integral_cutoff_mul_flux_sub_dot_eq {Λ K : ℝ} {L : Lagrangian d Λ K}
    {Q : Set (Vec d)} (hQ : PDE.IsOpenBoundedConvexDomain Q) {p : Vec d} {v : Vec d → ℝ}
    {g : Vec d → Vec d} (hv : L.IsMinimizer Q p v g) {θ : Vec d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθc : HasCompactSupport θ) (hθQ : tsupport θ ⊆ Q)
    {χ : Vec d → ℝ} {Dχ : Vec d → Vec d} (hχ : H1 Q χ Dχ) (c : Vec d) :
    ∫ x in Q, θ x * dot (L.flux (g x) x - c) (Dχ x) =
      -∫ x in Q, χ x * dot (L.flux (g x) x - c) (gradient θ x) := by
  by_cases hQ0 : volume Q = 0
  · simp [Measure.restrict_eq_zero.mpr hQ0]
  have hUt : volume Q ≠ ⊤ := (volume_lt_top_of_isBoundedDomain hQ.2.1).ne
  have hfin : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hUt
  have hg : MemLp g 2 (volume.restrict Q) := by
    have e : g = (fun x => g x - p) + fun _ => p := by funext x; simp
    rw [e]
    exact hv.1.2.1.add (memLp_const p)
  have hW : MemLp (fun x => L.flux (g x) x - c) 2 (volume.restrict Q) :=
    (L.memLp_flux_comp hUt hg).sub (memLp_const c)
  have hF := L.memLp_flux_comp hUt hg
  have hT := h01_cutoff_mul hQ hχ.1 (fun i => hχ.2.1.eval i) hχ.2.2 hθ hθc hθQ
  have h1 := hv.integral_dot_flux_eq_zero (PDE.IsBoundedDomain.isBounded hQ.2.1) hQ0 hT
  have hc : ∫ x in Q, dot (θ x • Dχ x + χ x • gradient θ x) c = 0 := by
    simp only [dot]
    rw [integral_finsetSum _ fun i _ => ((hT.2.1.eval i).integrable one_le_two).mul_const _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_mul_const, setIntegral_eq_zero_of_H01 hUt hT i, zero_mul]
  have hsub : ∫ x in Q, dot (θ x • Dχ x + χ x • gradient θ x) (L.flux (g x) x - c) = 0 := by
    have e : ∀ x, dot (θ x • Dχ x + χ x • gradient θ x) (L.flux (g x) x - c) =
        dot (θ x • Dχ x + χ x • gradient θ x) (L.flux (g x) x) -
          dot (θ x • Dχ x + χ x • gradient θ x) c := fun x => by
      simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    simp only [e]
    rw [integral_sub (integrable_dot_of_memLp_two hT.2.1 hF)
      (integrable_dot_of_memLp_two hT.2.1 (memLp_const c)), hc, sub_zero]
    exact h1
  have hθs : IsSpatialTest Q θ := ⟨hθ, hθc, hθQ⟩
  obtain ⟨C, hC⟩ := hθc.exists_bound_of_continuous hθ.continuous
  obtain ⟨C', hC'⟩ := hθs.hasCompactSupport_gradient.exists_bound_of_continuous
    hθs.continuous_gradient
  have hint1 : Integrable (fun x => θ x * dot (L.flux (g x) x - c) (Dχ x)) (volume.restrict Q) :=
    (integrable_dot_of_memLp_two hW hχ.2.1).bdd_mul hθ.continuous.aestronglyMeasurable
      (Eventually.of_forall hC)
  have hint2 : Integrable (fun x => χ x * dot (L.flux (g x) x - c) (gradient θ x))
      (volume.restrict Q) := by
    have e : (fun x => χ x * dot (L.flux (g x) x - c) (gradient θ x)) =
        fun x => ∑ i, gradient θ x i * (χ x * (L.flux (g x) x - c) i) := by
      funext x
      simp only [dot, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    refine integrable_finsetSum _ fun i _ => ?_
    refine (hχ.1.integrable_mul (hW.eval i)).bdd_mul (c := C')
      ((continuous_apply i).comp hθs.continuous_gradient).aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_le_pi_norm (gradient θ x) i).trans (hC' x))
  have e2 : ∀ x, dot (θ x • Dχ x + χ x • gradient θ x) (L.flux (g x) x - c) =
      θ x * dot (L.flux (g x) x - c) (Dχ x) + χ x * dot (L.flux (g x) x - c) (gradient θ x) :=
    fun x => by
      simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e2] at hsub
  rw [integral_add hint1 hint2] at hsub
  linarith

end Lagrangian

end QSH
