import QuantitativeStochasticHomogenization.Ch11.Sec01.MonotoneFluxCaccioppoli
import QuantitativeStochasticHomogenization.Ch11.Sec01.LagrangianBasic
import QuantitativeStochasticHomogenization.AppC.GlobalCaccioppoli

/-!
# The energy comparison (11.97)

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.4, proof of Theorem 11.10, Step 8, (11.97): let `u^ε` solve `-∇·D_pL(∇u^ε, ·) = 0`
in `V` with `u^ε - w ∈ H¹₀(V)`. Testing the equation with `u^ε - w` and using the monotonicity
(11.6) of the flux gives `‖∇u^ε - ∇w‖²_{L²(V)} ≤ -∫_V D_pL(∇w, ·) · (∇u^ε - ∇w)`, so
`‖∇u^ε - ∇w‖_{L²(V)}` is bounded by any constant `B` dominating the pairings of
`D_pL(∇w, ·)` with gradients of `H¹₀(V)`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

private theorem integrable_dot_of_memLp_two {V : Set (Vec d)} {P Q : Vec d → Vec d}
    (hP : MemLp P 2 (volume.restrict V)) (hQ : MemLp Q 2 (volume.restrict V)) :
    Integrable (fun x => dot (P x) (Q x)) (volume.restrict V) :=
  integrable_finsetSum _ fun i _ => (MemLp.eval hP i).integrable_mul (MemLp.eval hQ i)

/-- **The energy comparison (11.97)**: if `u^ε` solves `-∇·D_pL(∇u^ε, ·) = 0` in `V` and
`u^ε - w ∈ H¹₀(V)`, then `‖∇u^ε - ∇w‖_{L²(V)}` is at most any bound `B` of the pairings
`|∫_V D_pL(∇w, ·)·∇χ| ≤ B ‖∇χ‖_{L²(V)}`, `χ ∈ H¹₀(V)`. -/
theorem sqrt_integral_sq_sub_le_of_flux_pairing {Λ K : ℝ} (L : Lagrangian d Λ K)
    {V : Set (Vec d)} (hVt : volume V ≠ ⊤) {uε w : Vec d → ℝ} {gε gw : Vec d → Vec d}
    (hdiff : H01 V (fun x => uε x - w x) (fun x => gε x - gw x))
    (hgε : MemLp gε 2 (volume.restrict V)) (hgw : MemLp gw 2 (volume.restrict V))
    (hsol : HasWeakDivergence V (fun x => L.flux (gε x) x) (fun _ => 0))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ (χ : Vec d → ℝ) (h : Vec d → Vec d), H01 V χ h →
      |∫ x in V, dot (L.flux (gw x) x) (h x)| ≤ B * Real.sqrt (∫ x in V, euclideanSq (h x))) :
    Real.sqrt (∫ x in V, euclideanSq (gε x - gw x)) ≤ B := by
  have hfε := L.memLp_flux_comp hVt hgε
  have hfw := L.memLp_flux_comp hVt hgw
  have hh : MemLp (fun x => gε x - gw x) 2 (volume.restrict V) := hdiff.2.1
  have hzero : ∫ x in V, dot (L.flux (gε x) x) (gε x - gw x) = 0 :=
    (integral_dot_flux_h10_eq_zero (h := fun x => gε x - gw x) hdiff.1
      (fun i => MemLp.eval hdiff.2.1 i) hdiff.2.2.1 (fun i => MemLp.eval hfε i) hsol
      hdiff.toH10Function).2
  have i1 := integrable_dot_of_memLp_two hfε hh
  have i2 := integrable_dot_of_memLp_two hfw hh
  have hmono : ∫ x in V, euclideanSq (gε x - gw x) ≤
      ∫ x in V, (dot (L.flux (gε x) x) (gε x - gw x) - dot (L.flux (gw x) x) (gε x - gw x)) := by
    refine integral_mono (integrable_euclideanSq_of_memLp hh) (i1.sub i2) fun x => ?_
    have := L.euclideanSq_le_dot_flux_sub (gε x) (gw x) x
    simpa [dot, sub_mul, Finset.sum_sub_distrib] using this
  rw [integral_sub i1 i2, hzero, zero_sub] at hmono
  have hpair := hB _ _ hdiff
  set S := ∫ x in V, euclideanSq (gε x - gw x) with hS
  have hS0 : 0 ≤ S := integral_nonneg fun x => by
    unfold euclideanSq dot
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hsq : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0
  have hle : Real.sqrt S * Real.sqrt S ≤ B * Real.sqrt S :=
    by rw [hsq]; exact hmono.trans ((neg_le_abs _).trans hpair)
  rcases (Real.sqrt_nonneg S).eq_or_lt with h0 | hpos
  · rw [← h0]; exact hB0
  · exact le_of_mul_le_mul_right hle hpos

end QSH
