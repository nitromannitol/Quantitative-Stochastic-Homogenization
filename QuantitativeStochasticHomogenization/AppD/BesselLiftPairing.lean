import QuantitativeStochasticHomogenization.AppD.LiftingCutoff

/-!
# Appendix D, the corrected (D.25): the pairing of `u ∈ W^{-α,p}` with tests

Part of the filled gap bsl (ERRATUM E-D.25, the corrected (D.25), `besselLift_statement`), piece B1.
For `u = ∑_{l ∈ S} ∂^l f_l` with `f_l ∈ L^p`, the pairing `⟨u, Ψ⟩ = distribPairing S f Ψ` with
tests without compact support is bounded in `LiftingCutoff.lean` (`exists_abs_distribPairing_le`;
conditions S1 and S2 of the route check). Here:

* `distribHeatFlowDeriv S f ν t = ∑_{l ∈ S} ∂^{l ν} Φ(t, ·) ∗ f_l`, the derivative `∂^ν` of
  `u ∗ Φ(t, ·)` in the weak form `∫ (∂^ν (u ∗ Φ(t, ·))) h = (-1)^{|ν|} ⟨u, Φ(t, ·) ∗ ∂^ν h⟩` for
  `h ∈ C_c^∞` (`integral_distribHeatFlowDeriv_mul`).
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Derivatives of the heat flow of `u` -/

/-- Defined as `∑_{l ∈ S} ∂^{l ν} Φ(t, ·) ∗ f_l` for `u = ∑_{l ∈ S} ∂^l f_l`: the derivative `∂^ν`
of `u ∗ Φ(t, ·)` in the weak form `integral_distribHeatFlowDeriv_mul`. -/
def distribHeatFlowDeriv (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ)
    (ν : List (Fin d)) (t : ℝ) (x : Vec d) : ℝ :=
  ∑ l ∈ S, kconv (heatKernelDeriv t (l ++ ν)) (f l) x

/-- At `ν = []`, the heat flow of `u`. -/
theorem distribHeatFlowDeriv_nil (S : Finset (List (Fin d))) (f : List (Fin d) → Vec d → ℝ)
    (t : ℝ) : distribHeatFlowDeriv S f [] t = distribHeatFlow S f t := by
  funext x
  simp [distribHeatFlowDeriv, distribHeatFlow]

/-- `∂^ν (u ∗ Φ(t, ·)) ∈ L^p` for `t > 0`. -/
theorem memLp_distribHeatFlowDeriv {p : ℝ} (hp : 1 < p) {S : Finset (List (Fin d))}
    {f : List (Fin d) → Vec d → ℝ} (hf : ∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume)
    (ν : List (Fin d)) {t : ℝ} (ht : 0 < t) :
    MemLp (distribHeatFlowDeriv S f ν t) (ENNReal.ofReal p) volume := by
  have h : distribHeatFlowDeriv S f ν t = ∑ l ∈ S, kconv (heatKernelDeriv t (l ++ ν)) (f l) := by
    funext x
    simp [distribHeatFlowDeriv, Finset.sum_apply]
  rw [h]
  exact memLp_finsetSum' S fun l hl => memLp_kconv_heatKernelDeriv ht hp (hf l hl) _

/-- **The pairing transfer**: `∫ ∂^ν (u ∗ Φ(t, ·)) h = (-1)^{|ν|} ⟨u, Φ(t, ·) ∗ ∂^ν h⟩` for a test
`h`. -/
theorem integral_distribHeatFlowDeriv_mul {p : ℝ} (hp : 1 < p) {S : Finset (List (Fin d))}
    {f : List (Fin d) → Vec d → ℝ} (hf : ∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume)
    (ν : List (Fin d)) {t : ℝ} (ht : 0 < t) {h : Vec d → ℝ} (hh : ContDiff ℝ ∞ h)
    (hch : HasCompactSupport h) :
    ∫ x, distribHeatFlowDeriv S f ν t x * h x =
      (-1) ^ ν.length * distribPairing S f (heatSmooth t (ν.foldr coordinateDerivative h)) := by
  have hpq : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal (p / (p - 1))) :=
    (Real.HolderConjugate.conjExponent hp).ennrealOfReal
  have hhq : MemLp h (ENNReal.ofReal (p / (p - 1))) volume :=
    hh.continuous.memLp_of_hasCompactSupport hch
  have hν := foldr_coordinateDerivative_smooth hh hch ν
  simp only [distribHeatFlowDeriv, Finset.sum_mul]
  rw [integral_finsetSum _ fun l hl =>
    ((memLp_kconv_heatKernelDeriv ht hp (hf l hl) _).integrable_mul hhq :
      Integrable (fun x => kconv (heatKernelDeriv t (l ++ ν)) (f l) x * h x))]
  unfold distribPairing
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h1 := integral_mul_heatSmooth_foldr_eq ht hp (hf l hl) hh hch (l ++ ν)
  rw [List.foldr_append, ← foldr_coordinateDerivative_heatSmooth ht hν.1 hν.2 l,
    List.length_append] at h1
  set A := ∫ y, kconv (heatKernelDeriv t (l ++ ν)) (f l) y * h y with hA
  rw [h1, pow_add]
  have hs : ∀ n : ℕ, ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := fun n => by rw [← mul_pow]; norm_num
  linear_combination (-A) * hs ν.length + (-((-1 : ℝ) ^ ν.length * (-1) ^ ν.length * A)) *
    hs l.length

end QSH
