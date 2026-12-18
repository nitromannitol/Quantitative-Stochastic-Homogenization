import QuantitativeStochasticHomogenization.AppB.KadlecIdentitySign
import QuantitativeStochasticHomogenization.AppB.KadlecInequality
import QuantitativeStochasticHomogenization.AppB.PropositionB18Convex

/-!
# Kadlec's inequality on smooth convex domains from the density statement

Armstrong–Kuusi–Mourrat, Appendix B, Proposition B.18 on convex domains (p. 471, which
cite Grisvard 3.1.2.1). The sign of Kadlec's identity and the approximation argument of `AppB/KadlecInequality.lean` are
put together:

* `kadlecIdentitySign_of_isSmoothConvexDomain`: the sign of Kadlec's identity
  (`integral_sum_sq_hess_le_of_isSmoothConvexDomain`) is the hypothesis `KadlecIdentitySign U` of
  `kadlec_inequality_of_identitySign`.
* `H01.isW01p_two`: the class `H01` of the book's (1.7) is contained in `W^{1,2}_0`
  (`IsW01p U 2`), the class of `kadlec_inequality_of_identitySign`.
* `kadlecInequality_of_hasKadlecApproximation`: on a bounded smooth convex domain, the density
  statement `HasKadlecApproximation U` gives the hypothesis `KadlecInequality U` of
  `proposition_B_18_of_kadlec`.
* `proposition_B_18_of_hasKadlecApproximation`: Proposition B.18 once the density statement holds
  on bounded smooth convex domains.

Filled gap (p. 471 cite the result without proof).
-/

open MeasureTheory Filter
open scoped ENNReal Topology

noncomputable section

namespace QSH

variable {d : ℕ}

/-- **The sign of Kadlec's identity** in the form of the hypothesis `KadlecIdentitySign U` of
`kadlec_inequality_of_identitySign`. -/
theorem kadlecIdentitySign_of_isSmoothConvexDomain {U : Set (Vec d)}
    (hU : IsSmoothConvexDomain U) (hb : Bornology.IsBounded U) : KadlecIdentitySign U :=
  fun _ hφ _ => integral_sum_sq_hess_le_of_isSmoothConvexDomain hU hb hφ.1 hφ.2

private theorem tendsto_of_tendsto_sq_kb {a : ℕ → ℝ≥0∞}
    (h : Tendsto (fun n => a n ^ 2) atTop (𝓝 0)) : Tendsto a atTop (𝓝 0) := by
  have hc : Continuous fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ) := ENNReal.continuous_rpow_const
  have h1 := (hc.tendsto 0).comp h
  have e : ∀ n, (a n ^ 2) ^ (1 / 2 : ℝ) = a n := fun n => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simp only [Function.comp_def, e, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    at h1
  exact h1

private theorem tendsto_eLpNorm_of_tendsto_integral_sq_kb {μ : Measure (Vec d)}
    {f : ℕ → Vec d → ℝ} (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_sq_kb ?_
  simp only [eLpNorm_two_sq_eq_ofReal_integral_kad (hf _)]
  simpa using ENNReal.tendsto_ofReal h

/-- **`H¹₀` in the sense of (1.7) is contained in `W^{1,2}_0`**: the approximation in the
integrals of the squares is an approximation in the norm (B.1). -/
theorem H01.isW01p_two {U : Set (Vec d)} {u : Vec d → ℝ} {g : Vec d → Vec d} (h : H01 U u g) :
    IsW01p U 2 u g := by
  obtain ⟨hu, hg, hw, v, hv, hv0, hv1⟩ := h
  refine ⟨⟨hu, hg, hw⟩, v, hv, ?_⟩
  have hvm : ∀ n, MemLp (v n) 2 (volume.restrict U) := fun n =>
    ((hv n).1.continuous.memLp_of_hasCompactSupport (hv n).2.1).restrict U
  have hDvm : ∀ n k, MemLp (fun x => gradient (v n) x k) 2 (volume.restrict U) := fun n k =>
    ((contDiff_top_coordinateDerivative (hv n).1 k).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.coordinateDerivative (hv n).2.1 k)).restrict U
  have h0 : Tendsto (fun n => eLpNorm (fun x => v n x - u x) 2 (volume.restrict U)) atTop
      (𝓝 0) :=
    tendsto_eLpNorm_of_tendsto_integral_sq_kb (fun n => (hvm n).sub hu) hv0
  have hk : ∀ k, Tendsto (fun n => eLpNorm (fun x => (gradient (v n) x - g x) k) 2
      (volume.restrict U)) atTop (𝓝 0) := by
    intro k
    have hm : ∀ n, MemLp (fun x => (gradient (v n) x - g x) k) 2 (volume.restrict U) :=
      fun n => (hDvm n k).sub (hg.eval k)
    refine tendsto_eLpNorm_of_tendsto_integral_sq_kb hm ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv1
      (fun n => integral_nonneg fun x => sq_nonneg _) fun n => ?_
    have hall : ∀ j, Integrable (fun x => (gradient (v n) x - g x) j ^ 2) (volume.restrict U) :=
      fun j => ((hDvm n j).sub (hg.eval j)).integrable_sq
    refine integral_mono (hall k) ?_ fun x => ?_
    · have e : (fun x => euclideanSq (gradient (v n) x - g x)) =
          fun x => ∑ j, (gradient (v n) x - g x) j ^ 2 := by
        funext x
        simp only [euclideanSq, dot, sq]
      rw [e]
      exact integrable_finsetSum _ fun j _ => hall j
    · show (gradient (v n) x - g x) k ^ 2 ≤ euclideanSq (gradient (v n) x - g x)
      simp only [euclideanSq, dot, ← sq]
      exact Finset.single_le_sum (f := fun j => (gradient (v n) x - g x) j ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ k)
  have hsum := h0.add (tendsto_finsetSum Finset.univ fun k _ => hk k)
  simp only [add_zero, Finset.sum_const_zero] at hsum
  exact hsum

/-- The `eLpNorm` form of Kadlec's inequality gives its integral form. -/
theorem integral_le_of_kadlecHessL2Sq_le {U : Set (Vec d)} {D2 : Fin d → Vec d → Vec d}
    (hD2 : ∀ k j, MemLp (fun x => D2 k x j) 2 (volume.restrict U))
    (h : kadlecHessL2Sq U D2 ≤ kadlecLapL2Sq U D2) :
    ∫ x in U, ∑ k, ∑ j, D2 k x j ^ 2 ≤ ∫ x in U, (∑ k, D2 k x k) ^ 2 := by
  have hΔ : MemLp (fun x => ∑ k : Fin d, D2 k x k) 2 (volume.restrict U) :=
    memLp_finsetSum _ fun k _ => hD2 k k
  have hint : ∀ k j, Integrable (fun x => D2 k x j ^ 2) (volume.restrict U) :=
    fun k j => (hD2 k j).integrable_sq
  have e : ∑ k : Fin d, ∑ j : Fin d, ENNReal.ofReal (∫ x in U, D2 k x j ^ 2) =
      ENNReal.ofReal (∫ x in U, ∑ k, ∑ j, D2 k x j ^ 2) := by
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hint k j,
      ENNReal.ofReal_sum_of_nonneg fun k _ =>
        integral_nonneg fun x => Finset.sum_nonneg fun j _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun j _ => hint k j,
      ENNReal.ofReal_sum_of_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _]
  unfold kadlecHessL2Sq kadlecLapL2Sq at h
  simp only [eLpNorm_two_sq_eq_ofReal_integral_kad (hD2 _ _),
    eLpNorm_two_sq_eq_ofReal_integral_kad hΔ] at h
  rw [e] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => sq_nonneg _)).1 h

/-- **Kadlec's inequality on a bounded smooth convex domain from the density statement**: the
hypothesis `KadlecInequality U` of `proposition_B_18_of_kadlec`. The sign of the identity is
`kadlecIdentitySign_of_isSmoothConvexDomain`; the passage to the limit is
`kadlec_inequality_of_identitySign`. -/
theorem kadlecInequality_of_hasKadlecApproximation {U : Set (Vec d)}
    (hU : IsSmoothConvexDomain U) (hb : Bornology.IsBounded U) (hA : HasKadlecApproximation U) :
    KadlecInequality U := fun _ _ _ hu0 hu =>
  integral_le_of_kadlecHessL2Sq_le (fun k j => (hu.2 k).2.1.eval j)
    (kadlec_inequality_of_identitySign (kadlecIdentitySign_of_isSmoothConvexDomain hU hb) hA
      hu0.isW01p_two hu)

/-- **Proposition B.18 from the density statement** on bounded smooth convex domains. -/
theorem proposition_B_18_of_hasKadlecApproximation
    (hA : ∀ (d : ℕ) (W : Set (Vec d)), IsSmoothConvexDomain W → Bornology.IsBounded W →
      HasKadlecApproximation W) :
    proposition_B_18_statement :=
  proposition_B_18_of_kadlec fun d W hW hb =>
    kadlecInequality_of_hasKadlecApproximation hW hb (hA d W hW hb)

end QSH
