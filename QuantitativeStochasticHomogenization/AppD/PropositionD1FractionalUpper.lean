import QuantitativeStochasticHomogenization.AppD.LaplacianLiftStatement
import QuantitativeStochasticHomogenization.AppD.HeatFlowRepresentation
import QuantitativeStochasticHomogenization.AppD.LaplacianExpansion

/-!
# Appendix D: Proposition D.1 (`α ∉ ℕ`), the second inequality of (D.2), from (D.25) corrected

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Appendix D, proof of Proposition D.1, Step 2 (AKM.txt 29967-29991), with (D.25) in the form
corrected by ERRATUM E-D.25 (lc-chk2): `u = (1 − Δ)^M F`, `‖F‖_{W^{2M−α,p}} ≤ C ‖u‖_{W^{−α,p}}`
(the named input `besselLift_statement`).

* `abs_distribHeatFlow_le_of_besselLift`: the heat flow of the lift (Filled gap d2u F1).
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace QSH

variable {d : ℕ}

/-- `K ∗ (c F) = c (K ∗ F)`. -/
theorem kconv_const_mul (K F : Vec d → ℝ) (c : ℝ) (x : Vec d) :
    kconv K (fun y => c * F y) x = c * kconv K F x := by
  rw [kconv_apply, kconv_apply, ← integral_const_mul]
  congr 1
  funext y
  ring

/-- `F ∂^l g` is integrable for `F ∈ L^p` and `g ∈ C_c^∞`. -/
theorem integrable_mul_foldr_of_memLp {p : ℝ} (hp : 1 ≤ p) {F : Vec d → ℝ}
    (hF : MemLp F (ENNReal.ofReal p) volume) {g : Vec d → ℝ} (hg : ContDiff ℝ ∞ g)
    (hcg : HasCompactSupport g) (l : List (Fin d)) :
    Integrable (fun y => F y * l.foldr coordinateDerivative g y) := by
  obtain ⟨hs, hc⟩ := foldr_coordinateDerivative_smooth hg hcg l
  have hcont := hs.continuous
  obtain ⟨C, hC⟩ := hcont.norm.bddAbove_range_of_hasCompactSupport hc.norm
  have h := integrable_mul_of_bound_of_memLp hp (hcont.integrable_of_hasCompactSupport hc) hcont
    (C := C) (fun z => by simpa [Real.norm_eq_abs] using hC ⟨z, rfl⟩) hF
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only
  ring

/-- **The heat flow of the lift.**
Filled gap (d2u F1, as d1u F2; FILL ROUTE check lc-chk2 d2u: SOUND): the print identifies
`u ∗ Φ(t, ·)` with the heat flow of the lift without proof (AKM.txt 29980-29982). With the
corrected lift of ERRATUM E-D.25, `u = (1 − Δ)^M F`, we prove
`u ∗ Φ(t, ·) = Σ_{j ≤ M} (M choose j)(−1)^j Δ^jΦ(t, ·) ∗ F`: `Δ^j` is expanded into words
`∂_{w₁}∂_{w₁}⋯∂_{w_j}∂_{w_j}` (`iterLaplacian_eq_sum`), and the pairing with `Φ(t, x − ·)` is
extended from `C_c^∞` by cutoffs (`distribHeatFlow_eq_of_representation`). Stated as the bound
`|u ∗ Φ(t, ·)| ≤ Σ_{j ≤ M} (M choose j) Σ_{|w| = j} |∂_{ww}Φ(t, ·) ∗ F|` used below. -/
theorem abs_distribHeatFlow_le_of_besselLift {p : ℝ} (hp : 1 < p) {S : Finset (List (Fin d))}
    {f : List (Fin d) → Vec d → ℝ} (hf : ∀ l ∈ S, MemLp (f l) (ENNReal.ofReal p) volume)
    (M : ℕ) {F : Vec d → ℝ} (hF : MemLp F (ENNReal.ofReal p) volume)
    (hlift : ∀ g : Vec d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      ∫ x, F x * ∑ j ∈ Finset.range (M + 1),
          (M.choose j : ℝ) * (-1) ^ j * iterLaplacian j g x =
        distribPairing S f g)
    {t : ℝ} (ht : 0 < t) (x : Vec d) :
    |distribHeatFlow S f t x| ≤ ∑ j ∈ Finset.range (M + 1), (M.choose j : ℝ) *
      ∑ w : Fin j → Fin d, |kconv (heatKernelDeriv t (doubledList w)) F x| := by
  set ι := Σ j : Fin (M + 1), (Fin j → Fin d)
  set e := Fintype.equivFin ι
  set c : ℕ → ℝ := fun j => (M.choose j : ℝ) * (-1) ^ j with hc
  set ℓ : Fin (Fintype.card ι) → List (Fin d) := fun i => doubledList (e.symm i).2
  set Fi : Fin (Fintype.card ι) → Vec d → ℝ := fun i y => c (e.symm i).1 * F y
  have hFi : ∀ i, MemLp (Fi i) (ENNReal.ofReal p) volume := fun i => hF.const_mul _
  have hrep : ∀ g : Vec d → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      distribPairing S f g = ∑ i, ∫ y, Fi i y * (ℓ i).foldr coordinateDerivative g y := by
    intro g hg hcg
    have hint : ∀ (j : ℕ) (w : Fin j → Fin d), Integrable fun y =>
        c j * F y * (doubledList w).foldr coordinateDerivative g y := fun j w => by
      simp_rw [mul_assoc]
      exact (integrable_mul_foldr_of_memLp hp.le hF hg hcg _).const_mul _
    rw [← hlift g hg hcg]
    have hpt : ∀ y, F y * ∑ j ∈ Finset.range (M + 1),
          (M.choose j : ℝ) * (-1) ^ j * iterLaplacian j g y =
        ∑ j : Fin (M + 1), ∑ w : Fin j → Fin d,
          c j * F y * (doubledList w).foldr coordinateDerivative g y := by
      intro y
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [iterLaplacian_eq_sum hg, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hc]
      ring
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun (j : Fin (M + 1)) _ =>
      integrable_finsetSum Finset.univ fun w _ => hint (j : ℕ) w]
    refine (Finset.sum_congr rfl fun (j : Fin (M + 1)) _ =>
      integral_finsetSum Finset.univ fun w _ => hint (j : ℕ) w).trans ?_
    rw [← Fintype.sum_sigma (fun σ : ι =>
      ∫ y, c σ.1 * F y * (doubledList σ.2).foldr coordinateDerivative g y)]
    exact (e.symm.sum_comp _).symm
  refine (abs_distribHeatFlow_le_of_representation hp hf ℓ hFi hrep ht x).trans (le_of_eq ?_)
  have hterm : ∀ σ : ι, |kconv (heatKernelDeriv t (doubledList σ.2)) (fun y => c σ.1 * F y) x| =
      (M.choose σ.1 : ℝ) * |kconv (heatKernelDeriv t (doubledList σ.2)) F x| := by
    intro σ
    rw [kconv_const_mul, abs_mul, hc]
    simp [abs_mul]
  calc ∑ i, |kconv (heatKernelDeriv t (ℓ i)) (Fi i) x|
      = ∑ σ : ι, |kconv (heatKernelDeriv t (doubledList σ.2)) (fun y => c σ.1 * F y) x| :=
        e.symm.sum_comp (fun σ : ι =>
          |kconv (heatKernelDeriv t (doubledList σ.2)) (fun y => c σ.1 * F y) x|)
    _ = ∑ j : Fin (M + 1), (M.choose j : ℝ) *
          ∑ w : Fin j → Fin d, |kconv (heatKernelDeriv t (doubledList w)) F x| := by
        simp_rw [hterm]
        rw [Fintype.sum_sigma]
        simp_rw [Finset.mul_sum]
    _ = _ := Fin.sum_univ_eq_sum_range (fun j => (M.choose j : ℝ) *
          ∑ w : Fin j → Fin d, |kconv (heatKernelDeriv t (doubledList w)) F x|) (M + 1)

end QSH
