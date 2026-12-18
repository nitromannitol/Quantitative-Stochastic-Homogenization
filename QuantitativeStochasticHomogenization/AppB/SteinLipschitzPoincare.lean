import QuantitativeStochasticHomogenization.AppB.SteinLipschitzPolynomial
import QuantitativeStochasticHomogenization.AppB.SteinLipschitzSobolev
import QuantitativeStochasticHomogenization.AppB.TheoremB10K
import PDEFoundation.Sobolev.Inequalities.ConvexPoincare

/-!
# Higher-order L¹ Poincaré inequality modulo polynomials on cubes

Choose a polynomial making the average of each lower-order derivative
zero. Apply the existing first-order convex-domain Poincaré inequality
successively and sum over the derivative lists. This uses only the weak
Sobolev family and requires no smooth approximation on the cube.
-/

open MeasureTheory Filter Set MvPolynomial
open scoped ENNReal
noncomputable section
namespace QSH.SteinLipschitz

variable {d : ℕ} {U : Set (Vec d)}

/-- A polynomial of degree at most k simultaneously removes the averages
of every derivative of order at most k. -/
theorem exists_centered_polynomial (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hU0 : 0 < volume U) {k : ℕ} {u : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ}
    (hu : IsWkp U 1 k u g) :
    ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ k ∧
      ∀ l : List (Fin d), l.length ≤ k → PDE.MeanZeroOn U (fun x => g l x - eval x (listPderiv l P)) := by
  have hUt := hUb.measure_lt_top (μ := (volume : Measure (Vec d)))
  induction k generalizing u g with
  | zero =>
      obtain ⟨P,hP,hP'⟩ := hu.exists_polynomial_correction hU
      refine ⟨P,hP,fun l hl => ?_⟩
      rw [hP' l (Nat.eq_zero_of_le_zero hl)]
      simpa only [eval_C] using PDE.meanZeroOn_sub_integralAverage (memLp_one_iff_integrable.mp (hu.memLp l hl)) hU0 hUt
  | succ k ih =>
      obtain ⟨P,hP,hP'⟩ := hu.exists_polynomial_correction hU
      have hsub := hu.sub_eval hUb P
      obtain ⟨Q,hQ,hQ'⟩ := ih (hsub.mono_order (Nat.le_succ k))
      refine ⟨P+Q, (totalDegree_add P Q).trans (max_le hP (hQ.trans (Nat.le_succ k))), fun l hl => ?_⟩
      have he : (fun x => g l x - eval x (listPderiv l (P+Q))) =
          fun x => g l x - eval x (listPderiv l P) - eval x (listPderiv l Q) := by
        funext x
        rw [map_add, map_add]
        ring
      rw [he]
      by_cases hlt : l.length ≤ k
      · exact hQ' l hlt
      · have hlen : l.length = k+1 := by omega
        simp only [hP' l hlen, listPderiv_zero_of_degree_lt Q l (by omega), map_zero, sub_zero, eval_C]
        exact PDE.meanZeroOn_sub_integralAverage (memLp_one_iff_integrable.mp (hu.memLp l hl)) hU0 hUt

/-- Sum of the unnormalized L¹ norms of all exact-order weak derivatives. -/
def derivativeL1Sum (U : Set (Vec d)) (g : List (Fin d) → Vec d → ℝ) (j : ℕ) : ℝ≥0∞ :=
  ∑ w : Fin j → Fin d, eLpNorm (g (List.ofFn w)) 1 (volume.restrict U)

private theorem derivativeL1Sum_step (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUc : Convex ℝ U) (hU0 : 0 < volume U) {D : ℝ} (hD : 0 ≤ D)
    (hUD : PDE.HasEuclideanDiameterLE U D) {j k : ℕ} (hjk : j < k)
    {u : Vec d → ℝ} {g : List (Fin d) → Vec d → ℝ} (hu : IsWkp U 1 k u g)
    (hm : ∀ l : List (Fin d), l.length < k → PDE.MeanZeroOn U (g l)) :
    derivativeL1Sum U g j ≤ ENNReal.ofReal (2^d * D) * derivativeL1Sum U g (j+1) := by
  unfold derivativeL1Sum
  rw [← appB_sum_sum_cons_ofFn (fun l => eLpNorm (g l) 1 (volume.restrict U)), Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  let l := List.ofFn w
  have hl : l.length < k := by simpa [l] using hjk
  have h1 := hu.isW1p hl
  have h1' : IsW1p U (ENNReal.ofReal 1) (g l) (fun x i => g (i::l) x) := by
    simpa only [ENNReal.ofReal_one] using h1
  have h := PDE.meanZeroPoincare_on_boundedConvexDomain_unnormalized (p := 1) le_rfl
    (isOpenBoundedConvexDomain_of_isBounded hU hUb hUc) hUD hD hU0 hUb.measure_lt_top
    h1'.toW1pFunction (hm l hl)
  change eLpNorm (g l) (ENNReal.ofReal 1) (volume.restrict U) ≤ ENNReal.ofReal (2^d * D) *
    eLpNorm (fun x => euclideanNorm (fun i => g (i::l) x)) (ENNReal.ofReal 1) (volume.restrict U) at h
  rw [ENNReal.ofReal_one] at h
  exact h.trans (mul_le_mul_right (eLpNorm_euclideanNorm_le_sum le_rfl h1.2.1.aestronglyMeasurable) _)

/-- Iterated Poincaré estimate for a centered weak family. -/
theorem derivativeL1Sum_iterate (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUc : Convex ℝ U) (hU0 : 0 < volume U) {D : ℝ} (hD : 0 ≤ D)
    (hUD : PDE.HasEuclideanDiameterLE U D) {k : ℕ} {u : Vec d → ℝ}
    {g : List (Fin d) → Vec d → ℝ} (hu : IsWkp U 1 k u g)
    (hm : ∀ l : List (Fin d), l.length < k → PDE.MeanZeroOn U (g l)) :
    derivativeL1Sum U g 0 ≤ ENNReal.ofReal ((2^d * D)^k) * derivativeL1Sum U g k := by
  have hstep (j) (hj : j ≤ k) : derivativeL1Sum U g 0 ≤
      (ENNReal.ofReal (2^d * D))^j * derivativeL1Sum U g j := by
    induction j with
    | zero => simp
    | succ j ih =>
      refine (ih (Nat.le_of_succ_le hj)).trans ?_
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_right (derivativeL1Sum_step hU hUb hUc hU0 hD hUD (by omega) hu hm) _
  simpa only [ENNReal.ofReal_pow (by positivity : 0 ≤ (2:ℝ)^d * D)] using hstep k le_rfl

/-- Every weak W^{j,1} function on a bounded open convex set has a lower
order polynomial approximation, with the exact diameter power. -/
theorem exists_polynomial_poincare (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUc : Convex ℝ U) (hU0 : 0 < volume U) {D : ℝ} (hD : 0 ≤ D)
    (hUD : PDE.HasEuclideanDiameterLE U D) {j : ℕ} (hj : 0 < j) {u : Vec d → ℝ}
    {g : List (Fin d) → Vec d → ℝ} (hu : IsWkp U 1 j u g) :
    ∃ P : MvPolynomial (Fin d) ℝ, P.totalDegree < j ∧
      eLpNorm (fun x => u x - eval x P) 1 (volume.restrict U) ≤
        ENNReal.ofReal ((2^d * D)^j) * derivativeL1Sum U g j := by
  obtain ⟨P,hP,hm⟩ := exists_centered_polynomial hU hUb hU0 (hu.mono_order (Nat.sub_le j 1))
  have hP' : P.totalDegree < j := by omega
  refine ⟨P,hP',?_⟩
  have hr := hu.sub_eval hUb P
  have h := derivativeL1Sum_iterate hU hUb hUc hU0 hD hUD hr (fun l hl => hm l (by omega))
  have he : derivativeL1Sum U (fun l x => g l x - eval x (listPderiv l P)) j =
      derivativeL1Sum U g j := by
    unfold derivativeL1Sum
    refine Finset.sum_congr rfl fun w _ => ?_
    change eLpNorm (fun x => g (List.ofFn w) x - eval x (listPderiv (List.ofFn w) P))
      1 (volume.restrict U) = _
    rw [listPderiv_zero_of_degree_lt P (List.ofFn w) (by simpa using hP')]
    simp
  rw [he] at h
  simpa [derivativeL1Sum, hu.nil] using h

end QSH.SteinLipschitz
