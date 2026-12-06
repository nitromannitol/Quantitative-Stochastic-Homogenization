import QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch06.Sec02.MollifierConv
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67Scaling
import QuantitativeStochasticHomogenization.Ch06.Sec02.Lemma67Product
import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorLinearCombination

/-!
# The two-scale identity (6.27) of Lemma 6.7

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.2, proof of Lemma 6.7, (6.30).

For `u ∈ H¹_loc(ℝ^d)` with weak gradient `Du`, put `g_k = ζ_ε ∗ ∂_k u` (a smooth function, equal to
`∂_k (ζ_ε ∗ u)` by the mollification file). The two-scale expansion `w^ε = u + ε ∑_k g_k φ^ε_{e_k}`
has the explicit weak gradient
`∇w^ε = Du + ∑_k (g_k (∇φ_{e_k})(·/ε) + ε φ^ε_{e_k} ∇g_k)`
(`twoScaleExpansionGradient`, `hasWeakGradient_twoScaleExpansion`), and for this gradient the field
`a^ε ∇w^ε - ā Du - F^ε` of (6.28) has weak divergence `0` (`hasWeakDivergence_twoScale_explicit`).

The bookkeeping of the print is: the field is `G_i = ∑_k (g_k r_{k,i} + ∑_j ε S^ε_{e_k,ij} ∂_j g_k)`,
where `r_{k,i}` is the right side of the equation (6.6) for row `i` of the flux corrector of `e_k`
(pointwise algebra, `twoScale_pointwise_identity`); by the product rule, `G_i` is the weak
divergence of row `i` of the skew matrix field `∑_k g_k ε S^ε_{e_k}`, and a field all of whose
rows' divergences are the entries of `G` is divergence free when the matrix field is skew
(`hasWeakDivergence_zero_of_skew_rows`), since `∑_{i,j} σ_ij ∂_i ∂_j ψ = 0`.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-! ## Weak divergences: sums and skew matrix fields -/

/-- The weak divergence of a finite sum of fields is the sum of the weak divergences. -/
theorem hasWeakDivergence_finset_sum_of {ι : Type*} (s : Finset ι) {F : ι → Vec d → Vec d}
    {f : ι → Vec d → ℝ} (H : ∀ k ∈ s, HasWeakDivergence Set.univ (F k) (f k)) :
    HasWeakDivergence Set.univ (fun x => ∑ k ∈ s, F k x) (fun x => ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasWeakDivergence_zero (d := d) Set.univ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact hasWeakDivergence_add (H a (Finset.mem_insert_self a s))
      (ih fun k hk => H k (Finset.mem_insert_of_mem hk))

/-- If `M` is a skew matrix field and the rows of `M` have weak divergences `G_i`, then the field
`G = (G_i)_i` has weak divergence `0` in `ℝ^d` (the cancellation `∑_{i,j} M_ij ∂_i ∂_j ψ = 0`). -/
theorem hasWeakDivergence_zero_of_skew_rows {M : Vec d → Mat d}
    (hskew : ∀ x i j, M x i j = -M x j i) {G : Vec d → Vec d}
    (hrow : ∀ i, HasWeakDivergence Set.univ (fun x m => M x i m) (fun x => G x i)) :
    HasWeakDivergence Set.univ G (fun _ => 0) := by
  refine ⟨fun i => (hrow i).2.1, locallyIntegrableOn_zero, fun ψ hψ => ?_⟩
  have hψi : ∀ i, IsSpatialTest Set.univ (coordinateDerivative i ψ) := fun i =>
    isSpatialTest_coordinateDerivative hψ i
  have key : ∀ i, ∫ x in Set.univ, G x i * coordinateDerivative i ψ x =
      -∫ x in Set.univ, dot (fun m => M x i m) (gradient (coordinateDerivative i ψ) x) := by
    intro i
    have h := (hrow i).2.2 _ (hψi i)
    linarith
  have hdot : ∀ x, dot (G x) (gradient ψ x) = ∑ i, G x i * coordinateDerivative i ψ x :=
    fun x => rfl
  have hpt : ∀ x, ∑ i, dot (fun m => M x i m) (gradient (coordinateDerivative i ψ) x) = 0 := by
    intro x
    have h := sum_skew_mul_secondDerivative_eq_zero (σ := fun a b => M x b a)
      (fun a b => hskew x b a) hψ.1 x
    rw [Finset.sum_comm] at h
    exact h
  simp only [hdot, zero_mul, integral_zero, neg_zero]
  rw [integral_finsetSum _ fun i _ => integrableOn_mul_spatialTest (hrow i).2.1 (hψi i)]
  simp only [key]
  rw [Finset.sum_neg_distrib, neg_eq_zero]
  have hint := integral_finsetSum (μ := volume.restrict Set.univ) Finset.univ
    (f := fun i x => dot (fun m => M x i m) (gradient (coordinateDerivative i ψ) x))
    fun i _ => integrableOn_dot_gradient_spatialTest (F := fun x m => M x i m)
      (fun m => (hrow i).1 m) (hψi i)
  rw [← hint]
  simp only [hpt, integral_zero]

/-! ## The pointwise algebra -/

private theorem mulVec_unitVector_apply' (M : Mat d) (i k : Fin d) :
    (M.mulVec (unitVector k)) i = M i k := by
  simp [Matrix.mulVec, dotProduct, unitVector, Pi.single_apply]

/-- The pointwise identity behind (6.30): with `A = a^ε`, `B = ā`, `du = Du`, `g k = ∂_k (ζ_ε ∗ u)`,
`dg k = ∇ ∂_k (ζ_ε ∗ u)`, `p k = φ^ε_{e_k}`, `dp k = (∇φ_{e_k})(·/ε)`, `S k = S^ε_{e_k}`, the
`i`th component of `a^ε Dw - ā Du - F^ε` is
`∑_k (g_k r_{k,i} + ∑_j ε S^ε_{e_k,ij} ∂_j g_k)`, `r_{k,i} = (A (e_k + dp_k))_i - (B e_k)_i`. -/
theorem twoScale_pointwise_identity (A B : Mat d) (ε : ℝ) (du : Vec d) (g : Fin d → ℝ)
    (dg : Fin d → Vec d) (p : Fin d → ℝ) (dp : Fin d → Vec d) (S : Fin d → Mat d) (i : Fin d) :
    (A.mulVec (du + ∑ k, (g k • dp k + (ε * p k) • dg k)) - B.mulVec du) i -
      ((∑ j, (A i j - B i j) * (du j - g j)) +
        ε * ∑ j, ∑ k, dg k j * (-S k i j + A i j * p k)) =
    ∑ k, (g k * ((A.mulVec (unitVector k + dp k)) i - (B.mulVec (unitVector k)) i) +
      ∑ j, (ε * S k i j) * dg k j) := by
  have h1 : ∀ k, (A.mulVec (unitVector k + dp k)) i = A i k + ∑ j, A i j * dp k j := by
    intro k
    rw [Matrix.mulVec_add, Pi.add_apply, mulVec_unitVector_apply']
    rfl
  simp only [h1, mulVec_unitVector_apply']
  rw [show (∑ j, ∑ k, dg k j * (-S k i j + A i j * p k)) =
      ∑ k, ∑ j, dg k j * (-S k i j + A i j * p k) from Finset.sum_comm]
  simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, sub_mul, mul_sub,
    Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun j k => A i j * (g k * dp k j))]
  rw [Finset.sum_comm (f := fun j k => A i j * (ε * p k * dg k j))]
  have e1 : ∑ y, ∑ x, A i x * (g y * dp y x) = ∑ x, ∑ i_1, g x * (A i i_1 * dp x i_1) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∑ y, ∑ x, A i x * (ε * p y * dg y x) =
      ∑ x, ∑ i_1, ε * (dg x i_1 * (A i i_1 * p x)) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e3 : ∑ x, A i x * g x = ∑ x, g x * A i x := Finset.sum_congr rfl fun _ _ => by ring
  have e5 : ∑ x, B i x * g x = ∑ x, g x * B i x := Finset.sum_congr rfl fun _ _ => by ring
  have e4 : ∑ x, ∑ i_1, ε * (dg x i_1 * S x i i_1) = ∑ x, ∑ j, ε * S x i j * dg x j :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  linear_combination e1 + e2 + e3 - e5 + e4

/-! ## The explicit weak gradient of the two-scale expansion -/

/-- The function `ζ_ε ∗ ∂_k u` with `∂_k u = Du · k`; it equals `∂_k (ζ_ε ∗ u)` for `u ∈ H¹_loc`. -/
abbrev mollifiedPartial (ε : ℝ) (Du : Vec d → Vec d) (k : Fin d) : Vec d → ℝ :=
  mollifierConv ε (fun y => Du y k)

/-- The explicit weak gradient of `w^ε = twoScaleExpansion ε u Du φ`:
`Du + ∑_k ((ζ_ε ∗ ∂_k u) (Dφ_{e_k})(·/ε) + (ε φ^ε_{e_k}) ∇(ζ_ε ∗ ∂_k u))`. -/
def twoScaleExpansionGradient (ε : ℝ) (Du : Vec d → Vec d) (φ : Vec d → Vec d → ℝ)
    (Dφ : Vec d → Vec d → Vec d) (x : Vec d) : Vec d :=
  Du x + ∑ k : Fin d, (mollifiedPartial ε Du k x • Dφ (unitVector k) (ε⁻¹ • x) +
    (ε * rescaledCorrector ε (φ (unitVector k)) x) • gradient (mollifiedPartial ε Du k) x)

theorem contDiff_mollifiedPartial {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsH1Loc u Du) (k : Fin d) : ContDiff ℝ (⊤ : ℕ∞) (mollifiedPartial ε Du k) :=
  contDiff_mollifierConv hε (locallyIntegrableOn_univ.1 (hu.2 k).2.1)

/-- **The weak gradient of the two-scale expansion** (6.19), for `u ∈ H¹_loc(ℝ^d)`. -/
theorem hasWeakGradient_twoScaleExpansion {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsH1Loc u Du) :
    HasWeakGradient Set.univ (twoScaleExpansion ε u Du D.φ)
      (twoScaleExpansionGradient ε Du D.φ D.Dφ) := by
  have hk : ∀ k : Fin d, HasWeakGradient Set.univ
      (fun x => (ε * rescaledCorrector ε (D.φ (unitVector k)) x) * mollifiedPartial ε Du k x)
      (fun x => mollifiedPartial ε Du k x • D.Dφ (unitVector k) (ε⁻¹ • x) +
        (ε * rescaledCorrector ε (D.φ (unitVector k)) x) • gradient (mollifiedPartial ε Du k) x) :=
    fun k => (D.hasWeakGradient_mul_rescaledCorrector (euclideanNorm_unitVector k) hε).mul_smooth
      (contDiff_mollifiedPartial hε hu k)
  have hs := HasWeakGradient.finsetSum Finset.univ (fun _ => (1 : ℝ)) (fun k _ => hk k)
  have h := hasWeakGradient_add hu.2 hs
  have e1 : twoScaleExpansion ε u Du D.φ = fun x => u x + ∑ k : Fin d, 1 *
      ((ε * rescaledCorrector ε (D.φ (unitVector k)) x) * mollifiedPartial ε Du k x) := by
    funext x
    simp only [twoScaleExpansion, one_mul, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
  have e2 : twoScaleExpansionGradient ε Du D.φ D.Dφ = fun x => Du x + ∑ k : Fin d, (1 : ℝ) •
      (mollifiedPartial ε Du k x • D.Dφ (unitVector k) (ε⁻¹ • x) +
        (ε * rescaledCorrector ε (D.φ (unitVector k)) x) • gradient (mollifiedPartial ε Du k) x) := by
    funext x
    simp only [twoScaleExpansionGradient, one_smul]
  rw [e1, e2]
  exact h

/-! ## The identity (6.27) for the explicit gradient -/

/-- **The identity (6.27) of Lemma 6.7** for the explicit weak gradient of `w^ε`. -/
theorem hasWeakDivergence_twoScale_explicit {a : CoefficientField d Λ} {aBar : Mat d}
    (D : CorrectorData a aBar) {ε : ℝ} (hε : 0 < ε) {u : Vec d → ℝ} {Du : Vec d → Vec d}
    (hu : IsH1Loc u Du) :
    HasWeakDivergence Set.univ
      (fun x => (a (ε⁻¹ • x)).mulVec (twoScaleExpansionGradient ε Du D.φ D.Dφ x) -
        aBar.mulVec (Du x) - twoScaleFlux a aBar ε u Du D.φ D.S x) (fun _ => 0) := by
  have hg := contDiff_mollifiedPartial hε hu
  have hd1 : ∀ (j : Fin d) (x : Vec d), coordinateDerivative j (mollifierConv ε u) x =
      mollifiedPartial ε Du j x := fun j x =>
    congrFun (coordinateDerivative_mollifierConv_of_isH1Loc hε hu j) x
  have hd2 : ∀ (j k : Fin d) (x : Vec d),
      coordinateDerivative j (coordinateDerivative k (mollifierConv ε u)) x =
        gradient (mollifiedPartial ε Du k) x j := fun j k x =>
    congrFun (coordinateDerivative_coordinateDerivative_mollifierConv_of_hasWeakGradient hε hu.2
      j k) x
  -- the skew matrix field `M = ∑_k g_k ε S^ε_{e_k}` and the vector field `G`
  obtain ⟨M, hM⟩ : ∃ M : Vec d → Mat d, ∀ x i m, M x i m = ∑ k : Fin d,
      mollifiedPartial ε Du k x * (ε * rescaledFluxCorrector ε (D.S (unitVector k)) x i m) :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Vec d → Vec d, ∀ x i, G x i = ∑ k : Fin d,
      (mollifiedPartial ε Du k x *
        (((a (ε⁻¹ • x)).mulVec (unitVector k + D.Dφ (unitVector k) (ε⁻¹ • x))) i -
          (aBar.mulVec (unitVector k)) i) +
        ∑ j, (ε * rescaledFluxCorrector ε (D.S (unitVector k)) x i j) *
          gradient (mollifiedPartial ε Du k) x j) := ⟨_, fun _ _ => rfl⟩
  have hskewS : ∀ (k : Fin d) x i m, rescaledFluxCorrector ε (D.S (unitVector k)) x i m =
      -rescaledFluxCorrector ε (D.S (unitVector k)) x m i := by
    intro k x i m
    have hs : ∀ y, D.S (unitVector k) y m i = -D.S (unitVector k) y i m := fun y =>
      D.flux_skew (unitVector k) (euclideanNorm_unitVector k) y i m
    simp only [rescaledFluxCorrector, Matrix.of_apply, hs, mul_neg, integral_neg]
    ring
  have hskew : ∀ x i m, M x i m = -M x m i := by
    intro x i m
    simp only [hM, hskewS _ x m i, mul_neg, Finset.sum_neg_distrib, neg_neg]
  have hrow : ∀ i, HasWeakDivergence Set.univ (fun x m => M x i m) (fun x => G x i) := by
    intro i
    have h := hasWeakDivergence_finset_sum_of Finset.univ
      (F := fun k x => mollifiedPartial ε Du k x • fun m =>
        ε * rescaledFluxCorrector ε (D.S (unitVector k)) x i m)
      (f := fun k x => mollifiedPartial ε Du k x *
        (((a (ε⁻¹ • x)).mulVec (unitVector k + D.Dφ (unitVector k) (ε⁻¹ • x))) i -
          (aBar.mulVec (unitVector k)) i) +
        dot (fun m => ε * rescaledFluxCorrector ε (D.S (unitVector k)) x i m)
          (gradient (mollifiedPartial ε Du k) x))
      fun k _ => (D.hasWeakDivergence_mul_rescaledFluxCorrector_row
        (euclideanNorm_unitVector k) hε i).smul_smooth (hg k)
    have e1 : (fun x m => M x i m) = fun x => ∑ k : Fin d, mollifiedPartial ε Du k x •
        fun m => ε * rescaledFluxCorrector ε (D.S (unitVector k)) x i m := by
      funext x m
      simp [hM, Finset.sum_apply]
    have e2 : (fun x => G x i) = fun x => ∑ k : Fin d, (mollifiedPartial ε Du k x *
        (((a (ε⁻¹ • x)).mulVec (unitVector k + D.Dφ (unitVector k) (ε⁻¹ • x))) i -
          (aBar.mulVec (unitVector k)) i) +
        dot (fun m => ε * rescaledFluxCorrector ε (D.S (unitVector k)) x i m)
          (gradient (mollifiedPartial ε Du k) x)) := by
      funext x
      rw [hG]
      rfl
    rw [e1, e2]
    exact h
  have h0 := hasWeakDivergence_zero_of_skew_rows hskew hrow
  have hfield : (fun x => (a (ε⁻¹ • x)).mulVec (twoScaleExpansionGradient ε Du D.φ D.Dφ x) -
      aBar.mulVec (Du x) - twoScaleFlux a aBar ε u Du D.φ D.S x) = G := by
    funext x i
    rw [hG]
    have key := twoScale_pointwise_identity (a (ε⁻¹ • x)) aBar ε (Du x)
      (fun k => mollifiedPartial ε Du k x) (fun k => gradient (mollifiedPartial ε Du k) x)
      (fun k => rescaledCorrector ε (D.φ (unitVector k)) x)
      (fun k => D.Dφ (unitVector k) (ε⁻¹ • x))
      (fun k => rescaledFluxCorrector ε (D.S (unitVector k)) x) i
    simp only [twoScaleFlux, twoScaleExpansionGradient, hd1, hd2, Pi.sub_apply]
    exact key
  rw [hfield]
  exact h0

end QSH
