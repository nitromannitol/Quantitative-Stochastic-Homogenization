import QuantitativeStochasticHomogenization.Ch03.Sec03.CorrectedAffine
import QuantitativeStochasticHomogenization.Ch03.Sec04.GaussianTestExtension
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakLocalization
import QuantitativeStochasticHomogenization.Ch03.Sec04.SpatialWeakProduct
import QuantitativeStochasticHomogenization.Ch01.Sec04.DivCurlBounds
import QuantitativeStochasticHomogenization.Ch06.Sec01.HeatHessianSmoothL2

/-!
# Product rules for the two-scale identity of Lemma 6.7

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.2, proof of Lemma 6.7, the computation (6.30). The identity (6.27) is proved
by differentiating the product of a flux corrector (or corrector) with a smooth factor
`∂_k (ζ_ε ∗ u)`, which is smooth but in general not bounded and not compactly supported. This
file proves the weak product rules in `ℝ^d` with exactly that hypothesis on the smooth factor `h`
(`ContDiff ℝ ⊤ h`, no growth condition):

* `HasWeakGradient.mul_smooth`: `∇(φ h) = h ∇φ + φ ∇h` weakly, for `φ` with a weak gradient;
* `HasWeakDivergence.smul_smooth`: `∇ · (h F) = h f + F · ∇h` weakly, if `∇ · F = f` weakly;
* `hasWeakDivergence_skew_mul_gradient`: for a skew-symmetric matrix field `σ` whose entries have
  weak gradients and a smooth `v`, the field `(∑_j σ_ij ∂_j v)_i` has weak divergence
  `∑_{i,j} (∂_i σ_ij) ∂_j v`; the second-derivative term `∑_{i,j} σ_ij ∂_i ∂_j v` cancels by
  skew-symmetry.

The weak statements only use that a smooth function times a test function is a test function
(`isSpatialTest_smooth_mul`), and that a locally integrable function times a continuous one is
locally integrable (`locallyIntegrableOn_univ_mul_continuous`).
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ}

/-! ## Local integrability and test functions -/

/-- A locally integrable function times a continuous one is locally integrable on `ℝ^d`. -/
theorem locallyIntegrableOn_univ_mul_continuous {f h : Vec d → ℝ}
    (hf : LocallyIntegrableOn f Set.univ volume) (hh : Continuous h) :
    LocallyIntegrableOn (fun x => f x * h x) Set.univ volume := by
  rw [locallyIntegrableOn_univ] at hf ⊢
  intro x
  exact ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos,
    ((hf.integrableOn_isCompact (isCompact_closedBall x 1)).mul_continuousOn
      hh.continuousOn (isCompact_closedBall x 1))⟩

/-- A continuous function times a locally integrable one is locally integrable on `ℝ^d`. -/
theorem locallyIntegrableOn_univ_continuous_mul {f h : Vec d → ℝ}
    (hf : LocallyIntegrableOn f Set.univ volume) (hh : Continuous h) :
    LocallyIntegrableOn (fun x => h x * f x) Set.univ volume := by
  simpa only [mul_comm] using locallyIntegrableOn_univ_mul_continuous hf hh

/-- A finite sum of locally integrable functions on `ℝ^d` is locally integrable. -/
theorem locallyIntegrableOn_univ_finset_sum {ι : Type*} (s : Finset ι) {f : ι → Vec d → ℝ}
    (hf : ∀ i ∈ s, LocallyIntegrableOn (f i) Set.univ volume) :
    LocallyIntegrableOn (fun x => ∑ i ∈ s, f i x) Set.univ volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using locallyIntegrableOn_zero
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- A smooth function times a test function is a test function. -/
theorem isSpatialTest_smooth_mul {U : Set (Vec d)} {ψ h : Vec d → ℝ}
    (hψ : IsSpatialTest U ψ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    IsSpatialTest U (fun x => h x * ψ x) :=
  ⟨hh.mul hψ.1, hψ.2.1.mul_left, (tsupport_mul_subset_right (f := h)).trans hψ.2.2⟩

/-- `∫ F · ∇ψ` is integrable on `ℝ^d` for a test function `ψ` and `F` with locally integrable
components. -/
theorem integrableOn_dot_gradient_spatialTest {F : Vec d → Vec d}
    (hF : ∀ i, LocallyIntegrableOn (fun x => F x i) Set.univ volume) {ψ : Vec d → ℝ}
    (hψ : IsSpatialTest Set.univ ψ) :
    IntegrableOn (fun x => dot (F x) (gradient ψ x)) Set.univ volume := by
  show IntegrableOn (fun x => ∑ i, F x i * coordinateDerivative i ψ x) Set.univ volume
  exact integrable_finsetSum _ fun i _ =>
    integrableOn_mul_spatialTest (hF i) (isSpatialTest_coordinateDerivative hψ i)

/-- The coordinate derivative of the product of two smooth functions. -/
theorem coordinateDerivative_smooth_mul_smooth {h ψ : Vec d → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (i : Fin d) (x : Vec d) :
    coordinateDerivative i (fun y => h y * ψ y) x =
      h x * coordinateDerivative i ψ x + ψ x * coordinateDerivative i h x :=
  coordinateDerivative_mul' (hh.differentiable (by simp)) (hψ.differentiable (by simp)) i x

/-! ## The product rules -/

/-- **Weak partial derivative of a product with a smooth function.** If `∂_i f = g` weakly in
`ℝ^d` and `h` is smooth, then `∂_i (f h) = h g + f ∂_i h` weakly. No growth condition on `h`. -/
theorem hasWeakPartialDerivative_mul_smooth {i : Fin d} {f g h : Vec d → ℝ}
    (hfg : HasWeakPartialDerivative Set.univ i f g) (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    HasWeakPartialDerivative Set.univ i (fun x => f x * h x)
      (fun x => h x * g x + f x * coordinateDerivative i h x) := by
  have hdh : ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative i h) := contDiff_coordinateDerivative_top hh i
  refine ⟨locallyIntegrableOn_univ_mul_continuous hfg.1 hh.continuous,
    (locallyIntegrableOn_univ_continuous_mul hfg.2.1 hh.continuous).add
      (locallyIntegrableOn_univ_mul_continuous hfg.1 hdh.continuous), ?_⟩
  intro ψ hψ
  have hχ := isSpatialTest_smooth_mul hψ hh
  have hθ := isSpatialTest_smooth_mul hψ hdh
  have hdχ := isSpatialTest_coordinateDerivative hχ i
  have key : ∫ x in Set.univ, f x * coordinateDerivative i (fun y => h y * ψ y) x =
      -∫ x in Set.univ, g x * (h x * ψ x) := hfg.2.2 _ hχ
  have I1 : IntegrableOn (fun x => f x * coordinateDerivative i (fun y => h y * ψ y) x)
      Set.univ volume := integrableOn_mul_spatialTest hfg.1 hdχ
  have I2 : IntegrableOn (fun x => f x * (coordinateDerivative i h x * ψ x)) Set.univ volume :=
    integrableOn_mul_spatialTest hfg.1 hθ
  have I3 : IntegrableOn (fun x => g x * (h x * ψ x)) Set.univ volume :=
    integrableOn_mul_spatialTest hfg.2.1 hχ
  have e1 : ∀ x, f x * h x * coordinateDerivative i ψ x =
      f x * coordinateDerivative i (fun y => h y * ψ y) x -
        f x * (coordinateDerivative i h x * ψ x) := by
    intro x
    rw [coordinateDerivative_smooth_mul_smooth hh hψ.1 i x]
    ring
  have e2 : ∀ x, (h x * g x + f x * coordinateDerivative i h x) * ψ x =
      g x * (h x * ψ x) + f x * (coordinateDerivative i h x * ψ x) := fun x => by ring
  simp_rw [e1, e2]
  rw [integral_sub I1 I2, integral_add I3 I2, key]
  ring

/-- **Product rule for weak gradients.** If `∇φ = Dφ` weakly in `ℝ^d` and `h` is smooth, then
`∇(φ h) = h Dφ + φ ∇h` weakly. No growth condition on `h`. -/
theorem HasWeakGradient.mul_smooth {φ h : Vec d → ℝ} {Dφ : Vec d → Vec d}
    (hφ : HasWeakGradient Set.univ φ Dφ) (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    HasWeakGradient Set.univ (fun x => φ x * h x) (fun x => h x • Dφ x + φ x • gradient h x) :=
  fun i => hasWeakPartialDerivative_mul_smooth (hφ i) hh

/-- **Product rule for weak divergences.** If `∇ · F = f` weakly in `ℝ^d` and `h` is smooth, then
`∇ · (h F) = h f + F · ∇h` weakly. No growth condition on `h`. -/
theorem HasWeakDivergence.smul_smooth {F : Vec d → Vec d} {f h : Vec d → ℝ}
    (H : HasWeakDivergence Set.univ F f) (hh : ContDiff ℝ (⊤ : ℕ∞) h) :
    HasWeakDivergence Set.univ (fun x => h x • F x)
      (fun x => h x * f x + dot (F x) (gradient h x)) := by
  have hdh : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative i h) := fun i =>
    contDiff_coordinateDerivative_top hh i
  refine ⟨fun i => locallyIntegrableOn_univ_continuous_mul (H.1 i) hh.continuous,
    (locallyIntegrableOn_univ_continuous_mul H.2.1 hh.continuous).add
      (locallyIntegrableOn_univ_finset_sum Finset.univ fun i _ =>
        locallyIntegrableOn_univ_mul_continuous (H.1 i) (hdh i).continuous), ?_⟩
  intro ψ hψ
  have hχ := isSpatialTest_smooth_mul hψ hh
  have key : ∫ x in Set.univ, dot (F x) (gradient (fun y => h y * ψ y) x) =
      -∫ x in Set.univ, f x * (h x * ψ x) := H.2.2 _ hχ
  have IA := integrableOn_dot_gradient_spatialTest H.1 hχ
  have IB : IntegrableOn (fun x => ∑ i, F x i * (coordinateDerivative i h x * ψ x))
      Set.univ volume :=
    integrable_finsetSum _ fun i _ =>
      integrableOn_mul_spatialTest (H.1 i) (isSpatialTest_smooth_mul hψ (hdh i))
  have IC : IntegrableOn (fun x => f x * (h x * ψ x)) Set.univ volume :=
    integrableOn_mul_spatialTest H.2.1 hχ
  have e1 : ∀ x, dot (h x • F x) (gradient ψ x) =
      dot (F x) (gradient (fun y => h y * ψ y) x) -
        ∑ i, F x i * (coordinateDerivative i h x * ψ x) := by
    intro x
    simp only [dot, gradient, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coordinateDerivative_smooth_mul_smooth hh hψ.1 i x]
    ring
  have e2 : ∀ x, (h x * f x + dot (F x) (gradient h x)) * ψ x =
      f x * (h x * ψ x) + ∑ i, F x i * (coordinateDerivative i h x * ψ x) := by
    intro x
    simp only [dot, gradient, add_mul, Finset.sum_mul]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun i _ => by ring)
  simp_rw [e1, e2]
  rw [integral_sub IA IB, integral_add IC IB, key]
  ring

/-! ## The skew-symmetric cancellation -/

/-- The cancellation `∑_{i,j} σ_ij ∂_i ∂_j v = 0` for a skew-symmetric `σ` and smooth `v`. -/
theorem sum_skew_mul_secondDerivative_eq_zero {σ : Mat d} (hskew : ∀ i j, σ i j = -σ j i)
    {v : Vec d → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) (x : Vec d) :
    ∑ i, ∑ j, σ i j * coordinateDerivative i (coordinateDerivative j v) x = 0 := by
  have h1 : ∑ i, ∑ j, σ i j * coordinateDerivative i (coordinateDerivative j v) x =
      ∑ i, ∑ j, σ j i * coordinateDerivative j (coordinateDerivative i v) x :=
    Finset.sum_comm
  have h2 : ∑ i, ∑ j, σ j i * coordinateDerivative j (coordinateDerivative i v) x =
      -∑ i, ∑ j, σ i j * coordinateDerivative i (coordinateDerivative j v) x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hskew j i, congrFun (coordinateDerivative_comm_of_contDiff hv j i) x]
    ring
  linarith

/-- **The skew cancellation of (6.30).** Let `σ` be a skew-symmetric matrix field whose entries
`σ_ij` have weak gradients `Dσ_ij` in `ℝ^d` and let `v` be smooth. Then the field
`x ↦ (∑_j σ_ij ∂_j v)_i` has weak divergence `∑_{i,j} (∂_i σ_ij) ∂_j v`: the second-derivative term
`∑_{i,j} σ_ij ∂_i ∂_j v` cancels by skew-symmetry. -/
theorem hasWeakDivergence_skew_mul_gradient {σ : Vec d → Mat d} {Dσ : Fin d → Fin d → Vec d → Vec d}
    (hσ : ∀ i j, HasWeakGradient Set.univ (fun x => σ x i j) (Dσ i j))
    (hskew : ∀ x i j, σ x i j = -σ x j i) {v : Vec d → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    HasWeakDivergence Set.univ (fun x i => ∑ j, σ x i j * coordinateDerivative j v x)
      (fun x => ∑ i, ∑ j, Dσ i j x i * coordinateDerivative j v x) := by
  have hdv : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (coordinateDerivative j v) := fun j =>
    contDiff_coordinateDerivative_top hv j
  have Q : ∀ i, HasWeakPartialDerivative Set.univ i
      (fun x => ∑ j, σ x i j * coordinateDerivative j v x)
      (fun x => ∑ j, (coordinateDerivative j v x * Dσ i j x i +
        σ x i j * coordinateDerivative i (coordinateDerivative j v) x)) := fun i =>
    hasWeakPartialDerivative_finset_sum Finset.univ
      (f := fun j x => σ x i j * coordinateDerivative j v x)
      (g := fun j x => coordinateDerivative j v x * Dσ i j x i +
        σ x i j * coordinateDerivative i (coordinateDerivative j v) x)
      fun j _ => hasWeakPartialDerivative_mul_smooth (hσ i j i) (hdv j)
  have hsum : ∀ x, ∑ i, ∑ j, (coordinateDerivative j v x * Dσ i j x i +
      σ x i j * coordinateDerivative i (coordinateDerivative j v) x) =
      ∑ i, ∑ j, Dσ i j x i * coordinateDerivative j v x := by
    intro x
    simp only [Finset.sum_add_distrib]
    rw [sum_skew_mul_secondDerivative_eq_zero (hskew x) hv x, add_zero]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  refine ⟨fun i => (Q i).1,
    locallyIntegrableOn_univ_finset_sum _ fun i _ =>
      locallyIntegrableOn_univ_finset_sum _ fun j _ =>
        locallyIntegrableOn_univ_mul_continuous (hσ i j i).2.1 (hdv j).continuous, ?_⟩
  intro ψ hψ
  have hI : ∀ i, IntegrableOn (fun x => (∑ j, σ x i j * coordinateDerivative j v x) *
      coordinateDerivative i ψ x) Set.univ volume := fun i =>
    integrableOn_mul_spatialTest (Q i).1 (isSpatialTest_coordinateDerivative hψ i)
  have hJ : ∀ i, IntegrableOn (fun x => (∑ j, (coordinateDerivative j v x * Dσ i j x i +
      σ x i j * coordinateDerivative i (coordinateDerivative j v) x)) * ψ x) Set.univ volume :=
    fun i => integrableOn_mul_spatialTest (Q i).2.1 hψ
  have e : ∀ x, (∑ i, ∑ j, Dσ i j x i * coordinateDerivative j v x) * ψ x =
      ∑ i, (∑ j, (coordinateDerivative j v x * Dσ i j x i +
        σ x i j * coordinateDerivative i (coordinateDerivative j v) x)) * ψ x := by
    intro x
    rw [← Finset.sum_mul, hsum x]
  show ∫ x in Set.univ, ∑ i, (∑ j, σ x i j * coordinateDerivative j v x) *
      coordinateDerivative i ψ x =
    -∫ x in Set.univ, (∑ i, ∑ j, Dσ i j x i * coordinateDerivative j v x) * ψ x
  calc ∫ x in Set.univ, ∑ i, (∑ j, σ x i j * coordinateDerivative j v x) *
        coordinateDerivative i ψ x
      = ∑ i, ∫ x in Set.univ, (∑ j, σ x i j * coordinateDerivative j v x) *
          coordinateDerivative i ψ x :=
        integral_finsetSum _ fun i _ => hI i
    _ = ∑ i, -∫ x in Set.univ, (∑ j, (coordinateDerivative j v x * Dσ i j x i +
          σ x i j * coordinateDerivative i (coordinateDerivative j v) x)) * ψ x :=
        Finset.sum_congr rfl fun i _ => (Q i).2.2 ψ hψ
    _ = -∫ x in Set.univ, ∑ i, (∑ j, (coordinateDerivative j v x * Dσ i j x i +
          σ x i j * coordinateDerivative i (coordinateDerivative j v) x)) * ψ x := by
        rw [integral_finsetSum _ fun i _ => hJ i, Finset.sum_neg_distrib]
    _ = -∫ x in Set.univ, (∑ i, ∑ j, Dσ i j x i * coordinateDerivative j v x) * ψ x := by
        simp_rw [e]

end QSH
