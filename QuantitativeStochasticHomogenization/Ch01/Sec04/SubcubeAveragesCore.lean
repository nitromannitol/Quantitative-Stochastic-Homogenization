import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletEnergyBounds
import QuantitativeStochasticHomogenization.Ch01.Sec03.MinimizerOscillationCore

/-!
# Vector averages and means over the subcubes of a partition

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 1.4: the vector average `(F)_U`, Jensen's inequality for it, and the mean
`|Z|⁻¹ Σ_k F(k)` over the `3^{dr}` subcubes of a partition, used in Step 2 of the proof of
Proposition 1.10 (`SubcubeAverages`).
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-- The vector `(F)_U = ⨍_U F` of the averages of the components of a vector field. -/
def vectorAverage (U : Set (Vec d)) (F : Vec d → Vec d) : Vec d := fun i => ⨍ x in U, F x i

theorem dot_unitVector_left_eq_apply (i : Fin d) (v : Vec d) : dot (unitVector i) v = v i := by
  simp [dot, unitVector, Pi.single_apply]

theorem setAverage_add_of_integrableOn {U : Set (Vec d)} {f h : Vec d → ℝ}
    (hf : IntegrableOn f U) (hh : IntegrableOn h U) :
    ⨍ x in U, (f x + h x) = (⨍ x in U, f x) + ⨍ x in U, h x := by
  simp only [setAverage_eq, smul_eq_mul, integral_add hf hh, mul_add]

/-- Jensen's inequality for vector fields: `|(F)_U|² ≤ ⨍_U |F|²`. -/
theorem euclideanSq_vectorAverage_le {U : Set (Vec d)} (hU0 : volume U ≠ 0) (hU : volume U ≠ ⊤)
    {F : Vec d → Vec d} (hF : MemLp F 2 (volume.restrict U)) :
    euclideanSq (vectorAverage U F) ≤ ⨍ x in U, euclideanSq (F x) := by
  have := isFiniteMeasure_restrict.mpr hU
  have hi : ∀ i, (⨍ x in U, F x i) ^ 2 ≤ ⨍ x in U, F x i ^ 2 := fun i =>
    sq_setAverage_le hU0 hU ((hF.eval i).integrable (by norm_num)) (hF.eval i).integrable_sq
  have hsum : ⨍ x in U, euclideanSq (F x) = ∑ i, ⨍ x in U, F x i ^ 2 := by
    simp only [setAverage_eq, smul_eq_mul, ← Finset.mul_sum]
    congr 1
    rw [← integral_finsetSum _ fun i _ => (hF.eval i).integrable_sq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [euclideanSq, dot, pow_two]
  rw [hsum]
  simp only [euclideanSq, dot, vectorAverage]
  exact Finset.sum_le_sum fun i _ => by rw [← pow_two]; exact hi i

theorem euclideanSq_add_add_le (x y z : Vec d) :
    euclideanSq (x + y + z) ≤ 3 * (euclideanSq x + euclideanSq y + euclideanSq z) := by
  simp only [euclideanSq, dot, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    nlinarith [sq_nonneg (x i - y i), sq_nonneg (y i - z i), sq_nonneg (x i - z i)]

/-- A function of `H¹₀(U)` is approximated in gradient by tests of `U`. -/
theorem H01.exists_test_lt {U : Set (Vec d)} {u : Vec d → ℝ} {g : Vec d → Vec d}
    (hu : H01 U u g) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Vec d → ℝ, IsSpatialTest U v ∧ ∫ x in U, euclideanSq (gradient v x - g x) < ε := by
  obtain ⟨-, -, -, v, hv, -, hconv⟩ := hu
  obtain ⟨n, hn⟩ := (hconv.eventually (gt_mem_nhds hε)).exists
  exact ⟨v n, hv n, hn⟩

/-- The average of the gradient of a test of `U` over `U` vanishes. -/
theorem setAverage_gradient_eq_zero {U : Set (Vec d)} {v : Vec d → ℝ} (hv : IsSpatialTest U v)
    (i : Fin d) : ⨍ x in U, gradient v x i = 0 := by
  have h0 : ∀ x, x ∉ U → gradient v x i = 0 := fun x hx => by
    have hxs : x ∉ tsupport v := fun h => hx (hv.2.2 h)
    simp [gradient, coordinateDerivative, fderiv_of_notMem_tsupport ℝ hxs]
  rw [setAverage_eq, smul_eq_mul, setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  change (volume.real U)⁻¹ * ∫ x, coordinateDerivative i v x = 0
  rw [integral_coordinateDerivative_eq_zero hv i, mul_zero]

/-- The average `|Z|⁻¹ Σ_k F(k)` of a quantity over the `3^{dr}` subcubes of the partition. -/
def subcubeMean (r : ℕ) (F : (Fin d → Fin (3 ^ r)) → ℝ) : ℝ :=
  (1 / ((3 : ℝ) ^ r) ^ d) * ∑ k, F k

theorem subcubeMean_add (r : ℕ) (F G : (Fin d → Fin (3 ^ r)) → ℝ) :
    subcubeMean r (fun k => F k + G k) = subcubeMean r F + subcubeMean r G := by
  simp only [subcubeMean, Finset.sum_add_distrib, mul_add]

theorem subcubeMean_sub (r : ℕ) (F G : (Fin d → Fin (3 ^ r)) → ℝ) :
    subcubeMean r (fun k => F k - G k) = subcubeMean r F - subcubeMean r G := by
  simp only [subcubeMean, Finset.sum_sub_distrib, mul_sub]

theorem subcubeMean_const_mul (r : ℕ) (c : ℝ) (F : (Fin d → Fin (3 ^ r)) → ℝ) :
    subcubeMean r (fun k => c * F k) = c * subcubeMean r F := by
  simp only [subcubeMean, ← Finset.mul_sum]
  ring

theorem subcubeMean_const (r : ℕ) (c : ℝ) : subcubeMean (d := d) r (fun _ => c) = c := by
  simp only [subcubeMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_partitionIndex]
  field_simp

theorem subcubeMean_le (r : ℕ) {F G : (Fin d → Fin (3 ^ r)) → ℝ} (h : ∀ k, F k ≤ G k) :
    subcubeMean r F ≤ subcubeMean r G :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => h k) (by positivity)

theorem subcubeMean_nonneg (r : ℕ) {F : (Fin d → Fin (3 ^ r)) → ℝ} (h : ∀ k, 0 ≤ F k) :
    0 ≤ subcubeMean r F :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => h k)

end QSH
