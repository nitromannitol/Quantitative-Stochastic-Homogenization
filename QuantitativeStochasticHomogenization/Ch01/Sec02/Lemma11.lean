import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizer
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizerExt
import QuantitativeStochasticHomogenization.Ch01.Sec02.H01Gluing
import QuantitativeStochasticHomogenization.Ch01.Sec03.ParallelogramQuadratic

/-!
# Lemma 1.1: basic properties of `μ`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 1.2, Lemma 1.1, (1.9)–(1.13).

* `coarseMatrix a U`: the matrix `a(U)` of (1.10), `a(U)_{ij} = 2B(e_i, e_j)` for the
  polarization `B` of `p ↦ μ(U, p)` (the matrix of the quadratic form, when it is one).
* Step 3 of the printed proof, for bounded `U`: (1.15) `solvesDirichletProblem_sum` (by (1.12) the
  minimizer is linear in `p`), (1.16)–(1.17) `dirichletEnergy_eq_minimizerMatrix`
  (`μ(U, p) = ½ p·Bp`, `B` the matrix of the minimizers `v(·, U, eᵢ)`), and
  `coarseMatrix_eq_minimizerMatrix` (`a(U) = B`); (1.9) then follows from (1.14). `lemma_1_1` uses
  this route. For every `U` of finite measure (no minimizer need exist) the library also has
  `dirichletEnergy_eq_coarseMatrix` and `coarseMatrix_bounds`, from the parallelogram identity
  `dirichletEnergy_parallelogram`; they are used elsewhere, not in `lemma_1_1`.
* `dirichletEnergy_le_sum_of_partition_of_isBounded`: the subadditivity (1.11), following Step 5
  of the printed proof: the minimizers `v(·, Uᵢ, p)` glued as in (1.18) lie in `ℓ_p + H¹₀(U)`
  (`H01.sum_indicator_of_subset`) and test the definition of `μ(U, p)`.
* `lemma_1_1`: the four properties of the lemma, for a bounded set `U` of positive measure: the
  representation as a quadratic form, the subadditivity (1.11) for partitions by disjoint open
  sets, the first variation (existence, uniqueness and the characterization of the minimizer by
  (1.12)) and the quadratic response (1.13).
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-! ## The matrix of a quadratic form -/

/-- The matrix `A_{ij} = 2 B(e_i, e_j)` of the polarization `B` of `L`. -/
def polarizationMatrix (L : Vec d → ℝ) : Mat d :=
  Matrix.of fun i j => 2 * polarization L (unitVector i) (unitVector j)

section Parallelogram

variable {L : Vec d → ℝ} (hL : ∀ x y, L (x + y) + L (x - y) = 2 * L x + 2 * L y)
include hL

theorem polarizationMatrix_transpose : (polarizationMatrix L).transpose = polarizationMatrix L := by
  ext i j
  simp only [polarizationMatrix, Matrix.transpose_apply, Matrix.of_apply]
  rw [polarization_comm hL]

/-- `L(x) = ½ x·Ax` for the polarization matrix `A` of a function with the parallelogram identity
and a quadratic bound. -/
theorem eq_half_dot_polarizationMatrix {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x, |L x| ≤ M * euclideanSq x)
    (x : Vec d) : L x = (1 / 2 : ℝ) * dot x ((polarizationMatrix L).mulVec x) := by
  rw [← polarization_self hL x, polarization_sum_left hL hM0 hM x x]
  simp only [dot, Matrix.mulVec, dotProduct, polarizationMatrix, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polarization_comm hL, polarization_sum_left hL hM0 hM x (unitVector i)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [polarization_comm hL]
  ring

end Parallelogram

theorem one_le_of_coefficientField [NeZero d] (a : CoefficientField d Λ) : 1 ≤ Λ := by
  have h := a.elliptic 0 (unitVector 0)
  have h1 : euclideanSq (unitVector (0 : Fin d)) = 1 := by
    simp [euclideanSq, dot, unitVector, Pi.single_apply]
  rw [h1] at h
  linarith [h.1, h.2]

/-! ## The matrix `a(U)` -/

/-- **The coarse-grained matrix `a(U)`** of (1.10). -/
def coarseMatrix (a : CoefficientField d Λ) (U : Set (Vec d)) : Mat d :=
  polarizationMatrix (dirichletEnergy a U)

theorem abs_dirichletEnergy_le (a : CoefficientField d Λ) {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hU : volume U ≠ ⊤) (hΛ : 0 ≤ Λ) (e : Vec d) :
    |dirichletEnergy a U e| ≤ (1 / 2 * Λ) * euclideanSq e := by
  rw [abs_of_nonneg (dirichletEnergy_nonneg a U e)]
  exact dirichletEnergy_le a hU0 hU hΛ e

theorem coarseMatrix_transpose (a : CoefficientField d Λ) {U : Set (Vec d)} (hU : volume U ≠ ⊤) :
    (coarseMatrix a U).transpose = coarseMatrix a U :=
  polarizationMatrix_transpose (dirichletEnergy_parallelogram a hU)

/-- **(1.10)** for every `U` of finite measure: `μ(U, p) = ½ p·a(U)p`, from the parallelogram
identity of `μ(U, ·)` (a library form; `lemma_1_1` follows the printed Step 3). -/
theorem dirichletEnergy_eq_coarseMatrix (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU0 : volume U ≠ 0) (hU : volume U ≠ ⊤) (hΛ : 0 ≤ Λ) (e : Vec d) :
    dirichletEnergy a U e = (1 / 2 : ℝ) * dot e ((coarseMatrix a U).mulVec e) :=
  eq_half_dot_polarizationMatrix (dirichletEnergy_parallelogram a hU) (by positivity)
    (abs_dirichletEnergy_le a hU0 hU hΛ) e

/-- **(1.9)** for every `U` of finite measure: `Id ≤ a(U) ≤ Λ Id`, from (1.14) and
`dirichletEnergy_eq_coarseMatrix` (a library form; `lemma_1_1` follows the printed Step 3). -/
theorem coarseMatrix_bounds (a : CoefficientField d Λ) {U : Set (Vec d)} (hU0 : volume U ≠ 0)
    (hU : volume U ≠ ⊤) (hΛ : 0 ≤ Λ) (e : Vec d) :
    euclideanSq e ≤ dot e ((coarseMatrix a U).mulVec e) ∧
      dot e ((coarseMatrix a U).mulVec e) ≤ Λ * euclideanSq e := by
  have h := dirichletEnergy_eq_coarseMatrix a hU0 hU hΛ e
  have h1 := le_dirichletEnergy a hU0 hU e
  have h2 := dirichletEnergy_le a hU0 hU hΛ e
  constructor <;> linarith

/-! ## Step 3: the quadratic form, (1.15)–(1.17) -/

/-- Finite linear combinations stay in `H¹₀(U)`. -/
private theorem H01.finsetSum_smul {ι : Type*} (s : Finset ι) {U : Set (Vec d)}
    {u : ι → Vec d → ℝ} {g : ι → Vec d → Vec d} (h : ∀ i, H01 U (u i) (g i)) (c : ι → ℝ) :
    H01 U (fun x => ∑ i ∈ s, c i * u i x) (fun x => ∑ i ∈ s, c i • g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (H01_zero U).congr (fun x => by simp) (fun x => by simp)
  | insert i s hi ih =>
    refine ((h i).linearCombination ih (c i) 1).congr (fun x => ?_) (fun x => ?_)
    · rw [Finset.sum_insert hi, one_mul]
    · rw [Finset.sum_insert hi, one_smul]

private theorem sum_smul_unitVector' (x : Vec d) : ∑ i, x i • unitVector i = x := by
  funext j
  simp [unitVector, Finset.sum_apply, Pi.single_apply]

/-- `p + Σᵢ pᵢ gᵢ = Σᵢ pᵢ (eᵢ + gᵢ)`. -/
private theorem add_sum_smul_eq (p : Vec d) (G : Fin d → Vec d) :
    p + ∑ i, p i • G i = ∑ i, p i • (unitVector i + G i) := by
  simp only [smul_add, Finset.sum_add_distrib, sum_smul_unitVector']

private theorem dot_mulVec_sum_smul (A : Mat d) (h : Vec d) (p : Vec d) (X : Fin d → Vec d) :
    dot h (A.mulVec (∑ i, p i • X i)) = ∑ i, p i * dot h (A.mulVec (X i)) := by
  simp only [dot_eq_dotProduct, Matrix.mulVec_sum, Matrix.mulVec_smul, dotProduct_sum,
    dotProduct_smul, smul_eq_mul]

private theorem polarizationMatrix_half_dot {B : Mat d} (hB : B.transpose = B) :
    polarizationMatrix (fun q => (1 / 2 : ℝ) * dot q (B.mulVec q)) = B := by
  ext i j
  have hs := dot_mulVec_comm_of_symm hB (unitVector i) (unitVector j)
  have hij : dot (unitVector i) (B.mulVec (unitVector j)) = B i j := by
    simp [dot, unitVector, Matrix.mulVec, dotProduct, Pi.single_apply]
  simp only [polarizationMatrix, polarization, Matrix.of_apply]
  simp only [dot_eq_dotProduct, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add,
    add_dotProduct, dotProduct_sub, sub_dotProduct] at hs hij ⊢
  linarith

private theorem dot_sum_smul_left (v : Vec d) (p : Vec d) (X : Fin d → Vec d) :
    dot (∑ i, p i • X i) v = ∑ i, p i * dot (X i) v := by
  simp only [dot_eq_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul]


section Step3

variable [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)}

omit [NeZero d] in
/-- **(1.15)**, Step 3 of the proof of Lemma 1.1: "the formulation (1.12) makes linearity
immediate". If `ℓ_{eᵢ} + uᵢ` solves (1.12) for each unit vector `eᵢ`, then `ℓ_p + Σᵢ pᵢ uᵢ` solves
(1.12) for `p`. -/
theorem solvesDirichletProblem_sum (hU : volume U ≠ ⊤) {u : Fin d → Vec d → ℝ}
    {g : Fin d → Vec d → Vec d} (hsol : ∀ i, SolvesDirichletProblem a U (unitVector i) (u i) (g i))
    (p : Vec d) :
    SolvesDirichletProblem a U p (fun x => ∑ i, p i * u i x) (fun x => ∑ i, p i • g i x) := by
  have := isFiniteMeasure_restrict.mpr hU
  refine ⟨H01.finsetSum_smul _ (fun i => (hsol i).1) p, fun w h hw => ?_⟩
  have hX : ∀ i, MemLp (fun x => unitVector i + g i x) 2 (volume.restrict U) := fun i =>
    (memLp_const (unitVector i)).add (hsol i).1.2.1
  have hint : ∀ i, Integrable (fun x => p i * dot (h x) ((a x).mulVec (unitVector i + g i x)))
      (volume.restrict U) := fun i =>
    (integrable_dot_mulVec_of_memLp a hw.2.1 (hX i)).const_mul _
  show ∫ x in U, dot (h x) ((a x).mulVec (p + ∑ i, p i • g i x)) = 0
  calc ∫ x in U, dot (h x) ((a x).mulVec (p + ∑ i, p i • g i x))
      = ∫ x in U, ∑ i, p i * dot (h x) ((a x).mulVec (unitVector i + g i x)) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [add_sum_smul_eq, dot_mulVec_sum_smul]
    _ = ∑ i, p i * ∫ x in U, dot (h x) ((a x).mulVec (unitVector i + g i x)) := by
        rw [integral_finsetSum _ fun i _ => hint i]
        exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    _ = 0 := Finset.sum_eq_zero fun i _ => by rw [(hsol i).2 w h hw, mul_zero]

/-- The matrix `Bᵢⱼ = ⨍_U (eᵢ + gᵢ)·a(eⱼ + gⱼ)` of the gradients `eᵢ + gᵢ` of the minimizers
`v(·, U, eᵢ)`. -/
private def minimizerMatrix (a : CoefficientField d Λ) (U : Set (Vec d))
    (g : Fin d → Vec d → Vec d) : Mat d :=
  Matrix.of fun i j => ⨍ x in U, dot (unitVector i + g i x) ((a x).mulVec (unitVector j + g j x))

omit [NeZero d] in
private theorem minimizerMatrix_transpose (g : Fin d → Vec d → Vec d) :
    (minimizerMatrix a U g).transpose = minimizerMatrix a U g := by
  ext i j
  simp only [minimizerMatrix, Matrix.transpose_apply, Matrix.of_apply]
  congr 1
  funext x
  exact dot_mulVec_comm_of_symm (a.symmetric x) _ _

/-- **(1.16)–(1.17)**, Step 3 of the proof of Lemma 1.1: by (1.15) and the characterization (1.12),
`v(·, U, p) = ℓ_p + Σᵢ pᵢ uᵢ`, so `μ(U, p) = ⨍_U ½ ∇v(·, U, p)·a∇v(·, U, p) = ½ p·Bp`, a quadratic
form in `p`, with `B` the matrix of the minimizers `v(·, U, eᵢ) = ℓ_{eᵢ} + uᵢ`. -/
private theorem dirichletEnergy_eq_minimizerMatrix (hU : Bornology.IsBounded U)
    (hU0 : volume U ≠ 0) {u : Fin d → Vec d → ℝ} {g : Fin d → Vec d → Vec d}
    (hmin : ∀ i, IsDirichletMinimizer a U (unitVector i) (u i) (g i)) (p : Vec d) :
    dirichletEnergy a U p = (1 / 2 : ℝ) * dot p ((minimizerMatrix a U g).mulVec p) := by
  have hUt : volume U ≠ ⊤ := hU.measure_lt_top.ne
  have := isFiniteMeasure_restrict.mpr hUt
  -- (1.15) and (1.12): `ℓ_p + Σᵢ pᵢ uᵢ` is the minimizer `v(·, U, p)`
  have hm := (isDirichletMinimizer_iff_solvesDirichletProblem_of_isBounded a hU hU0 p _ _).mpr
    (solvesDirichletProblem_sum a hUt (fun i => (hmin i).solvesDirichletProblem hUt) p)
  have hX : ∀ i, MemLp (fun x => unitVector i + g i x) 2 (volume.restrict U) := fun i =>
    (memLp_const (unitVector i)).add (hmin i).1.2.1
  have hXX : ∀ i j, Integrable
      (fun x => dot (unitVector i + g i x) ((a x).mulVec (unitVector j + g j x)))
      (volume.restrict U) := fun i j => integrable_dot_mulVec_of_memLp a (hX i) (hX j)
  -- (1.16): `μ(U, p) = ⨍_U ½ ∇v(·, U, p)·a∇v(·, U, p)`
  rw [← hm.2, trialEnergy, setAverage_eq, smul_eq_mul]
  -- (1.17): the energy is a quadratic form in `p`
  have hpt : ∀ x, (1 / 2 : ℝ) * dot (p + ∑ i, p i • g i x) ((a x).mulVec (p + ∑ i, p i • g i x)) =
      ∑ i, p i * ∑ j, p j * ((1 / 2 : ℝ) *
        dot (unitVector i + g i x) ((a x).mulVec (unitVector j + g j x))) := by
    intro x
    rw [add_sum_smul_eq, dot_sum_smul_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dot_mulVec_sum_smul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [hpt]
  have hI : ∫ x in U, ∑ i, p i * ∑ j, p j * ((1 / 2 : ℝ) *
      dot (unitVector i + g i x) ((a x).mulVec (unitVector j + g j x))) =
      ∑ i, p i * ∑ j, p j * ((1 / 2 : ℝ) * ∫ x in U,
        dot (unitVector i + g i x) ((a x).mulVec (unitVector j + g j x))) := by
    rw [integral_finsetSum _ fun i _ => (integrable_finsetSum _ fun j _ =>
      ((hXX i j).const_mul _).const_mul _).const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_finsetSum _ fun j _ => ((hXX i j).const_mul _).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_const_mul]
  rw [hI]
  simp only [dot, Matrix.mulVec, dotProduct, minimizerMatrix, Matrix.of_apply, setAverage_eq,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **(1.17) and (1.10)**: `a(U)` is the symmetric matrix `B` of the quadratic form
`p ↦ μ(U, p) = ½ p·Bp`.

FORM (checked lc-chk3, qa-0r01b): a(U) is the library's coarseMatrix, the polarization matrix of
μ(U, ·); the print's "there exists a symmetric matrix a(U) as in (1.10)" (AKM 1757) names the
same unique matrix. -/
private theorem coarseMatrix_eq_minimizerMatrix (hU : Bornology.IsBounded U)
    (hU0 : volume U ≠ 0) {u : Fin d → Vec d → ℝ} {g : Fin d → Vec d → Vec d}
    (hmin : ∀ i, IsDirichletMinimizer a U (unitVector i) (u i) (g i)) :
    coarseMatrix a U = minimizerMatrix a U g := by
  have h : dirichletEnergy a U = fun q => (1 / 2 : ℝ) * dot q ((minimizerMatrix a U g).mulVec q) :=
    funext (dirichletEnergy_eq_minimizerMatrix a hU hU0 hmin)
  rw [coarseMatrix, h, polarizationMatrix_half_dot (minimizerMatrix_transpose a g)]

end Step3

/-! ## Subadditivity -/

/-- **Subadditivity (1.11)**, following Step 5 of the proof of Lemma 1.1: the minimizers
`v(·, Uᵢ, p)` are glued as in (1.18) into a function of `ℓ_p + H¹₀(U)`, which tests the definition
of `μ(U, p)`, and its energy is `Σᵢ |Uᵢ|/|U| μ(Uᵢ, p)`. A piece of measure zero is empty (it is
open) and its minimizer is `ℓ_p`. -/
theorem dirichletEnergy_le_sum_of_partition_of_isBounded [NeZero d] (a : CoefficientField d Λ)
    {ι : Type*} [Fintype ι] {U : Set (Vec d)} {Q : ι → Set (Vec d)} (hU : Bornology.IsBounded U)
    (hQo : ∀ k, IsOpen (Q k)) (hdisj : Pairwise (Function.onFun Disjoint Q)) (hsub : ∀ k, Q k ⊆ U)
    (hcover : volume (U \ ⋃ k, Q k) = 0) (p : Vec d) :
    dirichletEnergy a U p ≤
      ∑ k, (volume.real (Q k) / volume.real U) * dirichletEnergy a (Q k) p := by
  classical
  have hUt : volume U ≠ ⊤ := hU.measure_lt_top.ne
  have hQt : ∀ k, volume (Q k) ≠ ⊤ := fun k => ne_top_of_le_ne_top hUt (measure_mono (hsub k))
  -- the minimizers `v(·, Uᵢ, p)` of (1.8)
  have hmin : ∀ k, ∃ (u : Vec d → ℝ) (g : Vec d → Vec d), IsDirichletMinimizer a (Q k) p u g := by
    intro k
    rcases eq_or_ne (volume (Q k)) 0 with h0 | h0
    · refine ⟨_, _, H01_zero _, le_antisymm ?_ (dirichletEnergy_le_of_H01 a p (H01_zero _))⟩
      rw [trialEnergy_eq, Measure.restrict_eq_zero.mpr h0, integral_zero_measure, mul_zero]
      exact dirichletEnergy_nonneg a _ p
    · exact exists_isDirichletMinimizer a (hU.subset (hsub k)) h0 p
  choose u g hmg using hmin
  -- the glued function (1.18) belongs to `ℓ_p + H¹₀(U)`
  have hglue := H01.sum_indicator_of_subset hQo hsub hUt fun k => (hmg k).1
  set G : Vec d → Vec d := fun x => ∑ k, (Q k).indicator (g k) x
  have hG : ∀ k, ∀ x ∈ Q k, G x = g k x := by
    intro k x hx
    simp only [G]
    rw [Finset.sum_eq_single k, Set.indicator_of_mem hx]
    · intro j _ hjk
      exact Set.indicator_of_notMem (fun hxj => Set.disjoint_left.mp (hdisj hjk) hxj hx) _
    · intro h
      exact absurd (Finset.mem_univ k) h
  -- test the definition of `μ(U, p)` with it
  have hle := dirichletEnergy_le_of_H01 a p hglue
  have hint : ∀ k, IntegrableOn (fun x => (1 / 2 : ℝ) * dot (p + G x) ((a x).mulVec (p + G x)))
      (Q k) volume := fun k =>
    integrable_energyDensity a (hQt k) p
      (hglue.2.1.mono_measure (Measure.restrict_mono (hsub k) le_rfl))
  have hae : U =ᵐ[volume] ⋃ k, Q k := by
    refine ae_eq_set.mpr ⟨hcover, ?_⟩
    rw [sdiff_eq_empty.mpr (iUnion_subset hsub), measure_empty]
  have hsplit : ∫ x in U, (1 / 2 : ℝ) * dot (p + G x) ((a x).mulVec (p + G x)) =
      ∑ k, ∫ x in Q k, (1 / 2 : ℝ) * dot (p + g k x) ((a x).mulVec (p + g k x)) := by
    rw [setIntegral_congr_set hae, integral_iUnion_fintype (fun k => (hQo k).measurableSet)
      hdisj hint]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine setIntegral_congr_fun (hQo k).measurableSet fun x hx => ?_
    simp only [hG k x hx]
  have hpiece : ∀ k, ∫ x in Q k, (1 / 2 : ℝ) * dot (p + g k x) ((a x).mulVec (p + g k x)) =
      volume.real (Q k) * dirichletEnergy a (Q k) p := by
    intro k
    rw [← (hmg k).2, trialEnergy_eq]
    rcases eq_or_ne (volume (Q k)) 0 with h0 | h0
    · rw [Measure.restrict_eq_zero.mpr h0, integral_zero_measure, Measure.real, h0]
      simp
    · have hpos : 0 < volume.real (Q k) := ENNReal.toReal_pos h0 (hQt k)
      rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  rw [trialEnergy_eq, hsplit, Finset.mul_sum] at hle
  simp only [hpiece] at hle
  exact hle.trans_eq (Finset.sum_congr rfl fun k _ => by ring)

/-! ## Lemma 1.1 -/

/-- **Lemma 1.1 (Basic properties of `μ`)**, following the printed proof. For a bounded set
`U ⊆ ℝ^d` of positive measure:

* *representation as a quadratic form*: `a(U)` is symmetric, `Id ≤ a(U) ≤ Λ Id` (1.9) and
  `μ(U, p) = ½ p·a(U)p` (1.10);
* *subadditivity* (1.11): for open, pairwise disjoint `U₁, …, U_N ⊆ U` with
  `|U \ ⋃ Uᵢ| = 0`, `μ(U, p) ≤ ∑ᵢ |Uᵢ|/|U| μ(Uᵢ, p)`;
* *first variation*: the minimizer `v(·, U, p) = ℓ_p + u` of (1.8) exists, is unique up to null
  sets, and the minimizers are exactly the solutions of (1.12);
* *quadratic response* (1.13): for `w ∈ H¹₀(U)` of weak gradient `h`,
  `½ ⨍_U |h - g|² ≤ ⨍_U ½ (p + h)·a(p + h) - μ(U, p) ≤ ½Λ ⨍_U |h - g|²`.

FORM (checked lc-chk3, qa-0r01b): a(U) is the library's coarseMatrix, the polarization matrix of
μ(U, ·); the print's "there exists a symmetric matrix a(U) as in (1.10)" (AKM 1757) names the
same unique matrix. -/
theorem lemma_1_1 [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hU : Bornology.IsBounded U) (hU0 : volume U ≠ 0) :
    ((coarseMatrix a U).transpose = coarseMatrix a U ∧
      (∀ p : Vec d, euclideanSq p ≤ dot p ((coarseMatrix a U).mulVec p) ∧
        dot p ((coarseMatrix a U).mulVec p) ≤ Λ * euclideanSq p) ∧
      ∀ p : Vec d, dirichletEnergy a U p = (1 / 2 : ℝ) * dot p ((coarseMatrix a U).mulVec p)) ∧
    (∀ (ι : Type) [Fintype ι] (Q : ι → Set (Vec d)), (∀ k, IsOpen (Q k)) →
      Pairwise (Function.onFun Disjoint Q) → (∀ k, Q k ⊆ U) → volume (U \ ⋃ k, Q k) = 0 →
      ∀ p : Vec d, dirichletEnergy a U p ≤
        ∑ k, (volume.real (Q k) / volume.real U) * dirichletEnergy a (Q k) p) ∧
    (∀ p : Vec d, (∃ (u : Vec d → ℝ) (g : Vec d → Vec d), IsDirichletMinimizer a U p u g) ∧
      (∀ (u₁ u₂ : Vec d → ℝ) (g₁ g₂ : Vec d → Vec d), IsDirichletMinimizer a U p u₁ g₁ →
        IsDirichletMinimizer a U p u₂ g₂ →
        g₁ =ᵐ[volume.restrict U] g₂ ∧ u₁ =ᵐ[volume.restrict U] u₂) ∧
      ∀ (u : Vec d → ℝ) (g : Vec d → Vec d),
        IsDirichletMinimizer a U p u g ↔ SolvesDirichletProblem a U p u g) ∧
    (∀ (p : Vec d) (u w : Vec d → ℝ) (g h : Vec d → Vec d), IsDirichletMinimizer a U p u g →
      H01 U w h →
      (1 / 2 : ℝ) * ⨍ x in U, euclideanSq (h x - g x) ≤
          trialEnergy a U p h - dirichletEnergy a U p ∧
        trialEnergy a U p h - dirichletEnergy a U p ≤
          Λ / 2 * ⨍ x in U, euclideanSq (h x - g x)) := by
  have hUt : volume U ≠ ⊤ := hU.measure_lt_top.ne
  have hΛ : 0 ≤ Λ := zero_le_one.trans (one_le_of_coefficientField a)
  -- Step 3: the minimizers `v(·, U, eᵢ)` and (1.15)–(1.17)
  choose u g hmin using fun i : Fin d => exists_isDirichletMinimizer a hU hU0 (unitVector i)
  have hB := coarseMatrix_eq_minimizerMatrix a hU hU0 hmin
  have h10 : ∀ p : Vec d,
      dirichletEnergy a U p = (1 / 2 : ℝ) * dot p ((coarseMatrix a U).mulVec p) := fun p => by
    rw [hB]
    exact dirichletEnergy_eq_minimizerMatrix a hU hU0 hmin p
  -- (1.9) from (1.14)
  have h9 : ∀ p : Vec d, euclideanSq p ≤ dot p ((coarseMatrix a U).mulVec p) ∧
      dot p ((coarseMatrix a U).mulVec p) ≤ Λ * euclideanSq p := fun p => by
    have h := h10 p
    have h1 := le_dirichletEnergy a hU0 hUt p
    have h2 := dirichletEnergy_le a hU0 hUt hΛ p
    constructor <;> linarith
  refine ⟨⟨by rw [hB]; exact minimizerMatrix_transpose a g, h9, h10⟩, ?_,
    fun p => ⟨exists_isDirichletMinimizer a hU hU0 p, fun u₁ u₂ g₁ g₂ h₁ h₂ => h₁.ae_eq hU h₂,
      isDirichletMinimizer_iff_solvesDirichletProblem_of_isBounded a hU hU0 p⟩,
    fun p u w g h hmin hw => hmin.quadraticResponse hUt hw⟩
  intro ι _ Q hQo hdisj hsub hcover p
  exact dirichletEnergy_le_sum_of_partition_of_isBounded a hU hQo hdisj hsub hcover p

end QSH
