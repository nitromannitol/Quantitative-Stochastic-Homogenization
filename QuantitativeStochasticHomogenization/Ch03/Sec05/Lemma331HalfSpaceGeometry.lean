import QuantitativeStochasticHomogenization.Ch03.Sec05.Theorem338Statements
import QuantitativeStochasticHomogenization.Ch03.Sec05.Lemma330

/-!
# Lemma 3.31 at the half space: the geometry of `H_e`

Armstrong–Kuusi–Mourrat Section 3.5, Lemma 3.31 at `U = H_e` (`lemma_3_31_half_space_statement`,
AKM 7650-7688 with `U = H_e`, AKM 7815). Elementary facts on `H_e = {x · e > 0}` for a unit
vector `e`: it is open and convex, `∂H_e = {x · e = 0}` contains `0`, it is invariant under
`x ↦ t x` (`t > 0`), and it is a `C^{1,1}` domain in the sense of Definition B.1
(`IsCkAlphaDomain`), with one chart: the rotation of `exists_householder_of_unit` and the graph
of `0`.
-/

open MeasureTheory Set
open scoped Matrix NNReal

noncomputable section

namespace QSH

namespace HalfSpaceL331

variable {d : ℕ}

theorem dot_add_left' (x y z : Vec d) : dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot_sub_left' (x y z : Vec d) : dot (x - y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem dot_smul_left' (c : ℝ) (x y : Vec d) : dot (c • x) y = c * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem dot_comm' (x y : Vec d) : dot x y = dot y x := by
  simp only [dot, mul_comm]

/-- `x ↦ x · e` as a continuous linear functional. -/
def dotCLM (e : Vec d) : Vec d →L[ℝ] ℝ := ∑ i, e i • ContinuousLinearMap.proj i

theorem dotCLM_apply (e x : Vec d) : dotCLM e x = dot x e := by
  simp [dotCLM, dot, mul_comm]

theorem dot_self_of_unit {e : Vec d} (he : euclideanNorm e = 1) : dot e e = 1 := by
  have h := he
  unfold euclideanNorm euclideanSq at h
  rwa [Real.sqrt_eq_one] at h

theorem halfSpace_eq_preimage (e : Vec d) : halfSpace e = dotCLM e ⁻¹' Ioi 0 := by
  ext x; simp [halfSpace, dotCLM_apply]

theorem isOpen_halfSpace' (e : Vec d) : IsOpen (halfSpace e) := by
  rw [halfSpace_eq_preimage]; exact isOpen_Ioi.preimage (dotCLM e).continuous

theorem convex_halfSpace (e : Vec d) : Convex ℝ (halfSpace e) := by
  rw [halfSpace_eq_preimage]; exact (convex_Ioi 0).linear_preimage (dotCLM e).toLinearMap

/-- `∂H_e = {x · e = 0}` for a unit vector `e`. -/
theorem frontier_halfSpace {e : Vec d} (he : euclideanNorm e = 1) :
    frontier (halfSpace e) = {x | dot x e = 0} := by
  have hsurj : Function.Surjective (dotCLM e) := fun c =>
    ⟨c • e, by rw [dotCLM_apply, dot_smul_left', dot_self_of_unit he, mul_one]⟩
  rw [halfSpace_eq_preimage, ← ((dotCLM e).isOpenMap hsurj).preimage_frontier_eq_frontier_preimage
    (dotCLM e).continuous, frontier_Ioi]
  ext x; simp [dotCLM_apply]

theorem zero_mem_frontier_halfSpace {e : Vec d} (he : euclideanNorm e = 1) :
    (0 : Vec d) ∈ frontier (halfSpace e) := by
  rw [frontier_halfSpace he]; simp [dot]

theorem smul_mem_halfSpace_iff {e : Vec d} {t : ℝ} (ht : 0 < t) {x : Vec d} :
    t • x ∈ halfSpace e ↔ x ∈ halfSpace e := by
  simp only [halfSpace, mem_ofPred_eq, dot_smul_left']
  exact ⟨fun h => pos_of_mul_pos_right h ht.le, fun h => mul_pos ht h⟩

theorem smul_mem_frontier_halfSpace_iff {e : Vec d} (he : euclideanNorm e = 1) {t : ℝ}
    (ht : 0 < t) {x : Vec d} : t • x ∈ frontier (halfSpace e) ↔ x ∈ frontier (halfSpace e) := by
  simp only [frontier_halfSpace he, mem_ofPred_eq, dot_smul_left', mul_eq_zero, ht.ne', false_or]

/-- **`H_e` is a `C^{1,1}` domain** (Definition B.1): one chart, the rotation `Q` of
`exists_householder_of_unit` (`(Qy)_i = y · e`) and the graph of `0`. -/
theorem isCkAlphaDomain_halfSpace (hd : 0 < d) {e : Vec d} (he : euclideanNorm e = 1) :
    IsCkAlphaDomain 1 1 (halfSpace e) := by
  set i : Fin d := ⟨0, hd⟩
  obtain ⟨Q, hQt, hQQ, hQ⟩ := exists_householder_of_unit he i
  have hQi : ∀ y : Vec d, (Q *ᵥ y) i = dot y e := fun y => by
    rw [← hQ (Q *ᵥ y), Matrix.mulVec_mulVec, hQQ, Matrix.one_mulVec]
  have heH : e ∈ halfSpace e := by
    change 0 < dot e e; rw [dot_self_of_unit he]; exact one_pos
  refine ⟨isOpen_halfSpace' e, ⟨⟨e, heH⟩, (convex_halfSpace e).isPreconnected⟩, fun x _ => ?_⟩
  refine ⟨univ, isOpen_univ, mem_univ x, Q, ?_, i, fun _ => 0, univ, isOpen_univ,
    mapsTo_univ _ _, ⟨contDiffOn_const, 0, fun y _ z _ => ?_⟩, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    simpa [hQt] using hQQ
  · simp [iteratedFDeriv_const_of_ne (one_ne_zero)]
  · ext y
    simp only [inter_univ, mem_univ, true_and, mem_ofPred_eq, hQi]
    rfl

end HalfSpaceL331

end QSH
