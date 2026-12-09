import QuantitativeStochasticHomogenization.Ch02.Sec02.Lemma216
import QuantitativeStochasticHomogenization.Ch02.Sec02.PartitionMeanGradient

/-!
# The iteration in the proof of Proposition 2.11

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 2.2, proof of Proposition 2.11 (AKM 4594-4788). With `ā_n := ā_{□_n}` (Definition 2.14),
the quantities of the proof are
* `E_n := sup_{p ∈ B₁} E[J(□_n, p, ā_n p)]` (`propIterE`, the quantity of (2.56));
* `F_n := Σ_{i=1}^d E[J(□_n, e_i, ā_n e_i)]` (`propIterF`, (2.57));
* `F̃_n := 3^{-κn/2} Σ_{m=0}^n 3^{κm/2} F_m` (`propIterFTilde`), with `κ` the exponent of Lemma 2.16.

This module does not import Theorem 2.4: the book proves Proposition 2.11 from Chapter 2 only, and
Theorem 2.4 from it.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

/-- `E_n := sup_{p ∈ B₁} E[J(□_n, p, ā_n p)]`, the quantity of (2.56). -/
def propIterE (P : Measure (CoefficientField d Λ)) (n : ℕ) : ℝ :=
  ⨆ p : originBall d 1,
    ∫ a, dualityDefect a (triadicCube d n) p
      ((averagedDualMatrix P (triadicCube d n)).mulVec p) ∂P

/-- `F_n := Σ_{i=1}^d E[J(□_n, e_i, ā_n e_i)]`, (2.57). -/
def propIterF (P : Measure (CoefficientField d Λ)) (n : ℕ) : ℝ :=
  ∑ i : Fin d, ∫ a, dualityDefect a (triadicCube d n) (unitVector i)
    ((averagedDualMatrix P (triadicCube d n)).mulVec (unitVector i)) ∂P

/-- `F̃_n := 3^{-κn/2} Σ_{m=0}^n 3^{κm/2} F_m`, the weighted average of `F_m` over the scales below
`n` used for (2.61). -/
def propIterFTilde (P : Measure (CoefficientField d Λ)) (κ : ℝ) (n : ℕ) : ℝ :=
  (3 : ℝ) ^ (-(κ / 2 * n)) * ∑ m ∈ Finset.range (n + 1), (3 : ℝ) ^ (κ / 2 * m) * propIterF P m

/-! ## Integrability of `J(U, p, q)` for all loads

Lemma 2.16 and `integrable_dualityDefect` take `p, q ∈ B₁`; the proof of Proposition 2.11 uses
`q = ā_n p` and `p = e_i`. By the homogeneity `J(U, tp, tq) = t² J(U, p, q)`
(`dualityDefect_smul_smul`) the loads are rescaled into `B₁`. -/

/-- `E[J(U, p, q)]` is defined for all `p, q`: `J(U, p, q) = s² J(U, p/s, q/s)` with
`s = 1 + |p|² + |q|²` and `p/s, q/s ∈ B₁`. -/
theorem integrable_dualityDefect_all [NeZero d] {P : Measure (CoefficientField d Λ)}
    [IsFiniteMeasure P] (hΛ : 0 ≤ Λ) {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) (p q : Vec d) :
    Integrable (fun a => dualityDefect a U p q) P := by
  set s : ℝ := 1 + euclideanSq p + euclideanSq q with hs
  have hp0 := euclideanSq_nonneg p
  have hq0 := euclideanSq_nonneg q
  have hs1 : 1 ≤ s := by rw [hs]; linarith
  have hs0 : 0 < s := by linarith
  have hball : ∀ v : Vec d, euclideanSq v ≤ s - 1 → s⁻¹ • v ∈ originBall d 1 := fun v hv => by
    refine mem_originBall_of_euclideanSq_lt_one ?_
    rw [euclideanSq_smul, inv_pow, inv_mul_lt_iff₀ (by positivity)]
    nlinarith
  have hpB := hball p (by rw [hs]; linarith)
  have hqB := hball q (by rw [hs]; linarith)
  have e : (fun a : CoefficientField d Λ => dualityDefect a U p q) =
      fun a => s ^ 2 * dualityDefect a U (s⁻¹ • p) (s⁻¹ • q) := by
    funext a
    rw [← dualityDefect_smul_smul a hUo hUb hUc hne, smul_smul, smul_smul,
      mul_inv_cancel₀ hs0.ne', one_smul, one_smul]
  rw [e]
  exact (integrable_dualityDefect hΛ hUo hUb hUc hne hpB hqB).const_mul _

/-! ## (2.45) and (2.46) -/

/-- The expected dual quadratic term `E[½ q·a*⁻¹(U)q] = ½ q·E[a*⁻¹(U)]q` is integrable. -/
theorem integrable_dot_coarseDualInvMatrix [NeZero d] {P : Measure (CoefficientField d Λ)}
    [IsProbabilityMeasure P] (hΛ : 1 ≤ Λ) {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) (q : Vec d) :
    Integrable (fun a : CoefficientField d Λ => dot q ((coarseDualInvMatrix a U).mulVec q)) P := by
  have hint := integrable_coarseDualInvMatrix_apply P hUo hUb hUc hne hΛ
  simp only [dot, Matrix.mulVec, dotProduct]
  exact integrable_finsetSum _ fun i _ => (integrable_finsetSum _ fun j _ =>
    (hint i j).mul_const _).const_mul _

/-- **(2.45)**: `E[J(U, p, q)] = E[½ p·a(U)p] + ½ q·E[a*⁻¹(U)]q - p·q`. -/
theorem integral_dualityDefect_eq [NeZero d] {P : Measure (CoefficientField d Λ)}
    [IsProbabilityMeasure P] (hΛ : 1 ≤ Λ) {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) (p q : Vec d) :
    ∫ a, dualityDefect a U p q ∂P =
      ∫ a, (1 / 2 : ℝ) * dot p ((coarseMatrix a U).mulVec p) ∂P +
        ((1 / 2 : ℝ) * dot q ((expectedDualInvMatrix P U).mulVec q) - dot p q) := by
  set g : CoefficientField d Λ → ℝ := fun a =>
    (1 / 2 : ℝ) * dot q ((coarseDualInvMatrix a U).mulVec q) - dot p q with hg
  have hgi : Integrable g P :=
    ((integrable_dot_coarseDualInvMatrix hΛ hUo hUb hUc hne q).const_mul _).sub
      (integrable_const _)
  have hJ := integrable_dualityDefect_all (P := P) (zero_le_one.trans hΛ) hUo hUb hUc hne p q
  have e1 : (fun a : CoefficientField d Λ => (1 / 2 : ℝ) * dot p ((coarseMatrix a U).mulVec p)) =
      fun a => dualityDefect a U p q - g a := by
    funext a
    rw [dualityDefect_eq_coarseMatrix a hUo hUb hUc hne, hg]
    ring
  have e2 : ∫ a, g a ∂P = (1 / 2 : ℝ) * dot q ((expectedDualInvMatrix P U).mulVec q) - dot p q := by
    rw [hg, integral_sub ((integrable_dot_coarseDualInvMatrix hΛ hUo hUb hUc hne q).const_mul _)
      (integrable_const _), integral_const_mul,
      ← dot_expectedDualInvMatrix_mulVec P hUo hUb hUc hne hΛ]
    simp
  rw [e1, integral_sub hJ hgi, e2]
  ring

/-- The algebra of (2.46): for a symmetric `M` with `M r = p`,
`½ q·Mq - p·q = ½ r·Mr - p·r + ½ (q - r)·M(q - r)`. -/
theorem half_dot_mulVec_sub_eq {M : Mat d} (hM : M.transpose = M) {p r : Vec d}
    (hr : M.mulVec r = p) (q : Vec d) :
    (1 / 2 : ℝ) * dot q (M.mulVec q) - dot p q =
      (1 / 2 : ℝ) * dot r (M.mulVec r) - dot p r +
        (1 / 2 : ℝ) * dot (q - r) (M.mulVec (q - r)) := by
  have hdot : ∀ x y : Vec d, dot x y = x ⬝ᵥ y := fun _ _ => rfl
  simp only [hdot]
  have hrq : r ⬝ᵥ M.mulVec q = p ⬝ᵥ q := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, hr]
  have hqr : q ⬝ᵥ M.mulVec r = p ⬝ᵥ q := by rw [hr, dotProduct_comm]
  have hrr : r ⬝ᵥ M.mulVec r = p ⬝ᵥ r := by rw [hr, dotProduct_comm]
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hrq, hqr, hrr]
  ring

/-- `E[a*⁻¹(U)] ā_U p = p`. -/
theorem expectedDualInvMatrix_mulVec_averagedDualMatrix [NeZero d]
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P] (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty)
    (p : Vec d) :
    (expectedDualInvMatrix P U).mulVec ((averagedDualMatrix P U).mulVec p) = p := by
  have hb := expectedDualInvMatrix_bounds P hUo hUb hUc hne hΛ
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  obtain ⟨hdet, -⟩ := inv_mulVec_bounds (expectedDualInvMatrix_transpose P hUo hUb hUc hne)
    (inv_pos.mpr hΛ0) (inv_le_one_of_one_le₀ hΛ) (fun p => (hb p).1)
    (fun p => by simpa using (hb p).2)
  rw [averagedDualMatrix, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- **(2.46)**, as an identity:
`E[J(U, p, q)] = E[J(U, p, ā_U p)] + ½ (q - ā_U p)·E[a*⁻¹(U)](q - ā_U p)`,
so `q ↦ E[J(U, p, q)]` is minimal at `q = ā_U p`. -/
theorem integral_dualityDefect_eq_averagedDualMatrix [NeZero d]
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P] (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty)
    (p q : Vec d) :
    ∫ a, dualityDefect a U p q ∂P =
      ∫ a, dualityDefect a U p ((averagedDualMatrix P U).mulVec p) ∂P +
        (1 / 2 : ℝ) * dot (q - (averagedDualMatrix P U).mulVec p)
          ((expectedDualInvMatrix P U).mulVec (q - (averagedDualMatrix P U).mulVec p)) := by
  rw [integral_dualityDefect_eq hΛ hUo hUb hUc hne, integral_dualityDefect_eq hΛ hUo hUb hUc hne,
    half_dot_mulVec_sub_eq (expectedDualInvMatrix_transpose P hUo hUb hUc hne)
      (expectedDualInvMatrix_mulVec_averagedDualMatrix hΛ hUo hUb hUc hne p) q]
  ring

/-- **(2.46)**: `E[J(U, p, ā_U p)] ≤ E[J(U, p, q)] ≤ E[J(U, p, ā_U p)] + ½ |q - ā_U p|²`. -/
theorem integral_dualityDefect_bounds [NeZero d]
    {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P] (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty)
    (p q : Vec d) :
    ∫ a, dualityDefect a U p ((averagedDualMatrix P U).mulVec p) ∂P ≤
        ∫ a, dualityDefect a U p q ∂P ∧
      ∫ a, dualityDefect a U p q ∂P ≤
        ∫ a, dualityDefect a U p ((averagedDualMatrix P U).mulVec p) ∂P +
          (1 / 2 : ℝ) * euclideanSq (q - (averagedDualMatrix P U).mulVec p) := by
  have hb := expectedDualInvMatrix_bounds P hUo hUb hUc hne hΛ
    (q - (averagedDualMatrix P U).mulVec p)
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have h0 := mul_nonneg (inv_nonneg.mpr hΛ0.le)
    (euclideanSq_nonneg (q - (averagedDualMatrix P U).mulVec p))
  rw [integral_dualityDefect_eq_averagedDualMatrix hΛ hUo hUb hUc hne p q]
  constructor <;> nlinarith [hb.1, hb.2]

/-! ## (2.58) -/

section Form

variable [NeZero d] {P : Measure (CoefficientField d Λ)} [IsProbabilityMeasure P]
  {U : Set (Vec d)}

/-- `J(U, p, q) ≥ 0` for all loads, by the homogeneity of `J`. -/
theorem dualityDefect_nonneg_all (a : CoefficientField d Λ) (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) (p q : Vec d) :
    0 ≤ dualityDefect a U p q := by
  set s : ℝ := 1 + euclideanSq p + euclideanSq q with hs
  have hp0 := euclideanSq_nonneg p
  have hq0 := euclideanSq_nonneg q
  have hs0 : 0 < s := by rw [hs]; linarith
  have hball : ∀ v : Vec d, euclideanSq v ≤ s - 1 → s⁻¹ • v ∈ originBall d 1 := fun v hv => by
    refine mem_originBall_of_euclideanSq_lt_one ?_
    rw [euclideanSq_smul, inv_pow, inv_mul_lt_iff₀ (by positivity)]
    nlinarith
  have h := (dualityDefect_le_of_mem_originBall a hUo hUb hUc hne
    (hball p (by rw [hs]; linarith)) (hball q (by rw [hs]; linarith))).1
  have e : dualityDefect a U p q = s ^ 2 * dualityDefect a U (s⁻¹ • p) (s⁻¹ • q) := by
    rw [← dualityDefect_smul_smul a hUo hUb hUc hne, smul_smul, smul_smul,
      mul_inv_cancel₀ hs0.ne', one_smul, one_smul]
  rw [e]
  exact mul_nonneg (sq_nonneg s) h

/-- The pointwise parallelogram identity of `p ↦ J(U, p, Ap)` for a matrix `A`. -/
theorem dualityDefect_mulVec_parallelogram (a : CoefficientField d Λ) (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) (A : Mat d)
    (p q : Vec d) :
    dualityDefect a U (p + q) (A.mulVec (p + q)) + dualityDefect a U (p - q) (A.mulVec (p - q)) =
      2 * dualityDefect a U p (A.mulVec p) + 2 * dualityDefect a U q (A.mulVec q) := by
  simp only [dualityDefect_eq_coarseMatrix a hUo hUb hUc hne]
  have hdot : ∀ x y : Vec d, dot x y = x ⬝ᵥ y := fun _ _ => rfl
  simp only [hdot, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct]
  ring

/-- `p ↦ E[J(U, p, Ap)]` satisfies the parallelogram identity. -/
theorem integral_dualityDefect_parallelogram (hΛ : 1 ≤ Λ) (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) (A : Mat d)
    (p q : Vec d) :
    ∫ a, dualityDefect a U (p + q) (A.mulVec (p + q)) ∂P +
        ∫ a, dualityDefect a U (p - q) (A.mulVec (p - q)) ∂P =
      2 * ∫ a, dualityDefect a U p (A.mulVec p) ∂P +
        2 * ∫ a, dualityDefect a U q (A.mulVec q) ∂P := by
  have hi := fun x y : Vec d =>
    integrable_dualityDefect_all (P := P) (zero_le_one.trans hΛ) hUo hUb hUc hne x y
  rw [← integral_add (hi _ _) (hi _ _), ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi _ _).const_mul _) ((hi _ _).const_mul _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun a =>
    dualityDefect_mulVec_parallelogram a hUo hUb hUc hne A p q)

omit [IsProbabilityMeasure P] in
/-- `E[J(U, tp, A(tp))] = t² E[J(U, p, Ap)]`. -/
theorem integral_dualityDefect_smul (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) (A : Mat d)
    (t : ℝ) (p : Vec d) :
    ∫ a, dualityDefect a U (t • p) (A.mulVec (t • p)) ∂P =
      t ^ 2 * ∫ a, dualityDefect a U p (A.mulVec p) ∂P := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  simp only [Matrix.mulVec_smul]
  exact dualityDefect_smul_smul a hUo hUb hUc hne t p _

/-- Convexity of the nonnegative quadratic form `p ↦ E[J(U, p, Ap)]`:
`E[J(U, Σ_{i∈s} vᵢ, ·)] ≤ 2^{|s|} Σ_{i∈s} E[J(U, vᵢ, ·)]`. -/
theorem integral_dualityDefect_sum_le (hΛ : 1 ≤ Λ) (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) (A : Mat d)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → Vec d) :
    ∫ a, dualityDefect a U (∑ i ∈ s, v i) (A.mulVec (∑ i ∈ s, v i)) ∂P ≤
      2 ^ s.card * ∑ i ∈ s, ∫ a, dualityDefect a U (v i) (A.mulVec (v i)) ∂P := by
  have h0 : ∀ x : Vec d, 0 ≤ ∫ a, dualityDefect a U x (A.mulVec x) ∂P := fun x =>
    integral_nonneg fun a => dualityDefect_nonneg_all a hUo hUb hUc hne _ _
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Matrix.mulVec_zero]
    have e := integral_dualityDefect_smul (P := P) hUo hUb hUc hne A 0 0
    simp only [zero_smul, Matrix.mulVec_zero] at e
    rw [e]; simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have hpar := integral_dualityDefect_parallelogram (P := P) hΛ hUo hUb hUc hne A (v j)
      (∑ i ∈ s, v i)
    have h1 := h0 (v j - ∑ i ∈ s, v i)
    have hS : 0 ≤ ∑ i ∈ s, ∫ a, dualityDefect a U (v i) (A.mulVec (v i)) ∂P :=
      Finset.sum_nonneg fun i _ => h0 _
    have h2 : (1 : ℝ) ≤ 2 ^ s.card := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    nlinarith [h0 (v j)]

end Form

theorem sq_apply_le_euclideanSq' (p : Vec d) (i : Fin d) : p i ^ 2 ≤ euclideanSq p := by
  unfold euclideanSq dot
  rw [sq]
  exact Finset.single_le_sum (f := fun j => p j * p j) (fun j _ => mul_self_nonneg (p j))
    (Finset.mem_univ i)

/-- **(2.58)**: `c E_n ≤ F_n ≤ C E_n`, with `E_n ≤ 2^d F_n` and `F_n ≤ d E_n`. The book
(AKM 4615-4617) calls the comparison clear; the constants come from the convexity of the
nonnegative quadratic form `p ↦ E[J(□_n, p, ā_n p)]` (fill). -/
theorem propIterE_le_and_propIterF_le [NeZero d] {P : Measure (CoefficientField d Λ)}
    [IsProbabilityMeasure P] (hΛ : 1 ≤ Λ) (n : ℕ) :
    propIterE P n ≤ 2 ^ d * propIterF P n ∧ propIterF P n ≤ d * propIterE P n := by
  have hUo := isOpen_triadicCube' (d := d) n
  have hUb := isBounded_triadicCube (d := d) n
  have hUc := convex_triadicCube (d := d) n
  have hne := triadicCube_nonempty (d := d) n
  set A := averagedDualMatrix P (triadicCube d n)
  set Q : Vec d → ℝ := fun x => ∫ a, dualityDefect a (triadicCube d n) x (A.mulVec x) ∂P
    with hQ
  have hQ0 : ∀ x, 0 ≤ Q x := fun x =>
    integral_nonneg fun a => dualityDefect_nonneg_all a hUo hUb hUc hne _ _
  have hQs : ∀ (t : ℝ) x, Q (t • x) = t ^ 2 * Q x := fun t x =>
    integral_dualityDefect_smul hUo hUb hUc hne A t x
  have hF : propIterF P n = ∑ i, Q (unitVector i) := rfl
  have hE : propIterE P n = ⨆ p : originBall d 1, Q p := rfl
  -- the upper bound for `p ∈ B₁`
  have hup : ∀ p ∈ originBall d 1, Q p ≤ 2 ^ d * ∑ i, Q (unitVector i) := fun p hp => by
    have hsum : ∑ i, p i • unitVector i = p := by
      ext j; simp [unitVector, Pi.single_apply, Finset.sum_apply]
    have h := integral_dualityDefect_sum_le (P := P) hΛ hUo hUb hUc hne A Finset.univ
      (fun i => p i • unitVector i)
    rw [hsum, Finset.card_univ, Fintype.card_fin] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity))
    show Q (p i • unitVector i) ≤ Q (unitVector i)
    rw [hQs]
    have h1 : p i ^ 2 ≤ 1 :=
      (sq_apply_le_euclideanSq' p i).trans (euclideanSq_lt_one_of_mem_originBall hp).le
    nlinarith [hQ0 (unitVector i)]
  have h0B : (0 : Vec d) ∈ originBall d 1 :=
    mem_originBall_of_euclideanSq_lt_one (by simp [euclideanSq, dot])
  have : Nonempty (originBall d 1) := ⟨⟨0, h0B⟩⟩
  have hbdd : BddAbove (Set.range fun p : originBall d 1 => Q p) := by
    refine ⟨2 ^ d * ∑ i, Q (unitVector i), ?_⟩
    rintro _ ⟨p, rfl⟩
    exact hup p p.2
  -- `t² Q(eᵢ) ≤ E_n` for `t ∈ (0, 1)`, and `t → 1`
  have hi : ∀ i, Q (unitVector i) ≤ ⨆ p : originBall d 1, Q p := by
    intro i
    have hc : Continuous fun t : ℝ => t ^ 2 * Q (unitVector i) := by fun_prop
    have hlim : Filter.Tendsto (fun t : ℝ => t ^ 2 * Q (unitVector i))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (Q (unitVector i))) := by
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hB : t • unitVector i ∈ originBall d 1 := by
      refine mem_originBall_of_euclideanSq_lt_one ?_
      have h1 : euclideanSq (unitVector i : Vec d) = 1 := by
        simp [euclideanSq, dot, unitVector, Pi.single_apply]
      rw [euclideanSq_smul, h1]
      nlinarith [ht.1, ht.2]
    rw [← hQs]
    exact le_ciSup hbdd (⟨t • unitVector i, hB⟩ : originBall d 1)
  constructor
  · rw [hE, hF]
    exact ciSup_le fun p => hup p p.2
  · rw [hF, hE]
    calc ∑ i, Q (unitVector i) ≤ ∑ _i : Fin d, ⨆ p : originBall d 1, Q p :=
          Finset.sum_le_sum fun i _ => hi i
      _ = d * ⨆ p : originBall d 1, Q p := by simp

/-! ## (2.59)

The tools: the split `E[J(U, p, q)] = E[μ(U, p)] + E[μ*(U, q)] - p·q` of (2.6) in expectation,
`E[J(□_{n+1}, p, q)] ≤ E[J(□_n, p, q)]` (subadditivity and stationarity, as in Lemma 2.16), the
parallelogram identity and homogeneity of `J` in the pair `(p, q)`, and the bound of a nonnegative
quadratic form on `B₁` by its values at the `eᵢ`. -/

/-- `μ*(U, 0) = J(U, 0, 0) = 0`. -/
theorem dualEnergy_zero_load [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) :
    dualEnergy a U 0 = 0 := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUo.measure_pos volume hne).ne'
  have hΛ : 0 ≤ Λ := zero_le_one.trans (one_le_of_coefficientField a)
  rw [← dualityDefect_zero_left a hU0 hU hΛ 0]
  exact dualityDefect_zero_zero a hUo hUb hUc hne

/-- `J(U, p, 0) = μ(U, p)`. -/
theorem dualityDefect_zero_right_eq [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty)
    (p : Vec d) : dualityDefect a U p 0 = dirichletEnergy a U p := by
  rw [dualityDefect, dualEnergy_zero_load a hUo hUb hUc hne]
  simp [dot]

/-- `E[μ(U, p)]` and `E[μ*(U, q)]` are defined for all `p, q`, by `μ(U, p) = J(U, p, 0)` and
`μ*(U, q) = J(U, 0, q)`. -/
theorem integrable_dirichletEnergy_dualEnergy [NeZero d] {P : Measure (CoefficientField d Λ)}
    [IsFiniteMeasure P] (hΛ : 0 ≤ Λ) {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) (p q : Vec d) :
    Integrable (fun a => dirichletEnergy a U p) P ∧ Integrable (fun a => dualEnergy a U q) P := by
  have hU : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hU0 : volume U ≠ 0 := (hUo.measure_pos volume hne).ne'
  exact ⟨(integrable_dualityDefect_all hΛ hUo hUb hUc hne p 0).congr
      (Filter.Eventually.of_forall fun a => dualityDefect_zero_right_eq a hUo hUb hUc hne p),
    (integrable_dualityDefect_all hΛ hUo hUb hUc hne 0 q).congr
      (Filter.Eventually.of_forall fun a => dualityDefect_zero_left a hU0 hU hΛ q)⟩

/-- (2.6) in expectation: `E[J(U, p, q)] = E[μ(U, p)] + E[μ*(U, q)] - p·q`. -/
theorem integral_dualityDefect_eq_energies [NeZero d] {P : Measure (CoefficientField d Λ)}
    [IsProbabilityMeasure P] (hΛ : 0 ≤ Λ) {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) (p q : Vec d) :
    ∫ a, dualityDefect a U p q ∂P =
      ∫ a, dirichletEnergy a U p ∂P + ∫ a, dualEnergy a U q ∂P - dot p q := by
  obtain ⟨h1, h2⟩ := integrable_dirichletEnergy_dualEnergy (P := P) hΛ hUo hUb hUc hne p q
  have h12 : Integrable (fun a => dirichletEnergy a U p + dualEnergy a U q) P := h1.add h2
  simp only [dualityDefect]
  rw [integral_sub h12 (integrable_const _), integral_add h1 h2, integral_const, probReal_univ,
    one_smul]

/-- `E[J(□_{n+1}, p, q)] ≤ E[J(□_n, p, q)]` for all `p, q`: the defect
`D = 3^{-d} Σ_z J(z + □_n) - J(□_{n+1}) ≥ 0` and, by stationarity,
`E[D] = E[J(□_n)] - E[J(□_{n+1})]` (the step of Lemma 2.16, for all loads). -/
theorem integral_dualityDefect_succ_le [NeZero d] {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (hΛ : 1 ≤ Λ) (n : ℕ) (p q : Vec d) :
    ∫ a, dualityDefect a (triadicCube d (n + 1)) p q ∂P ≤
      ∫ a, dualityDefect a (triadicCube d n) p q ∂P := by
  have : IsProbabilityMeasure P := hP.1
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hJsub : ∀ z, Integrable (fun a => dualityDefect a (triadicSubcube n z) p q) P := fun z =>
    integrable_dualityDefect_all hΛ0 (isOpen_triadicSubcube n z) (isBounded_triadicSubcube n z)
      (convex_triadicSubcube n z) (triadicSubcube_nonempty n z) p q
  have hJn1 : Integrable (fun a => dualityDefect a (triadicCube d (n + 1)) p q) P :=
    integrable_dualityDefect_all hΛ0 (isOpen_triadicCube' (n + 1)) (isBounded_triadicCube (n + 1))
      (convex_triadicCube (n + 1)) (triadicCube_nonempty (n + 1)) p q
  have hS : Integrable (fun a => ∑ z : Fin d → Fin 3, (1 / 3 ^ d : ℝ) *
      dualityDefect a (triadicSubcube n z) p q) P :=
    integrable_finsetSum _ fun z _ => (hJsub z).const_mul _
  have hD0 : ∀ a : CoefficientField d Λ, 0 ≤ ∑ z : Fin d → Fin 3, (1 / 3 ^ d : ℝ) *
      dualityDefect a (triadicSubcube n z) p q - dualityDefect a (triadicCube d (n + 1)) p q :=
    fun a => by
      obtain ⟨_, _, hw⟩ := exists_isDefectMaximizer a (isOpen_triadicCube' (n + 1))
        (isBounded_triadicCube (n + 1)) (convex_triadicCube (n + 1))
        (triadicCube_nonempty (n + 1)) p q
      exact (dualityDefect_triadicCube_le_holder a hΛ n p q hw).2.2.1
  have e1 : ∫ a, (∑ z : Fin d → Fin 3, (1 / 3 ^ d : ℝ) *
      dualityDefect a (triadicSubcube n z) p q - dualityDefect a (triadicCube d (n + 1)) p q) ∂P =
      ∫ a, dualityDefect a (triadicCube d n) p q ∂P -
        ∫ a, dualityDefect a (triadicCube d (n + 1)) p q ∂P := by
    rw [integral_sub hS hJn1, integral_finsetSum _ fun z _ => (hJsub z).const_mul _]
    simp only [integral_const_mul, integral_dualityDefect_triadicSubcube hP hΛ0 n _ p q]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    rw [← mul_assoc, mul_one_div_cancel (by positivity), one_mul]
  rw [← sub_nonneg, ← e1]
  exact integral_nonneg hD0

/-- The parallelogram identity of `J(U, ·, ·)` in the pair `(p, q)`. -/
theorem dualityDefect_parallelogram_pair [NeZero d] (a : CoefficientField d Λ) {U : Set (Vec d)}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty)
    (p q p' q' : Vec d) :
    dualityDefect a U (p + p') (q + q') + dualityDefect a U (p - p') (q - q') =
      2 * dualityDefect a U p q + 2 * dualityDefect a U p' q' := by
  simp only [dualityDefect_eq_coarseMatrix a hUo hUb hUc hne]
  have hdot : ∀ x y : Vec d, dot x y = x ⬝ᵥ y := fun _ _ => rfl
  simp only [hdot, Matrix.mulVec_add, Matrix.mulVec_sub, dotProduct_add, add_dotProduct,
    dotProduct_sub, sub_dotProduct]
  ring

theorem integral_dualityDefect_parallelogram_pair [NeZero d]
    {P : Measure (CoefficientField d Λ)} [IsFiniteMeasure P] (hΛ : 1 ≤ Λ) {U : Set (Vec d)}
    (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty)
    (p q p' q' : Vec d) :
    ∫ a, dualityDefect a U (p + p') (q + q') ∂P + ∫ a, dualityDefect a U (p - p') (q - q') ∂P =
      2 * ∫ a, dualityDefect a U p q ∂P + 2 * ∫ a, dualityDefect a U p' q' ∂P := by
  have hi := fun x y : Vec d =>
    integrable_dualityDefect_all (P := P) (zero_le_one.trans hΛ) hUo hUb hUc hne x y
  rw [← integral_add (hi _ _) (hi _ _), ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hi _ _).const_mul _) ((hi _ _).const_mul _)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun a =>
    dualityDefect_parallelogram_pair a hUo hUb hUc hne p q p' q')

/-- `E[J(U, tp, tq)] = t² E[J(U, p, q)]`. -/
theorem integral_dualityDefect_smul_smul [NeZero d] {P : Measure (CoefficientField d Λ)}
    {U : Set (Vec d)} (hUo : IsOpen U) (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U)
    (hne : U.Nonempty) (t : ℝ) (p q : Vec d) :
    ∫ a, dualityDefect a U (t • p) (t • q) ∂P = t ^ 2 * ∫ a, dualityDefect a U p q ∂P := by
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun a =>
    dualityDefect_smul_smul a hUo hUb hUc hne t p q)

/-- A nonnegative function with the parallelogram identity and `f(tx) = t² f(x)` (a nonnegative
quadratic form) satisfies `f(w) ≤ 2^d Σᵢ f(eᵢ)` for `|w| ≤ 1` (fill). -/
theorem quadratic_le_two_pow_sum {f : Vec d → ℝ} (h0 : ∀ x, 0 ≤ f x)
    (hpar : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y)
    (hs : ∀ (t : ℝ) x, f (t • x) = t ^ 2 * f x) {w : Vec d} (hw : euclideanSq w ≤ 1) :
    f w ≤ 2 ^ d * ∑ i, f (unitVector i) := by
  have hsum_le : ∀ (s : Finset (Fin d)) (v : Fin d → Vec d),
      f (∑ i ∈ s, v i) ≤ 2 ^ s.card * ∑ i ∈ s, f (v i) := by
    intro s v
    induction s using Finset.induction_on with
    | empty =>
      have h := hpar 0 0
      simp only [add_zero, sub_self] at h
      simp only [Finset.sum_empty, mul_zero]
      linarith [h0 0]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.card_insert_of_notMem hj, pow_succ]
      have hpar' := hpar (v j) (∑ i ∈ s, v i)
      have h1 := h0 (v j - ∑ i ∈ s, v i)
      have hS : 0 ≤ ∑ i ∈ s, f (v i) := Finset.sum_nonneg fun i _ => h0 _
      have h2 : (1 : ℝ) ≤ 2 ^ s.card := one_le_pow₀ (by norm_num)
      nlinarith [h0 (v j)]
  have hsum : ∑ i, w i • unitVector i = w := by
    ext j; simp [unitVector, Pi.single_apply, Finset.sum_apply]
  have h := hsum_le Finset.univ (fun i => w i • unitVector i)
  rw [hsum, Finset.card_univ, Fintype.card_fin] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity))
  rw [hs]
  have h1 : w i ^ 2 ≤ 1 := (sq_apply_le_euclideanSq' w i).trans hw
  nlinarith [h0 (unitVector i)]

/-- **(2.59)**: `F_n - F_{n+1} ≥ c τ_n`, with `c = 2^{-d}` (AKM 4621-4649). (2.46) on
`□_{n+1}` gives (2.60) `F_{n+1} ≤ Σᵢ E[J(□_{n+1}, eᵢ, ā_n eᵢ)]`; the split `J = μ + μ* - p·q`
gives `F_n - F_{n+1} ≥ Σᵢ (Δμ(eᵢ) + Δμ*(ā_n eᵢ))`, with `Δμ(p) = E[μ(□_n, p)] - E[μ(□_{n+1}, p)]`
and `Δμ*(q) = E[μ*(□_n, q)] - E[μ*(□_{n+1}, q)]`. These are nonnegative quadratic forms (fill:
subadditivity), so their suprema over `B₁` are at most `2^d` times these sums, using
`|ā_n⁻¹ q| ≤ |q|` from (2.42); and `τ_n ≤ sup_p Δμ(p) + sup_q Δμ*(q)`. -/
theorem additivityDefect_le_two_pow_mul_propIterF_sub [NeZero d]
    {P : Measure (CoefficientField d Λ)} (hP : LawHypotheses P) (hΛ : 1 ≤ Λ) (n : ℕ) :
    additivityDefect P n ≤ 2 ^ d * (propIterF P n - propIterF P (n + 1)) := by
  have : IsProbabilityMeasure P := hP.1
  have hΛ0 : 0 ≤ Λ := zero_le_one.trans hΛ
  have hΛpos : 0 < Λ := zero_lt_one.trans_le hΛ
  have hUo := isOpen_triadicCube' (d := d) n
  have hUb := isBounded_triadicCube (d := d) n
  have hUc := convex_triadicCube (d := d) n
  have hne := triadicCube_nonempty (d := d) n
  have hVo := isOpen_triadicCube' (d := d) (n + 1)
  have hVb := isBounded_triadicCube (d := d) (n + 1)
  have hVc := convex_triadicCube (d := d) (n + 1)
  have hVne := triadicCube_nonempty (d := d) (n + 1)
  obtain ⟨A, hA⟩ : ∃ A, A = averagedDualMatrix P (triadicCube d n) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Vec d → Vec d → ℝ, ∀ p q, G p q =
      ∫ a, dualityDefect a (triadicCube d n) p q ∂P -
        ∫ a, dualityDefect a (triadicCube d (n + 1)) p q ∂P := ⟨_, fun _ _ => rfl⟩
  obtain ⟨dμ, hdμdef⟩ : ∃ f : Vec d → ℝ, ∀ p, f p =
      ∫ a, dirichletEnergy a (triadicCube d n) p ∂P -
        ∫ a, dirichletEnergy a (triadicCube d (n + 1)) p ∂P := ⟨_, fun _ => rfl⟩
  obtain ⟨dμs, hdμsdef⟩ : ∃ f : Vec d → ℝ, ∀ q, f q =
      ∫ a, dualEnergy a (triadicCube d n) q ∂P -
        ∫ a, dualEnergy a (triadicCube d (n + 1)) q ∂P := ⟨_, fun _ => rfl⟩
  -- the split `J = μ + μ* - p·q` (AKM 4640)
  have hsplit : ∀ p q, G p q = dμ p + dμs q := fun p q => by
    rw [hG, hdμdef, hdμsdef, integral_dualityDefect_eq_energies hΛ0 hUo hUb hUc hne p q,
      integral_dualityDefect_eq_energies hΛ0 hVo hVb hVc hVne p q]
    ring
  have e0 : ∀ m : ℕ, ∫ a, dirichletEnergy a (triadicCube d m) 0 ∂P = 0 := fun m => by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun a => dirichletEnergy_zero a
      (volume_triadicCube_ne_zero d m) (volume_triadicCube_ne_top d m) hΛ0), integral_zero]
  have e0s : ∀ m : ℕ, ∫ a, dualEnergy a (triadicCube d m) 0 ∂P = 0 := fun m => by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun a => dualEnergy_zero_load a
      (isOpen_triadicCube' m) (isBounded_triadicCube m) (convex_triadicCube m)
      (triadicCube_nonempty m)), integral_zero]
  have hμ0 : dμ 0 = 0 := by rw [hdμdef, e0, e0, sub_zero]
  have hμs0 : dμs 0 = 0 := by rw [hdμsdef, e0s, e0s, sub_zero]
  have hdμG : ∀ p, dμ p = G p 0 := fun p => by rw [hsplit, hμs0, add_zero]
  have hdμsG : ∀ q, dμs q = G 0 q := fun q => by rw [hsplit, hμ0, zero_add]
  -- `G` is a nonnegative quadratic form in `(p, q)`
  have hG0 : ∀ p q, 0 ≤ G p q := fun p q => by
    rw [hG]
    exact sub_nonneg.mpr (integral_dualityDefect_succ_le hP hΛ n p q)
  have hGpar : ∀ p q p' q', G (p + p') (q + q') + G (p - p') (q - q') =
      2 * G p q + 2 * G p' q' := by
    intro p q p' q'
    simp only [hG]
    have h1 := integral_dualityDefect_parallelogram_pair (P := P) hΛ hUo hUb hUc hne p q p' q'
    have h2 := integral_dualityDefect_parallelogram_pair (P := P) hΛ hVo hVb hVc hVne p q p' q'
    linarith
  have hGs : ∀ (t : ℝ) p q, G (t • p) (t • q) = t ^ 2 * G p q := by
    intro t p q
    simp only [hG]
    rw [integral_dualityDefect_smul_smul hUo hUb hUc hne,
      integral_dualityDefect_smul_smul hVo hVb hVc hVne]
    ring
  -- the bound of `sup_p (E μ_n - E μ_{n+1})` (AKM 4644, fill)
  have hbμ : ∀ p ∈ originBall d 1, dμ p ≤ 2 ^ d * ∑ i, dμ (unitVector i) := fun p hp =>
    quadratic_le_two_pow_sum (f := dμ) (fun x => by rw [hdμG]; exact hG0 _ _)
      (fun x y => by
        simp only [hdμG]
        have h := hGpar x 0 y 0
        simp only [add_zero, sub_self] at h
        exact h)
      (fun t x => by
        simp only [hdμG]
        have h := hGs t x 0
        rwa [smul_zero] at h)
      (euclideanSq_lt_one_of_mem_originBall hp).le
  -- the bound of `sup_q (E μ*_n - E μ*_{n+1})`, with `q = ā_n w`, `|w| ≤ |q|` by (2.42)
  have hbN := expectedDualInvMatrix_bounds P hUo hUb hUc hne hΛ
  obtain ⟨hdet, -⟩ := inv_mulVec_bounds (expectedDualInvMatrix_transpose P hUo hUb hUc hne)
    (inv_pos.mpr hΛpos) (inv_le_one_of_one_le₀ hΛ) (fun p => (hbN p).1)
    (fun p => by simpa using (hbN p).2)
  have hbμs : ∀ q ∈ originBall d 1, dμs q ≤ 2 ^ d * ∑ i, dμs (A.mulVec (unitVector i)) :=
    fun q hq => by
      obtain ⟨w, hw⟩ : ∃ w, w = (expectedDualInvMatrix P (triadicCube d n)).mulVec q :=
        ⟨_, rfl⟩
      have hAw : A.mulVec w = q := by
        rw [hw, hA, averagedDualMatrix, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
          Matrix.one_mulVec]
      have hN : euclideanSq ((expectedDualInvMatrix P (triadicCube d n)).mulVec q) ≤
          1 ^ 2 * euclideanSq q :=
        euclideanSq_mulVec_le_of_dot_le (expectedDualInvMatrix_transpose P hUo hUb hUc hne)
          (fun v => (mul_nonneg (inv_nonneg.mpr hΛ0) (euclideanSq_nonneg v)).trans (hbN v).1)
          (fun v => by rw [one_mul]; exact (hbN v).2) q
      have hw1 : euclideanSq w ≤ 1 := by
        rw [one_pow, one_mul] at hN
        rw [hw]
        linarith [euclideanSq_lt_one_of_mem_originBall hq]
      rw [← hAw]
      exact quadratic_le_two_pow_sum (f := fun x => dμs (A.mulVec x))
        (fun x => by rw [hdμsG]; exact hG0 _ _)
        (fun x y => by
          simp only [Matrix.mulVec_add, Matrix.mulVec_sub, hdμsG]
          have h := hGpar 0 (A.mulVec x) 0 (A.mulVec y)
          simp only [add_zero, sub_self] at h
          exact h)
        (fun t x => by
          simp only [Matrix.mulVec_smul, hdμsG]
          have h := hGs t 0 (A.mulVec x)
          rwa [smul_zero] at h)
        hw1
  -- `τ_n ≤ sup_p (E μ_n - E μ_{n+1}) + sup_q (E μ*_n - E μ*_{n+1})` (AKM 4644-4647)
  have : Nonempty (originBall d 1) := ⟨⟨0, zero_mem_originBall⟩⟩
  have hb1 : BddAbove (Set.range fun p : originBall d 1 => dμ p) := by
    refine ⟨2 ^ d * ∑ i, dμ (unitVector i), ?_⟩
    rintro _ ⟨p, rfl⟩
    exact hbμ p p.2
  have hb2 : BddAbove (Set.range fun q : originBall d 1 => dμs q) := by
    refine ⟨2 ^ d * ∑ i, dμs (A.mulVec (unitVector i)), ?_⟩
    rintro _ ⟨q, rfl⟩
    exact hbμs q q.2
  have hτ : additivityDefect P n ≤
      (⨆ p : originBall d 1, dμ p) + ⨆ q : originBall d 1, dμs q := by
    unfold additivityDefect
    refine ciSup_le fun pq => ?_
    rw [← hG, hsplit]
    exact add_le_add (le_ciSup hb1 pq.1) (le_ciSup hb2 pq.2)
  -- (2.60): (2.46) on `□_{n+1}` with `q = ā_n eᵢ`
  have hF : ∑ i, G (unitVector i) (A.mulVec (unitVector i)) ≤
      propIterF P n - propIterF P (n + 1) := by
    unfold propIterF
    rw [← hA, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := (integral_dualityDefect_bounds (P := P) hΛ hVo hVb hVc hVne (unitVector i)
      (A.mulVec (unitVector i))).1
    rw [hG]
    linarith
  calc additivityDefect P n ≤ (⨆ p : originBall d 1, dμ p) + ⨆ q : originBall d 1, dμs q := hτ
    _ ≤ 2 ^ d * ∑ i, dμ (unitVector i) + 2 ^ d * ∑ i, dμs (A.mulVec (unitVector i)) :=
        add_le_add (ciSup_le fun p => hbμ p p.2) (ciSup_le fun q => hbμs q q.2)
    _ = 2 ^ d * ∑ i, G (unitVector i) (A.mulVec (unitVector i)) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        simp only [hsplit]
    _ ≤ 2 ^ d * (propIterF P n - propIterF P (n + 1)) :=
        mul_le_mul_of_nonneg_left hF (by positivity)

end QSH
