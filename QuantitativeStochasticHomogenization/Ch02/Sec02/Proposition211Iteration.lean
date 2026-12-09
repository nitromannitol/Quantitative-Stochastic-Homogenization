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
  have hrq : r ⬝ᵥ M *ᵥ q = p ⬝ᵥ q := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM, hr]
  have hqr : q ⬝ᵥ M *ᵥ r = p ⬝ᵥ q := by rw [hr, dotProduct_comm]
  have hrr : r ⬝ᵥ M *ᵥ r = p ⬝ᵥ r := by rw [hr, dotProduct_comm]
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

end QSH
