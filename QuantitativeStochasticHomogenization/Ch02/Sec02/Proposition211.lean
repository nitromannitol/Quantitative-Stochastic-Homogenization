import QuantitativeStochasticHomogenization.Ch02.Sec01.Theorem24Prelim
import QuantitativeStochasticHomogenization.Ch02.Sec02.Proposition211Iteration5

/-!
# Proposition 2.11: the rate of `E[J(□_n, p, ā p)]`

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 2.2, Proposition 2.11, (2.29): for `d ≥ 2` there are `α(d, Λ) ∈ (0, ½]` and `C(d, Λ) < ∞`
such that, for every law satisfying (0.10)–(0.11) and every `n ∈ ℕ`,
`sup_{p ∈ B₁} E[J(□_n, p, ā p)] ≤ C 3^{-nα}` (`proposition_2_11`).

The proof is the printed one (pp. 58–61), in the modules `Proposition211Iteration` to
`Proposition211Iteration5`: the quantities `E_n`, `F_n` with `ā_n` (2.56)-(2.58), (2.59), the
contraction (2.61) from Lemma 2.16, the iteration, (2.44), (2.63), Lemma 2.7 and the comparison
with Definition 1.2 (`propIter_estimate_2_29`).

Also here: by the completed square (2.12), `J(U, p, ā p) ≤ ½ (1 + C) (|a(U) - ā| + |a*(U) - ā|)`
for `p ∈ B₁` (`dualityDefect_homogenizedMatrix_le`), and `X ≤ A + O₁(θ)` gives `E[X] ≤ A + 2θ`
(`OsBound.integral_le_add_two_mul`).
-/

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ}

open BaseExponent

/-- **The expectation from `X ≤ A + O₁(θ)`**: `E[X] ≤ A + 2θ`. -/
theorem OsBound.integral_le_add_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {A θ : ℝ} (h : OsBound P (fun ω => X ω - A) 1 θ)
    (hX : Integrable X P) : ∫ ω, X ω ∂P ≤ A + 2 * θ := by
  obtain ⟨hm, hs, hθ, hint⟩ := h
  have e : ∀ ω, max (max (X ω - A) 0) 0 = max (X ω - A) 0 := fun ω =>
    max_eq_left (le_max_right _ _)
  have hY : OsBound P (fun ω => max (X ω - A) 0) 1 θ :=
    ⟨hm.max measurable_const, hs, hθ, by simpa only [e] using hint⟩
  obtain ⟨hYi, hYle⟩ := hY.integrable_and_integral_le le_rfl fun ω => le_max_right _ _
  have hle : ∀ ω, X ω ≤ A + max (X ω - A) 0 := fun ω => by
    have := le_max_left (X ω - A) 0
    linarith
  have hAY : Integrable (fun ω => A + max (X ω - A) 0) P := (integrable_const A).add hYi
  have h2 := integral_mono hX hAY hle
  rw [integral_add (integrable_const A) hYi, integral_const, probReal_univ,
    one_smul] at h2
  linarith

/-- **`J(U, p, ā p)` by the matrices**: for `p ∈ B₁`,
`0 ≤ J(U, p, ā p) ≤ ½ (1 + C) (|a(U) - ā| + |a*(U) - ā|)` with `C = structuralMatrixConst d Λ`. -/
theorem dualityDefect_homogenizedMatrix_le [NeZero d] {P : Measure (CoefficientField d Λ)}
    (hP : LawHypotheses P) (a : CoefficientField d Λ) {U : Set (Vec d)} (hUo : IsOpen U)
    (hUb : Bornology.IsBounded U) (hUc : Convex ℝ U) (hne : U.Nonempty) {p : Vec d}
    (hp : p ∈ originBall d 1) :
    0 ≤ dualityDefect a U p ((homogenizedMatrix P).mulVec p) ∧
      dualityDefect a U p ((homogenizedMatrix P).mulVec p) ≤
        (1 / 2 : ℝ) * (1 + structuralMatrixConst d Λ) *
          (frobeniusNorm (coarseMatrix a U - homogenizedMatrix P) +
            frobeniusNorm (coarseDualMatrix a U - homogenizedMatrix P)) := by
  set A := homogenizedMatrix P with hA
  set M := coarseMatrix a U with hM
  set N := coarseDualMatrix a U with hN
  have hU0 : volume U ≠ 0 := (hUo.measure_pos volume hne).ne'
  have h0 : 0 ≤ dualityDefect a U p (A.mulVec p) := by
    have := dot_le_dirichletEnergy_add_dualEnergy a hUb hU0 p (A.mulVec p)
    unfold dualityDefect
    linarith
  refine ⟨h0, ?_⟩
  have hJ := dualityDefect_eq_completedSquare_convex a hUo hUb hUc hne p (A.mulVec p)
  have hp1 := euclideanSq_le_one_of_mem_originBall hp
  have hp0 := euclideanSq_nonneg p
  have e1 : dot p (M.mulVec p) - dot p (N.mulVec p) =
      dot p ((M - A).mulVec p) - dot p ((N - A).mulVec p) := by
    simp only [Matrix.sub_mulVec, dot_sub_right_eq]
    ring
  have h1 := abs_dot_mulVec_le_frobeniusNorm (M - A) p
  have h2 := abs_dot_mulVec_le_frobeniusNorm (N - A) p
  have h3 := dot_coarseDualInvMatrix_le_convex a hUo hUb hUc hne (A.mulVec p - N.mulVec p)
  have e2 : euclideanSq (A.mulVec p - N.mulVec p) = euclideanSq ((N - A).mulVec p) := by
    simp only [euclideanSq, dot, Matrix.sub_mulVec, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h4 := euclideanSq_mulVec_le_frobeniusSq (N - A) p
  have hfN : frobeniusSq (N - A) = frobeniusNorm (N - A) ^ 2 :=
    (Real.sq_sqrt (frobeniusSq_nonneg _)).symm
  have hst := frobeniusNorm_sub_homogenizedMatrix_add_le hP a hUo hUb hUc hne
  have hfM0 : 0 ≤ frobeniusNorm (M - A) := Real.sqrt_nonneg _
  have hfN0 : 0 ≤ frobeniusNorm (N - A) := Real.sqrt_nonneg _
  have hNst : frobeniusNorm (N - A) ^ 2 ≤ structuralMatrixConst d Λ * frobeniusNorm (N - A) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith) hfN0
  have hfirst : dot p (M.mulVec p) - dot p (N.mulVec p) ≤
      frobeniusNorm (M - A) + frobeniusNorm (N - A) := by
    rw [e1]
    have a1 := (abs_le.mp h1).2
    have a2 := (abs_le.mp h2).1
    nlinarith
  have hsecond : dot (A.mulVec p - N.mulVec p)
      ((coarseDualInvMatrix a U).mulVec (A.mulVec p - N.mulVec p)) ≤
      structuralMatrixConst d Λ * frobeniusNorm (N - A) := by
    refine h3.trans ?_
    rw [e2]
    refine h4.trans ?_
    rw [hfN]
    have := mul_le_mul_of_nonneg_left hp1 (sq_nonneg (frobeniusNorm (N - A)))
    nlinarith
  rw [hJ]
  have hC0 := structuralMatrixConst_nonneg d Λ
  nlinarith

/-- **Proposition 2.11**, (2.29): for `d ≥ 2` and `Λ > 1` there are `α(d, Λ) ∈ (0, ½]` and
`C(d, Λ) < ∞` such that, for every law satisfying (0.10)–(0.11) and every `n ∈ ℕ`,
`sup_{p ∈ B₁} E[J(□_n, p, ā p)] ≤ C 3^{-nα}`, the supremum of a set bounded above of
expectations of integrable variables. -/
theorem proposition_2_11 (hd : 2 ≤ d) (hΛ : 1 < Λ) :
    ∃ α C : ℝ, 0 < α ∧ α ≤ 1 / 2 ∧ 0 ≤ C ∧
      ∀ P : Measure (CoefficientField d Λ), LawHypotheses P → ∀ n : ℕ,
        (∀ p ∈ originBall d 1, Integrable (fun a =>
          dualityDefect a (triadicCube d n) p ((homogenizedMatrix P).mulVec p)) P) ∧
        BddAbove (Set.range fun p : originBall d 1 =>
          ∫ a, dualityDefect a (triadicCube d n) p ((homogenizedMatrix P).mulVec p) ∂P) ∧
        ⨆ p : originBall d 1,
            ∫ a, dualityDefect a (triadicCube d n) p ((homogenizedMatrix P).mulVec p) ∂P ≤
          C * (3 : ℝ) ^ (-((n : ℝ) * α)) := by
  have : NeZero d := ⟨by omega⟩
  exact propIter_estimate_2_29 Λ hΛ.le

end QSH
