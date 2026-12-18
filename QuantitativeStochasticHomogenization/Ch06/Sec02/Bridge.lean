import QuantitativeStochasticHomogenization.Ch06.Sec02.Statements
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorMeasurability
import QuantitativeStochasticHomogenization.Ch03.Sec04.CorrectorLinearizedWeakData
import QuantitativeStochasticHomogenization.Ch04.Sec03.Lemma413Sup
import QuantitativeStochasticHomogenization.Ch02.Sec01.Theorem24
import QuantitativeStochasticHomogenization.Ch02.Sec03.HomogenizedInverse
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorExistence
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPoissonZero
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorLinearFamily
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorSkewRepresentative
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitEllipticity
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorUnitHomogenized
import QuantitativeStochasticHomogenization.Ch03.Sec04.Lemma316Corrector
import QuantitativeStochasticHomogenization.Ch06.Sec01.FluxCorrectorPrinted

/-!
# Section 6.2: the stochastic input of Theorem 6.4

Armstrong-Kuusi-Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Chapter 6, Section 6.2.

Theorem 6.4 is deterministic in the data `a`, `ā`, `φ_e`, `S_e` of `CorrectorData`. This file
supplies them almost surely for a random coefficient field:

* `homogenizedMatrix_symmetric_elliptic`: the homogenized matrix `ā` of a law satisfying
  `LawHypotheses` is symmetric and satisfies `|ξ|² ≤ ξ·āξ ≤ Λ|ξ|²`, the hypotheses on `aBar` in
  `theorem_6_4_statement`;
* `ae_nonempty_correctorData`: for `d ≥ 2`, `Λ ≥ 1` and almost every `a`, there are correctors
  and skew-symmetric flux correctors for every unit slope `e` (`CorrectorData a ā`).

The data for a general slope is built from the `d` coordinate slopes: the correctors `φ_{e_k}` and
the skew representatives of the flux correctors `S_{e_k}` are linearly combined, `φ_e = ∑ₖ eₖ φ_{eₖ}`
and `S_e = ∑ₖ eₖ S_{eₖ}`, so only countably many almost-sure events enter. For `Λ > 1` the
coordinate correctors come from the homogenization data of the law and the flux correctors from
Lemma 6.1; for `Λ = 1` the field is the identity matrix, `ā = 1`, and all correctors vanish.
-/

open MeasureTheory

noncomputable section

namespace QSH

variable {d : ℕ} {Λ : ℝ} {P : Measure (CoefficientField d Λ)}

/-! ## The homogenized matrix -/

/-- The homogenized matrix `ā` of a law satisfying `LawHypotheses` is symmetric and satisfies
`|ξ|² ≤ ξ·āξ ≤ Λ|ξ|²`: the hypotheses on `aBar` of `theorem_6_4_statement`. -/
theorem homogenizedMatrix_symmetric_elliptic (hΛ : 1 ≤ Λ) (hP : LawHypotheses P) :
    (homogenizedMatrix P).transpose = homogenizedMatrix P ∧
      ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ ((homogenizedMatrix P).mulVec ξ) ∧
        dot ξ ((homogenizedMatrix P).mulVec ξ) ≤ Λ * euclideanSq ξ :=
  ⟨homogenizedMatrix_transpose hP (by linarith), fun ξ =>
    ⟨euclideanSq_le_dot_homogenizedMatrix hP (by linarith) ξ,
      (homogenizedMatrix_dot_bounds hP (by linarith) ξ).2⟩⟩

/-! ## Linear combinations of the coordinate flux correctors -/

/-- A finite combination of weak divergences: `div (∑ cᵢ Fᵢ) = ∑ cᵢ hᵢ`. -/
private theorem hasWeakDivergence_sum_smul {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    {F : ι → Vec d → Vec d} {h : ι → Vec d → ℝ}
    (H : ∀ i ∈ s, HasWeakDivergence Set.univ (F i) (h i)) :
    HasWeakDivergence Set.univ (fun x => ∑ i ∈ s, c i • F i x) (fun x => ∑ i ∈ s, c i * h i x) := by
  classical
  revert H
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simpa only [Finset.sum_empty] using hasWeakDivergence_const (0 : Vec d)
  | insert i s hi ih =>
    intro H
    have h1 := hasWeakDivergence_add
      (hasWeakDivergence_const_smul (H i (Finset.mem_insert_self i s)) (c i))
      (ih fun j hj => H j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using h1

/-- The rows of the linearly combined flux correctors have the divergence of the identity (6.6)
for the combined slope, if the coordinate flux correctors have it for the coordinate slopes. -/
private theorem hasWeakDivergence_linearizedFluxCorrector_row (H : HomogenizationData P)
    (S : ∀ i : Fin d, FluxCorrector (H.corrector (unitVector i))) (a : CoefficientField d Λ)
    (hdiv : ∀ i j : Fin d, HasWeakDivergence Set.univ (fun x k => (S i).potential a x j k)
      (fun x => ((a x).mulVec (unitVector i + (H.corrector (unitVector i)).grad a x)) j -
        (H.homogenized.mulVec (unitVector i)) j))
    (e : Vec d) (j : Fin d) :
    HasWeakDivergence Set.univ (fun x k => (H.linearizedFluxCorrector S e).potential a x j k)
      (fun x => ((a x).mulVec (e + (H.linearize.corrector e).grad a x)) j -
        (H.homogenized.mulVec e) j) := by
  classical
  have h := hasWeakDivergence_sum_smul Finset.univ (fun i => e i) (fun i _ => hdiv i j)
  refine h.congr_ae (Filter.Eventually.of_forall fun x => ?_)
    (Filter.Eventually.of_forall fun x => ?_)
  · funext k
    simp only [HomogenizationData.linearizedFluxCorrector_potential, Matrix.sum_apply,
      Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · have he : e + (H.linearize.corrector e).grad a x =
        ∑ i : Fin d, e i • (unitVector i + (H.corrector (unitVector i)).grad a x) := by
      rw [HomogenizationData.linearize_grad]
      simp only [smul_add, Finset.sum_add_distrib, sum_smul_unitVector_eq]
    have hbar : H.homogenized.mulVec e =
        ∑ i : Fin d, e i • H.homogenized.mulVec (unitVector i) := by
      calc H.homogenized.mulVec e = H.homogenized.mulVec (∑ i : Fin d, e i • unitVector i) := by
            rw [sum_smul_unitVector_eq]
        _ = _ := by
            rw [Matrix.mulVec_sum]
            exact Finset.sum_congr rfl fun i _ => Matrix.mulVec_smul _ _ _
    beta_reduce
    rw [he, hbar]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, mul_sub, Finset.sum_sub_distrib]

/-- Linear combinations of skew-symmetric coordinate flux potentials are skew-symmetric. -/
private theorem linearizedFluxCorrector_potential_swap (H : HomogenizationData P)
    (S : ∀ i : Fin d, FluxCorrector (H.corrector (unitVector i)))
    (hskew : ∀ (i : Fin d) (a : CoefficientField d Λ) (x : Vec d) (j k : Fin d),
      (S i).potential a x k j = -(S i).potential a x j k)
    (e : Vec d) (a : CoefficientField d Λ) (x : Vec d) (j k : Fin d) :
    (H.linearizedFluxCorrector S e).potential a x k j =
      -(H.linearizedFluxCorrector S e).potential a x j k := by
  simp only [HomogenizationData.linearizedFluxCorrector_potential, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hskew i a x j k]; ring

/-! ## Correctors almost surely -/

/-- For `Λ > 1`, almost surely there is `CorrectorData a ā`, built from the correctors of the
homogenization data of the law and the skew representatives of the flux correctors of the
coordinate slopes. -/
private theorem ae_nonempty_correctorData_of_one_lt (hd : 2 ≤ d) (hΛ : 1 < Λ)
    (hP : LawHypotheses P) : ∀ᵐ a ∂P, Nonempty (CorrectorData a (homogenizedMatrix P)) := by
  classical
  obtain ⟨H⟩ := homogenizationDataExists d hd Λ hΛ P hP
  have hH : H.homogenized = homogenizedMatrix P :=
    H.homogenized_eq_homogenizedMatrix hP (by linarith)
  have hunit (i : Fin d) : euclideanNorm (unitVector i) = 1 := by
    simp [euclideanNorm, euclideanSq, dot, unitVector, Pi.single_apply]
  obtain ⟨T⟩ : Nonempty (∀ i : Fin d, FluxCorrector (H.corrector (unitVector i))) :=
    ⟨fun i => Classical.choice
      (nonempty_fluxCorrector_printed hd hΛ hP (hunit i) (H.corrector (unitVector i)))⟩
  have hdiv : ∀ᵐ a ∂P, ∀ i j : Fin d,
      HasWeakDivergence Set.univ (fun x k => (T i).skew.potential a x j k)
        (fun x => ((a x).mulVec (unitVector i + (H.corrector (unitVector i)).grad a x)) j -
          (H.homogenized.mulVec (unitVector i)) j) := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [(T i).ae_hasWeakDivergence_homogenized_all_slopes hd hΛ hP H,
      (T i).ae_add_transpose_eq_const] with a ha hsym j
    exact hasWeakDivergence_skew_row (σ := fun x => (T i).potential a x)
      (f := fun j x => ((a x).mulVec (unitVector i + (H.corrector (unitVector i)).grad a x)) j -
        (H.homogenized.mulVec (unitVector i)) j) ha hsym j
  rw [← hH]
  filter_upwards [H.linearize_weak_data, H.ae_linearizedFluxCorrector fun i => (T i).skew,
    hdiv] with a hlin hfl hdv
  exact ⟨{
    φ := fun e => (H.linearize.corrector e).potential a
    Dφ := fun e => (H.linearize.corrector e).grad a
    S := fun e => (H.linearizedFluxCorrector (fun i => (T i).skew) e).potential a
    DS := fun e i j => (H.linearizedFluxCorrector (fun i => (T i).skew) e).grad a i j
    corrector_h1 := fun e _ => ⟨(hlin e).2.1, (hlin e).1⟩
    corrector_divergence := fun e _ => (hlin e).2.2
    flux_h1 := fun e _ i j => ⟨fun R hR => (hfl e).2.1 R hR i j, (hfl e).1 i j⟩
    flux_skew := fun e _ x i j =>
      linearizedFluxCorrector_potential_swap H (fun i => (T i).skew)
        (fun i a x j k => (T i).skew_potential_apply_swap a x j k) e a x i j
    flux_divergence := fun e _ j =>
      hasWeakDivergence_linearizedFluxCorrector_row H (fun i => (T i).skew) a hdv e j }⟩

/-- At unit ellipticity the coefficient field is the identity, `ā = 1`, and the zero potentials
form `CorrectorData`. -/
private theorem nonempty_correctorData_of_unit {P : Measure (CoefficientField d 1)}
    (hP : LawHypotheses P) (a : CoefficientField d 1) :
    Nonempty (CorrectorData a (homogenizedMatrix P)) := by
  have hbar : homogenizedMatrix P = 1 := by
    refine eq_of_forall_dot_mulVec_eq (homogenizedMatrix_transpose hP zero_le_one)
      Matrix.transpose_one fun e => ?_
    have h1 := euclideanSq_le_dot_homogenizedMatrix hP zero_le_one e
    have h2 := (homogenizedMatrix_dot_bounds hP zero_le_one e).2
    rw [Matrix.one_mulVec]
    exact le_antisymm (by simpa only [one_mul, euclideanSq] using h2) h1
  rw [hbar]
  exact ⟨{
    φ := fun _ _ => 0
    Dφ := fun _ _ => 0
    S := fun _ _ => 0
    DS := fun _ _ _ _ => 0
    corrector_h1 := fun _ _ => ⟨fun _ _ => ⟨MemLp.zero, MemLp.zero⟩, hasWeakGradient_const 0⟩
    corrector_divergence := fun e _ =>
      (hasWeakDivergence_const e).congr_ae (Filter.Eventually.of_forall fun x => by
        simp [a.eq_one_of_unit_ellipticity x]) (ae_eq_refl _)
    flux_h1 := fun _ _ _ _ => ⟨fun _ _ => ⟨MemLp.zero, MemLp.zero⟩, hasWeakGradient_const 0⟩
    flux_skew := fun _ _ _ _ _ => by simp
    flux_divergence := fun e _ j =>
      (hasWeakDivergence_const (0 : Vec d)).congr_ae (Filter.Eventually.of_forall fun x => by
        funext k; simp) (Filter.Eventually.of_forall fun x => by
          simp [a.eq_one_of_unit_ellipticity x]) }⟩

/-- **The stochastic input of Theorem 6.4.** For `d ≥ 2`, `Λ ≥ 1` and a law `P` satisfying
`LawHypotheses`, almost every coefficient field `a` has correctors `φ_e` and skew-symmetric flux
correctors `S_e` for every unit slope `e` (`CorrectorData a ā`, with `ā` the homogenized matrix
of `P`). -/
theorem ae_nonempty_correctorData (hd : 2 ≤ d) (hΛ : 1 ≤ Λ) (hP : LawHypotheses P) :
    ∀ᵐ a ∂P, Nonempty (CorrectorData a (homogenizedMatrix P)) := by
  rcases hΛ.eq_or_lt with rfl | hlt
  · exact Filter.Eventually.of_forall fun a => nonempty_correctorData_of_unit hP a
  · exact ae_nonempty_correctorData_of_one_lt hd hlt hP

/-- **Theorem 6.4 for a random coefficient field**: the hypotheses of `theorem_6_4_statement` on
`aBar = ā` hold, and almost every `a` has `CorrectorData a ā`. -/
theorem homogenizedMatrix_hypotheses_and_ae_correctorData (hd : 2 ≤ d) (hΛ : 1 ≤ Λ)
    (hP : LawHypotheses P) :
    ((homogenizedMatrix P).transpose = homogenizedMatrix P ∧
      ∀ ξ : Vec d, euclideanSq ξ ≤ dot ξ ((homogenizedMatrix P).mulVec ξ) ∧
        dot ξ ((homogenizedMatrix P).mulVec ξ) ≤ Λ * euclideanSq ξ) ∧
    ∀ᵐ a ∂P, Nonempty (CorrectorData a (homogenizedMatrix P)) :=
  ⟨homogenizedMatrix_symmetric_elliptic hΛ hP, ae_nonempty_correctorData hd hΛ hP⟩

end QSH
