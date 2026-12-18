import QuantitativeStochasticHomogenization.Ch03.Sec04FirstOrderCorrectors
import QuantitativeStochasticHomogenization.Ch04.Sec06.DilationPairing
import QuantitativeStochasticHomogenization.Ch04.Sec06.OsBoundClosure

/-!
# Passing to ε = 1/2 in (4.126)

Test the two vector fields against smooth functions before passing to the limit
and bound the measurable exponential moments by Fatou's lemma. The chosen datum,
constants and powers of ε are preserved.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace QSH.CorrectorHalf

variable {d : ℕ} {Λ : ℝ} {P : Measure (CoefficientField d Λ)}

/-- The bound following Theorem 4.24 for a scalar dual norm, summing over
the components of the corrector gradient and the centered flux. -/
def Estimate (N : (Vec d → ℝ) → ℝ≥0∞) (S : HomogenizationData P) (e : Vec d)
    (s : ℝ) (r : ℝ → ℝ) (ε : ℝ) : Prop :=
  ∃ Z : CoefficientField d Λ → ℝ, Measurable Z ∧ OsBound P Z s (r ε) ∧
    ∀ᵐ a ∂P,
      (∑ j : Fin d, N (fun x => (S.corrector e).grad a (ε⁻¹ • x) j)) +
      ∑ j : Fin d, N (fun x => ((a (ε⁻¹ • x)).mulVec
        (e + (S.corrector e).grad a (ε⁻¹ • x)) - S.homogenized.mulVec e) j) ≤
        ENNReal.ofReal (Z a)

/-- The lower semicontinuous dual norm passes to the right endpoint. -/
theorem extend (N : (Vec d → ℝ) → ℝ≥0∞)
    (hN : ∀ {f : Vec d → ℝ}, LocallyIntegrable f volume →
      ∀ {u : ℕ → ℝ}, (∀ n, 1 / 4 ≤ u n) → Tendsto u atTop (𝓝 (1 / 2)) →
        N (fun x => f ((1 / 2 : ℝ)⁻¹ • x)) ≤
          liminf (fun n => N (fun x => f ((u n)⁻¹ • x))) atTop)
    (S : HomogenizationData P) (e : Vec d) (s : ℝ) (r : ℝ → ℝ)
    (hr : ContinuousAt r (1 / 2)) (hp : 0 < r (1 / 2))
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 → Estimate N S e s r ε) :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → Estimate N S e s r ε := by
  intro ε hε hε'
  rcases hε'.lt_or_eq with hlt | rfl
  · exact h ε hε hlt
  obtain ⟨u, -, hu, ht⟩ := exists_seq_strictMono_tendsto' (by norm_num : (1 : ℝ) / 4 < 1 / 2)
  have hu' : ∀ n, 1 / 4 ≤ u n := fun n => (hu n).1.le
  have hh := fun n => h (u n) (lt_trans (by norm_num) (hu n).1) (hu n).2
  unfold Estimate at hh ⊢
  choose Z _hm ho ha using hh
  refine exists_osBound_of_le_liminf hp (hr.tendsto.comp ht) ho ?_
  filter_upwards [ae_all_iff.mpr ha, (S.corrector e).weak_gradient,
    (S.corrector e).harmonic] with a haz hg hf
  have hgrad (j : Fin d) := hN (locallyIntegrableOn_univ.mp (hg j).2.1) hu' ht
  have hflux (j : Fin d) := hN ((locallyIntegrableOn_univ.mp (hf.1 j)).sub
    (locallyIntegrable_const (S.homogenized.mulVec e j))) hu' ht
  exact (sum_add_sum_le_liminf hgrad hflux).trans
    (liminf_le_liminf (Eventually.of_forall haz))

end QSH.CorrectorHalf
