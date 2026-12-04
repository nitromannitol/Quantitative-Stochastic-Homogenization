import QuantitativeStochasticHomogenization.Ch11.Sec02.Maximizer
import QuantitativeStochasticHomogenization.Ch11.Sec02.MinimizerSolution
import QuantitativeStochasticHomogenization.Ch11.Sec03.MinimizerSubcubes

/-!
# The maximizer solves the equation, and the bound of `J` by the gradients

Armstrong–Kuusi–Mourrat, *Quantitative Stochastic Homogenization and Large-Scale Regularity*,
Section 11.3, proof of Lemma 11.7.

* `Lagrangian.IsMaximizer.isSolution`: the maximizer `u(·, U, q)` belongs to `L(U)`; the weak
  equation is the first variation (11.22) tested against smooth compactly supported functions,
  whose gradients have mean zero.
* `Lagrangian.dualityDefect_le_of_isMinimizer_of_isMaximizer`:
  `J(U, p, q) ≤ (Λ/2) ⨍_U |∇v(·, U, p) - ∇u(·, U, q)|²`, from the quadratic response (11.24) of
  the maximizer tested with the minimizer, using (11.47).
-/

open MeasureTheory

noncomputable section

namespace QSH

namespace Lagrangian

variable {d : ℕ} {Λ K : ℝ}

/-- The maximizer `u(·, U, q)` belongs to `L(U)`. -/
theorem IsMaximizer.isSolution {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {q : Vec d} {u : Vec d → ℝ}
    {g : Vec d → Vec d} (hu : L.IsMaximizer U q u g) : L.IsSolution U u g := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hg : MemLp g 2 (volume.restrict U) := hu.1.2.1
  refine ⟨⟨hu.1.2.2, fun V _ hVU => ⟨hu.1.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    hg.mono_measure (Measure.restrict_mono hVU le_rfl)⟩⟩, ?_⟩
  have hf := L.memLp_flux_comp hUt hg
  refine ⟨fun i => (show IntegrableOn (fun x => L.flux (g x) x i) U volume from
    (MemLp.eval hf i).integrable one_le_two).locallyIntegrableOn,
    locallyIntegrableOn_const (0 : ℝ), fun φ hφ => ?_⟩
  have h1 := hu.setAverage_dot_flux_eq hUb hU0 hφ.h01.h1
  have hz : (fun i => ⨍ x in U, gradient φ x i ∂volume) = 0 :=
    funext fun i => setAverage_gradient_eq_zero hφ i
  rw [hz, show dot q (0 : Vec d) = 0 by simp [dot], setAverage_eq, smul_eq_mul] at h1
  have h2 := (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hV.ne')
  simp only [zero_mul, integral_zero, neg_zero]
  rw [← h2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => dot_comm' _ _)

/-- **The bound of `J` by the gradients**: for the minimizer `v(·, U, p)` and the maximizer
`u(·, U, q)`, `J(U, p, q) ≤ (Λ/2) ⨍_U |∇v - ∇u|²`. -/
theorem dualityDefect_le_of_isMinimizer_of_isMaximizer {L : Lagrangian d Λ K} {U : Set (Vec d)}
    (hUb : Bornology.IsBounded U) (hU0 : volume U ≠ 0) {p q : Vec d} {v u : Vec d → ℝ}
    {gv gu : Vec d → Vec d} (hv : L.IsMinimizer U p v gv) (hu : L.IsMaximizer U q u gu) :
    L.dualityDefect U p q ≤ Λ / 2 * ⨍ x in U, euclideanSq (gv x - gu x) := by
  have hUt : volume U ≠ ⊤ := hUb.measure_lt_top.ne
  have hV : 0 < volume.real U := ENNReal.toReal_pos hU0 hUt
  have hfin : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hUt
  have hH := hv.h1 hUb
  have hg : MemLp gv 2 (volume.restrict U) := hH.2.1
  have hmean : ∀ i, ⨍ x in U, gv x i = p i := fun i => by
    have := hv.setAverage_sub_eq hU0 hUt gv hg i
    simp only [sub_self, average_zero] at this
    linarith
  have hdot : ⨍ x in U, dot q (gv x) = dot q p := by
    simp only [dot, setAverage_eq, smul_eq_mul]
    rw [integral_finsetSum _ fun i _ =>
      ((MemLp.eval hg i).integrable one_le_two).const_mul (q i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hmean i
    rw [setAverage_eq, smul_eq_mul] at this
    rw [integral_const_mul, ← this]
    ring
  have hsplit : ⨍ x in U, (-L.toFun (gv x) x + dot q (gv x)) =
      -L.mu U p + dot q p := by
    have h := integral_add (L.integrable_toFun_comp hUt hg).neg (integrable_dot_comp hUt q hg)
    simp only [Pi.neg_apply, integral_neg] at h
    rw [← hdot, ← hv.2]
    simp only [setAverage_eq, smul_eq_mul]
    rw [h]
    ring
  have key := (hu.quadraticResponse hUb hU0 hH).2
  rw [hsplit] at key
  unfold dualityDefect
  rw [dot_comm' p q]
  linarith

end Lagrangian

end QSH
