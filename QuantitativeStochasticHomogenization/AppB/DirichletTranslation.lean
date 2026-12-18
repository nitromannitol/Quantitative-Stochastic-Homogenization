import QuantitativeStochasticHomogenization.AppB.HalfBallH2
import QuantitativeStochasticHomogenization.AppB.DifferenceQuotientH1
import QuantitativeStochasticHomogenization.Front.MultiIndexIterated

/-!
# Local translation estimate for the strip test in Proposition B.16

Apply the coordinate estimates for difference quotients to successive partial
translations. The hypothesis on the larger open set ensures that the resulting
energy remains local, even if the graph chart is rotated.
-/

open MeasureTheory Set
open scoped ENNReal

namespace QSH.Dirichlet

variable {d : ℕ} {u : Vec d → ℝ} {g : Vec d → Vec d} {U D : Set (Vec d)}

/-- Translate each coordinate on the portion of the larger open set allowing
both signs of that shift. -/
private theorem shift_coordinate (hU : IsOpen U) (hu : IsW1p U 2 u g)
    (hu' : MemLp u 2 volume) {w : Vec d} {t : ℝ} (k : Fin d) (hDm : MeasurableSet D)
    (hD : ∀ s, |s| ≤ |t| → ∀ x ∈ D, x + w + s • unitVector k ∈ U) :
    eLpNorm (fun x => u (x + w + t • unitVector k) - u (x + w)) 2 (volume.restrict D) ≤
      ENNReal.ofReal |t| * eLpNorm (fun x => g x k) 2 (volume.restrict U) := by
  by_cases h : t = 0
  · simp [h]
  let V := {y | y - w ∈ D}
  let F : Vec d → ℝ := fun y => u (y + t • unitVector k) - u y
  have hF : MemLp F 2 volume :=
    (hu'.comp_measurePreserving (measurePreserving_add_right volume (t • unitVector k))).sub hu'
  have hFD : eLpNorm (fun x => F (x + w)) 2 (volume.restrict D) ≤
      eLpNorm F 2 (volume.restrict V) := by
    have hV : MeasurableSet V := hDm.preimage (measurable_id.sub measurable_const)
    have hpres := (measurePreserving_add_right volume w).restrict_preimage hV
    have he := eLpNorm_comp_measurePreserving (p := 2) (hF.restrict V).aestronglyMeasurable hpres
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono
      (show D ⊆ (fun x => x + w) ⁻¹' V from fun x hx => by
        change x + w - w ∈ D
        rwa [add_sub_cancel_right]) le_rfl)).trans_eq he
  refine hFD.trans ?_
  have hq : F = t • differenceQuotient k t u := by
    funext y
    simp only [F, Pi.smul_apply, smul_eq_mul, differenceQuotient]
    field_simp
  rw [hq, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
  refine mul_le_mul_of_nonneg_left (hu.eLpNorm_differenceQuotient_le hU k ?_) (bot_le : (0 : ℝ≥0∞) ≤ _)
  intro s hs y hy
  simpa only [sub_add_cancel] using hD s hs (y - w) hy

/-- A local arbitrary-direction estimate, with a dimensional factor. -/
theorem shift_difference_sq (hU : IsOpen U) (hu : IsW1p U 2 u g)
    (hu' : MemLp u 2 volume) (hg : IntegrableOn (fun x => euclideanSq (g x)) U)
    (hDm : MeasurableSet D) (v : Vec d)
    (hD : ∀ x ∈ D, ∀ y : Vec d, ‖y‖ ≤ 2 * ‖v‖ → x + y ∈ U) :
    (∫ x in D, (u x - u (x - v)) ^ 2) ≤
      ((d : ℝ) * ‖v‖) ^ 2 * ∫ x in U, euclideanSq (g x) := by
  let w (s : Finset (Fin d)) : Vec d := ∑ j ∈ s, (-v j) • unitVector j
  have hw (s : Finset (Fin d)) (j : Fin d) :
      w s j = if j ∈ s then -v j else 0 := by
    by_cases hj : j ∈ s <;> simp [w, Finset.sum_apply, unitVector, Pi.single_apply, hj]
  have hw' (s : Finset (Fin d)) : ‖w s‖ ≤ ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    rw [hw]
    split
    · rw [norm_neg]
      exact norm_le_pi_norm v j
    · rw [norm_zero]
      exact norm_nonneg _
  let E := ∫ x in U, euclideanSq (g x)
  have hE : 0 ≤ E := integral_nonneg fun _ => euclideanSq_nonneg _
  have hcomp (j : Fin d) :
      eLpNorm (fun x => g x j) 2 (volume.restrict U) ≤ ENNReal.ofReal (Real.sqrt E) := by
    have hj := hu.2.1.eval j
    rw [eLpNorm_two_eq_ofReal_sqrt_integral_sq hj]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (integral_mono hj.integrable_sq hg ?_))
    intro x
    change (g x j)^2 ≤ euclideanSq (g x)
    unfold euclideanSq dot
    rw [sq]
    exact Finset.single_le_sum (f := fun i => g x i * g x i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  have hstep (s : Finset (Fin d)) :
      eLpNorm (fun x => u (x + w s) - u x) 2 (volume.restrict D) ≤
        ENNReal.ofReal ((s.card : ℝ) * ‖v‖ * Real.sqrt E) := by
    induction s using Finset.induction_on with
    | empty => simp [w]
    | @insert k s hks ih =>
      have ht : |-v k| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v k
      have hq := shift_coordinate hU hu hu' (w := w s) (t := -v k) k
        (D := D) hDm (fun t ht' x hx => by
          rw [add_assoc]
          apply hD x hx
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, norm_unitVector, mul_one, two_mul]
          exact add_le_add (hw' s) (ht'.trans ht))
      have hdecomp : (fun x => u (x + w (insert k s)) - u x) =
          (fun x => u (x + w s + (-v k) • unitVector k) - u (x + w s)) +
          (fun x => u (x + w s) - u x) := by
        funext x
        simp only [Pi.add_apply, w, Finset.sum_insert hks, add_comm ((-v k) • unitVector k),
          ← add_assoc, sub_add_sub_cancel]
      rw [hdecomp]
      refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
        ((add_le_add (hq.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ht) (hcomp k))) ih).trans ?_)
      rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
        Finset.card_insert_of_notMem hks, Nat.cast_add, Nat.cast_one]
      apply ENNReal.ofReal_le_ofReal
      exact le_of_eq (by ring)
  have hfull : w Finset.univ = -v := by ext j; simp [hw]
  have hfinal := hstep Finset.univ
  rw [hfull, Finset.card_univ, Fintype.card_fin] at hfinal
  have hmem : MemLp (fun x => u (x + -v) - u x) 2 (volume.restrict D) :=
    ((hu'.comp_measurePreserving (measurePreserving_add_right volume (-v))).sub hu').restrict D
  have hflip (x : Vec d) : (u x - u (x - v)) ^ 2 = (u (x + -v) - u x) ^ 2 := by
    rw [sub_eq_add_neg x v]
    ring
  simp_rw [hflip]
  refine integral_sq_le_of_eLpNorm_two_le hmem (mul_nonneg (sq_nonneg _) hE) ?_
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

end QSH.Dirichlet
