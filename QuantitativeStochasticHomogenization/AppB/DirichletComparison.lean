import QuantitativeStochasticHomogenization.AppB.DirichletHilbert
import QuantitativeStochasticHomogenization.AppB.DirichletTests
import QuantitativeStochasticHomogenization.Ch01.Sec02.DirichletMinimizer
import QuantitativeStochasticHomogenization.Ch03.Sec04.ZeroBoundaryExtension

/-!
# Harmonic comparison on a boundary ball

Solve for the error on the intersection. No Lipschitz assumption on the
intersection is used. Both gradients in the comparison are extended by zero.
-/

open MeasureTheory Set Filter

namespace QSH.Dirichlet

variable {d : ℕ} {U V : Set (Vec d)} {u : Vec d → ℝ} {g F : Vec d → Vec d}

private theorem restrict_pair (hV : IsOpen V) (hs : V ⊆ U) (f G : Vec d → Vec d) :
    (∫ x in U, dot (f x) (V.indicator G x)) = ∫ x in V, dot (f x) (G x) := by
  have h : (fun x => dot (f x) (V.indicator G x)) =
      V.indicator (fun x => dot (f x) (G x)) := by
    funext x
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    simp [indicator_of_notMem hx, dot]
  rw [h, setIntegral_indicator hV.measurableSet, inter_eq_self_of_subset_right hs]

private theorem equation_on_subset (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hV : IsOpen V) (hs : V ⊆ U)
    (he : ∀ w G, H01 U w G → (∫ x in U, dot (g x) (G x)) = ∫ x in U, dot (F x) (G x))
    {w : Vec d → ℝ} {G : Vec d → Vec d} (hw : H01 V w G) :
    (∫ x in V, dot (g x) (G x)) = ∫ x in V, dot (F x) (G x) := by
  rw [← restrict_pair hV hs, ← restrict_pair hV hs F]
  exact he _ _ (hw.zero_extend hV hU hb hs)

private theorem local_energy (hV : IsOpen V) {W : Set (Vec d)} (hs : V ⊆ W)
    (hF : MemLp F 2 volume) {G : Vec d → Vec d}
    (he : (∫ x in V, euclideanSq (G x)) ≤ ∫ x in V, euclideanSq (F x)) :
    vectorRms volume W (V.indicator G) ≤ vectorRms volume W F := by
  have h : (fun x => euclideanSq (V.indicator G x)) =
      V.indicator (fun x => euclideanSq (G x)) := by
    funext x
    by_cases hx : x ∈ V
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    simp [indicator_of_notMem hx, euclideanSq, dot]
  unfold vectorRms
  apply Real.sqrt_le_sqrt
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, h,
    setIntegral_indicator hV.measurableSet, inter_eq_self_of_subset_right hs]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact he.trans (setIntegral_mono_set (integrable_euclideanSq_of_memLp hF).integrableOn
    (Eventually.of_forall fun _ => euclideanSq_nonneg _) (Eventually.of_forall hs))

/-- The error gradient has root mean square no larger than that of the data. -/
theorem comparison [NeZero d] (hU : IsOpen U) (hb : Bornology.IsBounded U) (hV : IsOpen V)
    (hF : MemLp F 2 volume) (hu : H01 U u g)
    (he : ∀ w G, H01 U w G → (∫ x in U, dot (g x) (G x)) = ∫ x in U, dot (F x) (G x)) :
    ∃ (v : Vec d → ℝ) (E : Vec d → Vec d), MemLp E 2 volume ∧
      vectorRms volume V E ≤ vectorRms volume V F ∧
      H01 univ v (fun x => U.indicator g x - E x) ∧
      (∀ y ∉ U, v y = 0 ∧ U.indicator g y - E y = 0) ∧
      ∀ w G, H01 (V ∩ U) w G →
        (∫ x in V ∩ U, dot (U.indicator g x - E x) (G x)) = 0 := by
  have hW := hV.inter hU
  have hWb := hb.subset (inter_subset_right (s := V))
  obtain ⟨a,b,ha,hae,hab⟩ := solve_two hW hWb (hF.restrict _)
  have ha' := zero_extend_univ hW hWb ha
  refine ⟨fun x => U.indicator u x - (V ∩ U).indicator a x, (V ∩ U).indicator b,
    by simpa using ha'.2.1, local_energy hW inter_subset_left hF hab,
    (zero_extend_univ hU hb hu).sub ha', ?_, ?_⟩
  · intro y hy
    have h : y ∉ V ∩ U := fun h => hy h.2
    simp [indicator_of_notMem hy, indicator_of_notMem h]
  intro w G hw
  have heq := equation_on_subset hU hb hW inter_subset_right he hw
  have hg := hu.2.1.mono_measure (Measure.restrict_mono (inter_subset_right (s := V)) le_rfl)
  calc
    _ = ∫ x in V ∩ U, dot (g x) (G x) - dot (b x) (G x) := by
      apply setIntegral_congr_fun hW.measurableSet
      intro x hx
      simp only [indicator_of_mem hx.2, indicator_of_mem hx, dot, Pi.sub_apply, sub_mul,
        Finset.sum_sub_distrib]
    _ = 0 := by rw [integral_sub (integrable_dot_of_memLp_two hg hw.2.1)
        (integrable_dot_of_memLp_two ha.2.1 hw.2.1), heq, hae w G hw, sub_self]

end QSH.Dirichlet
